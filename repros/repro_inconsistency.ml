(* Reproducer 2: Logical inconsistency under the skolem checking rule
   (pi-sigma-self.md, gist 1fc25bd5a03eb51d72ac8eb23e535c42, lines 60-62;
    pi_sigma_self.ml, gist 22b1082094e7bfcd09c605db41c79f34, line 344 comment).

   Demonstrates:
   (a) Direct 3-node fixpoint `let loop : (@(_) -> False) = (@(x) => x.@) in loop.@`
       inhabits `False := (C : Type) -> C`.
   (b) Even if every `T_fix (x, body)` is syntactically restricted to have a
       `T_lambda` immediately at its head, `False` remains inhabited via a
       closed lambda-guarded Curry/Lawvere retraction package. *)

#use "pi_sigma_self.ml";;

(* Typer with `check` using the 3-line skolem rule from pi-sigma-self.md lines 60-62 *)
module TyperSkolem = struct
  open Core

  type context = Typer.context =
    | C_hole
    | C_def of context * Var.t * value
    | C_let of context * Var.t * value * value

  let untype_context = Typer.untype_context
  let lookup = Typer.lookup
  let eval = Typer.eval

  let rec infer ctx (term : Syntax.term) =
    match term with
    | T_var name ->
        let var, type_ = lookup ctx name in
        (T_var var, type_)
    | T_let (var, arg, body) ->
        let var = Var.fresh_with_name var in
        let arg, arg_type = infer ctx arg in
        let ctx = C_let (ctx, var, eval ctx arg, arg_type) in
        let body, type_ = infer ctx body in
        (T_let (var, arg, body), type_)
    | T_annot (term, annot) ->
        let annot = check ctx annot V_univ in
        let annot = eval ctx annot in
        let term = check ctx term annot in
        (term, annot)
    | T_with_self (term, self) ->
        let self, type_ = infer ctx self in
        let self = eval ctx self in
        let term = check_with_self ctx term type_ (Some self) in
        equal (eval ctx term) self;
        (term, type_)
    | T_forall (var, param, body) ->
        let var = Var.fresh_with_name var in
        let param = check ctx param V_univ in
        let body = check (C_def (ctx, var, eval ctx param)) body V_univ in
        (T_forall (var, param, body), V_univ)
    | T_apply (funct, arg) ->
        let funct, forall = infer ctx funct in
        let param_type, body_type = split_forall forall in
        let arg = check ctx arg param_type in
        (T_apply (funct, arg), eval_with_arg body_type (eval ctx arg))
    | T_exists (var, fst, snd) ->
        let var = Var.fresh_with_name var in
        let fst = check ctx fst V_univ in
        let snd = check (C_def (ctx, var, eval ctx fst)) snd V_univ in
        (T_exists (var, fst, snd), V_univ)
    | T_fst pair ->
        let pair, exists = infer ctx pair in
        let fst_type, _snd_type = split_exists exists in
        (T_fst pair, fst_type)
    | T_snd pair ->
        let pair, exists = infer ctx pair in
        let _fst_type, snd_type = split_exists exists in
        (T_snd pair, eval_with_arg snd_type (eval_fst (eval ctx pair)))
    | T_unfold fix ->
        let fix, self = infer ctx fix in
        let body_type = split_self self in
        (T_unfold fix, eval_with_arg body_type (eval ctx fix))
    | T_lambda _ | T_pair _ | T_self _ | T_fix _ ->
        failwith "infer: cannot infer, need annotation"

  (* Exact 3-line skolem rule from pi-sigma-self.md lines 60-62:
       Γ, x : T | x |- M <= T
       ---------------------- // check-with-any-self
       Γ |- M <= T *)
  and check ctx term expected =
    let sk = Var.fresh () in
    let ctx = C_def (ctx, sk, expected) in
    check_with_self ctx term expected (Some (V_var sk))

  and check_with_self ctx (term : Syntax.term) expected self =
    match term with
    | T_let (var, arg, body) ->
        let var = Var.fresh_with_name var in
        let arg, arg_type = infer ctx arg in
        let ctx = C_let (ctx, var, eval ctx arg, arg_type) in
        T_let (var, arg, check_with_self ctx body expected self)
    | T_lambda (var, body) ->
        let param_type, body_type = split_forall expected in
        let var = Var.fresh_with_name var in
        let arg = V_var var in
        let ctx = C_def (ctx, var, param_type) in
        let expected = eval_with_arg body_type arg in
        let self = Option.map (fun self -> eval_apply self ~arg) self in
        T_lambda (var, check_with_self ctx body expected self)
    | T_pair (fst, snd) ->
        let fst_type, snd_type = split_exists expected in
        let fst = check_with_self ctx fst fst_type (Option.map eval_fst self) in
        let snd_type = eval_with_arg snd_type (eval ctx fst) in
        let snd = check_with_self ctx snd snd_type (Option.map eval_snd self) in
        T_pair (fst, snd)
    | T_self (var, body) ->
        split_univ expected;
        let self =
          match self with
          | Some self -> self
          | None -> failwith "check_with_self: missing self"
        in
        let var = Var.fresh_with_name var in
        T_self (var, check (C_def (ctx, var, self)) body V_univ)
    | T_fix (var, body) ->
        let body_type = split_self expected in
        let var = Var.fresh_with_name var in
        let ctx, self =
          match self with
          | Some self -> (C_let (ctx, var, self, expected), self)
          | None -> (C_def (ctx, var, expected), V_var var)
        in
        let expected = eval_with_arg body_type self in
        let self = eval_unfold self in
        T_fix (var, check_with_self ctx body expected (Some self))
    | T_var _ | T_annot _ | T_with_self _ | T_forall _ | T_apply _ | T_exists _
    | T_fst _ | T_snd _ | T_unfold _ ->
        let term, received = infer ctx term in
        equal received expected;
        term
end

open Syntax

let rec is_lambda_guarded = function
  | T_var _ -> true
  | T_let (_, a, b) | T_annot (a, b) | T_with_self (a, b) | T_forall (_, a, b)
  | T_apply (a, b) | T_exists (_, a, b) | T_pair (a, b) ->
      is_lambda_guarded a && is_lambda_guarded b
  | T_lambda (_, b) | T_fst b | T_snd b | T_self (_, b) | T_unfold b ->
      is_lambda_guarded b
  | T_fix (_, T_lambda (_, b)) -> is_lambda_guarded b
  | T_fix _ -> false

let ctx0 =
  let tv = Core.Var.fresh_with_name "Type" in
  TyperSkolem.C_let (TyperSkolem.C_hole, tv, Core.V_univ, Core.V_univ)

let u = T_var "Type"
let false_ty = T_forall ("C", u, T_var "C")
let arr a b = T_forall ("_", a, b)

(* (a) Direct 3-node fixpoint `(@(x) => x.@)` inhabiting False *)
let direct_boom =
  T_let ("loop",
    T_annot (T_fix ("x", T_unfold (T_var "x")), T_self ("_", false_ty)),
    T_annot (T_unfold (T_var "loop"), false_ty))

(* (b) Syntactically lambda-guarded Curry/Lawvere retraction inhabiting False *)
let curry_boom =
  let sigma_ty =
    T_exists ("Curry", u,
      T_exists ("_", arr (T_var "Curry") (arr (T_var "Curry") false_ty),
        arr (arr (T_var "Curry") false_ty) (T_var "Curry")))
  in
  let pack_ty = T_self ("p", T_forall ("u", u, sigma_ty)) in
  let pu = T_apply (T_unfold (T_var "p"), T_var "u") in
  let c_ref = T_fst pu in
  let p_to = T_fst (T_snd pu) in
  let p_from = T_snd (T_snd pu) in
  let m_curry = T_self ("_", arr u (arr c_ref false_ty)) in
  let m_to =
    T_lambda ("a", T_lambda ("b",
      T_apply (
        T_apply (T_unfold (T_var "a"), T_var "u"),
        T_apply (p_from, T_apply (T_unfold (T_var "b"), T_var "u")))))
  in
  let m_from =
    T_lambda ("g",
      T_fix ("_", T_lambda ("_", T_lambda ("x",
        T_apply (T_var "g",
          T_fix ("_", T_lambda ("_", T_apply (p_to, T_var "x"))))))))
  in
  let pack_term =
    T_fix ("p", T_lambda ("u", T_pair (m_curry, T_pair (m_to, m_from))))
  in
  let lawvere_fn =
    T_annot (
      T_lambda ("q",
        T_let ("delta",
          T_apply (T_snd (T_snd (T_var "q")),
            T_lambda ("x",
              T_apply (T_apply (T_fst (T_snd (T_var "q")), T_var "x"), T_var "x"))),
          T_apply (T_apply (T_fst (T_snd (T_var "q")), T_var "delta"), T_var "delta"))),
      T_forall ("q", sigma_ty, false_ty))
  in
  T_let ("PackTy", T_annot (pack_ty, u),
  T_let ("pack", T_annot (pack_term, T_var "PackTy"),
  T_annot (T_apply (lawvere_fn, T_apply (T_unfold (T_var "pack"), u)), false_ty)))

let () =
  let _, _ = TyperSkolem.infer ctx0 direct_boom in
  Printf.printf "[PASS] repro_inconsistency (a): False inhabited by 3-node fixpoint (@(x) => x.@).\n%!";
  assert (is_lambda_guarded curry_boom);
  let _, _ = TyperSkolem.infer ctx0 curry_boom in
  Printf.printf "[PASS] repro_inconsistency (b): False inhabited by lambda-guarded Curry retraction.\n%!"
