(* Reproducer 2: Logical inconsistency under the skolem checking rule
   (pi-sigma-self.md, gist 1fc25bd5a03eb51d72ac8eb23e535c42, lines 60-62;
    pi_sigma_self.ml, gist 22b1082094e7bfcd09c605db41c79f34, line 344 comment;
    mechanized in `DisplayedSelf.Audit.PiSigmaSelf.false_inhabited_skolem` and
    `DisplayedSelf.Audit.PiSigmaSelf.curry_paradox_lambda_guarded`).

   Demonstrates:
   (a) Direct 3-node fixpoint `let loop : (@(_) -> False) = (@(x) => x.@) in loop.@`
       inhabits `False := (C : Type) -> C`.
   (b) Even if every `T_fix (x, body)` is syntactically restricted to have a
       `T_lambda` immediately at its head, `False` remains inhabited via a
       closed lambda-guarded Curry/Lawvere retraction package. *)

#use "typer_skolem.ml";;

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

let check_false term =
  match snd (TyperSkolem.infer ctx0 term) with
  | Core.V_forall (Core.V_univ, Core.Closure (_, binder, Core.T_var body))
    when Core.Var.equal binder body -> ()
  | _ -> failwith "Expected the inferred type (C : Type) -> C"

let () =
  check_false direct_boom;
  Printf.printf "[PASS] repro_inconsistency (a): False inhabited by 3-node fixpoint (@(x) => x.@).\n%!";
  assert (is_lambda_guarded curry_boom);
  check_false curry_boom;
  Printf.printf "[PASS] repro_inconsistency (b): False inhabited by lambda-guarded Curry retraction.\n%!"
