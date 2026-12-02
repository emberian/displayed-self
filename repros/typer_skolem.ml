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
