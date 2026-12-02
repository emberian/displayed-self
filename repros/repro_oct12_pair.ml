(* Reproducer 4: October 12 displayed pair rule breaks the self-typing invariant
   (pi_sigma_self.ml, gist 22b1082094e7bfcd09c605db41c79f34, lines 370-382;
    mechanized in `DisplayedSelf.Audit.PiSigmaSelf.oct12_pair_rule_breaks_self_invariant`,
    `oct12_pair_rule_accepts_illTyped_subSelf`, and `oct12_closed_surface_accepted`).

   Checking `([true, @(u) -> Type] : [b : Bool, Fiber b])` in `ctx0` under `TyperSkolem`
   introduces a fresh skolem `sk : [b : Bool, Fiber b]` and checks `@(u) -> Type` against
   `Fiber(true) = Type` with sub-self `sk.1` (whose actual type is `Fiber(sk.0)`),
   succeeding even though `Core.equal (Fiber(sk.0)) Type` raises `"equal: type clash"`. *)

#use "typer_skolem.ml";;

open Syntax

let ctx0 =
  let tv = Core.Var.fresh_with_name "Type" in
  TyperSkolem.C_let (TyperSkolem.C_hole, tv, Core.V_univ, Core.V_univ)

let u = T_var "Type"
let arr a b = T_forall ("_", a, b)
let false_ty = T_forall ("C", u, T_var "C")
let church_bool_ty = T_forall ("C", u, arr (T_var "C") (arr (T_var "C") (T_var "C")))
let church_true = T_annot (T_lambda ("C", T_lambda ("t", T_lambda ("f", T_var "t"))), T_var "Bool")
let fiber_fn =
  T_annot (
    T_lambda ("b", T_apply (T_apply (T_apply (T_var "b", u), u), T_var "False")),
    arr (T_var "Bool") u)

let oct12_prog =
  T_let ("False", T_annot (false_ty, u),
  T_let ("Bool", T_annot (church_bool_ty, u),
  T_let ("true", church_true,
  T_let ("Fiber", fiber_fn,
  T_annot (
    T_pair (T_var "true", T_self ("u", u)),
    T_exists ("b", T_var "Bool", T_apply (T_var "Fiber", T_var "b")))))))

let () =
  let _elab, sigma_val = TyperSkolem.infer ctx0 oct12_prog in
  Printf.printf "[PASS] repro_oct12_pair: ([true, @(u) -> Type] : [b : Bool, Fiber b]) accepted in ctx0.\n%!";
  let sk = Core.Var.fresh_with_name "p" in
  let ctx_p = TyperSkolem.C_def (ctx0, sk, sigma_val) in
  let _, snd_ty = TyperSkolem.infer ctx_p (T_snd (T_var "p")) in
  match Core.equal snd_ty Core.V_univ with
  | () ->
      Printf.eprintf "[FAIL] Expected Fiber(p.0) to clash with Type.\n%!";
      exit 1
  | exception Failure msg when String.equal msg "equal: type clash" ->
      Printf.printf "[PASS] repro_oct12_pair: sub-self p.1 type Fiber(p.0) clashes with expected Fiber(true) = Type (%S).\n%!" msg
