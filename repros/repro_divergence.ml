(* Reproducer 3: NbE conversion divergence on displayed-category Unit
   (pi-sigma-self.md, gist 1fc25bd5a03eb51d72ac8eb23e535c42;
    pi_sigma_self.ml, gist 22b1082094e7bfcd09c605db41c79f34, lines 158-203;
    mechanized in `DisplayedSelf.Audit.PiSigmaSelf.displayed_unit_nbe_diverges_for_all_fuel`).

   1. Typechecks the displayed-category Unit package:
        PkgTy = @(P) -> [Unit : Type, unit : Unit]
        P : PkgTy = @(P) =>
          [ @(u) -> (K : P.@.0 -> Type) -> K(P.@.1) -> K(u),
            @(_) => (K => r => r) ]
      which is accepted cleanly because `P` is bound to a neutral skolem inside
      its own `T_fix`.
   2. Typechecks the identity function `(x : Unit) => x : (x : Unit) -> Unit`
      where `Unit := P.@.0`. `Core.equal` compares `vUnit` with `vUnit` by
      evaluating `K`'s domain `P.@.0 -> Type`, unfolding `P.@.0` back to `vUnit`
      ad infinitum and overflowing the call stack. *)

#use "typer_skolem.ml";;

open Syntax

let ctx0 =
  let tv = Core.Var.fresh_with_name "Type" in
  TyperSkolem.C_let (TyperSkolem.C_hole, tv, Core.V_univ, Core.V_univ)

let u = T_var "Type"
let p0 = T_fst (T_unfold (T_var "P"))
let p1 = T_snd (T_unfold (T_var "P"))

let with_displayed_unit tail =
  T_let ("PkgTy",
    T_annot (T_self ("P", T_exists ("Unit", u, T_var "Unit")), u),
  T_let ("P",
    T_annot (
      T_fix ("P",
        T_pair (
          T_self ("u",
            T_forall ("K", T_forall ("_", p0, u),
            T_forall ("r", T_apply (T_var "K", p1),
            T_apply (T_var "K", T_var "u")))),
          T_fix ("_", T_lambda ("K", T_lambda ("r", T_var "r")))
        )),
      T_var "PkgTy"),
  T_let ("Unit", T_fst (T_unfold (T_var "P")),
  tail)))

let expect_stack_overflow label f =
  match f () with
  | _ -> failwith (label ^ " unexpectedly terminated")
  | exception Stack_overflow ->
      Printf.printf "[PASS] repro_divergence: %s raised Stack_overflow.\n%!" label

let () =
  let pkg, ty = TyperSkolem.infer ctx0 (with_displayed_unit (T_var "Unit")) in
  Core.equal ty Core.V_univ;
  let unit_ty = TyperSkolem.eval ctx0 pkg in
  Printf.printf "[PASS] repro_divergence: displayed Unit package accepted.\n%!";
  Gc.set { (Gc.get ()) with stack_limit = 65536 };
  expect_stack_overflow "Core.equal Unit Unit" (fun () -> Core.equal unit_ty unit_ty);
  let id_on_unit =
    with_displayed_unit
      (T_annot (T_lambda ("x", T_var "x"), T_forall ("x", T_var "Unit", T_var "Unit")))
  in
  expect_stack_overflow "typechecking the identity on Unit" (fun () -> TyperSkolem.infer ctx0 id_on_unit)
