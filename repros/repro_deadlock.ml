(* Reproducer 1: Bootstrap deadlock in unmodified pi_sigma_self.ml
   (gist 22b1082094e7bfcd09c605db41c79f34, lines 343-345 & 384-389;
    mechanized in `DisplayedSelf.Audit.PiSigmaSelf.bootstrap_deadlock_checkNone_unconditional`).

   In Typer.check (line 345), `check_with_self ctx term expected None` passes
   `self = None`. Consequently, checking any top-level self type `@(x) -> B`
   against `Type` fails with `Failure "check_with_self: missing self"`. *)

#use "pi_sigma_self.ml";;

open Syntax

let ctx0 =
  let tv = Core.Var.fresh_with_name "Type" in
  Typer.C_let (Typer.C_hole, tv, Core.V_univ, Core.V_univ)

let top_level_self =
  T_annot (T_self ("x", T_var "Type"), T_var "Type")

let () =
  match Typer.infer ctx0 top_level_self with
  | _ ->
      Printf.eprintf "[FAIL] Expected Failure \"check_with_self: missing self\", but term was accepted.\n%!";
      exit 1
  | exception Failure msg when String.equal msg "check_with_self: missing self" ->
      Printf.printf "[PASS] repro_deadlock: top-level (@(x) -> Type : Type) raised Failure %S as expected.\n%!" msg
  | exception exn ->
      Printf.eprintf "[FAIL] Unexpected exception: %s\n%!" (Printexc.to_string exn);
      exit 1
