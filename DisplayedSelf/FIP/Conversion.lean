/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.CreditStore

/-!
# Conversion Inside Typing (`DisplayedSelf.FIP.Conversion`)

In `CreditStore`, typing reads each ghost annotation `gs : List LTm` through its logical
value and nothing else. This module makes the conversion that justifies this an inference
principle of `HasTy`.

`ExprConv Γc e e'` relates two programs that differ only in their ghost annotations, which
are related by the mode-`0` conversion `Conv₀`. `hasTy_conv` is the rule

    HasTy Δ Γ e Q    ExprConv Γc e e'
    ─────────────────────────────────
           HasTy Δ Γ e' Q

for every judgement, at every measure. It is admissible, not primitive: the judgement
`HasTy` is already insensitive to the annotation, and this is the proof, by induction on the
conversion.

`Γc` is the credit context in which the conversion is checked. It is a parameter and is
not tied to the `Γ` of the judgement, because an annotation may name a credit register that
the program has consumed by the time the annotation is read (`vrev` names the credit of the
cell it has just rewritten): at mode `0` a consumed credit is as good as any other.

`DisplayedSelf.FIP.Examples.vrev_star_typed` uses it on `vrev`: replacing the credit register
in the recursive call by the canonical `★ 2` leaves the program well-typed.
-/

namespace DisplayedSelf.FIP.Conversion

open DisplayedSelf.FIP.CreditStore

/-- Pointwise mode-`0` conversion of annotation lists. -/
inductive ConvArgs (Γc : Ctx) : List LTm → List LTm → Prop where
  | nil : ConvArgs Γc [] []
  | cons {a a' : LTm} {as as' : List LTm} :
      Conv₀ Γc a a' → ConvArgs Γc as as' → ConvArgs Γc (a :: as) (a' :: as')

theorem ConvArgs.length_eq {Γc : Ctx} {gs gs' : List LTm} (h : ConvArgs Γc gs gs') :
    gs.length = gs'.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Convertible annotations have the same logical values. -/
theorem ConvArgs.map_denote {Γc : Ctx} {gs gs' : List LTm} (h : ConvArgs Γc gs gs')
    (Δ : GhostCtx) : gs.map (LTm.denote Δ) = gs'.map (LTm.denote Δ) := by
  induction h with
  | nil => rfl
  | cons hc _ ih => simp [(conv₀_sound hc Δ).1, ih]

theorem ConvArgs.refl (Γc : Ctx) : ∀ gs : List LTm, ConvArgs Γc gs gs
  | [] => .nil
  | a :: as => .cons (.refl a) (ConvArgs.refl Γc as)

/-- Programs that differ only in convertible annotations. Type names and registers agree. -/
inductive ExprConv (Γc : Ctx) : Expr → Expr → Prop where
  | ret (xs : List Nat) : ExprConv Γc (.ret xs) (.ret xs)
  | lit (n : Nat) {k k' : Expr} : ExprConv Γc k k' → ExprConv Γc (.lit n k) (.lit n k')
  | prim (f : Nat → Nat) (x : Nat) {k k' : Expr} :
      ExprConv Γc k k' → ExprConv Γc (.prim f x k) (.prim f x k')
  | atom (tn tag : Nat) {gs gs' : List LTm} {k k' : Expr} :
      ConvArgs Γc gs gs' → ExprConv Γc k k' → ExprConv Γc (.atom tn tag gs k) (.atom tn tag gs' k')
  | reuse (d tn tag : Nat) {gs gs' : List LTm} (xs : List Nat) {k k' : Expr} :
      ConvArgs Γc gs gs' → ExprConv Γc k k' →
      ExprConv Γc (.reuse d tn tag gs xs k) (.reuse d tn tag gs' xs k')
  | dmatch (x : Nat) {brs brs' : Nat → Expr} :
      (∀ t, ExprConv Γc (brs t) (brs' t)) → ExprConv Γc (.dmatch x brs) (.dmatch x brs')
  | bmatch (x : Nat) {brs brs' : Nat → Expr} :
      (∀ t, ExprConv Γc (brs t) (brs' t)) → ExprConv Γc (.bmatch x brs) (.bmatch x brs')
  | unborrow {k k' : Expr} : ExprConv Γc k k' → ExprConv Γc (.unborrow k) (.unborrow k')
  | freeze (x : Nat) {k k' : Expr} : ExprConv Γc k k' → ExprConv Γc (.freeze x k) (.freeze x k')
  | call (f : Nat) {gs gs' : List LTm} (xs : List Nat) :
      ConvArgs Γc gs gs' → ExprConv Γc (.call f gs xs) (.call f gs' xs)

theorem ExprConv.refl (Γc : Ctx) : ∀ e : Expr, ExprConv Γc e e
  | .ret xs => .ret xs
  | .lit n k => .lit n (ExprConv.refl Γc k)
  | .prim f x k => .prim f x (ExprConv.refl Γc k)
  | .atom tn tag gs k => .atom tn tag (ConvArgs.refl Γc gs) (ExprConv.refl Γc k)
  | .reuse d tn tag gs xs k => .reuse d tn tag xs (ConvArgs.refl Γc gs) (ExprConv.refl Γc k)
  | .dmatch x brs => .dmatch x fun t => ExprConv.refl Γc (brs t)
  | .bmatch x brs => .bmatch x fun t => ExprConv.refl Γc (brs t)
  | .unborrow k => .unborrow (ExprConv.refl Γc k)
  | .freeze x k => .freeze x (ExprConv.refl Γc k)
  | .call f gs xs => .call f xs (ConvArgs.refl Γc gs)

/-- **Conversion rule.** Typing is invariant under mode-`0` conversion of annotations. -/
theorem hasTy_conv {sg : Sig} {fs : List FunSig} {μ : Nat} {Γc : Ctx} {e e' : Expr}
    (hc : ExprConv Γc e e') :
    ∀ {Δ : GhostCtx} {Γ : Ctx} {Q : List Slot → Prop},
      HasTy sg fs μ Δ Γ e Q → HasTy sg fs μ Δ Γ e' Q := by
  induction hc with
  | ret xs => exact id
  | lit n _ ih => intro Δ Γ Q h; cases h with | lit hP hk => exact .lit hP (ih hk)
  | prim f x _ ih =>
    intro Δ Γ Q h; cases h with | prim hx himp hk => exact .prim hx himp (ih hk)
  | atom tn tag hg _ ih =>
    rename_i gs gs' k k'
    intro Δ Γ Q h
    cases h with
    | atom hc hf hl hgu hk =>
      have hm := hg.map_denote Δ
      refine .atom hc hf (hg.length_eq ▸ hl) (hm ▸ hgu) ?_
      rw [← hm]; exact ih hk
  | reuse d tn tag xs hg _ ih =>
    rename_i gs gs' k k'
    intro Δ Γ Q h
    cases h with
    | reuse hnb hc hd hw hl hgu hta hk =>
      have hm := hg.map_denote Δ
      refine .reuse (Γ' := _) hnb hc hd hw (hg.length_eq ▸ hl) (hm ▸ hgu) (hm ▸ hta) ?_
      rw [← hm]; exact ih hk
  | dmatch x _ ih =>
    intro Δ Γ Q h
    cases h with
    | dmatch hnb hx hsub hty hbr =>
      exact .dmatch hnb hx hsub hty fun tag c gw hc hl hgu ho =>
        ih tag (hbr tag c gw hc hl hgu ho)
  | bmatch x _ ih =>
    intro Δ Γ Q h
    cases h with
    | bmatch hx hsub hty hbr =>
      exact .bmatch hx hsub hty fun tag c gw hc hl hgu ho =>
        ih tag (hbr tag c gw hc hl hgu ho)
  | unborrow _ ih => intro Δ Γ Q h; cases h with | unborrow hk => exact .unborrow (ih hk)
  | freeze x _ ih => intro Δ Γ Q h; cases h with | freeze hx hk => exact .freeze hx (ih hk)
  | call f xs hg =>
    rename_i gs gs'
    intro Δ Γ Q h
    cases h with
    | call hf hl hpre hlt hta hpost =>
      have hm := hg.map_denote Δ
      exact .call hf (hg.length_eq ▸ hl) (hm ▸ hpre) (hm ▸ hlt) (hm ▸ hta) (hm ▸ hpost)

/-- A table of programs, each convertible to the corresponding program of another table. -/
theorem progTyped_conv {sg : Sig} {fs : List FunSig} {P P' : List Expr} {Γc : Ctx}
    (hP : ProgTyped sg fs P) (hconv : ∀ (f : Nat) (body : Expr), P[f]? = some body → ∃ body', P'[f]? = some body' ∧
      ExprConv Γc body body') : ProgTyped sg fs P' := by
  intro f sig hf
  obtain ⟨body, hb, hty⟩ := hP f sig hf
  obtain ⟨body', hb', hc⟩ := hconv f body hb
  exact ⟨body', hb', fun gw hl hpre => hasTy_conv hc (hty gw hl hpre)⟩

end DisplayedSelf.FIP.Conversion
