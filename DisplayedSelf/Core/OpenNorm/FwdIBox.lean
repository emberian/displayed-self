/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.IBox

/-!
# Forward closure of the open semantic predicates of fixed points

Elements of the inductive, coinductive, and indexed fixed-point predicates are closed under
reduction, provided the parameter predicate is.
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

theorem semEq_fwd {x y p p' : Term} (hs : ParSteps p p') (h : SemEqOpen x y p) :
    SemEqOpen x y p' := by
  rcases h with h | ⟨z, hz, wz, cx, cy⟩
  · exact .inl (h.fwd hs)
  · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hz hs
    obtain ⟨z', rfl, sz⟩ := parSteps_refl_inv h₁
    exact .inr ⟨z', h₂, wz.fwd sz, cx.trans (parSteps_to_conv sz), cy.trans (parSteps_to_conv sz)⟩

theorem semBoxAt_fwd (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') :
    ∀ (h : Nat) {t t' : Term}, ParSteps t t' → SemBoxAtOpen P Pa PPa h t →
      SemBoxAtOpen P Pa PPa h t'
  | 0, _, _, hs, ht => WNe.fwd hs ht
  | n + 1, _, _, hs, ht => by
    rcases ht with ht | ⟨Pb, v, hv, hw, hc, r⟩
    · exact .inl (ht.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hv hs
      obtain ⟨Pb', v', rfl, sP, sv⟩ := parSteps_roll_inv h₁
      exact .inr ⟨Pb', v', h₂, hw.fwd sP, (parSteps_to_conv sP).symm.trans hc,
        semPoly_fwd P Pa _ hF (fun hs' h' => semBoxAt_fwd P Pa hF n hs' h') sv r⟩

theorem semBox_fwd (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') {t t' : Term} (hs : ParSteps t t')
    (ht : SemBoxOpen P Pa PPa t) : SemBoxOpen P Pa PPa t' :=
  let ⟨h, ht⟩ := ht; ⟨h, semBoxAt_fwd P Pa hF h hs ht⟩

theorem semNu_fwd (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') {t t' : Term} (hs : ParSteps t t')
    (ht : SemNuOpen P Pa PPa t) : SemNuOpen P Pa PPa t' :=
  fun d => semNuAt_fwd P Pa hF d hs (ht d)

theorem semBoxU_fwd (Q : PPolyDesc) {t t' : Term} (hs : ParSteps t t') (h : SemBoxU Q t) :
    SemBoxU Q t' := semBox_fwd Q _ (fun hs h => semUnit_fwd hs h) hs h

/-! ## Index environments -/

/-- Pointwise convertible index environments. -/
def EnvConv (env env' : List Term) : Prop :=
  ∀ k, Conv ((lookupCtx env k).getD .star) ((lookupCtx env' k).getD .star)

theorem EnvConv.cons {k k' : Term} {env env' : List Term} (hk : Conv k k')
    (h : EnvConv env env') : EnvConv (k :: env) (k' :: env') := by
  intro j; cases j with
  | zero => exact hk
  | succ j => exact h j

theorem EnvConv.refl (env : List Term) : EnvConv env env := fun _ => Conv.refl _

theorem getD_map_rename (ξ : Nat → Nat) {o o' : Option Term}
    (h : Conv (o.getD .star) (o'.getD .star)) :
    Conv ((o.map (rename ξ)).getD .star) ((o'.map (rename ξ)).getD .star) := by
  cases o with
  | none =>
    cases o' with
    | none => exact Conv.refl _
    | some b => exact h.rename ξ
  | some a =>
    cases o' with
    | none => exact h.rename ξ
    | some b => exact h.rename ξ

theorem EnvConv.shift (n : Nat) {env env' : List Term} (h : EnvConv env env') :
    EnvConv (shiftEnv n env) (shiftEnv n env') := by
  intro k
  simp only [shiftEnv, lookupCtx_map]
  exact getD_map_rename _ (h k)

theorem conv_eval {env env' : List Term} (hE : EnvConv env env') (P : PPolyDesc) :
    ∀ e, Conv (evalPolyValExpr env P e) (evalPolyValExpr env' P e)
  | .ivar k => hE k
  | .star => Conv.refl _
  | .inl _ _ e => Conv.inl_cong (Conv.refl _) (Conv.refl _) (conv_eval hE P e)
  | .inr _ _ e => Conv.inr_cong (Conv.refl _) (Conv.refl _) (conv_eval hE P e)
  | .pair _ _ e₁ e₂ =>
    Conv.pair_cong (Conv.refl _) (Conv.refl _) (conv_eval hE P e₁) (conv_eval hE P e₂)
  | .roll P' e => Conv.roll_cong P' (conv_eval hE P' e)

theorem conv_eqTy {A x x' y y' : Term} (hx : Conv x x') (hy : Conv y y') :
    Conv (.eqTy A x y) (.eqTy A x' y') :=
  (Conv.map (f := fun z => .eqTy A z y) (fun hp => ParRed.eqTy (.refl _) hp (.refl _)) hx).trans
    (Conv.map (f := fun z => .eqTy A x' z) (fun hp => ParRed.eqTy (.refl _) (.refl _) hp) hy)

theorem conv_sigma {q : Grade} {A A' B B' : Term} (hA : Conv A A') (hB : Conv B B') :
    Conv (.sigma q A B) (.sigma q A' B') :=
  (Conv.map (f := fun z => .sigma q z B) (fun hp => ParRed.sigma hp (.refl _)) hA).trans
    (Conv.map (f := fun z => .sigma q A' z) (fun hp => ParRed.sigma (.refl _) hp) hB)

theorem conv_sumTy {A A' B B' : Term} (hA : Conv A A') (hB : Conv B B') :
    Conv (.sumTy A B) (.sumTy A' B') :=
  (Conv.map (f := fun z => .sumTy z B) (fun hp => ParRed.sumTy hp (.refl _)) hA).trans
    (Conv.map (f := fun z => .sumTy A' z) (fun hp => ParRed.sumTy (.refl _) hp) hB)

theorem conv_interpIPoly_env (I : PPolyDesc) (D_root : IPolyDesc) :
    ∀ (D : IPolyDesc) (Pa : Term) {env env' : List Term}, EnvConv env env' →
      Conv (interpIPoly I D_root D Pa env) (interpIPoly I D_root D Pa env') := by
  intro D
  induction D with
  | void | unit | constBox _ | param => intro Pa env env' h; exact Conv.refl _
  | recVar idx => intro Pa env env' h; exact Conv.ibox_cong I D_root (conv_eval h I idx)
  | existsIdx P_k D ih =>
    intro Pa env env' h
    exact Conv.map (f := fun x => Term.sigma .zero (.box P_k .unitTy) x)
      (fun hp => ParRed.sigma (ParRed.refl _) hp)
      (ih (rename (· + 1) Pa) (EnvConv.cons (Conv.refl _) (h.shift 1)))
  | guardEq lhs rhs D ih =>
    intro Pa env env' h
    exact conv_sigma (conv_eqTy (conv_eval h I lhs) (conv_eval h I rhs))
      (ih (rename (· + 1) Pa) (h.shift 1))
  | sum D₁ D₂ ih₁ ih₂ => intro Pa env env' h; exact conv_sumTy (ih₁ Pa h) (ih₂ Pa h)
  | prod D₁ D₂ ih₁ ih₂ =>
    intro Pa env env' h
    exact conv_sigma (ih₁ Pa h) (Conv.rename _ (ih₂ Pa h))

/-! ## Forward closure of the indexed polynomial layer -/

theorem semIPoly_fwd {I : PPolyDesc} {D_root : IPolyDesc} {PC : PPolyDesc → Term → Prop}
    (hPC : ∀ {Q t t'}, ParSteps t t' → PC Q t → PC Q t')
    {PPa : Term → Prop} {PX : Term → Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t → PPa t')
    (hPX : ∀ {i j t t'}, Conv i j → ParSteps t t' → PX i t → PX j t') :
    ∀ (D : IPolyDesc) (Pa : Term) {env env' : List Term}, EnvConv env env' →
      ∀ {t t' : Term}, ParSteps t t' →
        SemIPolyOpen I D_root PC D Pa env PPa PX t → SemIPolyOpen I D_root PC D Pa env' PPa PX t' := by
  intro D
  induction D with
  | void => intro Pa env env' hE t t' hs h; exact WNe.fwd hs h
  | unit =>
    intro Pa env env' hE t t' hs h
    rcases h with h | h
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      have := parSteps_eq_of_isNf (t := .star) rfl h₁; subst this
      exact .inr h₂
  | constBox Q => intro Pa env env' hE t t' hs h; exact hPC hs h
  | param => intro Pa env env' hE t t' hs h; exact hPPa hs h
  | recVar idx => intro Pa env env' hE t t' hs h; exact hPX (conv_eval hE I idx) hs h
  | existsIdx P_k D ih =>
    intro Pa env env' hE t t' hs h
    rcases h with h | ⟨A₀, B₀, k, v, h, wA, wB, cA, cB, hk, hv⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', k', v', rfl, sA, sB, sk, sv⟩ := parSteps_pair_inv h₁
      exact .inr ⟨A', B', k', v', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA,
        ((parSteps_to_conv sB).symm.trans cB).trans
          (conv_interpIPoly_env I D_root D (rename (· + 1) Pa) (EnvConv.cons (Conv.refl _) (hE.shift 1))),
        hPC sk hk, ih Pa (EnvConv.cons (parSteps_to_conv sk) hE) sv hv⟩
  | guardEq lhs rhs D ih =>
    intro Pa env env' hE t t' hs h
    rcases h with h | ⟨A₀, B₀, e, v, h, wA, wB, cA, cB, he, hv⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', e', v', rfl, sA, sB, se, sv⟩ := parSteps_pair_inv h₁
      exact .inr ⟨A', B', e', v', h₂, wA.fwd sA, wB.fwd sB,
        ((parSteps_to_conv sA).symm.trans cA).trans
          (conv_eqTy (conv_eval hE I lhs) (conv_eval hE I rhs)),
        ((parSteps_to_conv sB).symm.trans cB).trans
          (conv_interpIPoly_env I D_root D (rename (· + 1) Pa) (hE.shift 1)),
        semEq_conv (conv_eval hE I lhs) (conv_eval hE I rhs) (semEq_fwd se he),
        ih Pa hE sv hv⟩
  | sum D₁ D₂ ih₁ ih₂ =>
    intro Pa env env' hE t t' hs h
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', a', rfl, sA, sB, sa⟩ := parSteps_inl_inv h₁
      exact .inr (.inl ⟨A', B', a', h₂, wA.fwd sA, wB.fwd sB,
        ((parSteps_to_conv sA).symm.trans cA).trans (conv_interpIPoly_env I D_root D₁ Pa hE),
        ((parSteps_to_conv sB).symm.trans cB).trans (conv_interpIPoly_env I D_root D₂ Pa hE),
        ih₁ Pa hE sa ha⟩)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', a', rfl, sA, sB, sa⟩ := parSteps_inr_inv h₁
      exact .inr (.inr ⟨A', B', a', h₂, wA.fwd sA, wB.fwd sB,
        ((parSteps_to_conv sA).symm.trans cA).trans (conv_interpIPoly_env I D_root D₁ Pa hE),
        ((parSteps_to_conv sB).symm.trans cB).trans (conv_interpIPoly_env I D_root D₂ Pa hE),
        ih₂ Pa hE sa ha⟩)
  | prod D₁ D₂ ih₁ ih₂ =>
    intro Pa env env' hE t t' hs h
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', a', b', rfl, sA, sB, sa, sb⟩ := parSteps_pair_inv h₁
      exact .inr ⟨A', B', a', b', h₂, wA.fwd sA, wB.fwd sB,
        ((parSteps_to_conv sA).symm.trans cA).trans (conv_interpIPoly_env I D_root D₁ Pa hE),
        ((parSteps_to_conv sB).symm.trans cB).trans
          (Conv.rename _ (conv_interpIPoly_env I D_root D₂ Pa hE)),
        ih₁ Pa hE sa ha, ih₂ Pa hE sb hb⟩

theorem semIBoxAt_fwd (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') :
    ∀ (h : Nat) {i t t' : Term}, ParSteps t t' → SemIBoxAtOpen I D Pa PPa h i t →
      SemIBoxAtOpen I D Pa PPa h i t'
  | 0, _, _, _, hs, ht => WNe.fwd hs ht
  | n + 1, _, _, _, hs, ht => by
    rcases ht with ht | ⟨Pb, i', v, hv, hw, hc, c, hi, r⟩
    · exact .inl (ht.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence hv hs
      obtain ⟨Pb', i'', v', rfl, sP, si, sv⟩ := parSteps_iroll_inv h₁
      exact .inr ⟨Pb', i'', v', h₂, hw.fwd sP, (parSteps_to_conv sP).symm.trans hc,
        (parSteps_to_conv si).symm.trans c, semBoxU_fwd I si hi,
        semIPoly_fwd (I := I) (D_root := D) (PC := SemBoxU) (fun hs' h' => semBoxU_fwd _ hs' h') hF
          (fun {i j t t'} hc' hs' h' =>
            semIBoxAt_conv I D Pa PPa n hc' (semIBoxAt_fwd I D Pa hF n hs' h'))
          D Pa (EnvConv.cons (parSteps_to_conv si) (EnvConv.refl [])) sv r⟩

theorem semIBox_fwd (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') {i t t' : Term} (hs : ParSteps t t')
    (ht : SemIBoxOpen I D Pa PPa i t) : SemIBoxOpen I D Pa PPa i t' :=
  let ⟨h, ht⟩ := ht; ⟨h, semIBoxAt_fwd I D Pa hF h hs ht⟩

end DisplayedSelf.Core.OpenNorm
