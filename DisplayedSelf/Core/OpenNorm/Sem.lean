/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Nf

/-!
# Open semantic predicates for equality, polynomial layers, and the three fixed-point families
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## Multi-hole reduction congruence -/

theorem ps2 {f : Term → Term → Term}
    (hf : ∀ {a a' b b'}, ParRed a a' → ParRed b b' → ParRed (f a b) (f a' b'))
    {a a' b b' : Term} (ha : ParSteps a a') (hb : ParSteps b b') : ParSteps (f a b) (f a' b') :=
  (parSteps_map (f := fun x => f x b) (fun h => hf h (.refl _)) ha).trans
    (parSteps_map (f := fun x => f a' x) (fun h => hf (.refl _) h) hb)

theorem ps3 {f : Term → Term → Term → Term}
    (hf : ∀ {a a' b b' c c'}, ParRed a a' → ParRed b b' → ParRed c c' →
      ParRed (f a b c) (f a' b' c'))
    {a a' b b' c c' : Term} (ha : ParSteps a a') (hb : ParSteps b b') (hc : ParSteps c c') :
    ParSteps (f a b c) (f a' b' c') :=
  (ps2 (f := fun x y => f x y c) (fun h₁ h₂ => hf h₁ h₂ (.refl _)) ha hb).trans
    (parSteps_map (f := fun x => f a' b' x) (fun h => hf (.refl _) (.refl _) h) hc)

theorem ps4 {f : Term → Term → Term → Term → Term}
    (hf : ∀ {a a' b b' c c' d d'}, ParRed a a' → ParRed b b' → ParRed c c' → ParRed d d' →
      ParRed (f a b c d) (f a' b' c' d'))
    {a a' b b' c c' d d' : Term} (ha : ParSteps a a') (hb : ParSteps b b') (hc : ParSteps c c')
    (hd : ParSteps d d') : ParSteps (f a b c d) (f a' b' c' d') :=
  (ps2 (f := fun x y => f x y c d) (fun h₁ h₂ => hf h₁ h₂ (.refl _) (.refl _)) ha hb).trans
    (ps2 (f := fun x y => f a' b' x y) (fun h₁ h₂ => hf (.refl _) (.refl _) h₁ h₂) hc hd)

theorem ps5 {f : Term → Term → Term → Term → Term → Term}
    (hf : ∀ {a a' b b' c c' d d' e e'}, ParRed a a' → ParRed b b' → ParRed c c' → ParRed d d' →
      ParRed e e' → ParRed (f a b c d e) (f a' b' c' d' e'))
    {a a' b b' c c' d d' e e' : Term} (ha : ParSteps a a') (hb : ParSteps b b')
    (hc : ParSteps c c') (hd : ParSteps d d') (he : ParSteps e e') :
    ParSteps (f a b c d e) (f a' b' c' d' e') :=
  (ps3 (f := fun x y z => f x y z d e)
    (fun h₁ h₂ h₃ => hf h₁ h₂ h₃ (.refl _) (.refl _)) ha hb hc).trans
    (ps2 (f := fun x y => f a' b' c' x y) (fun h₁ h₂ => hf (.refl _) (.refl _) (.refl _) h₁ h₂) hd he)

theorem ps6 {f : Term → Term → Term → Term → Term → Term → Term}
    (hf : ∀ {a a' b b' c c' d d' e e' g g'}, ParRed a a' → ParRed b b' → ParRed c c' →
      ParRed d d' → ParRed e e' → ParRed g g' → ParRed (f a b c d e g) (f a' b' c' d' e' g'))
    {a a' b b' c c' d d' e e' g g' : Term} (ha : ParSteps a a') (hb : ParSteps b b')
    (hc : ParSteps c c') (hd : ParSteps d d') (he : ParSteps e e') (hg : ParSteps g g') :
    ParSteps (f a b c d e g) (f a' b' c' d' e' g') :=
  (ps3 (f := fun x y z => f x y z d e g)
    (fun h₁ h₂ h₃ => hf h₁ h₂ h₃ (.refl _) (.refl _) (.refl _)) ha hb hc).trans
    (ps3 (f := fun x y z => f a' b' c' x y z)
      (fun h₁ h₂ h₃ => hf (.refl _) (.refl _) (.refl _) h₁ h₂ h₃) hd he hg)

/-! ## Reduction inversions for introduction forms -/

theorem parSteps_pair_inv {q : Grade} {A B a b u : Term} (h : ParSteps (.pair q A B a b) u) :
    ∃ A' B' a' b', u = .pair q A' B' a' b' ∧ ParSteps A A' ∧ ParSteps B B' ∧
      ParSteps a a' ∧ ParSteps b b' := by
  generalize heq : Term.pair q A B a b = t at h
  induction h generalizing A B a b with
  | refl _ => subst heq; exact ⟨_, _, _, _, rfl, .refl _, .refl _, .refl _, .refl _⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | pair hA hB ha hb =>
      obtain ⟨_, _, _, _, hu, h1, h2, h3, h4⟩ := ih rfl
      exact ⟨_, _, _, _, hu, .step hA h1, .step hB h2, .step ha h3, .step hb h4⟩

theorem parSteps_refl_inv {x u : Term} (h : ParSteps (.refl x) u) :
    ∃ x', u = .refl x' ∧ ParSteps x x' := by
  generalize heq : Term.refl x = t at h
  induction h generalizing x with
  | refl _ => subst heq; exact ⟨_, rfl, .refl _⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | reflCong hx =>
      obtain ⟨_, hu, h1⟩ := ih rfl
      exact ⟨_, hu, .step hx h1⟩

theorem parSteps_ret_inv {x u : Term} (h : ParSteps (.ret x) u) :
    ∃ x', u = .ret x' ∧ ParSteps x x' := by
  generalize heq : Term.ret x = t at h
  induction h generalizing x with
  | refl _ => subst heq; exact ⟨_, rfl, .refl _⟩
  | step hp _ ih =>
    subst heq
    cases hp with
    | ret hx =>
      obtain ⟨_, hu, h1⟩ := ih rfl
      exact ⟨_, hu, .step hx h1⟩

/-! ## Weak normalization of constructor forms -/

theorem wn_pair {q : Grade} {A B a b : Term} (hA : WN A) (hB : WN B) (ha : WN a) (hb : WN b) :
    WN (.pair q A B a b) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  obtain ⟨_, sa, na⟩ := ha; obtain ⟨_, sb, nb⟩ := hb
  exact ⟨_, ps4 (f := fun w x y z => .pair q w x y z) ParRed.pair sA sB sa sb, by simp [isNf, *]⟩

theorem wn_inl {A B a : Term} (hA : WN A) (hB : WN B) (ha : WN a) : WN (.inl A B a) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB; obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, ps3 (f := fun x y z => .inl x y z) ParRed.inl sA sB sa, by simp [isNf, *]⟩

theorem wn_inr {A B a : Term} (hA : WN A) (hB : WN B) (ha : WN a) : WN (.inr A B a) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB; obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, ps3 (f := fun x y z => .inr x y z) ParRed.inr sA sB sa, by simp [isNf, *]⟩

theorem wn_eqTy {A x y : Term} (hA : WN A) (hx : WN x) (hy : WN y) : WN (.eqTy A x y) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sx, nx⟩ := hx; obtain ⟨_, sy, ny⟩ := hy
  exact ⟨_, ps3 (f := fun x y z => .eqTy x y z) ParRed.eqTy sA sx sy, by simp [isNf, *]⟩

theorem wn_unfoldNu {P : PPolyDesc} {Pa S c s : Term} (hPa : WN Pa) (hS : WN S) (hc : WN c)
    (hs : WN s) : WN (.unfoldNu P Pa S c s) := by
  obtain ⟨_, sP, nP⟩ := hPa; obtain ⟨_, sS, nS⟩ := hS; obtain ⟨_, sc, nc⟩ := hc
  obtain ⟨_, ss, ns⟩ := hs
  exact ⟨_, ps4 (f := fun w x y z => .unfoldNu P w x y z) ParRed.unfoldNu sP sS sc ss,
    by simp [isNf, *]⟩

theorem wn_roll {P : PPolyDesc} {Pa a : Term} (hPa : WN Pa) (ha : WN a) : WN (.roll P Pa a) := by
  obtain ⟨_, sP, nP⟩ := hPa; obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, ps2 (f := fun x y => .roll P x y) ParRed.roll sP sa, by simp [isNf, *]⟩

theorem wn_box {P : PPolyDesc} {Pa : Term} (hPa : WN Pa) : WN (.box P Pa) := by
  obtain ⟨_, sP, nP⟩ := hPa
  exact ⟨_, parSteps_map (f := fun x => .box P x) ParRed.box sP, by simp [isNf, *]⟩

theorem wn_nuBox {P : PPolyDesc} {Pa : Term} (hPa : WN Pa) : WN (.nuBox P Pa) := by
  obtain ⟨_, sP, nP⟩ := hPa
  exact ⟨_, parSteps_map (f := fun x => .nuBox P x) ParRed.nuBox sP, by simp [isNf, *]⟩

theorem wn_refl {a : Term} (ha : WN a) : WN (.refl a) := by
  obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, parSteps_map (f := fun x => .refl x) ParRed.reflCong sa, by simp [isNf, *]⟩

theorem wn_ret {a : Term} (ha : WN a) : WN (.ret a) := by
  obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, parSteps_map (f := fun x => .ret x) ParRed.ret sa, by simp [isNf, *]⟩

theorem wn_comp {a : Term} (ha : WN a) : WN (.comp a) := by
  obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, parSteps_map (f := fun x => .comp x) ParRed.comp sa, by simp [isNf, *]⟩

theorem wn_ibox {I : PPolyDesc} {D : IPolyDesc} {Pa a : Term} (hPa : WN Pa) (ha : WN a) :
    WN (.ibox I D Pa a) := by
  obtain ⟨_, sP, nP⟩ := hPa; obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, ps2 (f := fun x y => .ibox I D x y) ParRed.ibox sP sa, by simp [isNf, *]⟩

theorem wn_iroll {I : PPolyDesc} {D : IPolyDesc} {Pa i a : Term} (hPa : WN Pa) (hi : WN i)
    (ha : WN a) : WN (.iroll I D Pa i a) := by
  obtain ⟨_, sP, nP⟩ := hPa; obtain ⟨_, si, ni⟩ := hi; obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, ps3 (f := fun x y z => .iroll I D x y z) ParRed.iroll sP si sa, by simp [isNf, *]⟩

theorem wn_pi {q : Grade} {A B : Term} (hA : WN A) (hB : WN B) : WN (.pi q A B) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  exact ⟨_, ps2 (f := fun x y => .pi q x y) ParRed.pi sA sB, by simp [isNf, *]⟩

theorem wn_lam {q : Grade} {A B : Term} (hA : WN A) (hB : WN B) : WN (.lam q A B) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  exact ⟨_, ps2 (f := fun x y => .lam q x y) ParRed.lam sA sB, by simp [isNf, *]⟩

theorem wn_sigma {q : Grade} {A B : Term} (hA : WN A) (hB : WN B) : WN (.sigma q A B) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  exact ⟨_, ps2 (f := fun x y => .sigma q x y) ParRed.sigma sA sB, by simp [isNf, *]⟩

theorem wn_sumTy {A B : Term} (hA : WN A) (hB : WN B) : WN (.sumTy A B) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  exact ⟨_, ps2 (f := fun x y => .sumTy x y) ParRed.sumTy sA sB, by simp [isNf, *]⟩

theorem wn_isect {A B : Term} (hA : WN A) (hB : WN B) : WN (.isect A B) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  exact ⟨_, ps2 (f := fun x y => .isect x y) ParRed.isect sA sB, by simp [isNf, *]⟩

theorem wn_isectIntro {A B w p : Term} (hA : WN A) (hB : WN B) (hw : WN w) (hp : WN p) :
    WN (.isectIntro A B w p) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  obtain ⟨_, sw, nw⟩ := hw; obtain ⟨_, sp, np⟩ := hp
  exact ⟨_, ps4 (f := fun w x y z => .isectIntro w x y z) ParRed.isectIntro sA sB sw sp,
    by simp [isNf, *]⟩

theorem wn_of_isNf {t : Term} (h : isNf t = true) : WN t := ⟨t, .refl _, h⟩

/-! ## Weak normalization of stuck eliminators -/

theorem wne_app {q : Grade} {f a : Term} (hf : WNe f) (ha : WN a) : WNe (.app q f a) := by
  obtain ⟨_, sf, nf⟩ := hf; obtain ⟨_, sa, na⟩ := ha
  exact ⟨_, ps2 (f := fun x y => .app q x y) ParRed.appCong sf sa, by simp [isNe, *]⟩

theorem wne_letPair {q r : Grade} {C s b : Term} (hC : WN C) (hs : WNe s) (hb : WN b) :
    WNe (.letPair q r C s b) := by
  obtain ⟨_, sC, nC⟩ := hC; obtain ⟨_, ss, ns⟩ := hs; obtain ⟨_, sb, nb⟩ := hb
  exact ⟨_, ps3 (f := fun x y z => .letPair q r x y z) ParRed.letPairCong sC ss sb,
    by simp [isNe, *]⟩

theorem wne_eqElim {A C r x y p : Term} (hA : WN A) (hC : WN C) (hr : WN r) (hx : WN x)
    (hy : WN y) (hp : WNe p) : WNe (.eqElim A C r x y p) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sC, nC⟩ := hC; obtain ⟨_, sr, nr⟩ := hr
  obtain ⟨_, sx, nx⟩ := hx; obtain ⟨_, sy, ny⟩ := hy; obtain ⟨_, sp, np⟩ := hp
  exact ⟨_, ps6 (f := fun a b c d e g => .eqElim a b c d e g) ParRed.eqElimCong sA sC sr sx sy sp,
    by simp [isNe, *]⟩

theorem wne_absurd {A e : Term} (hA : WN A) (he : WNe e) : WNe (.absurd A e) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, se, ne⟩ := he
  exact ⟨_, ps2 (f := fun x y => .absurd x y) ParRed.absurdCong sA se, by simp [isNe, *]⟩

theorem wne_unitElim {C u b : Term} (hC : WN C) (hu : WNe u) (hb : WN b) :
    WNe (.unitElim C u b) := by
  obtain ⟨_, sC, nC⟩ := hC; obtain ⟨_, su, nu⟩ := hu; obtain ⟨_, sb, nb⟩ := hb
  exact ⟨_, ps3 (f := fun x y z => .unitElim x y z) ParRed.unitElimCong sC su sb,
    by simp [isNe, *]⟩

theorem wne_caseSum {r : Grade} {C A B s l b : Term} (hC : WN C) (hA : WN A) (hB : WN B)
    (hs : WNe s) (hl : WN l) (hb : WN b) : WNe (.caseSum r C A B s l b) := by
  obtain ⟨_, sC, nC⟩ := hC; obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sB, nB⟩ := hB
  obtain ⟨_, ss, ns⟩ := hs; obtain ⟨_, sl, nl⟩ := hl; obtain ⟨_, sb, nb⟩ := hb
  exact ⟨_, ps6 (f := fun a b c d e g => .caseSum r a b c d e g) ParRed.caseSumCong
    sC sA sB ss sl sb, by simp [isNe, *]⟩

theorem wne_indBox {P : PPolyDesc} {Pa M st s : Term} (hPa : WN Pa) (hM : WN M) (hst : WN st)
    (hs : WNe s) : WNe (.indBox P Pa M st s) := by
  obtain ⟨_, sP, nP⟩ := hPa
  obtain ⟨_, sM, nM⟩ := hM; obtain ⟨_, sst, nst⟩ := hst; obtain ⟨_, ss, ns⟩ := hs
  exact ⟨_, ps4 (f := fun w x y z => .indBox P w x y z) ParRed.indBoxCong sP sM sst ss,
    by simp [isNe, *]⟩

theorem wne_indIBox {I : PPolyDesc} {D : IPolyDesc} {Pa M st i s : Term} (hPa : WN Pa)
    (hM : WN M) (hst : WN st) (hi : WN i) (hs : WNe s) : WNe (.indIBox I D Pa M st i s) := by
  obtain ⟨_, sP, nP⟩ := hPa
  obtain ⟨_, sM, nM⟩ := hM; obtain ⟨_, sst, nst⟩ := hst
  obtain ⟨_, si, ni⟩ := hi; obtain ⟨_, ss, ns⟩ := hs
  exact ⟨_, ps5 (f := fun v w x y z => .indIBox I D v w x y z) ParRed.indIBoxCong sP sM sst si ss,
    by simp [isNe, *]⟩

theorem wne_outNu {P : PPolyDesc} {Pa t : Term} (hPa : WN Pa) (ht : WNe t) :
    WNe (.outNu P Pa t) := by
  obtain ⟨_, sP, nP⟩ := hPa; obtain ⟨_, st, nt⟩ := ht
  exact ⟨_, ps2 (f := fun x y => .outNu P x y) ParRed.outNuCong sP st, by simp [isNe, *]⟩

theorem wne_isectBase {t : Term} (ht : WNe t) : WNe (.isectBase t) := by
  obtain ⟨_, st, nt⟩ := ht
  exact ⟨_, parSteps_map (f := fun x => .isectBase x) ParRed.isectBaseCong st, by simp [isNe, *]⟩

theorem wne_isectFiber {t : Term} (ht : WNe t) : WNe (.isectFiber t) := by
  obtain ⟨_, st, nt⟩ := ht
  exact ⟨_, parSteps_map (f := fun x => .isectFiber x) ParRed.isectFiberCong st,
    by simp [isNe, *]⟩

theorem wne_bindComp {q : Grade} {m k : Term} (hm : WNe m) (hk : WN k) :
    WNe (.bindComp q m k) := by
  obtain ⟨_, sm, nm⟩ := hm; obtain ⟨_, sk, nk⟩ := hk
  exact ⟨_, ps2 (f := fun x y => .bindComp q x y) ParRed.bindCong sm sk, by simp [isNe, *]⟩

theorem wne_fixComp {A b : Term} (hA : WN A) (hb : WN b) : WNe (.fixComp A b) := by
  obtain ⟨_, sA, nA⟩ := hA; obtain ⟨_, sb, nb⟩ := hb
  exact ⟨_, ps2 (f := fun x y => .fixComp x y) ParRed.fixCong sA sb, by simp [isNe, *]⟩

/-! ## Equality -/

/-- Open semantic predicate for `eqTy A x y`. -/
def SemEqOpen (x y p : Term) : Prop :=
  WNe p ∨ ∃ z, ParSteps p (.refl z) ∧ WN z ∧ Conv x z ∧ Conv y z

theorem semEq_back {x y p p' : Term} (hs : ParSteps p p') (h : SemEqOpen x y p') :
    SemEqOpen x y p := by
  rcases h with h | ⟨z, hz, h⟩
  · exact .inl (h.back hs)
  · exact .inr ⟨z, hs.trans hz, h⟩

theorem semEq_wn {x y p : Term} (h : SemEqOpen x y p) : WN p := by
  rcases h with h | ⟨z, hz, hw, _⟩
  · exact h.wn
  · exact (wn_refl hw).back hz

theorem semEq_conv {x y x' y' p : Term} (hx : Conv x x') (hy : Conv y y')
    (h : SemEqOpen x y p) : SemEqOpen x' y' p := by
  rcases h with h | ⟨z, hz, hw, h₁, h₂⟩
  · exact .inl h
  · exact .inr ⟨z, hz, hw, hx.symm.trans h₁, hy.symm.trans h₂⟩

theorem semEq_rename (ξ : Nat → Nat) {x y p : Term} (h : SemEqOpen x y p) :
    SemEqOpen (rename ξ x) (rename ξ y) (rename ξ p) := by
  rcases h with h | ⟨z, hz, hw, h₁, h₂⟩
  · exact .inl (h.rename ξ)
  · exact .inr ⟨_, parSteps_rename ξ hz, hw.rename ξ, h₁.rename ξ, h₂.rename ξ⟩

/-! ## Polynomial layers -/

/-- Open semantic predicate for `interpPoly Q Pa X`, with `PPa` interpreting the parameter and
`PX` the recursive position. -/
def SemPolyOpen : PPolyDesc → (Pa X : Term) → (PPa PX : Term → Prop) → Term → Prop
  | .void,       _, _, _, _,  t => WNe t
  | .unit,       _, _, _, _,  t => WNe t ∨ ParSteps t .star
  | .param,      _, _, PPa, _, t => PPa t
  | .recVar,     _, _, _, PX, t => PX t
  | .sum Q₁ Q₂,  Pa, X, PPa, PX, t =>
      WNe t ∨
      (∃ A₀ B₀ a, ParSteps t (.inl A₀ B₀ a) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (interpPoly Q₁ Pa X) ∧ Conv B₀ (interpPoly Q₂ Pa X) ∧
        SemPolyOpen Q₁ Pa X PPa PX a) ∨
      (∃ A₀ B₀ b, ParSteps t (.inr A₀ B₀ b) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (interpPoly Q₁ Pa X) ∧ Conv B₀ (interpPoly Q₂ Pa X) ∧
        SemPolyOpen Q₂ Pa X PPa PX b)
  | .prod Q₁ Q₂, Pa, X, PPa, PX, t =>
      WNe t ∨
      (∃ A₀ B₀ a b, ParSteps t (.pair .one A₀ B₀ a b) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (interpPoly Q₁ Pa X) ∧ Conv B₀ (rename (· + 1) (interpPoly Q₂ Pa X)) ∧
        SemPolyOpen Q₁ Pa X PPa PX a ∧ SemPolyOpen Q₂ Pa X PPa PX b)

theorem semPoly_back (Q : PPolyDesc) (Pa X : Term) {PPa PX : Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t' → PPa t)
    (hPX : ∀ {t t'}, ParSteps t t' → PX t' → PX t) {t t' : Term} (hs : ParSteps t t')
    (h : SemPolyOpen Q Pa X PPa PX t') : SemPolyOpen Q Pa X PPa PX t := by
  cases Q with
  | void => exact WNe.back hs h
  | unit => exact h.elim (fun h => .inl (h.back hs)) (fun h => .inr (hs.trans h))
  | param => exact hPPa hs h
  | recVar => exact hPX hs h
  | sum Q₁ Q₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, r⟩ | ⟨A₀, B₀, a, h, r⟩
    · exact .inl (h.back hs)
    · exact .inr (.inl ⟨A₀, B₀, a, hs.trans h, r⟩)
    · exact .inr (.inr ⟨A₀, B₀, a, hs.trans h, r⟩)
  | prod Q₁ Q₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, r⟩
    · exact .inl (h.back hs)
    · exact .inr ⟨A₀, B₀, a, b, hs.trans h, r⟩

theorem semPoly_ne (Q : PPolyDesc) (Pa X : Term) {PPa PX : Term → Prop}
    (hPPa : ∀ {t}, WNe t → PPa t)
    (hPX : ∀ {t}, WNe t → PX t) {t : Term} (h : WNe t) : SemPolyOpen Q Pa X PPa PX t := by
  cases Q with
  | void => exact h
  | param => exact hPPa h
  | recVar => exact hPX h
  | unit | sum _ _ | prod _ _ => exact .inl h

theorem semPoly_wn (Q : PPolyDesc) (Pa X : Term) {PPa PX : Term → Prop}
    (hPPa : ∀ {t}, PPa t → WN t)
    (hPX : ∀ {t}, PX t → WN t) {t : Term} (h : SemPolyOpen Q Pa X PPa PX t) : WN t := by
  induction Q generalizing t with
  | void => exact WNe.wn h
  | unit => exact h.elim WNe.wn (fun h => WN.back h (wn_of_isNf rfl))
  | param => exact hPPa h
  | recVar => exact hPX h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, _, _, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, _, _, ha⟩
    · exact h.wn
    · exact (wn_inl wA wB (ih₁ ha)).back h
    · exact (wn_inr wA wB (ih₂ ha)).back h
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, _, _, ha, hb⟩
    · exact h.wn
    · exact (wn_pair wA wB (ih₁ ha) (ih₂ hb)).back h

theorem semPoly_mono (Q : PPolyDesc) (Pa X : Term) {PPa PPa' P₁ P₂ : Term → Prop}
    (hPa : ∀ t, PPa t → PPa' t)
    (himp : ∀ t, P₁ t → P₂ t) {t : Term} (h : SemPolyOpen Q Pa X PPa P₁ t) :
    SemPolyOpen Q Pa X PPa' P₂ t := by
  induction Q generalizing t with
  | void | unit => exact h
  | param => exact hPa _ h
  | recVar => exact himp _ h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl h
    · exact .inr (.inl ⟨A₀, B₀, a, h, wA, wB, cA, cB, ih₁ ha⟩)
    · exact .inr (.inr ⟨A₀, B₀, a, h, wA, wB, cA, cB, ih₂ ha⟩)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ih₁ ha, ih₂ hb⟩

theorem rename_lift_shift (ξ : Nat → Nat) (t : Term) :
    rename (liftRen ξ) (rename (· + 1) t) = rename (· + 1) (rename ξ t) := by
  rw [rename_rename, rename_rename]; rfl

theorem semPoly_rename (Q : PPolyDesc) (Pa X : Term) (ξ : Nat → Nat)
    {PPa PPa' P₁ P₂ : Term → Prop}
    (hPa : ∀ t, PPa t → PPa' (rename ξ t))
    (himp : ∀ t, P₁ t → P₂ (rename ξ t)) {t : Term} (h : SemPolyOpen Q Pa X PPa P₁ t) :
    SemPolyOpen Q (rename ξ Pa) (rename ξ X) PPa' P₂ (rename ξ t) := by
  induction Q generalizing t with
  | void => exact WNe.rename ξ h
  | unit => exact h.elim (fun h => .inl (h.rename ξ)) (fun h => .inr (parSteps_rename ξ h))
  | param => exact hPa _ h
  | recVar => exact himp _ h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl (h.rename ξ)
    · exact .inr (.inl ⟨_, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename ξ,
        rename_interpPoly ξ Q₁ Pa X ▸ cA.rename ξ, rename_interpPoly ξ Q₂ Pa X ▸ cB.rename ξ,
        ih₁ ha⟩)
    · exact .inr (.inr ⟨_, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename ξ,
        rename_interpPoly ξ Q₁ Pa X ▸ cA.rename ξ, rename_interpPoly ξ Q₂ Pa X ▸ cB.rename ξ,
        ih₂ ha⟩)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.rename ξ)
    · refine .inr ⟨_, _, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename _,
        rename_interpPoly ξ Q₁ Pa X ▸ cA.rename ξ, ?_, ih₁ ha, ih₂ hb⟩
      have := cB.rename (liftRen ξ)
      rw [rename_lift_shift, rename_interpPoly] at this
      exact this

theorem semPoly_fwd (Q : PPolyDesc) (Pa X : Term) {PPa PX : Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t → PPa t')
    (hPX : ∀ {t t'}, ParSteps t t' → PX t → PX t') {t t' : Term} (hs : ParSteps t t')
    (h : SemPolyOpen Q Pa X PPa PX t) : SemPolyOpen Q Pa X PPa PX t' := by
  induction Q generalizing t t' with
  | void => exact WNe.fwd hs h
  | unit =>
    rcases h with h | h
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      have := parSteps_eq_of_isNf (t := .star) rfl h₁; subst this
      exact .inr h₂
  | param => exact hPPa hs h
  | recVar => exact hPX hs h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', a', rfl, sA, sB, sa⟩ := parSteps_inl_inv h₁
      exact .inr (.inl ⟨A', B', a', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA, (parSteps_to_conv sB).symm.trans cB, ih₁ sa ha⟩)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', a', rfl, sA, sB, sa⟩ := parSteps_inr_inv h₁
      exact .inr (.inr ⟨A', B', a', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA, (parSteps_to_conv sB).symm.trans cB, ih₂ sa ha⟩)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.fwd hs)
    · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
      obtain ⟨A', B', a', b', rfl, sA, sB, sa, sb⟩ := parSteps_pair_inv h₁
      exact .inr ⟨A', B', a', b', h₂, wA.fwd sA, wB.fwd sB,
        (parSteps_to_conv sA).symm.trans cA, (parSteps_to_conv sB).symm.trans cB,
        ih₁ sa ha, ih₂ sb hb⟩

/-! ## Unit parameter predicate -/

/-- Open semantic predicate for the trivial parameter `.unitTy`. -/
def SemUnit (t : Term) : Prop := WNe t ∨ ParSteps t .star

theorem semUnit_back {t t' : Term} (hs : ParSteps t t') (h : SemUnit t') : SemUnit t :=
  h.elim (fun h => .inl (h.back hs)) (fun h => .inr (hs.trans h))

theorem semUnit_fwd {t t' : Term} (hs : ParSteps t t') (h : SemUnit t) : SemUnit t' := by
  rcases h with h | h
  · exact .inl (h.fwd hs)
  · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h hs
    have := parSteps_eq_of_isNf (t := .star) rfl h₁; subst this
    exact .inr h₂

theorem semUnit_ne {t : Term} (h : WNe t) : SemUnit t := .inl h

theorem semUnit_wn {t : Term} (h : SemUnit t) : WN t :=
  h.elim WNe.wn (fun h => WN.back h (wn_of_isNf rfl))

theorem semUnit_rename (ξ : Nat → Nat) {t : Term} (h : SemUnit t) : SemUnit (rename ξ t) :=
  h.elim (fun h => .inl (h.rename ξ)) (fun h => .inr (parSteps_rename ξ h))

/-! ## Inductive fixed points `box P Pa` -/

/-- Height-stratified open semantic predicate for `box P Pa`. -/
def SemBoxAtOpen (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) : Nat → Term → Prop
  | 0,     t => WNe t
  | h + 1, t =>
      WNe t ∨ ∃ Pb v, ParSteps t (.roll P Pb v) ∧ WN Pb ∧ Conv Pb Pa ∧
        SemPolyOpen P Pa (.box P Pa) PPa (SemBoxAtOpen P Pa PPa h) v

/-- Open semantic predicate for `box P Pa`. -/
def SemBoxOpen (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (t : Term) : Prop :=
  ∃ h, SemBoxAtOpen P Pa PPa h t

theorem semBoxAt_ne (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (h : Nat) {t : Term}
    (ht : WNe t) : SemBoxAtOpen P Pa PPa h t := by
  cases h with
  | zero => exact ht
  | succ _ => exact .inl ht

theorem semBoxAt_back (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (h : Nat) {t t' : Term}
    (hs : ParSteps t t') (ht : SemBoxAtOpen P Pa PPa h t') : SemBoxAtOpen P Pa PPa h t := by
  cases h with
  | zero => exact WNe.back hs ht
  | succ _ =>
    rcases ht with ht | ⟨Pb, v, hv, hw, hc, r⟩
    · exact .inl (ht.back hs)
    · exact .inr ⟨Pb, v, hs.trans hv, hw, hc, r⟩

theorem semBoxAt_wn (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t}, PPa t → WN t) (h : Nat) {t : Term}
    (ht : SemBoxAtOpen P Pa PPa h t) : WN t := by
  induction h generalizing t with
  | zero => exact WNe.wn ht
  | succ h ih =>
    rcases ht with ht | ⟨Pb, v, hv, hw, hc, r⟩
    · exact ht.wn
    · exact (wn_roll hw (semPoly_wn P Pa _ hPPa (fun h => ih h) r)).back hv

theorem semBoxAt_mono (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) {h₁ h₂ : Nat}
    (hle : h₁ ≤ h₂) {t : Term}
    (ht : SemBoxAtOpen P Pa PPa h₁ t) : SemBoxAtOpen P Pa PPa h₂ t := by
  induction h₁ generalizing h₂ t with
  | zero => exact semBoxAt_ne P Pa PPa h₂ ht
  | succ k₁ ih =>
    cases h₂ with
    | zero => exact absurd hle (Nat.not_succ_le_zero k₁)
    | succ k₂ =>
      rcases ht with ht | ⟨Pb, v, hv, hw, hc, r⟩
      · exact .inl ht
      · exact .inr ⟨Pb, v, hv, hw, hc,
          semPoly_mono P Pa _ (fun _ h => h) (fun _ h => ih (Nat.le_of_succ_le_succ hle) h) r⟩

theorem semBoxAt_rename (P : PPolyDesc) (Pa : Term) {PPa PPa' : Term → Prop} (ξ : Nat → Nat)
    (hPPa : ∀ t, PPa t → PPa' (rename ξ t)) (h : Nat) {t : Term}
    (ht : SemBoxAtOpen P Pa PPa h t) : SemBoxAtOpen P (rename ξ Pa) PPa' h (rename ξ t) := by
  induction h generalizing t with
  | zero => exact WNe.rename ξ ht
  | succ h ih =>
    rcases ht with ht | ⟨Pb, v, hv, hw, hc, r⟩
    · exact .inl (ht.rename ξ)
    · exact .inr ⟨_, _, parSteps_rename ξ hv, hw.rename ξ, hc.rename ξ,
        semPoly_rename P Pa (.box P Pa) ξ hPPa (fun _ h => ih h) r⟩

theorem semBox_ne (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) {t : Term} (ht : WNe t) :
    SemBoxOpen P Pa PPa t := ⟨0, ht⟩

theorem semBox_back (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) {t t' : Term}
    (hs : ParSteps t t') (ht : SemBoxOpen P Pa PPa t') : SemBoxOpen P Pa PPa t :=
  let ⟨h, ht⟩ := ht; ⟨h, semBoxAt_back P Pa PPa h hs ht⟩

theorem semBox_wn (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t}, PPa t → WN t) {t : Term} (ht : SemBoxOpen P Pa PPa t) : WN t :=
  let ⟨h, ht⟩ := ht; semBoxAt_wn P Pa hPPa h ht

theorem semBox_rename (P : PPolyDesc) (Pa : Term) {PPa PPa' : Term → Prop} (ξ : Nat → Nat)
    (hPPa : ∀ t, PPa t → PPa' (rename ξ t)) {t : Term} (ht : SemBoxOpen P Pa PPa t) :
    SemBoxOpen P (rename ξ Pa) PPa' (rename ξ t) :=
  let ⟨h, ht⟩ := ht; ⟨h, semBoxAt_rename P Pa ξ hPPa h ht⟩

theorem semPoly_semBox_bounded (P Q : PPolyDesc) (Pa : Term) {PPa : Term → Prop} {v : Term}
    (hv : SemPolyOpen Q Pa (.box P Pa) PPa (SemBoxOpen P Pa PPa) v) :
    ∃ h, SemPolyOpen Q Pa (.box P Pa) PPa (SemBoxAtOpen P Pa PPa h) v := by
  induction Q generalizing v with
  | void => exact ⟨0, hv⟩
  | unit => exact ⟨0, hv⟩
  | param => exact ⟨0, hv⟩
  | recVar => exact hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases hv with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨n, ha⟩ := ih₁ ha; exact ⟨n, .inr (.inl ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩)⟩
    · obtain ⟨n, ha⟩ := ih₂ ha; exact ⟨n, .inr (.inr ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩)⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases hv with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact ⟨0, .inl h⟩
    · obtain ⟨n₁, ha⟩ := ih₁ ha; obtain ⟨n₂, hb⟩ := ih₂ hb
      exact ⟨Nat.max n₁ n₂, .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB,
        semPoly_mono Q₁ Pa _ (fun _ h => h)
          (fun _ => semBoxAt_mono P Pa PPa (Nat.le_max_left n₁ n₂)) ha,
        semPoly_mono Q₂ Pa _ (fun _ h => h)
          (fun _ => semBoxAt_mono P Pa PPa (Nat.le_max_right n₁ n₂)) hb⟩⟩

theorem semBox_roll (P : PPolyDesc) {Pa Pb : Term} (PPa : Term → Prop) (hw : WN Pb)
    (hc : Conv Pb Pa) {v : Term}
    (hv : SemPolyOpen P Pa (.box P Pa) PPa (SemBoxOpen P Pa PPa) v) :
    SemBoxOpen P Pa PPa (.roll P Pb v) :=
  let ⟨h, hv⟩ := semPoly_semBox_bounded P P Pa hv; ⟨h + 1, .inr ⟨Pb, v, .refl _, hw, hc, hv⟩⟩

/-! ## Coinductive fixed points `nuBox P Pa` -/

/-- Depth-stratified open semantic predicate for `nuBox P Pa`. -/
def SemNuAtOpen (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) : Nat → Term → Prop
  | 0,     t => WN t
  | d + 1, t => WN t ∧
      SemPolyOpen P Pa (.nuBox P Pa) PPa (SemNuAtOpen P Pa PPa d) (.outNu P Pa t)

/-- Open semantic predicate for `nuBox P Pa`. -/
def SemNuOpen (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (t : Term) : Prop :=
  ∀ d, SemNuAtOpen P Pa PPa d t

theorem semNuAt_wn (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) (d : Nat) {t : Term}
    (ht : SemNuAtOpen P Pa PPa d t) : WN t := by
  cases d with
  | zero => exact ht
  | succ _ => exact ht.1

theorem semNuAt_back (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t' → PPa t) (d : Nat) {t t' : Term}
    (hs : ParSteps t t') (ht : SemNuAtOpen P Pa PPa d t') : SemNuAtOpen P Pa PPa d t := by
  induction d generalizing t t' with
  | zero => exact WN.back hs ht
  | succ d ih =>
    exact ⟨ht.1.back hs,
      semPoly_back P Pa _ hPPa (fun hs h => ih hs h)
        (parSteps_map (f := fun x => .outNu P Pa x) (ParRed.outNuCong (ParRed.refl _)) hs) ht.2⟩

theorem semNuAt_fwd (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') (d : Nat) {t t' : Term}
    (hs : ParSteps t t') (ht : SemNuAtOpen P Pa PPa d t) : SemNuAtOpen P Pa PPa d t' := by
  induction d generalizing t t' with
  | zero => exact WN.fwd hs ht
  | succ d ih =>
    exact ⟨ht.1.fwd hs,
      semPoly_fwd P Pa _ hPPa (fun hs h => ih hs h)
        (parSteps_map (f := fun x => .outNu P Pa x) (ParRed.outNuCong (ParRed.refl _)) hs) ht.2⟩

theorem semNuAt_ne (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop} (hPa : WN Pa)
    (hPPa : ∀ {t}, WNe t → PPa t) (d : Nat) {t : Term} (ht : WNe t) :
    SemNuAtOpen P Pa PPa d t := by
  induction d generalizing t with
  | zero => exact ht.wn
  | succ d ih =>
    exact ⟨ht.wn, semPoly_ne P Pa _ hPPa (fun h => ih h) (wne_outNu hPa ht)⟩

theorem semNuAt_rename (P : PPolyDesc) (Pa : Term) {PPa PPa' : Term → Prop} (ξ : Nat → Nat)
    (hPPa : ∀ t, PPa t → PPa' (rename ξ t)) (d : Nat) {t : Term}
    (ht : SemNuAtOpen P Pa PPa d t) : SemNuAtOpen P (rename ξ Pa) PPa' d (rename ξ t) := by
  induction d generalizing t with
  | zero => exact WN.rename ξ ht
  | succ d ih =>
    exact ⟨ht.1.rename ξ, semPoly_rename P Pa (.nuBox P Pa) ξ hPPa (fun _ h => ih h) ht.2⟩

theorem semNu_wn (P : PPolyDesc) (Pa : Term) (PPa : Term → Prop) {t : Term}
    (ht : SemNuOpen P Pa PPa t) : WN t := ht 0

theorem semNu_back (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t' → PPa t) {t t' : Term} (hs : ParSteps t t')
    (ht : SemNuOpen P Pa PPa t') : SemNuOpen P Pa PPa t :=
  fun d => semNuAt_back P Pa hPPa d hs (ht d)

theorem semNu_ne (P : PPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPa : WN Pa) (hPPa : ∀ {t}, WNe t → PPa t) {t : Term} (ht : WNe t) :
    SemNuOpen P Pa PPa t :=
  fun d => semNuAt_ne P Pa hPa hPPa d ht

theorem semNu_rename (P : PPolyDesc) (Pa : Term) {PPa PPa' : Term → Prop} (ξ : Nat → Nat)
    (hPPa : ∀ t, PPa t → PPa' (rename ξ t)) {t : Term} (ht : SemNuOpen P Pa PPa t) :
    SemNuOpen P (rename ξ Pa) PPa' (rename ξ t) := fun d => semNuAt_rename P Pa ξ hPPa d (ht d)

/-- A layer that is semantic at every depth is semantic for the full coinductive predicate. -/
theorem semPoly_forall (P Q : PPolyDesc) (Pa X : Term) {PPa : Term → Prop}
    (hB : ∀ {t t'}, ParSteps t t' → PPa t' → PPa t)
    (hF : ∀ {t t'}, ParSteps t t' → PPa t → PPa t') {v : Term}
    (hv : ∀ d, SemPolyOpen Q Pa X PPa (SemNuAtOpen P Pa PPa d) v) :
    SemPolyOpen Q Pa X PPa (SemNuOpen P Pa PPa) v := by
  induction Q generalizing v with
  | void => exact hv 0
  | unit => exact hv 0
  | param => exact hv 0
  | recVar => exact hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases hv 0 with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, _⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, _⟩
    · exact .inl h
    · refine .inr (.inl ⟨A₀, B₀, a, h, wA, wB, cA, cB, ih₁ fun d => ?_⟩)
      rcases hv d with h' | ⟨A₁, B₁, a', h', _, _, _, _, ha'⟩ | ⟨A₁, B₁, a', h', _⟩
      · exact (h'.not_canon h rfl).elim
      · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h h'
        obtain ⟨_, _, a₁, rfl, _, _, s₁⟩ := parSteps_inl_inv h₁
        obtain ⟨_, _, a₂, he, _, _, s₂⟩ := parSteps_inl_inv h₂
        cases he
        exact semPoly_back Q₁ Pa X hB (fun hs h => semNuAt_back P Pa hB d hs h) s₁
          (semPoly_fwd Q₁ Pa X hF (fun hs h => semNuAt_fwd P Pa hF d hs h) s₂ ha')
      · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h h'
        obtain ⟨_, _, _, rfl, _⟩ := parSteps_inl_inv h₁
        obtain ⟨_, _, _, he, _⟩ := parSteps_inr_inv h₂
        cases he
    · refine .inr (.inr ⟨A₀, B₀, a, h, wA, wB, cA, cB, ih₂ fun d => ?_⟩)
      rcases hv d with h' | ⟨A₁, B₁, a', h', _⟩ | ⟨A₁, B₁, a', h', _, _, _, _, ha'⟩
      · exact (h'.not_canon h rfl).elim
      · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h h'
        obtain ⟨_, _, _, rfl, _⟩ := parSteps_inr_inv h₁
        obtain ⟨_, _, _, he, _⟩ := parSteps_inl_inv h₂
        cases he
      · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h h'
        obtain ⟨_, _, a₁, rfl, _, _, s₁⟩ := parSteps_inr_inv h₁
        obtain ⟨_, _, a₂, he, _, _, s₂⟩ := parSteps_inr_inv h₂
        cases he
        exact semPoly_back Q₂ Pa X hB (fun hs h => semNuAt_back P Pa hB d hs h) s₁
          (semPoly_fwd Q₂ Pa X hF (fun hs h => semNuAt_fwd P Pa hF d hs h) s₂ ha')
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases hv 0 with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, _, _⟩
    · exact .inl h
    · have key : ∀ d, SemPolyOpen Q₁ Pa X PPa (SemNuAtOpen P Pa PPa d) a ∧
          SemPolyOpen Q₂ Pa X PPa (SemNuAtOpen P Pa PPa d) b := by
        intro d
        rcases hv d with h' | ⟨A₁, B₁, a', b', h', _, _, _, _, ha', hb'⟩
        · exact (h'.not_canon h rfl).elim
        · obtain ⟨u, h₁, h₂⟩ := parSteps_confluence h h'
          obtain ⟨_, _, a₁, b₁, rfl, _, _, sa₁, sb₁⟩ := parSteps_pair_inv h₁
          obtain ⟨_, _, a₂, b₂, he, _, _, sa₂, sb₂⟩ := parSteps_pair_inv h₂
          cases he
          exact ⟨semPoly_back Q₁ Pa X hB (fun hs h => semNuAt_back P Pa hB d hs h) sa₁
              (semPoly_fwd Q₁ Pa X hF (fun hs h => semNuAt_fwd P Pa hF d hs h) sa₂ ha'),
            semPoly_back Q₂ Pa X hB (fun hs h => semNuAt_back P Pa hB d hs h) sb₁
              (semPoly_fwd Q₂ Pa X hF (fun hs h => semNuAt_fwd P Pa hF d hs h) sb₂ hb')⟩
      exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ih₁ fun d => (key d).1, ih₂ fun d => (key d).2⟩


/-! ## Indexed inductive families `ibox I D Pa idx` -/

/-- Open semantic predicate for `interpIPoly I D_root D Pa env`, with `PPa` interpreting the
parameter, `PX idx` the recursive position at index `idx` and `PC Q` the constant positions
`constBox Q`. -/
def SemIPolyOpen (I : PPolyDesc) (D_root : IPolyDesc) (PC : PPolyDesc → Term → Prop) :
    IPolyDesc → (Pa : Term) → List Term → (PPa : Term → Prop) → (Term → Term → Prop) →
      Term → Prop
  | .void, _, _, _, _, t => WNe t
  | .unit, _, _, _, _, t => WNe t ∨ ParSteps t .star
  | .constBox Q, _, _, _, _, t => PC Q t
  | .param, _, _, PPa, _, t => PPa t
  | .recVar idx, _, env, _, PX, t => PX (evalPolyValExpr env I idx) t
  | .existsIdx P_k D, Pa, env, PPa, PX, t =>
      WNe t ∨
      ∃ A₀ B₀ k v, ParSteps t (.pair .zero A₀ B₀ k v) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (.box P_k .unitTy) ∧
        Conv B₀ (interpIPoly I D_root D (rename (· + 1) Pa) (.var 0 :: shiftEnv 1 env)) ∧
        PC P_k k ∧ SemIPolyOpen I D_root PC D Pa (k :: env) PPa PX v
  | .guardEq lhs rhs D, Pa, env, PPa, PX, t =>
      WNe t ∨
      ∃ A₀ B₀ e v, ParSteps t (.pair .zero A₀ B₀ e v) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (.eqTy (.box I .unitTy) (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs)) ∧
        Conv B₀ (interpIPoly I D_root D (rename (· + 1) Pa) (shiftEnv 1 env)) ∧
        SemEqOpen (evalPolyValExpr env I lhs) (evalPolyValExpr env I rhs) e ∧
        SemIPolyOpen I D_root PC D Pa env PPa PX v
  | .sum D₁ D₂, Pa, env, PPa, PX, t =>
      WNe t ∨
      (∃ A₀ B₀ a, ParSteps t (.inl A₀ B₀ a) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (interpIPoly I D_root D₁ Pa env) ∧ Conv B₀ (interpIPoly I D_root D₂ Pa env) ∧
        SemIPolyOpen I D_root PC D₁ Pa env PPa PX a) ∨
      (∃ A₀ B₀ b, ParSteps t (.inr A₀ B₀ b) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (interpIPoly I D_root D₁ Pa env) ∧ Conv B₀ (interpIPoly I D_root D₂ Pa env) ∧
        SemIPolyOpen I D_root PC D₂ Pa env PPa PX b)
  | .prod D₁ D₂, Pa, env, PPa, PX, t =>
      WNe t ∨
      (∃ A₀ B₀ a b, ParSteps t (.pair .one A₀ B₀ a b) ∧ WN A₀ ∧ WN B₀ ∧
        Conv A₀ (interpIPoly I D_root D₁ Pa env) ∧
        Conv B₀ (rename (· + 1) (interpIPoly I D_root D₂ Pa env)) ∧
        SemIPolyOpen I D_root PC D₁ Pa env PPa PX a ∧
        SemIPolyOpen I D_root PC D₂ Pa env PPa PX b)

section IPoly
variable {I : PPolyDesc} {D_root : IPolyDesc} {PC : PPolyDesc → Term → Prop}

theorem semIPoly_back (hPC : ∀ {Q t t'}, ParSteps t t' → PC Q t' → PC Q t)
    (D : IPolyDesc) (Pa : Term) (env : List Term) {PPa : Term → Prop} {PX : Term → Term → Prop}
    (hPPa : ∀ {t t'}, ParSteps t t' → PPa t' → PPa t)
    (hPX : ∀ {i t t'}, ParSteps t t' → PX i t' → PX i t) {t t' : Term} (hs : ParSteps t t')
    (h : SemIPolyOpen I D_root PC D Pa env PPa PX t') :
    SemIPolyOpen I D_root PC D Pa env PPa PX t := by
  cases D with
  | void => exact WNe.back hs h
  | unit => exact h.elim (fun h => .inl (h.back hs)) (fun h => .inr (hs.trans h))
  | constBox Q => exact hPC hs h
  | param => exact hPPa hs h
  | recVar idx => exact hPX hs h
  | existsIdx P_k D =>
    rcases h with h | ⟨A₀, B₀, a, b, h, r⟩
    · exact .inl (h.back hs)
    · exact .inr ⟨A₀, B₀, a, b, hs.trans h, r⟩
  | guardEq lhs rhs D =>
    rcases h with h | ⟨A₀, B₀, a, b, h, r⟩
    · exact .inl (h.back hs)
    · exact .inr ⟨A₀, B₀, a, b, hs.trans h, r⟩
  | sum D₁ D₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, r⟩ | ⟨A₀, B₀, a, h, r⟩
    · exact .inl (h.back hs)
    · exact .inr (.inl ⟨A₀, B₀, a, hs.trans h, r⟩)
    · exact .inr (.inr ⟨A₀, B₀, a, hs.trans h, r⟩)
  | prod D₁ D₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, r⟩
    · exact .inl (h.back hs)
    · exact .inr ⟨A₀, B₀, a, b, hs.trans h, r⟩

theorem semIPoly_ne (hPC : ∀ {Q t}, WNe t → PC Q t)
    (D : IPolyDesc) (Pa : Term) (env : List Term) {PPa : Term → Prop} {PX : Term → Term → Prop}
    (hPPa : ∀ {t}, WNe t → PPa t)
    (hPX : ∀ {i t}, WNe t → PX i t) {t : Term} (h : WNe t) :
    SemIPolyOpen I D_root PC D Pa env PPa PX t := by
  cases D with
  | void => exact h
  | constBox Q => exact hPC h
  | param => exact hPPa h
  | recVar idx => exact hPX h
  | unit | existsIdx _ _ | guardEq _ _ _ | sum _ _ | prod _ _ => exact .inl h

theorem semIPoly_wn (hPC : ∀ {Q t}, PC Q t → WN t)
    (D : IPolyDesc) (Pa : Term) (env : List Term) {PPa : Term → Prop} {PX : Term → Term → Prop}
    (hPPa : ∀ {t}, PPa t → WN t)
    (hPX : ∀ {i t}, PX i t → WN t) {t : Term}
    (h : SemIPolyOpen I D_root PC D Pa env PPa PX t) : WN t := by
  induction D generalizing t env with
  | void => exact WNe.wn h
  | unit => exact h.elim WNe.wn (fun h => WN.back h (wn_of_isNf rfl))
  | constBox Q => exact hPC h
  | param => exact hPPa h
  | recVar idx => exact hPX h
  | existsIdx P_k D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, _, _, ha, hb⟩
    · exact h.wn
    · exact (wn_pair wA wB (hPC ha) (ih _ hb)).back h
  | guardEq lhs rhs D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, _, _, ha, hb⟩
    · exact h.wn
    · exact (wn_pair wA wB (semEq_wn ha) (ih _ hb)).back h
  | sum D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, _, _, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, _, _, ha⟩
    · exact h.wn
    · exact (wn_inl wA wB (ih₁ _ ha)).back h
    · exact (wn_inr wA wB (ih₂ _ ha)).back h
  | prod D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, _, _, ha, hb⟩
    · exact h.wn
    · exact (wn_pair wA wB (ih₁ _ ha) (ih₂ _ hb)).back h

theorem semIPoly_mono (D : IPolyDesc) (Pa : Term) (env : List Term)
    {PPa PPa' : Term → Prop} {P₁ P₂ : Term → Term → Prop}
    (hPa : ∀ t, PPa t → PPa' t)
    (himp : ∀ i t, P₁ i t → P₂ i t) {t : Term}
    (h : SemIPolyOpen I D_root PC D Pa env PPa P₁ t) :
    SemIPolyOpen I D_root PC D Pa env PPa' P₂ t := by
  induction D generalizing t env with
  | void | unit | constBox _ => exact h
  | param => exact hPa _ h
  | recVar idx => exact himp _ _ h
  | existsIdx P_k D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, ih _ hb⟩
  | guardEq lhs rhs D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, ih _ hb⟩
  | sum D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl h
    · exact .inr (.inl ⟨A₀, B₀, a, h, wA, wB, cA, cB, ih₁ _ ha⟩)
    · exact .inr (.inr ⟨A₀, B₀, a, h, wA, wB, cA, cB, ih₂ _ ha⟩)
  | prod D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ih₁ _ ha, ih₂ _ hb⟩

theorem semIPoly_rename (ξ : Nat → Nat) (hPC : ∀ {Q t}, PC Q t → PC Q (rename ξ t))
    (D : IPolyDesc) (Pa : Term) (env : List Term) {PPa PPa' : Term → Prop}
    {P₁ P₂ : Term → Term → Prop}
    (hPa : ∀ t, PPa t → PPa' (rename ξ t))
    (himp : ∀ i t, P₁ i t → P₂ (rename ξ i) (rename ξ t)) {t : Term}
    (h : SemIPolyOpen I D_root PC D Pa env PPa P₁ t) :
    SemIPolyOpen I D_root PC D (rename ξ Pa) (env.map (rename ξ)) PPa' P₂ (rename ξ t) := by
  induction D generalizing t env with
  | void => exact WNe.rename ξ h
  | unit => exact h.elim (fun h => .inl (h.rename ξ)) (fun h => .inr (parSteps_rename ξ h))
  | constBox Q => exact hPC h
  | param => exact hPa _ h
  | recVar idx =>
    have := himp _ _ h
    rw [rename_evalPolyValExpr] at this
    exact this
  | existsIdx P_k D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.rename ξ)
    · refine .inr ⟨_, _, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename _, ?_, ?_,
        hPC ha, ih _ hb⟩
      · have := cA.rename ξ
        simpa only [rename] using this
      · have := cB.rename (liftRen ξ)
        rw [rename_interpIPoly, rename_lift_shift] at this
        have e := shiftEnv_map_rename 1 ξ env
        simp only [liftRenN] at e
        simpa only [List.map, e, rename, liftRen] using this
  | guardEq lhs rhs D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.rename ξ)
    · refine .inr ⟨_, _, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename _, ?_, ?_, ?_,
        ih _ hb⟩
      · have := cA.rename ξ
        simpa only [rename, rename_evalPolyValExpr] using this
      · have := cB.rename (liftRen ξ)
        rw [rename_interpIPoly, rename_lift_shift] at this
        have e := shiftEnv_map_rename 1 ξ env
        simp only [liftRenN] at e
        rw [e] at this; exact this
      · have := semEq_rename ξ ha
        simpa only [rename_evalPolyValExpr] using this
  | sum D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl (h.rename ξ)
    · exact .inr (.inl ⟨_, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename ξ,
        rename_interpIPoly ξ I D_root D₁ Pa env ▸ cA.rename ξ,
        rename_interpIPoly ξ I D_root D₂ Pa env ▸ cB.rename ξ, ih₁ _ ha⟩)
    · exact .inr (.inr ⟨_, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename ξ,
        rename_interpIPoly ξ I D_root D₁ Pa env ▸ cA.rename ξ,
        rename_interpIPoly ξ I D_root D₂ Pa env ▸ cB.rename ξ, ih₂ _ ha⟩)
  | prod D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl (h.rename ξ)
    · refine .inr ⟨_, _, _, _, parSteps_rename ξ h, wA.rename ξ, wB.rename _,
        rename_interpIPoly ξ I D_root D₁ Pa env ▸ cA.rename ξ, ?_, ih₁ _ ha, ih₂ _ hb⟩
      have := cB.rename (liftRen ξ)
      rw [rename_lift_shift, rename_interpIPoly] at this
      exact this

end IPoly

/-- Boxed index/constant positions: `box Q .unitTy`. -/
abbrev SemBoxU (Q : PPolyDesc) (t : Term) : Prop := SemBoxOpen Q .unitTy SemUnit t

/-- Height-stratified open semantic predicate for `ibox I D Pa idx`. -/
def SemIBoxAtOpen (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) :
    Nat → Term → Term → Prop
  | 0,     _, t => WNe t
  | h + 1, i, t =>
      WNe t ∨ ∃ Pb i' v, ParSteps t (.iroll I D Pb i' v) ∧ WN Pb ∧ Conv Pb Pa ∧ Conv i' i ∧
        SemBoxU I i' ∧
        SemIPolyOpen I D SemBoxU D Pa [i'] PPa (SemIBoxAtOpen I D Pa PPa h) v

/-- Open semantic predicate for `ibox I D Pa idx`. -/
def SemIBoxOpen (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop)
    (i t : Term) : Prop :=
  ∃ h, SemIBoxAtOpen I D Pa PPa h i t

theorem semBoxU_wn (Q : PPolyDesc) {t : Term} (h : SemBoxU Q t) : WN t :=
  semBox_wn Q _ semUnit_wn h

theorem semBoxU_back (Q : PPolyDesc) {t t' : Term} (hs : ParSteps t t') (h : SemBoxU Q t') :
    SemBoxU Q t := semBox_back Q _ _ hs h

theorem semBoxU_ne (Q : PPolyDesc) {t : Term} (h : WNe t) : SemBoxU Q t := semBox_ne Q _ _ h

theorem semBoxU_rename (Q : PPolyDesc) (ξ : Nat → Nat) {t : Term} (h : SemBoxU Q t) :
    SemBoxU Q (rename ξ t) :=
  semBox_rename Q _ ξ (fun _ h => semUnit_rename ξ h) h

theorem semIBoxAt_ne (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) (h : Nat)
    {i t : Term} (ht : WNe t) : SemIBoxAtOpen I D Pa PPa h i t := by
  cases h with
  | zero => exact ht
  | succ _ => exact .inl ht

theorem semIBoxAt_back (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) (h : Nat)
    {i t t' : Term} (hs : ParSteps t t') (ht : SemIBoxAtOpen I D Pa PPa h i t') :
    SemIBoxAtOpen I D Pa PPa h i t := by
  cases h with
  | zero => exact WNe.back hs ht
  | succ _ =>
    rcases ht with ht | ⟨Pb, i', v, hv, hw, hcp, c, hi, r⟩
    · exact .inl (ht.back hs)
    · exact .inr ⟨Pb, i', v, hs.trans hv, hw, hcp, c, hi, r⟩

theorem semIBoxAt_conv (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) (h : Nat)
    {i j t : Term} (hc : Conv i j) (ht : SemIBoxAtOpen I D Pa PPa h i t) :
    SemIBoxAtOpen I D Pa PPa h j t := by
  cases h with
  | zero => exact ht
  | succ _ =>
    rcases ht with ht | ⟨Pb, i', v, hv, hw, hcp, c, hi, r⟩
    · exact .inl ht
    · exact .inr ⟨Pb, i', v, hv, hw, hcp, c.trans hc, hi, r⟩

theorem semIBoxAt_wn (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t}, PPa t → WN t) (h : Nat) {i t : Term}
    (ht : SemIBoxAtOpen I D Pa PPa h i t) : WN t := by
  induction h generalizing i t with
  | zero => exact WNe.wn ht
  | succ h ih =>
    rcases ht with ht | ⟨Pb, i', v, hv, hw, _, _, hi, r⟩
    · exact ht.wn
    · exact (wn_iroll hw (semBoxU_wn I hi)
        (semIPoly_wn (fun h => semBoxU_wn _ h) D Pa _ hPPa (fun h => ih h) r)).back hv

theorem semIBoxAt_mono (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop)
    {h₁ h₂ : Nat} (hle : h₁ ≤ h₂)
    {i t : Term} (ht : SemIBoxAtOpen I D Pa PPa h₁ i t) : SemIBoxAtOpen I D Pa PPa h₂ i t := by
  induction h₁ generalizing h₂ i t with
  | zero => exact semIBoxAt_ne I D Pa PPa h₂ ht
  | succ k₁ ih =>
    cases h₂ with
    | zero => exact absurd hle (Nat.not_succ_le_zero k₁)
    | succ k₂ =>
      rcases ht with ht | ⟨Pb, i', v, hv, hw, hcp, c, hi, r⟩
      · exact .inl ht
      · exact .inr ⟨Pb, i', v, hv, hw, hcp, c, hi,
          semIPoly_mono D Pa _ (fun _ h => h)
            (fun _ _ h => ih (Nat.le_of_succ_le_succ hle) h) r⟩

theorem semIBoxAt_rename (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) {PPa PPa' : Term → Prop}
    (ξ : Nat → Nat) (hPPa : ∀ t, PPa t → PPa' (rename ξ t)) (h : Nat) {i t : Term}
    (ht : SemIBoxAtOpen I D Pa PPa h i t) :
    SemIBoxAtOpen I D (rename ξ Pa) PPa' h (rename ξ i) (rename ξ t) := by
  induction h generalizing i t with
  | zero => exact WNe.rename ξ ht
  | succ h ih =>
    rcases ht with ht | ⟨Pb, i', v, hv, hw, hcp, c, hi, r⟩
    · exact .inl (ht.rename ξ)
    · exact .inr ⟨_, _, _, parSteps_rename ξ hv, hw.rename ξ, hcp.rename ξ, c.rename ξ,
        semBoxU_rename I ξ hi,
        semIPoly_rename ξ (fun h => semBoxU_rename _ ξ h) D Pa [i'] hPPa (fun _ _ h => ih h) r⟩

theorem semIBox_ne (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) {i t : Term}
    (ht : WNe t) : SemIBoxOpen I D Pa PPa i t := ⟨0, ht⟩

theorem semIBox_back (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) {i t t' : Term}
    (hs : ParSteps t t') (ht : SemIBoxOpen I D Pa PPa i t') : SemIBoxOpen I D Pa PPa i t :=
  let ⟨h, ht⟩ := ht; ⟨h, semIBoxAt_back I D Pa PPa h hs ht⟩

theorem semIBox_wn (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) {PPa : Term → Prop}
    (hPPa : ∀ {t}, PPa t → WN t) {i t : Term} (ht : SemIBoxOpen I D Pa PPa i t) : WN t :=
  let ⟨h, ht⟩ := ht; semIBoxAt_wn I D Pa hPPa h ht

theorem semIBox_conv (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) (PPa : Term → Prop) {i j t : Term}
    (hc : Conv i j) (ht : SemIBoxOpen I D Pa PPa i t) : SemIBoxOpen I D Pa PPa j t :=
  let ⟨h, ht⟩ := ht; ⟨h, semIBoxAt_conv I D Pa PPa h hc ht⟩

theorem semIBox_rename (I : PPolyDesc) (D : IPolyDesc) (Pa : Term) {PPa PPa' : Term → Prop}
    (ξ : Nat → Nat) (hPPa : ∀ t, PPa t → PPa' (rename ξ t)) {i t : Term}
    (ht : SemIBoxOpen I D Pa PPa i t) :
    SemIBoxOpen I D (rename ξ Pa) PPa' (rename ξ i) (rename ξ t) :=
  let ⟨h, ht⟩ := ht; ⟨h, semIBoxAt_rename I D Pa ξ hPPa h ht⟩

/-! ## Invariance under conversion of the parameter -/

theorem semPoly_conv (Q : PPolyDesc) {Pa Pa' X X' : Term} {PPa PPa' PX PX' : Term → Prop}
    (hPa : Conv Pa Pa') (hX : Conv X X')
    (hP : ∀ t, PPa t → PPa' t) (himp : ∀ t, PX t → PX' t) {t : Term}
    (h : SemPolyOpen Q Pa X PPa PX t) : SemPolyOpen Q Pa' X' PPa' PX' t := by
  induction Q generalizing t with
  | void | unit => exact h
  | param => exact hP _ h
  | recVar => exact himp _ h
  | sum Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl h
    · exact .inr (.inl ⟨A₀, B₀, a, h, wA, wB, cA.trans (Conv.interpPoly Q₁ hPa hX),
        cB.trans (Conv.interpPoly Q₂ hPa hX), ih₁ ha⟩)
    · exact .inr (.inr ⟨A₀, B₀, a, h, wA, wB, cA.trans (Conv.interpPoly Q₁ hPa hX),
        cB.trans (Conv.interpPoly Q₂ hPa hX), ih₂ ha⟩)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA.trans (Conv.interpPoly Q₁ hPa hX),
        cB.trans (Conv.rename _ (Conv.interpPoly Q₂ hPa hX)), ih₁ ha, ih₂ hb⟩

theorem semBoxAt_conv (P : PPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) :
    ∀ (h : Nat) {t : Term}, SemBoxAtOpen P Pa PPa h t → SemBoxAtOpen P Pa' PPa' h t
  | 0, _, h => h
  | n + 1, _, ht => by
    rcases ht with ht | ⟨Pb, v, hv, hw, hc, r⟩
    · exact .inl ht
    · exact .inr ⟨Pb, v, hv, hw, hc.trans hPa,
        semPoly_conv P hPa (Conv.box_cong P hPa) hP (fun _ x => semBoxAt_conv P hPa hP n x) r⟩

theorem semBox_conv (P : PPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) {t : Term}
    (ht : SemBoxOpen P Pa PPa t) : SemBoxOpen P Pa' PPa' t :=
  let ⟨h, ht⟩ := ht; ⟨h, semBoxAt_conv P hPa hP h ht⟩

theorem semNuAt_congr (P : PPolyDesc) {Pa : Term} {PPa PPa' : Term → Prop}
    (hP : ∀ t, PPa t → PPa' t) :
    ∀ (d : Nat) {t : Term}, SemNuAtOpen P Pa PPa d t → SemNuAtOpen P Pa PPa' d t
  | 0, _, h => h
  | d + 1, _, ht =>
    ⟨ht.1, semPoly_mono P Pa _ hP (fun _ h => semNuAt_congr P hP d h) ht.2⟩

theorem semNu_congr (P : PPolyDesc) {Pa : Term} {PPa PPa' : Term → Prop}
    (hP : ∀ t, PPa t → PPa' t) {t : Term}
    (ht : SemNuOpen P Pa PPa t) : SemNuOpen P Pa PPa' t :=
  fun d => semNuAt_congr P hP d (ht d)

theorem semIPoly_conv {I : PPolyDesc} {D_root : IPolyDesc} {PC : PPolyDesc → Term → Prop}
    (D : IPolyDesc) {Pa Pa' : Term} (env : List Term) {PPa PPa' : Term → Prop}
    {PX PX' : Term → Term → Prop} (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t)
    (himp : ∀ i t, PX i t → PX' i t) {t : Term}
    (h : SemIPolyOpen I D_root PC D Pa env PPa PX t) :
    SemIPolyOpen I D_root PC D Pa' env PPa' PX' t := by
  induction D generalizing t env with
  | void | unit | constBox _ => exact h
  | param => exact hP _ h
  | recVar idx => exact himp _ _ h
  | existsIdx P_k D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA,
        cB.trans (Conv.interpIPoly_param I D_root _ _ (hPa.rename _)), ha, ih _ hb⟩
  | guardEq lhs rhs D ih =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB, cA,
        cB.trans (Conv.interpIPoly_param I D_root _ _ (hPa.rename _)), ha, ih _ hb⟩
  | sum D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩ | ⟨A₀, B₀, a, h, wA, wB, cA, cB, ha⟩
    · exact .inl h
    · exact .inr (.inl ⟨A₀, B₀, a, h, wA, wB,
        cA.trans (Conv.interpIPoly_param I D_root _ _ hPa),
        cB.trans (Conv.interpIPoly_param I D_root _ _ hPa), ih₁ _ ha⟩)
    · exact .inr (.inr ⟨A₀, B₀, a, h, wA, wB,
        cA.trans (Conv.interpIPoly_param I D_root _ _ hPa),
        cB.trans (Conv.interpIPoly_param I D_root _ _ hPa), ih₂ _ ha⟩)
  | prod D₁ D₂ ih₁ ih₂ =>
    rcases h with h | ⟨A₀, B₀, a, b, h, wA, wB, cA, cB, ha, hb⟩
    · exact .inl h
    · exact .inr ⟨A₀, B₀, a, b, h, wA, wB,
        cA.trans (Conv.interpIPoly_param I D_root _ _ hPa),
        cB.trans (Conv.rename _ (Conv.interpIPoly_param I D_root _ _ hPa)), ih₁ _ ha, ih₂ _ hb⟩

theorem semIBoxAt_convP (I : PPolyDesc) (D : IPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) :
    ∀ (h : Nat) {i t : Term}, SemIBoxAtOpen I D Pa PPa h i t → SemIBoxAtOpen I D Pa' PPa' h i t
  | 0, _, _, h => h
  | n + 1, _, _, ht => by
    rcases ht with ht | ⟨Pb, i', v, hv, hw, hcp, c, hi, r⟩
    · exact .inl ht
    · exact .inr ⟨Pb, i', v, hv, hw, hcp.trans hPa, c, hi,
        semIPoly_conv D _ hPa hP (fun _ _ x => semIBoxAt_convP I D hPa hP n x) r⟩

theorem semIBox_convP (I : PPolyDesc) (D : IPolyDesc) {Pa Pa' : Term} {PPa PPa' : Term → Prop}
    (hPa : Conv Pa Pa') (hP : ∀ t, PPa t → PPa' t) {i t : Term}
    (ht : SemIBoxOpen I D Pa PPa i t) : SemIBoxOpen I D Pa' PPa' i t :=
  let ⟨h, ht⟩ := ht; ⟨h, semIBoxAt_convP I D hPa hP h ht⟩

end DisplayedSelf.Core.OpenNorm
