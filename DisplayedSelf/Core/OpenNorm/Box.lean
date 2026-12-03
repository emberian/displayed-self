/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Poly

/-!
# Semantics of dependent induction `indBox` over open terms
-/

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## Kripke instantiation substitutions -/

/-- The substitution instantiating one bound variable by `a` after renaming by `ξ`. -/
def kσ (ξ : Nat → Nat) (a : Term) : Nat → Term := consSub a (fun i => .var (ξ i))

theorem kσ_zero (ξ : Nat → Nat) (a : Term) : kσ ξ a 0 = a := rfl

theorem subst0_ren (ξ : Nat → Nat) (a t : Term) :
    subst0 a (rename (liftRen ξ) t) = psubst (kσ ξ a) t := by
  simp only [subst0]; rw [psubst_rename]; apply psubst_ext; intro i; cases i <;> rfl

theorem psubst_kσ_shift (ξ : Nat → Nat) (a t : Term) :
    psubst (kσ ξ a) (rename (· + 1) t) = rename ξ t := by
  rw [psubst_rename, rename_eq_psubst]; exact psubst_ext t (fun _ => rfl)

theorem psubst_kσ_ren (ξ ζ : Nat → Nat) (a t : Term) :
    psubst (kσ ξ a) (rename (liftRen ζ) t) = psubst (kσ (fun i => ξ (ζ i)) a) t := by
  rw [psubst_rename]; apply psubst_ext; intro i; cases i <;> rfl

theorem psubst_shiftN {θ : Nat → Term} {ζ : Nat → Nat} (n : Nat)
    (h : ∀ i, θ (i + n) = .var (ζ i)) (t : Term) :
    psubst θ (rename (· + n) t) = rename ζ t := by
  rw [psubst_rename, rename_eq_psubst]; exact psubst_ext t h

theorem psubst_shiftN_lift {θ : Nat → Term} {ζ : Nat → Nat} (n : Nat)
    (h : ∀ i, θ (i + n) = .var (ζ i)) (t : Term) :
    psubst (liftSub θ) (rename (liftRen (· + n)) t) = rename (liftRen ζ) t := by
  rw [psubst_rename, rename_eq_psubst]; apply psubst_ext; intro i
  cases i with
  | zero => rfl
  | succ j =>
    show rename (· + 1) (θ (j + n)) = _
    rw [h]; rfl

theorem psubst_allPoly_shift {θ : Nat → Term} {ζ : Nat → Nat} (Q : PPolyDesc) (n k : Nat)
    (h : ∀ i, θ (i + n) = .var (ζ i)) (Pa X M : Term) :
    psubst θ (allPoly Q (rename (· + n) Pa) (rename (· + n) X) (rename (liftRen (· + n)) M) (.var k)) =
      allPoly Q (rename ζ Pa) (rename ζ X) (rename (liftRen ζ) M) (θ k) := by
  rw [psubst_allPoly, psubst_shiftN n h, psubst_shiftN n h, psubst_shiftN_lift n h]; rfl

/-! ## Existence helpers -/

section Helpers
variable {l : Nat}

theorem ex_rename {T : Term} (h : ∃ P, KInterpLevel l T P) (ξ : Nat → Nat) :
    ∃ P, KInterpLevel l (rename ξ T) P :=
  let ⟨_, h⟩ := h; let ⟨P', h', _⟩ := kinterpLevel_rename l h ξ; ⟨P', h'⟩

theorem ex_wn {T : Term} (h : ∃ P, KInterpLevel l T P) : WN T :=
  let ⟨_, h⟩ := h; kinterpLevel_wn_type h

theorem Canon.ex {T t : Term} (h : Canon l T t) : ∃ P, KInterpLevel l T P :=
  let ⟨P, hP, _⟩ := h; ⟨P, hP⟩

theorem Canon.wn {T t : Term} (h : Canon l T t) : WN t :=
  let ⟨_, hP, ht⟩ := h; kinterpLevel_wn hP ht

theorem canon_ne {T t : Term} (h : ∃ P, KInterpLevel l T P) (ht : WNe t) : Canon l T t :=
  let ⟨P, hP⟩ := h; ⟨P, hP, kinterpLevel_ne hP ht⟩

theorem Canon.back {T t t' : Term} (hs : ParSteps t t') (h : Canon l T t') : Canon l T t :=
  let ⟨P, hP, ht⟩ := h; ⟨P, hP, kinterpLevel_back hP hs ht⟩

theorem Canon.conv {T T' t : Term} (hc : Conv T' T) (h : Canon l T t) : Canon l T' t :=
  let ⟨P, hP, ht⟩ := h; ⟨P, hP.conv hc, ht⟩

theorem ex_interpPoly (Q : PPolyDesc) {Pa X : Term} (hPa : ∃ P, KInterpLevel l Pa P) (hX : ∃ P, KInterpLevel l X P) :
    ∃ P, KInterpLevel l (interpPoly Q Pa X) P :=
  let ⟨_, h⟩ := hX; let ⟨_, hP⟩ := hPa; ⟨_, kinterp_interpPoly Q hP h⟩

theorem canon_of_semPoly (Q : PPolyDesc) {Pa X v : Term} {PPa PX : Term → Prop}
    (hPa : ∃ P, KInterpLevel l Pa P) (hX : ∃ P, KInterpLevel l X P)
    (hsubP : ∀ t, PPa t → Canon l Pa t) (hsub : ∀ t, PX t → Canon l X t)
    (hv : SemPolyOpen Q Pa X PPa PX v) : Canon l (interpPoly Q Pa X) v :=
  let ⟨_, hP⟩ := hX
  let ⟨_, hQ⟩ := hPa
  ⟨_, kinterp_interpPoly Q hQ hP, semPoly_mono Q Pa X (fun t h => (canon_iff hQ t).mp (hsubP t h))
    (fun t h => (canon_iff hP t).mp (hsub t h)) hv⟩

theorem ex_canon_wn_sigma {q : Grade} {A B : Term} (h : WN (.sigma q A B)) : WN A ∧ WN B := by
  obtain ⟨n, hs, hn⟩ := h
  obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_sigma_inv hs
  simp only [isNf, Bool.and_eq_true] at hn
  exact ⟨⟨A', sA, hn.1⟩, ⟨B', sB, hn.2⟩⟩

theorem wn_sumTy_inv {A B : Term} (h : WN (.sumTy A B)) : WN A ∧ WN B := by
  obtain ⟨n, hs, hn⟩ := h
  obtain ⟨A', B', rfl, sA, sB⟩ := parSteps_sumTy_inv hs
  simp only [isNf, Bool.and_eq_true] at hn
  exact ⟨⟨A', sA, hn.1⟩, ⟨B', sB, hn.2⟩⟩

/-- `M` is interpretable at every element of `X`, in every renamed world. -/
def Fam (l : Nat) (X M : Term) : Prop :=
  ∀ (ξ : Nat → Nat) (t : Term), Canon l (rename ξ X) t →
    ∃ Q, KInterpLevel l (psubst (kσ ξ t) M) Q

theorem Fam.rename {X M : Term} (h : Fam l X M) (ζ : Nat → Nat) :
    Fam l (rename ζ X) (rename (liftRen ζ) M) := by
  intro ξ t ht
  rw [rename_rename] at ht
  rw [psubst_kσ_ren]; exact h _ t ht

theorem Fam.at {X M v : Term} (h : Fam l X M) (hv : Canon l X v) :
    ∃ Q, KInterpLevel l (subst0 v M) Q := by
  have := h id v (by rw [rename_id']; exact hv)
  exact this

theorem sigma_ex {q : Grade} {A B : Term} (hA : ∃ P, KInterpLevel l A P)
    (hB : ∀ ξ a, Canon l (rename ξ A) a → ∃ Q, KInterpLevel l (psubst (kσ ξ a) B) Q) :
    ∃ P, KInterpLevel l (.sigma q A B) P :=
  ⟨_, kinterp_sigma_intro (fun ξ => ex_rename hA ξ)
    (fun ξ a ha => by rw [subst0_ren]; exact hB ξ a ha)⟩

theorem sigma_nondep_ex {q : Grade} {A B : Term} (hA : ∃ P, KInterpLevel l A P)
    (hB : ∃ P, KInterpLevel l B P) : ∃ P, KInterpLevel l (.sigma q A (rename (· + 1) B)) P :=
  sigma_ex hA fun ξ a _ => by rw [psubst_kσ_shift]; exact ex_rename hB ξ

theorem eqTy_ex {A x y : Term} (wA : WN A) (wx : WN x) (wy : WN y) :
    ∃ P, KInterpLevel l (.eqTy A x y) P :=
  ⟨_, .eqTy (.refl _) wA wx wy (fun _ => Iff.rfl)⟩

/-- Interpretability of `Σ⁰ A, Σ⁰ (Eq T x y), body`. -/
theorem sigEq_ex {Ak T x y body : Term} (hA : ∃ P, KInterpLevel l Ak P)
    (hE : ∀ ξ a, Canon l (rename ξ Ak) a →
      WN (psubst (kσ ξ a) T) ∧ WN (psubst (kσ ξ a) x) ∧ WN (psubst (kσ ξ a) y))
    (hbody : ∀ ξ a, Canon l (rename ξ Ak) a → ∀ ξ' p,
      ∃ Q, KInterpLevel l (psubst (fun i => psubst (kσ ξ' p) (liftSub (kσ ξ a) i)) body) Q) :
    ∃ P, KInterpLevel l (.sigma .zero Ak (.sigma .zero (.eqTy T x y) body)) P :=
  sigma_ex hA fun ξ a ha => by
    show ∃ Q, KInterpLevel l (.sigma .zero (.eqTy (psubst (kσ ξ a) T) (psubst (kσ ξ a) x)
      (psubst (kσ ξ a) y)) (psubst (liftSub (kσ ξ a)) body)) Q
    obtain ⟨w1, w2, w3⟩ := hE ξ a ha
    exact sigma_ex (eqTy_ex w1 w2 w3) fun ξ' p _ => by
      rw [psubst_psubst]; exact hbody ξ a ha ξ' p

end Helpers

/-! ## Interpretability of `allPoly` -/

theorem canon_ren_interpPoly {l : Nat} (Q : PPolyDesc) {Pa X a : Term} (ξ ξ' : Nat → Nat)
    (ha : Canon l (rename ξ (interpPoly Q Pa X)) a) :
    Canon l (interpPoly Q (rename (fun i => ξ' (ξ i)) Pa) (rename (fun i => ξ' (ξ i)) X)) (rename ξ' a) := by
  have := canon_rename ξ' ha
  rw [rename_rename, rename_interpPoly] at this
  exact this

/-- `allPoly Q X M v` is interpretable whenever `X` is, `M` is interpretable over `X`, and `v`
is an element of `interpPoly Q X`. -/
theorem allPoly_ex (Q : PPolyDesc) {l : Nat} : ∀ {Pa X M v : Term},
    (∃ P, KInterpLevel l Pa P) → (∃ P, KInterpLevel l X P) → Fam l X M → Canon l (interpPoly Q Pa X) v →
    ∃ P, KInterpLevel l (allPoly Q Pa X M v) P := by
  induction Q with
  | void => intro Pa X M v _ _ _ _; exact ⟨_, .empty (.refl _) (fun _ => Iff.rfl)⟩
  | unit =>
    intro Pa X M v _ _ _ hv
    exact sigma_ex (eqTy_ex (wn_of_isNf rfl) (wn_of_isNf rfl) hv.wn) fun ξ a _ => by
      show ∃ Q, KInterpLevel l .unitTy Q
      exact ⟨_, .unit (.refl _) (fun _ => Iff.rfl)⟩
  | param =>
    intro Pa X M v hPa hX hM hv
    have wv : WN v := hv.wn
    refine ⟨_, kinterp_isect_intro (A := Pa)
      (B := .sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v)) (rename (· + 2) Pa))
      (fun ξ => ex_rename hPa ξ) (fun ξ a ha => ?_)⟩
    have wa := ha.wn
    have e2 : psubst (liftSub (kσ ξ a)) (rename (· + 2) Pa) = rename (fun i => ξ i + 1) Pa := by
      rw [psubst_rename, rename_eq_psubst]; apply psubst_ext; intro i; rfl
    rw [subst0_ren]
    simp only [psubst, psubst_kσ_shift, kσ_zero, e2]
    refine sigma_ex (eqTy_ex ((ex_wn hPa).rename ξ) wa (wv.rename ξ)) fun ξ' p _ => ?_
    have e3 : psubst (kσ ξ' p) (rename (fun i => ξ i + 1) Pa) = rename (fun i => ξ' (ξ i)) Pa := by
      rw [psubst_rename, rename_eq_psubst]; apply psubst_ext; intro i; rfl
    rw [e3]; exact ex_rename hPa _
  | recVar => intro Pa X M v _ _ hM hv; exact hM.at hv
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X M v hPa hX hM hv
    have hA₁ := ex_interpPoly Q₁ hPa hX
    have hA₂ := ex_interpPoly Q₂ hPa hX
    have wA₁ := ex_wn hA₁
    have wA₂ := ex_wn hA₂
    have wv := hv.wn
    have hL : ∃ P, KInterpLevel l (.sigma .zero (interpPoly Q₁ Pa X) (.sigma .zero
        (.eqTy (rename (· + 1) (.sumTy (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X)))
          (.inl (rename (· + 1) (interpPoly Q₁ Pa X)) (rename (· + 1) (interpPoly Q₂ Pa X)) (.var 0))
          (rename (· + 1) v))
        (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) P := by
      refine sigEq_ex hA₁ (fun ξ a ha => ?_) (fun ξ a ha ξ' p => ?_)
      · simp only [psubst, psubst_kσ_shift, kσ_zero]
        exact ⟨(wn_sumTy wA₁ wA₂).rename ξ, wn_inl (wA₁.rename ξ) (wA₂.rename ξ) ha.wn,
          wv.rename ξ⟩
      · rw [psubst_allPoly_shift Q₁ 2 1 (ζ := fun i => ξ' (ξ i)) (fun _ => rfl)]
        show ∃ Q, KInterpLevel l (allPoly Q₁ _ _ _ (psubst (kσ ξ' p) (rename (· + 1) a))) Q
        rw [psubst_kσ_shift]
        exact ih₁ (ex_rename hPa _) (ex_rename hX _) (hM.rename _) (canon_ren_interpPoly Q₁ ξ ξ' ha)
    have hR : ∃ P, KInterpLevel l (.sigma .zero (interpPoly Q₂ Pa X) (.sigma .zero
        (.eqTy (rename (· + 1) (.sumTy (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X)))
          (.inr (rename (· + 1) (interpPoly Q₁ Pa X)) (rename (· + 1) (interpPoly Q₂ Pa X)) (.var 0))
          (rename (· + 1) v))
        (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1)))) P := by
      refine sigEq_ex hA₂ (fun ξ a ha => ?_) (fun ξ a ha ξ' p => ?_)
      · simp only [psubst, psubst_kσ_shift, kσ_zero]
        exact ⟨(wn_sumTy wA₁ wA₂).rename ξ, wn_inr (wA₁.rename ξ) (wA₂.rename ξ) ha.wn,
          wv.rename ξ⟩
      · rw [psubst_allPoly_shift Q₂ 2 1 (ζ := fun i => ξ' (ξ i)) (fun _ => rfl)]
        show ∃ Q, KInterpLevel l (allPoly Q₂ _ _ _ (psubst (kσ ξ' p) (rename (· + 1) a))) Q
        rw [psubst_kσ_shift]
        exact ih₂ (ex_rename hPa _) (ex_rename hX _) (hM.rename _) (canon_ren_interpPoly Q₂ ξ ξ' ha)
    obtain ⟨_, hL⟩ := hL; obtain ⟨_, hR⟩ := hR
    exact ⟨_, .sumTy (.refl _) hL hR (fun _ => Iff.rfl)⟩
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X M v hPa hX hM hv
    have hA₁ := ex_interpPoly Q₁ hPa hX
    have hA₂ := ex_interpPoly Q₂ hPa hX
    have wA₁ := ex_wn hA₁
    have wA₂ := ex_wn hA₂
    have wv := hv.wn
    show ∃ P, KInterpLevel l (.sigma .zero (interpPoly Q₁ Pa X) (.sigma .zero
      (rename (· + 1) (interpPoly Q₂ Pa X)) (.sigma .zero
        (.eqTy (rename (· + 2) (.sigma .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X))))
          (.pair .one (rename (· + 2) (interpPoly Q₁ Pa X))
            (rename (liftRen (· + 2)) (rename (· + 1) (interpPoly Q₂ Pa X))) (.var 1) (.var 0))
          (rename (· + 2) v))
        (.sigma .one (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
          (rename (· + 1)
            (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1))))))) P
    refine sigma_ex hA₁ fun ξ a ha => ?_
    show ∃ Q, KInterpLevel l (.sigma .zero (psubst (kσ ξ a) (rename (· + 1) (interpPoly Q₂ Pa X)))
      (psubst (liftSub (kσ ξ a)) _)) Q
    rw [psubst_kσ_shift]
    refine sigma_ex (ex_rename hA₂ ξ) fun ξ' b hb => ?_
    rw [psubst_psubst]
    have hθ : ∀ i, (fun i => psubst (kσ ξ' b) (liftSub (kσ ξ a) i)) (i + 2) =
        .var ((fun i => ξ' (ξ i)) i) := fun _ => rfl
    have e1 : psubst (kσ ξ' b) (liftSub (kσ ξ a) 1) = rename ξ' a := psubst_kσ_shift ξ' b a
    show ∃ Q, KInterpLevel l (.sigma .zero
      (.eqTy (psubst _ (rename (· + 2) _))
        (.pair .one (psubst _ (rename (· + 2) _)) (psubst (liftSub _) (rename (liftRen (· + 2)) _))
          (psubst (kσ ξ' b) (liftSub (kσ ξ a) 1)) b)
        (psubst _ (rename (· + 2) v)))
      (psubst (liftSub _) _)) Q
    rw [psubst_shiftN 2 hθ, psubst_shiftN 2 hθ, psubst_shiftN 2 hθ, psubst_shiftN_lift 2 hθ, e1]
    refine sigma_ex (eqTy_ex ((wn_sigma wA₁ (wA₂.rename _)).rename _)
      (wn_pair (wA₁.rename _) ((wA₂.rename _).rename _) (ha.wn.rename ξ') hb.wn)
      (wv.rename _)) fun ξ'' p _ => ?_
    rw [psubst_psubst]
    have hθ₃ : ∀ i, (fun i => psubst (kσ ξ'' p)
        (liftSub (fun i => psubst (kσ ξ' b) (liftSub (kσ ξ a) i)) i)) (i + 3) =
        .var ((fun i => ξ'' (ξ' (ξ i))) i) := fun _ => rfl
    show ∃ Q, KInterpLevel l (.sigma .one (psubst _ (allPoly Q₁ _ _ _ (.var 2)))
      (psubst (liftSub _) (rename (· + 1) (allPoly Q₂ _ _ _ (.var 1))))) Q
    rw [psubst_shift_lift, psubst_allPoly_shift Q₁ 3 2 hθ₃, psubst_allPoly_shift Q₂ 3 1 hθ₃]
    have e2 : psubst (kσ ξ'' p) (liftSub (fun i => psubst (kσ ξ' b) (liftSub (kσ ξ a) i)) 2) =
        rename ξ'' (rename ξ' a) := by
      show psubst (kσ ξ'' p) (rename (· + 1) (psubst (kσ ξ' b) (rename (· + 1) a))) = _
      rw [psubst_kσ_shift, psubst_kσ_shift]
    have e3 : psubst (kσ ξ'' p) (liftSub (fun i => psubst (kσ ξ' b) (liftSub (kσ ξ a) i)) 1) =
        rename ξ'' b := psubst_kσ_shift ξ'' p b
    show ∃ Q, KInterpLevel l (.sigma .one (allPoly Q₁ _ _ _ (psubst (kσ ξ'' p)
        (liftSub (fun i => psubst (kσ ξ' b) (liftSub (kσ ξ a) i)) 2)))
      (rename (· + 1) (allPoly Q₂ _ _ _ (psubst (kσ ξ'' p)
        (liftSub (fun i => psubst (kσ ξ' b) (liftSub (kσ ξ a) i)) 1))))) Q
    rw [e2, e3]
    refine sigma_nondep_ex (ih₁ (ex_rename hPa _) (ex_rename hX _) (hM.rename _) ?_)
      (ih₂ (ex_rename hPa _) (ex_rename hX _) (hM.rename _) ?_)
    · have := canon_rename ξ'' (canon_ren_interpPoly Q₁ ξ ξ' ha)
      simpa only [rename_interpPoly, rename_rename] using this
    · have := canon_rename ξ'' hb
      simpa only [rename_rename, rename_interpPoly] using this

/-! ## Membership helpers -/

section Mem
variable {l : Nat}

theorem sigma_dom_ex {q : Grade} {A B : Term} (h : ∃ P, KInterpLevel l (.sigma q A B) P) :
    ∃ P, KInterpLevel l A P := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, FB, hA, _, _⟩ := kinterp_sigma_inv hP
  have hA0 := hA id; rw [rename_id'] at hA0
  exact ⟨_, hA0⟩

theorem sigma_cod_ex {q : Grade} {A B a : Term} (h : ∃ P, KInterpLevel l (.sigma q A B) P)
    (ha : Canon l A a) : ∃ Q, KInterpLevel l (subst0 a B) Q := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, FB, hA, hB, _⟩ := kinterp_sigma_inv hP
  have hA0 := hA id; rw [rename_id'] at hA0
  have hB0 := hB id a ((canon_iff hA0 a).mp ha); rw [rename_liftRen_id] at hB0
  exact ⟨_, hB0⟩

theorem canon_pair {q : Grade} {A B a b : Term} (h : ∃ P, KInterpLevel l (.sigma q A B) P)
    (ha : Canon l A a) (hb : Canon l (subst0 a B) b) :
    Canon l (.sigma q A B) (.pair q A B a b) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_sigma_inv hP
  obtain ⟨wA, wB⟩ := ex_canon_wn_sigma (kinterpLevel_wn_type hP)
  have hA0 := hA id; rw [rename_id'] at hA0
  have ha' : PA id a := (canon_iff hA0 a).mp ha
  have hB0 := hB id a ha'; rw [rename_liftRen_id] at hB0
  exact ⟨P, hP, (hiff _).mpr (.inr ⟨A, B, a, b, .refl _, wA, wB, .refl _, .refl _, ha',
    (canon_iff hB0 b).mp hb⟩)⟩

theorem sum_left_ex {A B : Term} (h : ∃ P, KInterpLevel l (.sumTy A B) P) :
    ∃ P, KInterpLevel l A P := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, PB, hA, _, _⟩ := kinterp_sumTy_inv hP
  exact ⟨_, hA⟩

theorem sum_right_ex {A B : Term} (h : ∃ P, KInterpLevel l (.sumTy A B) P) :
    ∃ P, KInterpLevel l B P := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, PB, _, hB, _⟩ := kinterp_sumTy_inv hP
  exact ⟨_, hB⟩

theorem canon_pair_conv {q : Grade} {A B a b A₀ B₀ : Term}
    (h : ∃ P, KInterpLevel l (.sigma q A B) P) (wA₀ : WN A₀) (wB₀ : WN B₀)
    (cA : Conv A₀ A) (cB : Conv B₀ B) (ha : Canon l A a) (hb : Canon l (subst0 a B) b) :
    Canon l (.sigma q A B) (.pair q A₀ B₀ a b) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_sigma_inv hP
  have hA0 := hA id; rw [rename_id'] at hA0
  have ha' : PA id a := (canon_iff hA0 a).mp ha
  have hB0 := hB id a ha'; rw [rename_liftRen_id] at hB0
  exact ⟨P, hP, (hiff _).mpr (.inr ⟨A₀, B₀, a, b, .refl _, wA₀, wB₀, cA, cB, ha',
    (canon_iff hB0 b).mp hb⟩)⟩

theorem canon_inl {A B a : Term} (h : ∃ P, KInterpLevel l (.sumTy A B) P) (ha : Canon l A a) :
    Canon l (.sumTy A B) (.inl A B a) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, PB, hA, hB, hiff⟩ := kinterp_sumTy_inv hP
  exact ⟨P, hP, (hiff _).mpr (.inr (.inl ⟨A, B, a, .refl _, kinterpLevel_wn_type hA,
    kinterpLevel_wn_type hB, .refl _, .refl _, (canon_iff hA a).mp ha⟩))⟩

theorem canon_inr {A B b : Term} (h : ∃ P, KInterpLevel l (.sumTy A B) P) (hb : Canon l B b) :
    Canon l (.sumTy A B) (.inr A B b) := by
  obtain ⟨P, hP⟩ := h
  obtain ⟨PA, PB, hA, hB, hiff⟩ := kinterp_sumTy_inv hP
  exact ⟨P, hP, (hiff _).mpr (.inr (.inr ⟨A, B, b, .refl _, kinterpLevel_wn_type hA,
    kinterpLevel_wn_type hB, .refl _, .refl _, (canon_iff hB b).mp hb⟩))⟩

theorem canon_refl {T x y z : Term} (h : ∃ P, KInterpLevel l (.eqTy T x y) P) (wz : WN z)
    (cx : Conv x z) (cy : Conv y z) : Canon l (.eqTy T x y) (.refl z) :=
  let ⟨P, hP⟩ := h
  ⟨P, hP, (kinterp_eqTy_inv hP _).mpr (.inr ⟨z, .refl _, wz, cx, cy⟩)⟩

end Mem

/-! ## Substitution algebra for the lifting action -/

theorem psubst_lift2_shift2 (τ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub τ)) (rename (· + 2) t) = rename (· + 2) (psubst τ t) := by
  have := liftSubN_add 2 τ t; simpa [liftSubN] using this

theorem psubst_liftM1 (τ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub τ)) (rename (liftRen (· + 1)) t) =
      rename (liftRen (· + 1)) (psubst (liftSub τ) t) := by
  have := liftSubN_lift_add 1 τ t; simpa [liftSubN] using this

theorem psubst_liftM2 (τ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub τ))) (rename (liftRen (· + 2)) t) =
      rename (liftRen (· + 2)) (psubst (liftSub τ) t) := by
  have := liftSubN_lift_add 2 τ t; simpa [liftSubN] using this

theorem psubst_lift1_ren2 (u t : Term) :
    psubst (liftSub (consSub u varSub)) (rename (· + 2) t) = rename (· + 1) t :=
  psubst_shiftN (θ := liftSub (consSub u varSub)) (ζ := (· + 1)) 2 (fun _ => rfl) t

theorem psubst_lift2_ren3 (u t : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (· + 3) t) = rename (· + 2) t :=
  psubst_shiftN (θ := liftSub (liftSub (consSub u varSub))) (ζ := (· + 2)) 3 (fun _ => rfl) t

theorem psubst_lift2_renLift2 (u M : Term) :
    psubst (liftSub (liftSub (consSub u varSub))) (rename (liftRen (· + 2)) M) =
      rename (liftRen (· + 1)) M :=
  psubst_shiftN_lift (θ := liftSub (consSub u varSub)) (ζ := (· + 1)) 2 (fun _ => rfl) M

theorem psubst_lift3_renLift3 (u M : Term) :
    psubst (liftSub (liftSub (liftSub (consSub u varSub)))) (rename (liftRen (· + 3)) M) =
      rename (liftRen (· + 2)) M :=
  psubst_shiftN_lift (θ := liftSub (liftSub (consSub u varSub))) (ζ := (· + 2)) 3 (fun _ => rfl) M

theorem psubst_cons2_lift_renameLift2 (a b M : Term) :
    psubst (liftSub (consSub b (consSub a varSub))) (rename (liftRen (· + 2)) M) = M := by
  rw [psubst_rename]
  have h : psubst (fun i => liftSub (consSub b (consSub a varSub)) (liftRen (· + 2) i)) M =
      psubst varSub M := psubst_ext M (fun | 0 => rfl | _ + 1 => rfl)
  exact h.trans (psubst_varSub M)

theorem subst0_allPoly_shift1 (Q : PPolyDesc) (Pa X M a p : Term) :
    subst0 p (allPoly Q (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) =
      allPoly Q Pa X M a := by
  simp only [subst0]
  rw [psubst_allPoly, psubst_cons_rename_one, psubst_cons_rename_one, psubst_lift_cons_rename_one,
    psubst_cons_rename_one]

/-! ## Sums -/

/-- Codomain of a branch of `allPoly (.sum Q₁ Q₂) X M w`, left injection. -/
def sumCodL (Q : PPolyDesc) (A₁ A₂ Pa X M w : Term) : Term :=
  .sigma .zero
    (.eqTy (rename (· + 1) (.sumTy A₁ A₂))
      (.inl (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
    (allPoly Q (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))

/-- Codomain of a branch of `allPoly (.sum Q₁ Q₂) X M w`, right injection. -/
def sumCodR (Q : PPolyDesc) (A₁ A₂ Pa X M w : Term) : Term :=
  .sigma .zero
    (.eqTy (rename (· + 1) (.sumTy A₁ A₂))
      (.inr (rename (· + 1) A₁) (rename (· + 1) A₂) (.var 0)) (rename (· + 1) w))
    (allPoly Q (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))

theorem subst0_sumCodL (Q : PPolyDesc) (A₁ A₂ Pa X M w a : Term) :
    subst0 a (sumCodL Q A₁ A₂ Pa X M w) =
      .sigma .zero (.eqTy (.sumTy A₁ A₂) (.inl A₁ A₂ a) w)
        (allPoly Q (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) := by
  simp only [sumCodL, subst0, psubst, consSub, psubst_cons_rename_one]
  rw [psubst_allPoly_shift Q 2 1 (θ := liftSub (consSub a varSub)) (ζ := (· + 1)) (fun _ => rfl)]
  rfl

theorem subst0_sumCodR (Q : PPolyDesc) (A₁ A₂ Pa X M w a : Term) :
    subst0 a (sumCodR Q A₁ A₂ Pa X M w) =
      .sigma .zero (.eqTy (.sumTy A₁ A₂) (.inr A₁ A₂ a) w)
        (allPoly Q (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a)) := by
  simp only [sumCodR, subst0, psubst, consSub, psubst_cons_rename_one]
  rw [psubst_allPoly_shift Q 2 1 (θ := liftSub (consSub a varSub)) (ζ := (· + 1)) (fun _ => rfl)]
  rfl

/-- The reduct of `liftAllPoly (.sum Q₁ Q₂) X M f (inl _ _ a)`. -/
def resInl (Q₁ Q₂ : PPolyDesc) (Pa X M f a : Term) : Term :=
  .inl
    (.sigma .zero (interpPoly Q₁ Pa X) (sumCodL Q₁ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
      (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a)))
    (.sigma .zero (interpPoly Q₂ Pa X) (sumCodR Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
      (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a)))
    (.pair .zero (interpPoly Q₁ Pa X) (sumCodL Q₁ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
        (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a)) a
      (.pair .zero
        (.eqTy (.sumTy (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X))
          (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a) (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a))
        (allPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a))
        (.refl (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a))
        (liftAllPoly Q₁ Pa X M f a)))

/-- The reduct of `liftAllPoly (.sum Q₁ Q₂) X M f (inr _ _ b)`. -/
def resInr (Q₁ Q₂ : PPolyDesc) (Pa X M f b : Term) : Term :=
  .inr
    (.sigma .zero (interpPoly Q₁ Pa X) (sumCodL Q₁ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
      (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b)))
    (.sigma .zero (interpPoly Q₂ Pa X) (sumCodR Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
      (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b)))
    (.pair .zero (interpPoly Q₂ Pa X) (sumCodR Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
        (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b)) b
      (.pair .zero
        (.eqTy (.sumTy (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X))
          (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b) (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b))
        (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b))
        (.refl (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b))
        (liftAllPoly Q₂ Pa X M f b)))

theorem subst0_resInl (Q₁ Q₂ : PPolyDesc) (Pa X M f a : Term) :
    subst0 a (resInl Q₁ Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) f)
      (.var 0)) = resInl Q₁ Q₂ Pa X M f a := by
  simp only [resInl, sumCodL, sumCodR, subst0, psubst, liftSub, consSub, rename, psubst_allPoly,
    psubst_liftAllPoly, psubst_interpPoly, rename_interpPoly, psubst_shift_lift,
    psubst_lift2_shift2, psubst_liftM1, psubst_liftM2, psubst_cons_rename_one,
    psubst_lift_cons_rename_one] <;> rfl

theorem subst0_resInr (Q₁ Q₂ : PPolyDesc) (Pa X M f b : Term) :
    subst0 b (resInr Q₁ Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) f)
      (.var 0)) = resInr Q₁ Q₂ Pa X M f b := by
  simp only [resInr, sumCodL, sumCodR, subst0, psubst, liftSub, consSub, rename, psubst_allPoly,
    psubst_liftAllPoly, psubst_interpPoly, rename_interpPoly, psubst_shift_lift,
    psubst_lift2_shift2, psubst_liftM1, psubst_liftM2, psubst_cons_rename_one,
    psubst_lift_cons_rename_one] <;> rfl

theorem liftAllPoly_sum_eq (Q₁ Q₂ : PPolyDesc) (Pa X M f v : Term) :
    liftAllPoly (.sum Q₁ Q₂) Pa X M f v =
      .caseSum .one
        (allPoly (.sum Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0))
        (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) v
        (resInl Q₁ Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) f) (.var 0))
        (resInr Q₁ Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) f) (.var 0)) :=
  rfl

theorem liftAllPoly_sum_inl_red (Q₁ Q₂ : PPolyDesc) (Pa X M f : Term) {v A₀ B₀ a : Term}
    (hs : ParSteps v (.inl A₀ B₀ a)) :
    ParSteps (liftAllPoly (.sum Q₁ Q₂) Pa X M f v) (resInl Q₁ Q₂ Pa X M f a) := by
  rw [liftAllPoly_sum_eq]
  refine (parSteps_map (f := fun x => Term.caseSum .one _ _ _ x _ _)
    (fun hp => ParRed.caseSumCong (.refl _) (.refl _) (.refl _) hp (.refl _) (.refl _)) hs).trans ?_
  refine .step (ParRed.caseSumInl (.refl a) (.refl _)) ?_
  rw [subst0_resInl]; exact .refl _

theorem liftAllPoly_sum_inr_red (Q₁ Q₂ : PPolyDesc) (Pa X M f : Term) {v A₀ B₀ b : Term}
    (hs : ParSteps v (.inr A₀ B₀ b)) :
    ParSteps (liftAllPoly (.sum Q₁ Q₂) Pa X M f v) (resInr Q₁ Q₂ Pa X M f b) := by
  rw [liftAllPoly_sum_eq]
  refine (parSteps_map (f := fun x => Term.caseSum .one _ _ _ x _ _)
    (fun hp => ParRed.caseSumCong (.refl _) (.refl _) (.refl _) hp (.refl _) (.refl _)) hs).trans ?_
  refine .step (ParRed.caseSumInr (.refl b) (.refl _)) ?_
  rw [subst0_resInr]; exact .refl _

theorem allPoly_sum_eq (Q₁ Q₂ : PPolyDesc) (Pa X M w : Term) :
    allPoly (.sum Q₁ Q₂) Pa X M w =
      .sumTy (.sigma .zero (interpPoly Q₁ Pa X) (sumCodL Q₁ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M w))
        (.sigma .zero (interpPoly Q₂ Pa X)
          (sumCodR Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M w)) := rfl

theorem resInl_mem (Q₁ Q₂ : PPolyDesc) {l : Nat} {Pa X M f a : Term}
    (hPa : ∃ P, KInterpLevel l Pa P) (hX : ∃ P, KInterpLevel l X P) (hM : Fam l X M) (ha : Canon l (interpPoly Q₁ Pa X) a)
    (hlift : Canon l (allPoly Q₁ Pa X M a) (liftAllPoly Q₁ Pa X M f a)) :
    Canon l (allPoly (.sum Q₁ Q₂) Pa X M (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a))
      (resInl Q₁ Q₂ Pa X M f a) := by
  have hS := ex_interpPoly (.sum Q₁ Q₂) hPa hX
  have hw : Canon l (interpPoly (.sum Q₁ Q₂) Pa X) (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a) :=
    canon_inl hS ha
  have hT := allPoly_ex (.sum Q₁ Q₂) hPa hX hM hw
  rw [allPoly_sum_eq] at hT ⊢
  have hSL := sum_left_ex hT
  refine canon_inl hT (canon_pair hSL ha ?_)
  have hIn := sigma_cod_ex hSL ha
  rw [subst0_sumCodL] at hIn ⊢
  refine canon_pair hIn (canon_refl (sigma_dom_ex hIn) hw.wn (Conv.refl _) (Conv.refl _)) ?_
  rw [subst0_allPoly_shift1]; exact hlift

theorem resInr_mem (Q₁ Q₂ : PPolyDesc) {l : Nat} {Pa X M f b : Term}
    (hPa : ∃ P, KInterpLevel l Pa P) (hX : ∃ P, KInterpLevel l X P) (hM : Fam l X M) (hb : Canon l (interpPoly Q₂ Pa X) b)
    (hlift : Canon l (allPoly Q₂ Pa X M b) (liftAllPoly Q₂ Pa X M f b)) :
    Canon l (allPoly (.sum Q₁ Q₂) Pa X M (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b))
      (resInr Q₁ Q₂ Pa X M f b) := by
  have hS := ex_interpPoly (.sum Q₁ Q₂) hPa hX
  have hw : Canon l (interpPoly (.sum Q₁ Q₂) Pa X) (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b) :=
    canon_inr hS hb
  have hT := allPoly_ex (.sum Q₁ Q₂) hPa hX hM hw
  rw [allPoly_sum_eq] at hT ⊢
  have hSR := sum_right_ex hT
  refine canon_inr hT (canon_pair hSR hb ?_)
  have hIn := sigma_cod_ex hSR hb
  rw [subst0_sumCodR] at hIn ⊢
  refine canon_pair hIn (canon_refl (sigma_dom_ex hIn) hw.wn (Conv.refl _) (Conv.refl _)) ?_
  rw [subst0_allPoly_shift1]; exact hlift

/-! ## Products -/

theorem psubst_lift3_shift3 (τ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub τ))) (rename (· + 3) t) = rename (· + 3) (psubst τ t) := by
  have := liftSubN_add 3 τ t; simpa [liftSubN] using this

theorem psubst_liftM3 (τ : Nat → Term) (t : Term) :
    psubst (liftSub (liftSub (liftSub (liftSub τ)))) (rename (liftRen (· + 3)) t) =
      rename (liftRen (· + 3)) (psubst (liftSub τ) t) := by
  have := liftSubN_lift_add 3 τ t; simpa [liftSubN] using this

theorem rename_one_one (t : Term) : rename (· + 1) (rename (· + 1) t) = rename (· + 2) t := by
  rw [rename_rename]

/-- Innermost codomain of `allPoly (.prod Q₁ Q₂) X M w` once both components are known. -/
def PC3 (Q₁ Q₂ : PPolyDesc) (Pa X M a b : Term) : Term :=
  .sigma .one (allPoly Q₁ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) a))
    (rename (· + 1)
      (allPoly Q₂ (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (rename (· + 1) b)))

/-- Codomain of `allPoly (.prod Q₁ Q₂) X M w` once the first component is known. -/
def PC2 (Q₁ Q₂ : PPolyDesc) (A₁ A₂ Pa X M w a : Term) : Term :=
  .sigma .zero
    (.eqTy (rename (· + 1) (.sigma .one A₁ (rename (· + 1) A₂)))
      (.pair .one (rename (· + 1) A₁) (rename (liftRen (· + 1)) (rename (· + 1) A₂))
        (rename (· + 1) a) (.var 0))
      (rename (· + 1) w))
    (.sigma .one
      (allPoly Q₁ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (rename (· + 2) a))
      (rename (· + 1) (allPoly Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (.var 1))))

/-- Codomain of `allPoly (.prod Q₁ Q₂) X M w`. -/
def PC1 (Q₁ Q₂ : PPolyDesc) (A₁ A₂ Pa X M w : Term) : Term :=
  .sigma .zero (rename (· + 1) A₂)
    (.sigma .zero
      (.eqTy (rename (· + 2) (.sigma .one A₁ (rename (· + 1) A₂)))
        (.pair .one (rename (· + 2) A₁) (rename (liftRen (· + 2)) (rename (· + 1) A₂))
          (.var 1) (.var 0))
        (rename (· + 2) w))
      (.sigma .one
        (allPoly Q₁ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 2))
        (rename (· + 1) (allPoly Q₂ (rename (· + 3) Pa) (rename (· + 3) X) (rename (liftRen (· + 3)) M) (.var 1)))))

theorem allPoly_prod_eq (Q₁ Q₂ : PPolyDesc) (Pa X M w : Term) :
    allPoly (.prod Q₁ Q₂) Pa X M w =
      .sigma .zero (interpPoly Q₁ Pa X) (PC1 Q₁ Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M w) := rfl

theorem subst0_PC1 (Q₁ Q₂ : PPolyDesc) (A₁ A₂ Pa X M w a : Term) :
    subst0 a (PC1 Q₁ Q₂ A₁ A₂ Pa X M w) = .sigma .zero A₂ (PC2 Q₁ Q₂ A₁ A₂ Pa X M w a) := by
  simp only [PC1, PC2, subst0, psubst, liftSub, consSub, psubst_cons_rename_one,
    psubst_shift_lift, psubst_allPoly, psubst_lift1_ren2, psubst_lift2_renLift2,
    psubst_lift2_ren3, psubst_lift3_renLift3, rename_one_one] <;> rfl

theorem subst0_PC2 (Q₁ Q₂ : PPolyDesc) (A₁ A₂ Pa X M w a b : Term) :
    subst0 b (PC2 Q₁ Q₂ A₁ A₂ Pa X M w a) =
      .sigma .zero (.eqTy (.sigma .one A₁ (rename (· + 1) A₂))
        (.pair .one A₁ (rename (· + 1) A₂) a b) w) (PC3 Q₁ Q₂ Pa X M a b) := by
  simp only [PC2, PC3, subst0, psubst, liftSub, consSub, psubst_cons_rename_one,
    psubst_lift_cons_rename_one, psubst_shift_lift, psubst_allPoly, psubst_lift1_ren2,
    psubst_lift2_renLift2] <;> rfl

theorem subst0_PC3 (Q₁ Q₂ : PPolyDesc) (Pa X M a b p : Term) :
    subst0 p (PC3 Q₁ Q₂ Pa X M a b) =
      .sigma .one (allPoly Q₁ Pa X M a) (rename (· + 1) (allPoly Q₂ Pa X M b)) := by
  simp only [PC3, subst0, psubst, psubst_shift_lift, psubst_allPoly, psubst_cons_rename_one,
    psubst_lift_cons_rename_one]

/-- The reduct of `liftAllPoly (.prod Q₁ Q₂) X M f (pair _ _ a b)`. -/
def resProd (Q₁ Q₂ : PPolyDesc) (Pa X M f a b : Term) : Term :=
  .pair .zero (interpPoly Q₁ Pa X)
    (PC1 Q₁ Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
      (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b)) a
    (.pair .zero (interpPoly Q₂ Pa X)
      (PC2 Q₁ Q₂ (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) Pa X M
        (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b) a) b
      (.pair .zero
        (.eqTy (.sigma .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)))
          (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b)
          (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b))
        (PC3 Q₁ Q₂ Pa X M a b)
        (.refl (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b))
        (.pair .one (allPoly Q₁ Pa X M a) (rename (· + 1) (allPoly Q₂ Pa X M b))
          (liftAllPoly Q₁ Pa X M f a) (liftAllPoly Q₂ Pa X M f b))))

theorem liftAllPoly_prod_eq (Q₁ Q₂ : PPolyDesc) (Pa X M f v : Term) :
    liftAllPoly (.prod Q₁ Q₂) Pa X M f v =
      .letPair .one .one
        (allPoly (.prod Q₁ Q₂) (rename (· + 1) Pa) (rename (· + 1) X) (rename (liftRen (· + 1)) M) (.var 0)) v
        (resProd Q₁ Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (rename (· + 2) f)
          (.var 1) (.var 0)) := rfl

theorem subst2_resProd (Q₁ Q₂ : PPolyDesc) (Pa X M f a b : Term) :
    subst2 a b (resProd Q₁ Q₂ (rename (· + 2) Pa) (rename (· + 2) X) (rename (liftRen (· + 2)) M) (rename (· + 2) f)
      (.var 1) (.var 0)) = resProd Q₁ Q₂ Pa X M f a b := by
  simp only [resProd, PC1, PC2, PC3, subst2, psubst, liftSub, consSub, rename, psubst_allPoly,
    psubst_liftAllPoly, psubst_interpPoly, rename_interpPoly, psubst_shift_lift,
    psubst_lift2_shift2, psubst_lift3_shift3, psubst_liftM1, psubst_liftM2, psubst_liftM3,
    psubst_cons2_rename_two, psubst_cons2_lift_renameLift2, rename_one_one] <;> rfl

theorem liftAllPoly_prod_red (Q₁ Q₂ : PPolyDesc) (Pa X M f : Term) {v A₀ B₀ a b : Term}
    (hs : ParSteps v (.pair .one A₀ B₀ a b)) :
    ParSteps (liftAllPoly (.prod Q₁ Q₂) Pa X M f v) (resProd Q₁ Q₂ Pa X M f a b) := by
  rw [liftAllPoly_prod_eq]
  refine (parSteps_map (f := fun x => Term.letPair .one .one _ x _)
    (fun hp => ParRed.letPairCong (.refl _) hp (.refl _)) hs).trans ?_
  refine .step (ParRed.letPairBeta (.refl a) (.refl b) (.refl _)) ?_
  rw [subst2_resProd]; exact .refl _

theorem resProd_mem (Q₁ Q₂ : PPolyDesc) {l : Nat} {Pa X M f a b : Term}
    (hPa : ∃ P, KInterpLevel l Pa P) (hX : ∃ P, KInterpLevel l X P) (hM : Fam l X M) (ha : Canon l (interpPoly Q₁ Pa X) a)
    (hb : Canon l (interpPoly Q₂ Pa X) b)
    (h₁ : Canon l (allPoly Q₁ Pa X M a) (liftAllPoly Q₁ Pa X M f a))
    (h₂ : Canon l (allPoly Q₂ Pa X M b) (liftAllPoly Q₂ Pa X M f b)) :
    Canon l (allPoly (.prod Q₁ Q₂) Pa X M
        (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b))
      (resProd Q₁ Q₂ Pa X M f a b) := by
  have hS := ex_interpPoly (.prod Q₁ Q₂) hPa hX
  have hw : Canon l (interpPoly (.prod Q₁ Q₂) Pa X)
      (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b) :=
    canon_pair hS ha (by rw [subst0_rename_one]; exact hb)
  have hT := allPoly_ex (.prod Q₁ Q₂) hPa hX hM hw
  rw [allPoly_prod_eq] at hT ⊢
  refine canon_pair hT ha ?_
  have h1 := sigma_cod_ex hT ha
  rw [subst0_PC1] at h1 ⊢
  refine canon_pair h1 hb ?_
  have h2 := sigma_cod_ex h1 hb
  rw [subst0_PC2] at h2 ⊢
  have hr := canon_refl (sigma_dom_ex h2) hw.wn (Conv.refl _) (Conv.refl _)
  refine canon_pair h2 hr ?_
  have h3 := sigma_cod_ex h2 hr
  rw [subst0_PC3] at h3 ⊢
  refine canon_pair h3 h₁ ?_
  rw [subst0_rename_one]; exact h₂

/-! ## The lifting action is semantic -/

/-- Semantic hypotheses on the carrier `X`, the motive `M`, and the section `f`, relative to a
Kripke family `PX'` of admissible recursive arguments. -/
structure Good (l : Nat) (Pa X M f : Term) (PPa PX' : (Nat → Nat) → Term → Prop) : Prop where
  hPa : ∃ P, KInterpLevel l Pa P
  hX : ∃ P, KInterpLevel l X P
  hM : Fam l X M
  hsubP : ∀ ξ t, PPa ξ t → Canon l (rename ξ Pa) t
  hneP : ∀ ξ t, WNe t → PPa ξ t
  hsub : ∀ ξ t, PX' ξ t → Canon l (rename ξ X) t
  hne : ∀ ξ t, WNe t → PX' ξ t
  hf : ∀ ξ t, PX' ξ t → Canon l (psubst (kσ ξ t) M) (.app .one (rename ξ f) t)

theorem Good.rename {l : Nat} {Pa X M f : Term} {PPa PX' : (Nat → Nat) → Term → Prop}
    (g : Good l Pa X M f PPa PX') (ζ : Nat → Nat) :
    Good l (rename ζ Pa) (rename ζ X) (rename (liftRen ζ) M) (rename ζ f)
      (fun ξ => PPa (fun i => ξ (ζ i))) (fun ξ => PX' (fun i => ξ (ζ i))) where
  hPa := ex_rename g.hPa ζ
  hX := ex_rename g.hX ζ
  hM := g.hM.rename ζ
  hsubP := fun ξ t h => by rw [rename_rename]; exact g.hsubP _ t h
  hneP := fun _ t h => g.hneP _ t h
  hsub := fun ξ t h => by rw [rename_rename]; exact g.hsub _ t h
  hne := fun _ t h => g.hne _ t h
  hf := fun ξ t h => by rw [psubst_kσ_ren, rename_rename]; exact g.hf _ t h

theorem Good.canon {l : Nat} {Pa X M f : Term} {PPa PX' : (Nat → Nat) → Term → Prop}
    (g : Good l Pa X M f PPa PX') (Q : PPolyDesc) {v : Term}
    (hv : SemPolyOpen Q Pa X (PPa id) (PX' id) v) :
    Canon l (interpPoly Q Pa X) v :=
  canon_of_semPoly Q g.hPa g.hX
    (fun t h => by have := g.hsubP id t h; rwa [rename_id'] at this)
    (fun t h => by have := g.hsub id t h; rwa [rename_id'] at this) hv

/-- `liftAllPoly Q X M f v` is an element of `allPoly Q X M v`. -/
theorem liftAllPoly_mem (Q : PPolyDesc) {l : Nat} : ∀ {Pa X M f v : Term}
    {PPa PX' : (Nat → Nat) → Term → Prop}, Good l Pa X M f PPa PX' →
    SemPolyOpen Q Pa X (PPa id) (PX' id) v →
    Canon l (allPoly Q Pa X M v) (liftAllPoly Q Pa X M f v) := by
  induction Q with
  | void =>
    intro Pa X M f v PPa PX' _ hv
    exact ⟨WNe, .empty (.refl _) (fun _ => Iff.rfl), hv⟩
  | param =>
    intro Pa X M f v PPa PX' g hv
    have hvC : Canon l Pa v := by have := g.hsubP id v hv; rwa [rename_id'] at this
    have wv : WN v := hvC.wn
    have wPa := ex_wn g.hPa
    obtain ⟨Pq, hQ⟩ := allPoly_ex .param g.hPa g.hX g.hM hvC
    obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_isect_inv (A := Pa)
      (B := .sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v))
        (rename (· + 2) Pa)) hQ
    refine ⟨Pq, hQ, (hiff _).mpr ⟨?_, fun ξ => ?_⟩⟩
    · exact wn_isectIntro wPa
        (wn_sigma (wn_eqTy (wPa.rename _) (wn_of_isNf rfl) (wv.rename _)) (wPa.rename _)) wv
        (wn_pair (wn_eqTy wPa wv wv) (wPa.rename _) (wn_refl wv) wv)
    · have sb : ParSteps (.isectBase (rename ξ (liftAllPoly .param Pa X M f v))) (rename ξ v) :=
        parSteps_single (ParRed.isectBaseBeta (.refl _))
      have hbase : PA ξ (.isectBase (rename ξ (liftAllPoly .param Pa X M f v))) :=
        kinterpLevel_back (hA ξ) sb ((canon_iff (hA ξ) _).mp (canon_rename ξ hvC))
      refine ⟨hbase, ?_⟩
      have sf : ParSteps (.isectFiber (rename ξ (liftAllPoly .param Pa X M f v)))
          (rename ξ (.pair .zero (.eqTy Pa v v) (rename (· + 1) Pa) (.refl v) v)) :=
        parSteps_single (ParRed.isectFiberBeta (.refl _))
      refine kinterpLevel_back (hB ξ _ hbase) sf ?_
      have hK := hB ξ _ hbase
      have e2 : ∀ a, psubst (liftSub (kσ ξ a)) (rename (· + 2) Pa) = rename (fun i => ξ i + 1) Pa :=
        fun a => by
          rw [psubst_rename, rename_eq_psubst]; apply psubst_ext; intro i; rfl
      have eK : ∀ b0, subst0 b0 (rename (liftRen ξ)
          (.sigma .zero (.eqTy (rename (· + 1) Pa) (.var 0) (rename (· + 1) v))
            (rename (· + 2) Pa))) =
          .sigma .zero (.eqTy (rename ξ Pa) b0 (rename ξ v)) (rename (fun i => ξ i + 1) Pa) :=
        fun b0 => by
          rw [subst0_ren]; simp only [psubst, psubst_kσ_shift, kσ_zero, e2]
      rw [eK] at hK
      have wb0 := WN.back sb (wv.rename ξ)
      have hEq := eqTy_ex (l := l) (wPa.rename ξ) wb0 (wv.rename ξ)
      have e4 : subst0 (rename ξ (.refl v)) (rename (fun i => ξ i + 1) Pa) = rename ξ Pa := by
        simp only [subst0]; rw [psubst_rename, rename_eq_psubst ξ Pa]
        exact psubst_ext _ (fun _ => rfl)
      refine (canon_iff hK _).mp (canon_pair_conv ⟨_, hK⟩ ?_ ?_ ?_ ?_
        (canon_refl hEq (wv.rename ξ) (parSteps_to_conv sb) (Conv.refl _)) ?_)
      · exact wn_eqTy (wPa.rename ξ) (wv.rename ξ) (wv.rename ξ)
      · exact (wPa.rename _).rename _
      · exact Conv.map (f := fun x => .eqTy (rename ξ Pa) x (rename ξ v))
          (fun hp => ParRed.eqTy (.refl _) hp (.refl _)) (parSteps_to_conv sb).symm
      · rw [rename_rename]; exact Conv.refl _
      · rw [e4]; exact canon_rename ξ hvC
  | unit =>
    intro Pa X M f v PPa PX' g hv
    have hex := allPoly_ex .unit g.hPa g.hX g.hM (g.canon .unit hv)
    rcases hv with hn | hs
    · exact canon_ne hex (wne_unitElim (wn_of_isNf rfl) hn (wn_of_isNf rfl))
    · have hstar : Canon l (interpPoly .unit Pa X) .star :=
        ⟨_, .unit (.refl _) (fun _ => Iff.rfl), .inr (.refl _)⟩
      have hT := allPoly_ex .unit g.hPa g.hX g.hM hstar
      have hres : Canon l (allPoly .unit Pa X M .star)
          (.pair .zero (.eqTy .unitTy .star .star) .unitTy (.refl .star) .star) :=
        canon_pair hT (canon_refl (sigma_dom_ex hT) (wn_of_isNf rfl) (Conv.refl _) (Conv.refl _))
          ⟨_, .unit (.refl _) (fun _ => Iff.rfl), .inr (.refl _)⟩
      have hc : Conv (allPoly .unit Pa X M v) (allPoly .unit Pa X M .star) :=
        Conv.map (fun hp => ParRed.allPoly .unit (.refl Pa) (.refl X) (.refl M) hp) (parSteps_to_conv hs)
      exact (hres.conv hc).back ((parSteps_map (f := fun x => Term.unitElim _ x _)
        (fun hp => ParRed.unitElimCong (.refl _) hp (.refl _)) hs).trans
        (parSteps_single (ParRed.unitElimBeta (.refl _))))
  | recVar =>
    intro Pa X M f v PPa PX' g hv
    have := g.hf id v hv
    rw [rename_id'] at this
    exact this
  | sum Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X M f v PPa PX' g hv
    have hvC := g.canon (.sum Q₁ Q₂) hv
    have hex := allPoly_ex (.sum Q₁ Q₂) g.hPa g.hX g.hM hvC
    rcases hv with hn | ⟨A₀, B₀, a, hs, wA₀, wB₀, cA, cB, ha⟩ | ⟨A₀, B₀, b, hs, wA₀, wB₀, cA, cB, hb⟩
    · have g1 := g.rename (· + 1)
      have cv : ∀ Q, Canon l (interpPoly Q (rename (· + 1) Pa) (rename (· + 1) X)) (.var 0) := fun Q =>
        canon_ne (ex_interpPoly Q g1.hPa g1.hX) (wne_var 0)
      refine canon_ne hex ?_
      rw [liftAllPoly_sum_eq]
      exact wne_caseSum (ex_wn (allPoly_ex (.sum Q₁ Q₂) g1.hPa g1.hX g1.hM (cv _)))
        (ex_wn (ex_interpPoly Q₁ g.hPa g.hX)) (ex_wn (ex_interpPoly Q₂ g.hPa g.hX)) hn
        (resInl_mem Q₁ Q₂ g1.hPa g1.hX g1.hM (cv Q₁)
          (ih₁ g1 (semPoly_ne Q₁ _ _ (fun h => g.hneP _ _ h) (fun h => g.hne _ _ h) (wne_var 0)))).wn
        (resInr_mem Q₁ Q₂ g1.hPa g1.hX g1.hM (cv Q₂)
          (ih₂ g1 (semPoly_ne Q₂ _ _ (fun h => g.hneP _ _ h) (fun h => g.hne _ _ h) (wne_var 0)))).wn
    · have hres := resInl_mem Q₁ Q₂ (f := f) g.hPa g.hX g.hM (g.canon Q₁ ha) (ih₁ g ha)
      have hc : Conv (allPoly (.sum Q₁ Q₂) Pa X M v)
          (allPoly (.sum Q₁ Q₂) Pa X M (.inl (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) a)) :=
        Conv.map (fun hp => ParRed.allPoly _ (.refl Pa) (.refl X) (.refl M) hp)
          ((parSteps_to_conv hs).trans (Conv.inl_types cA cB))
      exact (hres.conv hc).back (liftAllPoly_sum_inl_red Q₁ Q₂ Pa X M f hs)
    · have hres := resInr_mem Q₁ Q₂ (f := f) g.hPa g.hX g.hM (g.canon Q₂ hb) (ih₂ g hb)
      have hc : Conv (allPoly (.sum Q₁ Q₂) Pa X M v)
          (allPoly (.sum Q₁ Q₂) Pa X M (.inr (interpPoly Q₁ Pa X) (interpPoly Q₂ Pa X) b)) :=
        Conv.map (fun hp => ParRed.allPoly _ (.refl Pa) (.refl X) (.refl M) hp)
          ((parSteps_to_conv hs).trans (Conv.inr_types cA cB))
      exact (hres.conv hc).back (liftAllPoly_sum_inr_red Q₁ Q₂ Pa X M f hs)
  | prod Q₁ Q₂ ih₁ ih₂ =>
    intro Pa X M f v PPa PX' g hv
    have hvC := g.canon (.prod Q₁ Q₂) hv
    have hex := allPoly_ex (.prod Q₁ Q₂) g.hPa g.hX g.hM hvC
    rcases hv with hn | ⟨A₀, B₀, a, b, hs, wA₀, wB₀, cA, cB, ha, hb⟩
    · have g1 := g.rename (· + 1)
      have g2 := g.rename (· + 2)
      refine canon_ne hex ?_
      rw [liftAllPoly_prod_eq]
      exact wne_letPair
        (ex_wn (allPoly_ex (.prod Q₁ Q₂) g1.hPa g1.hX g1.hM
          (canon_ne (ex_interpPoly _ g1.hPa g1.hX) (wne_var 0)))) hn
        (resProd_mem Q₁ Q₂ g2.hPa g2.hX g2.hM (canon_ne (ex_interpPoly Q₁ g2.hPa g2.hX) (wne_var 1))
          (canon_ne (ex_interpPoly Q₂ g2.hPa g2.hX) (wne_var 0))
          (ih₁ g2 (semPoly_ne Q₁ _ _ (fun h => g.hneP _ _ h) (fun h => g.hne _ _ h) (wne_var 1)))
          (ih₂ g2 (semPoly_ne Q₂ _ _ (fun h => g.hneP _ _ h) (fun h => g.hne _ _ h) (wne_var 0)))).wn
    · have hres := resProd_mem Q₁ Q₂ (f := f) g.hPa g.hX g.hM (g.canon Q₁ ha) (g.canon Q₂ hb)
        (ih₁ g ha) (ih₂ g hb)
      have hc : Conv (allPoly (.prod Q₁ Q₂) Pa X M v)
          (allPoly (.prod Q₁ Q₂) Pa X M
            (.pair .one (interpPoly Q₁ Pa X) (rename (· + 1) (interpPoly Q₂ Pa X)) a b)) :=
        Conv.map (fun hp => ParRed.allPoly _ (.refl Pa) (.refl X) (.refl M) hp)
          ((parSteps_to_conv hs).trans (Conv.pair_types cA cB))
      exact (hres.conv hc).back (liftAllPoly_prod_red Q₁ Q₂ Pa X M f hs)

/-! ## Dependent induction -/

/-- The recursive call packaged as a function, as it appears in the `indBox` reduct. -/
def indF (P : PPolyDesc) (Pa M s : Term) : Term :=
  .lam .one (.box P Pa)
    (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) s) (.var 0))

theorem indF_beta (P : PPolyDesc) (ξ : Nat → Nat) (Pa M s t : Term) :
    ParSteps (.app .one (rename ξ (indF P Pa M s)) t)
      (.indBox P (rename ξ Pa) (rename (liftRen ξ) M) (rename ξ s) t) := by
  have eM : psubst (liftSub (consSub t varSub))
      (rename (liftRen (liftRen ξ)) (rename (liftRen (· + 1)) M)) = rename (liftRen ξ) M := by
    rw [rename_rename, psubst_rename, rename_eq_psubst]
    apply psubst_ext; intro i; cases i <;> rfl
  have es : subst0 t (rename (liftRen ξ) (rename (· + 1) s)) = rename ξ s :=
    subst0_lift_shift ξ t s
  have eP : subst0 t (rename (liftRen ξ) (rename (· + 1) Pa)) = rename ξ Pa :=
    subst0_lift_shift ξ t Pa
  have h : ParRed (.app .one (rename ξ (indF P Pa M s)) t)
      (subst0 t (.indBox P (rename (liftRen ξ) (rename (· + 1) Pa))
        (rename (liftRen (liftRen ξ)) (rename (liftRen (· + 1)) M))
        (rename (liftRen ξ) (rename (· + 1) s)) (.var 0))) :=
    ParRed.appBeta (.refl _) (.refl _)
  have e : subst0 t (.indBox P (rename (liftRen ξ) (rename (· + 1) Pa))
      (rename (liftRen (liftRen ξ)) (rename (liftRen (· + 1)) M))
      (rename (liftRen ξ) (rename (· + 1) s)) (.var 0)) =
      .indBox P (rename ξ Pa) (rename (liftRen ξ) M) (rename ξ s) t := by
    show Term.indBox P (subst0 t _) (psubst (liftSub (consSub t varSub)) _) (subst0 t _) t = _
    rw [eP, eM, es]
  rw [e] at h
  exact parSteps_single h

theorem subst0_roll_step (P : PPolyDesc) (Pa M v L : Term) :
    subst0 L (psubst (liftSub (consSub v varSub))
      (subst0 (.roll P (rename (· + 2) Pa) (.var 1)) (rename (liftRen (· + 2)) M))) =
      subst0 (.roll P Pa v) M := by
  simp only [subst0]
  rw [psubst_psubst, psubst_psubst, psubst_rename]
  apply psubst_ext; intro i
  cases i with
  | zero =>
    show Term.roll P (psubst _ (rename (· + 2) Pa)) (psubst (consSub L varSub) (rename (· + 1) v)) = _
    rw [psubst_cons_rename_one]
    congr 1
    rw [psubst_rename]
    exact (psubst_ext Pa (fun _ => rfl)).trans (psubst_varSub Pa)
  | succ j => rfl

/-- Dependent induction over `box P Pa` is semantic: for a motive interpretable at every element of
`box P Pa` and a step function in the interpretation of `indBoxStepTy P Pa M`, `indBox P Pa M step t`
belongs to the interpretation of `M[t]` for every semantic `t`. -/
theorem sem_indBox (P : PPolyDesc) {l : Nat} {Pa M step : Term} {PPa Ps : Term → Prop}
    (hPa : KInterpLevel l Pa PPa) (hFam : Fam l (.box P Pa) M)
    (hstepTy : KInterpLevel l (indBoxStepTy P Pa M) Ps) (hstep : Ps step)
    {t : Term} (ht : SemBoxOpen P Pa PPa t) :
    ∃ Q, KInterpLevel l (subst0 t M) Q ∧ Q (.indBox P Pa M step t) := by
  have hPr : ∀ ξ, KInterpLevel l (rename ξ Pa) (Canon l (rename ξ Pa)) := fun ξ =>
    let ⟨_, h, _⟩ := kinterpLevel_rename l hPa ξ; canon_spec h
  have wPa : WN Pa := kinterpLevel_wn_type hPa
  have hXb : ∃ P', KInterpLevel l (.box P Pa) P' := ⟨_, kinterp_box_gen l P hPa⟩
  have canon_box : ∀ ξ (t : Term), SemBoxOpen P (rename ξ Pa) (Canon l (rename ξ Pa)) t →
      Canon l (.box P (rename ξ Pa)) t := fun ξ _ h => ⟨_, kinterp_box_gen l P (hPr ξ), h⟩
  have wM : WN M := by
    have h0 : Canon l (rename (· + 1) (.box P Pa)) (.var 0) :=
      canon_ne (ex_rename hXb _) (wne_var 0)
    obtain ⟨Q, hQ⟩ := hFam (· + 1) (.var 0) h0
    rw [← subst0_ren, subst0_var0_lift] at hQ
    exact kinterpLevel_wn_type hQ
  have wstep : WN step := kinterpLevel_wn hstepTy hstep
  have key : ∀ h ξ t, SemBoxAtOpen P (rename ξ Pa) (Canon l (rename ξ Pa)) h t →
      Canon l (psubst (kσ ξ t) M)
        (.indBox P (rename ξ Pa) (rename (liftRen ξ) M) (rename ξ step) t) := by
    intro h
    induction h with
    | zero =>
      intro ξ t ht
      exact canon_ne (hFam ξ t (canon_box ξ t ⟨0, ht⟩))
        (wne_indBox (wPa.rename _) (wM.rename _) (wstep.rename _) ht)
    | succ h ih =>
      intro ξ t ht
      have hex := hFam ξ t (canon_box ξ t ⟨h + 1, ht⟩)
      rcases ht with hn | ⟨Pb, v, hs, hwb, hcb, hv⟩
      · exact canon_ne hex (wne_indBox (wPa.rename _) (wM.rename _) (wstep.rename _) hn)
      · have g : Good l (rename ξ Pa) (.box P (rename ξ Pa)) (rename (liftRen ξ) M)
            (indF P (rename ξ Pa) (rename (liftRen ξ) M) (rename ξ step))
            (fun ζ => Canon l (rename ζ (rename ξ Pa)))
            (fun ζ => SemBoxAtOpen P (rename ζ (rename ξ Pa))
              (Canon l (rename ζ (rename ξ Pa))) h) :=
          { hPa := ⟨_, hPr ξ⟩
            hX := ⟨_, kinterp_box_gen l P (hPr ξ)⟩
            hM := hFam.rename ξ
            hsubP := fun ζ t ht => ht
            hneP := fun ζ t ht =>
              let ⟨_, hP', _⟩ := kinterpLevel_rename l (hPr ξ) ζ
              ⟨_, hP', kinterpLevel_ne hP' ht⟩
            hsub := fun ζ t ht =>
              let ⟨_, hP', _⟩ := kinterpLevel_rename l (hPr ξ) ζ
              ⟨_, kinterp_box_gen l P (canon_spec hP'), ⟨h, ht⟩⟩
            hne := fun ζ t ht => semBoxAt_ne P _ _ h ht
            hf := fun ζ t ht => by
              rw [psubst_kσ_ren]
              rw [rename_rename] at ht
              have c := ih (fun i => ζ (ξ i)) t ht
              have e1 : rename (liftRen ζ) (rename (liftRen ξ) M) =
                  rename (liftRen (fun i => ζ (ξ i))) M := by rw [rename_rename, liftRen_comp]
              have fb := indF_beta P ζ (rename ξ Pa) (rename (liftRen ξ) M) (rename ξ step) t
              rw [e1, rename_rename ζ ξ Pa, rename_rename ζ ξ step] at fb
              exact c.back fb }
        have hv' : SemPolyOpen P (rename ξ Pa) (.box P (rename ξ Pa))
            (Canon l (rename id (rename ξ Pa)))
            (SemBoxAtOpen P (rename id (rename ξ Pa)) (Canon l (rename id (rename ξ Pa))) h) v := by
          simpa only [rename_id'] using hv
        have hvB : SemPolyOpen P (rename ξ Pa) (.box P (rename ξ Pa))
            (Canon l (rename ξ Pa)) (SemBoxOpen P (rename ξ Pa) (Canon l (rename ξ Pa))) v :=
          semPoly_mono P _ _ (fun _ x => x) (fun _ h' => ⟨h, h'⟩) hv
        obtain ⟨PL, hPL, hLmem⟩ := liftAllPoly_mem P g hv'
        obtain ⟨Ps', hPs', himp⟩ := kinterpLevel_rename l hstepTy ξ
        rw [rename_indBoxStepTy] at hPs'
        have hs' : Ps' (rename ξ step) := himp _ hstep
        unfold indBoxStepTy at hPs'
        obtain ⟨PA, FB, hA, hB, hiff⟩ := kinterp_pi_inv hPs'
        have hA0 := hA id; rw [rename_id'] at hA0
        have hva : PA id v :=
          (KInterpLayer.det (kinterp_interpPoly P (hPr ξ) (kinterp_box_gen l P (hPr ξ))) hA0
            (Conv.refl _) v).mp hvB
        have h1 := ((hiff _).mp hs').2 id v hva
        have hB0 := hB id v hva; rw [rename_liftRen_id] at hB0
        obtain ⟨PA₂, FB₂, hA₂, hB₂, hiff₂⟩ := kinterp_pi_inv hB0
        have eDom : psubst (consSub v varSub)
            (allPoly P (rename (· + 1) (rename ξ Pa)) (.box P (rename (· + 1) (rename ξ Pa)))
              (rename (liftRen (· + 1)) (rename (liftRen ξ) M)) (.var 0)) =
            allPoly P (rename ξ Pa) (.box P (rename ξ Pa)) (rename (liftRen ξ) M) v := by
          simp only [psubst_allPoly, psubst, psubst_cons_rename_one, psubst_lift_cons_rename_one]
          rfl
        have hA₂0 := hA₂ id; rw [rename_id', eDom] at hA₂0
        have hLa := (kinterpLevel_det hPL hA₂0 (Conv.refl _) _).mp hLmem
        have h2 := ((hiff₂ _).mp h1).2 id _ hLa
        have hB₂0 := hB₂ id _ hLa
        rw [rename_liftRen_id, subst0_roll_step] at hB₂0
        rw [rename_id', rename_id'] at h2
        obtain ⟨Qt, hQt⟩ := hex
        have ct : Conv (subst0 (.roll P (rename ξ Pa) v) (rename (liftRen ξ) M))
            (psubst (kσ ξ t) M) := by
          rw [← subst0_ren]
          exact Conv.subst0
            ((((parSteps_to_conv hs).trans (Conv.roll_param_cong P hcb v))).symm) (Conv.refl _)
        have hmem := (kinterpLevel_det hB₂0 hQt ct _).mp h2
        exact ⟨Qt, hQt, kinterpLevel_back hQt
          ((parSteps_map (f := fun x => Term.indBox P (rename ξ Pa) _ _ x)
            (fun hp => ParRed.indBoxCong (.refl _) (.refl _) (.refl _) hp) hs).trans
            (parSteps_single (ParRed.indBoxBeta (.refl _) (.refl _) (.refl _) (.refl _)))) hmem⟩
  obtain ⟨h, ht⟩ := ht
  have ht' : SemBoxAtOpen P (rename id Pa) (Canon l (rename id Pa)) h t := by
    rw [rename_id']
    exact semBoxAt_conv P (Conv.refl _) (fun a ha => (canon_iff hPa a).mpr ha) h ht
  have := key h id t ht'
  simp only [rename_liftRen_id, rename_id'] at this
  obtain ⟨Q, hQ, hq⟩ := this
  exact ⟨Q, hQ, hq⟩

end DisplayedSelf.Core.OpenNorm
