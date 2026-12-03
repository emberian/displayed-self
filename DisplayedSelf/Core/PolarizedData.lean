/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.FunctorialBox
import DisplayedSelf.Core.Consistency

/-!
# Parameterized Polarized Data (`DisplayedSelf.Core.PolarizedData`)

Parameterized containers over an arbitrary payload type `A :^0 U_l`:

1. `ListBox A := box ppolyList A` with `nilBox`/`consBox`, the linear spine map `mapList`, and the
   functorial duplicability lifting `dupList : Π (A :^0 U_l), (A ⊸ A ⊗ A) →_ω ListBox A ⊸
   ListBox A ⊗ ListBox A` (`dupBox_parametric_typed`).
2. Indexed families `Fin n` and `Vec A n` over `ibox ppolyNat`, with `fin_zero_empty`, `vuncons`,
   and zero-cost index erasure.
3. Non-duplicability of polymorphic lists and padded streams (`list_poly_not_linearly_duplicable`,
   `stream_poly_not_linearly_duplicable`) via the abstract-type-variable oracle and linear usage.
4. Plain coinductive streams `StreamNu A := ν X. A ⊗ X` with the linear one-layer observation
   `unconsStream : StreamNu A ⊸ A ⊗^1 StreamNu A`.
-/

namespace DisplayedSelf.Core.PolarizedData

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-! ## 1. Parameterized Lists -/

/-- Lists over an arbitrary payload type `A`. -/
def ListBox (A : Term) : Term := .box ppolyList A

/-- One unrolled list layer `1 + A ⊗ ListBox A`. -/
def listLayer (A : Term) : Term :=
  .sumTy .unitTy (.sigma .one A (rename (· + 1) (ListBox A)))

def nilBox (A : Term) : Term :=
  .roll ppolyList A (.inl .unitTy (.sigma .one A (rename (· + 1) (ListBox A))) .star)

def consBox (A a xs : Term) : Term :=
  .roll ppolyList A
    (.inr .unitTy (.sigma .one A (rename (· + 1) (ListBox A)))
      (.pair .one A (rename (· + 1) (ListBox A)) a xs))

theorem listBox_wf {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ (ListBox A) (.univ l) :=
  HasQTypeM.box hA

theorem listTail_wf {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ (.sigma .one A (rename (· + 1) (ListBox A))) (.univ (uMax l l)) :=
  HasQTypeM.sigma hA (hasQTypeM_weaken0 (listBox_wf hA))

theorem nilBox_typed {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasQType Γ (zeroVec Γ.length) (nilBox A) (ListBox A) :=
  HasQTypeM.roll hA (HasQTypeM.inl HasQTypeM.unitTy (listTail_wf hA) HasQTypeM.star)

theorem consBox_typed {Γ : Ctx} {γ₁ γ₂ : Usage} {A a xs : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l))
    (ha : HasQType Γ γ₁ a A) (hxs : HasQType Γ γ₂ xs (ListBox A)) :
    HasQType Γ (addVec γ₁ γ₂) (consBox A a xs) (ListBox A) := by
  have hp := HasQTypeM.pair (σ := .one) (q := .one) hA (hasQTypeM_weaken0 (listBox_wf hA)) ha
    (by rw [subst0_rename_one]; exact hxs)
  simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hp
  exact HasQTypeM.roll hA (HasQTypeM.inr HasQTypeM.unitTy (listTail_wf hA) hp)

/-- `ListBox (var k)`. -/
abbrev LB (k : Nat) : Term := ListBox (.var k)

/-- `ListBox (var k) ⊗ ListBox (var k)` (second component under the pair binder). -/
abbrev pairLB (k : Nat) : Term := .sigma .one (LB k) (LB (k + 1))

theorem varTy {Γ : Ctx} {k l : Nat} (h : lookupCtx Γ k = some (.univ l)) :
    HasZeroType Γ (.var k) (.univ l) :=
  HasZeroType.varAt h rfl (HasQTypeM.univ l)

theorem LB_wf {Γ : Ctx} {k l : Nat} (h : lookupCtx Γ k = some (.univ l)) :
    HasZeroType Γ (LB k) (.univ l) :=
  HasQTypeM.box (varTy h)

theorem pairLB_wf {Γ : Ctx} {k l : Nat} (h : lookupCtx Γ k = some (.univ l)) :
    HasZeroType Γ (pairLB k) (.univ (uMax l l)) :=
  HasQTypeM.sigma (LB_wf h) (LB_wf (Γ := LB k :: Γ) h)

/-- Type of a linear duplicator on the type variable `var 0`, in context `[U_l]`. -/
def dupTy : Term := .pi .one (.var 0) (.sigma .one (.var 1) (.var 2))

/-- Algebra of `dupList`, in context `[ListBox A, A ⊸ A ⊗ A, U_l]`. -/
def dupListStep : Term :=
  .lam .one (.sumTy .unitTy (.sigma .one (.var 2) (pairLB 3)))
    (.caseSum .one (pairLB 4) .unitTy (.sigma .one (.var 3) (pairLB 4)) (.var 0)
      (.unitElim (pairLB 5) (.var 0)
        (.pair .one (LB 4) (LB 5) (nilBox (.var 4)) (nilBox (.var 4))))
      (.letPair .one .one (pairLB 5) (.var 0)
        (.letPair .one .one (pairLB 7) (.app .one (.var 5) (.var 1))
          (.letPair .one .one (pairLB 9) (.var 2)
            (.pair .one (LB 10) (LB 11)
              (consBox (.var 10) (.var 3) (.var 1))
              (consBox (.var 10) (.var 2) (.var 0)))))))

/-- `dupList : Π (A :^0 U_l), (A ⊸ A ⊗ A) →_ω ListBox A ⊸ ListBox A ⊗ ListBox A`. -/
def dupList (l : Nat) : Term :=
  .lam .zero (.univ l)
    (.lam .omega dupTy
      (.lam .one (LB 1)
        (foldBox ppolyList (.var 2) (pairLB 2) dupListStep (.var 0))))

/-- The type of `dupList l`. -/
def dupListTy (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .omega dupTy (.pi .one (LB 1) (pairLB 2)))

theorem dupListStep_typed (l : Nat) :
    HasQType [LB 1, dupTy, .univ l] [.zero, .omega, .zero] dupListStep
      (.pi .one (.sumTy .unitTy (.sigma .one (.var 2) (pairLB 3))) (pairLB 3)) := by
  let Γ3 : Ctx := [LB 1, dupTy, .univ l]
  let V : Term := .sumTy .unitTy (.sigma .one (.var 2) (pairLB 3))
  let Γ4 : Ctx := V :: Γ3
  let ΓL : Ctx := .unitTy :: Γ4
  let ΓR : Ctx := .sigma .one (.var 3) (pairLB 4) :: Γ4
  let Γ7 : Ctx := pairLB 5 :: .var 4 :: ΓR
  let Γ9 : Ctx := .var 7 :: .var 6 :: Γ7
  let Γ11 : Ctx := LB 9 :: LB 8 :: Γ9
  -- innermost pair
  have ha1 : HasQType Γ11 (unitVec 11 3 .one) (.var 3) (.var 10) :=
    HasQType.varAt (Γ := Γ11) (i := 3) rfl rfl (varTy rfl)
  have ha2 : HasQType Γ11 (unitVec 11 2 .one) (.var 2) (.var 10) :=
    HasQType.varAt (Γ := Γ11) (i := 2) rfl rfl (varTy rfl)
  have hr1 : HasQType Γ11 (unitVec 11 1 .one) (.var 1) (LB 10) :=
    HasQType.varAt (Γ := Γ11) (i := 1) rfl rfl (LB_wf rfl)
  have hr2 : HasQType Γ11 (unitVec 11 0 .one) (.var 0) (LB 10) :=
    HasQType.varAt (Γ := Γ11) (i := 0) rfl rfl (LB_wf rfl)
  have hc1 := consBox_typed (varTy (Γ := Γ11) (k := 10) (l := l) rfl) ha1 hr1
  have hc2 := consBox_typed (varTy (Γ := Γ11) (k := 10) (l := l) rfl) ha2 hr2
  have hp4 : HasQType Γ11
      [.one, .one, .one, .one, .zero, .zero, .zero, .zero, .zero, .zero, .zero]
      (.pair .one (LB 10) (LB 11)
        (consBox (.var 10) (.var 3) (.var 1)) (consBox (.var 10) (.var 2) (.var 0)))
      (pairLB 10) :=
    HasQTypeM.pair (σ := .one) (q := .one) (LB_wf (Γ := Γ11) (l := l) rfl)
      (LB_wf (Γ := LB 10 :: Γ11) (k := 11) (l := l) rfl) hc1 hc2
  -- split the recursive pair
  have hr : HasQType Γ9 (unitVec 9 2 .one) (.var 2) (pairLB 8) :=
    HasQType.varAt (Γ := Γ9) (i := 2) rfl rfl (pairLB_wf rfl)
  have hl3 : HasQType Γ9 [.one, .one, .one, .zero, .zero, .zero, .zero, .zero, .zero]
      (.letPair .one .one (pairLB 9) (.var 2)
        (.pair .one (LB 10) (LB 11)
          (consBox (.var 10) (.var 3) (.var 1)) (consBox (.var 10) (.var 2) (.var 0))))
      (pairLB 8) :=
    HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (A := LB 8) (B := LB 9)
      (C := pairLB 9) (γ_b := [.one, .one, .zero, .zero, .zero, .zero, .zero, .zero, .zero])
      (by decide) (LB_wf (Γ := Γ9) (l := l) rfl) (LB_wf (Γ := LB 8 :: Γ9) (k := 9) (l := l) rfl)
      (pairLB_wf (Γ := pairLB 8 :: Γ9) (k := 9) (l := l) rfl) hr hp4
  -- duplicate the head
  have hd : HasQType Γ7 (unitVec 7 5 .one) (.var 5)
      (.pi .one (.var 6) (.sigma .one (.var 7) (.var 8))) :=
    HasQType.varAt (Γ := Γ7) (i := 5) rfl rfl
      (HasQTypeM.pi (varTy (l := l) rfl)
        (HasQTypeM.sigma (varTy (Γ := .var 6 :: Γ7) (k := 7) (l := l) rfl)
          (varTy (Γ := .var 7 :: .var 6 :: Γ7) (k := 8) (l := l) rfl)))
  have ha : HasQType Γ7 (unitVec 7 1 .one) (.var 1) (.var 6) :=
    HasQType.varAt (Γ := Γ7) (i := 1) rfl rfl (varTy rfl)
  have hda : HasQType Γ7 [.zero, .one, .zero, .zero, .zero, .one, .zero]
      (.app .one (.var 5) (.var 1)) (.sigma .one (.var 6) (.var 7)) :=
    HasQTypeM.app (σ := .one) (q := .one) hd ha
  have hl2 : HasQType Γ7 [.one, .one, .zero, .zero, .zero, .one, .zero]
      (.letPair .one .one (pairLB 7) (.app .one (.var 5) (.var 1))
        (.letPair .one .one (pairLB 9) (.var 2)
          (.pair .one (LB 10) (LB 11)
            (consBox (.var 10) (.var 3) (.var 1)) (consBox (.var 10) (.var 2) (.var 0)))))
      (pairLB 6) :=
    HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (A := .var 6) (B := .var 7)
      (C := pairLB 7) (γ_b := [.one, .zero, .zero, .zero, .zero, .zero, .zero])
      (by decide) (varTy (Γ := Γ7) (l := l) rfl) (varTy (Γ := .var 6 :: Γ7) (k := 7) (l := l) rfl)
      (pairLB_wf (Γ := .sigma .one (.var 6) (.var 7) :: Γ7) (k := 7) (l := l) rfl) hda hl3
  -- split the cons cell
  have hp : HasQType ΓR (unitVec 5 0 .one) (.var 0) (.sigma .one (.var 4) (pairLB 5)) :=
    HasQType.varAt (Γ := ΓR) (i := 0) rfl rfl
      (HasQTypeM.sigma (varTy (l := l) rfl) (pairLB_wf (Γ := .var 4 :: ΓR) (k := 5) (l := l) rfl))
  have hl1 : HasQType ΓR [.one, .zero, .zero, .one, .zero]
      (.letPair .one .one (pairLB 5) (.var 0)
        (.letPair .one .one (pairLB 7) (.app .one (.var 5) (.var 1))
          (.letPair .one .one (pairLB 9) (.var 2)
            (.pair .one (LB 10) (LB 11)
              (consBox (.var 10) (.var 3) (.var 1)) (consBox (.var 10) (.var 2) (.var 0))))))
      (pairLB 4) :=
    HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (A := .var 4) (B := pairLB 5)
      (C := pairLB 5) (γ_b := [.zero, .zero, .zero, .one, .zero])
      (by decide) (varTy (Γ := ΓR) (l := l) rfl) (pairLB_wf (Γ := .var 4 :: ΓR) (k := 5) (l := l) rfl)
      (pairLB_wf (Γ := .sigma .one (.var 4) (pairLB 5) :: ΓR) (k := 5) (l := l) rfl) hp hl2
  have hright : HasQType ΓR [.one, .zero, .zero, .omega, .zero] _ (pairLB 4) :=
    HasQTypeM.subUsage hl1 (by decide)
  -- nil branch
  have hnn : HasQType ΓL [.zero, .zero, .zero, .zero, .zero]
      (.pair .one (LB 4) (LB 5) (nilBox (.var 4)) (nilBox (.var 4))) (pairLB 4) :=
    HasQTypeM.pair (σ := .one) (q := .one) (LB_wf (Γ := ΓL) (l := l) rfl)
      (LB_wf (Γ := LB 4 :: ΓL) (k := 5) (l := l) rfl)
      (nilBox_typed (varTy (Γ := ΓL) (k := 4) (l := l) rfl))
      (nilBox_typed (varTy (Γ := ΓL) (k := 4) (l := l) rfl))
  have hu : HasQType ΓL (unitVec 5 0 .one) (.var 0) .unitTy :=
    HasQType.varAt (Γ := ΓL) (i := 0) rfl rfl HasQTypeM.unitTy
  have hleft0 : HasQType ΓL [.one, .zero, .zero, .zero, .zero]
      (.unitElim (pairLB 5) (.var 0)
        (.pair .one (LB 4) (LB 5) (nilBox (.var 4)) (nilBox (.var 4)))) (pairLB 4) :=
    HasQTypeM.unitElim (C := pairLB 5) (pairLB_wf (Γ := .unitTy :: ΓL) (k := 5) (l := l) rfl) hu hnn
  have hleft : HasQType ΓL [.one, .zero, .zero, .omega, .zero] _ (pairLB 4) :=
    HasQTypeM.subUsage hleft0 (by decide)
  -- case split
  have hv : HasQType Γ4 (unitVec 4 0 .one) (.var 0)
      (.sumTy .unitTy (.sigma .one (.var 3) (pairLB 4))) :=
    HasQType.varAt (Γ := Γ4) (i := 0) rfl rfl
      (HasQTypeM.sumTy HasQTypeM.unitTy
        (HasQTypeM.sigma (varTy (l := l) rfl) (pairLB_wf (Γ := .var 3 :: Γ4) (k := 4) (l := l) rfl)))
  have eL : inlMotive .unitTy (.sigma .one (.var 3) (pairLB 4)) (pairLB 4) = pairLB 4 := rfl
  have eR : inrMotive .unitTy (.sigma .one (.var 3) (pairLB 4)) (pairLB 4) = pairLB 4 := rfl
  have hcase : HasQType Γ4 [.one, .zero, .omega, .zero] _ (pairLB 3) :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := pairLB 4) (A := .unitTy)
      (B := .sigma .one (.var 3) (pairLB 4)) (γ_br := [.zero, .zero, .omega, .zero])
      (by decide) HasQTypeM.unitTy
      (HasQTypeM.sigma (varTy (Γ := Γ4) (l := l) rfl) (pairLB_wf (Γ := .var 3 :: Γ4) (k := 4) (l := l) rfl))
      (pairLB_wf (Γ := .sumTy .unitTy (.sigma .one (.var 3) (pairLB 4)) :: Γ4) (k := 4) (l := l) rfl)
      hv (eL ▸ hleft) (eR ▸ hright)
  exact HasQTypeM.lam (σ := .one) (q := .one)
    (HasQTypeM.sumTy HasQTypeM.unitTy
      (HasQTypeM.sigma (varTy (Γ := Γ3) (l := l) rfl) (pairLB_wf (Γ := .var 2 :: Γ3) (k := 3) (l := l) rfl)))
    (pairLB_wf (Γ := Γ4) (k := 3) (l := l) rfl) hcase

/-- **Functorial duplicability lifting**: a linear duplicator on the payload type lifts to a
linear duplicator on lists, for every payload universe level. -/
theorem dupBox_parametric_typed (l : Nat) : HasQType [] [] (dupList l) (dupListTy l) := by
  let Γ3 : Ctx := [LB 1, dupTy, .univ l]
  have hx : HasQType Γ3 [.one, .zero, .zero] (.var 0) (LB 2) :=
    HasQType.varAt (Γ := Γ3) (i := 0) rfl rfl (LB_wf rfl)
  have hfold : HasQType Γ3 [.one, .omega, .zero]
      (foldBox ppolyList (.var 2) (pairLB 2) dupListStep (.var 0)) (pairLB 2) :=
    foldBox_typed (σ := .one) (γ_s := [.zero, .one, .zero]) (P := ppolyList) (Pa := .var 2)
      (R := pairLB 2) rfl
      (varTy (Γ := Γ3) (l := l) rfl) (pairLB_wf (Γ := Γ3) (l := l) rfl)
      (dupListStep_typed l) hx
  have hdupTy : HasZeroType [.univ l] dupTy (.univ (uMax l (uMax l l))) :=
    HasQTypeM.pi (varTy rfl)
      (HasQTypeM.sigma (varTy (Γ := [.var 0, .univ l]) (k := 1) (l := l) rfl)
        (varTy (Γ := [.var 1, .var 0, .univ l]) (k := 2) (l := l) rfl))
  have h3 : HasQType [dupTy, .univ l] [.omega, .zero] _ (.pi .one (LB 1) (pairLB 2)) :=
    HasQTypeM.lam (σ := .one) (q := .one) (LB_wf (Γ := [dupTy, .univ l]) (l := l) rfl)
      (pairLB_wf (Γ := Γ3) (l := l) rfl) hfold
  have h2 : HasQType [.univ l] [.zero] _ (.pi .omega dupTy (.pi .one (LB 1) (pairLB 2))) :=
    HasQTypeM.lam (σ := .one) (q := .omega) hdupTy
      (HasQTypeM.pi (LB_wf (Γ := [dupTy, .univ l]) (l := l) rfl) (pairLB_wf (Γ := Γ3) (l := l) rfl)) h3
  exact HasQTypeM.lam (σ := .one) (q := .zero) (HasQTypeM.univ l)
    (HasQTypeM.pi hdupTy
      (HasQTypeM.pi (LB_wf (Γ := [dupTy, .univ l]) (l := l) rfl) (pairLB_wf (Γ := Γ3) (l := l) rfl))) h2

/-! ### Linear spine map -/

/-- Algebra of `mapList`, in context `[ListBox A, A ⊸ B, U (B), U (A)]`. -/
def mapListStep : Term :=
  .lam .one (.sumTy .unitTy (.sigma .one (.var 3) (LB 3)))
    (.caseSum .one (LB 4) .unitTy (.sigma .one (.var 4) (LB 4)) (.var 0)
      (.unitElim (LB 5) (.var 0) (nilBox (.var 4)))
      (.letPair .one .one (LB 5) (.var 0)
        (consBox (.var 6) (.app .one (.var 5) (.var 1)) (.var 0))))

/-- `mapList : Π (A :^0 U_l₁) (B :^0 U_l₂), (A ⊸ B) →_ω ListBox A ⊸ ListBox B`. -/
def mapList (l₁ l₂ : Nat) : Term :=
  .lam .zero (.univ l₁)
    (.lam .zero (.univ l₂)
      (.lam .omega (.pi .one (.var 1) (.var 1))
        (.lam .one (LB 2)
          (foldBox ppolyList (.var 3) (LB 2) mapListStep (.var 0)))))

def mapListTy (l₁ l₂ : Nat) : Term :=
  .pi .zero (.univ l₁)
    (.pi .zero (.univ l₂)
      (.pi .omega (.pi .one (.var 1) (.var 1)) (.pi .one (LB 2) (LB 2))))

theorem mapListStep_typed (l₁ l₂ : Nat) :
    HasQType [LB 2, .pi .one (.var 1) (.var 1), .univ l₂, .univ l₁]
      [.zero, .omega, .zero, .zero] mapListStep
      (.pi .one (.sumTy .unitTy (.sigma .one (.var 3) (LB 3))) (LB 3)) := by
  let Γ4 : Ctx := [LB 2, .pi .one (.var 1) (.var 1), .univ l₂, .univ l₁]
  let Γ5 : Ctx := .sumTy .unitTy (.sigma .one (.var 3) (LB 3)) :: Γ4
  let ΓL : Ctx := .unitTy :: Γ5
  let ΓR : Ctx := .sigma .one (.var 4) (LB 4) :: Γ5
  let Γ8 : Ctx := LB 5 :: .var 5 :: ΓR
  have hf : HasQType Γ8 (unitVec 8 5 .one) (.var 5) (.pi .one (.var 7) (.var 7)) :=
    HasQType.varAt (Γ := Γ8) (i := 5) rfl rfl
      (HasQTypeM.pi (varTy (l := l₁) rfl) (varTy (Γ := .var 7 :: Γ8) (k := 7) (l := l₂) rfl))
  have ha : HasQType Γ8 (unitVec 8 1 .one) (.var 1) (.var 7) :=
    HasQType.varAt (Γ := Γ8) (i := 1) rfl rfl (varTy (l := l₁) rfl)
  have hfa : HasQType Γ8 [.zero, .one, .zero, .zero, .zero, .one, .zero, .zero]
      (.app .one (.var 5) (.var 1)) (.var 6) :=
    HasQTypeM.app (σ := .one) (q := .one) hf ha
  have hr : HasQType Γ8 (unitVec 8 0 .one) (.var 0) (LB 6) :=
    HasQType.varAt (Γ := Γ8) (i := 0) rfl rfl (LB_wf (l := l₂) rfl)
  have hcons : HasQType Γ8 [.one, .one, .zero, .zero, .zero, .one, .zero, .zero]
      (consBox (.var 6) (.app .one (.var 5) (.var 1)) (.var 0)) (LB 6) :=
    consBox_typed (varTy (Γ := Γ8) (k := 6) (l := l₂) rfl) hfa hr
  have hp : HasQType ΓR (unitVec 6 0 .one) (.var 0) (.sigma .one (.var 5) (LB 5)) :=
    HasQType.varAt (Γ := ΓR) (i := 0) rfl rfl
      (HasQTypeM.sigma (varTy (l := l₁) rfl) (LB_wf (Γ := .var 5 :: ΓR) (k := 5) (l := l₂) rfl))
  have hl : HasQType ΓR [.one, .zero, .zero, .one, .zero, .zero]
      (.letPair .one .one (LB 5) (.var 0)
        (consBox (.var 6) (.app .one (.var 5) (.var 1)) (.var 0))) (LB 4) :=
    HasQTypeM.letPair (σ := .one) (q := .one) (r := .one) (A := .var 5) (B := LB 5)
      (C := LB 5) (γ_b := [.zero, .zero, .zero, .one, .zero, .zero])
      (by decide) (varTy (Γ := ΓR) (l := l₁) rfl) (LB_wf (Γ := .var 5 :: ΓR) (k := 5) (l := l₂) rfl)
      (LB_wf (Γ := .sigma .one (.var 5) (LB 5) :: ΓR) (k := 5) (l := l₂) rfl) hp hcons
  have hright : HasQType ΓR [.one, .zero, .zero, .omega, .zero, .zero] _ (LB 4) :=
    HasQTypeM.subUsage hl (by decide)
  have hu : HasQType ΓL (unitVec 6 0 .one) (.var 0) .unitTy :=
    HasQType.varAt (Γ := ΓL) (i := 0) rfl rfl HasQTypeM.unitTy
  have hleft0 : HasQType ΓL [.one, .zero, .zero, .zero, .zero, .zero]
      (.unitElim (LB 5) (.var 0) (nilBox (.var 4))) (LB 4) :=
    HasQTypeM.unitElim (C := LB 5) (LB_wf (Γ := .unitTy :: ΓL) (k := 5) (l := l₂) rfl) hu
      (nilBox_typed (varTy (Γ := ΓL) (k := 4) (l := l₂) rfl))
  have hleft : HasQType ΓL [.one, .zero, .zero, .omega, .zero, .zero] _ (LB 4) :=
    HasQTypeM.subUsage hleft0 (by decide)
  have hv : HasQType Γ5 (unitVec 5 0 .one) (.var 0)
      (.sumTy .unitTy (.sigma .one (.var 4) (LB 4))) :=
    HasQType.varAt (Γ := Γ5) (i := 0) rfl rfl
      (HasQTypeM.sumTy HasQTypeM.unitTy
        (HasQTypeM.sigma (varTy (l := l₁) rfl) (LB_wf (Γ := .var 4 :: Γ5) (k := 4) (l := l₂) rfl)))
  have eL : inlMotive .unitTy (.sigma .one (.var 4) (LB 4)) (LB 4) = LB 4 := rfl
  have eR : inrMotive .unitTy (.sigma .one (.var 4) (LB 4)) (LB 4) = LB 4 := rfl
  have hcase : HasQType Γ5 [.one, .zero, .omega, .zero, .zero] _ (LB 3) :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := LB 4) (A := .unitTy)
      (B := .sigma .one (.var 4) (LB 4)) (γ_br := [.zero, .zero, .omega, .zero, .zero])
      (by decide) HasQTypeM.unitTy
      (HasQTypeM.sigma (varTy (Γ := Γ5) (l := l₁) rfl) (LB_wf (Γ := .var 4 :: Γ5) (k := 4) (l := l₂) rfl))
      (LB_wf (Γ := .sumTy .unitTy (.sigma .one (.var 4) (LB 4)) :: Γ5) (k := 4) (l := l₂) rfl)
      hv (eL ▸ hleft) (eR ▸ hright)
  exact HasQTypeM.lam (σ := .one) (q := .one)
    (HasQTypeM.sumTy HasQTypeM.unitTy
      (HasQTypeM.sigma (varTy (Γ := Γ4) (l := l₁) rfl) (LB_wf (Γ := .var 3 :: Γ4) (k := 3) (l := l₂) rfl)))
    (LB_wf (Γ := Γ5) (k := 3) (l := l₂) rfl) hcase

/-- The linear spine map is typed for arbitrary payload types `A :^0 U_l₁`, `B :^0 U_l₂`. -/
theorem mapList_typed (l₁ l₂ : Nat) : HasQType [] [] (mapList l₁ l₂) (mapListTy l₁ l₂) := by
  let F : Term := .pi .one (.var 1) (.var 1)
  let Γ3 : Ctx := [F, .univ l₂, .univ l₁]
  let Γ4 : Ctx := LB 2 :: Γ3
  have hF : HasZeroType [.univ l₂, .univ l₁] F (.univ (uMax l₁ l₂)) :=
    HasQTypeM.pi (varTy rfl) (varTy (Γ := [.var 1, .univ l₂, .univ l₁]) (k := 1) (l := l₂) rfl)
  have hx : HasQType Γ4 [.one, .zero, .zero, .zero] (.var 0) (LB 3) :=
    HasQType.varAt (Γ := Γ4) (i := 0) rfl rfl (LB_wf (l := l₁) rfl)
  have hfold : HasQType Γ4 [.one, .omega, .zero, .zero]
      (foldBox ppolyList (.var 3) (LB 2) mapListStep (.var 0)) (LB 2) :=
    foldBox_typed (σ := .one) (γ_s := [.zero, .one, .zero, .zero]) (P := ppolyList) (Pa := .var 3)
      (R := LB 2) rfl (varTy (Γ := Γ4) (l := l₁) rfl) (LB_wf (Γ := Γ4) (l := l₂) rfl)
      (mapListStep_typed l₁ l₂) hx
  have hT4 : HasZeroType Γ3 (.pi .one (LB 2) (LB 2)) (.univ (uMax l₁ l₂)) :=
    HasQTypeM.pi (LB_wf (Γ := Γ3) (l := l₁) rfl) (LB_wf (Γ := Γ4) (l := l₂) rfl)
  have h4 : HasQType Γ3 [.omega, .zero, .zero] _ (.pi .one (LB 2) (LB 2)) :=
    HasQTypeM.lam (σ := .one) (q := .one) (LB_wf (Γ := Γ3) (l := l₁) rfl)
      (LB_wf (Γ := Γ4) (l := l₂) rfl) hfold
  have h3 : HasQType [.univ l₂, .univ l₁] [.zero, .zero] _ (.pi .omega F (.pi .one (LB 2) (LB 2))) :=
    HasQTypeM.lam (σ := .one) (q := .omega) hF hT4 h4
  have h2 : HasQType [.univ l₁] [.zero] _
      (.pi .zero (.univ l₂) (.pi .omega F (.pi .one (LB 2) (LB 2)))) :=
    HasQTypeM.lam (σ := .one) (q := .zero) (HasQTypeM.univ l₂) (HasQTypeM.pi hF hT4) h3
  exact HasQTypeM.lam (σ := .one) (q := .zero) (HasQTypeM.univ l₁)
    (HasQTypeM.pi (HasQTypeM.univ l₂) (HasQTypeM.pi hF hT4)) h2

/-- The linear function type `Bool ⊸ Bool`. -/
def boolFn : Term := .pi .one boolTy boolTy

theorem boolFn_wf (Γ : Ctx) : HasZeroType Γ boolFn (.univ 0) :=
  HasQTypeM.pi HasQTypeM.boolTy_wf HasQTypeM.boolTy_wf

/-- Lists of linear functions admit the linear spine traversal:
`mapList` instantiates at `ListBox (Bool ⊸ Bool)`. -/
theorem mapList_linear_fn_typed :
    HasQType [] [] (.app .zero (.app .zero (mapList 0 0) boolFn) boolFn)
      (.pi .omega (.pi .one boolFn boolFn)
        (.pi .one (ListBox boolFn) (ListBox boolFn))) := by
  have h1 := HasQTypeM.app (σ := .one) (q := .zero) (mapList_typed 0 0) (boolFn_wf [])
  have h2 := HasQTypeM.app (σ := .one) (q := .zero) h1 (boolFn_wf [])
  exact h2

/-- Lists of linear functions are well-formed at `U₀` and inhabited by linear data. -/
theorem listBox_boolFn_wf (Γ : Ctx) : HasZeroType Γ (ListBox boolFn) (.univ 0) :=
  listBox_wf (boolFn_wf Γ)

/-! ### Computation on a concrete instance -/

/-- The list `[true, false] : ListBox Bool`. -/
def boolListTF : Term := consBox boolTy trueB (consBox boolTy falseB (nilBox boolTy))

/-- `dupList` at `A := Bool` with the catamorphic boolean duplicator copies `[true, false]`. -/
theorem dupList_bool_conv :
    Conv (.app .one (.app .omega (.app .zero (dupList 0) boolTy) (FunctorialBox.dupBox ppolyBool))
        boolListTF)
      (.pair .one (ListBox boolTy) (ListBox boolTy) boolListTF boolListTF) :=
  conv_of_cdIter (j := 40) (k := 40) rfl

/-- The same instance copies the empty list. -/
theorem dupList_nil_conv :
    Conv (.app .one (.app .omega (.app .zero (dupList 0) boolTy) (FunctorialBox.dupBox ppolyBool))
        (nilBox boolTy))
      (.pair .one (ListBox boolTy) (ListBox boolTy) (nilBox boolTy) (nilBox boolTy)) :=
  conv_of_cdIter (j := 20) (k := 20) rfl

/-! ## 2. Parameterized Indexed Families: `Fin n` and `Vec A n` -/

/-- `Fin n`. -/
def Fin (n : Term) : Term := .ibox ppolyNat finIPoly .unitTy n

/-- `Vec A n` for an arbitrary payload type `A`. -/
def Vec (A n : Term) : Term := .ibox ppolyNat vecIPoly A n

theorem finIPoly_wf : wfIPolyDesc ppolyNat [ppolyNat] finIPoly = true := by
  simp [wfIPolyDesc, finIPoly, checkPolyBox, checkPolyLayer, succExpr, lookupCtx, ppolyNat]

theorem vecIPoly_wf : wfIPolyDesc ppolyNat [ppolyNat] vecIPoly = true := by
  simp [wfIPolyDesc, vecIPoly, checkPolyBox, checkPolyLayer, succExpr, zeroExpr, lookupCtx, ppolyNat]

theorem fin_wf {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (Fin n) (.univ 0) :=
  HasQTypeM.ibox finIPoly_wf HasQTypeM.unitTy hn

theorem vec_wf {Γ : Ctx} {A n : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (Vec A n) (.univ l) :=
  HasQTypeM.ibox vecIPoly_wf hA hn

/-- `Vec (Bool ⊸ Bool) n` is a well-formed type at `U₀`. -/
theorem vec_boolFn_wf {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (Vec boolFn n) (.univ 0) :=
  vec_wf (boolFn_wf Γ) hn

/-- Left summand of the `Vec` layer at index `n`: `Σ (_ :^0 0 = n), 1`. -/
def vecL (n : Term) : Term := .sigma .zero (.eqTy natTy zeroNat n) .unitTy

/-- A cons cell `A' ⊗ Vec A' idx`. -/
def vecCell (A' idx : Term) : Term :=
  .sigma .one A' (rename (· + 1) (Vec A' idx))

/-- Body of the right summand, under the erased predecessor binder. -/
def vecR2 (A n : Term) : Term :=
  .sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n))
    (vecCell (rename (· + 1) (rename (· + 1) A)) (.var 1))

/-- Right summand of the `Vec` layer at index `n`: `Σ (k :^0 Nat) (_ :^0 succ k = n), A ⊗ Vec A k`. -/
def vecR (A n : Term) : Term := .sigma .zero natTy (vecR2 A n)

theorem interpIPoly_vec (A n : Term) :
    interpIPoly ppolyNat vecIPoly vecIPoly A [n] = .sumTy (vecL n) (vecR A n) := rfl

def vnil (A : Term) : Term :=
  .iroll ppolyNat vecIPoly A zeroNat
    (.inl (vecL zeroNat) (vecR A zeroNat)
      (.pair .zero (.eqTy natTy zeroNat zeroNat) .unitTy (.refl zeroNat) .star))

def vcons (A n a xs : Term) : Term :=
  .iroll ppolyNat vecIPoly A (succNat n)
    (.inr (vecL (succNat n)) (vecR A (succNat n))
      (.pair .zero natTy (vecR2 A (succNat n)) n
        (.pair .zero (.eqTy natTy (succNat n) (succNat n))
          (vecCell (rename (· + 1) A) (rename (· + 1) n))
          (.refl (succNat n))
          (.pair .one A (rename (· + 1) (Vec A n)) a xs))))

/-- Left and right summands of the `Fin` layer at index `n`. -/
def finL (n : Term) : Term :=
  .sigma .zero natTy (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n)) .unitTy)

def finR (n : Term) : Term :=
  .sigma .zero natTy
    (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n)) (Fin (.var 1)))

theorem interpIPoly_fin (n : Term) :
    interpIPoly ppolyNat finIPoly finIPoly .unitTy [n] = .sumTy (finL n) (finR n) := rfl

/-- `fzero : Fin (succ n)`. -/
def fzero (n : Term) : Term :=
  .iroll ppolyNat finIPoly .unitTy (succNat n)
    (.inl (finL (succNat n)) (finR (succNat n))
      (.pair .zero natTy
        (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) (succNat n))) .unitTy) n
        (.pair .zero (.eqTy natTy (succNat n) (succNat n)) .unitTy (.refl (succNat n)) .star)))

/-- `fsucc x : Fin (succ n)` for `x : Fin n`. -/
def fsucc (n x : Term) : Term :=
  .iroll ppolyNat finIPoly .unitTy (succNat n)
    (.inr (finL (succNat n)) (finR (succNat n))
      (.pair .zero natTy
        (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) (succNat n))) (Fin (.var 1))) n
        (.pair .zero (.eqTy natTy (succNat n) (succNat n)) (Fin (rename (· + 1) n))
          (.refl (succNat n)) x)))

/-! ### Zero-cost index erasure -/

theorem erase_vnil (A : Term) : erase (vnil A) = .rInl .rUnit := rfl

/-- Indices and equality guards vanish: a `Vec` cons cell erases to an unindexed list cons cell. -/
theorem erase_vcons (A n a xs : Term) :
    erase (vcons A n a xs) = .rInr (.rPair (erase a) (erase xs)) := rfl

theorem erase_fzero (n : Term) : erase (fzero n) = .rInl .rUnit := rfl

/-- `Fin` erases to an unindexed unary natural. -/
theorem erase_fsucc (n x : Term) : erase (fsucc n x) = .rInr (erase x) := rfl

theorem erase_vec_eq_erase_list (A n a xs ys : Term) (h : erase xs = erase ys) :
    erase (vcons A n a xs) = erase (consBox A a ys) := by
  rw [erase_vcons, h]; rfl

/-! ### Constructor typing for arbitrary `A :^0 U_l` -/

theorem vecLayer_wf {Γ : Ctx} {A n : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (.sumTy (vecL n) (vecR A n)) (.univ l) := by
  have h := interpIPoly_wf_level (I := ppolyNat) (D_root := vecIPoly) (D := vecIPoly)
    vecIPoly_wf vecIPoly_wf hA (EnvTyped.singleton hn)
  rwa [interpIPoly_vec] at h

theorem finLayer_wf {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasZeroType Γ (.sumTy (finL n) (finR n)) (.univ 0) := by
  have h := interpIPoly_wf_level (I := ppolyNat) (D_root := finIPoly) (D := finIPoly) (l := 0)
    finIPoly_wf finIPoly_wf HasQTypeM.unitTy (EnvTyped.singleton hn)
  rwa [interpIPoly_fin] at h

theorem vnil_typed {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasQType Γ (zeroVec Γ.length) (vnil A) (Vec A zeroNat) := by
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (vecLayer_wf hA (HasQTypeM.zeroNat_typed (Γ := Γ)))
  have hEq : HasZeroType Γ (.eqTy natTy zeroNat zeroNat) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf HasQTypeM.zeroNat_typed HasQTypeM.zeroNat_typed
  have hp := HasQTypeM.pair (σ := .one) (q := .zero) (B := .unitTy) hEq HasQTypeM.unitTy
    (HasQTypeM.refl HasQTypeM.natTy_wf HasQTypeM.zeroNat_typed) HasQTypeM.star
  simp only [scaleVec_zeroVec, addVec_zeroVec] at hp
  exact HasQTypeM.iroll vecIPoly_wf hA HasQTypeM.zeroNat_typed (HasQTypeM.inl hL hR hp)

theorem subst0_vecR2 (A n : Term) :
    subst0 n (vecR2 A (succNat n)) =
      .sigma .zero (.eqTy natTy (succNat n) (succNat n))
        (vecCell (rename (· + 1) A) (rename (· + 1) n)) := by
  have h1 : ∀ t, psubst (consSub n varSub) (rename (· + 1) t) = t := fun t => subst0_rename_one n t
  simp only [vecR2, vecCell, Vec, subst0, psubst, rename, liftSub, consSub, psubst_lift1_shift,
    psubst_succNat, rename_succNat, h1]

theorem subst0_vecCell (u A n : Term) :
    subst0 u (vecCell (rename (· + 1) A) (rename (· + 1) n)) =
      .sigma .one A (rename (· + 1) (Vec A n)) := by
  have h1 : ∀ t, psubst (consSub u varSub) (rename (· + 1) t) = t := fun t => subst0_rename_one u t
  simp only [vecCell, Vec, subst0, psubst, rename, psubst_lift1_shift, h1]

theorem vcons_typed {Γ : Ctx} {γ₁ γ₂ : Usage} {A n a xs : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy)
    (ha : HasQType Γ γ₁ a A) (hxs : HasQType Γ γ₂ xs (Vec A n)) :
    HasQType Γ (addVec γ₁ γ₂) (vcons A n a xs) (Vec A (succNat n)) := by
  have hsn : HasZeroType Γ (succNat n) natTy := HasQTypeM.succNat_typed hn
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (vecLayer_wf hA hsn)
  obtain ⟨_, _, _, hR2⟩ := sigma_type_inv hR
  have hEq : HasZeroType Γ (.eqTy natTy (succNat n) (succNat n)) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf hsn hsn
  have hCell : HasZeroType (.eqTy natTy (succNat n) (succNat n) :: Γ)
      (vecCell (rename (· + 1) A) (rename (· + 1) n)) (.univ (uMax l l)) :=
    HasQTypeM.sigma (hasQTypeM_weaken0 hA)
      (hasQTypeM_weaken0 (vec_wf (hasQTypeM_weaken0 hA) (hasQTypeM_weaken0 hn)))
  have hp3 := HasQTypeM.pair (σ := .one) (q := .one) hA (hasQTypeM_weaken0 (vec_wf hA hn)) ha
    (by rw [subst0_rename_one]; exact hxs)
  simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hp3
  have hlen : (addVec γ₁ γ₂).length = Γ.length := hasQTypeM_length hp3
  have hp2 := HasQTypeM.pair (σ := .one) (q := .zero) hEq hCell
    (HasQTypeM.refl HasQTypeM.natTy_wf hsn) (by rw [subst0_vecCell]; exact hp3)
  simp only [scaleVec_zeroVec] at hp2
  rw [← hlen, zero_addVec] at hp2
  have hp1 := HasQTypeM.pair (σ := .one) (q := .zero) HasQTypeM.natTy_wf hR2 hn
    (by rw [subst0_vecR2]; exact hp2)
  simp only [scaleVec_zeroVec] at hp1
  rw [← hlen, zero_addVec] at hp1
  exact HasQTypeM.iroll vecIPoly_wf hA hsn (HasQTypeM.inr hL hR hp1)

/-- `vcons` at the linear payload type `Bool ⊸ Bool`. -/
theorem vcons_boolFn_typed {Γ : Ctx} {γ₁ γ₂ : Usage} {n a xs : Term}
    (hn : HasZeroType Γ n natTy)
    (ha : HasQType Γ γ₁ a boolFn) (hxs : HasQType Γ γ₂ xs (Vec boolFn n)) :
    HasQType Γ (addVec γ₁ γ₂) (vcons boolFn n a xs) (Vec boolFn (succNat n)) :=
  vcons_typed (boolFn_wf Γ) hn ha hxs

theorem subst0_finBody (n T : Term) (hT : ∀ σ, psubst (liftSub σ) T = T) :
    subst0 n (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) (succNat n))) T) =
      .sigma .zero (.eqTy natTy (succNat n) (succNat n)) T := by
  have h1 : ∀ t, psubst (consSub n varSub) (rename (· + 1) t) = t := fun t => subst0_rename_one n t
  simp only [subst0, psubst, rename_succNat, psubst_succNat, h1, hT]
  rfl

theorem fzero_typed {Γ : Ctx} {n : Term} (hn : HasZeroType Γ n natTy) :
    HasQType Γ (zeroVec Γ.length) (fzero n) (Fin (succNat n)) := by
  have hsn : HasZeroType Γ (succNat n) natTy := HasQTypeM.succNat_typed hn
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (finLayer_wf hsn)
  obtain ⟨_, _, _, hL2⟩ := sigma_type_inv hL
  have hEq : HasZeroType Γ (.eqTy natTy (succNat n) (succNat n)) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf hsn hsn
  have hp2 := HasQTypeM.pair (σ := .one) (q := .zero) (B := .unitTy) hEq HasQTypeM.unitTy
    (HasQTypeM.refl HasQTypeM.natTy_wf hsn) HasQTypeM.star
  simp only [scaleVec_zeroVec, addVec_zeroVec] at hp2
  have hp1 := HasQTypeM.pair (σ := .one) (q := .zero) HasQTypeM.natTy_wf hL2 hn
    (by rw [subst0_finBody n .unitTy (fun _ => rfl)]; exact hp2)
  simp only [scaleVec_zeroVec, addVec_zeroVec] at hp1
  exact HasQTypeM.iroll finIPoly_wf HasQTypeM.unitTy hsn (HasQTypeM.inl hL hR hp1)

theorem fsucc_typed {Γ : Ctx} {γ : Usage} {n x : Term} (hn : HasZeroType Γ n natTy)
    (hx : HasQType Γ γ x (Fin n)) :
    HasQType Γ γ (fsucc n x) (Fin (succNat n)) := by
  have hsn : HasZeroType Γ (succNat n) natTy := HasQTypeM.succNat_typed hn
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (finLayer_wf hsn)
  obtain ⟨_, _, _, hR2⟩ := sigma_type_inv hR
  have hEq : HasZeroType Γ (.eqTy natTy (succNat n) (succNat n)) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf hsn hsn
  have hlen : γ.length = Γ.length := hasQTypeM_length hx
  have h1 : ∀ u t, psubst (consSub u varSub) (rename (· + 1) t) = t := fun u t => subst0_rename_one u t
  have e2 : subst0 (.refl (succNat n)) (Fin (rename (· + 1) n)) = Fin n := by
    simp only [Fin, subst0, psubst, h1]
  have e1 : subst0 n (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) (succNat n)))
        (Fin (.var 1))) =
      .sigma .zero (.eqTy natTy (succNat n) (succNat n)) (Fin (rename (· + 1) n)) := by
    simp only [Fin, subst0, psubst, rename_succNat, psubst_succNat, h1, liftSub, consSub]
  have hp2 := HasQTypeM.pair (σ := .one) (q := .zero) hEq
    (fin_wf (hasQTypeM_weaken0 hn)) (HasQTypeM.refl HasQTypeM.natTy_wf hsn)
    (by rw [e2]; exact hx)
  simp only [scaleVec_zeroVec] at hp2
  rw [← hlen, zero_addVec] at hp2
  have hp1 := HasQTypeM.pair (σ := .one) (q := .zero) HasQTypeM.natTy_wf hR2 hn
    (by rw [e1]; exact hp2)
  simp only [scaleVec_zeroVec] at hp1
  rw [← hlen, zero_addVec] at hp1
  exact HasQTypeM.iroll finIPoly_wf HasQTypeM.unitTy hsn (HasQTypeM.inr hL hR hp1)

/-! ### Destructuring displayed-algebra hypotheses -/

theorem pairMotive_weaken (q : Grade) (A B T : Term) :
    pairMotive q A B (rename (· + 1) T) = rename (· + 2) T := by
  simp only [pairMotive]
  rw [psubst_rename, rename_eq_psubst (· + 2) T]
  rfl

theorem rename_one_one (t : Term) : rename (· + 1) (rename (· + 1) t) = rename (· + 2) t := by
  rw [rename_rename]

/-- One `letPair` step on the newest variable against a weakened result type. The continuation
receives the transport of earlier facts into the extended context, the well-formedness of the
new head type, and the typings of the two new variables. -/
theorem peel {Δ : Ctx} {γ : Usage} {q : Grade} {A B T body : Term} {l l₃ : Nat}
    (hwf : HasZeroType Δ (.sigma q A B) (.univ l))
    (hT : HasZeroType (.sigma q A B :: Δ) T (.univ l₃))
    (hbody :
      (∀ {σ : Mode} {γ₀ : Usage} {t X : Term}, HasQTypeM σ (.sigma q A B :: Δ) γ₀ t X →
        HasQTypeM σ (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
          (.zero :: .zero :: γ₀) (rename (· + 2) t) (rename (· + 2) X)) →
      (∀ l₂ : Nat, HasZeroType (rename (· + 1) A :: .sigma q A B :: Δ)
        (rename (liftRen (· + 1)) B) (.univ l₂) →
      HasQType (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
        (.one :: .zero :: .zero :: zeroVec Δ.length) (.var 0)
        (rename (· + 1) (rename (liftRen (· + 1)) B)) →
      HasQType (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
        (.zero :: .one :: .zero :: zeroVec Δ.length) (.var 1)
        (rename (· + 2) (rename (· + 1) A)) →
      HasQType (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
        (.one :: q :: .zero :: γ) body (rename (· + 2) T))) :
    HasQType (.sigma q A B :: Δ) (.one :: γ)
      (.letPair q .one (rename (· + 1) T) (.var 0) body) T := by
  have hwfS := hasQTypeM_weaken0 (W := .sigma q A B) hwf
  obtain ⟨l₁, l₂, hA', hB'⟩ := sigma_type_inv hwfS
  have wk : ∀ {σ : Mode} {γ₀ : Usage} {t X : Term}, HasQTypeM σ (.sigma q A B :: Δ) γ₀ t X →
      HasQTypeM σ (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
        (.zero :: .zero :: γ₀) (rename (· + 2) t) (rename (· + 2) X) := by
    intro σ γ₀ t X h
    have h2 := hasQTypeM_weaken0 (W := rename (liftRen (· + 1)) B)
      (hasQTypeM_weaken0 (W := rename (· + 1) A) h)
    rwa [rename_one_one, rename_one_one] at h2
  have hv0 : HasQType (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
      (.one :: .zero :: .zero :: zeroVec Δ.length) (.var 0)
      (rename (· + 1) (rename (liftRen (· + 1)) B)) :=
    HasQType.varAt (i := 0) rfl rfl (hasQTypeM_weaken0 hB') rfl
  have hv1 : HasQType (rename (liftRen (· + 1)) B :: rename (· + 1) A :: .sigma q A B :: Δ)
      (.zero :: .one :: .zero :: zeroVec Δ.length) (.var 1)
      (rename (· + 2) (rename (· + 1) A)) := by
    exact HasQType.varAt (i := 1) rfl rfl (wk hA') rfl
  have hb := hbody wk l₂ hB' hv0 hv1
  have hlen : γ.length = Δ.length := by
    have := hasQTypeM_length hb
    simpa using this
  have hs : HasQType (.sigma q A B :: Δ) (.one :: zeroVec Δ.length) (.var 0)
      (.sigma q (rename (· + 1) A) (rename (liftRen (· + 1)) B)) :=
    HasQType.varAt (i := 0) rfl rfl hwfS rfl
  have hlp := HasQTypeM.letPair (σ := .one) (q := q) (r := .one) (C := rename (· + 1) T)
    (γ_b := .zero :: γ) (by decide) hA' hB' (hasQTypeM_weaken0 hT) hs
    (by rw [pairMotive_weaken]; cases q <;> exact hb)
  rw [subst0_rename_one] at hlp
  have hu : addVec (scaleVec (Grade.mul Mode.one.toGrade .one) (.one :: zeroVec Δ.length))
      (.zero :: γ) = .one :: γ := by
    simp only [Mode.toGrade, Grade.one_mul, scaleVec_one, addVec]
    rw [← hlen, zero_addVec]; rfl
  rw [hu] at hlp
  exact hlp

/-! ### `Vec` unrolling (Lambek) and `vuncons` -/

/-- The `Vec` layer type at payload `var a` and index `var i`. -/
def vecLayerV (a i : Nat) : Term := .sumTy (vecL (.var i)) (vecR (.var a) (.var i))

def sumL : Term → Term
  | .sumTy A _ => A
  | t => t

def sumR : Term → Term
  | .sumTy _ B => B
  | t => t

def vecNilLayer (A n e : Term) : Term :=
  .inl (vecL n) (vecR A n) (.pair .zero (.eqTy natTy zeroNat n) .unitTy e .star)

def vecConsLayer (A n k e a xs : Term) : Term :=
  .inr (vecL n) (vecR A n)
    (.pair .zero natTy (vecR2 A n) k
      (.pair .zero (.eqTy natTy (succNat k) n)
        (vecCell (rename (· + 1) A) (rename (· + 1) k)) e
        (.pair .one A (rename (· + 1) (Vec A k)) a xs)))

theorem vecNilLayer_typed {Γ : Ctx} {A n e : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy)
    (he : HasZeroType Γ e (.eqTy natTy zeroNat n)) :
    HasQType Γ (zeroVec Γ.length) (vecNilLayer A n e) (.sumTy (vecL n) (vecR A n)) := by
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (vecLayer_wf hA hn)
  have hEq : HasZeroType Γ (.eqTy natTy zeroNat n) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf HasQTypeM.zeroNat_typed hn
  have hp := HasQTypeM.pair (σ := .one) (q := .zero) (B := .unitTy) hEq HasQTypeM.unitTy
    he HasQTypeM.star
  simp only [scaleVec_zeroVec, addVec_zeroVec] at hp
  exact HasQTypeM.inl hL hR hp

theorem subst0_vecR2_gen (A n k : Term) :
    subst0 k (vecR2 A n) =
      .sigma .zero (.eqTy natTy (succNat k) n)
        (vecCell (rename (· + 1) A) (rename (· + 1) k)) := by
  have h1 : ∀ t, psubst (consSub k varSub) (rename (· + 1) t) = t := fun t => subst0_rename_one k t
  simp only [vecR2, vecCell, Vec, subst0, psubst, rename, liftSub, consSub, psubst_lift1_shift,
    psubst_succNat, h1]

theorem vecConsLayer_typed {Γ : Ctx} {γ₁ γ₂ : Usage} {A n k e a xs : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hn : HasZeroType Γ n natTy) (hk : HasZeroType Γ k natTy)
    (he : HasZeroType Γ e (.eqTy natTy (succNat k) n))
    (ha : HasQType Γ γ₁ a A) (hxs : HasQType Γ γ₂ xs (Vec A k)) :
    HasQType Γ (addVec γ₁ γ₂) (vecConsLayer A n k e a xs) (.sumTy (vecL n) (vecR A n)) := by
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (vecLayer_wf hA hn)
  obtain ⟨_, _, _, hR2⟩ := sigma_type_inv hR
  have hEq : HasZeroType Γ (.eqTy natTy (succNat k) n) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasQTypeM.succNat_typed hk) hn
  have hCell : HasZeroType (.eqTy natTy (succNat k) n :: Γ)
      (vecCell (rename (· + 1) A) (rename (· + 1) k)) (.univ (uMax l l)) :=
    HasQTypeM.sigma (hasQTypeM_weaken0 hA)
      (hasQTypeM_weaken0 (vec_wf (hasQTypeM_weaken0 hA) (hasQTypeM_weaken0 hk)))
  have hp3 := HasQTypeM.pair (σ := .one) (q := .one) hA (hasQTypeM_weaken0 (vec_wf hA hk)) ha
    (by rw [subst0_rename_one]; exact hxs)
  simp only [Mode.toGrade, Grade.one_mul, scaleVec_one] at hp3
  have hlen : (addVec γ₁ γ₂).length = Γ.length := hasQTypeM_length hp3
  have hp2 := HasQTypeM.pair (σ := .one) (q := .zero) hEq hCell he
    (by rw [subst0_vecCell]; exact hp3)
  simp only [scaleVec_zeroVec] at hp2
  rw [← hlen, zero_addVec] at hp2
  have hp1 := HasQTypeM.pair (σ := .one) (q := .zero) HasQTypeM.natTy_wf hR2 hk
    (by rw [subst0_vecR2_gen]; exact hp2)
  simp only [scaleVec_zeroVec] at hp1
  rw [← hlen, zero_addVec] at hp1
  exact HasQTypeM.inr hL hR hp1

/-- `n` nested erased `letPair`s on the newest variable with weakened `Vec`-layer motives. -/
def lpChain : Nat → Nat → Nat → Term → Term
  | 0, _, _, leaf => leaf
  | n + 1, a, i, leaf =>
      .letPair .zero .one (vecLayerV a i) (.var 0) (lpChain n (a + 2) (i + 2) leaf)

/-- The displayed induction hypothesis of the `Vec` unrolling, in context
`[layer, Nat, Vec A n, Nat, U_l]`. -/
def vunrollAll : Term :=
  allIPoly ppolyNat vecIPoly vecIPoly (.var 4) [.var 1]
    (rename (liftRen (liftRen (· + 2))) (vecLayerV 4 1)) (.var 0)

def vunrollLeft : Term :=
  lpChain 6 7 4 (.unitElim (vecLayerV 19 16) (.var 0) (vecNilLayer (.var 18) (.var 15) (.var 7)))

def vunrollRight : Term :=
  lpChain 11 7 4
    (.letPair .one .one (vecLayerV 29 26) (.var 0)
      (vecConsLayer (.var 30) (.var 27) (.var 19) (.var 13) (.isectBase (.var 1))
        (.iroll ppolyNat vecIPoly (.var 30) (.var 19) (.var 0))))

/-- Lambek step: rebuild one layer from the displayed hypothesis, re-rolling the tail. -/
def vunrollStep : Term :=
  .lam .zero natTy
    (.lam .zero (interpIPoly ppolyNat vecIPoly vecIPoly (.var 3) [.var 0])
      (.lam .one vunrollAll
        (.caseSum .one (vecLayerV 6 3) (rename (· + 1) (sumL vunrollAll))
          (rename (· + 1) (sumR vunrollAll)) (.var 0) vunrollLeft vunrollRight)))

/-- `vunroll : Π (A :^0 U_l) (n :^0 Nat), Vec A n ⊸ (Σ^0 (0 = n), 1) + (Σ^0 k (succ k = n), A ⊗ Vec A k)`. -/
def vunroll (l : Nat) : Term :=
  .lam .zero (.univ l)
    (.lam .zero natTy
      (.lam .one (Vec (.var 1) (.var 0))
        (.indIBox ppolyNat vecIPoly (.var 2) (vecLayerV 4 1) vunrollStep (.var 1) (.var 0))))

def vunrollTy (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .zero natTy (.pi .one (Vec (.var 1) (.var 0)) (vecLayerV 2 1)))

theorem natVar {Γ : Ctx} {k : Nat} (h : lookupCtx Γ k = some natTy) :
    HasZeroType Γ (.var k) natTy :=
  HasZeroType.varAt h rfl HasQTypeM.natTy_wf

theorem vecLayerV_wf {Γ : Ctx} {a i l : Nat} (ha : lookupCtx Γ a = some (.univ l))
    (hi : lookupCtx Γ i = some natTy) : HasZeroType Γ (vecLayerV a i) (.univ l) :=
  vecLayer_wf (varTy ha) (natVar hi)

theorem vunrollLeft_typed (l : Nat) {Γ6 : Ctx}
    (hΓ : Γ6 = [vunrollAll, interpIPoly ppolyNat vecIPoly vecIPoly (.var 3) [.var 0], natTy,
      Vec (.var 1) (.var 0), natTy, .univ l])
    {lA : Nat} (hLA : HasZeroType (List.tail Γ6) (sumL vunrollAll) (.univ lA)) :
    HasQType (rename (· + 1) (sumL vunrollAll) :: Γ6)
      [.one, .zero, .zero, .zero, .zero, .zero, .zero] vunrollLeft (vecLayerV 6 3) := by
  subst hΓ
  have hT0 : HasZeroType (rename (· + 1) (sumL vunrollAll) ::
      [vunrollAll, interpIPoly ppolyNat vecIPoly vecIPoly (.var 3) [.var 0], natTy,
        Vec (.var 1) (.var 0), natTy, .univ l]) (vecLayerV 6 3) (.univ l) :=
    vecLayerV_wf rfl rfl
  refine peel (T := vecLayerV 6 3) (hasQTypeM_weaken0 hLA) hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  refine peel (T := vecLayerV 8 5) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := vecLayerV 10 7) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have he := hv1
  refine peel (T := vecLayerV 12 9) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have he := wk he
  refine peel (T := vecLayerV 14 11) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have he := wk he
  refine peel (T := vecLayerV 16 13) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have he := wk he
  exact HasQTypeM.unitElim (C := vecLayerV 19 16) (vecLayerV_wf (l := l) rfl rfl) hv0
    (vecNilLayer_typed (varTy (k := 18) (l := l) rfl) (natVar (k := 15) rfl) (demote_to_zero he))

theorem vunrollRight_typed (l : Nat) {Γ6 : Ctx}
    (hΓ : Γ6 = [vunrollAll, interpIPoly ppolyNat vecIPoly vecIPoly (.var 3) [.var 0], natTy,
      Vec (.var 1) (.var 0), natTy, .univ l])
    {lA : Nat} (hRA : HasZeroType (List.tail Γ6) (sumR vunrollAll) (.univ lA)) :
    HasQType (rename (· + 1) (sumR vunrollAll) :: Γ6)
      [.one, .zero, .zero, .zero, .zero, .zero, .zero] vunrollRight (vecLayerV 6 3) := by
  subst hΓ
  have hT0 : HasZeroType (rename (· + 1) (sumR vunrollAll) ::
      [vunrollAll, interpIPoly ppolyNat vecIPoly vecIPoly (.var 3) [.var 0], natTy,
        Vec (.var 1) (.var 0), natTy, .univ l]) (vecLayerV 6 3) (.univ l) :=
    vecLayerV_wf rfl rfl
  refine peel (T := vecLayerV 6 3) (hasQTypeM_weaken0 hRA) hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  refine peel (T := vecLayerV 8 5) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := vecLayerV 10 7) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := hv1
  refine peel (T := vecLayerV 12 9) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  refine peel (T := vecLayerV 14 11) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  refine peel (T := vecLayerV 16 13) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := hv1
  refine peel (T := vecLayerV 18 15) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := vecLayerV 20 17) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := vecLayerV 22 19) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := vecLayerV 24 21) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := vecLayerV 26 23) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := vecLayerV 28 25) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  exact vecConsLayer_typed (varTy (k := 30) (l := l) rfl) (natVar (k := 27) rfl)
    (demote_to_zero hk) (demote_to_zero he) (HasQTypeM.isectBase hv1)
    (HasQTypeM.iroll vecIPoly_wf (varTy (k := 30) (l := l) rfl) (demote_to_zero hk) hv0)

theorem vunrollStep_typed (l : Nat) :
    HasQType [Vec (.var 1) (.var 0), natTy, .univ l] [.zero, .zero, .zero] vunrollStep
      (indIBoxStepTy ppolyNat vecIPoly (.var 2) (vecLayerV 4 1)) := by
  let Γ3 : Ctx := [Vec (.var 1) (.var 0), natTy, .univ l]
  let Γ4 : Ctx := natTy :: Γ3
  let Lyr : Term := interpIPoly ppolyNat vecIPoly vecIPoly (.var 3) [.var 0]
  let Γ5 : Ctx := Lyr :: Γ4
  let Γ6 : Ctx := vunrollAll :: Γ5
  have hLyr : HasZeroType Γ4 Lyr (.univ l) := vecLayerV_wf (a := 3) (i := 0) rfl rfl
  have hM' : HasZeroType (.ibox ppolyNat vecIPoly (rename (· + 1) (.var 4)) (.var 0) :: natTy :: Γ5)
      (rename (liftRen (liftRen (· + 2))) (vecLayerV 4 1)) (.univ l) :=
    vecLayerV_wf (a := 6) (i := 1) rfl rfl
  have hv : HasZeroType Γ5 (.var 0) (interpIPoly ppolyNat vecIPoly vecIPoly (.var 4) [.var 1]) :=
    HasZeroType.varAt (i := 0) rfl rfl (vecLayerV_wf (l := l) (a := 4) (i := 1) rfl rfl)
  have hAll : HasZeroType Γ5 vunrollAll (.univ l) :=
    allIPoly_wf vecIPoly_wf vecIPoly_wf (varTy (k := 4) rfl) (EnvTyped.singleton (natVar (k := 1) rfl))
      hM' hv
  obtain ⟨_, _, hLA, hRA⟩ := sumTy_type_inv (A := sumL vunrollAll) (B := sumR vunrollAll) hAll
  have hleft := vunrollLeft_typed l (Γ6 := Γ6) rfl hLA
  have hright := vunrollRight_typed l (Γ6 := Γ6) rfl hRA
  have hih : HasQType Γ6 [.one, .zero, .zero, .zero, .zero, .zero] (.var 0)
      (.sumTy (rename (· + 1) (sumL vunrollAll)) (rename (· + 1) (sumR vunrollAll))) :=
    HasQType.varAt (i := 0) rfl rfl (hasQTypeM_weaken0 hAll) rfl
  have eL : inlMotive (rename (· + 1) (sumL vunrollAll)) (rename (· + 1) (sumR vunrollAll))
      (vecLayerV 6 3) = vecLayerV 6 3 := rfl
  have eR : inrMotive (rename (· + 1) (sumL vunrollAll)) (rename (· + 1) (sumR vunrollAll))
      (vecLayerV 6 3) = vecLayerV 6 3 := rfl
  have hcase : HasQType Γ6 [.one, .zero, .zero, .zero, .zero, .zero] _ (vecLayerV 5 2) :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := vecLayerV 6 3)
      (γ_br := [.zero, .zero, .zero, .zero, .zero, .zero]) (by decide)
      (hasQTypeM_weaken0 hLA) (hasQTypeM_weaken0 hRA)
      (vecLayerV_wf (l := l) (a := 6) (i := 3) rfl rfl) hih (eL ▸ hleft) (eR ▸ hright)
  have hB6 : HasZeroType Γ6 (vecLayerV 5 2) (.univ l) := vecLayerV_wf rfl rfl
  have h5 : HasQType Γ5 [.zero, .zero, .zero, .zero, .zero] _ (.pi .one vunrollAll (vecLayerV 5 2)) :=
    HasQTypeM.lam (σ := .one) (q := .one) hAll hB6 hcase
  have h4 : HasQType Γ4 [.zero, .zero, .zero, .zero] _
      (.pi .zero Lyr (.pi .one vunrollAll (vecLayerV 5 2))) :=
    HasQTypeM.lam (σ := .one) (q := .zero) hLyr (HasQTypeM.pi hAll hB6) h5
  exact HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf
    (HasQTypeM.pi hLyr (HasQTypeM.pi hAll hB6)) h4

/-- **Lambek unrolling of `Vec`** for an arbitrary payload type `A :^0 U_l`. -/
theorem vunroll_typed (l : Nat) : HasQType [] [] (vunroll l) (vunrollTy l) := by
  let Γ3 : Ctx := [Vec (.var 1) (.var 0), natTy, .univ l]
  have hM : HasZeroType (.ibox ppolyNat vecIPoly (rename (· + 1) (.var 2)) (.var 0) :: natTy :: Γ3)
      (vecLayerV 4 1) (.univ l) := vecLayerV_wf rfl rfl
  have hx : HasQType Γ3 [.one, .zero, .zero] (.var 0) (.ibox ppolyNat vecIPoly (.var 2) (.var 1)) :=
    HasQType.varAt (i := 0) rfl rfl (vec_wf (varTy (l := l) rfl) (natVar rfl)) rfl
  have hind : HasQType Γ3 [.one, .zero, .zero]
      (.indIBox ppolyNat vecIPoly (.var 2) (vecLayerV 4 1) vunrollStep (.var 1) (.var 0))
      (vecLayerV 2 1) :=
    HasQTypeM.indIBox (σ := .one) (γ_s := [.zero, .zero, .zero]) rfl vecIPoly_wf
      (varTy (Γ := Γ3) (k := 2) (l := l) rfl) hM (vunrollStep_typed l) (natVar (k := 1) rfl) hx
  have hV : HasZeroType [natTy, .univ l] (Vec (.var 1) (.var 0)) (.univ l) :=
    vec_wf (varTy rfl) (natVar rfl)
  have hB : HasZeroType Γ3 (vecLayerV 2 1) (.univ l) := vecLayerV_wf rfl rfl
  have h2 : HasQType [natTy, .univ l] [.zero, .zero] _ (.pi .one (Vec (.var 1) (.var 0)) (vecLayerV 2 1)) :=
    HasQTypeM.lam (σ := .one) (q := .one) hV hB hind
  have h1 : HasQType [.univ l] [.zero] _
      (.pi .zero natTy (.pi .one (Vec (.var 1) (.var 0)) (vecLayerV 2 1))) :=
    HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf (HasQTypeM.pi hV hB) h2
  exact HasQTypeM.lam (σ := .one) (q := .zero) (HasQTypeM.univ l)
    (HasQTypeM.pi HasQTypeM.natTy_wf (HasQTypeM.pi hV hB)) h1

/-- A cons cell `var a ⊗ Vec (var a) (var n)`. -/
def cellV (a n : Nat) : Term := .sigma .one (.var a) (Vec (.var (a + 1)) (.var (n + 1)))

/-- Large-elimination step on `Nat` into `U_L`: `0 ↦ 1`, `succ m ↦ A ⊗ Vec A m`,
for the payload type variable `var a` of the ambient context. -/
def vuStep (L a : Nat) : Term :=
  .lam .zero (.sumTy .unitTy natTy)
    (.lam .one (allPoly ppolyNat .unitTy natTy (.univ L) (.var 0))
      (.caseSum .one (.univ L) .unitTy natTy (.var 1) .unitTy (cellV (a + 3) 0)))

/-- `VU j := 1` at `j = 0` and `A ⊗ Vec A m` at `j = succ m`, as a type family over `var 0 : Nat`. -/
def VU (L a : Nat) : Term := .indBox ppolyNat .unitTy (.univ L) (vuStep L a) (.var 0)

theorem VU_wf {Γ : Ctx} {a l : Nat} (h0 : lookupCtx Γ 0 = some natTy)
    (ha : lookupCtx Γ a = some (.univ l)) :
    HasZeroType Γ (VU (uMax l l) a) (.univ (uMax l l)) := by
  let L := uMax l l
  let S := Term.sumTy .unitTy natTy
  have hSWf : ∀ Ξ, HasZeroType Ξ S (.univ 0) :=
    fun _ => HasQTypeM.sumTy HasQTypeM.unitTy HasQTypeM.natTy_wf
  have hv0_S : HasZeroType (S :: Γ) (.var 0) S :=
    HasQTypeM.var (σ := .zero) (Γ := S :: Γ) (i := 0) (A₀ := S) rfl (hSWf _)
  let AllTy := allPoly ppolyNat .unitTy natTy (.univ L) (.var 0)
  have hAllWf : HasZeroType (S :: Γ) AllTy (.univ (L + 1)) :=
    allPoly_wf ppolyNat (HasQTypeM.cumul_zero (L + 1) HasQTypeM.unitTy)
      (HasQTypeM.cumul_zero (L + 1) HasQTypeM.natTy_wf) (HasQTypeM.univ L) hv0_S
  have hv1 : HasZeroType (AllTy :: S :: Γ) (.var 1) S :=
    HasZeroType.varAt (i := 1) rfl rfl (hSWf _)
  have hcell : HasZeroType (natTy :: AllTy :: S :: Γ) (cellV (a + 3) 0) (.univ L) :=
    HasQTypeM.sigma (varTy (k := a + 3) ha)
      (vec_wf (varTy (Γ := .var (a + 3) :: natTy :: AllTy :: S :: Γ) (k := a + 4) ha)
        (natVar (k := 1) rfl))
  have hcase : HasZeroType (AllTy :: S :: Γ)
      (.caseSum .one (.univ L) .unitTy natTy (.var 1) .unitTy (cellV (a + 3) 0)) (.univ L) := by
    have hc := HasQTypeM.caseSum (σ := .zero) (r := .one) (by decide)
      HasQTypeM.unitTy HasQTypeM.natTy_wf (HasQTypeM.univ L) hv1
      (HasQTypeM.cumul_zero L HasQTypeM.unitTy) hcell
    simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec,
      subst0, psubst] using hc
  have hlam1 := HasQTypeM.lam (σ := .zero) (q := .one) hAllWf (HasQTypeM.univ L) hcase
  have hstep : HasZeroType Γ (vuStep L a) (indBoxStepTy ppolyNat .unitTy (.univ L)) :=
    HasQTypeM.lam (σ := .zero) (q := .zero) (hSWf Γ) (HasQTypeM.pi hAllWf (HasQTypeM.univ L)) hlam1
  have hi := HasQTypeM.indBox (σ := .zero) (γ_s := zeroVec Γ.length) (zeroVec_length _)
    HasQTypeM.unitTy (HasQTypeM.univ L)
    (by simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using hstep) (natVar (k := 0) h0)
  simpa [HasZeroType, VU, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst]
    using hi

theorem VU_wf_at {σ : Mode} {Γ : Ctx} {γ : Usage} {t X : Term} (_ : HasQTypeM σ Γ γ t X)
    {a l : Nat} (ha : lookupCtx (natTy :: Γ) a = some (.univ l)) :
    HasZeroType (natTy :: Γ) (VU (uMax l l) a) (.univ (uMax l l)) :=
  VU_wf rfl ha

def vunconsLeft (l : Nat) : Term :=
  .letPair .zero .one (cellV 4 3) (.var 0)
    (.unitElim (cellV 6 5) (.var 0)
      (.eqElim natTy (VU (uMax l l) 6) .star zeroNat (succNat (.var 4)) (.var 1)))

def vunconsRight (l : Nat) : Term :=
  .letPair .zero .one (cellV 4 3) (.var 0)
    (.letPair .zero .one (cellV 6 5) (.var 0)
      (.eqElim natTy (VU (uMax l l) 8) (.var 0) (succNat (.var 3)) (succNat (.var 6)) (.var 1)))

/-- `vuncons : Π (A :^0 U_l) (n :^0 Nat), Vec A (succ n) ⊸ A ⊗ Vec A n`. -/
def vuncons (l : Nat) : Term :=
  .lam .zero (.univ l)
    (.lam .zero natTy
      (.lam .one (Vec (.var 1) (succNat (.var 0)))
        (.caseSum .one (cellV 3 2) (vecL (succNat (.var 1))) (vecR (.var 2) (succNat (.var 1)))
          (.app .one (.app .zero (.app .zero (vunroll l) (.var 2)) (succNat (.var 1))) (.var 0))
          (vunconsLeft l) (vunconsRight l))))

def vunconsTy (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .zero natTy (.pi .one (Vec (.var 1) (succNat (.var 0))) (cellV 2 1)))

theorem cellV_wf {Γ : Ctx} {a n l : Nat} (ha : lookupCtx Γ a = some (.univ l))
    (hn : lookupCtx Γ n = some natTy) : HasZeroType Γ (cellV a n) (.univ (uMax l l)) :=
  HasQTypeM.sigma (varTy ha) (vec_wf (varTy (Γ := .var a :: Γ) (k := a + 1) ha) (natVar (k := n + 1) hn))

theorem vunconsLeft_typed (l : Nat) :
    HasQType [vecL (succNat (.var 1)), Vec (.var 1) (succNat (.var 0)), natTy, .univ l]
      [.one, .zero, .zero, .zero] (vunconsLeft l) (cellV 3 2) := by
  let Γ3 : Ctx := [Vec (.var 1) (succNat (.var 0)), natTy, .univ l]
  have hwf : HasZeroType Γ3 (vecL (succNat (.var 1))) (.univ 0) :=
    HasQTypeM.sigma (HasQTypeM.eqTy HasQTypeM.natTy_wf HasQTypeM.zeroNat_typed
      (HasQTypeM.succNat_typed (natVar (k := 1) rfl))) HasQTypeM.unitTy
  have hT0 : HasZeroType (vecL (succNat (.var 1)) :: Γ3) (cellV 3 2) (.univ (uMax l l)) :=
    cellV_wf rfl rfl
  refine peel (T := cellV 3 2) hwf hT0 (fun _ _ _ hv0 hv1 => ?_)
  have hVU := VU_wf (Γ := natTy :: .unitTy :: .eqTy natTy zeroNat (succNat (.var 2)) ::
    vecL (succNat (.var 1)) :: Γ3) (a := 6) (l := l) rfl rfl
  have c0 : Conv .unitTy (subst0 zeroNat (VU (uMax l l) 6)) := conv_of_cdIter (j := 8) (k := 8) rfl
  have c1 : Conv (subst0 (succNat (.var 4)) (VU (uMax l l) 6)) (cellV 5 4) :=
    conv_of_cdIter (j := 8) (k := 8) rfl
  have hrefl := HasQTypeM.conv (HasQTypeM.star (σ := .one)
      (Γ := .unitTy :: .eqTy natTy zeroNat (succNat (.var 2)) :: vecL (succNat (.var 1)) :: Γ3))
    (qtt_type_subst_zero hVU (HasQTypeM.zeroNat_typed (σ := .zero))) c0
  have hel := HasQTypeM.eqElim HasQTypeM.natTy_wf hVU hrefl HasQTypeM.zeroNat_typed
    (HasQTypeM.succNat_typed (natVar (k := 4) rfl)) (demote_to_zero hv1)
  have hres := HasQTypeM.conv hel (cellV_wf (l := l) (a := 5) (n := 4) rfl rfl) c1
  exact HasQTypeM.unitElim (C := cellV 6 5) (cellV_wf (l := l) rfl rfl) hv0 hres

theorem vunconsRight_typed (l : Nat) :
    HasQType [vecR (.var 2) (succNat (.var 1)), Vec (.var 1) (succNat (.var 0)), natTy, .univ l]
      [.one, .zero, .zero, .zero] (vunconsRight l) (cellV 3 2) := by
  let Γ3 : Ctx := [Vec (.var 1) (succNat (.var 0)), natTy, .univ l]
  obtain ⟨_, _, _, hwf⟩ := sumTy_type_inv
    (vecLayer_wf (Γ := Γ3) (varTy (k := 2) (l := l) rfl) (HasQTypeM.succNat_typed (natVar (k := 1) rfl)))
  have hT0 : HasZeroType (vecR (.var 2) (succNat (.var 1)) :: Γ3) (cellV 3 2) (.univ (uMax l l)) :=
    cellV_wf rfl rfl
  refine peel (T := cellV 3 2) hwf hT0 (fun wk _ hw _ hk => ?_)
  refine peel (T := cellV 5 4) hw (wk hT0) (fun wk _ _ hv0 he => ?_)
  have hk := wk hk
  have hVU := VU_wf_at hv0 (a := 8) (l := l) rfl
  have c0 : Conv (cellV 7 3) (subst0 (succNat (.var 3)) (VU (uMax l l) 8)) :=
    conv_of_cdIter (j := 8) (k := 8) rfl
  have c1 : Conv (subst0 (succNat (.var 6)) (VU (uMax l l) 8)) (cellV 7 6) :=
    conv_of_cdIter (j := 8) (k := 8) rfl
  have hrefl := HasQTypeM.conv hv0
    (qtt_type_subst_zero hVU (HasQTypeM.succNat_typed (demote_to_zero hk))) c0
  have hel := HasQTypeM.eqElim HasQTypeM.natTy_wf hVU hrefl
    (HasQTypeM.succNat_typed (demote_to_zero hk))
    (HasQTypeM.succNat_typed (natVar (k := 6) rfl)) (demote_to_zero he)
  exact HasQTypeM.conv hel (cellV_wf (l := l) (a := 7) (n := 6) rfl rfl) c1

theorem vunroll_closed (l : Nat) : scopedBelow 0 (vunroll l) = true := by rfl

/-- **`vuncons`** for an arbitrary payload type `A :^0 U_l`: a nonempty vector splits linearly
into its head and tail; the impossible `nil` case is discharged by large elimination on the index. -/
theorem vuncons_typed (l : Nat) : HasQType [] [] (vuncons l) (vunconsTy l) := by
  let Γ3 : Ctx := [Vec (.var 1) (succNat (.var 0)), natTy, .univ l]
  have hsn : HasZeroType Γ3 (succNat (.var 1)) natTy := HasQTypeM.succNat_typed (natVar (k := 1) rfl)
  have hun : HasQType Γ3 [.zero, .zero, .zero] (vunroll l) (vunrollTy l) := by
    have h := hasQTypeM_weaken_prefix Γ3 (vunroll_typed l)
    rw [rename_closed _ (vunroll_closed l)] at h
    exact h
  have h1 := HasQTypeM.app (σ := .one) (q := .zero) hun (varTy (Γ := Γ3) (k := 2) (l := l) rfl)
  have h2 := HasQTypeM.app (σ := .one) (q := .zero) h1 hsn
  have hx : HasQType Γ3 [.one, .zero, .zero] (.var 0) (Vec (.var 2) (succNat (.var 1))) :=
    HasQType.varAt (i := 0) rfl rfl (vec_wf (varTy (l := l) rfl) hsn) rfl
  have h3 : HasQType Γ3 [.one, .zero, .zero]
      (.app .one (.app .zero (.app .zero (vunroll l) (.var 2)) (succNat (.var 1))) (.var 0))
      (.sumTy (vecL (succNat (.var 1))) (vecR (.var 2) (succNat (.var 1)))) :=
    HasQTypeM.app (σ := .one) (q := .one) h2 hx
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv
    (vecLayer_wf (Γ := Γ3) (varTy (k := 2) (l := l) rfl) hsn)
  have eL : inlMotive (vecL (succNat (.var 1))) (vecR (.var 2) (succNat (.var 1))) (cellV 3 2) =
      cellV 3 2 := rfl
  have eR : inrMotive (vecL (succNat (.var 1))) (vecR (.var 2) (succNat (.var 1))) (cellV 3 2) =
      cellV 3 2 := rfl
  have hcase : HasQType Γ3 [.one, .zero, .zero] _ (cellV 2 1) :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := cellV 3 2) (γ_br := [.zero, .zero, .zero])
      (by decide) hL hR (cellV_wf (l := l) rfl rfl) h3
      (eL ▸ vunconsLeft_typed l) (eR ▸ vunconsRight_typed l)
  have hV : HasZeroType [natTy, .univ l] (Vec (.var 1) (succNat (.var 0))) (.univ l) :=
    vec_wf (varTy rfl) (HasQTypeM.succNat_typed (natVar rfl))
  have hB : HasZeroType Γ3 (cellV 2 1) (.univ (uMax l l)) := cellV_wf rfl rfl
  have hl2 : HasQType [natTy, .univ l] [.zero, .zero] _
      (.pi .one (Vec (.var 1) (succNat (.var 0))) (cellV 2 1)) :=
    HasQTypeM.lam (σ := .one) (q := .one) hV hB hcase
  have hl1 : HasQType [.univ l] [.zero] _
      (.pi .zero natTy (.pi .one (Vec (.var 1) (succNat (.var 0))) (cellV 2 1))) :=
    HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf (HasQTypeM.pi hV hB) hl2
  exact HasQTypeM.lam (σ := .one) (q := .zero) (HasQTypeM.univ l)
    (HasQTypeM.pi HasQTypeM.natTy_wf (HasQTypeM.pi hV hB)) hl1

/-! ### `Fin` unrolling, dropping, and `fin_zero_empty` -/

def finLayerV (i : Nat) : Term := .sumTy (finL (.var i)) (finR (.var i))

def finZeroLayer (n k e : Term) : Term :=
  .inl (finL n) (finR n)
    (.pair .zero natTy (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n)) .unitTy) k
      (.pair .zero (.eqTy natTy (succNat k) n) .unitTy e .star))

def finSuccLayer (n k e x : Term) : Term :=
  .inr (finL n) (finR n)
    (.pair .zero natTy
      (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n)) (Fin (.var 1))) k
      (.pair .zero (.eqTy natTy (succNat k) n) (Fin (rename (· + 1) k)) e x))

theorem finZeroLayer_typed {Γ : Ctx} {n k e : Term}
    (hn : HasZeroType Γ n natTy) (hk : HasZeroType Γ k natTy)
    (he : HasZeroType Γ e (.eqTy natTy (succNat k) n)) :
    HasQType Γ (zeroVec Γ.length) (finZeroLayer n k e) (.sumTy (finL n) (finR n)) := by
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (finLayer_wf hn)
  obtain ⟨_, _, _, hL2⟩ := sigma_type_inv hL
  have hEq : HasZeroType Γ (.eqTy natTy (succNat k) n) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasQTypeM.succNat_typed hk) hn
  have h1 : ∀ t, psubst (consSub k varSub) (rename (· + 1) t) = t := fun t => subst0_rename_one k t
  have e1 : subst0 k (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n)) .unitTy) =
      .sigma .zero (.eqTy natTy (succNat k) n) .unitTy := by
    simp only [subst0, psubst, psubst_succNat, h1]
    rfl
  have hp2 := HasQTypeM.pair (σ := .one) (q := .zero) (B := .unitTy) hEq HasQTypeM.unitTy
    he HasQTypeM.star
  simp only [scaleVec_zeroVec, addVec_zeroVec] at hp2
  have hp1 := HasQTypeM.pair (σ := .one) (q := .zero) HasQTypeM.natTy_wf hL2 hk
    (by rw [e1]; exact hp2)
  simp only [scaleVec_zeroVec, addVec_zeroVec] at hp1
  exact HasQTypeM.inl hL hR hp1

theorem finSuccLayer_typed {Γ : Ctx} {γ : Usage} {n k e x : Term}
    (hn : HasZeroType Γ n natTy) (hk : HasZeroType Γ k natTy)
    (he : HasZeroType Γ e (.eqTy natTy (succNat k) n)) (hx : HasQType Γ γ x (Fin k)) :
    HasQType Γ γ (finSuccLayer n k e x) (.sumTy (finL n) (finR n)) := by
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (finLayer_wf hn)
  obtain ⟨_, _, _, hR2⟩ := sigma_type_inv hR
  have hEq : HasZeroType Γ (.eqTy natTy (succNat k) n) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasQTypeM.succNat_typed hk) hn
  have hlen : γ.length = Γ.length := hasQTypeM_length hx
  have h1 : ∀ u t, psubst (consSub u varSub) (rename (· + 1) t) = t := fun u t => subst0_rename_one u t
  have e2 : subst0 e (Fin (rename (· + 1) k)) = Fin k := by
    simp only [Fin, subst0, psubst, h1]
  have e1 : subst0 k (.sigma .zero (.eqTy natTy (succNat (.var 0)) (rename (· + 1) n))
        (Fin (.var 1))) =
      .sigma .zero (.eqTy natTy (succNat k) n) (Fin (rename (· + 1) k)) := by
    simp only [Fin, subst0, psubst, psubst_succNat, h1, liftSub, consSub]
  have hp2 := HasQTypeM.pair (σ := .one) (q := .zero) hEq
    (fin_wf (hasQTypeM_weaken0 hk)) he (by rw [e2]; exact hx)
  simp only [scaleVec_zeroVec] at hp2
  rw [← hlen, zero_addVec] at hp2
  have hp1 := HasQTypeM.pair (σ := .one) (q := .zero) HasQTypeM.natTy_wf hR2 hk
    (by rw [e1]; exact hp2)
  simp only [scaleVec_zeroVec] at hp1
  rw [← hlen, zero_addVec] at hp1
  exact HasQTypeM.inr hL hR hp1

/-- `n` nested erased `letPair`s with motives `mk (i + 2 d)`. -/
def lpChain1 : Nat → (Nat → Term) → Nat → Term → Term
  | 0, _, _, leaf => leaf
  | n + 1, mk, i, leaf => .letPair .zero .one (mk i) (.var 0) (lpChain1 n mk (i + 2) leaf)

theorem finLayerV_wf {Γ : Ctx} {i : Nat} (hi : lookupCtx Γ i = some natTy) :
    HasZeroType Γ (finLayerV i) (.univ 0) :=
  finLayer_wf (natVar hi)

/-- The displayed induction hypothesis over `Fin` with motive `M` (a family over
`[Fin i, i : Nat]`), in context `[layer, Nat, Fin n, Nat]`. -/
def finAll (M : Term) : Term :=
  allIPoly ppolyNat finIPoly finIPoly .unitTy [.var 1] (rename (liftRen (liftRen (· + 2))) M) (.var 0)

/-- Generic `Fin` induction step skeleton with result type `T` (in the step body context) and
the two branch bodies. -/
def finStep (M T left right : Term) : Term :=
  .lam .zero natTy
    (.lam .zero (interpIPoly ppolyNat finIPoly finIPoly .unitTy [.var 0])
      (.lam .one (finAll M)
        (.caseSum .one T (rename (· + 1) (sumL (finAll M))) (rename (· + 1) (sumR (finAll M)))
          (.var 0) left right)))

def funrollLeft : Term :=
  lpChain1 9 finLayerV 4
    (.unitElim (finLayerV 22) (.var 0) (finZeroLayer (.var 21) (.var 13) (.var 7)))

def funrollRight : Term :=
  lpChain1 8 finLayerV 4
    (finSuccLayer (.var 19) (.var 11) (.var 5)
      (.iroll ppolyNat finIPoly .unitTy (.var 11) (.var 0)))

def funrollStep : Term := finStep (finLayerV 1) (finLayerV 3) funrollLeft funrollRight

/-- `funroll : Π (n :^0 Nat), Fin n ⊸ (Σ^0 k (succ k = n), 1) + (Σ^0 k (succ k = n), Fin k)`. -/
def funroll : Term :=
  .lam .zero natTy
    (.lam .one (Fin (.var 0))
      (.indIBox ppolyNat finIPoly .unitTy (finLayerV 1) funrollStep (.var 1) (.var 0)))

def funrollTy : Term := .pi .zero natTy (.pi .one (Fin (.var 0)) (finLayerV 1))

def finDropStep : Term :=
  finStep .unitTy .unitTy (lpChain1 9 (fun _ => .unitTy) 0 (.var 0))
    (lpChain1 8 (fun _ => .unitTy) 0 (.var 0))

/-- `finDrop : Π (n :^0 Nat), Fin n ⊸ 1` consumes a `Fin` value linearly. -/
def finDrop : Term :=
  .lam .zero natTy
    (.lam .one (Fin (.var 0))
      (.indIBox ppolyNat finIPoly .unitTy .unitTy finDropStep (.var 1) (.var 0)))

def finDropTy : Term := .pi .zero natTy (.pi .one (Fin (.var 0)) .unitTy)

/-- The step context `[finAll M, layer, Nat, Fin n, Nat]`. -/
def finStepCtx (M : Term) : Ctx :=
  [finAll M, interpIPoly ppolyNat finIPoly finIPoly .unitTy [.var 0], natTy, Fin (.var 0), natTy]

theorem funrollLeft_typed {lA : Nat}
    (hLA : HasZeroType (List.tail (finStepCtx (finLayerV 1))) (sumL (finAll (finLayerV 1))) (.univ lA)) :
    HasQType (rename (· + 1) (sumL (finAll (finLayerV 1))) :: finStepCtx (finLayerV 1))
      [.one, .zero, .zero, .zero, .zero, .zero] funrollLeft (finLayerV 3) := by
  have hT0 : HasZeroType (rename (· + 1) (sumL (finAll (finLayerV 1))) :: finStepCtx (finLayerV 1))
      (finLayerV 3) (.univ 0) := finLayerV_wf rfl
  refine peel (T := finLayerV 3) (hasQTypeM_weaken0 hLA) hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  refine peel (T := finLayerV 5) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := finLayerV 7) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := hv1
  refine peel (T := finLayerV 9) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  refine peel (T := finLayerV 11) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  refine peel (T := finLayerV 13) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := hv1
  refine peel (T := finLayerV 15) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := finLayerV 17) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := finLayerV 19) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  exact HasQTypeM.unitElim (C := finLayerV 22) (finLayerV_wf rfl) hv0
    (finZeroLayer_typed (natVar (k := 21) rfl) (demote_to_zero hk) (demote_to_zero he))

theorem funrollRight_typed {lA : Nat}
    (hRA : HasZeroType (List.tail (finStepCtx (finLayerV 1))) (sumR (finAll (finLayerV 1))) (.univ lA)) :
    HasQType (rename (· + 1) (sumR (finAll (finLayerV 1))) :: finStepCtx (finLayerV 1))
      [.one, .zero, .zero, .zero, .zero, .zero] funrollRight (finLayerV 3) := by
  have hT0 : HasZeroType (rename (· + 1) (sumR (finAll (finLayerV 1))) :: finStepCtx (finLayerV 1))
      (finLayerV 3) (.univ 0) := finLayerV_wf rfl
  refine peel (T := finLayerV 3) (hasQTypeM_weaken0 hRA) hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  refine peel (T := finLayerV 5) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := finLayerV 7) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := hv1
  refine peel (T := finLayerV 9) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  refine peel (T := finLayerV 11) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  refine peel (T := finLayerV 13) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := hv1
  refine peel (T := finLayerV 15) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  refine peel (T := finLayerV 17) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  have hk := wk hk
  have he := wk he
  exact finSuccLayer_typed (natVar (k := 19) rfl) (demote_to_zero hk) (demote_to_zero he)
    (HasQTypeM.iroll finIPoly_wf HasQTypeM.unitTy (demote_to_zero hk) hv0)

theorem finDropLeft_typed {lA : Nat}
    (hLA : HasZeroType (List.tail (finStepCtx .unitTy)) (sumL (finAll .unitTy)) (.univ lA)) :
    HasQType (rename (· + 1) (sumL (finAll .unitTy)) :: finStepCtx .unitTy)
      [.one, .zero, .zero, .zero, .zero, .zero] (lpChain1 9 (fun _ => .unitTy) 0 (.var 0)) .unitTy := by
  have hT0 : HasZeroType (rename (· + 1) (sumL (finAll .unitTy)) :: finStepCtx .unitTy)
      .unitTy (.univ 0) := HasQTypeM.unitTy
  refine peel (T := .unitTy) (hasQTypeM_weaken0 hLA) hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  exact hv0

theorem finDropRight_typed {lA : Nat}
    (hRA : HasZeroType (List.tail (finStepCtx .unitTy)) (sumR (finAll .unitTy)) (.univ lA)) :
    HasQType (rename (· + 1) (sumR (finAll .unitTy)) :: finStepCtx .unitTy)
      [.one, .zero, .zero, .zero, .zero, .zero] (lpChain1 8 (fun _ => .unitTy) 0 (.var 0)) .unitTy := by
  have hT0 : HasZeroType (rename (· + 1) (sumR (finAll .unitTy)) :: finStepCtx .unitTy)
      .unitTy (.univ 0) := HasQTypeM.unitTy
  refine peel (T := .unitTy) (hasQTypeM_weaken0 hRA) hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  refine peel (T := .unitTy) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT
  exact hv0

theorem funrollStep_typed :
    HasQType [Fin (.var 0), natTy] [.zero, .zero] funrollStep
      (indIBoxStepTy ppolyNat finIPoly .unitTy (finLayerV 1)) := by
  let Γ3 : Ctx := [Fin (.var 0), natTy]
  let Γ4 : Ctx := natTy :: Γ3
  let Lyr : Term := interpIPoly ppolyNat finIPoly finIPoly .unitTy [.var 0]
  let Γ5 : Ctx := Lyr :: Γ4
  let Γ6 : Ctx := finAll (finLayerV 1) :: Γ5
  have hLyr : HasZeroType Γ4 Lyr (.univ 0) := finLayerV_wf (i := 0) rfl
  have hM' : HasZeroType (.ibox ppolyNat finIPoly .unitTy (.var 0) :: natTy :: Γ5)
      (rename (liftRen (liftRen (· + 2))) (finLayerV 1)) (.univ 0) :=
    finLayerV_wf (i := 1) rfl
  have hv : HasZeroType Γ5 (.var 0) (interpIPoly ppolyNat finIPoly finIPoly .unitTy [.var 1]) :=
    HasZeroType.varAt (i := 0) rfl rfl (finLayerV_wf (Γ := Γ5) (i := 1) rfl)
  have hAll : HasZeroType Γ5 (finAll (finLayerV 1)) (.univ 0) :=
    allIPoly_wf finIPoly_wf finIPoly_wf HasQTypeM.unitTy
      (EnvTyped.singleton (natVar (k := 1) rfl)) hM' hv
  obtain ⟨_, _, hLA, hRA⟩ := sumTy_type_inv (A := sumL (finAll (finLayerV 1)))
    (B := sumR (finAll (finLayerV 1))) hAll
  have hleft := funrollLeft_typed hLA
  have hright := funrollRight_typed hRA
  have hih : HasQType Γ6 [.one, .zero, .zero, .zero, .zero] (.var 0)
      (.sumTy (rename (· + 1) (sumL (finAll (finLayerV 1))))
        (rename (· + 1) (sumR (finAll (finLayerV 1))))) :=
    HasQType.varAt (i := 0) rfl rfl (hasQTypeM_weaken0 hAll)
  have eL : inlMotive (rename (· + 1) (sumL (finAll (finLayerV 1))))
      (rename (· + 1) (sumR (finAll (finLayerV 1)))) (finLayerV 3) = finLayerV 3 := rfl
  have eR : inrMotive (rename (· + 1) (sumL (finAll (finLayerV 1))))
      (rename (· + 1) (sumR (finAll (finLayerV 1)))) (finLayerV 3) = finLayerV 3 := rfl
  have hcase : HasQType Γ6 [.one, .zero, .zero, .zero, .zero] _ (finLayerV 2) :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := finLayerV 3)
      (γ_br := [.zero, .zero, .zero, .zero, .zero]) (by decide)
      (hasQTypeM_weaken0 hLA) (hasQTypeM_weaken0 hRA)
      (finLayerV_wf (i := 3) rfl) hih (eL ▸ hleft) (eR ▸ hright)
  have hB6 : HasZeroType Γ6 (finLayerV 2) (.univ 0) := finLayerV_wf rfl
  have h5 : HasQType Γ5 [.zero, .zero, .zero, .zero] _
      (.pi .one (finAll (finLayerV 1)) (finLayerV 2)) :=
    HasQTypeM.lam (σ := .one) (q := .one) hAll hB6 hcase
  have h4 : HasQType Γ4 [.zero, .zero, .zero] _
      (.pi .zero Lyr (.pi .one (finAll (finLayerV 1)) (finLayerV 2))) :=
    HasQTypeM.lam (σ := .one) (q := .zero) hLyr (HasQTypeM.pi hAll hB6) h5
  exact HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf
    (HasQTypeM.pi hLyr (HasQTypeM.pi hAll hB6)) h4


theorem funroll_typed : HasQType [] [] funroll funrollTy := by
  let Γ2 : Ctx := [Fin (.var 0), natTy]
  have hM : HasZeroType (.ibox ppolyNat finIPoly .unitTy (.var 0) :: natTy :: Γ2)
      (finLayerV 1) (.univ 0) := finLayerV_wf rfl
  have hx : HasQType Γ2 [.one, .zero] (.var 0) (.ibox ppolyNat finIPoly .unitTy (.var 1)) :=
    HasQType.varAt (i := 0) rfl rfl (fin_wf (natVar (Γ := Γ2) (k := 1) rfl))
  have hind : HasQType Γ2 [.one, .zero]
      (.indIBox ppolyNat finIPoly .unitTy (finLayerV 1) funrollStep (.var 1) (.var 0))
      (finLayerV 1) :=
    HasQTypeM.indIBox (σ := .one) (γ_s := [.zero, .zero]) rfl finIPoly_wf HasQTypeM.unitTy hM
      funrollStep_typed (natVar (k := 1) rfl) hx
  have hV : HasZeroType [natTy] (Fin (.var 0)) (.univ 0) := fin_wf (natVar rfl)
  have hB : HasZeroType Γ2 (finLayerV 1) (.univ 0) := finLayerV_wf rfl
  have h2 : HasQType [natTy] [.zero] _ (.pi .one (Fin (.var 0)) (finLayerV 1)) :=
    HasQTypeM.lam (σ := .one) (q := .one) hV hB hind
  exact HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf (HasQTypeM.pi hV hB) h2

theorem finDropStep_typed :
    HasQType [Fin (.var 0), natTy] [.zero, .zero] finDropStep
      (indIBoxStepTy ppolyNat finIPoly .unitTy .unitTy) := by
  let Γ3 : Ctx := [Fin (.var 0), natTy]
  let Γ4 : Ctx := natTy :: Γ3
  let Lyr : Term := interpIPoly ppolyNat finIPoly finIPoly .unitTy [.var 0]
  let Γ5 : Ctx := Lyr :: Γ4
  let Γ6 : Ctx := finAll .unitTy :: Γ5
  have hLyr : HasZeroType Γ4 Lyr (.univ 0) := finLayerV_wf (i := 0) rfl
  have hM' : HasZeroType (.ibox ppolyNat finIPoly .unitTy (.var 0) :: natTy :: Γ5)
      (rename (liftRen (liftRen (· + 2))) .unitTy) (.univ 0) := HasQTypeM.unitTy
  have hv : HasZeroType Γ5 (.var 0) (interpIPoly ppolyNat finIPoly finIPoly .unitTy [.var 1]) :=
    HasZeroType.varAt (i := 0) rfl rfl (finLayerV_wf (Γ := Γ5) (i := 1) rfl)
  have hAll : HasZeroType Γ5 (finAll .unitTy) (.univ 0) :=
    allIPoly_wf finIPoly_wf finIPoly_wf HasQTypeM.unitTy
      (EnvTyped.singleton (natVar (k := 1) rfl)) hM' hv
  obtain ⟨_, _, hLA, hRA⟩ := sumTy_type_inv (A := sumL (finAll .unitTy))
    (B := sumR (finAll .unitTy)) hAll
  have hleft := finDropLeft_typed hLA
  have hright := finDropRight_typed hRA
  have hih : HasQType Γ6 [.one, .zero, .zero, .zero, .zero] (.var 0)
      (.sumTy (rename (· + 1) (sumL (finAll .unitTy))) (rename (· + 1) (sumR (finAll .unitTy)))) :=
    HasQType.varAt (i := 0) rfl rfl (hasQTypeM_weaken0 hAll)
  have eL : inlMotive (rename (· + 1) (sumL (finAll .unitTy)))
      (rename (· + 1) (sumR (finAll .unitTy))) .unitTy = .unitTy := rfl
  have eR : inrMotive (rename (· + 1) (sumL (finAll .unitTy)))
      (rename (· + 1) (sumR (finAll .unitTy))) .unitTy = .unitTy := rfl
  have hcase : HasQType Γ6 [.one, .zero, .zero, .zero, .zero] _ .unitTy :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := .unitTy)
      (γ_br := [.zero, .zero, .zero, .zero, .zero]) (by decide)
      (hasQTypeM_weaken0 hLA) (hasQTypeM_weaken0 hRA)
      HasQTypeM.unitTy hih (eL ▸ hleft) (eR ▸ hright)
  have hB6 : HasZeroType Γ6 .unitTy (.univ 0) := HasQTypeM.unitTy
  have h5 : HasQType Γ5 [.zero, .zero, .zero, .zero] _ (.pi .one (finAll .unitTy) .unitTy) :=
    HasQTypeM.lam (σ := .one) (q := .one) hAll hB6 hcase
  have h4 : HasQType Γ4 [.zero, .zero, .zero] _
      (.pi .zero Lyr (.pi .one (finAll .unitTy) .unitTy)) :=
    HasQTypeM.lam (σ := .one) (q := .zero) hLyr (HasQTypeM.pi hAll hB6) h5
  exact HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf
    (HasQTypeM.pi hLyr (HasQTypeM.pi hAll hB6)) h4

theorem finDrop_typed : HasQType [] [] finDrop finDropTy := by
  let Γ2 : Ctx := [Fin (.var 0), natTy]
  have hM : HasZeroType (.ibox ppolyNat finIPoly .unitTy (.var 0) :: natTy :: Γ2)
      .unitTy (.univ 0) := HasQTypeM.unitTy
  have hx : HasQType Γ2 [.one, .zero] (.var 0) (.ibox ppolyNat finIPoly .unitTy (.var 1)) :=
    HasQType.varAt (i := 0) rfl rfl (fin_wf (natVar (Γ := Γ2) (k := 1) rfl))
  have hind : HasQType Γ2 [.one, .zero]
      (.indIBox ppolyNat finIPoly .unitTy .unitTy finDropStep (.var 1) (.var 0)) .unitTy :=
    HasQTypeM.indIBox (σ := .one) (γ_s := [.zero, .zero]) rfl finIPoly_wf HasQTypeM.unitTy hM
      finDropStep_typed (natVar (k := 1) rfl) hx
  have hV : HasZeroType [natTy] (Fin (.var 0)) (.univ 0) := fin_wf (natVar rfl)
  have h2 : HasQType [natTy] [.zero] _ (.pi .one (Fin (.var 0)) .unitTy) :=
    HasQTypeM.lam (σ := .one) (q := .one) hV HasQTypeM.unitTy hind
  exact HasQTypeM.lam (σ := .one) (q := .zero) HasQTypeM.natTy_wf
    (HasQTypeM.pi hV HasQTypeM.unitTy) h2


/-- Large-elimination step into `U₀` over `box ppolyNat`: `zero ↦ Empty`, `succ ↦ Unit`. -/
def finZeroStep : Term :=
  let S := Term.sumTy .unitTy (.box ppolyNat .unitTy)
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero
      (.eqTy S (.inl .unitTy (.box ppolyNat .unitTy) (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let R_all := Term.sigma .zero (.box ppolyNat .unitTy)
    (.sigma .zero
      (.eqTy S (.inr .unitTy (.box ppolyNat .unitTy) (.var 0)) (.var 1))
      (.univ 0))
  .lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (.univ 0) (rename (· + 1) L_all) (rename (· + 1) R_all)
        (.var 0) .empty .unitTy))

/-- Large-elimination motive `Nat → U₀` with `0 ↦ Empty` and `succ _ ↦ Unit`. -/
def finZeroMotive : Term := .indBox ppolyNat .unitTy (.univ 0) finZeroStep (.var 0)

theorem finZeroMotive_wf (Γ : Ctx) : HasZeroType (natTy :: Γ) finZeroMotive (.univ 0) := by
  let Δ : Ctx := natTy :: Γ
  let S := Term.sumTy .unitTy (.box ppolyNat .unitTy)
  have hSWf : ∀ Ξ, HasZeroType Ξ S (.univ 0) :=
    fun _ => HasQTypeM.sumTy HasQTypeM.unitTy (HasQTypeM.box HasQTypeM.unitTy)
  have hv0_S : HasZeroType (S :: Δ) (.var 0) S :=
    HasQTypeM.var (σ := .zero) (Γ := S :: Δ) (i := 0) (A₀ := S) rfl (hSWf _)
  let AllTy := allPoly ppolyNat .unitTy (.box ppolyNat .unitTy) (.univ 0) (.var 0)
  have hAllWf : HasZeroType (S :: Δ) AllTy (.univ 1) :=
    allPoly_wf ppolyNat (HasQTypeM.cumul_zero 1 HasQTypeM.unitTy)
      (HasQTypeM.cumul_zero 1 (HasQTypeM.box HasQTypeM.unitTy)) (HasQTypeM.univ 0) hv0_S
  obtain ⟨_, _, hL_wf, hR_wf⟩ := sumTy_type_inv hAllWf
  have hv0_All : HasZeroType (AllTy :: S :: Δ) (.var 0) (rename (· + 1) AllTy) :=
    HasQTypeM.var (σ := .zero) (Γ := AllTy :: S :: Δ) (i := 0) (A₀ := AllTy) rfl
      (hasQTypeM_weaken0 hAllWf)
  have hcase := by
    have hc := HasQTypeM.caseSum (σ := .zero) (r := .one) (by decide)
      (hasQTypeM_weaken0 hL_wf) (hasQTypeM_weaken0 hR_wf)
      (HasQTypeM.univ 0) hv0_All HasQTypeM.emptyTy HasQTypeM.unitTy
    exact (by
      simpa [HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, zeroVec_length, addVec_zeroVec,
        subst0, psubst] using hc : HasZeroType (AllTy :: S :: Δ) _ (.univ 0))
  have hlam1 := HasQTypeM.lam (σ := .zero) (q := .one) hAllWf (HasQTypeM.univ 0) hcase
  have hstep : HasZeroType Δ finZeroStep (indBoxStepTy ppolyNat .unitTy (.univ 0)) :=
    HasQTypeM.lam (σ := .zero) (q := .zero) (hSWf Δ) (HasQTypeM.pi hAllWf (HasQTypeM.univ 0)) hlam1
  have hv0_Δ : HasZeroType Δ (.var 0) (.box ppolyNat .unitTy) :=
    HasQTypeM.var (σ := .zero) (Γ := Δ) (i := 0) (A₀ := .box ppolyNat .unitTy) rfl
      (HasQTypeM.box HasQTypeM.unitTy)
  have hi := HasQTypeM.indBox (σ := .zero) (γ_s := zeroVec Δ.length) (zeroVec_length _)
    HasQTypeM.unitTy (HasQTypeM.univ 0)
    (by simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using hstep) hv0_Δ
  exact (by
    simpa [HasZeroType, finZeroMotive, Mode.toGrade, Grade.mul, scaleVec_zero,
      addVec_zeroVec, subst0, psubst] using hi : HasZeroType Δ finZeroMotive (.univ 0))


/-- Transport of `⋆ : Unit` along `e : succ k = 0` into `Empty` (`k = var 3`, `e = var 1`). -/
def finTransport : Term :=
  .eqElim natTy finZeroMotive .star (succNat (.var 3)) zeroNat (.var 1)

theorem finTransport_typed {σ : Mode} {Δ : Ctx}
    (hk : HasZeroType Δ (.var 3) natTy)
    (he : HasZeroType Δ (.var 1) (.eqTy natTy (succNat (.var 3)) zeroNat)) :
    HasQTypeM σ Δ (zeroVec Δ.length) finTransport .empty := by
  have hx : HasZeroType Δ (succNat (.var 3)) natTy := HasQTypeM.succNat_typed hk
  have hMot0 : Conv .unitTy (subst0 (succNat (.var 3)) finZeroMotive) :=
    conv_of_cdIter (j := 0) (k := 4) rfl
  have hMot1 : Conv (subst0 zeroNat finZeroMotive) .empty :=
    conv_of_cdIter (j := 4) (k := 0) rfl
  have hr : HasQTypeM σ Δ (zeroVec Δ.length) .star (subst0 (succNat (.var 3)) finZeroMotive) :=
    HasQTypeM.conv HasQTypeM.star (qtt_type_subst_zero (finZeroMotive_wf Δ) hx) hMot0
  have h := HasQTypeM.eqElim (σ := σ) (HasQTypeM.box HasQTypeM.unitTy) (finZeroMotive_wf Δ) hr hx
    HasQTypeM.zeroNat_typed he
  exact HasQTypeM.conv h HasQTypeM.emptyTy hMot1

theorem finZeroLeft_typed {lA : Nat}
    (hL : HasZeroType [Fin zeroNat] (finL zeroNat) (.univ lA)) :
    HasQType (finL zeroNat :: [Fin zeroNat]) [.one, .zero]
      (lpChain1 2 (fun _ => .empty) 0 (.unitElim .empty (.var 0) finTransport)) .empty := by
  have hT0 : HasZeroType (finL zeroNat :: [Fin zeroNat]) .empty (.univ 0) := HasQTypeM.emptyTy
  refine peel (T := .empty) hL hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  have hk := hv1
  refine peel (T := .empty) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hk := wk hk
  have he := hv1
  exact HasQTypeM.unitElim (C := .empty) HasQTypeM.emptyTy hv0
    (finTransport_typed (demote_to_zero hk) (demote_to_zero he))


theorem finDrop_closed : scopedBelow 0 finDrop = true := by rfl
theorem finDropTy_closed : scopedBelow 0 finDropTy = true := by rfl

theorem finZeroRight_typed {lA : Nat}
    (hR : HasZeroType [Fin zeroNat] (finR zeroNat) (.univ lA)) :
    HasQType (finR zeroNat :: [Fin zeroNat]) [.one, .zero]
      (lpChain1 2 (fun _ => .empty)  0
        (.unitElim .empty (.app .one (.app .zero finDrop (.var 3)) (.var 0)) finTransport)) .empty := by
  have hT0 : HasZeroType (finR zeroNat :: [Fin zeroNat]) .empty (.univ 0) := HasQTypeM.emptyTy
  have hfd0 : HasQType (finR zeroNat :: [Fin zeroNat]) [.zero, .zero] finDrop finDropTy := by
    have h := hasQTypeM_weaken_prefix (finR zeroNat :: [Fin zeroNat]) finDrop_typed
    rw [rename_closed _ finDrop_closed, rename_closed _ finDropTy_closed] at h
    exact h
  refine peel (T := .empty) hR hT0 (fun wk _ hw hv0 hv1 => ?_)
  have hT := wk hT0
  have hk := hv1
  have hfd := wk hfd0
  rw [rename_closed _ finDrop_closed, rename_closed _ finDropTy_closed] at hfd
  refine peel (T := .empty) hw hT (fun wk _ hw hv0 hv1 => ?_)
  have hk := wk hk
  have he := hv1
  have hfd := wk hfd
  rw [rename_closed _ finDrop_closed, rename_closed _ finDropTy_closed] at hfd
  have h1 := HasQTypeM.app (σ := .one) (q := .zero) hfd (demote_to_zero hk)
  have h2 := HasQTypeM.app (σ := .one) (q := .one) h1 hv0
  exact HasQTypeM.unitElim (C := .empty) HasQTypeM.emptyTy h2
    (finTransport_typed (demote_to_zero hk) (demote_to_zero he))


/-- `fin_zero_empty : Fin 0 ⊸ Empty`: unroll the layer, drop the payload, and transport along
the impossible `succ k = 0` by large elimination on `box ppolyNat`. -/
def finZeroEmpty : Term :=
  .lam .one (Fin zeroNat)
    (.caseSum .one .empty (finL zeroNat) (finR zeroNat)
      (.app .one (.app .zero funroll zeroNat) (.var 0))
      (lpChain1 2 (fun _ => .empty) 0 (.unitElim .empty (.var 0) finTransport))
      (lpChain1 2 (fun _ => .empty) 0
        (.unitElim .empty (.app .one (.app .zero finDrop (.var 3)) (.var 0)) finTransport)))

theorem funroll_closed : scopedBelow 0 funroll = true := by rfl
theorem funrollTy_closed : scopedBelow 0 funrollTy = true := by rfl

theorem fin_zero_empty : HasQType [] [] finZeroEmpty (.pi .one (Fin zeroNat) .empty) := by
  have hFin : HasZeroType [] (Fin zeroNat) (.univ 0) := fin_wf HasQTypeM.zeroNat_typed
  have hFin' : HasZeroType [Fin zeroNat] zeroNat natTy := HasQTypeM.zeroNat_typed
  obtain ⟨_, _, hL, hR⟩ := sumTy_type_inv (finLayer_wf hFin')
  have hfu : HasQType [Fin zeroNat] [.zero] funroll funrollTy := by
    have h := hasQTypeM_weaken_prefix [Fin zeroNat] funroll_typed
    rw [rename_closed _ funroll_closed, rename_closed _ funrollTy_closed] at h
    exact h
  have h1 := HasQTypeM.app (σ := .one) (q := .zero) hfu HasQTypeM.zeroNat_typed
  have hx : HasQType [Fin zeroNat] [.one] (.var 0) (Fin zeroNat) :=
    HasQType.varAt (i := 0) rfl rfl (hasQTypeM_weaken0 hFin)
  have h2 : HasQType [Fin zeroNat] _
      (.app .one (.app .zero funroll zeroNat) (.var 0)) (.sumTy (finL zeroNat) (finR zeroNat)) :=
    HasQTypeM.app (σ := .one) (q := .one) h1 hx
  have eL : inlMotive (finL zeroNat) (finR zeroNat) .empty = .empty := rfl
  have eR : inrMotive (finL zeroNat) (finR zeroNat) .empty = .empty := rfl
  have hcase : HasQType [Fin zeroNat] [.one] _ .empty :=
    HasQTypeM.caseSum (σ := .one) (r := .one) (C := .empty) (γ_br := [.zero]) (by decide)
      hL hR HasQTypeM.emptyTy h2 (eL ▸ finZeroLeft_typed hL) (eR ▸ finZeroRight_typed hR)
  exact HasQTypeM.lam hFin HasQTypeM.emptyTy hcase

section Diagonal

open DisplayedSelf.Core.Consistency

private abbrev dCtx (l : Nat) : Ctx := [.var 0, .univ l]

private def dOracle : Nat → Option (Term → Prop)
  | 1 => some (fun w => PureSteps w (.var 0))
  | _ => none

private theorem dOracle_closed : ∀ k P, dOracle k = some P → PredStepClosed P := by
  intro k P hk
  match k with
  | 1 => simp only [dOracle, Option.some.injEq] at hk; subst hk; intro _ _ hps ht₂; exact PureSteps.trans hps ht₂
  | 0 | _ + 2 => cases hk

private theorem semEnv_dCtx {l : Nat} : SemEnv dOracle (dCtx l) varSub := by
  intro i A₀ hlk
  match i with
  | 0 =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    exact ⟨fun w => PureSteps w (.var 0), ⟨0, InterpLayer.tvar (Conv.refl (.var 1)) rfl (fun _ => Iff.rfl)⟩, PureSteps.refl _⟩
  | 1 =>
    simp only [lookupCtx, Option.some.injEq] at hlk; subst hlk
    exact ⟨fun A => ∃ P, InterpLevel dOracle l A P, ⟨l + 1, interpLevel_univ dOracle l⟩,
      ⟨fun w => PureSteps w (.var 0), InterpLayer.tvar (Conv.refl (.var 1)) rfl (fun _ => Iff.rfl)⟩⟩
  | _ + 2 => simp only [lookupCtx] at hlk; cases hlk

private theorem dCtx_var1 {l : Nat} : HasZeroType (dCtx l) (.var 1) (.univ l) :=
  HasQTypeM.var (σ := .zero) (Γ := dCtx l) (i := 1) (A₀ := .univ l) rfl (HasQTypeM.univ l)

private theorem dCtx_var0_one {l : Nat} : HasQType (dCtx l) [.one, .zero] (.var 0) (.var 1) :=
  HasQTypeM.var (σ := .one) (Γ := dCtx l) (i := 0) (A₀ := .var 0) rfl dCtx_var1

/-- The open singleton list `[x]` over the type variable `var 1`. -/
def tokList : Term := consBox (.var 1) (.var 0) (nilBox (.var 1))

/-- Type of a polymorphic list duplicator. -/
def diagTy (l : Nat) : Term := .pi .zero (.univ l) (.pi .one (LB 0) (pairLB 1))

private theorem tokList_typed {l : Nat} :
    HasQType (dCtx l) [.one, .zero] tokList (ListBox (.var 1)) := by
  have h := consBox_typed (Γ := dCtx l) (γ₁ := [.one, .zero]) (γ₂ := zeroVec 2) (A := .var 1)
    (a := .var 0) (xs := nilBox (.var 1)) dCtx_var1 dCtx_var0_one
    (nilBox_typed dCtx_var1)
  exact h

private theorem diag_open {l : Nat} {t : Term} (ht : HasQType [] [] t (diagTy l)) :
    HasQType (dCtx l) [.one, .zero]
      (.app .one (.app .zero (rename (· + 2) t) (.var 1)) tokList) (.sigma .one (ListBox (.var 1)) (ListBox (.var 2))) := by
  have hw := hasQTypeM_weaken_prefix (dCtx l) ht
  change HasQType (dCtx l) [.zero, .zero] (rename (· + 2) t) (rename (· + 2) (diagTy l)) at hw
  have h1 := HasQTypeM.app (σ := .one) (q := .zero) hw dCtx_var1
  have h2 := HasQTypeM.app (σ := .one) (q := .one) h1 tokList_typed
  simp only [Mode.toGrade, Grade.mul, scaleVec, subst0] at h2
  exact h2


/-- Runtime-observational diagonal property of a candidate list duplicator. -/
def ListDiagonal (l : Nat) (t : Term) : Prop :=
  ∀ A s, HasZeroType [] A (.univ l) → HasQType [] [] s (ListBox A) →
    RFullConv (.rLetPair (erase (.app .one (.app .zero t A) s)) (.rVar 1)) (erase s) ∧
    RFullConv (.rLetPair (erase (.app .one (.app .zero t A) s)) (.rVar 0)) (erase s)

private def isData : RTerm → Bool
  | .rUnit => true
  | .rInl a => isData a
  | .rInr a => isData a
  | .rPair a b => isData a && isData b
  | _ => false

private theorem rFullParRed_data {r u : RTerm} (hd : isData r = true) (h : RFullParRed r u) :
    u = r := by
  induction r generalizing u with
  | rUnit => cases h; rfl
  | rInl a ih => cases h with | rInl h' => exact congrArg _ (ih hd h')
  | rInr b ih => cases h with | rInr h' => exact congrArg _ (ih hd h')
  | rPair a b iha ihb =>
    simp only [isData, Bool.and_eq_true] at hd
    cases h with | rPair h1 h2 => rw [iha hd.1 h1, ihb hd.2 h2]
  | _ => simp [isData] at hd

private theorem rFullParSteps_data {r u : RTerm} (hd : isData r = true) (h : RFullParSteps r u) :
    u = r := by
  induction h with
  | refl _ => rfl
  | step hp _ ih => rw [rFullParRed_data hd hp] at ih; exact ih hd

private theorem rFullConv_data_inj {r₁ r₂ : RTerm} (h₁ : isData r₁ = true) (h₂ : isData r₂ = true)
    (h : RFullConv r₁ r₂) : r₁ = r₂ := by
  obtain ⟨u, hu₁, hu₂⟩ := rFullConv_confluence h
  exact (rFullParSteps_data h₁ hu₁).symm.trans (rFullParSteps_data h₂ hu₂)

private theorem rLetPair_fst (a b : RTerm) : RFullConv (.rLetPair (.rPair a b) (.rVar 1)) a :=
  RFullConv.par (.rLetPairBeta (.refl _) (.refl _) (.refl _))
private theorem rLetPair_snd (a b : RTerm) : RFullConv (.rLetPair (.rPair a b) (.rVar 0)) b :=
  RFullConv.par (.rLetPairBeta (.refl _) (.refl _) (.refl _))

private theorem inst_eq (t v : Term) :
    psubst (consSub v (consSub boolTy varSub)) (.app .one (.app .zero (rename (· + 2) t) (.var 1)) tokList)
      = .app .one (.app .zero t boolTy) (consBox boolTy v (nilBox boolTy)) := by
  have ht : psubst (consSub v (consSub boolTy varSub)) (rename (· + 2) t) = t := by
    rw [psubst_rename]; exact (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)
  simp only [psubst, ht, tokList, consBox, nilBox, ListBox, psubst_lift1_shift]
  rfl


private theorem sv_typed {l : Nat} {v : Term} (hv : HasQType [] [] v boolTy) :
    HasQType [] [] (consBox boolTy v (nilBox boolTy)) (ListBox boolTy) :=
  consBox_typed (Γ := []) (γ₁ := []) (γ₂ := []) (A := boolTy) (l := l) (HasQTypeM.cumul_zero l HasQTypeM.boolTy_wf) hv
    (nilBox_typed (HasQTypeM.cumul_zero l HasQTypeM.boolTy_wf))

/-- **Polymorphic lists are not linearly duplicable.** No closed
`t : Π (A :^0 U_l), ListBox A ⊸ ListBox A ⊗^1 ListBox A` is a runtime-observational diagonal:
that is, no such `t` satisfies `ListDiagonal l t`, namely that for every closed type `A` and closed
list `s : ListBox A` both erased components of `t A s` are `RFullConv`-equivalent to `erase s`.

The input instantiated at the abstract type variable carries one linear token `x : A`; linear usage
forces one output component to ignore `x` in its erasure, while its closed instances at
`x := true` and `x := false` must both be erased-equivalent to the respective singleton lists.
Contrast `dupBox_parametric_typed`, which duplicates lists given a duplicator on `A`. -/
theorem list_poly_not_linearly_duplicable (l : Nat) (t : Term)
    (ht : HasQType [] [] t (diagTy l)) : ¬ ListDiagonal l t := by
  intro hdiag
  have hT := diag_open ht
  obtain ⟨PT, hPT, hv⟩ := fundamental_lemma dOracle_closed hT (semEnv_dCtx (l := l))
  rw [psubst_varSub] at hPT hv
  obtain ⟨A', B', a, b, hps, -, -⟩ := semType_sigma_head hPT hv
  have hpair := subject_reduction_and_linear_conservation hT (pureSteps_to_steps hps)
  obtain ⟨γ₁, γ₂, -, -, hsub, -, -, ha, hb, -⟩ := pair_typing_inv hpair
  have h0 := lookupGrade_subUsage hsub 0
  rw [lookupGrade_addVec _ _ (by simp [hasQTypeM_length ha, hasQTypeM_length hb]),
    lookupGrade_scaleVec] at h0
  simp only [lookupGrade, Grade.one_mul] at h0
  have hz : lookupGrade γ₁ 0 = .zero ∨ lookupGrade γ₂ 0 = .zero := by
    generalize lookupGrade γ₁ 0 = g1 at h0 ⊢
    generalize lookupGrade γ₂ 0 = g2 at h0 ⊢
    cases g1 <;> cases g2 <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h0; decide)
  have hBool : HasZeroType [] boolTy (.univ l) := HasQTypeM.cumul_zero l HasQTypeM.boolTy_wf
  have inst : ∀ v : Term, HasQType [] [] v boolTy →
      RFullConv (erase (psubst (consSub v (consSub boolTy varSub)) a))
        (erase (consBox boolTy v (nilBox boolTy))) ∧
      RFullConv (erase (psubst (consSub v (consSub boolTy varSub)) b))
        (erase (consBox boolTy v (nilBox boolTy))) := by
    intro v hv
    have hs := sv_typed (l := l) hv
    have h1 := HasQTypeM.app (σ := .one) (q := .zero) ht hBool
    have h2 := HasQTypeM.app (σ := .one) (q := .one) h1 hs
    have hst := Steps.psubst (pureSteps_to_steps hps) (consSub v (consSub boolTy varSub))
    rw [inst_eq] at hst
    have hsim := erase_simulation h2 hst
    have hsim' : RFullConv (erase (.app .one (.app .zero t boolTy) (consBox boolTy v (nilBox boolTy))))
        (.rPair (erase (psubst (consSub v (consSub boolTy varSub)) a))
          (erase (psubst (consSub v (consSub boolTy varSub)) b))) := hsim
    have hd := hdiag boolTy _ hBool hs
    have pa := RFullConv.trans (RFullConv.map (f := fun r => RTerm.rLetPair r (.rVar 1))
      (fun h => .rLetPairCong h (.refl _)) hsim') (rLetPair_fst _ _)
    have pb := RFullConv.trans (RFullConv.map (f := fun r => RTerm.rLetPair r (.rVar 0))
      (fun h => .rLetPairCong h (.refl _)) hsim') (rLetPair_snd _ _)
    exact ⟨RFullConv.trans (RFullConv.symm pa) hd.1, RFullConv.trans (RFullConv.symm pb) hd.2⟩
  have hT' := inst trueB HasQTypeM.trueB_typed
  have hF' := inst falseB HasQTypeM.falseB_typed
  have hne : ¬ RFullConv (erase (consBox boolTy trueB (nilBox boolTy)))
      (erase (consBox boolTy falseB (nilBox boolTy))) := by
    intro h
    have := rFullConv_data_inj (by decide) (by decide) h
    exact absurd this (by decide)
  rcases hz with hz | hz
  · have heq : erase (psubst (consSub trueB (consSub boolTy varSub)) a) =
        erase (psubst (consSub falseB (consSub boolTy varSub)) a) := by
      apply erase_psubst_agree_of_usage ha
      intro i hi
      match i with
      | 0 => exact absurd hz hi
      | 1 => rfl
      | j + 2 => rfl
    exact hne (RFullConv.trans (RFullConv.symm hT'.1) (RFullConv.trans (heq ▸ RFullConv.refl _) hF'.1))
  · have heq : erase (psubst (consSub trueB (consSub boolTy varSub)) b) =
        erase (psubst (consSub falseB (consSub boolTy varSub)) b) := by
      apply erase_psubst_agree_of_usage hb
      intro i hi
      match i with
      | 0 => exact absurd hz hi
      | 1 => rfl
      | j + 2 => rfl
    exact hne (RFullConv.trans (RFullConv.symm hT'.2) (RFullConv.trans (heq ▸ RFullConv.refl _) hF'.2))


/-! ## Streams -/

/-- Streams over the head type `1 + A`: the padded stream `ν X. (1 + A) ⊗ X`. -/
def StreamBox (A : Term) : Term := .nuBox ppolyStream (.sumTy .unitTy A)

/-- `StreamBox (var k)`. -/
def SB (k : Nat) : Term := StreamBox (.var k)

/-- Type of a polymorphic stream duplicator. -/
def strDiagTy (l : Nat) : Term :=
  .pi .zero (.univ l) (.pi .one (SB 0) (.sigma .one (SB 1) (SB 2)))

/-- Head type `1 + A` in `dCtx`. -/
private def HT : Term := .sumTy .unitTy (.var 1)

private theorem sumU_wf {Γ : Ctx} {k l : Nat} (h : lookupCtx Γ k = some (.univ l)) :
    HasZeroType Γ (.sumTy .unitTy (.var k)) (.univ l) := by
  have := HasQTypeM.sumTy (σ := .zero) (l₁ := l) (l₂ := l) (Γ := Γ)
    (HasQTypeM.cumul_zero l HasQTypeM.unitTy) (varTy h)
  simpa [uMax] using this

private theorem HT_wf {l : Nat} : HasZeroType (dCtx l) HT (.univ l) := sumU_wf rfl

/-- Coalgebra `λ s. (s, inl ⋆)` on the state/head type `1 + A`. -/
def padCoalgG (A : Term) : Term :=
  .lam .one (.sumTy .unitTy A)
    (.pair .one (.sumTy .unitTy (rename (· + 1) A))
      (.sumTy .unitTy (rename (· + 1) (rename (· + 1) A)))
      (.var 0) (.inl .unitTy (rename (· + 1) A) .star))

/-- Stream carrying the linear token `y : A` in its first head: `inr y, inl ⋆, inl ⋆, …`. -/
def streamTok (A y : Term) : Term :=
  .unfoldNu ppolyStream (.sumTy .unitTy A) (.sumTy .unitTy A) (padCoalgG A) (.inr .unitTy A y)

private theorem sumUnit_wf {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ (.sumTy .unitTy A) (.univ l) := by
  have := HasQTypeM.sumTy (σ := .zero) (l₁ := l) (l₂ := l) (Γ := Γ)
    (HasQTypeM.cumul_zero l HasQTypeM.unitTy) hA
  simpa [uMax] using this

theorem padCoalgG_typed {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasQType Γ (zeroVec Γ.length) (padCoalgG A)
      (.pi .one (.sumTy .unitTy A)
        (rename (· + 1) (interpPoly ppolyStream (.sumTy .unitTy A) (.sumTy .unitTy A)))) := by
  have hU : HasZeroType Γ (.sumTy .unitTy A) (.univ l) := sumUnit_wf hA
  have hA1 : HasZeroType (.sumTy .unitTy A :: Γ) (rename (· + 1) A) (.univ l) :=
    hasQTypeM_weaken0 (W := .sumTy .unitTy A) hA
  have hA2 : HasZeroType (.sumTy .unitTy (rename (· + 1) A) :: .sumTy .unitTy A :: Γ)
      (rename (· + 1) (rename (· + 1) A)) (.univ l) :=
    hasQTypeM_weaken0 (W := .sumTy .unitTy (rename (· + 1) A)) hA1
  have hS2 : HasZeroType (.sumTy .unitTy A :: Γ) (.sumTy .unitTy (rename (· + 1) A)) (.univ l) :=
    sumUnit_wf hA1
  have hS3 : HasZeroType (.sumTy .unitTy (rename (· + 1) A) :: .sumTy .unitTy A :: Γ)
      (.sumTy .unitTy (rename (· + 1) (rename (· + 1) A))) (.univ l) := sumUnit_wf hA2
  have hB : HasZeroType (.sumTy .unitTy A :: Γ) (.sigma .one (.sumTy .unitTy (rename (· + 1) A)) (.sumTy .unitTy (rename (· + 1) (rename (· + 1) A)))) (.univ (uMax l l)) := HasQTypeM.sigma hS2 hS3
  have ha : HasQType (.sumTy .unitTy A :: Γ) (unitVec (Γ.length + 1) 0 .one) (.var 0)
      (.sumTy .unitTy (rename (· + 1) A)) :=
    HasQTypeM.var (σ := .one) (Γ := .sumTy .unitTy A :: Γ) (i := 0) (A₀ := .sumTy .unitTy A) rfl hS2
  have hb : HasQType (.sumTy .unitTy A :: Γ) (zeroVec (Γ.length + 1))
      (.inl .unitTy (rename (· + 1) A) .star) (.sumTy .unitTy (rename (· + 1) A)) :=
    HasQTypeM.inl (HasQTypeM.cumul_zero l HasQTypeM.unitTy) hA1 HasQTypeM.star
  have esub : subst0 (.var 0) (.sumTy .unitTy (rename (· + 1) (rename (· + 1) A))) =
      .sumTy .unitTy (rename (· + 1) A) := by
    show Term.sumTy (subst0 (.var 0) .unitTy) (subst0 (.var 0) (rename (· + 1) (rename (· + 1) A))) = _
    rw [subst0_rename_one]; rfl
  have hb' : HasQTypeM .one (.sumTy .unitTy A :: Γ) (zeroVec (Γ.length + 1))
      (.inl .unitTy (rename (· + 1) A) .star)
      (subst0 (.var 0) (.sumTy .unitTy (rename (· + 1) (rename (· + 1) A)))) := by
    rw [esub]; exact hb
  have hp := HasQTypeM.pair (σ := .one) (q := .one) hS2 hS3 ha hb'
  have e : addVec (scaleVec (Grade.mul Mode.one.toGrade .one) (unitVec (Γ.length + 1) 0 .one))
      (zeroVec (Γ.length + 1)) = Grade.mul Mode.one.toGrade .one :: zeroVec Γ.length := by
    simp [unitVec, zeroVec, addVec, Mode.toGrade]
  rw [e] at hp
  have e1 : rename (liftRen (· + 1)) (rename (· + 1) A) = rename (· + 1) (rename (· + 1) A) := by
    rw [rename_rename, rename_rename]; apply rename_ext; intro i; rfl
  have eB : rename (· + 1) (interpPoly ppolyStream (.sumTy .unitTy A) (.sumTy .unitTy A)) =
      .sigma .one (.sumTy .unitTy (rename (· + 1) A))
        (.sumTy .unitTy (rename (· + 1) (rename (· + 1) A))) := by
    simp only [interpPoly, ppolyStream, rename, e1]
  rw [eB]
  exact HasQTypeM.lam hU hB hp

theorem streamTok_typed {Γ : Ctx} {γ : Usage} {A y : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) (hy : HasQType Γ γ y A) :
    HasQType Γ γ (streamTok A y) (StreamBox A) := by
  have hU : HasZeroType Γ (.sumTy .unitTy A) (.univ l) := sumUnit_wf hA
  have hseed : HasQType Γ γ (.inr .unitTy A y) (.sumTy .unitTy A) :=
    HasQTypeM.inr (HasQTypeM.cumul_zero l HasQTypeM.unitTy) hA hy
  have hlen : (zeroVec Γ.length).length = Γ.length := zeroVec_length _
  have h := HasQTypeM.unfoldNu (σ := .one) (γ_c := zeroVec Γ.length) (P := ppolyStream) hlen hU hU
    (by simpa [Mode.toGrade, Grade.mul] using padCoalgG_typed hA) hseed
  have hl : γ.length = Γ.length := hasQTypeM_length hy
  have e : addVec (zeroVec Γ.length) γ = γ := by rw [← hl]; exact zero_addVec
  simp only [Mode.toGrade, Grade.mul, scaleVec_zeroVec] at h
  rw [e] at h
  exact h


/-- First observation of an erased stream: the erased head of its one-layer unfolding. -/
def rHead (r : RTerm) : RTerm := .rLetPair (.rOutNu ppolyStream r) (.rVar 1)

/-- Runtime-observational diagonal property on the first head of a candidate stream duplicator. -/
def StreamDiagonal (l : Nat) (t : Term) : Prop :=
  ∀ A s, HasZeroType [] A (.univ l) → HasQType [] [] s (StreamBox A) →
    RFullConv (rHead (.rLetPair (erase (.app .one (.app .zero t A) s)) (.rVar 1))) (rHead (erase s)) ∧
    RFullConv (rHead (.rLetPair (erase (.app .one (.app .zero t A) s)) (.rVar 0))) (rHead (erase s))

private theorem strDiag_open {l : Nat} {t : Term} (ht : HasQType [] [] t (strDiagTy l)) :
    HasQType (dCtx l) [.one, .zero]
      (.app .one (.app .zero (rename (· + 2) t) (.var 1)) (streamTok (.var 1) (.var 0)))
      (.sigma .one (StreamBox (.var 1)) (StreamBox (.var 2))) := by
  have hw := hasQTypeM_weaken_prefix (dCtx l) ht
  change HasQType (dCtx l) [.zero, .zero] (rename (· + 2) t) (rename (· + 2) (strDiagTy l)) at hw
  have h1 := HasQTypeM.app (σ := .one) (q := .zero) hw dCtx_var1
  have h2 := HasQTypeM.app (σ := .one) (q := .one) h1 (streamTok_typed dCtx_var1 dCtx_var0_one)
  simp only [Mode.toGrade, Grade.mul, scaleVec, subst0] at h2
  exact h2

private theorem strInst_eq (t v : Term) :
    psubst (consSub v (consSub boolTy varSub))
        (.app .one (.app .zero (rename (· + 2) t) (.var 1)) (streamTok (.var 1) (.var 0)))
      = .app .one (.app .zero t boolTy) (streamTok boolTy v) := by
  have ht : psubst (consSub v (consSub boolTy varSub)) (rename (· + 2) t) = t := by
    rw [psubst_rename]; exact (psubst_ext t (fun _ => rfl)).trans (psubst_varSub t)
  simp only [psubst, ht, streamTok, padCoalgG, psubst_lift1_shift]
  rfl


private theorem rcd_steps (r : RTerm) : RFullParSteps r (rCompleteDevFull r) :=
  .step (rFullParRed_triangle (RFullParRed.refl r)) (.refl _)

private theorem rHead_tok_steps (c y : RTerm)
    (h : rCompleteDevFull (rCompleteDevFull (rCompleteDevFull (rCompleteDevFull
      (rHead (.rUnfoldNu ppolyStream c (.rInr y)))))) = .rInr y) :
    RFullParSteps (rHead (.rUnfoldNu ppolyStream c (.rInr y))) (.rInr y) := by
  generalize rHead (.rUnfoldNu ppolyStream c (.rInr y)) = r at h ⊢
  have := (((rcd_steps r).trans (rcd_steps (rCompleteDevFull r))).trans
    (rcd_steps (rCompleteDevFull (rCompleteDevFull r)))).trans
    (rcd_steps (rCompleteDevFull (rCompleteDevFull (rCompleteDevFull r))))
  rwa [h] at this

private theorem rHead_tok_true :
    RFullConv (rHead (erase (streamTok boolTy trueB))) (.rInr (.rInl .rUnit)) :=
  rFullParSteps_to_rFullConv (rHead_tok_steps _ _ (by decide))

private theorem rHead_tok_false :
    RFullConv (rHead (erase (streamTok boolTy falseB))) (.rInr (.rInr .rUnit)) :=
  rFullParSteps_to_rFullConv (rHead_tok_steps _ _ (by decide))

/-- **Polymorphic padded streams are not linearly duplicable.** No closed
`t : Π (A :^0 U_l), Stream(1 + A) ⊸ Stream(1 + A) ⊗^1 Stream(1 + A)` satisfies `StreamDiagonal l t`:
for every closed type `A` and closed stream `s`, the erased first heads of both components of
`t A s` cannot both be `RFullConv`-equivalent to the erased first head of `s`. The witness input is
the stream `inr x, inl ⋆, inl ⋆, …` carrying a linear token `x : A`. -/
theorem stream_poly_not_linearly_duplicable (l : Nat) (t : Term)
    (ht : HasQType [] [] t (strDiagTy l)) : ¬ StreamDiagonal l t := by
  intro hdiag
  have hT := strDiag_open ht
  obtain ⟨PT, hPT, hv⟩ := fundamental_lemma dOracle_closed hT (semEnv_dCtx (l := l))
  rw [psubst_varSub] at hPT hv
  obtain ⟨A', B', a, b, hps, -, -⟩ := semType_sigma_head hPT hv
  have hpair := subject_reduction_and_linear_conservation hT (pureSteps_to_steps hps)
  obtain ⟨γ₁, γ₂, -, -, hsub, -, -, ha, hb, -⟩ := pair_typing_inv hpair
  have h0 := lookupGrade_subUsage hsub 0
  rw [lookupGrade_addVec _ _ (by simp [hasQTypeM_length ha, hasQTypeM_length hb]),
    lookupGrade_scaleVec] at h0
  simp only [lookupGrade, Grade.one_mul] at h0
  have hz : lookupGrade γ₁ 0 = .zero ∨ lookupGrade γ₂ 0 = .zero := by
    generalize lookupGrade γ₁ 0 = g1 at h0 ⊢
    generalize lookupGrade γ₂ 0 = g2 at h0 ⊢
    cases g1 <;> cases g2 <;> first | (left; rfl) | (right; rfl) | (exfalso; revert h0; decide)
  have hBool : HasZeroType [] boolTy (.univ l) := HasQTypeM.cumul_zero l HasQTypeM.boolTy_wf
  have inst : ∀ v : Term, HasQType [] [] v boolTy →
      RFullConv (rHead (erase (psubst (consSub v (consSub boolTy varSub)) a)))
        (rHead (erase (streamTok boolTy v))) ∧
      RFullConv (rHead (erase (psubst (consSub v (consSub boolTy varSub)) b)))
        (rHead (erase (streamTok boolTy v))) := by
    intro v hv
    have hs := streamTok_typed hBool hv
    have h1 := HasQTypeM.app (σ := .one) (q := .zero) ht hBool
    have h2 := HasQTypeM.app (σ := .one) (q := .one) h1 hs
    have hst := Steps.psubst (pureSteps_to_steps hps) (consSub v (consSub boolTy varSub))
    rw [strInst_eq] at hst
    have hsim := erase_simulation h2 hst
    have hsim' : RFullConv (erase (.app .one (.app .zero t boolTy) (streamTok boolTy v)))
        (.rPair (erase (psubst (consSub v (consSub boolTy varSub)) a))
          (erase (psubst (consSub v (consSub boolTy varSub)) b))) := hsim
    have hd := hdiag boolTy _ hBool hs
    have pa := RFullConv.trans (RFullConv.map (f := fun r => RTerm.rLetPair r (.rVar 1))
      (fun h => .rLetPairCong h (.refl _)) hsim') (rLetPair_fst _ _)
    have pb := RFullConv.trans (RFullConv.map (f := fun r => RTerm.rLetPair r (.rVar 0))
      (fun h => .rLetPairCong h (.refl _)) hsim') (rLetPair_snd _ _)
    have pa' := RFullConv.map (f := rHead) (fun h => .rLetPairCong (.rOutNuCong h) (.refl _)) pa
    have pb' := RFullConv.map (f := rHead) (fun h => .rLetPairCong (.rOutNuCong h) (.refl _)) pb
    exact ⟨RFullConv.trans (RFullConv.symm pa') hd.1, RFullConv.trans (RFullConv.symm pb') hd.2⟩
  have hT' := inst trueB HasQTypeM.trueB_typed
  have hF' := inst falseB HasQTypeM.falseB_typed
  have hne : ¬ RFullConv (rHead (erase (streamTok boolTy trueB)))
      (rHead (erase (streamTok boolTy falseB))) := by
    intro h
    have h' := RFullConv.trans (RFullConv.symm rHead_tok_true) (RFullConv.trans h rHead_tok_false)
    have := rFullConv_data_inj (by decide) (by decide) h'
    exact absurd this (by decide)
  rcases hz with hz | hz
  · have heq : erase (psubst (consSub trueB (consSub boolTy varSub)) a) =
        erase (psubst (consSub falseB (consSub boolTy varSub)) a) := by
      apply erase_psubst_agree_of_usage ha
      intro i hi
      match i with
      | 0 => exact absurd hz hi
      | 1 => rfl
      | j + 2 => rfl
    exact hne (RFullConv.trans (RFullConv.symm hT'.1)
      (RFullConv.trans (congrArg rHead heq ▸ RFullConv.refl _) hF'.1))
  · have heq : erase (psubst (consSub trueB (consSub boolTy varSub)) b) =
        erase (psubst (consSub falseB (consSub boolTy varSub)) b) := by
      apply erase_psubst_agree_of_usage hb
      intro i hi
      match i with
      | 0 => exact absurd hz hi
      | 1 => rfl
      | j + 2 => rfl
    exact hne (RFullConv.trans (RFullConv.symm hT'.2)
      (RFullConv.trans (congrArg rHead heq ▸ RFullConv.refl _) hF'.2))

end Diagonal
/-! ## Plain Coinductive Streams `ν X. A ⊗ X` -/

/-- Plain (unpadded) streams over the payload type `A`: `StreamNu A := ν X. A ⊗ X`.
`StreamBox A` is the padded variant over the head type `1 + A`. -/
def StreamNu (A : Term) : Term := .nuBox ppolyStream A

theorem streamNu_wf {Γ : Ctx} {A : Term} {l : Nat} (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ (StreamNu A) (.univ l) :=
  HasQTypeM.nuBox hA

/-- Linear one-layer observation `StreamNu A ⊸ A ⊗^1 StreamNu A`, the head and the tail of a stream
delivered together because neither may be dropped. -/
def unconsStream (A : Term) : Term :=
  .lam .one (StreamNu A) (.outNu ppolyStream (rename (· + 1) A) (.var 0))

theorem unconsStream_typed_and_zero_cost {Γ : Ctx} {A : Term} {l : Nat}
    (hA : HasZeroType Γ A (.univ l)) :
    HasQType Γ (zeroVec Γ.length) (unconsStream A)
      (.pi .one (StreamNu A) (.sigma .one (rename (· + 1) A) (StreamNu (rename (· + 2) A)))) ∧
    erase (unconsStream A) = .rLam (.rOutNu ppolyStream (.rVar 0)) := by
  have hA1 : HasZeroType (StreamNu A :: Γ) (rename (· + 1) A) (.univ l) := hasQTypeM_weaken0 hA
  have hS := streamNu_wf hA
  have hv : HasQType (StreamNu A :: Γ) (unitVec (Γ.length + 1) 0 .one) (.var 0)
      (StreamNu (rename (· + 1) A)) :=
    HasQTypeM.var (σ := .one) (Γ := StreamNu A :: Γ) (i := 0) (A₀ := StreamNu A) rfl
      (streamNu_wf hA1)
  have ho := HasQTypeM.outNu (σ := .one) hA1 hv
  have hcod : HasZeroType (StreamNu A :: Γ)
      (.sigma .one (rename (· + 1) A) (StreamNu (rename (· + 2) A))) (.univ (uMax l l)) := by
    have hA2 : HasZeroType (rename (· + 1) A :: StreamNu A :: Γ) (rename (· + 2) A) (.univ l) := by
      simpa [HasZeroType, zeroVec, rename, rename_rename] using
        hasQTypeM_weaken_prefix [rename (· + 1) A, StreamNu A] hA
    exact HasQTypeM.sigma hA1 (streamNu_wf hA2)
  have e : interpPoly ppolyStream (rename (· + 1) A) (.nuBox ppolyStream (rename (· + 1) A)) =
      .sigma .one (rename (· + 1) A) (StreamNu (rename (· + 2) A)) := by
    simp [interpPoly, ppolyStream, StreamNu, rename, rename_rename]
  rw [e] at ho
  refine ⟨HasQTypeM.lam hS hcod ?_, rfl⟩
  simpa [unitVec, zeroVec, Mode.toGrade, Grade.mul] using ho


end DisplayedSelf.Core.PolarizedData
