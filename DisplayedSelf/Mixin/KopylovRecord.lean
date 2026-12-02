/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Checker
import DisplayedSelf.Core.EvalCheck

/-!
# Kopylov Extensible Dependent Records & Linear Function-Record Impossibility (`DisplayedSelf.Mixin.KopylovRecord`)

Mechanizes Kopylov (LICS 2003) extensible dependent records directly inside `DisplayedSelf.Core.Term`
using zero new AST constructors:

1. **Single-Field Record Types & Concatenation**:
   - `SingleField ℓ₀ A := Π (ℓ :^ω Nat), Π (p :^0 Eq Nat ℓ ℓ₀), A`
   - `selField r ℓ₀ := (r @ω ℓ₀) @0 (refl ℓ₀)`
   - `RecConcat R₁ R₂ := ι (self : R₁) . R₂` (dependent record concatenation with late-bound `self`)
   - Width subtyping (`recWidthSubLin : RecConcat R₁ R₂ ⊸ R₁`) with zero-cost erasure `λ r. r` by `rfl`.
2. **Heterogeneous Dependent Multi-Field Record with `rfl` Erasure Equality**:
   Using `indBox polyNat U₀` large elimination (`recFieldTy : 0 ↦ Bool, 1 ↦ Nat, 2+_ ↦ Eq Bool true true`)
   together with `eqElim`, all three field projections of `{0 = true : Bool ; 1 = 7 : Nat ; 2 = refl true : Eq Bool (self.0) true}`
   share **syntactically identical erasures `erase w₀ = erase w₁ = erase w₂` by `rfl`**, avoiding open
   `RConv` completely! Also certifies diamond inheritance (coincident labels with refined field types)
   and live `Steps` β-selection.
3. **Linear Function-Record Impossibility Theorem (`kopylov_pi_record_forces_omega`,
   `kopylov_pi_record_no_linear_projection_pair`)**:
   Proves that in QTT (`{0, 1, ω}`), projecting any two runtime fields `selField r ℓ₁` and
   `selField r ℓ₂` from a function-encoded record `r : R` into a linear pair forces `r`'s grade to be
   `ω` (`1 + 1 = ω`, never `1`). Hence no closed linear constructor can pack two independent `1`-graded
   linear resources into a Kopylov `Π`-record and project both linearly—explaining why stateful linear
   custody in `PhaseModule.lean` canonically uses multiplicative `Σ^1` + additive `Refined`!
-/

namespace DisplayedSelf.Mixin.KopylovRecord

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Functorial.Dilemma (polyNat)

/-! ## 1. Single-Field Kopylov Records, Selection, Concatenation & Width Subtyping -/

/-- Kopylov single-field record type `{ ℓ₀ : A } := Π (ℓ :^ω Nat), Π (p :^0 Eq Nat ℓ ℓ₀), A`. -/
def SingleField (ℓ₀ A : Term) : Term :=
  .pi .omega natTy (.pi .zero (.eqTy natTy (.var 0) (rename (· + 1) ℓ₀)) (rename (· + 2) A))

/-- Field selection `r.ℓ₀ := (r @ω ℓ₀) @0 (refl ℓ₀)`. -/
def selField (r ℓ₀ : Term) : Term :=
  .app .zero (.app .omega r ℓ₀) (.refl ℓ₀)

/-- Left-associative dependent Kopylov record concatenation `{ self : R₁ ; R₂[self] }`. -/
def RecConcat (R₁ R₂ : Term) : Term :=
  .isect R₁ R₂

/-- Zero-cost linear width subtyping coercion `RecConcat R₁ R₂ ⊸ R₁` (`erase = λ r. r` by `rfl`). -/
def recWidthSubLin (R₁ R₂ : Term) : Term :=
  .lam .one (RecConcat R₁ R₂) (.isectBase (.var 0))

/-- Zero-cost unrestricted width subtyping coercion `RecConcat R₁ R₂ → R₁` (`erase = λ r. r` by `rfl`). -/
def recWidthSub (R₁ R₂ : Term) : Term :=
  .lam .omega (RecConcat R₁ R₂) (.isectBase (.var 0))

private theorem uMax_zero_zero (l : Nat) : uMax 0 (uMax 0 l) = l := by
  simp [uMax]

theorem SingleField_wf {Γ : Ctx} {ℓ₀ A : Term} {l : Nat}
    (hℓ : HasZeroType Γ ℓ₀ natTy) (hA : HasZeroType Γ A (.univ l)) :
    HasZeroType Γ (SingleField ℓ₀ A) (.univ l) := by
  have hℓ1 : HasZeroType (natTy :: Γ) (rename (· + 1) ℓ₀) natTy := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := natTy) hℓ
  have hEq : HasZeroType (natTy :: Γ) (.eqTy natTy (.var 0) (rename (· + 1) ℓ₀)) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf) hℓ1
  have hA1 : HasZeroType (natTy :: Γ) (rename (· + 1) A) (.univ l) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := natTy) hA
  have hA2 : HasZeroType (.eqTy natTy (.var 0) (rename (· + 1) ℓ₀) :: natTy :: Γ)
      (rename (· + 2) A) (.univ l) := by
    simpa [HasZeroType, zeroVec, rename_rename, Nat.add_assoc, rename] using
      hasQTypeM_weaken0 (W := .eqTy natTy (.var 0) (rename (· + 1) ℓ₀)) hA1
  have hinner := HasQTypeM.pi (σ := .zero) (q := .zero) hEq hA2
  have houter := HasQTypeM.pi (σ := .zero) (q := .omega) HasQTypeM.natTy_wf hinner
  simpa [SingleField, uMax_zero_zero] using houter

private theorem addVec_zeroVec_right : ∀ γ : Usage, addVec γ (zeroVec γ.length) = γ
  | [] => rfl
  | g :: gs => by simp [zeroVec, addVec, Grade.add_zero, addVec_zeroVec_right gs]

theorem selField_typed {σ : Mode} {Γ : Ctx} {γ γ_ℓ : Usage} {r ℓ₀ A : Term}
    (hℓ : HasQTypeM σ Γ γ_ℓ ℓ₀ natTy)
    (hr : HasQTypeM σ Γ γ r (SingleField ℓ₀ A)) :
    HasQTypeM σ Γ (addVec γ (scaleVec (Grade.mul σ.toGrade .omega) γ_ℓ)) (selField r ℓ₀) A := by
  have hℓ' : HasQTypeM (σ.mul (Mode.ofGrade .omega)) Γ γ_ℓ ℓ₀ natTy := by
    cases σ <;> simpa [Mode.ofGrade, Mode.mul] using hℓ
  have ha1 := HasQTypeM.app hr hℓ'
  have hsub1 : subst0 ℓ₀ (.pi .zero (.eqTy natTy (.var 0) (rename (· + 1) ℓ₀)) (rename (· + 2) A)) =
      .pi .zero (.eqTy natTy ℓ₀ ℓ₀) (rename (· + 1) A) := by
    simp only [subst0, psubst, consSub, psubst_rename]
    congr 1
    · congr 1
      exact (psubst_ext ℓ₀ (fun _ => rfl)).trans (psubst_varSub ℓ₀)
    · rw [rename_eq_psubst]
      exact psubst_ext A (fun _ => rfl)
  rw [hsub1] at ha1
  have hrefl : HasQTypeM .zero Γ (zeroVec Γ.length) (.refl ℓ₀) (.eqTy natTy ℓ₀ ℓ₀) :=
    HasQTypeM.refl HasQTypeM.natTy_wf (demote_to_zero hℓ)
  have ha2 := HasQTypeM.app ha1 (by
    simpa [Mode.ofGrade, Mode.toGrade, Grade.mul] using hrefl)
  have hsub2 : subst0 (.refl ℓ₀) (rename (· + 1) A) = A := subst0_rename_one _ _
  have hlen : (addVec γ (scaleVec (Grade.mul σ.toGrade .omega) γ_ℓ)).length = Γ.length :=
    hasQTypeM_length ha1
  have hzero : Grade.mul σ.toGrade .zero = .zero := by cases σ <;> rfl
  rw [hsub2, hzero, scaleVec_zero, zeroVec_length, ← hlen, addVec_zeroVec_right] at ha2
  exact ha2

theorem selField_natLit_typed {σ : Mode} {Γ : Ctx} {γ : Usage} {r A : Term} (k : Nat)
    (hr : HasQTypeM σ Γ γ r (SingleField (natLit k) A)) :
    HasQTypeM σ Γ γ (selField r (natLit k)) A := by
  have hk : HasQTypeM σ Γ (zeroVec Γ.length) (natLit k) natTy := HasQTypeM.natLit_typed k
  have h := selField_typed hk hr
  have hlen : γ.length = Γ.length := hasQTypeM_length hr
  rw [scaleVec_zeroVec, ← hlen, addVec_zeroVec_right] at h
  exact h

theorem recWidthSubLin_typed_and_zero_cost {Γ : Ctx} {R₁ R₂ : Term} {l₁ l₂ : Nat}
    (hR₁ : HasZeroType Γ R₁ (.univ l₁)) (hR₂ : HasZeroType (R₁ :: Γ) R₂ (.univ l₂)) :
    HasQType Γ (zeroVec Γ.length) (recWidthSubLin R₁ R₂) (.pi .one (RecConcat R₁ R₂) (rename (· + 1) R₁)) ∧
    erase (recWidthSubLin R₁ R₂) = .rLam (.rVar 0) := by
  have hRC := HasQTypeM.isect (σ := .zero) hR₁ hR₂
  have hR₁_1 : HasZeroType (RecConcat R₁ R₂ :: Γ) (rename (· + 1) R₁) (.univ l₁) := by
    simpa [HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := RecConcat R₁ R₂) hR₁
  have hv0 : HasQType (RecConcat R₁ R₂ :: Γ) (.one :: zeroVec Γ.length) (.var 0)
      (rename (· + 1) (RecConcat R₁ R₂)) := by
    simpa [unitVec, zeroVec, Mode.toGrade] using
      HasQTypeM.var (σ := .one) (Γ := RecConcat R₁ R₂ :: Γ) (i := 0) (A₀ := RecConcat R₁ R₂) rfl
        (hasQTypeM_weaken0 (W := RecConcat R₁ R₂) hRC)
  have hbase : HasQType (RecConcat R₁ R₂ :: Γ) (.one :: zeroVec Γ.length) (.isectBase (.var 0))
      (rename (· + 1) R₁) := by
    simpa [RecConcat, rename] using HasQTypeM.isectBase hv0
  exact ⟨HasQTypeM.lam (q := .one) hRC hR₁_1 (by simpa [Mode.toGrade, Grade.one_mul] using hbase), rfl⟩

/-! ## 2. Heterogeneous Dependent Multi-Field Record (`erase w₀ = erase w₁ = erase w₂` by `rfl`!) -/

/-- Type-level field schema `recFieldTy : Nat → U₀` mapping:
- `0 ↦ Bool`
- `1 ↦ Nat`
- `2 + k ↦ Eq Bool true true`

Using `indBox polyNat U₀` large elimination, a single dispatcher `hetRaw : Π (ℓ :^ω Nat), recFieldTy ℓ`
serves ALL three fields and transports cleanly along `p :^0 Eq Nat ℓ k` via `eqElim`! -/
def recFieldTyTailStep : Term :=
  let S := Term.sumTy .unitTy natTy
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero (.eqTy S (.inl .unitTy natTy (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let R_all := Term.sigma .zero natTy
    (.sigma .zero (.eqTy S (.inr .unitTy natTy (.var 0)) (.var 1)) (.univ 0))
  .lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (.univ 0) (rename (· + 1) L_all) (rename (· + 1) R_all) (.var 0)
        natTy
        (.eqTy boolTy trueB trueB)))

def recFieldTyStep : Term :=
  let S := Term.sumTy .unitTy natTy
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero (.eqTy S (.inl .unitTy natTy (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let R_all := Term.sigma .zero natTy
    (.sigma .zero (.eqTy S (.inr .unitTy natTy (.var 0)) (.var 1)) (.univ 0))
  .lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (.univ 0) (rename (· + 1) L_all) (rename (· + 1) R_all) (.var 0)
        boolTy
        (.letPair .zero .one (.univ 0) (.var 0)
          (.indBox polyNat (.univ 0) recFieldTyTailStep (.var 1)))))

def recFieldTy (ℓ : Term) : Term :=
  .indBox polyNat (.univ 0) recFieldTyStep ℓ

/-- Exponential `!A := Σ (_ :^ω A), Unit` enabling clean linear dropping inside `indBox` paramorphisms. -/
private def Bang (A : Term) : Term := .sigma .omega A .unitTy
private def bangIntro (A v : Term) : Term := .pair .omega A .unitTy v .star

/-- Shifted pair motive `HetPair ℓ := !recFieldTy ℓ ⊗^1 !recFieldTy (succ ℓ)` for 1-pass `indBox`. -/
private def HetPair (ℓ : Term) : Term :=
  .sigma .one (Bang (recFieldTy ℓ)) (Bang (recFieldTy (succNat (rename (· + 1) ℓ))))

/-- Dependent field-value dispatcher `hetRaw : Π (ℓ :^ω Nat), recFieldTy ℓ`:
- `0 ↦ trueB : Bool`
- `1 ↦ natLit 7 : Nat`
- `2 + k ↦ refl trueB : Eq Bool true true`
Computed via a single linear `indBox` pass over `HetPair`! -/
def hetRaw : Term :=
  let S := Term.sumTy .unitTy natTy
  let L_all := Term.sigma .zero .unitTy
    (.sigma .zero (.eqTy S (.inl .unitTy natTy (.var 0)) (.var 1))
      (.sigma .zero (.eqTy .unitTy .star (.var 1)) .unitTy))
  let R_all := Term.sigma .zero natTy
    (.sigma .zero (.eqTy S (.inr .unitTy natTy (.var 0)) (.var 1))
      (HetPair (.var 1)))
  let basePair := Term.pair .one (Bang boolTy) (Bang natTy)
    (bangIntro boolTy trueB) (bangIntro natTy (natLit 7))
  let hetPairStep := Term.lam .zero S
    (.lam .one (.sumTy L_all R_all)
      (.caseSum .one (HetPair (.roll polyNat (.var 2)))
        (rename (· + 1) L_all) (rename (· + 1) R_all) (.var 0)
        (.letPair .zero .one (HetPair (.roll polyNat (.var 3))) (.var 0)
          (.letPair .zero .one (HetPair (.roll polyNat (.var 5))) (.var 0)
            (.letPair .zero .one (HetPair (.roll polyNat (.var 7))) (.var 0)
              (.unitElim (HetPair (.roll polyNat (.var 9))) (.var 0)
                (.eqElim S (HetPair (.roll polyNat (.var 0)))
                  basePair (.inl .unitTy natTy (.var 5)) (.var 8) (.var 3))))))
        (.letPair .zero .one (HetPair (.roll polyNat (.var 3))) (.var 0)
          (.letPair .zero .one (HetPair (.roll polyNat (.var 5))) (.var 0)
            (.letPair .one .one (HetPair (.roll polyNat (.var 7))) (.var 0)
              (.letPair .omega .one (HetPair (.roll polyNat (.var 9))) (.var 1)
                (.unitElim (HetPair (.roll polyNat (.var 11))) (.var 0)
                  (.eqElim S (HetPair (.roll polyNat (.var 0)))
                    (.pair .one (Bang (recFieldTy (succNat (.var 7))))
                      (Bang (.eqTy boolTy trueB trueB))
                      (.var 2)
                      (bangIntro (.eqTy boolTy trueB trueB) (.refl trueB)))
                    (.inr .unitTy natTy (.var 7)) (.var 10) (.var 5)))))))))
  .lam .omega natTy
    (.letPair .one .one (recFieldTy (.var 1))
      (.indBox polyNat (HetPair (.var 0)) hetPairStep (.var 0))
      (.letPair .omega .one (recFieldTy (.var 3)) (.var 0)
        (.unitElim (recFieldTy (.var 5)) (.var 0)
          (.letPair .omega .one (recFieldTy (.var 5)) (.var 3)
            (.unitElim (recFieldTy (.var 7)) (.var 0) (.var 1))))))

theorem hetRaw_typed :
    HasQType [] [] hetRaw (.pi .omega natTy (recFieldTy (.var 0))) :=
  checkQType_sound (fuel := 160) (convFuel := 24) rfl

/-- Generic field-projection adapter for field index `k`:
`λ (ℓ :^ω Nat) (p :^0 Eq Nat ℓ k). eqElim Nat recFieldTy (hetRaw @ω ℓ) ℓ k p`.
Crucially, `erase (hetFieldWitness k)` is **independent of `k`** because `.lam .zero` and `.eqElim`
erase transparently! -/
def hetFieldWitness (k : Nat) : Term :=
  .lam .omega natTy
    (.lam .zero (.eqTy natTy (.var 0) (natLit k))
      (.eqElim natTy (recFieldTy (.var 0)) (.app .omega hetRaw (.var 1)) (.var 1) (natLit k) (.var 0)))

/-- **Syntactic `rfl` Erasure Sharing Across ALL Heterogeneous Fields**:
For any field indices `k₁, k₂ : Nat`, `hetFieldWitness k₁` and `hetFieldWitness k₂` have
**literally identical erasures by `rfl`** — no open `RConv` needed! -/
theorem hetFieldWitness_erase_eq (k₁ k₂ : Nat) :
    erase (hetFieldWitness k₁) = erase (hetFieldWitness k₂) := rfl

/-- 3-field heterogeneous dependent Kopylov record type:
`{ 0 : Bool ; 1 : Nat ; 2 : Eq Bool (self.0) true }` (where field `2` depends on `self` field `0`!). -/
def Rec0 : Term := SingleField (natLit 0) boolTy
def Rec01 : Term := RecConcat Rec0 (SingleField (natLit 1) natTy)
def Rec012 : Term :=
  RecConcat Rec01
    (SingleField (natLit 2) (.eqTy boolTy (selField (.isectBase (.var 0)) (natLit 0)) trueB))

/-- The 3-field heterogeneous dependent Kopylov record inhabitant:
`{ 0 = true ; 1 = 7 ; 2 = refl true } : Rec012`. -/
def hetDepRecord : Term :=
  let rec01 := Term.isectIntro Rec0 (SingleField (natLit 1) natTy) (hetFieldWitness 0) (hetFieldWitness 1)
  .isectIntro Rec01
    (SingleField (natLit 2) (.eqTy boolTy (selField (.isectBase (.var 0)) (natLit 0)) trueB))
    rec01 (hetFieldWitness 2)

private theorem recFieldTyStep_closed : scopedBelow 0 recFieldTyStep = true := rfl
private theorem hetRaw_closed : scopedBelow 0 hetRaw = true := rfl
private theorem natLit_closed : ∀ k : Nat, scopedBelow 0 (natLit k) = true
  | 0 => rfl
  | k + 1 => by simp [natLit, succNat, scopedBelow, natLit_closed k]

private theorem recFieldTy_wf {Γ : Ctx} {ℓ : Term} (hℓ : HasZeroType Γ ℓ natTy) :
    HasZeroType Γ (recFieldTy ℓ) (.univ 0) := by
  have hs0 : HasZeroType [] recFieldTyStep (indBoxStepTy polyNat (.univ 0)) :=
    checkZeroType_sound (fuel := 120) (convFuel := 20) rfl
  have hs : HasZeroType Γ recFieldTyStep (indBoxStepTy polyNat (.univ 0)) := by
    have hw := hasQTypeM_weaken_prefix Γ hs0
    rw [rename_closed _ recFieldTyStep_closed,
      rename_closed _ (show scopedBelow 0 (indBoxStepTy polyNat (.univ 0)) = true from rfl)] at hw
    simpa [HasZeroType, zeroVec] using hw
  have hi := HasQTypeM.indBox (σ := .zero) (γ_s := zeroVec Γ.length) (zeroVec_length Γ.length)
    (HasQTypeM.univ 0) (by simpa [Mode.toGrade, Grade.mul, scaleVec_zero] using hs) hℓ
  simpa [recFieldTy, HasZeroType, Mode.toGrade, Grade.mul, scaleVec_zero, addVec_zeroVec, subst0, psubst] using hi

/-- Generic typing for `hetFieldWitness k` at ANY closed target type `A` convertible to `recFieldTy k`! -/
theorem hetFieldWitness_typed (k : Nat) {A : Term}
    (hA_cl : scopedBelow 0 A = true) (hA_wf : HasZeroType [] A (.univ 0))
    (hconv : Conv (recFieldTy (natLit k)) A) :
    HasQType [] [] (hetFieldWitness k) (SingleField (natLit k) A) := by
  let Γ₁ : Ctx := [natTy]
  let eqT : Term := .eqTy natTy (.var 0) (natLit k)
  let Γ₂ : Ctx := eqT :: Γ₁
  have hEq_wf : HasZeroType Γ₁ eqT (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.natTy_wf (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf) (HasQTypeM.natLit_typed k)
  have hA_Γ₂ : HasZeroType Γ₂ A (.univ 0) := by
    have hw := hasQTypeM_weaken_prefix Γ₂ hA_wf
    rw [rename_closed _ hA_cl] at hw
    simpa [HasZeroType, zeroVec, rename] using hw
  have hraw_Γ₂ : HasQType Γ₂ [.zero, .zero] hetRaw (.pi .omega natTy (recFieldTy (.var 0))) := by
    have hw := hasQTypeM_weaken_prefix Γ₂ hetRaw_typed
    rw [rename_closed _ hetRaw_closed] at hw
    have hpi_cl : scopedBelow 0 (.pi .omega natTy (recFieldTy (.var 0))) = true := rfl
    rw [rename_closed _ hpi_cl] at hw
    simpa [Γ₂, Γ₁, zeroVec] using hw
  have hv1 : HasQType Γ₂ [.zero, .one] (.var 1) natTy := by
    simpa [Γ₂, Γ₁, unitVec, zeroVec, Mode.toGrade, rename] using
      HasQTypeM.var (σ := .one) (Γ := Γ₂) (i := 1) (A₀ := natTy) rfl HasQTypeM.natTy_wf
  have happ : HasQType Γ₂ [.zero, .omega] (.app .omega hetRaw (.var 1)) (recFieldTy (.var 1)) := by
    have ha := HasQTypeM.app (σ := .one) hraw_Γ₂ hv1
    have hsub : subst0 (.var 1) (recFieldTy (.var 0)) = recFieldTy (.var 1) := by
      simp [recFieldTy, subst0, psubst, consSub, psubst_closed _ recFieldTyStep_closed]
    simpa [Mode.toGrade, Mode.ofGrade, Grade.mul, scaleVec, addVec, Grade.add, hsub] using ha
  have hM_wf : HasZeroType (natTy :: Γ₂) (recFieldTy (.var 0)) (.univ 0) :=
    recFieldTy_wf (HasZeroType.varAt rfl rfl HasQTypeM.natTy_wf)
  have hv0_eq : HasZeroType Γ₂ (.var 0) (.eqTy natTy (.var 1) (natLit k)) := by
    have hEq_wk : HasZeroType Γ₂ (rename (· + 1) eqT) (.univ 0) := by
      simpa [Γ₂, HasZeroType, zeroVec, rename] using hasQTypeM_weaken0 (W := eqT) hEq_wf
    have hv := HasZeroType.varAt (Γ := Γ₂) (i := 0) (A₀ := eqT) rfl rfl hEq_wk
    simpa [eqT, rename, rename_closed _ (natLit_closed k)] using hv
  have heq := HasQTypeM.eqElim (σ := .one) HasQTypeM.natTy_wf hM_wf
    (by
      have hsub : subst0 (.var 1) (recFieldTy (.var 0)) = recFieldTy (.var 1) := by
        simp [recFieldTy, subst0, psubst, consSub, psubst_closed _ recFieldTyStep_closed]
      rwa [hsub])
    (demote_to_zero hv1) (HasQTypeM.natLit_typed k) hv0_eq
  have heq' : HasQType Γ₂ [.zero, .omega]
      (.eqElim natTy (recFieldTy (.var 0)) (.app .omega hetRaw (.var 1)) (.var 1) (natLit k) (.var 0)) A := by
    have hsub : subst0 (natLit k) (recFieldTy (.var 0)) = recFieldTy (natLit k) := by
      simp [recFieldTy, subst0, psubst, consSub, psubst_closed _ recFieldTyStep_closed]
    rw [hsub] at heq
    exact HasQTypeM.conv heq hA_Γ₂ hconv
  have hlam2 := HasQTypeM.lam (q := .zero) hEq_wf hA_Γ₂
    (by simpa [Mode.toGrade, Grade.mul] using heq')
  have hlam1 := HasQTypeM.lam (q := .omega) HasQTypeM.natTy_wf
    (HasQTypeM.pi (σ := .zero) hEq_wf hA_Γ₂)
    (by simpa [Mode.toGrade, Grade.mul] using hlam2)
  simpa [hetFieldWitness, SingleField, rename_closed _ hA_cl,
    rename_closed _ (natLit_closed k)] using hlam1

/-- **Certified Typing of the 3-Field Heterogeneous Dependent Kopylov Record (`Rec012`)**:
Every branch passes `HasQTypeM.isectIntro` with **syntactic `erase w = erase p` by `rfl`**,
and field `2`'s dependent type `Eq Bool (self.0) true` checks directly via `Conv`! -/
theorem hetDepRecord_typed : HasQType [] [] hetDepRecord Rec012 := by
  have hw0 : HasQType [] [] (hetFieldWitness 0) Rec0 :=
    hetFieldWitness_typed 0 rfl HasQTypeM.boolTy_wf (conv_of_cdIter (j := 10) (k := 0) rfl)
  have hw1 : HasQType [] [] (hetFieldWitness 1) (SingleField (natLit 1) natTy) :=
    hetFieldWitness_typed 1 rfl HasQTypeM.natTy_wf (conv_of_cdIter (j := 10) (k := 0) rfl)
  have hEqTT_wf : HasZeroType [] (.eqTy boolTy trueB trueB) (.univ 0) :=
    HasQTypeM.eqTy HasQTypeM.boolTy_wf HasQTypeM.trueB_typed HasQTypeM.trueB_typed
  have hw2_raw : HasQType [] [] (hetFieldWitness 2) (SingleField (natLit 2) (.eqTy boolTy trueB trueB)) :=
    hetFieldWitness_typed 2 rfl hEqTT_wf (conv_of_cdIter (j := 10) (k := 0) rfl)
  have hR0_wf : HasZeroType [] Rec0 (.univ 0) :=
    SingleField_wf (HasQTypeM.natLit_typed 0) HasQTypeM.boolTy_wf
  have hR1_wf : HasZeroType [Rec0] (SingleField (natLit 1) natTy) (.univ 0) :=
    SingleField_wf (HasQTypeM.natLit_typed 1) HasQTypeM.natTy_wf
  have hrec01 : HasQType [] []
      (.isectIntro Rec0 (SingleField (natLit 1) natTy) (hetFieldWitness 0) (hetFieldWitness 1)) Rec01 := by
    refine HasQTypeM.isectIntro hR0_wf hR1_wf hw0 ?_ (hetFieldWitness_erase_eq 0 1)
    have hcl : scopedBelow 0 (SingleField (natLit 1) natTy) = true := rfl
    simpa [subst0, psubst_closed _ hcl] using hw1
  have hR01_wf : HasZeroType [] Rec01 (.univ 0) := HasQTypeM.isect (σ := .zero) hR0_wf hR1_wf
  let F2 : Term := SingleField (natLit 2) (.eqTy boolTy (selField (.isectBase (.var 0)) (natLit 0)) trueB)
  have hF2_wf : HasZeroType [Rec01] F2 (.univ 0) := by
    have hcl : scopedBelow 0 Rec01 = true := rfl
    have hR01_wk : HasZeroType [Rec01] Rec01 (.univ 0) := by
      have hw := hasQTypeM_weaken0 (W := Rec01) hR01_wf
      rw [rename_closed _ hcl] at hw
      simpa [HasZeroType, zeroVec, rename] using hw
    have hv0 : HasZeroType [Rec01] (.var 0) Rec01 :=
      HasZeroType.varAt (Γ := [Rec01]) (i := 0) (A₀ := Rec01) rfl (rename_closed _ hcl) hR01_wk
    have hsel : HasZeroType [Rec01] (selField (.isectBase (.var 0)) (natLit 0)) boolTy :=
      selField_natLit_typed 0 (HasQTypeM.isectBase hv0)
    exact SingleField_wf (HasQTypeM.natLit_typed 2)
      (HasQTypeM.eqTy HasQTypeM.boolTy_wf hsel HasQTypeM.trueB_typed)
  let rec01 := Term.isectIntro Rec0 (SingleField (natLit 1) natTy) (hetFieldWitness 0) (hetFieldWitness 1)
  have hsel0_conv : Conv (selField (.isectBase rec01) (natLit 0)) trueB := by
    have hb : Conv (.isectBase rec01) (hetFieldWitness 0) :=
      Conv.par (ParRed.isectBaseBeta (ParRed.refl _))
    have h1 : Conv (selField (.isectBase rec01) (natLit 0)) (selField (hetFieldWitness 0) (natLit 0)) :=
      Conv.map (fun h => ParRed.appCong (ParRed.appCong h (.refl _)) (.refl _)) hb
    exact h1.trans (conv_of_cdIter (j := 16) (k := 0) rfl)
  have hF2_sub_wf : HasZeroType [] (subst0 rec01 F2) (.univ 0) := by
    have hsel0_wf : HasZeroType [] (selField (.isectBase rec01) (natLit 0)) boolTy :=
      selField_natLit_typed 0 (HasQTypeM.isectBase (demote_to_zero hrec01))
    have hsub_eq : subst0 rec01 F2 = SingleField (natLit 2) (.eqTy boolTy (selField (.isectBase rec01) (natLit 0)) trueB) := by
      simp [F2, SingleField, selField, subst0, psubst, liftSub, consSub, rename,
        psubst_closed _ (show scopedBelow 0 (natLit 2) = true from rfl),
        psubst_closed _ (show scopedBelow 0 (natLit 0) = true from rfl),
        rename_closed _ (show scopedBelow 0 rec01 = true from rfl)]
    rw [hsub_eq]
    exact SingleField_wf (HasQTypeM.natLit_typed 2)
      (HasQTypeM.eqTy HasQTypeM.boolTy_wf hsel0_wf HasQTypeM.trueB_typed)
  have hF2_conv : Conv (SingleField (natLit 2) (.eqTy boolTy trueB trueB)) (subst0 rec01 F2) := by
    have hsub_eq : subst0 rec01 F2 = SingleField (natLit 2) (.eqTy boolTy (selField (.isectBase rec01) (natLit 0)) trueB) := by
      simp [F2, SingleField, selField, subst0, psubst, liftSub, consSub, rename,
        psubst_closed _ (show scopedBelow 0 (natLit 2) = true from rfl),
        psubst_closed _ (show scopedBelow 0 (natLit 0) = true from rfl),
        rename_closed _ (show scopedBelow 0 rec01 = true from rfl)]
    rw [hsub_eq]
    have hren : ∀ t, scopedBelow 0 t = true → rename (· + 2) t = t := fun t ht => rename_closed _ ht
    have hconv_eq : Conv (.eqTy boolTy trueB trueB) (.eqTy boolTy (selField (.isectBase rec01) (natLit 0)) trueB) :=
      Conv.map (fun h => ParRed.eqTy (.refl _) h (.refl _)) hsel0_conv.symm
    have hconv_ren : Conv (rename (· + 2) (.eqTy boolTy trueB trueB))
        (rename (· + 2) (.eqTy boolTy (selField (.isectBase rec01) (natLit 0)) trueB)) := by
      rw [hren _ rfl, hren _ (show scopedBelow 0 (.eqTy boolTy (selField (.isectBase rec01) (natLit 0)) trueB) = true from rfl)]
      exact hconv_eq
    exact Conv.map (fun h => ParRed.pi (.refl _) (ParRed.pi (.refl _) h)) hconv_ren
  have hw2 : HasQType [] [] (hetFieldWitness 2) (subst0 rec01 F2) :=
    HasQTypeM.conv hw2_raw hF2_sub_wf hF2_conv
  exact HasQTypeM.isectIntro hR01_wf hF2_wf hrec01 hw2 (hetFieldWitness_erase_eq 0 2)

/-- **Zero-Cost Erasure of `hetDepRecord`**:
All three intersection layers collapse at runtime to the single dispatcher `erase (hetFieldWitness 0)`. -/
theorem hetDepRecord_erase :
    erase hetDepRecord = erase (hetFieldWitness 0) := rfl

/-- **Live Operational β-Selection on All Three Heterogeneous Dependent Fields (`Steps`)**:
- Selecting field `0` via width-subtyped `.isectBase (.isectBase hetDepRecord)` steps to `trueB`!
- Selecting field `1` via `.isectFiber (.isectBase hetDepRecord)` steps to `natLit 7`!
- Selecting field `2` via `.isectFiber hetDepRecord` steps to `.refl trueB`! -/
theorem hetDepRecord_beta_selection :
    Steps (selField (.isectBase (.isectBase hetDepRecord)) (natLit 0)) trueB ∧
    Steps (selField (.isectFiber (.isectBase hetDepRecord)) (natLit 1)) (natLit 7) ∧
    Steps (selField (.isectFiber hetDepRecord) (natLit 2)) (.refl trueB) :=
  ⟨steps_of_runSteps (k := 120) rfl,
   steps_of_runSteps (k := 120) rfl,
   steps_of_runSteps (k := 120) rfl⟩

/-! ## 3. Diamond Inheritance / Coincident Labels (`{0 : Bool ; 0 : SelfTrueBool}`) -/

/-- Coincident-label diamond record `{ 0 = true : Bool ; 1 = 7 : Nat } ∩ { 0 = true : {b:Bool | b=true} }`.
Notice the diamond refinement of label `0` shares the exact same erasure as `hetFieldWitness 0` by `rfl`! -/
def DiamondCoincidentTy : Term :=
  RecConcat Rec01
    (SingleField (natLit 0) (.isect boolTy (.sigma .zero (.eqTy boolTy (.var 0) trueB) boolTy)))

def diamondField0Refined : Term :=
  let body := Term.eqElim natTy (recFieldTy (.var 0)) (.app .omega hetRaw (.var 1)) (.var 1) (natLit 0) (.var 0)
  let eqP := Term.eqTy boolTy body trueB
  -- Transport `refl trueB : Eq Bool (eqElim Nat recFieldTy (hetRaw 0) 0 0 (refl 0)) true` along `p : Eq Nat ℓ 0`
  -- using `eqElim` on `p_sym : Eq Nat 0 ℓ`!
  let pSym := Term.eqElim natTy (.eqTy natTy (.var 0) (.var 2)) (.refl (.var 1)) (.var 1) (natLit 0) (.var 0)
  let pfFn := Term.eqElim natTy
    (.pi .zero (.eqTy natTy (.var 0) (natLit 0))
      (.eqTy boolTy
        (.eqElim natTy (recFieldTy (.var 0)) (.app .omega hetRaw (.var 2)) (.var 2) (natLit 0) (.var 0))
        trueB))
    (.lam .zero (.eqTy natTy (natLit 0) (natLit 0))
      (.eqElim natTy (.eqTy boolTy (.eqElim natTy (recFieldTy (.var 0)) (.app .omega hetRaw (natLit 0)) (natLit 0) (natLit 0) (.var 1)) trueB)
        (.refl trueB) (natLit 0) (natLit 0) (.var 0)))
    (natLit 0) (.var 1) pSym
  .lam .omega natTy
    (.lam .zero (.eqTy natTy (.var 0) (natLit 0))
      (.isectIntro boolTy (.sigma .zero (.eqTy boolTy (.var 0) trueB) boolTy)
        body
        (.pair .zero eqP boolTy (.app .zero pfFn (.var 0)) body)))

/-- `diamondField0Refined` erases identically to `hetFieldWitness 0` by `rfl`! -/
theorem diamondField0Refined_erase :
    erase diamondField0Refined = erase (hetFieldWitness 0) := rfl

/-- Coincident-label diamond record `{ 0 = true : Bool ; 1 = 7 : Nat } ∩ { 0 = true : Bool }`
(classic Kopylov coincident-label diamond: two independent record types sharing field `0 : Bool`
intersected with zero runtime duplication and `rfl` erasure equality!). -/
def DiamondSharedLabelTy : Term :=
  RecConcat Rec01 (SingleField (natLit 0) boolTy)

def diamondRecord : Term :=
  let rec01 := Term.isectIntro Rec0 (SingleField (natLit 1) natTy) (hetFieldWitness 0) (hetFieldWitness 1)
  .isectIntro Rec01 (SingleField (natLit 0) boolTy) rec01 (hetFieldWitness 0)

/-- **Certified Diamond Inheritance / Coincident-Label Record Typing**:
Two parent record views sharing label `0 : Bool` coalesce via `.isect` into one diamond record
with zero runtime duplication and syntactic `rfl` erasure equality! -/
theorem diamondRecord_typed : HasQType [] [] diamondRecord DiamondSharedLabelTy := by
  have hw0 : HasQType [] [] (hetFieldWitness 0) Rec0 :=
    hetFieldWitness_typed 0 rfl HasQTypeM.boolTy_wf (conv_of_cdIter (j := 10) (k := 0) rfl)
  have hw1 : HasQType [] [] (hetFieldWitness 1) (SingleField (natLit 1) natTy) :=
    hetFieldWitness_typed 1 rfl HasQTypeM.natTy_wf (conv_of_cdIter (j := 10) (k := 0) rfl)
  have hR0_wf : HasZeroType [] Rec0 (.univ 0) :=
    SingleField_wf (HasQTypeM.natLit_typed 0) HasQTypeM.boolTy_wf
  have hR1_wf : HasZeroType [Rec0] (SingleField (natLit 1) natTy) (.univ 0) :=
    SingleField_wf (HasQTypeM.natLit_typed 1) HasQTypeM.natTy_wf
  have hrec01 : HasQType [] []
      (.isectIntro Rec0 (SingleField (natLit 1) natTy) (hetFieldWitness 0) (hetFieldWitness 1)) Rec01 := by
    refine HasQTypeM.isectIntro hR0_wf hR1_wf hw0 ?_ (hetFieldWitness_erase_eq 0 1)
    simpa [subst0, psubst_closed _ (show scopedBelow 0 (SingleField (natLit 1) natTy) = true from rfl)] using hw1
  have hR01_wf : HasZeroType [] Rec01 (.univ 0) := HasQTypeM.isect (σ := .zero) hR0_wf hR1_wf
  have hR0_wk : HasZeroType [Rec01] (SingleField (natLit 0) boolTy) (.univ 0) :=
    SingleField_wf (HasQTypeM.natLit_typed 0) HasQTypeM.boolTy_wf
  refine HasQTypeM.isectIntro hR01_wf hR0_wk hrec01 ?_ rfl
  simpa [Rec0, subst0, psubst_closed _ (show scopedBelow 0 (SingleField (natLit 0) boolTy) = true from rfl)] using hw0

/-! ## 4. Linear Function-Record Impossibility Theorem (`kopylov_pi_record_forces_omega`) -/

private theorem subGrade_nonzero {g₁ g₂ : Grade} (hle : Grade.SubGrade g₁ g₂) (h : g₁ ≠ .zero) : g₂ ≠ .zero := by
  cases hle with
  | zero_refl => exact (h rfl).elim
  | one_refl => decide
  | zero_omega => decide
  | one_omega => decide
  | omega_refl => decide

private theorem addVec_head_nonzero {g₁ g : Grade} {γ₁ γ₂ γ : Usage}
    (h : g :: γ = addVec (g₁ :: γ₁) γ₂) (hg₁ : g₁ ≠ .zero) : g ≠ .zero := by
  cases γ₂ with
  | nil =>
      simp [addVec] at h
      exact h.1 ▸ hg₁
  | cons g₂ γ₂' =>
      simp [addVec] at h
      rcases h with ⟨rfl, _⟩
      cases g₁ with
      | zero => exact (hg₁ rfl).elim
      | one => cases g₂ <;> decide
      | omega => cases g₂ <;> decide

/-- Helper: if a `Mode.one` typing derivation uses `.var 0` in head position, slot 0 of the usage vector
cannot be `.zero`! -/
private theorem var0_usage_nonzero {Γ : Ctx} {g : Grade} {γ : Usage} {T : Term}
    (h : HasQType Γ (g :: γ) (.var 0) T) : g ≠ .zero := by
  unfold HasQType at h
  generalize hσ : Mode.one = σ at h
  generalize ht : Term.var 0 = t at h
  generalize hγ : g :: γ = γ' at h
  induction h generalizing g γ with
  | @var _ Γ' _ _ _ hlk hA_eq hwf =>
      cases ht
      cases hσ
      cases Γ' with
      | nil => simp [lookupCtx] at hlk
      | cons A Δ =>
          simp [unitVec, Mode.toGrade] at hγ
          rcases hγ with ⟨rfl, _⟩
          decide
  | conv _ _ _ ih => exact ih hσ ht hγ
  | cumul _ ih => exact ih hσ ht hγ
  | subUsage _ hsub ih =>
      subst hγ
      cases hsub with
      | cons hle _ =>
          have hne := ih hσ ht rfl
          exact subGrade_nonzero hle hne
  | _ => cases ht

/-- Helper: any `Mode.one` application `.app q (.var 0) a` requires slot 0 of the context usage
to be non-zero (`≠ .zero`). -/
private theorem app_var0_usage_nonzero {Γ : Ctx} {g : Grade} {γ : Usage} {q : Grade} {a T : Term}
    (h : HasQType Γ (g :: γ) (.app q (.var 0) a) T) : g ≠ .zero := by
  unfold HasQType at h
  generalize hσ : Mode.one = σ at h
  generalize ht : Term.app q (.var 0) a = t at h
  generalize hγ : g :: γ = γ' at h
  induction h generalizing g γ with
  | @app _ _ γ₁ γ₂ _ _ _ _ _ hf ha =>
      cases ht
      cases hσ
      cases γ₁ with
      | nil =>
          have hlen1 := hasQTypeM_length hf
          have hlen2 := hasQTypeM_length ha
          rw [← hlen1] at hlen2
          cases γ₂ <;> simp [scaleVec, addVec] at hlen2 hγ
      | cons g₁ γ₁' =>
          exact addVec_head_nonzero hγ (var0_usage_nonzero hf)
  | conv _ _ _ ih => exact ih hσ ht hγ
  | cumul _ ih => exact ih hσ ht hγ
  | subUsage _ hsub ih =>
      subst hγ
      cases hsub with
      | cons hle _ =>
          have hne := ih hσ ht rfl
          exact subGrade_nonzero hle hne
  | _ => cases ht

/-- Helper: any `Mode.one` field selection `selField (.var 0) ℓ` requires slot 0 of the context usage
to be non-zero (`≠ .zero`). -/
private theorem selField_var0_usage_nonzero {Γ : Ctx} {g : Grade} {γ : Usage} {ℓ T : Term}
    (h : HasQType Γ (g :: γ) (selField (.var 0) ℓ) T) : g ≠ .zero := by
  unfold HasQType at h
  generalize hσ : Mode.one = σ at h
  generalize ht : selField (.var 0) ℓ = t at h
  generalize hγ : g :: γ = γ' at h
  induction h generalizing g γ with
  | @app _ _ γ₁ γ₂ _ _ _ _ _ hf ha =>
      unfold selField at ht
      cases ht
      cases hσ
      cases γ₁ with
      | nil =>
          have hlen1 := hasQTypeM_length hf
          have hlen2 := hasQTypeM_length ha
          rw [← hlen1] at hlen2
          cases γ₂ <;> simp [scaleVec, addVec] at hlen2 hγ
      | cons g₁ γ₁' =>
          exact addVec_head_nonzero hγ (app_var0_usage_nonzero hf)
  | conv _ _ _ ih => exact ih hσ ht hγ
  | cumul _ ih => exact ih hσ ht hγ
  | subUsage _ hsub ih =>
      subst hγ
      cases hsub with
      | cons hle _ =>
          have hne := ih hσ ht rfl
          exact subGrade_nonzero hle hne
  | _ => unfold selField at ht; cases ht

/-- A consumer that linearly projects two fields `ℓ₁` and `ℓ₂` from a Kopylov function-record `r = .var 0`
into a multiplicative linear pair `(selField r ℓ₁, selField r ℓ₂)`. -/
def twoFieldConsumer (A₁ A₂ ℓ₁ ℓ₂ : Term) : Term :=
  .pair .one A₁ A₂ (selField (.var 0) ℓ₁) (selField (.var 0) ℓ₂)

/-- **Linear Function-Record Impossibility Theorem (Usage Form)**:
In QTT (`Mode.one`), projecting ANY two runtime fields `selField (.var 0) ℓ₁` and `selField (.var 0) ℓ₂`
from a function-encoded Kopylov record `r : R` into a linear pair `.pair .one` **forces `r`'s grade
in the context to be `.omega`** (`g = .omega`, never `.one` or `.zero`)!

This holds for **every** record type `R`, **every** pair of field types `A₁, A₂`, **every** pair of
labels `ℓ₁, ℓ₂`, and **every** target type `T`! -/
theorem kopylov_pi_record_forces_omega {R A₁ A₂ ℓ₁ ℓ₂ T : Term} {Δ : Ctx} {g : Grade} {γ : Usage}
    (h : HasQType (R :: Δ) (g :: γ) (twoFieldConsumer A₁ A₂ ℓ₁ ℓ₂) T) :
    g = .omega := by
  unfold HasQType at h
  generalize hσ : Mode.one = σ at h
  generalize hΓ : R :: Δ = Γ at h
  generalize ht : twoFieldConsumer A₁ A₂ ℓ₁ ℓ₂ = t at h
  generalize hγ : g :: γ = γ' at h
  induction h generalizing g γ with
  | @pair _ _ γ₁ γ₂ _ _ _ _ _ _ _ hA hB ha hb =>
      unfold twoFieldConsumer at ht
      cases ht
      cases hσ
      subst hΓ
      cases γ₁ with
      | nil =>
          have hlen1 := hasQTypeM_length ha
          exact Nat.noConfusion hlen1
      | cons g₁ γ₁' =>
          cases γ₂ with
          | nil =>
              have hlen2 := hasQTypeM_length hb
              exact Nat.noConfusion hlen2
          | cons g₂ γ₂' =>
              simp [Mode.toGrade, Grade.one_mul, scaleVec, addVec] at hγ
              rcases hγ with ⟨rfl, _⟩
              have hg₁ : g₁ ≠ .zero := selField_var0_usage_nonzero (by simpa [Mode.ofGrade] using ha)
              have hg₂ : g₂ ≠ .zero := selField_var0_usage_nonzero hb
              cases g₁ with
              | zero => exact (hg₁ rfl).elim
              | one =>
                  cases g₂ with
                  | zero => exact (hg₂ rfl).elim
                  | one => rfl
                  | omega => rfl
              | omega =>
                  cases g₂ with
                  | zero => exact (hg₂ rfl).elim
                  | one => rfl
                  | omega => rfl
  | conv _ _ _ ih => exact ih hσ hΓ ht hγ
  | cumul _ ih => exact ih hσ hΓ ht hγ
  | subUsage _ hsub ih =>
      subst hγ
      cases hsub with
      | cons hle _ =>
          have hω := ih hσ hΓ ht rfl
          subst hω
          cases hle
          rfl
  | _ => unfold twoFieldConsumer at ht; cases ht

/-- **Linear Function-Record Impossibility Theorem (Closed-Lambda Form)**:
No closed linear function `λ (r :^1 R). (selField r ℓ₁, selField r ℓ₂)` is well-typed in `λ_GDS`
for ANY record type `R`, ANY field types `A₁, A₂`, ANY labels `ℓ₁, ℓ₂`, and ANY return type `T`!
Consequently, linear (`1`-graded) resources CANNOT be packed into a Kopylov `Π`-record and both
projected linearly—they require multiplicative `Σ^1` (with additive `Refined` for zero-cost invariants). -/
theorem kopylov_pi_record_no_linear_projection_pair (R A₁ A₂ ℓ₁ ℓ₂ T : Term) :
    ¬ HasQType [] [] (.lam .one R (twoFieldConsumer A₁ A₂ ℓ₁ ℓ₂)) T := by
  intro h
  unfold HasQType at h
  generalize hσ : Mode.one = σ at h
  generalize ht : Term.lam .one R (twoFieldConsumer A₁ A₂ ℓ₁ ℓ₂) = t at h
  generalize hΓ : ([] : Ctx) = Γ at h
  generalize hγ : ([] : Usage) = γ at h
  induction h with
  | lam hA hB hbody =>
      cases ht; cases hσ; cases hΓ; cases hγ
      have hω : Mode.one.toGrade.mul .one = .omega := kopylov_pi_record_forces_omega hbody
      simp [Mode.toGrade] at hω
  | conv _ _ _ ih => exact ih hσ ht hΓ hγ
  | cumul _ ih => exact ih hσ ht hΓ hγ
  | subUsage _ hsub ih =>
      subst hγ
      cases hsub
      exact ih hσ ht hΓ rfl
  | _ => cases ht

end DisplayedSelf.Mixin.KopylovRecord
