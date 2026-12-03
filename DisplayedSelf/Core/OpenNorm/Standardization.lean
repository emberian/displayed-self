/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.Checker

/-!
# Head normalization by weak-head reduction

If a term parallel-reduces to a term with a canonical constructor at its root, then the
deterministic weak-head strategy (`PureStep`) reaches a canonical constructor at its root.
The proof generalizes over simultaneous substitutions whose components satisfy the same
property (`HP`), which avoids a separate standardization theorem.
-/

namespace DisplayedSelf.Core.Standardization

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core

/-- Weak-head reduction without reduction inside `ret`: the deterministic fragment of `PureStep`
that agrees with the evaluator `pureStepOpt`. -/
inductive QS : Term → Term → Prop where
  | appFun {q : Grade} {f f' a : Term} :
      QS f f' → QS (.app q f a) (.app q f' a)
  | appBeta {q : Grade} {A body a : Term} :
      QS (.app q (.lam q A body) a) (subst0 a body)
  | letPairScrut {q r : Grade} {C s s' body : Term} :
      QS s s' → QS (.letPair q r C s body) (.letPair q r C s' body)
  | letPairBeta {q r : Grade} {C A B a b body : Term} :
      QS (.letPair q r C (.pair q A B a b) body) (subst2 a b body)
  | eqElimScrut {A C r x y p p' : Term} :
      QS p p' → QS (.eqElim A C r x y p) (.eqElim A C r x y p')
  | eqElimBeta {A C r x y z : Term} :
      QS (.eqElim A C r x y (.refl z)) r
  | absurdScrut {A e e' : Term} :
      QS e e' → QS (.absurd A e) (.absurd A e')
  | unitElimScrut {C u u' body : Term} :
      QS u u' → QS (.unitElim C u body) (.unitElim C u' body)
  | unitElimBeta {C body : Term} :
      QS (.unitElim C .star body) body
  | caseSumScrut {r : Grade} {C A B s s' l b : Term} :
      QS s s' → QS (.caseSum r C A B s l b) (.caseSum r C A B s' l b)
  | caseSumInl {r : Grade} {C A B A₀ B₀ a l b : Term} :
      QS (.caseSum r C A B (.inl A₀ B₀ a) l b) (subst0 a l)
  | caseSumInr {r : Grade} {C A B A₀ B₀ a l b : Term} :
      QS (.caseSum r C A B (.inr A₀ B₀ a) l b) (subst0 a b)
  | indBoxScrut {P : PPolyDesc} {Pa M step s s' : Term} :
      QS s s' → QS (.indBox P Pa M step s) (.indBox P Pa M step s')
  | indBoxBeta {P : PPolyDesc} {Pa Pb M step v : Term} :
      QS (.indBox P Pa M step (.roll P Pb v))
        (.app .one (.app .zero step v)
          (liftAllPoly P Pa (.box P Pa) M
            (.lam .one (.box P Pa)
              (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M)
                (rename (· + 1) step) (.var 0))) v))
  | outNuScrut {P : PPolyDesc} {Pa t t' : Term} :
      QS t t' → QS (.outNu P Pa t) (.outNu P Pa t')
  | outNuBeta {P : PPolyDesc} {Pa Pb S coalg seed : Term} :
      QS (.outNu P Pa (.unfoldNu P Pb S coalg seed))
        (mapPoly P Pa S (.nuBox P Pa)
          (.lam .one S
            (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) coalg) (.var 0)))
          (.app .one coalg seed))
  | indIBoxScrut {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s s' : Term} :
      QS s s' → QS (.indIBox I D Pa M step idx s) (.indIBox I D Pa M step idx s')
  | indIBoxBeta {I : PPolyDesc} {D : IPolyDesc} {Pa Pb M step idx idx' v : Term} :
      QS (.indIBox I D Pa M step idx (.iroll I D Pb idx' v))
        (.app .one (.app .zero (.app .zero step idx') v)
          (liftAllIPoly I D D Pa [idx'] M
            (.lam .zero (.box I .unitTy)
              (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
                (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
                  (rename (· + 2) step) (.var 1) (.var 0)))) v))
  | isectBaseCong {m m' : Term} :
      QS m m' → QS (.isectBase m) (.isectBase m')
  | isectBaseBeta {A B w p : Term} :
      QS (.isectBase (.isectIntro A B w p)) w
  | isectFiberCong {m m' : Term} :
      QS m m' → QS (.isectFiber m) (.isectFiber m')
  | isectFiberBeta {A B w p : Term} :
      QS (.isectFiber (.isectIntro A B w p)) p
  | bindLeft {q : Grade} {m m' k : Term} :
      QS m m' → QS (.bindComp q m k) (.bindComp q m' k)
  | bindRet {q : Grade} {v k : Term} :
      QS (.bindComp q (.ret v) k) (subst0 v k)


/-- Substitution transports an evaluation step, including evaluation in an open eliminator. -/
theorem QS.psubst {t u : Term} (h : QS t u) (θ : Nat → Term) :
    QS (Core.psubst θ t) (Core.psubst θ u) := by
  induction h <;>
    simp only [Core.psubst, psubst_subst0_comm, psubst_subst2_comm,
      psubst_liftAllPoly, psubst_mapPoly, psubst_liftAllIPoly, List.map_cons, List.map_nil,
      psubst_lift1_shift, psubst_lift2_shift]
  case indBoxBeta P Pa Pb M step v =>
    rw [show Core.psubst (liftSub (liftSub θ)) (rename (liftRen (· + 1)) M) = _ from liftSubN_lift_add 1 θ M]
    exact .indBoxBeta
  case outNuBeta P Pa Pb S coalg seed =>
    exact .outNuBeta
  case indIBoxBeta I D Pa Pb M step idx idx' v =>
    have hM : Core.psubst (liftSub (liftSub (liftSub (liftSub θ)))) (rename (liftRen (liftRen (· + 2))) M) =
        rename (liftRen (liftRen (· + 2))) (Core.psubst (liftSub (liftSub θ)) M) := by
      have := liftSubN_lift2_add 2 θ M; simpa [liftSubN] using this
    have hv1 : liftSub (liftSub θ) 1 = .var 1 := rfl
    rw [hM, hv1]
    exact .indIBoxBeta
  all_goals solve | constructor | constructor <;> assumption


/-- Reflexive-transitive closure of `QS`. -/
inductive QSteps : Term → Term → Prop where
  | refl (t : Term) : QSteps t t
  | step {t₁ t₂ t₃ : Term} : QS t₁ t₂ → QSteps t₂ t₃ → QSteps t₁ t₃

theorem QSteps.single {a b : Term} (h : QS a b) : QSteps a b := QSteps.step h (QSteps.refl _)

theorem QSteps.trans {a b c : Term} (h₁ : QSteps a b) (h₂ : QSteps b c) : QSteps a c := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact QSteps.step hs (ih h₂)

theorem qsteps_lift {F : Term → Term} (hF : ∀ {a b}, QS a b → QS (F a) (F b))
    {a b : Term} (h : QSteps a b) : QSteps (F a) (F b) := by
  induction h with
  | refl _ => exact QSteps.refl _
  | step hs _ ih => exact QSteps.step (hF hs) ih

theorem QSteps.appFun {q : Grade} {f f' a : Term} (h : QSteps f f') :
    QSteps (.app q f a) (.app q f' a) :=
  qsteps_lift (F := fun t => .app q t a) (fun h => QS.appFun h) h

theorem QSteps.letPairScrut {q r : Grade} {C s s' body : Term} (h : QSteps s s') :
    QSteps (.letPair q r C s body) (.letPair q r C s' body) :=
  qsteps_lift (F := fun t => .letPair q r C t body) (fun h => QS.letPairScrut h) h

theorem QSteps.unitElimScrut {C u u' body : Term} (h : QSteps u u') :
    QSteps (.unitElim C u body) (.unitElim C u' body) :=
  qsteps_lift (F := fun t => .unitElim C t body) (fun h => QS.unitElimScrut h) h

theorem QSteps.caseSumScrut {r : Grade} {C A B s s' l b : Term} (h : QSteps s s') :
    QSteps (.caseSum r C A B s l b) (.caseSum r C A B s' l b) :=
  qsteps_lift (F := fun t => .caseSum r C A B t l b) (fun h => QS.caseSumScrut h) h

theorem QSteps.indBoxScrut {P : PPolyDesc} {Pa M step s s' : Term} (h : QSteps s s') :
    QSteps (.indBox P Pa M step s) (.indBox P Pa M step s') :=
  qsteps_lift (F := fun t => .indBox P Pa M step t) (fun h => QS.indBoxScrut h) h

theorem QSteps.outNuScrut {P : PPolyDesc} {Pa t t' : Term} (h : QSteps t t') :
    QSteps (.outNu P Pa t) (.outNu P Pa t') :=
  qsteps_lift (F := fun x => .outNu P Pa x) (fun h => QS.outNuScrut h) h

theorem QSteps.indIBoxScrut {I : PPolyDesc} {D : IPolyDesc} {Pa M step idx s s' : Term}
    (h : QSteps s s') : QSteps (.indIBox I D Pa M step idx s) (.indIBox I D Pa M step idx s') :=
  qsteps_lift (F := fun t => .indIBox I D Pa M step idx t) (fun h => QS.indIBoxScrut h) h

theorem QSteps.isectBaseCong {m m' : Term} (h : QSteps m m') :
    QSteps (.isectBase m) (.isectBase m') :=
  qsteps_lift (F := fun t => .isectBase t) (fun h => QS.isectBaseCong h) h

theorem QSteps.isectFiberCong {m m' : Term} (h : QSteps m m') :
    QSteps (.isectFiber m) (.isectFiber m') :=
  qsteps_lift (F := fun t => .isectFiber t) (fun h => QS.isectFiberCong h) h

theorem QSteps.bindLeft {q : Grade} {m m' k : Term} (h : QSteps m m') :
    QSteps (.bindComp q m k) (.bindComp q m' k) :=
  qsteps_lift (F := fun t => .bindComp q t k) (fun h => QS.bindLeft h) h

/-- Terms whose root is a constructor (an introduction form or a type former). -/
def isVal : Term → Bool
  | .univ _ | .pi .. | .lam .. | .sigma .. | .pair .. | .eqTy .. | .refl _ | .empty | .unitTy
  | .star | .sumTy .. | .inl .. | .inr .. | .box .. | .roll .. | .nuBox .. | .unfoldNu ..
  | .ibox .. | .iroll .. | .isect .. | .isectIntro .. | .comp _ | .ret _ => true
  | _ => false

/-- Head steps from `f` are matched by head steps from `f'`'s ancestor `f`. -/
def SimP (f f' : Term) : Prop :=
  ∀ u', QS f' u' → ∃ u, QSteps f u ∧ ParRed u u'

/-- A constructor-rooted reduct is reached by a constructor-rooted weak-head reduct. -/
def BaseP (f f' : Term) : Prop :=
  isVal f' = true → ∃ s, QSteps f s ∧ isVal s = true ∧ ParRed s f'

/-- Parallel reduction compatible with weak-head reduction. -/
def HP (f f' : Term) : Prop := ParRed f f' ∧ SimP f f' ∧ BaseP f f'

theorem qs_val {t u : Term} (h : QS t u) (hv : isVal t = true) : False := by
  cases h <;> simp [isVal] at hv

theorem valCase {ψ ψ' : Term} (hp : ParRed ψ ψ') (hv : isVal ψ = true) (hv' : isVal ψ' = true) :
    SimP ψ ψ' ∧ BaseP ψ ψ' :=
  ⟨fun _ h => (qs_val h hv').elim, fun _ => ⟨ψ, QSteps.refl _, hv, hp⟩⟩

theorem sb_prefix {ψ ψ1 ψ' : Term} (hst : QS ψ ψ1) (h : SimP ψ1 ψ' ∧ BaseP ψ1 ψ') :
    SimP ψ ψ' ∧ BaseP ψ ψ' :=
  ⟨fun u' hu => by
      obtain ⟨u, hu1, hp⟩ := h.1 u' hu
      exact ⟨u, QSteps.step hst hu1, hp⟩,
    fun hv => by
      obtain ⟨s, hs, hsv, hp⟩ := h.2 hv
      exact ⟨s, QSteps.step hst hs, hsv, hp⟩⟩

theorem sb_prefixes {ψ ψ1 ψ' : Term} (hst : QSteps ψ ψ1) (h : SimP ψ1 ψ' ∧ BaseP ψ1 ψ') :
    SimP ψ ψ' ∧ BaseP ψ ψ' := by
  induction hst with
  | refl _ => exact h
  | step hs _ ih => exact sb_prefix hs (ih h)

/-! ### Inversions of parallel reduction at constructor roots -/

theorem parRed_lam_inv {s : Term} {q : Grade} {A' b' : Term} (hp : ParRed s (.lam q A' b'))
    (hv : isVal s = true) : ∃ A b, s = .lam q A b ∧ ParRed A A' ∧ ParRed b b' := by
  generalize ht : Term.lam q A' b' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, rfl, ‹_›, ‹_›⟩)

theorem parRed_pair_inv {s : Term} {q : Grade} {A' B' a' b' : Term}
    (hp : ParRed s (.pair q A' B' a' b')) (hv : isVal s = true) :
    ∃ A B a b, s = .pair q A B a b ∧ ParRed a a' ∧ ParRed b b' := by
  generalize ht : Term.pair q A' B' a' b' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, _, _, rfl, ‹_›, ‹_›⟩)

theorem parRed_refl_inv {s : Term} {z' : Term} (hp : ParRed s (.refl z')) (hv : isVal s = true) :
    ∃ z, s = .refl z := by
  generalize ht : Term.refl z' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, rfl⟩)

theorem parRed_star_inv {s : Term} (hp : ParRed s .star) (hv : isVal s = true) : s = .star := by
  generalize ht : Term.star = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> rfl)

theorem parRed_inl_inv {s : Term} {A' B' a' : Term} (hp : ParRed s (.inl A' B' a'))
    (hv : isVal s = true) : ∃ A B a, s = .inl A B a ∧ ParRed a a' := by
  generalize ht : Term.inl A' B' a' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, _, rfl, ‹_›⟩)

theorem parRed_inr_inv {s : Term} {A' B' a' : Term} (hp : ParRed s (.inr A' B' a'))
    (hv : isVal s = true) : ∃ A B a, s = .inr A B a ∧ ParRed a a' := by
  generalize ht : Term.inr A' B' a' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, _, rfl, ‹_›⟩)

theorem parRed_roll_inv {s : Term} {P : PPolyDesc} {Pa' v' : Term} (hp : ParRed s (.roll P Pa' v'))
    (hv : isVal s = true) : ∃ Pb v, s = .roll P Pb v ∧ ParRed v v' := by
  generalize ht : Term.roll P Pa' v' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, rfl, ‹_›⟩)

theorem parRed_unfoldNu_inv {s : Term} {P : PPolyDesc} {Pa' S' c' sd' : Term}
    (hp : ParRed s (.unfoldNu P Pa' S' c' sd')) (hv : isVal s = true) :
    ∃ Pb S c sd, s = .unfoldNu P Pb S c sd ∧ ParRed S S' ∧ ParRed c c' ∧ ParRed sd sd' := by
  generalize ht : Term.unfoldNu P Pa' S' c' sd' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, _, _, rfl, ‹_›, ‹_›, ‹_›⟩)

theorem parRed_iroll_inv {s : Term} {I : PPolyDesc} {D : IPolyDesc} {Pa' i' v' : Term}
    (hp : ParRed s (.iroll I D Pa' i' v')) (hv : isVal s = true) :
    ∃ Pb i v, s = .iroll I D Pb i v ∧ ParRed i i' ∧ ParRed v v' := by
  generalize ht : Term.iroll I D Pa' i' v' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, _, rfl, ‹_›, ‹_›⟩)

theorem parRed_isectIntro_inv {s : Term} {A' B' w' p' : Term}
    (hp : ParRed s (.isectIntro A' B' w' p')) (hv : isVal s = true) :
    ∃ A B w p, s = .isectIntro A B w p ∧ ParRed w w' ∧ ParRed p p' := by
  generalize ht : Term.isectIntro A' B' w' p' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, _, _, _, rfl, ‹_›, ‹_›⟩)

theorem parRed_ret_inv {s : Term} {e' : Term} (hp : ParRed s (.ret e')) (hv : isVal s = true) :
    ∃ e, s = .ret e ∧ ParRed e e' := by
  generalize ht : Term.ret e' = t' at hp
  cases hp <;> first | (exfalso; simp [isVal] at hv; done) | (cases ht <;> exact ⟨_, rfl, ‹_›⟩)

/-! ### Contractums of the primitive-recursion redexes -/

abbrev indBoxY (P : PPolyDesc) (Pa M step v : Term) : Term :=
  liftAllPoly P Pa (.box P Pa) M
    (.lam .one (.box P Pa)
      (.indBox P (rename (· + 1) Pa) (rename (liftRen (· + 1)) M) (rename (· + 1) step) (.var 0))) v

abbrev indBoxRhs (P : PPolyDesc) (Pa M step v : Term) : Term :=
  .app .one (.app .zero step v) (indBoxY P Pa M step v)

abbrev outNuRhs (P : PPolyDesc) (Pa S c sd : Term) : Term :=
  mapPoly P Pa S (.nuBox P Pa)
    (.lam .one S (.unfoldNu P (rename (· + 1) Pa) (rename (· + 1) S) (rename (· + 1) c) (.var 0)))
    (.app .one c sd)

abbrev indIBoxY (I : PPolyDesc) (D : IPolyDesc) (Pa M step idx' v : Term) : Term :=
  liftAllIPoly I D D Pa [idx'] M
    (.lam .zero (.box I .unitTy)
      (.lam .one (.ibox I D (rename (· + 1) Pa) (.var 0))
        (.indIBox I D (rename (· + 2) Pa) (rename (liftRen (liftRen (· + 2))) M)
          (rename (· + 2) step) (.var 1) (.var 0)))) v

abbrev indIBoxRhs (I : PPolyDesc) (D : IPolyDesc) (Pa M step idx' v : Term) : Term :=
  .app .one (.app .zero (.app .zero step idx') v) (indIBoxY I D Pa M step idx' v)

theorem indBoxY_par (P : PPolyDesc) {Pa Pa' M M' step step' v v' : Term}
    (hPa : ParRed Pa Pa') (hM : ParRed M M') (hst : ParRed step step') (hv : ParRed v v') :
    ParRed (indBoxY P Pa M step v) (indBoxY P Pa' M' step' v') :=
  ParRed.liftAllPoly P hPa (ParRed.box hPa) hM
    (ParRed.lam (ParRed.box hPa)
      (ParRed.indBoxCong (ParRed.rename _ hPa) (ParRed.rename _ hM) (ParRed.rename _ hst)
        (ParRed.var 0))) hv

theorem indBoxRhs_par (P : PPolyDesc) {Pa Pa' M M' step step' v v' : Term}
    (hPa : ParRed Pa Pa') (hM : ParRed M M') (hst : ParRed step step') (hv : ParRed v v') :
    ParRed (indBoxRhs P Pa M step v) (indBoxRhs P Pa' M' step' v') :=
  ParRed.appCong (ParRed.appCong hst hv) (indBoxY_par P hPa hM hst hv)

theorem outNuRhs_par (P : PPolyDesc) {Pa Pa' S S' c c' sd sd' : Term}
    (hPa : ParRed Pa Pa') (hS : ParRed S S') (hc : ParRed c c') (hsd : ParRed sd sd') :
    ParRed (outNuRhs P Pa S c sd) (outNuRhs P Pa' S' c' sd') :=
  ParRed.mapPoly P hPa hS (ParRed.nuBox hPa)
    (ParRed.lam hS
      (ParRed.unfoldNu (ParRed.rename _ hPa) (ParRed.rename _ hS) (ParRed.rename _ hc)
        (ParRed.var 0)))
    (ParRed.appCong hc hsd)

theorem indIBoxY_par (I : PPolyDesc) (D : IPolyDesc) {Pa Pa' M M' step step' i i' v v' : Term}
    (hPa : ParRed Pa Pa') (hM : ParRed M M') (hst : ParRed step step') (hi : ParRed i i')
    (hv : ParRed v v') : ParRed (indIBoxY I D Pa M step i v) (indIBoxY I D Pa' M' step' i' v') :=
  ParRed.liftAllIPoly I D D hPa (ParRedEnv.cons hi ParRedEnv.nil) hM
    (ParRed.lam (ParRed.refl _)
      (ParRed.lam (ParRed.ibox (ParRed.rename _ hPa) (ParRed.var 0))
        (ParRed.indIBoxCong (ParRed.rename _ hPa) (ParRed.rename _ hM) (ParRed.rename _ hst)
          (ParRed.var 1) (ParRed.var 0)))) hv

theorem indIBoxRhs_par (I : PPolyDesc) (D : IPolyDesc) {Pa Pa' M M' step step' i i' v v' : Term}
    (hPa : ParRed Pa Pa') (hM : ParRed M M') (hst : ParRed step step') (hi : ParRed i i')
    (hv : ParRed v v') :
    ParRed (indIBoxRhs I D Pa M step i v) (indIBoxRhs I D Pa' M' step' i' v') :=
  ParRed.appCong (ParRed.appCong (ParRed.appCong hst hi) hv) (indIBoxY_par I D hPa hM hst hi hv)

/-! ### Head-step simulation for each eliminator -/

theorem appSim {q : Grade} {f f' a a' : Term} (hS : SimP f f') (hB : BaseP f f')
    (ha : ParRed a a') : SimP (.app q f a) (.app q f' a') := by
  intro u' h
  cases h with
  | appFun hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.app q u a, QSteps.appFun hu, ParRed.appCong hp ha⟩
  | appBeta =>
    obtain ⟨s, hs, hv, hps⟩ := hB rfl
    obtain ⟨A1, b1, rfl, -, hb⟩ := parRed_lam_inv hps hv
    exact ⟨subst0 a b1, QSteps.trans (QSteps.appFun hs) (QSteps.single QS.appBeta),
      ParRed.subst0 ha hb⟩

theorem letPairSim {q r : Grade} {C C' s s' body body' : Term} (hS : SimP s s') (hB : BaseP s s')
    (hC : ParRed C C') (hbody : ParRed body body') :
    SimP (.letPair q r C s body) (.letPair q r C' s' body') := by
  intro u' h
  cases h with
  | letPairScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.letPair q r C u body, QSteps.letPairScrut hu, ParRed.letPairCong hC hp hbody⟩
  | letPairBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨A1, B1, a1, b1, rfl, ha, hb⟩ := parRed_pair_inv hps hv
    exact ⟨subst2 a1 b1 body,
      QSteps.trans (QSteps.letPairScrut hs) (QSteps.single QS.letPairBeta),
      ParRed.subst2 ha hb hbody⟩

theorem eqElimSim {A A' C C' r r' x x' y y' p p' : Term} (hS : SimP p p') (hB : BaseP p p')
    (hA : ParRed A A') (hC : ParRed C C') (hr : ParRed r r') (hx : ParRed x x')
    (hy : ParRed y y') :
    SimP (.eqElim A C r x y p) (.eqElim A' C' r' x' y' p') := by
  intro u' h
  cases h with
  | eqElimScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.eqElim A C r x y u, qsteps_lift (F := fun t => .eqElim A C r x y t)
      (fun h => QS.eqElimScrut h) hu, ParRed.eqElimCong hA hC hr hx hy hp⟩
  | eqElimBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨z1, rfl⟩ := parRed_refl_inv hps hv
    exact ⟨r, QSteps.trans
      (qsteps_lift (F := fun t => .eqElim A C r x y t) (fun h => QS.eqElimScrut h) hs)
      (QSteps.single QS.eqElimBeta), hr⟩

theorem absurdSim {A A' e e' : Term} (hS : SimP e e') (hA : ParRed A A') :
    SimP (.absurd A e) (.absurd A' e') := by
  intro u' h
  cases h with
  | absurdScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.absurd A u, qsteps_lift (F := fun t => .absurd A t)
      (fun h => QS.absurdScrut h) hu, ParRed.absurdCong hA hp⟩

theorem unitElimSim {C C' u u' body body' : Term} (hS : SimP u u') (hB : BaseP u u')
    (hC : ParRed C C') (hbody : ParRed body body') :
    SimP (.unitElim C u body) (.unitElim C' u' body') := by
  intro w h
  cases h with
  | unitElimScrut hs =>
    obtain ⟨v, hv, hp⟩ := hS _ hs
    exact ⟨.unitElim C v body, QSteps.unitElimScrut hv, ParRed.unitElimCong hC hp hbody⟩
  | unitElimBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    have := parRed_star_inv hps hv
    subst this
    exact ⟨body, QSteps.trans (QSteps.unitElimScrut hs)
      (QSteps.single QS.unitElimBeta), hbody⟩

theorem caseSumSim {r : Grade} {C C' A A' B B' s s' l l' b b' : Term} (hS : SimP s s')
    (hB : BaseP s s') (hC : ParRed C C') (hA : ParRed A A') (hB' : ParRed B B')
    (hl : ParRed l l') (hb : ParRed b b') :
    SimP (.caseSum r C A B s l b) (.caseSum r C' A' B' s' l' b') := by
  intro u' h
  cases h with
  | caseSumScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.caseSum r C A B u l b, QSteps.caseSumScrut hu,
      ParRed.caseSumCong hC hA hB' hp hl hb⟩
  | caseSumInl =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨A1, B1, a1, rfl, ha⟩ := parRed_inl_inv hps hv
    exact ⟨subst0 a1 l, QSteps.trans (QSteps.caseSumScrut hs)
      (QSteps.single QS.caseSumInl), ParRed.subst0 ha hl⟩
  | caseSumInr =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨A1, B1, a1, rfl, ha⟩ := parRed_inr_inv hps hv
    exact ⟨subst0 a1 b, QSteps.trans (QSteps.caseSumScrut hs)
      (QSteps.single QS.caseSumInr), ParRed.subst0 ha hb⟩

theorem indBoxSim {P : PPolyDesc} {Pa Pa' M M' step step' s s' : Term} (hS : SimP s s')
    (hB : BaseP s s') (hPa : ParRed Pa Pa') (hM : ParRed M M') (hst : ParRed step step') :
    SimP (.indBox P Pa M step s) (.indBox P Pa' M' step' s') := by
  intro u' h
  cases h with
  | indBoxScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.indBox P Pa M step u, QSteps.indBoxScrut hu, ParRed.indBoxCong hPa hM hst hp⟩
  | indBoxBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨Pb, v1, rfl, hv1⟩ := parRed_roll_inv hps hv
    exact ⟨indBoxRhs P Pa M step v1, QSteps.trans (QSteps.indBoxScrut hs)
      (QSteps.single QS.indBoxBeta), indBoxRhs_par P hPa hM hst hv1⟩

theorem outNuSim {P : PPolyDesc} {Pa Pa' t t' : Term} (hS : SimP t t') (hB : BaseP t t')
    (hPa : ParRed Pa Pa') : SimP (.outNu P Pa t) (.outNu P Pa' t') := by
  intro u' h
  cases h with
  | outNuScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.outNu P Pa u, QSteps.outNuScrut hu, ParRed.outNuCong hPa hp⟩
  | outNuBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨Pb, S1, c1, sd1, rfl, hS1, hc1, hsd1⟩ := parRed_unfoldNu_inv hps hv
    exact ⟨outNuRhs P Pa S1 c1 sd1, QSteps.trans (QSteps.outNuScrut hs)
      (QSteps.single QS.outNuBeta), outNuRhs_par P hPa hS1 hc1 hsd1⟩

theorem indIBoxSim {I : PPolyDesc} {D : IPolyDesc} {Pa Pa' M M' step step' idx idx' s s' : Term}
    (hS : SimP s s') (hB : BaseP s s') (hPa : ParRed Pa Pa') (hM : ParRed M M')
    (hst : ParRed step step') (hidx : ParRed idx idx') :
    SimP (.indIBox I D Pa M step idx s) (.indIBox I D Pa' M' step' idx' s') := by
  intro u' h
  cases h with
  | indIBoxScrut hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.indIBox I D Pa M step idx u, QSteps.indIBoxScrut hu,
      ParRed.indIBoxCong hPa hM hst hidx hp⟩
  | indIBoxBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨Pb, i1, v1, rfl, hi1, hv1⟩ := parRed_iroll_inv hps hv
    exact ⟨indIBoxRhs I D Pa M step i1 v1, QSteps.trans (QSteps.indIBoxScrut hs)
      (QSteps.single QS.indIBoxBeta), indIBoxRhs_par I D hPa hM hst hi1 hv1⟩

theorem isectBaseSim {m m' : Term} (hS : SimP m m') (hB : BaseP m m') :
    SimP (.isectBase m) (.isectBase m') := by
  intro u' h
  cases h with
  | isectBaseCong hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.isectBase u, QSteps.isectBaseCong hu, ParRed.isectBaseCong hp⟩
  | isectBaseBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨A1, B1, w1, p1, rfl, hw, -⟩ := parRed_isectIntro_inv hps hv
    exact ⟨w1, QSteps.trans (QSteps.isectBaseCong hs)
      (QSteps.single QS.isectBaseBeta), hw⟩

theorem isectFiberSim {m m' : Term} (hS : SimP m m') (hB : BaseP m m') :
    SimP (.isectFiber m) (.isectFiber m') := by
  intro u' h
  cases h with
  | isectFiberCong hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.isectFiber u, QSteps.isectFiberCong hu, ParRed.isectFiberCong hp⟩
  | isectFiberBeta =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨A1, B1, w1, p1, rfl, -, hp⟩ := parRed_isectIntro_inv hps hv
    exact ⟨p1, QSteps.trans (QSteps.isectFiberCong hs)
      (QSteps.single QS.isectFiberBeta), hp⟩

theorem bindSim {q : Grade} {m m' k k' : Term} (hS : SimP m m') (hB : BaseP m m')
    (hk : ParRed k k') : SimP (.bindComp q m k) (.bindComp q m' k') := by
  intro u' h
  cases h with
  | bindLeft hs =>
    obtain ⟨u, hu, hp⟩ := hS _ hs
    exact ⟨.bindComp q u k, QSteps.bindLeft hu, ParRed.bindCong hp hk⟩
  | bindRet =>
    obtain ⟨s0, hs, hv, hps⟩ := hB rfl
    obtain ⟨v1, rfl, hv1⟩ := parRed_ret_inv hps hv
    exact ⟨subst0 v1 k, QSteps.trans (QSteps.bindLeft hs)
      (QSteps.single QS.bindRet), ParRed.subst0 hv1 hk⟩

theorem mapSim (P : PPolyDesc) {Pa Pa' X X' Y Y' S S' body body' c c' sd sd' : Term}
    (hPa : ParRed Pa Pa') (hX : ParRed X X') (hY : ParRed Y Y') (hS : ParRed S S')
    (hbody : ParRed body body') (hc : ParRed c c') (hSc : SimP c c') (hBc : BaseP c c')
    (hsd : ParRed sd sd') :
    SimP (mapPoly P Pa X Y (.lam .one S body) (.app .one c sd))
      (mapPoly P Pa' X' Y' (.lam .one S' body') (.app .one c' sd')) := by
  have hv : SimP (.app .one c sd) (.app .one c' sd') := appSim hSc hBc hsd
  have hvb : BaseP (.app .one c sd) (.app .one c' sd') := fun h => by simp [isVal] at h
  have hF : ParRed (.lam .one S body) (.lam .one S' body') := ParRed.lam hS hbody
  cases P with
  | void => exact hv
  | unit => exact hv
  | param => exact hv
  | recVar =>
    change SimP (.app .one (.lam .one S body) (.app .one c sd))
      (.app .one (.lam .one S' body') (.app .one c' sd'))
    intro u' h
    cases h with
    | appFun hs => cases hs
    | appBeta =>
      exact ⟨subst0 (.app .one c sd) body, QSteps.single QS.appBeta,
        ParRed.subst0 (ParRed.appCong hc hsd) hbody⟩
  | sum P₁ P₂ =>
    refine caseSumSim (r := .one) hv hvb ?_ ?_ ?_ ?_ ?_
    · exact ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY)
    · exact ParRed.interpPoly _ hPa hX
    · exact ParRed.interpPoly _ hPa hX
    · exact ParRed.inl (ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY))
        (ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY))
        (ParRed.mapPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hX) (ParRed.rename _ hY)
          (ParRed.rename _ hF) (ParRed.var 0))
    · exact ParRed.inr (ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY))
        (ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY))
        (ParRed.mapPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hX) (ParRed.rename _ hY)
          (ParRed.rename _ hF) (ParRed.var 0))
  | prod P₁ P₂ =>
    refine letPairSim (q := .one) (r := .one) hv hvb ?_ ?_
    · exact ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY)
    · exact ParRed.pair (ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY))
        (ParRed.rename _ (ParRed.interpPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hY)))
        (ParRed.mapPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hX) (ParRed.rename _ hY)
          (ParRed.rename _ hF) (ParRed.var 1))
        (ParRed.mapPoly _ (ParRed.rename _ hPa) (ParRed.rename _ hX) (ParRed.rename _ hY)
          (ParRed.rename _ hF) (ParRed.var 0))

theorem mapPoly_app_notVal (P : PPolyDesc) (Pa X Y F c sd : Term) :
    isVal (mapPoly P Pa X Y F (.app .one c sd)) = false := by
  cases P <;> rfl

/-! ### Substitution bookkeeping -/

theorem subst0_lift_eq (u : Term) (θ : Nat → Term) (t : Term) :
    subst0 u (psubst (liftSub θ) t) = psubst (consSub u θ) t := by
  simp only [subst0]
  rw [psubst_psubst]
  apply psubst_ext
  intro i
  cases i with
  | zero => rfl
  | succ i => exact psubst_cons_rename_one u (θ i)

theorem subst2_lift_eq (a b : Term) (θ : Nat → Term) (t : Term) :
    subst2 a b (psubst (liftSub (liftSub θ)) t) = psubst (consSub b (consSub a θ)) t := by
  simp only [subst2]
  rw [psubst_psubst]
  apply psubst_ext
  intro i
  match i with
  | 0 => rfl
  | 1 => rfl
  | j + 2 =>
    show psubst _ (rename (· + 1) (rename (· + 1) (θ j))) = θ j
    rw [rename_rename]
    exact psubst_cons2_rename_two a b (θ j)

theorem psubst_subst0_eq (θ : Nat → Term) (u t : Term) :
    psubst θ (subst0 u t) = psubst (consSub (psubst θ u) θ) t := by
  rw [psubst_subst0_comm, subst0_lift_eq]

theorem psubst_subst2_eq (θ : Nat → Term) (a b t : Term) :
    psubst θ (subst2 a b t) = psubst (consSub (psubst θ b) (consSub (psubst θ a) θ)) t := by
  rw [psubst_subst2_comm, subst2_lift_eq]

theorem isVal_psubst {θ : Nat → Term} {t : Term} (hv : isVal t = true) :
    isVal (psubst θ t) = true := by
  cases t <;> simp_all [isVal, Core.psubst]

theorem parRed_val {t t' : Term} (hd : ParRed t t') (hv : isVal t = true) :
    isVal t' = true := by
  cases hd <;> simp_all [isVal]

theorem valCaseP {t t' : Term} {θ θ' : Nat → Term} (hd : ParRed t t') (hv : isVal t = true)
    (hσ : ∀ i, ParRed (θ i) (θ' i)) :
    SimP (psubst θ t) (psubst θ' t') ∧ BaseP (psubst θ t) (psubst θ' t') :=
  valCase (ParRed.psubst hσ hd) (isVal_psubst hv) (isVal_psubst (parRed_val hd hv))

theorem notVal_psubst_app {θ : Nat → Term} {q : Grade} {f a : Term} :
    isVal (psubst θ (.app q f a)) = false := rfl

/-! ### The main simulation theorem -/

theorem main_sb {t t' : Term} (d : ParRed t t') :
    ∀ (θ θ' : Nat → Term), (∀ i, HP (θ i) (θ' i)) →
      SimP (psubst θ t) (psubst θ' t') ∧ BaseP (psubst θ t) (psubst θ' t') := by
  induction d with
  | var i =>
    intro θ θ' hθ
    exact ⟨(hθ i).2.1, (hθ i).2.2⟩
  | univ l =>
    intro θ θ' hθ
    exact valCaseP (ParRed.univ l) rfl (fun i => (hθ i).1)
  | pi hA hB _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.pi hA hB) rfl (fun i => (hθ i).1)
  | lam hA hB _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.lam hA hB) rfl (fun i => (hθ i).1)
  | sigma hA hB _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.sigma hA hB) rfl (fun i => (hθ i).1)
  | pair hA hB ha hb _ _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.pair hA hB ha hb) rfl (fun i => (hθ i).1)
  | eqTy hA hx hy _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.eqTy hA hx hy) rfl (fun i => (hθ i).1)
  | reflCong hx _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.reflCong hx) rfl (fun i => (hθ i).1)
  | empty  =>
    intro θ θ' hθ
    exact valCaseP (ParRed.empty) rfl (fun i => (hθ i).1)
  | unitTy  =>
    intro θ θ' hθ
    exact valCaseP (ParRed.unitTy) rfl (fun i => (hθ i).1)
  | star  =>
    intro θ θ' hθ
    exact valCaseP (ParRed.star) rfl (fun i => (hθ i).1)
  | sumTy hA hB _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.sumTy hA hB) rfl (fun i => (hθ i).1)
  | inl hA hB ha _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.inl hA hB ha) rfl (fun i => (hθ i).1)
  | inr hA hB hb _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.inr hA hB hb) rfl (fun i => (hθ i).1)
  | box hPa _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.box hPa) rfl (fun i => (hθ i).1)
  | roll hPa ha _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.roll hPa ha) rfl (fun i => (hθ i).1)
  | nuBox hPa _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.nuBox hPa) rfl (fun i => (hθ i).1)
  | unfoldNu hPa hS hc hs _ _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.unfoldNu hPa hS hc hs) rfl (fun i => (hθ i).1)
  | ibox hPa hi _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.ibox hPa hi) rfl (fun i => (hθ i).1)
  | iroll hPa hi ha _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.iroll hPa hi ha) rfl (fun i => (hθ i).1)
  | isect hA hB _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.isect hA hB) rfl (fun i => (hθ i).1)
  | isectIntro hA hB hw hp _ _ _ _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.isectIntro hA hB hw hp) rfl (fun i => (hθ i).1)
  | comp hA _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.comp hA) rfl (fun i => (hθ i).1)
  | ret he _ =>
    intro θ θ' hθ
    exact valCaseP (ParRed.ret he) rfl (fun i => (hθ i).1)
  | fixCong hA hb _ _ =>
    intro θ θ' hθ
    refine ⟨?_, fun h => by simp [isVal, Core.psubst] at h⟩
    simp only [Core.psubst]
    intro u h
    cases h
  | appCong hf ha ihf iha =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have sf := ihf θ θ' hθ
    exact ⟨appSim sf.1 sf.2 (ParRed.psubst hσ ha), fun h => by simp [isVal, Core.psubst] at h⟩
  | letPairCong hC hs hb ihC ihs ihb =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have ss := ihs θ θ' hθ
    exact ⟨letPairSim ss.1 ss.2 (ParRed.psubst (ParRed.liftSub hσ) hC)
      (ParRed.psubst (ParRed.liftSub (ParRed.liftSub hσ)) hb), fun h => by simp [isVal, Core.psubst] at h⟩
  | eqElimCong hA hC hr hx hy hp ihA ihC ihr ihx ihy ihp =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have sp := ihp θ θ' hθ
    exact ⟨eqElimSim sp.1 sp.2 (ParRed.psubst hσ hA) (ParRed.psubst (ParRed.liftSub hσ) hC)
      (ParRed.psubst hσ hr) (ParRed.psubst hσ hx) (ParRed.psubst hσ hy), fun h => by simp [isVal, Core.psubst] at h⟩
  | absurdCong hA he ihA ihe =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have se := ihe θ θ' hθ
    exact ⟨absurdSim se.1 (ParRed.psubst hσ hA), fun h => by simp [isVal, Core.psubst] at h⟩
  | unitElimCong hC hu hb ihC ihu ihb =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have su := ihu θ θ' hθ
    exact ⟨unitElimSim su.1 su.2 (ParRed.psubst (ParRed.liftSub hσ) hC) (ParRed.psubst hσ hb),
      fun h => by simp [isVal, Core.psubst] at h⟩
  | caseSumCong hC hA hB hs hl hb ihC ihA ihB ihs ihl ihb =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have ss := ihs θ θ' hθ
    exact ⟨caseSumSim ss.1 ss.2 (ParRed.psubst (ParRed.liftSub hσ) hC) (ParRed.psubst hσ hA)
      (ParRed.psubst hσ hB) (ParRed.psubst (ParRed.liftSub hσ) hl)
      (ParRed.psubst (ParRed.liftSub hσ) hb), fun h => by simp [isVal, Core.psubst] at h⟩
  | indBoxCong hPa hM hst hs ihPa ihM ihst ihs =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have ss := ihs θ θ' hθ
    exact ⟨indBoxSim ss.1 ss.2 (ParRed.psubst hσ hPa) (ParRed.psubst (ParRed.liftSub hσ) hM)
      (ParRed.psubst hσ hst), fun h => by simp [isVal, Core.psubst] at h⟩
  | outNuCong hPa ht ihPa iht =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have st := iht θ θ' hθ
    exact ⟨outNuSim st.1 st.2 (ParRed.psubst hσ hPa), fun h => by simp [isVal, Core.psubst] at h⟩
  | indIBoxCong hPa hM hst hidx hs ihPa ihM ihst ihidx ihs =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have ss := ihs θ θ' hθ
    exact ⟨indIBoxSim ss.1 ss.2 (ParRed.psubst hσ hPa)
      (ParRed.psubst (ParRed.liftSub (ParRed.liftSub hσ)) hM) (ParRed.psubst hσ hst)
      (ParRed.psubst hσ hidx), fun h => by simp [isVal, Core.psubst] at h⟩
  | isectBaseCong hm ihm =>
    intro θ θ' hθ
    have sm := ihm θ θ' hθ
    exact ⟨isectBaseSim sm.1 sm.2, fun h => by simp [isVal, Core.psubst] at h⟩
  | isectFiberCong hm ihm =>
    intro θ θ' hθ
    have sm := ihm θ θ' hθ
    exact ⟨isectFiberSim sm.1 sm.2, fun h => by simp [isVal, Core.psubst] at h⟩
  | bindCong hm hk ihm ihk =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have sm := ihm θ θ' hθ
    exact ⟨bindSim sm.1 sm.2 (ParRed.psubst (ParRed.liftSub hσ) hk), fun h => by simp [isVal, Core.psubst] at h⟩
  | appBeta hb ha ihb iha =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have hpa : HP (psubst θ _) (psubst θ' _) := ⟨ParRed.psubst hσ ha, iha θ θ' hθ⟩
    have hΘ : ∀ i, HP (consSub (psubst θ _) θ i) (consSub (psubst θ' _) θ' i) :=
      fun | 0 => hpa | i + 1 => hθ i
    rw [psubst_subst0_eq]
    refine sb_prefix ?_ (ihb _ _ hΘ)
    simp only [Core.psubst]
    rw [← subst0_lift_eq]
    exact QS.appBeta
  | letPairBeta ha hb hbody iha ihb ihbody =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have hpa : HP (psubst θ _) (psubst θ' _) := ⟨ParRed.psubst hσ ha, iha θ θ' hθ⟩
    have hpb : HP (psubst θ _) (psubst θ' _) := ⟨ParRed.psubst hσ hb, ihb θ θ' hθ⟩
    have hΘ : ∀ i, HP (consSub (psubst θ _) (consSub (psubst θ _) θ) i)
        (consSub (psubst θ' _) (consSub (psubst θ' _) θ') i) :=
      fun | 0 => hpb | 1 => hpa | i + 2 => hθ i
    rw [psubst_subst2_eq]
    refine sb_prefix ?_ (ihbody _ _ hΘ)
    simp only [Core.psubst]
    rw [← subst2_lift_eq]
    exact QS.letPairBeta
  | eqElimBeta hr ihr =>
    intro θ θ' hθ
    refine sb_prefix ?_ (ihr θ θ' hθ)
    simp only [Core.psubst]
    exact QS.eqElimBeta
  | unitElimBeta hb ihb =>
    intro θ θ' hθ
    refine sb_prefix ?_ (ihb θ θ' hθ)
    simp only [Core.psubst]
    exact QS.unitElimBeta
  | caseSumInl ha hl iha ihl =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have hpa : HP (psubst θ _) (psubst θ' _) := ⟨ParRed.psubst hσ ha, iha θ θ' hθ⟩
    have hΘ : ∀ i, HP (consSub (psubst θ _) θ i) (consSub (psubst θ' _) θ' i) :=
      fun | 0 => hpa | i + 1 => hθ i
    rw [psubst_subst0_eq]
    refine sb_prefix ?_ (ihl _ _ hΘ)
    simp only [Core.psubst]
    rw [← subst0_lift_eq]
    exact QS.caseSumInl
  | caseSumInr ha hb iha ihb =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have hpa : HP (psubst θ _) (psubst θ' _) := ⟨ParRed.psubst hσ ha, iha θ θ' hθ⟩
    have hΘ : ∀ i, HP (consSub (psubst θ _) θ i) (consSub (psubst θ' _) θ' i) :=
      fun | 0 => hpa | i + 1 => hθ i
    rw [psubst_subst0_eq]
    refine sb_prefix ?_ (ihb _ _ hΘ)
    simp only [Core.psubst]
    rw [← subst0_lift_eq]
    exact QS.caseSumInr
  | isectBaseBeta hw ihw =>
    intro θ θ' hθ
    refine sb_prefix ?_ (ihw θ θ' hθ)
    simp only [Core.psubst]
    exact QS.isectBaseBeta
  | isectFiberBeta hp ihp =>
    intro θ θ' hθ
    refine sb_prefix ?_ (ihp θ θ' hθ)
    simp only [Core.psubst]
    exact QS.isectFiberBeta
  | bindRet hv hk ihv ihk =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have hpv : HP (psubst θ _) (psubst θ' _) := ⟨ParRed.psubst hσ hv, ihv θ θ' hθ⟩
    have hΘ : ∀ i, HP (consSub (psubst θ _) θ i) (consSub (psubst θ' _) θ' i) :=
      fun | 0 => hpv | i + 1 => hθ i
    rw [psubst_subst0_eq]
    refine sb_prefix ?_ (ihk _ _ hΘ)
    simp only [Core.psubst]
    rw [← subst0_lift_eq]
    exact QS.bindRet
  | indBoxBeta hPa hM hst hv ihPa ihM ihst ihv =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have sst := ihst θ θ' hθ
    refine sb_prefix (QS.psubst QS.indBoxBeta θ) ⟨?_, fun h => by simp [isVal, Core.psubst] at h⟩
    exact appSim (appSim sst.1 sst.2 (ParRed.psubst hσ hv)) (fun h => by simp [isVal, Core.psubst] at h)
      (ParRed.psubst hσ (indBoxY_par _ hPa hM hst hv))
  | indIBoxBeta hPa hM hst hi hv ihPa ihM ihst ihi ihv =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have sst := ihst θ θ' hθ
    refine sb_prefix (QS.psubst QS.indIBoxBeta θ) ⟨?_, fun h => by simp [isVal, Core.psubst] at h⟩
    exact appSim (appSim (appSim sst.1 sst.2 (ParRed.psubst hσ hi)) (fun h => by simp [isVal, Core.psubst] at h)
      (ParRed.psubst hσ hv)) (fun h => by simp [isVal, Core.psubst] at h)
      (ParRed.psubst hσ (indIBoxY_par _ _ hPa hM hst hi hv))
  | outNuBeta hPa hS hc hs ihPa ihS ihc ihs =>
    intro θ θ' hθ
    have hσ : ∀ i, ParRed (θ i) (θ' i) := fun i => (hθ i).1
    have sc := ihc θ θ' hθ
    refine sb_prefix (QS.psubst QS.outNuBeta θ) ⟨?_, fun h => ?_⟩
    · simp only [Core.psubst, psubst_mapPoly]
      exact mapSim _ (ParRed.psubst hσ hPa) (ParRed.psubst hσ hS)
        (ParRed.psubst hσ (ParRed.nuBox hPa)) (ParRed.psubst hσ hS)
        (ParRed.psubst (ParRed.liftSub hσ)
          (ParRed.unfoldNu (ParRed.rename _ hPa) (ParRed.rename _ hS) (ParRed.rename _ hc)
            (ParRed.var 0)))
        (ParRed.psubst hσ hc) sc.1 sc.2 (ParRed.psubst hσ hs)
    · simp only [Core.psubst, psubst_mapPoly] at h
      rw [mapPoly_app_notVal] at h
      exact absurd h (by decide)

theorem main_hp {t t' : Term} (d : ParRed t t') {θ θ' : Nat → Term}
    (hθ : ∀ i, HP (θ i) (θ' i)) : HP (psubst θ t) (psubst θ' t') :=
  ⟨ParRed.psubst (fun i => (hθ i).1) d, main_sb d θ θ' hθ⟩

theorem hp_var (i : Nat) : HP (varSub i) (varSub i) := by
  refine ⟨ParRed.var i, ?_, ?_⟩
  · intro u h
    cases h
  · intro h
    simp [isVal, varSub] at h

theorem hp_of_parRed {t t' : Term} (d : ParRed t t') : HP t t' := by
  have h := main_hp d (θ := varSub) (θ' := varSub) hp_var
  simpa using h

theorem closure_aux {t' s' : Term} (hs : QSteps t' s') :
    isVal s' = true → ∀ {t : Term}, ParRed t t' →
      ∃ s, QSteps t s ∧ isVal s = true ∧ ParRed s s' := by
  induction hs with
  | refl _ => intro hv t h; exact (hp_of_parRed h).2.2 hv
  | step hst _ ih =>
    intro hv t h
    obtain ⟨u, hu, hp⟩ := (hp_of_parRed h).2.1 _ hst
    obtain ⟨s, hs, hsv, hps⟩ := ih hv hp
    exact ⟨s, QSteps.trans hu hs, hsv, hps⟩

theorem chain {t t' : Term} (h : ParSteps t t') :
    ∀ {s' : Term}, QSteps t' s' → isVal s' = true →
      ∃ s, QSteps t s ∧ isVal s = true ∧ ParSteps s s' := by
  induction h with
  | refl _ => intro s' hs hv; exact ⟨s', hs, hv, ParSteps.refl _⟩
  | step hp _ ih =>
    intro s' hs hv
    obtain ⟨s1, hs1, hv1, hps1⟩ := ih hs hv
    obtain ⟨s, hs2, hv2, hp2⟩ := closure_aux hs1 hv1 hp
    exact ⟨s, hs2, hv2, ParSteps.step hp2 hps1⟩

theorem isVal_of_typeHead {H : Term} {tag : TypeHeadTag} (h : typeHead? H = some tag) :
    isVal H = true := by
  cases H <;> simp_all [typeHead?, isVal]

theorem parRed_typeHead_rev {s s1 : Term} {tag : TypeHeadTag} (hp : ParRed s s1)
    (hv : isVal s = true) (h : typeHead? s1 = some tag) : typeHead? s = some tag := by
  cases hp <;> simp_all [isVal, typeHead?]

theorem typeHead_of_parSteps {s H : Term} {tag : TypeHeadTag} (hs : ParSteps s H)
    (hv : isVal s = true) (h : typeHead? H = some tag) : typeHead? s = some tag := by
  induction hs with
  | refl _ => exact h
  | step hp _ ih => exact parRed_typeHead_rev hp hv (ih (parRed_val hp hv) h)

theorem opt_of_qs {t u : Term} (h : QS t u) : pureStepOpt t = some u := by
  induction h
  all_goals first
    | rfl
    | (simp only [pureStepOpt, stepOptAux]; split <;>
        first | (cases ‹QS _ _›; done) | simp_all [pureStepOpt])
    | simp_all [pureStepOpt, stepOptAux]

theorem pureStepOpt_typeHead {H : Term} {tag : TypeHeadTag} (h : typeHead? H = some tag) :
    pureStepOpt H = none := by
  cases H <;> simp [typeHead?] at h <;> rfl

theorem exists_run {t s : Term} (h : QSteps t s) (hs : pureStepOpt s = none) :
    ∃ n, pureRunSteps n t = s := by
  induction h with
  | refl _ => exact ⟨0, rfl⟩
  | step hst _ ih =>
    obtain ⟨n, hn⟩ := ih hs
    exact ⟨n + 1, by simp [pureRunSteps, opt_of_qs hst, hn]⟩

/-- A term that parallel-reduces to a canonical type former reaches that type former's head by
weak-head evaluation. -/
theorem parSteps_head_normalization {T H : Term} {tag : TypeHeadTag} (hsteps : ParSteps T H)
    (hH : typeHead? H = some tag) : ∃ n, typeHead? (pureRunSteps n T) = some tag := by
  obtain ⟨s, hs, hv, hps⟩ := chain hsteps (QSteps.refl H) (isVal_of_typeHead hH)
  have ht := typeHead_of_parSteps hps hv hH
  obtain ⟨n, hn⟩ := exists_run hs (pureStepOpt_typeHead ht)
  exact ⟨n, hn ▸ ht⟩

end DisplayedSelf.Core.Standardization

namespace DisplayedSelf.Core.OpenNorm

open DisplayedSelf.Core
open DisplayedSelf.Core.Checker (WfCtx)

/-- A valid type that parallel-reduces to a canonical type former reaches that head by weak-head
evaluation. The typing hypotheses are not needed: this specializes the untyped
`Standardization.parSteps_head_normalization`. -/
theorem head_normalization {Γ : Ctx} {T H : Term} {l : Nat} {tag : TypeHeadTag}
    (_hΓ : WfCtx Γ) (_hT : HasZeroType Γ T (.univ l)) (hsteps : ParSteps T H)
    (hH : typeHead? H = some tag) : ∃ n, typeHead? (pureRunSteps n T) = some tag :=
  Standardization.parSteps_head_normalization hsteps hH

end DisplayedSelf.Core.OpenNorm
