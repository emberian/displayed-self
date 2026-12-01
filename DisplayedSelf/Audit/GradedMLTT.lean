/-
  DisplayedSelf.Audit.GradedMLTT

  Mechanized audit of Eduardo Rafael's "Graded MLTT" specification
  (gist `6b7769d070177e1bea46d1c7da56266f`, `graded_mltt.md`, lines 14–60).

  Key findings mechanized in this module:
  1. `pi_codomain_grade_leak`: In the `Π`-formation rule (lines 49–51),
     the codomain `B` may use the bound variable `a` at an arbitrary grade `H`
     (`Φ, a : A $ H ⊢ B : Type`), completely unconstrained by the binder's
     declared runtime grade `G` in `Π(a : A $ G) -> B`. Meanwhile, the
     `app` rule (lines 57–59) scales the argument context `Δ` only by `G`
     (`Γ + (Δ * G) ⊢ M(N) : B{a := N}`). Setting `G = 0` and `H = 1 + 1`
     produces a valid derivation in which `z` has grade `0` in the conclusion
     context while the resulting type `B{a := z}` contains two non-erased
     domain occurrences of `z`.
  2. `regularity_refuted`: For that derivable judgment `ctx0 ⊢ appTerm : resTy`
     (where `z` has grade `0` in `ctx0`), every context `ctxT` deriving
     `ctxT ⊢ resTy : Type` must assign `z` a grade of semiring value `2`;
     hence no context bounded by `ctx0` (`ctxT ≤ ctx0`) can type `resTy`.
     Type regularity and preservation of type well-formedness under
     `0`-graded substitution therefore fail.
-/

namespace DisplayedSelf.Audit.GradedMLTT

/-- Unified term, type, and grade syntax of Graded MLTT
(`graded_mltt.md`, gist `6b7769d070177e1bea46d1c7da56266f`, lines 15–18),
represented with de Bruijn indices for binders (`Π` and `λ`). -/
inductive Term where
  | zero : Term
  | one : Term
  | add : Term → Term → Term
  | mul : Term → Term → Term
  | gradeTy : Term
  | univ : Term
  | pi : (dom : Term) → (grade : Term) → (cod : Term) → Term
  | var : Nat → Term
  | lam : (dom : Term) → (grade : Term) → (body : Term) → Term
  | app : Term → Term → Term
  deriving Repr, DecidableEq

/-- Shift free de Bruijn indices `≥ cutoff` upward by `amount`. -/
def shift (cutoff amount : Nat) : Term → Term
  | .zero => .zero
  | .one => .one
  | .add g h => .add (shift cutoff amount g) (shift cutoff amount h)
  | .mul g h => .mul (shift cutoff amount g) (shift cutoff amount h)
  | .gradeTy => .gradeTy
  | .univ => .univ
  | .pi a g b => .pi (shift cutoff amount a) (shift cutoff amount g) (shift (cutoff + 1) amount b)
  | .var i => if i < cutoff then .var i else .var (i + amount)
  | .lam a g k => .lam (shift cutoff amount a) (shift cutoff amount g) (shift (cutoff + 1) amount k)
  | .app m n => .app (shift cutoff amount m) (shift cutoff amount n)

/-- Capture-avoiding substitution of `s` for de Bruijn index `idx`, decrementing
free indices `> idx` (so `idx = 0` implements `B{a := N}`). -/
def substAt (idx : Nat) (s : Term) : Term → Term
  | .zero => .zero
  | .one => .one
  | .add g h => .add (substAt idx s g) (substAt idx s h)
  | .mul g h => .mul (substAt idx s g) (substAt idx s h)
  | .gradeTy => .gradeTy
  | .univ => .univ
  | .pi a g b => .pi (substAt idx s a) (substAt idx s g) (substAt (idx + 1) (shift 0 1 s) b)
  | .var i =>
      if i < idx then .var i
      else if i == idx then s
      else .var (i - 1)
  | .lam a g k => .lam (substAt idx s a) (substAt idx s g) (substAt (idx + 1) (shift 0 1 s) k)
  | .app m n => .app (substAt idx s m) (substAt idx s n)

/-- Substitute `N` for the innermost bound variable `0` (`B{a := N}`). -/
def subst0 (body arg : Term) : Term :=
  substAt 0 arg body

/-- Count syntactic occurrences of `.var target` in a term (accounting for binder depth). -/
def countVar (target : Nat) : Term → Nat
  | .zero | .one | .gradeTy | .univ => 0
  | .add g h | .mul g h | .app g h => countVar target g + countVar target h
  | .pi a g b | .lam a g b => countVar target a + countVar target g + countVar (target + 1) b
  | .var i => if i == target then 1 else 0

/-- A graded context entry `x : A $ G`, with both `ty` and `grade` scoped in the
full current context. Index `0` in `Ctx` is the most recently bound variable. -/
structure Entry where
  ty : Term
  grade : Term
  deriving Repr, DecidableEq

abbrev Ctx := List Entry

/-- Shift every entry in a context by `1` when extending with a new binder. -/
def shiftCtx (Γ : Ctx) : Ctx :=
  Γ.map fun e => { ty := shift 0 1 e.ty, grade := shift 0 1 e.grade }

/-- Extend context `Γ` with a new innermost binding `a : A $ G` (`Γ, a : A $ G`). -/
def Ctx.ext (Γ : Ctx) (ty grade : Term) : Ctx :=
  { ty := shift 0 1 ty, grade := shift 0 1 grade } :: shiftCtx Γ

/-- Pointwise scalar multiplication `Γ * H` (`graded_mltt.md`, line 22). -/
def Ctx.mul (Γ : Ctx) (h : Term) : Ctx :=
  Γ.map fun e => { ty := e.ty, grade := .mul e.grade h }

/-- Relational pointwise context addition `Γ + Δ = Ψ` (`graded_mltt.md`, line 21),
requiring matching context shape and entry types. -/
inductive CtxAdd : Ctx → Ctx → Ctx → Prop where
  | nil : CtxAdd [] [] []
  | cons {ty g₁ g₂ : Term} {Γ Δ Ψ : Ctx} :
      CtxAdd Γ Δ Ψ →
      CtxAdd ({ ty := ty, grade := g₁ } :: Γ)
             ({ ty := ty, grade := g₂ } :: Δ)
             ({ ty := ty, grade := .add g₁ g₂ } :: Ψ)

/-- Commutative semiring equivalence on grade expressions `(0, 1, +, *)`. -/
inductive GradeEq : Term → Term → Prop where
  | refl (g : Term) : GradeEq g g
  | symm {g₁ g₂ : Term} : GradeEq g₁ g₂ → GradeEq g₂ g₁
  | trans {g₁ g₂ g₃ : Term} : GradeEq g₁ g₂ → GradeEq g₂ g₃ → GradeEq g₁ g₃
  | congAdd {a₁ a₂ b₁ b₂ : Term} : GradeEq a₁ a₂ → GradeEq b₁ b₂ → GradeEq (.add a₁ b₁) (.add a₂ b₂)
  | congMul {a₁ a₂ b₁ b₂ : Term} : GradeEq a₁ a₂ → GradeEq b₁ b₂ → GradeEq (.mul a₁ b₁) (.mul a₂ b₂)
  | addZeroL (g : Term) : GradeEq (.add .zero g) g
  | addZeroR (g : Term) : GradeEq (.add g .zero) g
  | addComm (g₁ g₂ : Term) : GradeEq (.add g₁ g₂) (.add g₂ g₁)
  | addAssoc (g₁ g₂ g₃ : Term) : GradeEq (.add (.add g₁ g₂) g₃) (.add g₁ (.add g₂ g₃))
  | mulZeroL (g : Term) : GradeEq (.mul .zero g) .zero
  | mulZeroR (g : Term) : GradeEq (.mul g .zero) .zero
  | mulOneL (g : Term) : GradeEq (.mul .one g) g
  | mulOneR (g : Term) : GradeEq (.mul g .one) g
  | mulAssoc (g₁ g₂ g₃ : Term) : GradeEq (.mul (.mul g₁ g₂) g₃) (.mul g₁ (.mul g₂ g₃))
  | distribL (g₁ g₂ g₃ : Term) : GradeEq (.mul g₁ (.add g₂ g₃)) (.add (.mul g₁ g₂) (.mul g₁ g₃))
  | distribR (g₁ g₂ g₃ : Term) : GradeEq (.mul (.add g₁ g₂) g₃) (.add (.mul g₁ g₃) (.mul g₂ g₃))

/-- Pointwise grade equivalence between contexts of identical shape and types. -/
inductive CtxEq : Ctx → Ctx → Prop where
  | nil : CtxEq [] []
  | cons {ty g₁ g₂ : Term} {Γ₁ Γ₂ : Ctx} :
      GradeEq g₁ g₂ → CtxEq Γ₁ Γ₂ →
      CtxEq ({ ty := ty, grade := g₁ } :: Γ₁) ({ ty := ty, grade := g₂ } :: Γ₂)

/-- Ordered telescope presentation of `(Γ * 0), x : A $ 1 ⊢ x : A`
(`graded_mltt.md`, line 46) up to exchange with `0`-graded outer bindings:
variable `i` has grade `1` and all other context entries are scaled by `0`. -/
inductive VarLookup : Ctx → Nat → Term → Prop where
  | zero (Γ : Ctx) (A : Term) :
      VarLookup ((Γ.mul .zero).ext A .one) 0 (shift 0 1 A)
  | succ {Γ : Ctx} {i : Nat} {A : Term} (B : Term) :
      VarLookup Γ i A →
      VarLookup (Γ.ext B .zero) (i + 1) (shift 0 1 A)

/-- Verbatim typing judgment `Γ ⊢ M : A` of `graded_mltt.md` (lines 25–60),
closed under semiring equivalence of context grades (`convCtx`). -/
inductive HasType : Ctx → Term → Term → Prop where
  /-- `(Γ * 0) |- Grade : Type` (lines 25–26). -/
  | gradeForm (Γ : Ctx) :
      HasType (Γ.mul .zero) .gradeTy .univ
  /-- `(Γ * 0) |- Type : Type` (lines 28–29). -/
  | univForm (Γ : Ctx) :
      HasType (Γ.mul .zero) .univ .univ
  /-- `Γ * 0 |- 0 : Grade` (lines 31–32). -/
  | zeroIntro (Γ : Ctx) :
      HasType (Γ.mul .zero) .zero .gradeTy
  /-- `Γ * 0 |- 1 : Grade` (lines 34–35). -/
  | oneIntro (Γ : Ctx) :
      HasType (Γ.mul .zero) .one .gradeTy
  /-- `Γ |- G : Grade  Δ |- H : Grade  ⟹  Γ + Δ |- G + H : Grade` (lines 37–39). -/
  | addIntro {Γ Δ Ψ : Ctx} {G H : Term} :
      HasType Γ G .gradeTy →
      HasType Δ H .gradeTy →
      CtxAdd Γ Δ Ψ →
      HasType Ψ (.add G H) .gradeTy
  /-- `Γ |- G : Grade  Δ |- H : Grade  ⟹  Γ + Δ |- G * H : Grade` (lines 41–43). -/
  | mulIntro {Γ Δ Ψ : Ctx} {G H : Term} :
      HasType Γ G .gradeTy →
      HasType Δ H .gradeTy →
      CtxAdd Γ Δ Ψ →
      HasType Ψ (.mul G H) .gradeTy
  /-- `(Γ * 0), x : A $ 1 |- x : A` (lines 45–46). -/
  | var {Γ : Ctx} {i : Nat} {A : Term} :
      VarLookup Γ i A →
      HasType Γ (.var i) A
  /-- `Γ |- A : Type  Δ |- G : Grade  Φ, a : A $ H |- B : Type  ⟹  Γ + Δ + Φ |- Π(a : A $ G) -> B : Type`
      (lines 49–51). Note that `H` is unconstrained by `G`. -/
  | piForm {Γ Δ Φ ΓΔ Ψ : Ctx} {A G H B : Term} :
      HasType Γ A .univ →
      HasType Δ G .gradeTy →
      HasType (Φ.ext A H) B .univ →
      CtxAdd Γ Δ ΓΔ →
      CtxAdd ΓΔ Φ Ψ →
      HasType Ψ (.pi A G B) .univ
  /-- `Γ |- A : Type  Δ |- G : Grade  Φ, a : A $ G |- K : B  ⟹  (Γ * 0) + (Δ * 0) + Φ |- λ(a : A $ G) => K : Π(a : A $ G) -> B`
      (lines 53–55). -/
  | lamIntro {Γ Δ Φ ΓΔ Ψ : Ctx} {A G K B : Term} :
      HasType Γ A .univ →
      HasType Δ G .gradeTy →
      HasType (Φ.ext A G) K B →
      CtxAdd (Γ.mul .zero) (Δ.mul .zero) ΓΔ →
      CtxAdd ΓΔ Φ Ψ →
      HasType Ψ (.lam A G K) (.pi A G B)
  /-- `Γ |- M : Π(a : A $ G) -> B  Δ |- N : A  ⟹  Γ + (Δ * G) |- M(N) : B{a := N}` (lines 57–59). -/
  | appElim {Γ Δ Ψ : Ctx} {M N A G B : Term} :
      HasType Γ M (.pi A G B) →
      HasType Δ N A →
      CtxAdd Γ (Δ.mul G) Ψ →
      HasType Ψ (.app M N) (subst0 B N)
  /-- Context grade conversion modulo the grade semiring. -/
  | convCtx {Γ Γ' : Ctx} {M A : Term} :
      CtxEq Γ' Γ →
      HasType Γ M A →
      HasType Γ' M A

/-! ### Semiring Valuation of Grades -/

/-- Standard natural-number semiring interpretation of grade expressions
(mapping non-semiring neutral terms to `0`, so `g * 0` always evaluates to `0`). -/
def evalGrade : Term → Nat
  | .zero => 0
  | .one => 1
  | .add g h => evalGrade g + evalGrade h
  | .mul g h => evalGrade g * evalGrade h
  | _ => 0

theorem evalGrade_shift (c amt : Nat) (t : Term) :
    evalGrade (shift c amt t) = evalGrade t := by
  induction t generalizing c with
  | zero | one | gradeTy | univ | pi _ _ _ | lam _ _ _ | app _ _ => rfl
  | var i => simp only [shift]; split <;> rfl
  | add g h ihg ihh => simp [shift, evalGrade, ihg, ihh]
  | mul g h ihg ihh => simp [shift, evalGrade, ihg, ihh]

theorem GradeEq.eval_eq {g₁ g₂ : Term} (h : GradeEq g₁ g₂) :
    evalGrade g₁ = evalGrade g₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | congAdd _ _ ih₁ ih₂ => simp [evalGrade, ih₁, ih₂]
  | congMul _ _ ih₁ ih₂ => simp [evalGrade, ih₁, ih₂]
  | addZeroL _ => simp [evalGrade]
  | addZeroR _ => simp [evalGrade]
  | addComm _ _ => simp [evalGrade, Nat.add_comm]
  | addAssoc _ _ _ => simp [evalGrade, Nat.add_assoc]
  | mulZeroL _ => simp [evalGrade]
  | mulZeroR _ => simp [evalGrade]
  | mulOneL _ => simp [evalGrade]
  | mulOneR _ => simp [evalGrade]
  | mulAssoc _ _ _ => simp [evalGrade, Nat.mul_assoc]
  | distribL _ _ _ => simp [evalGrade, Nat.mul_add]
  | distribR _ _ _ => simp [evalGrade, Nat.add_mul]

/-- Read the evaluated natural-number grade at context position `idx` (`0` if out of bounds). -/
def ctxGradeAt : Ctx → Nat → Nat
  | [], _ => 0
  | e :: _, 0 => evalGrade e.grade
  | _ :: rest, idx + 1 => ctxGradeAt rest idx

theorem ctxGradeAt_shiftCtx (Γ : Ctx) (idx : Nat) :
    ctxGradeAt (shiftCtx Γ) idx = ctxGradeAt Γ idx := by
  induction Γ generalizing idx with
  | nil => rfl
  | cons e rest ih =>
      cases idx with
      | zero => exact evalGrade_shift 0 1 e.grade
      | succ k => exact ih k

theorem ctxGradeAt_ext_succ (Γ : Ctx) (ty g : Term) (idx : Nat) :
    ctxGradeAt (Γ.ext ty g) (idx + 1) = ctxGradeAt Γ idx := by
  simp [Ctx.ext, ctxGradeAt, ctxGradeAt_shiftCtx]

theorem ctxGradeAt_mul_zero (Γ : Ctx) (idx : Nat) :
    ctxGradeAt (Γ.mul .zero) idx = 0 := by
  induction Γ generalizing idx with
  | nil => rfl
  | cons e rest ih =>
      cases idx with
      | zero => simp [Ctx.mul, ctxGradeAt, evalGrade]
      | succ k => exact ih k

theorem CtxAdd.gradeAt {Γ Δ Ψ : Ctx} (h : CtxAdd Γ Δ Ψ) (idx : Nat) :
    ctxGradeAt Ψ idx = ctxGradeAt Γ idx + ctxGradeAt Δ idx := by
  induction h generalizing idx with
  | nil => rfl
  | cons _ ih =>
      cases idx with
      | zero => rfl
      | succ k => exact ih k

theorem CtxEq.gradeAt {Γ₁ Γ₂ : Ctx} (h : CtxEq Γ₁ Γ₂) (idx : Nat) :
    ctxGradeAt Γ₁ idx = ctxGradeAt Γ₂ idx := by
  induction h generalizing idx with
  | nil => rfl
  | cons hg _ ih =>
      cases idx with
      | zero => exact hg.eval_eq
      | succ k => exact ih k

theorem VarLookup.gradeAt_self {Γ : Ctx} {i : Nat} {A : Term}
    (h : VarLookup Γ i A) : ctxGradeAt Γ i = 1 := by
  induction h with
  | zero Γ₀ A₀ =>
      simp [Ctx.ext, ctxGradeAt, evalGrade_shift, evalGrade]
  | succ B _ ih =>
      rw [ctxGradeAt_ext_succ]
      exact ih

/-! ### Concrete Counterexample Witness -/

/-- Context `ctx0 = [z : Type $ 0]`, binding `z` (index `0`) at grade `0`. -/
def ctx0 : Ctx :=
  [{ ty := .univ, grade := .zero }]

/-- Context `ctx1 = [z : Type $ 1]`, binding `z` (index `0`) at grade `1`. -/
def ctx1 : Ctx :=
  [{ ty := .univ, grade := .one }]

/-- Codomain `B := Π(b : a $ 0) -> Π(c : a $ 0) -> Type` under binder `a : Type`.
Inside `B`:
- at the outer `Π` domain, `a` is de Bruijn index `0`;
- inside `b`, `a` is de Bruijn index `1` (`b` is `0`).
Thus `B` uses `a` twice in domain positions (`H = 1 + 1`). -/
def leakCodomain : Term :=
  .pi (.var 0) .zero (.pi (.var 1) .zero .univ)

/-- Closed function `M := λ(a : Type $ 0) => λ(b : a $ 0) => λ(c : a $ 0) => Type`
of type `Π(a : Type $ 0) -> B`. Notice `M` binds `a` at grade `G = 0`, because
`lamIntro` multiplies domain-annotation grades by `0`. -/
def leakFn : Term :=
  .lam .univ .zero (.lam (.var 0) .zero (.lam (.var 1) .zero .univ))

/-- Application `appTerm := M(z)` in context `[z : Type $ 0]`. -/
def appTerm : Term :=
  .app leakFn (.var 0)

/-- Substituted result type `resTy := B{a := z} = Π(b : z $ 0) -> Π(c : z $ 0) -> Type`. -/
def resTy : Term :=
  subst0 leakCodomain (.var 0)

theorem resTy_eq :
    resTy = .pi (.var 0) .zero (.pi (.var 1) .zero .univ) :=
  rfl

theorem resTy_uses_z_twice :
    countVar 0 resTy = 2 :=
  rfl

private theorem grade_zero_mul_zero_3 :
    GradeEq .zero (.add (.add (.mul .zero .zero) (.mul .zero .zero)) .zero) := by
  apply GradeEq.symm
  apply GradeEq.trans (GradeEq.addZeroR _)
  apply GradeEq.trans (GradeEq.congAdd (GradeEq.mulZeroR _) (GradeEq.mulZeroR _))
  exact GradeEq.addZeroL .zero

private theorem grade_zero_from_one_mul_zero :
    GradeEq .zero (.add (.add (.mul .one .zero) (.mul .zero .zero)) .zero) := by
  apply GradeEq.symm
  apply GradeEq.trans (GradeEq.addZeroR _)
  apply GradeEq.trans (GradeEq.congAdd (GradeEq.mulZeroR _) (GradeEq.mulZeroR _))
  exact GradeEq.addZeroL .zero

private theorem grade_zero_add_three :
    GradeEq .zero (.add (.add .zero .zero) .zero) := by
  apply GradeEq.symm
  apply GradeEq.trans (GradeEq.addZeroR _)
  exact GradeEq.addZeroL .zero

private theorem grade_two_split :
    GradeEq (.add .one .one) (.add (.add .one .zero) .one) := by
  apply GradeEq.symm
  exact GradeEq.congAdd (GradeEq.addZeroR .one) (GradeEq.refl .one)

/-- Well-formedness of `B : Type` under `[z : Type $ 0, a : Type $ (1 + 1)]`,
explicitly witnessing `H = 1 + 1`. -/
theorem leakCodomain_wf :
    HasType (ctx0.ext .univ (.add .one .one)) leakCodomain .univ := by
  -- Context is `[a : Type $ (1 + 1), z : Type $ 0]`
  -- Outer `pi`: `a : Type` in `[a : 1, z : 0]`, `0 : Grade` in `[a : 0, z : 0]`,
  -- inner `Π(c : a $ 0) -> Type` in `[b : a $ 0, a : 1, z : 0]`.
  have hDomOuter : HasType [{ ty := .univ, grade := .one }, { ty := .univ, grade := .zero }] (.var 0) .univ := by
    refine .convCtx (.cons (.refl .one) (.cons (.symm (.mulZeroR .zero)) .nil)) ?_
    exact .var (VarLookup.zero ctx0 .univ)
  have hGradeOuter : HasType [{ ty := .univ, grade := .zero }, { ty := .univ, grade := .zero }] .zero .gradeTy := by
    refine .convCtx (.cons (.symm (.mulZeroR .zero)) (.cons (.symm (.mulZeroR .zero)) .nil)) ?_
    exact .zeroIntro [{ ty := .univ, grade := .zero }, { ty := .univ, grade := .zero }]
  let Φ₁ : Ctx := [{ ty := .univ, grade := .one }, { ty := .univ, grade := .zero }]
  have hInner : HasType (Φ₁.ext (.var 0) .zero) (.pi (.var 1) .zero .univ) .univ := by
    -- `Φ₁.ext (.var 0) .zero` is `[b : var 1 $ 0, a : Type $ 1, z : Type $ 0]`
    have hDomInner :
        HasType [{ ty := .var 1, grade := .zero },
                 { ty := .univ, grade := .one },
                 { ty := .univ, grade := .zero }] (.var 1) .univ := by
      have hV : VarLookup ((ctx0.mul .zero).ext .univ .one |>.ext (.var 0) .zero) 1 .univ :=
        VarLookup.succ (.var 0) (VarLookup.zero ctx0 .univ)
      refine .convCtx ?_ (.var hV)
      exact .cons (.refl .zero) (.cons (.refl .one) (.cons (.symm (.mulZeroR .zero)) .nil))
    let Z3 : Ctx := [{ ty := .var 1, grade := .zero },
                     { ty := .univ, grade := .zero },
                     { ty := .univ, grade := .zero }]
    have hZ3Eq : CtxEq Z3 (Z3.mul .zero) :=
      .cons (.symm (.mulZeroR .zero))
        (.cons (.symm (.mulZeroR .zero))
          (.cons (.symm (.mulZeroR .zero)) .nil))
    have hGradeInner : HasType Z3 .zero .gradeTy :=
      .convCtx hZ3Eq (.zeroIntro Z3)
    have hCodInner : HasType (Z3.ext (.var 1) .zero) .univ .univ := by
      let Z4 := Z3.ext (.var 1) .zero
      have hZ4Eq : CtxEq Z4 (Z4.mul .zero) :=
        .cons (.symm (.mulZeroR .zero))
          (.cons (.symm (.mulZeroR .zero))
            (.cons (.symm (.mulZeroR .zero))
              (.cons (.symm (.mulZeroR .zero)) .nil)))
      exact .convCtx hZ4Eq (.univForm Z4)
    refine .convCtx ?_ (.piForm hDomInner hGradeInner hCodInner
      (.cons (.cons (.cons .nil))) (.cons (.cons (.cons .nil))))
    exact .cons grade_zero_add_three
      (.cons (.symm (.trans (.addZeroR _) (.addZeroR .one)))
        (.cons grade_zero_add_three .nil))
  refine .convCtx ?_ (.piForm hDomOuter hGradeOuter hInner
    (.cons (.cons .nil)) (.cons (.cons .nil)))
  exact .cons grade_two_split (.cons grade_zero_add_three .nil)

/-- The `Π`-type `Π(a : Type $ 0) -> B` itself is derivable in `ctx0` via `H = 1 + 1`. -/
theorem leakPi_wf :
    HasType ctx0 (.pi .univ .zero leakCodomain) .univ := by
  have hDom : HasType ctx0 .univ .univ :=
    .convCtx (.cons (.symm (.mulZeroR .zero)) .nil) (.univForm ctx0)
  have hGr : HasType ctx0 .zero .gradeTy :=
    .convCtx (.cons (.symm (.mulZeroR .zero)) .nil) (.zeroIntro ctx0)
  refine .convCtx (.cons grade_zero_add_three .nil) ?_
  exact .piForm hDom hGr leakCodomain_wf (.cons .nil) (.cons .nil)

/-- Typing of `leakFn : Π(a : Type $ 0) -> B` in `ctx0 = [z : Type $ 0]`. -/
theorem leakFn_typed :
    HasType ctx0 leakFn (.pi .univ .zero leakCodomain) := by
  -- 1. Outermost domain `Type : Type` and grade `0 : Grade` in `ctx0`
  have hDom0 : HasType ctx0 .univ .univ :=
    .convCtx (.cons (.symm (.mulZeroR .zero)) .nil) (.univForm ctx0)
  have hGr0 : HasType ctx0 .zero .gradeTy :=
    .convCtx (.cons (.symm (.mulZeroR .zero)) .nil) (.zeroIntro ctx0)
  -- 2. Context `ctxA = ctx0.ext .univ .zero = [a : Type $ 0, z : Type $ 0]`
  let ctxA : Ctx := ctx0.ext .univ .zero
  have hDom1 : HasType [{ ty := .univ, grade := .one }, { ty := .univ, grade := .zero }] (.var 0) .univ := by
    refine .convCtx (.cons (.refl .one) (.cons (.symm (.mulZeroR .zero)) .nil)) ?_
    exact .var (VarLookup.zero ctx0 .univ)
  have hGr1 : HasType ctxA .zero .gradeTy :=
    .convCtx (.cons (.symm (.mulZeroR .zero)) (.cons (.symm (.mulZeroR .zero)) .nil)) (.zeroIntro ctxA)
  -- 3. Context `ctxB = ctxA.ext (.var 0) .zero = [b : var 1 $ 0, a : Type $ 0, z : Type $ 0]`
  let ctxB : Ctx := ctxA.ext (.var 0) .zero
  have hDom2 :
      HasType [{ ty := .var 1, grade := .zero },
               { ty := .univ, grade := .one },
               { ty := .univ, grade := .zero }] (.var 1) .univ := by
    have hV : VarLookup ((ctx0.mul .zero).ext .univ .one |>.ext (.var 0) .zero) 1 .univ :=
      VarLookup.succ (.var 0) (VarLookup.zero ctx0 .univ)
    refine .convCtx ?_ (.var hV)
    exact .cons (.refl .zero) (.cons (.refl .one) (.cons (.symm (.mulZeroR .zero)) .nil))
  have hGr2 : HasType ctxB .zero .gradeTy :=
    .convCtx (.cons (.symm (.mulZeroR .zero))
      (.cons (.symm (.mulZeroR .zero))
        (.cons (.symm (.mulZeroR .zero)) .nil))) (.zeroIntro ctxB)
  -- 4. Context `ctxC = ctxB.ext (.var 1) .zero`
  let ctxC : Ctx := ctxB.ext (.var 1) .zero
  have hBody : HasType ctxC .univ .univ :=
    .convCtx (.cons (.symm (.mulZeroR .zero))
      (.cons (.symm (.mulZeroR .zero))
        (.cons (.symm (.mulZeroR .zero))
          (.cons (.symm (.mulZeroR .zero)) .nil)))) (.univForm ctxC)
  -- Assemble innermost `lam`: `λ(c : a $ 0) => Type` in `ctxB`
  have hLam2 : HasType ctxB (.lam (.var 1) .zero .univ) (.pi (.var 1) .zero .univ) := by
    refine .convCtx ?_ (.lamIntro hDom2 hGr2 hBody (.cons (.cons (.cons .nil))) (.cons (.cons (.cons .nil))))
    exact .cons grade_zero_mul_zero_3
      (.cons grade_zero_from_one_mul_zero
        (.cons grade_zero_mul_zero_3 .nil))
  -- Assemble middle `lam`: `λ(b : a $ 0) => ...` in `ctxA`
  have hLam1 : HasType ctxA (.lam (.var 0) .zero (.lam (.var 1) .zero .univ)) leakCodomain := by
    refine .convCtx ?_ (.lamIntro hDom1 hGr1 hLam2 (.cons (.cons .nil)) (.cons (.cons .nil)))
    exact .cons grade_zero_from_one_mul_zero (.cons grade_zero_mul_zero_3 .nil)
  -- Assemble outer `lam`: `λ(a : Type $ 0) => ...` in `ctx0`
  refine .convCtx (.cons grade_zero_mul_zero_3 .nil) ?_
  exact .lamIntro hDom0 hGr0 hLam1 (.cons .nil) (.cons .nil)

/-- Argument `z : Type` typed in `ctx1 = [z : Type $ 1]`. -/
theorem argZ_typed :
    HasType ctx1 (.var 0) .univ :=
  .var (VarLookup.zero [] .univ)

/-- **Theorem 1 (`pi_codomain_grade_leak`)**:
`appTerm = M(z)` has type `resTy = B{a := z}` under `ctx0 = [z : Type $ 0]`,
even though `M`'s codomain `B` uses `a` at grade `H = 1 + 1` (`leakPi_wf`) and
`resTy` contains two non-erased occurrences of `z`, while `ctx0` assigns `z`
grade `0`. -/
theorem pi_codomain_grade_leak :
    HasType ctx0 (.pi .univ .zero leakCodomain) .univ ∧
    HasType ctx0 appTerm resTy ∧
    ctxGradeAt ctx0 0 = 0 ∧
    countVar 0 resTy = 2 := by
  refine ⟨leakPi_wf, ?_, rfl, rfl⟩
  have hEq : CtxEq ctx0 [{ ty := .univ, grade := .add .zero (.mul .one .zero) }] := by
    refine .cons ?_ .nil
    apply GradeEq.symm
    exact GradeEq.trans (GradeEq.congAdd (.refl .zero) (.mulZeroR .one)) (.addZeroL .zero)
  exact .convCtx hEq (.appElim leakFn_typed argZ_typed (.cons .nil))

/-! ### Inversion and Refutation of Type Regularity -/

private theorem invert_var_grade {Γ : Ctx} {i : Nat} {T : Term}
    (h : HasType Γ (.var i) T) : ctxGradeAt Γ i = 1 := by
  generalize ht : Term.var i = tm at h
  induction h with
  | var hv =>
      cases ht
      exact hv.gradeAt_self
  | convCtx hEq _ ih =>
      rw [hEq.gradeAt]
      exact ih ht
  | _ => cases ht

private theorem invert_zero_grade {Γ : Ctx} {T : Term}
    (h : HasType Γ .zero T) (idx : Nat) : ctxGradeAt Γ idx = 0 := by
  generalize ht : Term.zero = tm at h
  induction h with
  | zeroIntro Γ₀ =>
      exact ctxGradeAt_mul_zero Γ₀ idx
  | convCtx hEq _ ih =>
      rw [hEq.gradeAt]
      exact ih ht
  | _ => cases ht

private theorem invert_univ_grade {Γ : Ctx} {T : Term}
    (h : HasType Γ .univ T) (idx : Nat) : ctxGradeAt Γ idx = 0 := by
  generalize ht : Term.univ = tm at h
  induction h with
  | univForm Γ₀ =>
      exact ctxGradeAt_mul_zero Γ₀ idx
  | convCtx hEq _ ih =>
      rw [hEq.gradeAt]
      exact ih ht
  | _ => cases ht

private theorem invert_inner_pi_grade {Γ : Ctx} {T : Term}
    (h : HasType Γ (.pi (.var 1) .zero .univ) T) : ctxGradeAt Γ 1 = 1 := by
  generalize ht : Term.pi (.var 1) .zero .univ = tm at h
  induction h with
  | @piForm Γ₁ Δ₁ Φ₁ _ _ _ _ _ _ hA hG hB hAdd₁ hAdd₂ =>
      cases ht
      have gA : ctxGradeAt Γ₁ 1 = 1 := invert_var_grade hA
      have gG : ctxGradeAt Δ₁ 1 = 0 := invert_zero_grade hG 1
      have gB : ctxGradeAt Φ₁ 1 = 0 := by
        have hUniv := invert_univ_grade hB 2
        rw [ctxGradeAt_ext_succ] at hUniv
        exact hUniv
      rw [hAdd₂.gradeAt, hAdd₁.gradeAt, gA, gG, gB]
  | convCtx hEq _ ih =>
      rw [hEq.gradeAt]
      exact ih ht
  | _ => cases ht

/-- Any context deriving `ctxT ⊢ resTy : T` must assign `z` (index `0`) a grade
whose semiring value is `2`. -/
theorem resTy_requires_grade_two {ctxT : Ctx} {T : Term}
    (h : HasType ctxT resTy T) : ctxGradeAt ctxT 0 = 2 := by
  rw [resTy_eq] at h
  generalize ht : Term.pi (.var 0) .zero (.pi (.var 1) .zero .univ) = tm at h
  induction h with
  | @piForm Γ₁ Δ₁ Φ₁ _ _ _ _ _ _ hA hG hB hAdd₁ hAdd₂ =>
      cases ht
      have gA : ctxGradeAt Γ₁ 0 = 1 := invert_var_grade hA
      have gG : ctxGradeAt Δ₁ 0 = 0 := invert_zero_grade hG 0
      have gB : ctxGradeAt Φ₁ 0 = 1 := by
        have hInner := invert_inner_pi_grade hB
        rw [ctxGradeAt_ext_succ] at hInner
        exact hInner
      rw [hAdd₂.gradeAt, hAdd₁.gradeAt, gA, gG, gB]
  | convCtx hEq _ ih =>
      rw [hEq.gradeAt]
      exact ih ht
  | _ => cases ht

/-- Pointwise grade ordering `ctx₁ ≤ ctx₂` under the semiring valuation: every
variable's grade in `ctx₁` is bounded by its grade in `ctx₂`. -/
def CtxLe (ctx₁ ctx₂ : Ctx) : Prop :=
  ∀ idx : Nat, ctxGradeAt ctx₁ idx ≤ ctxGradeAt ctx₂ idx

/-- **Theorem 2 (`regularity_refuted`)**:
Although `ctx0 ⊢ appTerm : resTy` holds (`pi_codomain_grade_leak`), there is
no context `ctxT` bounded by `ctx0` (`CtxLe ctxT ctx0`, i.e., assigning `z`
grade `≤ 0`) such that `ctxT ⊢ resTy : Type`. Consequently, type regularity
(`Γ ⊢ t : A ⟹ ∃ Γ' ≤ Γ, Γ' ⊢ A : Type`) fails in `graded_mltt.md`. -/
theorem regularity_refuted :
    HasType ctx0 appTerm resTy ∧
    ¬ ∃ ctxT : Ctx, CtxLe ctxT ctx0 ∧ HasType ctxT resTy .univ := by
  refine ⟨pi_codomain_grade_leak.2.1, ?_⟩
  rintro ⟨ctxT, hLe, hTy⟩
  have hTwo : ctxGradeAt ctxT 0 = 2 := resTy_requires_grade_two hTy
  have hZero : ctxGradeAt ctxT 0 ≤ 0 := hLe 0
  omega

end DisplayedSelf.Audit.GradedMLTT
