/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Functorial.IDesc
import DisplayedSelf.Functorial.Dilemma

/-!
# Induction-recursion: Tarski universe encodings and small IR

1. **Church-style Tarski signatures.** A boolean-dispatched carrier whose `false` branch is
   indexed by its `true` branch is equivalent to an ordinary two-sorted carrier `(Code, El)`.
   A signature with code formers but no clauses for `El` has models with `El` empty. A
   self-decoding code of the form `El a ≃ (El a → Bool)` contradicts Cantor. A code sort
   equivalent to `Type u` does not exist among models in `Type u`. A universe with a code for
   itself and `Π`-codes inhabits every code (Hurkens 1995), so it has no empty code.

2. **Dybjer–Setzer codes** (`IRCode D`, Dybjer & Setzer 1999): algebras over decoded
   families, and the equivalence of initiality with unique displayed sections.

3. **Small induction-recursion** (Hancock, McBride, Ghani, Malatesta & Altenkirch 2013):
   displaying the inductive sort over its own decoding turns every code into an indexed
   container over `D`. Over finite index types the container is an `IDesc` family.

4. **Stratified Tarski universes** closed under `Σ`, `Π` and the previous universe, as an
   instance of the construction at `D := Type l`.
-/

namespace DisplayedSelf.Functorial.IndRec

open DisplayedSelf.Functorial.Desc (BaseCode evalBase Equiv)
open DisplayedSelf.Functorial.IDesc (IDesc IFam IInterp IMu ifmap foldIMu foldIMu_beta
  foldIMu_unique)

universe u v w w₁ w₂ w₃ z

/-! ## 1. Church-style Tarski signatures -/

/-! ### 1.1 The boolean-dispatched carrier -/

/-- The index of the dispatched carrier: nothing at `true`, a code at `false`. -/
def PackedIdx (head : Nat → Type u) (l : Nat) : Bool → Type u
  | true => PUnit
  | false => head l

/-- A single family `C l b x` whose index type at `b = false` is its own value at `b = true`.
The self-reference is expressed by naming the `true` stratum and requiring `C` to agree. -/
structure BoolPackedCarrier : Type (u + 1) where
  head : Nat → Type u
  C : (l : Nat) → (b : Bool) → PackedIdx head l b → Type u
  head_eq : ∀ l, C l true PUnit.unit = head l

/-- The two-sorted carrier of codes and their elements. -/
structure TwoSortedCarrier : Type (u + 1) where
  Code : Nat → Type u
  El : (l : Nat) → Code l → Type u

/-- The canonical dispatched family over a two-sorted carrier. -/
def TwoSortedCarrier.pack (T : TwoSortedCarrier.{u}) : BoolPackedCarrier.{u} where
  head := T.Code
  C l b := match b with
    | true => fun _ => T.Code l
    | false => fun a => T.El l a
  head_eq _ := rfl

def BoolPackedCarrier.unpack (P : BoolPackedCarrier.{u}) : TwoSortedCarrier.{u} :=
  ⟨P.head, fun l a => P.C l false a⟩

private theorem dispatch_eta (head : Nat → Type u)
    (C : (l : Nat) → (b : Bool) → PackedIdx head l b → Type u)
    (h : ∀ l, C l true PUnit.unit = head l) :
    ∃ E : (l : Nat) → head l → Type u, C = (TwoSortedCarrier.pack ⟨head, E⟩).C := by
  refine ⟨fun l a => C l false a, ?_⟩
  funext l b
  cases b with
  | false => rfl
  | true => exact funext fun _ => h l

theorem BoolPackedCarrier.pack_unpack (P : BoolPackedCarrier.{u}) : P.unpack.pack = P := by
  obtain ⟨head, C, h⟩ := P
  obtain ⟨E, hC⟩ := dispatch_eta head C h
  subst hC
  rfl

def boolPackedCarrier_equiv_twoSorted : Equiv BoolPackedCarrier.{u} TwoSortedCarrier.{u} :=
  ⟨BoolPackedCarrier.unpack, TwoSortedCarrier.pack, BoolPackedCarrier.pack_unpack, fun _ => rfl⟩

/-- Algebras of the signature `(u, p)` on a two-sorted carrier. No clause mentions the
inhabitants of `El`; they are only the domain of the family argument of `p`. -/
structure PartialTarskiAlg : Type (u + 1) where
  Code : Nat → Type u
  El : (l : Nat) → Code l → Type u
  u : (l : Nat) → Code (1 + l)
  p : (l : Nat) → (A : Code l) → (El l A → Code l) → Code l

abbrev TwoSortedAlg := PartialTarskiAlg

/-- Algebras of the same signature on the dispatched carrier. -/
structure BoolPackedAlg : Type (u + 1) where
  carrier : BoolPackedCarrier.{u}
  u : (l : Nat) → carrier.C (1 + l) true PUnit.unit
  p : (l : Nat) → (A : carrier.C l true PUnit.unit) →
    (carrier.C l false (cast (carrier.head_eq l) A) → carrier.C l true PUnit.unit) →
    carrier.C l true PUnit.unit

def BoolPackedAlg.unpack (P : BoolPackedAlg.{u}) : TwoSortedAlg.{u} :=
  match P with
  | ⟨⟨head, C, h⟩, cu, cp⟩ =>
    { Code := head
      El := fun l a => C l false a
      u := fun l => cast (h (1 + l)) (cu l)
      p := fun l A B =>
        cast (h l) (cp l (cast (h l).symm A) fun x =>
          cast (h l).symm (B (cast (by
            have e : cast (h l) (cast (h l).symm A) = A := by
              simp only [cast_cast, cast_eq]
            exact congrArg (C l false) e) x))) }

def TwoSortedAlg.pack (T : TwoSortedAlg.{u}) : BoolPackedAlg.{u} :=
  ⟨TwoSortedCarrier.pack ⟨T.Code, T.El⟩, T.u, T.p⟩

theorem BoolPackedAlg.pack_unpack (P : BoolPackedAlg.{u}) : TwoSortedAlg.pack P.unpack = P := by
  obtain ⟨⟨head, C, h⟩, cu, cp⟩ := P
  obtain ⟨E, hC⟩ := dispatch_eta head C h
  subst hC
  rfl

/-- The height-two boolean self-reference is a packing of the two-sorted signature: algebras
of the dispatched presentation and of the `(Code, El)` presentation are equivalent. -/
def boolPackedAlg_equiv_twoSortedAlg : Equiv BoolPackedAlg.{u} TwoSortedAlg.{u} :=
  ⟨BoolPackedAlg.unpack, TwoSortedAlg.pack, BoolPackedAlg.pack_unpack, fun _ => rfl⟩

/-! ### 1.2 Unconstrained `El` -/

/-- Codes with a unary shadow of `p`, with no decoding at all. -/
structure CodeAlg : Type (u + 1) where
  Code : Nat → Type u
  u₀ : (l : Nat) → Code (1 + l)
  p₀ : (l : Nat) → Code l → Code l

/-- Every code-only algebra is a model of the Tarski signature with `El` empty. -/
def CodeAlg.lift (N : CodeAlg.{u}) : PartialTarskiAlg.{u} where
  Code := N.Code
  El _ _ := PEmpty
  u := N.u₀
  p l A _ := N.p₀ l A

/-- The Church encoding of the signature. It quantifies over all algebras in `Type u` and so
itself lives in `Type (u + 1)`. -/
def ChurchTarski (l : Nat) : Type (u + 1) :=
  (M : PartialTarskiAlg.{u}) → M.Code l

def ChurchTarski.univ (l : Nat) : ChurchTarski.{u} (1 + l) := fun M => M.u l

def ChurchTarski.pi (l : Nat) (A : ChurchTarski.{u} l)
    (B : (M : PartialTarskiAlg.{u}) → M.El l (A M) → M.Code l) : ChurchTarski.{u} l :=
  fun M => M.p l (A M) (B M)

/-- In a lifted model the family argument of `p` ranges over an empty type, so any two
families are equal and no Church term built with `p` can observe which one was supplied. -/
theorem unconstrained_el_collapses_pi_codomain (N : CodeAlg.{u}) (l : Nat)
    (A : ChurchTarski.{u} l)
    (B₁ B₂ : (M : PartialTarskiAlg.{u}) → M.El l (A M) → M.Code l) :
    B₁ N.lift = B₂ N.lift ∧
      ChurchTarski.pi l A B₁ N.lift = ChurchTarski.pi l A B₂ N.lift := by
  have h : B₁ N.lift = B₂ N.lift := funext fun x => PEmpty.elim x
  exact ⟨h, congrArg (N.lift.p l (A N.lift)) h⟩

/-- Other models of the same signature do observe the family. The collapse above is therefore
a failure of the signature to force `El` to be populated, not a property of every model. -/
theorem partialTarski_some_model_observes_family :
    ∃ (M : PartialTarskiAlg.{0}) (A : M.Code 0) (B₁ B₂ : M.El 0 A → M.Code 0),
      M.p 0 A B₁ ≠ M.p 0 A B₂ :=
  ⟨⟨fun _ => Bool, fun _ _ => Unit, fun _ => false, fun _ _ B => B ()⟩,
    false, fun _ => false, fun _ => true, Bool.false_ne_true⟩

/-- There is no closed code at level `0`: neither former produces one from nothing. -/
theorem churchTarski_zero_empty (c : ChurchTarski.{0} 0) : False :=
  let Code : Nat → Type := fun n => match n with
    | 0 => PEmpty
    | _ + 1 => PUnit
  let M : PartialTarskiAlg.{0} :=
    { Code := Code
      El := fun _ _ => PEmpty
      u := fun l => by
        rw [Nat.add_comm]
        exact PUnit.unit
      p := fun _ A _ => A }
  PEmpty.elim (c M)

/-- A single unstratified code whose elements are its own boolean predicates is
contradictory, by Cantor's diagonal. -/
theorem symmetric_el_pi_contradiction {Code : Type u} (El : Code → Type v) (a₀ : Code)
    (e : Equiv (El a₀) (El a₀ → Bool)) : False := by
  obtain ⟨f, hf⟩ := Dilemma.diagonal_escape (A := El a₀) (X := El a₀) (Y := Bool)
    some (fun a => ⟨a, rfl⟩) false not (fun b => by cases b <;> decide) e.toFun
  exact hf (e.invFun f) (e.right_inv f)

/-! ### 1.3 Large elimination and self-universes -/

/-- No type in `Type u` is equivalent to `Type u`. -/
theorem no_small_equiv_type (T : Type u) (e : Equiv T (Type u)) : False := by
  let X : Type u := (t : T) × e.toFun t
  have embed : ∀ (Y : Type u), Y = (X → Prop) → ∀ t, e.toFun t = Y →
      ∃ f : (X → Prop) → X, ∀ s₁ s₂, f s₁ = f s₂ → s₁ = s₂ := by
    intro Y hY t ht
    have h : e.toFun t = (X → Prop) := ht.trans hY
    refine ⟨fun s => ⟨t, cast h.symm s⟩, fun s₁ s₂ eq => ?_⟩
    have := congrArg (cast h) (eq_of_heq (Sigma.mk.inj eq).2)
    simpa only [cast_cast, cast_eq] using this
  obtain ⟨f, inj⟩ := embed (X → Prop) rfl (e.invFun (X → Prop)) (e.right_inv _)
  let diag : X → Prop := fun x => ∃ s, f s = x ∧ ¬ s x
  have no : ¬ diag (f diag) := fun hd => by
    obtain ⟨s, eq, ns⟩ := hd
    cases inj s diag eq
    exact ns ⟨_, eq, ns⟩
  exact no ⟨diag, rfl, no⟩

/-- Large elimination into `Type u` is a model of the signature one universe up. -/
def largeElimModel : PartialTarskiAlg.{u + 1} where
  Code _ := Type u
  El _ A := ULift.{u + 1} A
  u _ := PUnit
  p _ A B := (a : A) → B ⟨a⟩

/-- Decoding a Church code is available only for the encoding instantiated at `u + 1`,
which lives in `Type (u + 2)`. -/
def churchDecode {l : Nat} (c : ChurchTarski.{u + 1} l) : Type u := c largeElimModel

/-- **Predicative obstruction.** No model of the signature in `Type u` has a code sort
equivalent to `Type u`, so `largeElimModel` cannot be presented at the level of the codes
quantified over by `ChurchTarski.{u}`. -/
theorem predicative_church_tarski_obstruction (M : PartialTarskiAlg.{u}) (l : Nat)
    (e : Equiv (M.Code l) (Type u)) : False :=
  no_small_equiv_type (M.Code l) e

/-- A Tarski universe containing a code for itself and closed under `Π`. -/
structure SelfTarski : Type (max (u + 1) (v + 1)) where
  U : Type u
  El : U → Type v
  uSelf : U
  selfEquiv : Equiv (El uSelf) U
  pi : (A : U) → (El A → U) → U
  piEquiv : (A : U) → (B : El A → U) → Equiv (El (pi A B)) ((a : El A) → El (B a))

namespace SelfTarski

variable (T : SelfTarski.{u, v})

def arr (A B : T.U) : T.U := T.pi A fun _ => B

def lam {A : T.U} {B : T.El A → T.U} (f : (a : T.El A) → T.El (B a)) : T.El (T.pi A B) :=
  (T.piEquiv A B).invFun f

def app {A : T.U} {B : T.El A → T.U} (t : T.El (T.pi A B)) (a : T.El A) : T.El (B a) :=
  (T.piEquiv A B).toFun t a

theorem app_lam {A : T.U} {B : T.El A → T.U} (f : (a : T.El A) → T.El (B a)) (a : T.El A) :
    T.app (T.lam f) a = f a :=
  congrFun ((T.piEquiv A B).right_inv f) a

def conv {A B : T.U} (h : A = B) (a : T.El A) : T.El B := cast (congrArg T.El h) a

/-- Quantification over all codes is again a code. -/
def all (B : T.U → T.U) : T.U := T.pi T.uSelf fun x => B (T.selfEquiv.toFun x)

def gen {B : T.U → T.U} (f : (X : T.U) → T.El (B X)) : T.El (T.all B) :=
  T.lam fun x => f (T.selfEquiv.toFun x)

def inst {B : T.U → T.U} (t : T.El (T.all B)) (X : T.U) : T.El (B X) :=
  T.conv (congrArg B (T.selfEquiv.right_inv X)) (T.app t (T.selfEquiv.invFun X))

theorem inst_gen {B : T.U → T.U} (f : (X : T.U) → T.El (B X)) (X : T.U) :
    T.inst (T.gen f) X = f X := by
  have natural : ∀ {Y : T.U} (h : Y = X), T.conv (congrArg B h) (f Y) = f X := by
    intro Y h
    subst h
    rfl
  unfold inst gen
  rw [T.app_lam]
  exact natural (T.selfEquiv.right_inv X)

/-- The code of predicates on `A`. -/
def pow (A : T.U) : T.U := T.arr A T.uSelf

def mem {A : T.U} (S : T.El (T.pow A)) (a : T.El A) : T.U := T.selfEquiv.toFun (T.app S a)

def sep {A : T.U} (φ : T.El A → T.U) : T.El (T.pow A) :=
  T.lam fun a => T.selfEquiv.invFun (φ a)

theorem mem_sep {A : T.U} (φ : T.El A → T.U) (a : T.El A) : T.mem (T.sep φ) a = φ a :=
  (congrArg T.selfEquiv.toFun (T.app_lam _ a)).trans (T.selfEquiv.right_inv _)

/-! Hurkens, *A simplification of Girard's paradox* (1995). -/

def paradoxCode : T.U :=
  T.all fun X => T.arr (T.arr (T.pow (T.pow X)) X) (T.pow (T.pow X))

def tauBody (t : T.El (T.pow (T.pow T.paradoxCode))) (X : T.U)
    (f : T.El (T.arr (T.pow (T.pow X)) X)) : T.El (T.pow (T.pow X)) :=
  T.sep fun p => T.mem t (T.sep fun x => T.mem p (T.app f (T.app (T.inst x X) f)))

def tau (t : T.El (T.pow (T.pow T.paradoxCode))) : T.El T.paradoxCode :=
  T.gen fun X => T.lam (T.tauBody t X)

def sig (s : T.El T.paradoxCode) : T.El (T.pow (T.pow T.paradoxCode)) :=
  T.app (T.inst s T.paradoxCode) (T.lam T.tau)

def shift (p : T.El (T.pow T.paradoxCode)) : T.El (T.pow T.paradoxCode) :=
  T.sep fun x => T.mem p (T.tau (T.sig x))

theorem sig_tau (t : T.El (T.pow (T.pow T.paradoxCode))) :
    T.sig (T.tau t) = T.sep fun p => T.mem t (T.shift p) := by
  have h : T.inst (T.tau t) T.paradoxCode = T.lam (T.tauBody t T.paradoxCode) :=
    T.inst_gen (fun X => T.lam (T.tauBody t X)) T.paradoxCode
  refine (congrArg (fun g => T.app g (T.lam T.tau)) h).trans ((T.app_lam _ _).trans ?_)
  exact congrArg T.sep (funext fun p => congrArg (fun q => T.mem t (T.sep q))
    (funext fun x => congrArg (T.mem p) (T.app_lam T.tau (T.sig x))))

theorem mem_sig_tau (t : T.El (T.pow (T.pow T.paradoxCode))) (p : T.El (T.pow T.paradoxCode)) :
    T.mem (T.sig (T.tau t)) p = T.mem t (T.shift p) :=
  (congrArg (fun S => T.mem S p) (T.sig_tau t)).trans (T.mem_sep _ p)

def inductiveCode (p : T.El (T.pow T.paradoxCode)) : T.U :=
  T.pi T.paradoxCode fun x => T.arr (T.mem (T.sig x) p) (T.mem p x)

def reachCode (y : T.El T.paradoxCode) : T.U :=
  T.pi (T.pow T.paradoxCode) fun p => T.arr (T.mem (T.sig y) p) (T.mem p (T.tau (T.sig y)))

def omega : T.El T.paradoxCode := T.tau (T.sep T.inductiveCode)

theorem mem_sig_omega (p : T.El (T.pow T.paradoxCode)) :
    T.mem (T.sig T.omega) p = T.inductiveCode (T.shift p) :=
  (T.mem_sig_tau _ p).trans (T.mem_sep _ _)

def omegaMem (p : T.El (T.pow T.paradoxCode)) (h : T.El (T.inductiveCode p)) :
    T.El (T.mem p T.omega) :=
  T.app (T.app h T.omega) <| T.conv (T.mem_sig_omega p).symm <|
    T.lam fun x => T.lam fun m =>
      T.conv (T.mem_sep _ x).symm <|
        T.app (T.app h (T.tau (T.sig x))) (T.conv (T.mem_sig_tau (T.sig x) p).symm m)

def omegaReach : T.El (T.reachCode T.omega) :=
  T.lam fun p => T.lam fun m =>
    T.conv (T.mem_sep _ T.omega) (T.omegaMem (T.shift p) (T.conv (T.mem_sig_omega p) m))

def omegaRefute (bot : T.U) : T.El (T.arr (T.reachCode T.omega) bot) :=
  let escaped : T.El (T.pow T.paradoxCode) := T.sep fun y => T.arr (T.reachCode y) bot
  T.conv (T.mem_sep _ T.omega) <| T.omegaMem escaped <|
    T.lam fun x => T.lam fun m =>
      T.conv (T.mem_sep _ x).symm <| T.lam fun r =>
        T.app (T.conv (T.mem_sep _ (T.tau (T.sig x))) (T.app (T.app r escaped) m)) <|
          T.lam fun p => T.lam fun n =>
            T.conv (T.mem_sep _ (T.tau (T.sig x)))
              (T.app (T.app r (T.shift p)) (T.conv (T.mem_sig_tau (T.sig x) p) n))

/-- **Hurkens's paradox.** A universe with a self-code and `Π`-codes inhabits every code. -/
def inhabit (A : T.U) : T.El A := T.app (T.omegaRefute A) T.omegaReach

end SelfTarski

/-- **No unstratified Tarski self-universe.** `Π`-closure and a self-code are incompatible
with an empty code. Neither `Σ`-codes nor well-founded trees are needed. -/
theorem no_unstratified_tarski_self_universe (T : SelfTarski.{u, v}) (bot : T.U)
    (empty : T.El bot → False) : False :=
  empty (T.inhabit bot)

/-- The empty code is essential: the one-element universe has a self-code and `Π`-codes. -/
def SelfTarski.trivial : SelfTarski.{0, 0} where
  U := Unit
  El _ := Unit
  uSelf := ()
  selfEquiv := ⟨id, id, fun _ => rfl, fun _ => rfl⟩
  pi _ _ := ()
  piEquiv _ _ := ⟨fun _ _ => (), fun _ => (), fun _ => rfl, fun _ => rfl⟩

/-! ## 2. Dybjer–Setzer codes and their algebras -/

/-- Codes for inductive-recursive definitions with decoding into `D`:
a finished node with its decoding, a non-recursive field, or an `A`-indexed family of
recursive children whose decodings determine the rest of the code. -/
inductive IRCode (D : Type u) : Type (max u v + 1) where
  | iota (d : D) : IRCode D
  | sigma (A : Type v) (f : A → IRCode D) : IRCode D
  | delta (A : Type v) (k : (A → D) → IRCode D) : IRCode D

variable {D : Type u}

/-- A type equipped with a decoding into `D`. -/
abbrev Fam (D : Type u) : Type (max u (w + 1)) := (X : Type w) × (X → D)

/-- The shapes of one layer over a decoded family. -/
def InterpIR : IRCode.{u, v} D → (X : Type w) → (X → D) → Type (max v w)
  | .iota _, _, _ => PUnit
  | .sigma A f, X, dec => (a : A) × InterpIR (f a) X dec
  | .delta A k, X, dec => (g : A → X) × InterpIR (k fun a => dec (g a)) X dec

/-- The decoding of one layer. -/
def decodeIR : (γ : IRCode.{u, v} D) → {X : Type w} → (dec : X → D) → InterpIR γ X dec → D
  | .iota d, _, _, _ => d
  | .sigma _ f, _, dec, ⟨a, r⟩ => decodeIR (f a) dec r
  | .delta _ k, _, dec, ⟨g, r⟩ => decodeIR (k fun a => dec (g a)) dec r

/-- The action of a code on a map along which the source decoding is the composite. -/
def irMapStrict : (γ : IRCode.{u, v} D) → {X : Type w₁} → {Y : Type w₂} → (h : X → Y) →
    (dec : Y → D) → InterpIR γ X (fun x => dec (h x)) → InterpIR γ Y dec
  | .iota _, _, _, _, _, _ => ⟨⟩
  | .sigma _ f, _, _, h, dec, ⟨a, r⟩ => ⟨a, irMapStrict (f a) h dec r⟩
  | .delta _ k, _, _, h, dec, ⟨g, r⟩ =>
      ⟨fun a => h (g a), irMapStrict (k fun a => dec (h (g a))) h dec r⟩

theorem decodeIR_irMapStrict (γ : IRCode.{u, v} D) {X : Type w₁} {Y : Type w₂} (h : X → Y)
    (dec : Y → D) (xs : InterpIR γ X (fun x => dec (h x))) :
    decodeIR γ dec (irMapStrict γ h dec xs) = decodeIR γ (fun x => dec (h x)) xs := by
  induction γ with
  | iota d => rfl
  | sigma A f ih => exact ih xs.1 xs.2
  | delta A k ih => exact ih _ xs.2

theorem irMapStrict_id (γ : IRCode.{u, v} D) {X : Type w} (dec : X → D)
    (xs : InterpIR γ X dec) : irMapStrict γ id dec xs = xs := by
  induction γ with
  | iota d => rfl
  | sigma A f ih => exact congrArg (Sigma.mk xs.1) (ih xs.1 xs.2)
  | delta A k ih => exact congrArg (Sigma.mk xs.1) (ih _ xs.2)

theorem irMapStrict_comp (γ : IRCode.{u, v} D) {X : Type w₁} {Y : Type w₂} {Z : Type w₃}
    (g : Y → Z) (f : X → Y) (dec : Z → D) (xs : InterpIR γ X (fun x => dec (g (f x)))) :
    irMapStrict γ g dec (irMapStrict γ f (fun y => dec (g y)) xs) =
      irMapStrict γ (fun x => g (f x)) dec xs := by
  induction γ with
  | iota d => rfl
  | sigma A _ ih => exact congrArg (Sigma.mk xs.1) (ih xs.1 xs.2)
  | delta A _ ih => exact congrArg (Sigma.mk (fun a => g (f (xs.1 a)))) (ih _ xs.2)

/-- The action of a code on a map commuting with the decodings. -/
def irMap (γ : IRCode.{u, v} D) {X : Type w₁} {Y : Type w₂} {decX : X → D} {decY : Y → D}
    (h : X → Y) (hd : ∀ x, decY (h x) = decX x) (xs : InterpIR γ X decX) : InterpIR γ Y decY :=
  irMapStrict γ h decY (cast (congrArg (InterpIR γ X) (funext hd).symm) xs)

theorem decodeIR_irMap (γ : IRCode.{u, v} D) {X : Type w₁} {Y : Type w₂} {decX : X → D}
    {decY : Y → D} (h : X → Y) (hd : ∀ x, decY (h x) = decX x) (xs : InterpIR γ X decX) :
    decodeIR γ decY (irMap γ h hd xs) = decodeIR γ decX xs := by
  have e : decX = fun x => decY (h x) := (funext hd).symm
  subst e
  exact decodeIR_irMapStrict γ h decY xs

theorem irMap_comp (γ : IRCode.{u, v} D) {X : Type w₁} {Y : Type w₂} {Z : Type w₃}
    {decX : X → D} {decY : Y → D} {decZ : Z → D}
    (g : Y → Z) (hg : ∀ y, decZ (g y) = decY y) (f : X → Y) (hf : ∀ x, decY (f x) = decX x)
    (xs : InterpIR γ X decX) :
    irMap γ g hg (irMap γ f hf xs) =
      irMap γ (fun x => g (f x)) (fun x => (hg (f x)).trans (hf x)) xs := by
  have eY : decY = fun y => decZ (g y) := (funext hg).symm
  subst eY
  have eX : decX = fun x => decZ (g (f x)) := (funext hf).symm
  subst eX
  exact irMapStrict_comp γ g f decZ xs

/-- An algebra of a code: a decoded family closed under one layer, compatibly with decoding. -/
structure IRAlgebra (γ : IRCode.{u, v} D) : Type (max u v (w + 1)) where
  carrier : Type w
  dec : carrier → D
  step : InterpIR γ carrier dec → carrier
  dec_step : ∀ xs, dec (step xs) = decodeIR γ dec xs

structure IRHom {γ : IRCode.{u, v} D} (A : IRAlgebra.{u, v, w₁} γ)
    (B : IRAlgebra.{u, v, w₂} γ) : Type (max w₁ w₂) where
  toFun : A.carrier → B.carrier
  dec_comm : ∀ x, B.dec (toFun x) = A.dec x
  map_step : ∀ xs, toFun (A.step xs) = B.step (irMap γ toFun dec_comm xs)

@[ext] theorem IRHom.ext {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w₁} γ}
    {B : IRAlgebra.{u, v, w₂} γ} {f g : IRHom A B} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk tf _ _ =>
    cases g with
    | mk tg _ _ =>
      have e : tf = tg := funext h
      subst e
      rfl

def IRHom.id {γ : IRCode.{u, v} D} (A : IRAlgebra.{u, v, w} γ) : IRHom A A where
  toFun x := x
  dec_comm _ := rfl
  map_step xs := (congrArg A.step (irMapStrict_id γ A.dec xs)).symm

def IRHom.comp {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w₁} γ}
    {B : IRAlgebra.{u, v, w₂} γ} {C : IRAlgebra.{u, v, w₃} γ} (g : IRHom B C) (f : IRHom A B) :
    IRHom A C where
  toFun x := g.toFun (f.toFun x)
  dec_comm x := (g.dec_comm _).trans (f.dec_comm x)
  map_step xs :=
    (congrArg g.toFun (f.map_step xs)).trans <| (g.map_step _).trans <|
      congrArg C.step (irMap_comp γ _ _ _ _ xs)

structure IRIsInitial {γ : IRCode.{u, v} D} (A : IRAlgebra.{u, v, w} γ) :
    Type (max u v (w + 1)) where
  fold (B : IRAlgebra.{u, v, w} γ) : IRHom A B
  unique (B : IRAlgebra.{u, v, w} γ) (h : IRHom A B) : h = fold B

@[ext] theorem IRIsInitial.ext {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    {i j : IRIsInitial A} (h : ∀ B, i.fold B = j.fold B) : i = j := by
  cases i with
  | mk f _ =>
    cases j with
    | mk g _ =>
      have e : f = g := funext h
      subst e
      rfl

/-- Initial algebras have equivalent carriers. -/
def IRIsInitial.carrierEquiv {γ : IRCode.{u, v} D} {A B : IRAlgebra.{u, v, w} γ}
    (hA : IRIsInitial A) (hB : IRIsInitial B) : Equiv A.carrier B.carrier where
  toFun := (hA.fold B).toFun
  invFun := (hB.fold A).toFun
  left_inv x := congrArg (fun h : IRHom A A => h.toFun x)
    ((hA.unique A ((hB.fold A).comp (hA.fold B))).trans (hA.unique A (IRHom.id A)).symm)
  right_inv x := congrArg (fun h : IRHom B B => h.toFun x)
    ((hB.unique B ((hA.fold B).comp (hB.fold A))).trans (hB.unique B (IRHom.id B)).symm)

/-- A displayed algebra over the total-space lifting. The total space decodes through the
first projection. -/
structure IRDisplayedAlgebra {γ : IRCode.{u, v} D} (A : IRAlgebra.{u, v, w} γ) :
    Type (max u v (w + 1)) where
  Fiber : A.carrier → Type w
  dstep : (xs : InterpIR γ A.carrier A.dec) →
    { ys : InterpIR γ ((x : A.carrier) × Fiber x) (fun p => A.dec p.1) //
        irMapStrict γ Sigma.fst A.dec ys = xs } →
    Fiber (A.step xs)

def irSectionLayer {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ} {P : A.carrier → Type w}
    (s : (x : A.carrier) → P x) (xs : InterpIR γ A.carrier A.dec) :
    { ys : InterpIR γ ((x : A.carrier) × P x) (fun p => A.dec p.1) //
        irMapStrict γ Sigma.fst A.dec ys = xs } :=
  ⟨irMapStrict γ (fun x => ⟨x, s x⟩) (fun p : (x : A.carrier) × P x => A.dec p.1) xs,
    (irMapStrict_comp γ Sigma.fst (fun x => ⟨x, s x⟩) A.dec xs).trans (irMapStrict_id γ A.dec xs)⟩

structure IRSection {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    (disp : IRDisplayedAlgebra A) : Type w where
  app : (x : A.carrier) → disp.Fiber x
  comm : ∀ xs, app (A.step xs) = disp.dstep xs (irSectionLayer app xs)

@[ext] theorem IRSection.ext {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    {disp : IRDisplayedAlgebra A} {s t : IRSection disp} (h : ∀ x, s.app x = t.app x) : s = t := by
  cases s with
  | mk f _ =>
    cases t with
    | mk g _ =>
      have e : f = g := funext h
      subst e
      rfl

/-- The algebra on the total space of a displayed algebra. -/
def IRDisplayedAlgebra.total {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    (disp : IRDisplayedAlgebra A) : IRAlgebra.{u, v, w} γ where
  carrier := (x : A.carrier) × disp.Fiber x
  dec p := A.dec p.1
  step ys := ⟨A.step (irMapStrict γ Sigma.fst A.dec ys), disp.dstep _ ⟨ys, rfl⟩⟩
  dec_step ys := (A.dec_step _).trans (decodeIR_irMapStrict γ Sigma.fst A.dec ys)

private theorem IRDisplayedAlgebra.total_step {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    (disp : IRDisplayedAlgebra A)
    (ys : InterpIR γ ((x : A.carrier) × disp.Fiber x) (fun p => A.dec p.1))
    {xs : InterpIR γ A.carrier A.dec} (h : irMapStrict γ Sigma.fst A.dec ys = xs) :
    disp.total.step ys = ⟨A.step xs, disp.dstep xs ⟨ys, h⟩⟩ := by
  cases h
  rfl

private theorem sigma_transport_eta {A : Type u} {P : A → Type v}
    (p : (x : A) × P x) {a : A} (e : p.1 = a) :
    (⟨a, e ▸ p.2⟩ : (x : A) × P x) = p := by
  cases p; dsimp at e; cases e; rfl

/-- A homomorphism into the total space of the form `x ↦ (x, s x)` is exactly a section. -/
private theorem comm_of_totalHom {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    {disp : IRDisplayedAlgebra A} (s : (x : A.carrier) → disp.Fiber x) (f : IRHom A disp.total)
    (hf : f.toFun = fun x => ⟨x, s x⟩) (xs : InterpIR γ A.carrier A.dec) :
    s (A.step xs) = disp.dstep xs (irSectionLayer s xs) := by
  obtain ⟨tf, hd, hs⟩ := f
  dsimp only at hf
  subst hf
  have h := (hs xs).trans (disp.total_step _ (irSectionLayer s xs).2)
  exact eq_of_heq (Sigma.mk.inj h).2

private def totalHom_of_section {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    {disp : IRDisplayedAlgebra A} (t : IRSection disp) : IRHom A disp.total where
  toFun x := ⟨x, t.app x⟩
  dec_comm _ := rfl
  map_step xs :=
    (congrArg (fun y => (⟨A.step xs, y⟩ : (x : A.carrier) × disp.Fiber x)) (t.comm xs)).trans
      (disp.total_step _ (irSectionLayer t.app xs).2).symm

def irInitiality_implies_displayed_sections {γ : IRCode.{u, v} D}
    {A : IRAlgebra.{u, v, w} γ} (init : IRIsInitial A) (disp : IRDisplayedAlgebra A) :
    { s : IRSection disp // ∀ t : IRSection disp, t = s } :=
  let h : IRHom A disp.total := init.fold disp.total
  let proj : IRHom A A :=
    { toFun := fun x => (h.toFun x).1
      dec_comm := h.dec_comm
      map_step := fun xs =>
        (congrArg Sigma.fst (h.map_step xs)).trans <|
          congrArg A.step (irMap_comp γ (decZ := A.dec)
            (decY := fun p : (x : A.carrier) × disp.Fiber x => A.dec p.1)
            (fun p => p.1) (fun _ => rfl) h.toFun h.dec_comm xs) }
  have baseEq : ∀ x, (h.toFun x).1 = x := fun x =>
    congrArg (fun k : IRHom A A => k.toFun x)
      ((init.unique A proj).trans (init.unique A (IRHom.id A)).symm)
  let app : (x : A.carrier) → disp.Fiber x := fun x => baseEq x ▸ (h.toFun x).2
  have hPair : h.toFun = fun x => ⟨x, app x⟩ :=
    funext fun x => (sigma_transport_eta (h.toFun x) (baseEq x)).symm
  let sec : IRSection disp := ⟨app, comm_of_totalHom app h hPair⟩
  ⟨sec, fun t => IRSection.ext fun x => by
    have e : totalHom_of_section t = h := init.unique disp.total _
    have hx := (congrArg (fun k : IRHom A disp.total => k.toFun x) e).trans (congrFun hPair x)
    exact eq_of_heq (Sigma.mk.inj hx).2⟩

/-- The displayed algebra whose sections are the homomorphisms into `B`. -/
def irConstDisplayed {γ : IRCode.{u, v} D} (A B : IRAlgebra.{u, v, w} γ) :
    IRDisplayedAlgebra A where
  Fiber x := { b : B.carrier // B.dec b = A.dec x }
  dstep xs ys :=
    ⟨B.step (irMap γ (decX := fun p : (x : A.carrier) × { b : B.carrier // B.dec b = A.dec x } =>
        A.dec p.1) (fun p => p.2.1) (fun p => p.2.2) ys.1),
      (B.dec_step _).trans <| (decodeIR_irMap γ _ _ _).trans <|
        (decodeIR_irMapStrict γ Sigma.fst A.dec ys.1).symm.trans <|
          (congrArg (decodeIR γ A.dec) ys.2).trans (A.dec_step xs).symm⟩

private theorem irConstDisplayed_step {γ : IRCode.{u, v} D} (A B : IRAlgebra.{u, v, w} γ)
    (s : (x : A.carrier) → (irConstDisplayed A B).Fiber x) (xs : InterpIR γ A.carrier A.dec) :
    Subtype.val (p := fun b => B.dec b = A.dec (A.step xs))
        ((irConstDisplayed A B).dstep xs (irSectionLayer s xs)) =
      B.step (irMap γ (decX := A.dec) (decY := B.dec)
        (fun x => Subtype.val (p := fun b => B.dec b = A.dec x) (s x))
        (fun x => Subtype.property (p := fun b => B.dec b = A.dec x) (s x)) xs) :=
  congrArg B.step (irMap_comp γ (decZ := B.dec)
    (decY := fun p : (x : A.carrier) × { b : B.carrier // B.dec b = A.dec x } => A.dec p.1)
    (fun p => p.2.1) (fun p => p.2.2)
    (fun x => ⟨x, (s x : { b : B.carrier // B.dec b = A.dec x })⟩) (fun _ => rfl) xs)

def irDisplayed_sections_imply_initiality {γ : IRCode.{u, v} D} {A : IRAlgebra.{u, v, w} γ}
    (secs : (disp : IRDisplayedAlgebra A) →
      { s : IRSection disp // ∀ t : IRSection disp, t = s }) : IRIsInitial A where
  fold B :=
    let s := (secs (irConstDisplayed A B)).1
    { toFun := fun x => Subtype.val (p := fun b => B.dec b = A.dec x) (s.app x)
      dec_comm := fun x => Subtype.property (p := fun b => B.dec b = A.dec x) (s.app x)
      map_step := fun xs =>
        (congrArg (Subtype.val (p := fun b => B.dec b = A.dec (A.step xs))) (s.comm xs)).trans
          (irConstDisplayed_step A B s.app xs) }
  unique B h := by
    let hSec : IRSection (irConstDisplayed A B) :=
      { app := fun x => (⟨h.toFun x, h.dec_comm x⟩ : { b : B.carrier // B.dec b = A.dec x })
        comm := fun xs => Subtype.ext (p := fun b => B.dec b = A.dec (A.step xs)) <|
          (h.map_step xs).trans
            (irConstDisplayed_step A B (fun x => ⟨h.toFun x, h.dec_comm x⟩) xs).symm }
    have e := (secs (irConstDisplayed A B)).2 hSec
    exact IRHom.ext fun x => congrArg (fun s : IRSection (irConstDisplayed A B) =>
      Subtype.val (p := fun b => B.dec b = A.dec x) (s.app x)) e

/-- **Awodey–Gambino–Sojakova for induction-recursion.** An algebra of a code is initial
exactly when every displayed algebra over it has a unique section. -/
def irInitiality_equiv_unique_displayed_sections {γ : IRCode.{u, v} D}
    (A : IRAlgebra.{u, v, w} γ) :
    Equiv (IRIsInitial A)
      ((disp : IRDisplayedAlgebra A) → { s : IRSection disp // ∀ t : IRSection disp, t = s }) where
  toFun := irInitiality_implies_displayed_sections
  invFun := irDisplayed_sections_imply_initiality
  left_inv init := IRIsInitial.ext fun B =>
    init.unique B ((irDisplayed_sections_imply_initiality
      (irInitiality_implies_displayed_sections init)).fold B)
  right_inv f := funext fun disp => Subtype.ext <|
    (f disp).2 (irInitiality_implies_displayed_sections
      (irDisplayed_sections_imply_initiality f) disp).1

/-! ## 3. Displaying the inductive sort over its decoding -/

/-- Indexed well-founded trees with an index type in any universe. -/
inductive IMuU {I : Type u} (S : I → Type v) (P : (i : I) → S i → Type w)
    (next : (i : I) → (s : S i) → P i s → I) : I → Type (max u v w) where
  | sup {i : I} (s : S i) (kids : (q : P i s) → IMuU S P next (next i s q)) : IMuU S P next i

/-- Node shapes in the fiber over an output decoding `o`. A `delta` node records the
decodings `g` of its children, which fixes the rest of the code. -/
def FShape : IRCode.{u, v} D → D → Type (max u v)
  | .iota d, o => ULift.{max u v} (PLift (d = o))
  | .sigma A f, o => (a : A) × FShape (f a) o
  | .delta A k, o => (g : A → D) × FShape (k g) o

def FPos : (γ : IRCode.{u, v} D) → (o : D) → FShape γ o → Type v
  | .iota _, _, _ => PEmpty
  | .sigma _ f, o, ⟨a, s⟩ => FPos (f a) o s
  | .delta A k, o, ⟨g, s⟩ => A ⊕ FPos (k g) o s

/-- The fiber demanded of each child. -/
def FNext : (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) → FPos γ o s → D
  | .iota _, _, _, q => PEmpty.elim q
  | .sigma _ f, o, ⟨a, s⟩, q => FNext (f a) o s q
  | .delta _ _, _, ⟨g, _⟩, .inl a => g a
  | .delta _ k, o, ⟨g, s⟩, .inr q => FNext (k g) o s q

abbrev FExt (γ : IRCode.{u, v} D) (Y : D → Type w) (o : D) : Type (max u v w) :=
  (s : FShape γ o) × ((q : FPos γ o s) → Y (FNext γ o s q))

private def consSigma {A : Type v} {f : A → IRCode.{u, v} D} {Y : D → Type w} {o : D} (a : A)
    (c : FExt (f a) Y o) : FExt (.sigma A f) Y o :=
  ⟨⟨a, c.1⟩, c.2⟩

private def consDelta {A : Type v} {k : (A → D) → IRCode.{u, v} D} {Y : D → Type w} {o : D}
    (g : A → (d : D) × Y d) (c : FExt (k fun a => (g a).1) Y o) : FExt (.delta A k) Y o :=
  ⟨⟨fun a => (g a).1, c.1⟩, fun
    | .inl a => (g a).2
    | .inr q => c.2 q⟩

/-- View a layer over a fibered family as a container node in the fiber of its decoding. -/
def irPack {Y : D → Type w} : (γ : IRCode.{u, v} D) →
    (xs : InterpIR γ ((d : D) × Y d) Sigma.fst) → FExt γ Y (decodeIR γ Sigma.fst xs)
  | .iota _, _ => ⟨⟨⟨rfl⟩⟩, fun q => PEmpty.elim q⟩
  | .sigma _ f, ⟨a, r⟩ => consSigma a (irPack (f a) r)
  | .delta _ k, ⟨g, r⟩ => consDelta g (irPack (k fun a => (g a).1) r)

def irFill {Y : D → Type w} : (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) →
    ((q : FPos γ o s) → Y (FNext γ o s q)) → InterpIR γ ((d : D) × Y d) Sigma.fst
  | .iota _, _, _, _ => ⟨⟩
  | .sigma _ f, o, ⟨a, s⟩, kids => ⟨a, irFill (f a) o s kids⟩
  | .delta _ k, o, ⟨g, s⟩, kids =>
      ⟨fun a => ⟨g a, kids (.inl a)⟩, irFill (k g) o s fun q => kids (.inr q)⟩

theorem decodeIR_irFill {Y : D → Type w} : (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) →
    (kids : (q : FPos γ o s) → Y (FNext γ o s q)) →
    decodeIR γ Sigma.fst (irFill γ o s kids) = o
  | .iota _, _, s, _ => s.down.down
  | .sigma _ f, o, ⟨a, s⟩, kids => decodeIR_irFill (f a) o s kids
  | .delta _ k, o, ⟨g, s⟩, kids => decodeIR_irFill (k g) o s fun q => kids (.inr q)

theorem irFill_irPack {Y : D → Type w} : (γ : IRCode.{u, v} D) →
    (xs : InterpIR γ ((d : D) × Y d) Sigma.fst) →
    irFill γ _ (irPack γ xs).1 (irPack γ xs).2 = xs
  | .iota _, _ => rfl
  | .sigma _ f, ⟨a, r⟩ => congrArg (Sigma.mk a) (irFill_irPack (f a) r)
  | .delta _ k, ⟨g, r⟩ => congrArg (Sigma.mk g) (irFill_irPack (k fun a => (g a).1) r)

theorem irPack_irFill {Y : D → Type w} : (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) →
    (kids : (q : FPos γ o s) → Y (FNext γ o s q)) →
    (⟨_, irPack γ (irFill γ o s kids)⟩ : (d : D) × FExt γ Y d) = ⟨o, s, kids⟩
  | .iota d, _, ⟨⟨h⟩⟩, kids => by
      subst h
      exact congrArg (fun k => (⟨d, ⟨⟨rfl⟩⟩, k⟩ : (d' : D) × FExt (.iota d) Y d'))
        (funext fun q => PEmpty.elim q)
  | .sigma A f, o, ⟨a, s⟩, kids =>
      congrArg (fun c : (d : D) × FExt (f a) Y d =>
        (⟨c.1, consSigma a c.2⟩ : (d : D) × FExt (.sigma A f) Y d))
        (irPack_irFill (f a) o s kids)
  | .delta A k, o, ⟨g, s⟩, kids => by
      refine (congrArg (fun c : (d : D) × FExt (k g) Y d =>
        (⟨c.1, consDelta (fun a => ⟨g a, kids (.inl a)⟩) c.2⟩ : (d : D) × FExt (.delta A k) Y d))
        (irPack_irFill (k g) o s fun q => kids (.inr q))).trans ?_
      exact congrArg (fun k' => (⟨o, ⟨g, s⟩, k'⟩ : (d : D) × FExt (.delta A k) Y d))
        (funext fun | .inl _ => rfl | .inr _ => rfl)

/-- **The displayed-fiber isomorphism.** A layer over a family fibered over `D` is the same
as a choice of output fiber together with a container node in that fiber. -/
def irLayerEquiv (γ : IRCode.{u, v} D) (Y : D → Type w) :
    Equiv (InterpIR γ ((d : D) × Y d) Sigma.fst) ((o : D) × FExt γ Y o) where
  toFun xs := ⟨_, irPack γ xs⟩
  invFun c := irFill γ c.1 c.2.1 c.2.2
  left_inv := irFill_irPack γ
  right_inv c := irPack_irFill γ c.1 c.2.1 c.2.2

theorem irMapStrict_irFill {Y : D → Type w₁} {Z : D → Type w₂} (φ : (d : D) → Y d → Z d) :
    (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) →
    (kids : (q : FPos γ o s) → Y (FNext γ o s q)) →
    irMapStrict γ (fun p : (d : D) × Y d => (⟨p.1, φ p.1 p.2⟩ : (d : D) × Z d)) Sigma.fst
      (irFill γ o s kids) = irFill γ o s (fun q => φ _ (kids q))
  | .iota _, _, _, _ => rfl
  | .sigma _ f, o, ⟨a, s⟩, kids => congrArg (Sigma.mk a) (irMapStrict_irFill φ (f a) o s kids)
  | .delta _ k, o, ⟨g, s⟩, kids =>
      congrArg (Sigma.mk fun a => (⟨g a, φ _ (kids (.inl a))⟩ : (d : D) × Z d))
        (irMapStrict_irFill φ (k g) o s fun q => kids (.inr q))

/-- The inductive sort, fibered over its decodings. -/
abbrev FiberIMu (γ : IRCode.{u, v} D) : D → Type (max u v) :=
  IMuU (FShape γ) (FPos γ) (FNext γ)

abbrev IRMu (γ : IRCode.{u, v} D) : Type (max u v) := (d : D) × FiberIMu γ d

abbrev irMuDec {γ : IRCode.{u, v} D} : IRMu γ → D := Sigma.fst

def irRoll {γ : IRCode.{u, v} D} (xs : InterpIR γ (IRMu γ) irMuDec) : IRMu γ :=
  ⟨decodeIR γ irMuDec xs, .sup (irPack γ xs).1 (irPack γ xs).2⟩

theorem irMuDec_irRoll {γ : IRCode.{u, v} D} (xs : InterpIR γ (IRMu γ) irMuDec) :
    irMuDec (irRoll xs) = decodeIR γ irMuDec xs := rfl

theorem irRoll_irFill {γ : IRCode.{u, v} D} (o : D) (s : FShape γ o)
    (kids : (q : FPos γ o s) → FiberIMu γ (FNext γ o s q)) :
    irRoll (irFill γ o s kids) = ⟨o, .sup s kids⟩ :=
  congrArg (fun c : (d : D) × FExt γ (FiberIMu γ) d => (⟨c.1, .sup c.2.1 c.2.2⟩ : IRMu γ))
    (irPack_irFill γ o s kids)

def irMuAlg (γ : IRCode.{u, v} D) : IRAlgebra.{u, v, max u v} γ :=
  ⟨IRMu γ, irMuDec, irRoll, irMuDec_irRoll⟩

/-- Recursion into an algebra in any universe, fiber by fiber. -/
def foldFiber {γ : IRCode.{u, v} D} (B : IRAlgebra.{u, v, w} γ) :
    {o : D} → FiberIMu γ o → { b : B.carrier // B.dec b = o }
  | o, .sup s kids =>
    let ys := irFill γ (Y := fun d => { b : B.carrier // B.dec b = d }) o s
      fun q => foldFiber B (kids q)
    ⟨B.step (irMap γ (decX := Sigma.fst) (fun p => p.2.1) (fun p => p.2.2) ys),
      (B.dec_step _).trans ((decodeIR_irMap γ _ _ _).trans (decodeIR_irFill γ o s _))⟩

/-- A map out of a fibered family factors through the fibers of the target decoding. -/
private theorem irMap_fibered (γ : IRCode.{u, v} D) {Y : D → Type w₁} {X : Type w₂}
    {dec : X → D} (h : (d : D) × Y d → X) (hd : ∀ p, dec (h p) = p.1)
    (xs : InterpIR γ ((d : D) × Y d) Sigma.fst) :
    irMap γ h hd xs =
      irMap γ (decX := Sigma.fst) (fun p : (d : D) × { x : X // dec x = d } => p.2.1)
        (fun p => p.2.2)
        (irMapStrict γ (fun p : (d : D) × Y d =>
          (⟨p.1, h p, hd p⟩ : (d : D) × { x : X // dec x = d })) Sigma.fst xs) :=
  (irMap_comp γ (decZ := dec) (decY := Sigma.fst)
    (fun p : (d : D) × { x : X // dec x = d } => p.2.1) (fun p => p.2.2)
    (fun p : (d : D) × Y d => ⟨p.1, h p, hd p⟩) (fun _ => rfl) xs).symm

def irFold {γ : IRCode.{u, v} D} (B : IRAlgebra.{u, v, w} γ) : IRHom (irMuAlg γ) B where
  toFun x := (foldFiber B x.2).1
  dec_comm x := (foldFiber B x.2).2
  map_step xs := by
    refine Eq.trans ?_ (congrArg B.step (irMap_fibered γ (fun x => (foldFiber B x.2).1)
      (fun x => (foldFiber B x.2).2) xs).symm)
    refine congrArg (fun ys => B.step (irMap γ (decX := Sigma.fst)
      (fun p : (d : D) × { b : B.carrier // B.dec b = d } => p.2.1) (fun p => p.2.2) ys)) ?_
    exact (irMapStrict_irFill (Z := fun d => { b : B.carrier // B.dec b = d })
        (fun _ y => foldFiber B y) γ _ (irPack γ xs).1 (irPack γ xs).2).symm.trans
      (congrArg (irMapStrict γ (fun p : (d : D) × FiberIMu γ d =>
        (⟨p.1, foldFiber B p.2⟩ : (d : D) × { b : B.carrier // B.dec b = d })) Sigma.fst)
        (irFill_irPack γ xs))

/-- Homomorphisms out of `IRMu` are unique, into algebras in any universe. -/
theorem irFold_unique {γ : IRCode.{u, v} D} (B : IRAlgebra.{u, v, w} γ)
    (h : IRHom (irMuAlg γ) B) : h = irFold B := by
  refine IRHom.ext fun ⟨o, y⟩ => ?_
  induction y with
  | @sup o s kids ih =>
    have both : ∀ k : IRHom (irMuAlg γ) B, k.toFun ⟨o, .sup s kids⟩ =
        B.step (irMap γ (decX := Sigma.fst)
          (fun p : (d : D) × { b : B.carrier // B.dec b = d } => p.2.1) (fun p => p.2.2)
          (irFill γ (Y := fun d => { b : B.carrier // B.dec b = d }) o s
            fun q => ⟨k.toFun ⟨_, kids q⟩, k.dec_comm ⟨_, kids q⟩⟩)) := by
      intro k
      refine (congrArg k.toFun (irRoll_irFill o s kids).symm).trans <|
        (k.map_step _).trans <| congrArg B.step <|
          (irMap_fibered γ k.toFun k.dec_comm _).trans ?_
      exact congrArg (irMap γ _ _)
        (irMapStrict_irFill (fun d y =>
        (⟨k.toFun ⟨d, y⟩, k.dec_comm ⟨d, y⟩⟩ : { b : B.carrier // B.dec b = d })) γ o s kids)
    refine (both h).trans (Eq.trans ?_ (both (irFold B)).symm)
    exact congrArg (fun z : (q : FPos γ o s) → { b : B.carrier // B.dec b = FNext γ o s q } =>
      B.step (irMap γ (decX := Sigma.fst)
        (fun p : (d : D) × { b : B.carrier // B.dec b = d } => p.2.1) (fun p => p.2.2)
        (irFill γ (Y := fun d => { b : B.carrier // B.dec b = d }) o s z)))
      (funext fun q => Subtype.ext (ih q))

def irMu_isInitial (γ : IRCode.{u, v} D) : IRIsInitial (irMuAlg γ) where
  fold := irFold
  unique := irFold_unique

def irMu_has_displayed_sections (γ : IRCode.{u, v} D) (disp : IRDisplayedAlgebra (irMuAlg γ)) :
    { s : IRSection disp // ∀ t : IRSection disp, t = s } :=
  irInitiality_implies_displayed_sections (irMu_isInitial γ) disp

/-! ### Dependent induction in every sort -/

def IRPos : (γ : IRCode.{u, v} D) → {X : Type w} → {dec : X → D} → InterpIR γ X dec → Type v
  | .iota _, _, _, _ => PEmpty
  | .sigma _ f, _, _, ⟨a, r⟩ => IRPos (f a) r
  | .delta A k, _, dec, ⟨g, r⟩ => A ⊕ IRPos (k fun a => dec (g a)) r

def irChild : (γ : IRCode.{u, v} D) → {X : Type w} → {dec : X → D} →
    (xs : InterpIR γ X dec) → IRPos γ xs → X
  | .iota _, _, _, _, p => PEmpty.elim p
  | .sigma _ f, _, _, ⟨a, r⟩, p => irChild (f a) r p
  | .delta _ _, _, _, ⟨g, _⟩, .inl a => g a
  | .delta _ k, _, dec, ⟨g, r⟩, .inr p => irChild (k fun a => dec (g a)) r p

/-- One hypothesis for each recursive child of a layer. -/
abbrev AllIR (γ : IRCode.{u, v} D) {X : Type w} {dec : X → D} (P : X → Sort z)
    (xs : InterpIR γ X dec) :=
  (p : IRPos γ xs) → P (irChild γ xs p)

def liftAllIR (γ : IRCode.{u, v} D) {X : Type w} {dec : X → D} {P : X → Sort z}
    (f : (x : X) → P x) (xs : InterpIR γ X dec) : AllIR γ P xs :=
  fun p => f (irChild γ xs p)

def irAllFill {Y : D → Type w} {P : (d : D) × Y d → Sort z} :
    (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) →
    (kids : (q : FPos γ o s) → Y (FNext γ o s q)) →
    ((q : FPos γ o s) → P ⟨_, kids q⟩) → AllIR γ P (irFill γ o s kids)
  | .iota _, _, _, _, _ => fun p => PEmpty.elim p
  | .sigma _ f, o, ⟨a, s⟩, kids, ih => irAllFill (f a) o s kids ih
  | .delta _ k, o, ⟨g, s⟩, kids, ih => fun
      | .inl a => ih (.inl a)
      | .inr p => irAllFill (k g) o s (fun q => kids (.inr q)) (fun q => ih (.inr q)) p

theorem liftAllIR_irFill {Y : D → Type w} {P : (d : D) × Y d → Sort z}
    (f : (x : (d : D) × Y d) → P x) : (γ : IRCode.{u, v} D) → (o : D) → (s : FShape γ o) →
    (kids : (q : FPos γ o s) → Y (FNext γ o s q)) →
    liftAllIR γ f (irFill γ o s kids) = irAllFill γ o s kids (fun q => f ⟨_, kids q⟩)
  | .iota _, _, _, _ => funext fun p => PEmpty.elim p
  | .sigma _ g, o, ⟨a, s⟩, kids => liftAllIR_irFill f (g a) o s kids
  | .delta _ k, o, ⟨g, s⟩, kids => funext fun
      | .inl _ => rfl
      | .inr p => congrFun (liftAllIR_irFill f (k g) o s fun q => kids (.inr q)) p

abbrev IRInductionStep (γ : IRCode.{u, v} D) (P : IRMu γ → Sort z) :=
  (xs : InterpIR γ (IRMu γ) irMuDec) → AllIR γ P xs → P (irRoll xs)

private def elimFiber {γ : IRCode.{u, v} D} {P : IRMu γ → Sort z} (step : IRInductionStep γ P) :
    {o : D} → (y : FiberIMu γ o) → P ⟨o, y⟩
  | o, .sup s kids =>
    cast (congrArg P (irRoll_irFill o s kids))
      (step (irFill γ o s kids) (irAllFill γ o s kids fun q => elimFiber step (kids q)))

/-- Dependent induction-recursion into any sort. -/
def elimIRMu {γ : IRCode.{u, v} D} {P : IRMu γ → Sort z} (step : IRInductionStep γ P)
    (x : IRMu γ) : P x :=
  elimFiber step x.2

private theorem cast_step {γ : IRCode.{u, v} D} {P : IRMu γ → Sort z}
    (F : (xs : InterpIR γ (IRMu γ) irMuDec) → P (irRoll xs))
    {xs ys : InterpIR γ (IRMu γ) irMuDec} (e : ys = xs) (h : irRoll ys = irRoll xs) :
    cast (congrArg P h) (F ys) = F xs := by
  subst e
  rfl

private theorem elimIRMu_irFill {γ : IRCode.{u, v} D} {P : IRMu γ → Sort z}
    (step : IRInductionStep γ P) (o : D) (s : FShape γ o)
    (kids : (q : FPos γ o s) → FiberIMu γ (FNext γ o s q)) :
    elimIRMu step ⟨o, .sup s kids⟩ =
      cast (congrArg P (irRoll_irFill o s kids))
        (step (irFill γ o s kids) (liftAllIR γ (elimIRMu step) (irFill γ o s kids))) := by
  rw [liftAllIR_irFill]
  rfl

theorem elimIRMu_beta {γ : IRCode.{u, v} D} {P : IRMu γ → Sort z} (step : IRInductionStep γ P)
    (xs : InterpIR γ (IRMu γ) irMuDec) :
    elimIRMu step (irRoll xs) = step xs (liftAllIR γ (elimIRMu step) xs) :=
  (elimIRMu_irFill step _ (irPack γ xs).1 (irPack γ xs).2).trans
    (cast_step (fun ys => step ys (liftAllIR γ (elimIRMu step) ys)) (irFill_irPack γ xs)
      (irRoll_irFill _ (irPack γ xs).1 (irPack γ xs).2))

theorem elimIRMu_unique {γ : IRCode.{u, v} D} {P : IRMu γ → Sort z} (step : IRInductionStep γ P)
    (f : (x : IRMu γ) → P x) (comm : ∀ xs, f (irRoll xs) = step xs (liftAllIR γ f xs))
    (x : IRMu γ) : f x = elimIRMu step x := by
  obtain ⟨o, y⟩ := x
  induction y with
  | @sup o s kids ih =>
    have e := irRoll_irFill o s kids
    have agree : f (irRoll (irFill γ o s kids)) = elimIRMu step (irRoll (irFill γ o s kids)) := by
      refine (comm _).trans (Eq.trans ?_ (elimIRMu_beta step _).symm)
      refine congrArg (step _) ?_
      rw [liftAllIR_irFill, liftAllIR_irFill]
      exact congrArg (irAllFill γ o s kids) (funext ih)
    have transport : ∀ {a b : IRMu γ}, a = b → f a = elimIRMu step a → f b = elimIRMu step b := by
      intro a b h k
      subst h
      exact k
    exact transport e agree

/-! ## 4. Finite decodings compile to `IDesc` -/

/-- The code of the finite function space `evalBase A → evalBase B`. -/
def expCode : BaseCode → BaseCode → BaseCode
  | .void, _ => .unit
  | .unit, B => B
  | .bool, B => .prod B B
  | .prod A₁ A₂, B => expCode A₁ (expCode A₂ B)
  | .sum A₁ A₂, B => .prod (expCode A₁ B) (expCode A₂ B)

def tabulate : (A B : BaseCode) → (evalBase A → evalBase B) → evalBase (expCode A B)
  | .void, _, _ => ()
  | .unit, _, f => f ()
  | .bool, _, f => (f false, f true)
  | .prod A₁ A₂, B, f => tabulate A₁ (expCode A₂ B) fun a => tabulate A₂ B fun b => f (a, b)
  | .sum A₁ A₂, B, f =>
      (tabulate A₁ B fun a => f (.inl a), tabulate A₂ B fun b => f (.inr b))

def lookup : (A B : BaseCode) → evalBase (expCode A B) → evalBase A → evalBase B
  | .void, _, _, a => Empty.elim a
  | .unit, _, t, _ => t
  | .bool, _, t, false => t.1
  | .bool, _, t, true => t.2
  | .prod A₁ A₂, B, t, (a, b) => lookup A₂ B (lookup A₁ (expCode A₂ B) t a) b
  | .sum A₁ _, B, t, .inl a => lookup A₁ B t.1 a
  | .sum _ A₂, B, t, .inr b => lookup A₂ B t.2 b

theorem lookup_tabulate : (A B : BaseCode) → (f : evalBase A → evalBase B) →
    lookup A B (tabulate A B f) = f
  | .void, _, _ => funext fun a => Empty.elim a
  | .unit, _, _ => rfl
  | .bool, _, _ => funext fun | false => rfl | true => rfl
  | .prod A₁ A₂, B, f => funext fun (a, b) => by
      show lookup A₂ B (lookup A₁ _ (tabulate A₁ _ _) a) b = f (a, b)
      rw [lookup_tabulate A₁, lookup_tabulate A₂]
  | .sum A₁ A₂, B, f => funext fun
      | .inl a => congrFun (lookup_tabulate A₁ B fun a => f (.inl a)) a
      | .inr b => congrFun (lookup_tabulate A₂ B fun b => f (.inr b)) b

theorem tabulate_lookup : (A B : BaseCode) → (t : evalBase (expCode A B)) →
    tabulate A B (lookup A B t) = t
  | .void, _, () => rfl
  | .unit, _, _ => rfl
  | .bool, _, (_, _) => rfl
  | .prod A₁ A₂, B, t => by
      refine Eq.trans ?_ (tabulate_lookup A₁ (expCode A₂ B) t)
      exact congrArg (tabulate A₁ (expCode A₂ B))
        (funext fun a => tabulate_lookup A₂ B (lookup A₁ _ t a))
  | .sum A₁ A₂, B, (s, t) => Prod.ext (tabulate_lookup A₁ B s) (tabulate_lookup A₂ B t)

/-- Codes whose field types and decodings are finite. -/
inductive IRSmallCode (B : BaseCode) : Type where
  | iota (d : evalBase B) : IRSmallCode B
  | sigma (A : BaseCode) (f : evalBase A → IRSmallCode B) : IRSmallCode B
  | delta (A : BaseCode) (k : (evalBase A → evalBase B) → IRSmallCode B) : IRSmallCode B

variable {B : BaseCode}

def IRSmallCode.toIR : IRSmallCode B → IRCode.{0, 0} (evalBase B)
  | .iota d => .iota d
  | .sigma A f => .sigma (evalBase A) fun a => (f a).toIR
  | .delta A k => .delta (evalBase A) fun g => (k g).toIR

/-- The equation `d = o` as a description. -/
def eqDesc (d o : evalBase B) : IDesc (evalBase B) :=
  if d = o then .unit else .void

def irSmallDesc : IRSmallCode B → evalBase B → IDesc (evalBase B)
  | .iota d, o => eqDesc d o
  | .sigma A f, o => .sigma A fun a => irSmallDesc (f a) o
  | .delta A k, o => .sigma (expCode A B) fun t =>
      .prod (.pi A fun a => .recVar (lookup A B t a)) (irSmallDesc (k (lookup A B t)) o)

/-- The indexed description over decodings compiled from a finite code. -/
def irSmallToIFam (γ : IRSmallCode B) : IFam (evalBase B) := irSmallDesc γ

section EqDesc

variable {Y : evalBase B → Type w}

def eqDescRefl (d : evalBase B) : IInterp (eqDesc d d) Y :=
  cast (congrArg (fun E => IInterp E Y) (ite_eq_left rfl : eqDesc d d = .unit).symm) PUnit.unit

theorem eqDesc_sound {d o : evalBase B} (x : IInterp (eqDesc d o) Y) : d = o :=
  if h : d = o then h
  else PEmpty.elim (cast (congrArg (fun E => IInterp E Y) (ite_eq_right h : eqDesc d o = .void)) x)

theorem eqDesc_subsingleton {d o : evalBase B} (x y : IInterp (eqDesc d o) Y) : x = y := by
  have h := eqDesc_sound x
  have e : eqDesc d o = .unit := ite_eq_left h
  have unit : ∀ (E : IDesc (evalBase B)), E = .unit → ∀ a b : IInterp E Y, a = b := by
    intro E hE a b
    subst hE
    rfl
  exact unit _ e x y

theorem ifmap_eqDesc {Z : evalBase B → Type w₂} (φ : (d : evalBase B) → Y d → Z d)
    {d o : evalBase B} (x : IInterp (eqDesc d o) Y) :
    (⟨o, ifmap (eqDesc d o) φ x⟩ : (o : evalBase B) × IInterp (eqDesc d o) Z) =
      ⟨o, cast (by cases eqDesc_sound x; rfl) (eqDescRefl (Y := Z) d)⟩ :=
  congrArg (Sigma.mk o) (eqDesc_subsingleton _ _)

end EqDesc

/-- Read an `IDesc` layer as an inductive-recursive layer. -/
def smallFill : (γ : IRSmallCode B) → {Y : evalBase B → Type w} → (o : evalBase B) →
    IInterp (irSmallDesc γ o) Y → InterpIR γ.toIR ((d : evalBase B) × Y d) Sigma.fst
  | .iota _, _, _, _ => PUnit.unit
  | .sigma _ f, _, o, ⟨a, x⟩ => ⟨a, smallFill (f a) o x⟩
  | .delta A k, _, o, ⟨t, kids, x⟩ =>
      ⟨fun a => ⟨lookup A _ t a, kids a⟩, smallFill (k (lookup A _ t)) o x⟩

private def packDelta {A : BaseCode} {k : (evalBase A → evalBase B) → IRSmallCode B}
    {Y : evalBase B → Type w} {o : evalBase B} (g : evalBase A → evalBase B)
    (kids : (a : evalBase A) → Y (g a)) (x : IInterp (irSmallDesc (k g) o) Y) :
    IInterp (irSmallDesc (.delta A k) o) Y :=
  ⟨tabulate A B g,
    cast (congrArg (fun h => ((a : evalBase A) → Y (h a)) × IInterp (irSmallDesc (k h) o) Y)
      (lookup_tabulate A B g).symm) (kids, x)⟩

def smallPack : (γ : IRSmallCode B) → {Y : evalBase B → Type w} →
    (xs : InterpIR γ.toIR ((d : evalBase B) × Y d) Sigma.fst) →
    IInterp (irSmallDesc γ (decodeIR γ.toIR Sigma.fst xs)) Y
  | .iota d, _, _ => eqDescRefl d
  | .sigma _ f, _, ⟨a, r⟩ => ⟨a, smallPack (f a) r⟩
  | .delta _ k, _, ⟨g, r⟩ =>
      packDelta (fun a => (g a).1) (fun a => (g a).2) (smallPack (k fun a => (g a).1) r)

theorem decodeIR_smallFill (γ : IRSmallCode B) {Y : evalBase B → Type w} (o : evalBase B)
    (x : IInterp (irSmallDesc γ o) Y) : decodeIR γ.toIR Sigma.fst (smallFill γ o x) = o := by
  induction γ with
  | iota d => exact eqDesc_sound x
  | sigma A f ih => exact ih x.1 x.2
  | delta A k ih => exact ih _ x.2.2

private theorem smallFill_delta {A : BaseCode} {k : (evalBase A → evalBase B) → IRSmallCode B}
    {Y : evalBase B → Type w} {o : evalBase B} (t : evalBase (expCode A B))
    (g : evalBase A → evalBase B) (e : lookup A B t = g)
    (p : ((a : evalBase A) → Y (g a)) × IInterp (irSmallDesc (k g) o) Y) :
    smallFill (.delta A k) o
        ⟨t, cast (congrArg (fun h => ((a : evalBase A) → Y (h a)) ×
          IInterp (irSmallDesc (k h) o) Y) e.symm) p⟩ =
      ⟨fun a => ⟨g a, p.1 a⟩, smallFill (k g) o p.2⟩ := by
  subst e
  rfl

theorem smallFill_smallPack (γ : IRSmallCode B) {Y : evalBase B → Type w}
    (xs : InterpIR γ.toIR ((d : evalBase B) × Y d) Sigma.fst) :
    smallFill γ _ (smallPack γ xs) = xs := by
  induction γ with
  | iota d => rfl
  | sigma A f ih => exact congrArg (Sigma.mk xs.1) (ih xs.1 xs.2)
  | delta A k ih =>
    obtain ⟨g, r⟩ := xs
    refine (smallFill_delta _ (fun a => (g a).1) (lookup_tabulate _ _ _) _).trans ?_
    exact congrArg (Sigma.mk g) (ih _ r)

private theorem delta_node_eq {A : BaseCode} {k : (evalBase A → evalBase B) → IRSmallCode B}
    {Y : evalBase B → Type w} {o : evalBase B} {t t' : evalBase (expCode A B)} (h : t' = t)
    (e : lookup A B t = lookup A B t')
    (p : ((a : evalBase A) → Y (lookup A B t a)) × IInterp (irSmallDesc (k (lookup A B t)) o) Y) :
    (⟨t', cast (congrArg (fun h => ((a : evalBase A) → Y (h a)) ×
        IInterp (irSmallDesc (k h) o) Y) e) p⟩ : IInterp (irSmallDesc (.delta A k) o) Y) =
      ⟨t, p⟩ := by
  subst h
  rfl

theorem smallPack_smallFill (γ : IRSmallCode B) {Y : evalBase B → Type w} (o : evalBase B)
    (x : IInterp (irSmallDesc γ o) Y) :
    (⟨_, smallPack γ (smallFill γ o x)⟩ : (o : evalBase B) × IInterp (irSmallDesc γ o) Y) =
      ⟨o, x⟩ := by
  induction γ with
  | iota d =>
    have h := eqDesc_sound x
    subst h
    exact congrArg (Sigma.mk _) (eqDesc_subsingleton _ _)
  | sigma A f ih =>
    exact congrArg (fun c : (o : evalBase B) × IInterp (irSmallDesc (f x.1) o) Y =>
      (⟨c.1, x.1, c.2⟩ : (o : evalBase B) × IInterp (irSmallDesc (.sigma A f) o) Y))
      (ih x.1 x.2)
  | delta A k ih =>
    obtain ⟨t, kids, r⟩ := x
    refine (congrArg (fun c : (o : evalBase B) × IInterp (irSmallDesc (k (lookup A B t)) o) Y =>
      (⟨c.1, packDelta (lookup A B t) kids c.2⟩ :
        (o : evalBase B) × IInterp (irSmallDesc (.delta A k) o) Y)) (ih _ r)).trans ?_
    exact congrArg (Sigma.mk o) (delta_node_eq (tabulate_lookup A B t) (lookup_tabulate A B _).symm (kids, r))

/-- The layer isomorphism between a finite code and its compiled description. -/
def smallLayerEquiv (γ : IRSmallCode B) (Y : evalBase B → Type w) :
    Equiv (InterpIR γ.toIR ((d : evalBase B) × Y d) Sigma.fst)
      ((o : evalBase B) × IInterp (irSmallDesc γ o) Y) where
  toFun xs := ⟨_, smallPack γ xs⟩
  invFun c := smallFill γ c.1 c.2
  left_inv := smallFill_smallPack γ
  right_inv c := smallPack_smallFill γ c.1 c.2

theorem irMapStrict_smallFill (γ : IRSmallCode B) {Y : evalBase B → Type w₁}
    {Z : evalBase B → Type w₂} (φ : (d : evalBase B) → Y d → Z d) (o : evalBase B)
    (x : IInterp (irSmallDesc γ o) Y) :
    irMapStrict γ.toIR (fun p : (d : evalBase B) × Y d =>
        (⟨p.1, φ p.1 p.2⟩ : (d : evalBase B) × Z d)) Sigma.fst (smallFill γ o x) =
      smallFill γ o (ifmap (irSmallDesc γ o) φ x) := by
  induction γ with
  | iota d => rfl
  | sigma A f ih => exact congrArg (Sigma.mk x.1) (ih x.1 x.2)
  | delta A k ih =>
    exact congrArg (Sigma.mk fun a => (⟨lookup A B x.1 a, φ _ (x.2.1 a)⟩ :
      (d : evalBase B) × Z d)) (ih _ x.2.2)

/-- The algebra of a finite code carried by the total space of `IDesc.IMu`. -/
def irSmallAlg (γ : IRSmallCode B) : IRAlgebra.{0, 0, 0} γ.toIR where
  carrier := (d : evalBase B) × IMu (irSmallToIFam γ) d
  dec := Sigma.fst
  step xs := ⟨_, IDesc.IMu.mk (smallPack γ xs)⟩
  dec_step _ := rfl

private def smallAlgStep (γ : IRSmallCode B) (C : IRAlgebra.{0, 0, w} γ.toIR) (o : evalBase B)
    (x : IInterp (irSmallDesc γ o) fun d => { c : C.carrier // C.dec c = d }) :
    { c : C.carrier // C.dec c = o } :=
  ⟨C.step (irMap γ.toIR (decX := Sigma.fst) (fun p => p.2.1) (fun p => p.2.2) (smallFill γ o x)),
    (C.dec_step _).trans ((decodeIR_irMap _ _ _ _).trans (decodeIR_smallFill γ o x))⟩

def irSmallFold (γ : IRSmallCode B) (C : IRAlgebra.{0, 0, w} γ.toIR) :
    IRHom (irSmallAlg γ) C where
  toFun x := (foldIMu (irSmallToIFam γ) (smallAlgStep γ C) x.2).1
  dec_comm x := (foldIMu (irSmallToIFam γ) (smallAlgStep γ C) x.2).2
  map_step xs := by
    refine (congrArg Subtype.val (foldIMu_beta (irSmallToIFam γ) (smallAlgStep γ C)
      (smallPack γ xs))).trans (Eq.trans ?_ (congrArg C.step (irMap_fibered γ.toIR
        (fun x => (foldIMu (irSmallToIFam γ) (smallAlgStep γ C) x.2).1)
        (fun x => (foldIMu (irSmallToIFam γ) (smallAlgStep γ C) x.2).2) xs).symm))
    refine congrArg (fun ys => C.step (irMap γ.toIR (decX := Sigma.fst)
      (fun p : (d : evalBase B) × { c : C.carrier // C.dec c = d } => p.2.1)
      (fun p => p.2.2) ys)) ?_
    exact (irMapStrict_smallFill γ (fun _ y => foldIMu (irSmallToIFam γ) (smallAlgStep γ C) y)
      _ _).symm.trans (congrArg (irMapStrict γ.toIR _ Sigma.fst) (smallFill_smallPack γ xs))

theorem irSmallFold_unique (γ : IRSmallCode B) (C : IRAlgebra.{0, 0, w} γ.toIR)
    (h : IRHom (irSmallAlg γ) C) : h = irSmallFold γ C := by
  refine IRHom.ext fun ⟨o, y⟩ => ?_
  let H : (d : evalBase B) → IMu (irSmallToIFam γ) d → { c : C.carrier // C.dec c = d } :=
    fun d y => ⟨h.toFun ⟨d, y⟩, h.dec_comm ⟨d, y⟩⟩
  have comm : ∀ d (x : IInterp (irSmallToIFam γ d) (IMu (irSmallToIFam γ))),
      H d (IDesc.IMu.mk x) = smallAlgStep γ C d (ifmap (irSmallToIFam γ d) H x) := by
    intro d x
    apply Subtype.ext
    have roll : (irSmallAlg γ).step (smallFill γ d x) = ⟨d, IDesc.IMu.mk x⟩ :=
      congrArg (fun c : (o : evalBase B) × IInterp (irSmallDesc γ o) (IMu (irSmallToIFam γ)) =>
        (⟨c.1, IDesc.IMu.mk c.2⟩ : (o : evalBase B) × IMu (irSmallToIFam γ) o))
        (smallPack_smallFill γ d x)
    refine (congrArg h.toFun roll.symm).trans <| (h.map_step _).trans <| congrArg C.step <|
      (irMap_fibered γ.toIR h.toFun h.dec_comm _).trans ?_
    exact congrArg (irMap γ.toIR _ _) (irMapStrict_smallFill γ H d x)
  exact (congrArg Subtype.val
    (foldIMu_unique (irSmallToIFam γ) (smallAlgStep γ C) H comm y)).symm

def irSmallAlg_isInitial (γ : IRSmallCode B) : IRIsInitial (irSmallAlg γ) where
  fold := irSmallFold γ
  unique := irSmallFold_unique γ

abbrev IRSmallMu (γ : IRSmallCode B) : Type := IRMu γ.toIR

/-- **Small induction-recursion is indexed induction.** A finite inductive-recursive type is
the total space of the `IDesc` family over its decodings. -/
def irSmall_equiv_imu (γ : IRSmallCode B) :
    Equiv (IRSmallMu γ) ((d : evalBase B) × IMu (irSmallToIFam γ) d) :=
  (irMu_isInitial γ.toIR).carrierEquiv (irSmallAlg_isInitial γ)

theorem irSmall_equiv_imu_dec (γ : IRSmallCode B) (x : IRSmallMu γ) :
    ((irSmall_equiv_imu γ).toFun x).1 = irMuDec x :=
  (irFold (irSmallAlg γ)).dec_comm x

/-! ## 5. Stratified Tarski universes -/

inductive TarskiTag : Type where
  | empty | unit | bool | nat | sig | pi

def tarskiFormer : TarskiTag → IRCode.{u + 1, u} (Type u)
  | .empty => .iota PEmpty
  | .unit => .iota PUnit
  | .bool => .iota (ULift.{u} Bool)
  | .nat => .iota (ULift.{u} Nat)
  | .sig => .delta PUnit fun X => .delta (X ⟨⟩) fun Y => .iota ((x : X ⟨⟩) × Y x)
  | .pi => .delta PUnit fun X => .delta (X ⟨⟩) fun Y => .iota ((x : X ⟨⟩) → Y x)

/-- A universe closed under the formers and containing the named family `ν`
(a universe operator in the sense of Palmgren). -/
def tarskiCode (N : Type u) (ν : N → Type u) : IRCode.{u + 1, u} (Type u) :=
  .sigma (ULift.{u} TarskiTag ⊕ N) fun
    | .inl t => tarskiFormer t.down
    | .inr n => .iota (ν n)

variable {N : Type u} {ν : N → Type u}

abbrev TU (N : Type u) (ν : N → Type u) : Type (u + 1) := IRMu (tarskiCode N ν)

abbrev TEl : TU N ν → Type u := irMuDec

namespace TU

def empty : TU N ν := irRoll ⟨.inl ⟨.empty⟩, ⟨⟩⟩
def unit : TU N ν := irRoll ⟨.inl ⟨.unit⟩, ⟨⟩⟩
def bool : TU N ν := irRoll ⟨.inl ⟨.bool⟩, ⟨⟩⟩
def nat : TU N ν := irRoll ⟨.inl ⟨.nat⟩, ⟨⟩⟩
def sigma (a : TU N ν) (b : TEl a → TU N ν) : TU N ν :=
  irRoll ⟨.inl ⟨.sig⟩, ⟨fun _ => a, b, ⟨⟩⟩⟩
def pi (a : TU N ν) (b : TEl a → TU N ν) : TU N ν :=
  irRoll ⟨.inl ⟨.pi⟩, ⟨fun _ => a, b, ⟨⟩⟩⟩
def name (n : N) : TU N ν := irRoll ⟨.inr n, ⟨⟩⟩

theorem el_empty : TEl (empty : TU N ν) = PEmpty := rfl
theorem el_unit : TEl (unit : TU N ν) = PUnit := rfl
theorem el_bool : TEl (bool : TU N ν) = ULift.{u} Bool := rfl
theorem el_nat : TEl (nat : TU N ν) = ULift.{u} Nat := rfl
theorem el_sigma (a : TU N ν) (b : TEl a → TU N ν) :
    TEl (sigma a b) = ((x : TEl a) × TEl (b x)) := rfl
theorem el_pi (a : TU N ν) (b : TEl a → TU N ν) :
    TEl (pi a b) = ((x : TEl a) → TEl (b x)) := rfl
theorem el_name (n : N) : TEl (name n : TU N ν) = ν n := rfl

/-- The cases of dependent induction-recursion over a universe. -/
structure Methods (P : TU N ν → Sort z) where
  empty : P TU.empty
  unit : P TU.unit
  bool : P TU.bool
  nat : P TU.nat
  sigma : (a : TU N ν) → (b : TEl a → TU N ν) → P a → ((x : TEl a) → P (b x)) → P (TU.sigma a b)
  pi : (a : TU N ν) → (b : TEl a → TU N ν) → P a → ((x : TEl a) → P (b x)) → P (TU.pi a b)
  name : (n : N) → P (TU.name n)

def Methods.step {P : TU N ν → Sort z} (m : Methods P) : IRInductionStep (tarskiCode N ν) P
  | ⟨.inl ⟨.empty⟩, _⟩, _ => m.empty
  | ⟨.inl ⟨.unit⟩, _⟩, _ => m.unit
  | ⟨.inl ⟨.bool⟩, _⟩, _ => m.bool
  | ⟨.inl ⟨.nat⟩, _⟩, _ => m.nat
  | ⟨.inl ⟨.sig⟩, g, b, _⟩, ih =>
      m.sigma (g ⟨⟩) b (ih (.inl ⟨⟩)) fun x => ih (.inr (.inl x))
  | ⟨.inl ⟨.pi⟩, g, b, _⟩, ih =>
      m.pi (g ⟨⟩) b (ih (.inl ⟨⟩)) fun x => ih (.inr (.inl x))
  | ⟨.inr n, _⟩, _ => m.name n

def ind {P : TU N ν → Sort z} (m : Methods P) (a : TU N ν) : P a := elimIRMu m.step a

variable {P : TU N ν → Sort z} (m : Methods P)

theorem ind_empty : ind m TU.empty = m.empty := elimIRMu_beta m.step _
theorem ind_unit : ind m TU.unit = m.unit := elimIRMu_beta m.step _
theorem ind_bool : ind m TU.bool = m.bool := elimIRMu_beta m.step _
theorem ind_nat : ind m TU.nat = m.nat := elimIRMu_beta m.step _
theorem ind_sigma (a : TU N ν) (b : TEl a → TU N ν) :
    ind m (TU.sigma a b) = m.sigma a b (ind m a) (fun x => ind m (b x)) :=
  elimIRMu_beta m.step _
theorem ind_pi (a : TU N ν) (b : TEl a → TU N ν) :
    ind m (TU.pi a b) = m.pi a b (ind m a) (fun x => ind m (b x)) :=
  elimIRMu_beta m.step _
theorem ind_name (n : N) : ind m (TU.name n) = m.name n := elimIRMu_beta m.step _

/-- A family of codes defined by cases on a boolean code. -/
def isTrue : TEl (bool : TU N ν) → TU N ν
  | ⟨true⟩ => unit
  | ⟨false⟩ => empty

/-- Large elimination through the decoding separates the booleans. -/
theorem el_false_ne_true (N : Type u) (ν : N → Type u) :
    (⟨false⟩ : TEl (bool : TU N ν)) ≠ ⟨true⟩ := fun h =>
  PEmpty.elim (cast (congrArg (fun b => TEl (isTrue (N := N) (ν := ν) b)) h.symm) PUnit.unit)

theorem empty_ne_unit : (empty : TU N ν) ≠ unit := fun h =>
  PEmpty.elim (cast (congrArg TEl h.symm) PUnit.unit)

/-- Each stratum has no code for itself: it is `Π`-closed with an empty code, so a self-code
would be an instance of Hurkens's paradox. -/
theorem no_self_code (s : TU N ν) (e : Equiv (TEl s) (TU N ν)) : False :=
  no_unstratified_tarski_self_universe
    { U := TU N ν
      El := TEl
      uSelf := s
      selfEquiv := e
      pi := pi
      piEquiv := fun _ _ => ⟨fun f => f, fun f => f, fun _ => rfl, fun _ => rfl⟩ }
    empty PEmpty.elim

end TU

/-- One stratum of the hierarchy. Universe levels are not terms, so the hierarchy is indexed
by the universe parameter: `TarskiLevel.zero` and `TarskiLevel.succ` construct every
stratum `k` with codes in `Type (k + 1)` and elements in `Type k`. -/
structure TarskiLevel : Type (u + 2) where
  U : Type (u + 1)
  El : U → Type u

namespace TarskiLevel

def zero : TarskiLevel.{0} := ⟨TU PEmpty PEmpty.elim, TEl⟩

/-- The names added above the stratum `L`: its universe, and each of its codes. -/
def succNames (L : TarskiLevel.{u}) : PUnit.{u + 2} ⊕ L.U → Type (u + 1)
  | .inl _ => L.U
  | .inr a => ULift.{u + 1} (L.El a)

def succ (L : TarskiLevel.{u}) : TarskiLevel.{u + 1} :=
  ⟨TU (PUnit.{u + 2} ⊕ L.U) (succNames L), TEl⟩

/-- The code of the previous universe. -/
def univ (L : TarskiLevel.{u}) : L.succ.U := TU.name (ν := succNames L) (.inl ⟨⟩)

/-- Cumulativity: every code of the previous universe has a code one stratum up. -/
def up (L : TarskiLevel.{u}) (a : L.U) : L.succ.U := TU.name (ν := succNames L) (.inr a)

theorem el_univ (L : TarskiLevel.{u}) : L.succ.El L.univ = L.U := rfl

theorem el_up (L : TarskiLevel.{u}) (a : L.U) :
    L.succ.El (L.up a) = ULift.{u + 1} (L.El a) := rfl

def upEquiv (L : TarskiLevel.{u}) (a : L.U) : Equiv (L.succ.El (L.up a)) (L.El a) :=
  ⟨ULift.down, ULift.up, fun _ => rfl, fun _ => rfl⟩

abbrev one : TarskiLevel.{1} := zero.succ

abbrev two : TarskiLevel.{2} := one.succ

end TarskiLevel

/-- The polymorphic identity type on the codes of the first universe, as a code of the
second. -/
def polyIdCode : TarskiLevel.one.U :=
  TU.pi (TarskiLevel.zero.univ) fun a =>
    TU.pi (TarskiLevel.zero.up a) fun _ => TarskiLevel.zero.up a

theorem el_polyIdCode :
    TarskiLevel.one.El polyIdCode =
      ((a : TarskiLevel.zero.U) → ULift.{1} (TarskiLevel.zero.El a) →
        ULift.{1} (TarskiLevel.zero.El a)) := rfl

end DisplayedSelf.Functorial.IndRec
