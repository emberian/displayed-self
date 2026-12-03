/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Grades
import DisplayedSelf.Functorial.Dilemma

/-!
# Surface Language AST (`DisplayedSelf.Surface.Syntax`)

Human-readable named abstract syntax for the `.gds` surface language of `λ_GDS`, covering all
31 core `Term` constructors plus ergonomic surface sugar (`Bool`, `Nat`, numeric literals,
`succ`, `dupBox`, `foldBox`, `List`/`nil`/`cons`/`mapList`, `ifBool`, `SelfUnit`, `SelfTrueBool`, `nary`, `zeroNeOne`) and
top-level `def` / `check` / `eval` declarations.
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Functorial.Dilemma (PolyDesc)

/-- Source position `(line, col)` (1-indexed) for lexer/parser diagnostics. -/
structure Pos where
  line : Nat := 1
  col  : Nat := 1
  deriving DecidableEq, Repr, Inhabited

instance : ToString Pos where
  toString p := s!"{p.line}:{p.col}"

/-- Named surface expression AST for `.gds`. -/
inductive STerm where
  /-- Named variable or top-level definition reference. -/
  | var (name : String)
  /-- Universe level `U l` (`U0`, `U1`, `U 2`, ...). -/
  | univ (l : Nat)
  /-- Graded dependent function type `Pi (x :^q A) -> B` (or `A -o B`, `A -> B`, `A -0> B`). -/
  | pi (x : String) (q : Grade) (dom cod : STerm)
  /-- Graded lambda abstraction `fun (x :^q A) => body`. -/
  | lam (x : String) (q : Grade) (dom body : STerm)
  /-- Bidirectional unannotated lambda `fun x => body` / `fun (x :^q) => body` (checking mode). -/
  | lamInferred (x : String) (q? : Option Grade) (body : STerm)
  /-- Explicitly graded application `f @q a`. -/
  | app (q : Grade) (fn arg : STerm)
  /-- Bidirectional application `f a` (infers grade `q` from `f : Pi (x :^q A) -> B`, defaulting to `1`). -/
  | appInferred (fn arg : STerm)
  /-- Plain value let-binding `let x = e in body` / `let (x :^q) = e in body`. -/
  | letVal (x : String) (q? : Option Grade) (val body : STerm)
  /-- Annotated value let-binding `let x :^q A = e in body`. -/
  | letValTyped (x : String) (q : Grade) (ty val body : STerm)
  /-- Graded dependent pair type `Sigma (x :^q A) * B` (or `A *^q B`). -/
  | sigma (x : String) (q : Grade) (fst snd : STerm)
  /-- Graded dependent pair introduction `pair^q (x : A, B) (a, b)`. -/
  | pair (q : Grade) (A : STerm) (x : String) (B : STerm) (a b : STerm)
  /-- Bidirectional pair introduction `pair^q (a, b)` (component types checked/synthesized). -/
  | pairInferred (q : Grade) (a b : STerm)
  /-- Graded pair elimination `let (x :^q, y) =^r scrut motive (z => C) in body`. -/
  | letPair (q r : Grade) (z : String) (C : STerm) (x y : String) (scrut body : STerm)
  /-- Bidirectional non-dependent pair elimination `let (x :^q, y) =^r scrut in body`. -/
  | letPairInferred (q r : Grade) (x y : String) (scrut body : STerm)
  /-- Intensional equality type `Eq A x y`. -/
  | eqTy (A x y : STerm)
  /-- Reflexivity proof `refl x`. -/
  | refl (x : STerm)
  /-- Zero-grade equality eliminator `eqElim A (z => C) reflCase x y p`. -/
  | eqElim (A : STerm) (z : String) (C reflCase x y p : STerm)
  /-- Empty type `Empty`. -/
  | empty
  /-- Empty eliminator `absurd A e`. -/
  | absurd (A e : STerm)
  /-- Unit type `Unit`. -/
  | unitTy
  /-- Canonical unit value `()` / `star`. -/
  | star
  /-- Linear unit eliminator `let () = u motive (z => C) in body`. -/
  | unitElim (z : String) (C u body : STerm)
  /-- Bidirectional non-dependent unit eliminator `let () = u in body`. -/
  | unitElimInferred (u body : STerm)
  /-- Coproduct type `A + B`. -/
  | sumTy (A B : STerm)
  /-- Left injection `inl A B a`. -/
  | inl (A B a : STerm)
  /-- Bidirectional checking-mode left injection `inl a`. -/
  | inlInferred (a : STerm)
  /-- Right injection `inr A B b`. -/
  | inr (A B b : STerm)
  /-- Bidirectional checking-mode right injection `inr b`. -/
  | inrInferred (b : STerm)
  /-- Dependent sum elimination `case^r scrut motive (z => C) : A + B of inl x => l | inr y => b`. -/
  | caseSum (r : Grade) (z : String) (C A B scrut : STerm) (xl : String) (l : STerm) (xr : String) (b : STerm)
  /-- Bidirectional non-dependent sum elimination `case^r scrut of inl x => l | inr y => b`. -/
  | caseSumInferred (r : Grade) (scrut : STerm) (xl : String) (l : STerm) (xr : String) (b : STerm)
  /-- Strictly positive polynomial initial algebra `Box P`. -/
  | box (P : PolyDesc)
  /-- Initial-algebra constructor `roll P arg`. -/
  | roll (P : PolyDesc) (arg : STerm)
  /-- Dependent displayed-algebra induction `indBox P (z => M) step scrut`. -/
  | indBox (P : PolyDesc) (z : String) (M step scrut : STerm)
  /-- Kopylov–Stump dependent intersection `Isect (x : A) . B`. -/
  | isect (x : String) (A B : STerm)
  /-- Dependent intersection introduction `isectIntro (x : A) . B [w | p]`. -/
  | isectIntro (x : String) (A B w p : STerm)
  /-- First projection `m.base`. -/
  | isectBase (m : STerm)
  /-- Second projection `m.fiber`. -/
  | isectFiber (m : STerm)
  /-- Lax partial computation modality `Comp A`. -/
  | comp (A : STerm)
  /-- Monadic return `ret e`. -/
  | ret (e : STerm)
  /-- Monadic bind `bind (x :^q <- m) in k`. -/
  | bindComp (q : Grade) (x : String) (m k : STerm)
  /-- General open recursion `fix (self : Comp A) => body`. -/
  | fixComp (self : String) (A body : STerm)
  -- Built-in surface sugar desugaring directly to verified Core definitions:
  /-- Polynomial boolean type `Bool := box polyBool`. -/
  | boolTy
  /-- Boolean literal `true`. -/
  | trueB
  /-- Boolean literal `false`. -/
  | falseB
  /-- Polynomial natural type `Nat := box polyNat`. -/
  | natTy
  /-- Natural numeral literal `0, 1, 2, ...`. -/
  | natLit (n : Nat)
  /-- Successor `succ n`. -/
  | succNat (n : STerm)
  /-- Catamorphic linear duplicator `dupBox P`. -/
  | dupBox (P : PolyDesc)
  /-- Non-dependent polynomial catamorphism `foldBox P R step scrut`. -/
  | foldBox (P : PolyDesc) (R step scrut : STerm)
  /-- Parameterized list type `List A` (`A :^0 U_l`). -/
  | listTy (A : STerm)
  /-- Empty list `nil A`. -/
  | nilList (A : STerm)
  /-- List cell `cons A x xs`. -/
  | consList (A x xs : STerm)
  /-- Linear spine map `mapList A B f xs` for `f : A -> B`. -/
  | mapList (A B f xs : STerm)
  /-- Derived polynomial boolean conditional `ifBool R cond t f`. -/
  | ifBool (R cond t f : STerm)
  /-- Self-refined unit type `SelfUnit`. -/
  | selfUnit
  /-- Canonical inhabitant `selfStar : SelfUnit`. -/
  | selfStar
  /-- Self-refined true boolean type `SelfTrueBool`. -/
  | selfTrueBool
  /-- Canonical inhabitant `selfTrue : SelfTrueBool`. -/
  | selfTrue
  /-- Arity-indexed linear function family `nary : Nat -o U0 -> U0`. -/
  | nary
  /-- Computed `n`-argument linear function type `naryTy n A`. -/
  | naryTy (n A : STerm)
  /-- Unary identity inhabiting `naryTy 1 A`. -/
  | naryId (A : STerm)
  /-- Direct `indBox` discrimination witness `zeroNeOne : Eq Nat 0 1 -> Empty`. -/
  | zeroNeOne
  -- Zero-cost linear refinements & Diehl–Firsov–Stump ornaments (`Core.Refinement`):
  /-- Zero-cost linear refinement type `Refined A (x => P)`. -/
  | refined (A : STerm) (x : String) (P : STerm)
  /-- Zero-cost refinement introduction `refineIntro A (x => P) w h`. -/
  | refineIntro (A : STerm) (x : String) (P w h : STerm)
  /-- Bidirectional checking-mode refinement introduction `refineIntro w h`. -/
  | refineIntroInferred (w h : STerm)
  /-- Zero-cost runtime projection `refineVal m` / `m.val`. -/
  | refineVal (m : STerm)
  /-- Zero-usage static certificate extraction `refineProof (x => P) m`. -/
  | refineProof (x : String) (P m : STerm)
  /-- Linear boolean list `ListBool := Box PolyListBool`. -/
  | listBool
  /-- Empty `ListBool`. -/
  | nilBool
  /-- Linear cons `consBool : Bool -o ListBool -o ListBool`. -/
  | consBool
  /-- Linear length `lenListBool : ListBool -o Nat`. -/
  | lenListBool
  /-- Static `0`-grade length `lenListBool0 : ListBool -0> Nat`. -/
  | lenListBool0
  /-- Linear list append `appListBool : ListBool -o ListBool -o ListBool`. -/
  | appListBool
  /-- Linear natural addition `addNat : Nat -o Nat -o Nat`. -/
  | addNat
  /-- Zero-cost ornamented vector `VecBool n`. -/
  | vecBool (n : STerm)
  /-- Zero-cost forgetful coercion `v2l n : VecBool n -o ListBool`. -/
  | v2l (n : STerm)
  /-- Zero-cost enriching coercion `l2v : Pi (xs :^1 ListBool) -> VecBool (lenListBool0 @0 xs)`. -/
  | l2v
  /-- Unconditional safe linear `vuncons n : VecBool (succ n) -o Bool * VecBool n`. -/
  | vuncons (n : STerm)
  /-- Unconditional zero-cost ornament append `appL2appV n m : VecBool n -o VecBool m -o VecBool (addNat n m)`. -/
  | appL2appV (n m : STerm)
  -- Phase-separated translucent modules (`Mixin.PhaseModule`):
  /-- Non-destructive static projection `projStatic A0 m`. -/
  | projStatic (A₀ m : STerm)
  /-- Translucent sharing signature `WhereStatic A0 Pkg S`. -/
  | whereStatic (A₀ Pkg S : STerm)
  /-- Manifest module introduction `inStatic A0 (x => B) S impl`. -/
  | inStatic (A₀ : STerm) (x : String) (B S impl : STerm)
  /-- Zero-cost manifest-to-abstract subsumption `forgetManifest A0 Pkg S`. -/
  | forgetManifest (A₀ Pkg S : STerm)
  deriving DecidableEq, Repr, Inhabited

/-- Top-level declaration in a `.gds` source file. -/
inductive SDecl where
  /-- File import `import "path/to/lib.gds"`. -/
  | importDecl (path : String)
  /-- Named definition `def name [: Type] := term`. -/
  | defDecl (name : String) (ty : Option STerm) (body : STerm)
  /-- Explicit typecheck assertion `check term : Type`. -/
  | checkDecl (term : STerm) (ty : STerm)
  /-- Standalone expression evaluation `eval term`. -/
  | evalDecl (term : STerm)
  deriving DecidableEq, Repr, Inhabited

/-- A complete parsed `.gds` program. -/
abbrev SProgram := List SDecl

end DisplayedSelf.Surface
