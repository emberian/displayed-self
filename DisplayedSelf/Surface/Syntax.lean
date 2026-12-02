/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.Grades
import DisplayedSelf.Functorial.Dilemma

/-!
# Surface Language AST (`DisplayedSelf.Surface.Syntax`)

Human-readable named abstract syntax for the `.gds` surface language of `λ_GDS`, covering all
31 core `Term` constructors plus ergonomic surface sugar (`Bool`, `Nat`, numeric literals,
`succ`, `dupBox`, `foldBox`, `ifBool`, `SelfUnit`, `SelfTrueBool`, `nary`, `zeroNeOne`) and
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
  /-- Graded application `f @q a` (default juxtaposition `f a` uses grade `1`). -/
  | app (q : Grade) (fn arg : STerm)
  /-- Graded dependent pair type `Sigma (x :^q A) * B` (or `A *^q B`). -/
  | sigma (x : String) (q : Grade) (fst snd : STerm)
  /-- Graded dependent pair introduction `pair^q (x : A, B) (a, b)`. -/
  | pair (q : Grade) (A : STerm) (x : String) (B : STerm) (a b : STerm)
  /-- Graded pair elimination `let (x :^q, y) =^r scrut motive (z => C) in body`. -/
  | letPair (q r : Grade) (z : String) (C : STerm) (x y : String) (scrut body : STerm)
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
  /-- Coproduct type `A + B`. -/
  | sumTy (A B : STerm)
  /-- Left injection `inl A B a`. -/
  | inl (A B a : STerm)
  /-- Right injection `inr A B b`. -/
  | inr (A B b : STerm)
  /-- Dependent sum elimination `case^r scrut motive (z => C) : A + B of inl x => l | inr y => b`. -/
  | caseSum (r : Grade) (z : String) (C A B scrut : STerm) (xl : String) (l : STerm) (xr : String) (b : STerm)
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
  deriving DecidableEq, Repr, Inhabited

/-- Top-level declaration in a `.gds` source file. -/
inductive SDecl where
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
