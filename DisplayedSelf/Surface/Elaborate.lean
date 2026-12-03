/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Surface.Syntax
import DisplayedSelf.Core.Syntax
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.DependentIsect
import DisplayedSelf.Core.FunctorialBox
import DisplayedSelf.Core.Parametricity

/-!
# Surface-to-Core Elaborator (`DisplayedSelf.Surface.Elaborate`)

Resolves named surface binders into de Bruijn indices, inlines top-level `def` bindings (with
automatic shifting under local binders), and desugars surface sugar (`Bool`, `Nat`, numerals,
`dupBox`, `foldBox`, `ifBool`, `SelfUnit`, `SelfTrueBool`, `nary`, `zeroNeOne`) directly into
self-contained `DisplayedSelf.Core.Term` ASTs ready for the verified `Core.Checker`.
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.DependentIsect
open DisplayedSelf.Core.FunctorialBox
open DisplayedSelf.Core.Parametricity

/-- Finds the innermost de Bruijn index of `x` in local binder stack `env`. -/
private def lookupLocal : List String → String → Option Nat
  | [], _ => none
  | y :: ys, x => if y == x then some 0 else (lookupLocal ys x).map (· + 1)

/-- Finds the most recent top-level definition binding for `x`. -/
private def lookupDef : List (String × Term) → String → Option Term
  | [], _ => none
  | (y, t) :: ds, x => if y == x then some t else lookupDef ds x

/-- Elaborates a named surface term `STerm` into a de Bruijn `Core.Term`. -/
def elabTerm (defs : List (String × Term)) (env : List String) : STerm → Except String Term
  | .var x =>
      match lookupLocal env x with
      | some i => .ok (.var i)
      | none =>
          match lookupDef defs x with
          | some t => .ok (if env.isEmpty then t else rename (· + env.length) t)
          | none   => .error s!"elaboration error: unbound identifier '{x}'"
  | .univ l => .ok (.univ l)
  | .pi x q A B => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs (x :: env) B
      pure (.pi q a' b')
  | .lam x q A body => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs (x :: env) body
      pure (.lam q a' b')
  | .app q f a => do
      let f' ← elabTerm defs env f
      let a' ← elabTerm defs env a
      pure (.app q f' a')
  | .sigma x q A B => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs (x :: env) B
      pure (.sigma q a' b')
  | .pair q A x B a b => do
      let aTy ← elabTerm defs env A
      let bTy ← elabTerm defs (x :: env) B
      let a'  ← elabTerm defs env a
      let b'  ← elabTerm defs env b
      pure (.pair q aTy bTy a' b')
  | .letPair q r z C x y scrut body => do
      let c'     ← elabTerm defs (z :: env) C
      let scrut' ← elabTerm defs env scrut
      let body'  ← elabTerm defs (y :: x :: env) body
      pure (.letPair q r c' scrut' body')
  | .eqTy A x y => do
      let a' ← elabTerm defs env A
      let x' ← elabTerm defs env x
      let y' ← elabTerm defs env y
      pure (.eqTy a' x' y')
  | .refl x => do
      let x' ← elabTerm defs env x
      pure (.refl x')
  | .eqElim A z C reflCase x y p => do
      let a' ← elabTerm defs env A
      let c' ← elabTerm defs (z :: env) C
      let r' ← elabTerm defs env reflCase
      let x' ← elabTerm defs env x
      let y' ← elabTerm defs env y
      let p' ← elabTerm defs env p
      pure (.eqElim a' c' r' x' y' p')
  | .empty => .ok .empty
  | .absurd A e => do
      let a' ← elabTerm defs env A
      let e' ← elabTerm defs env e
      pure (.absurd a' e')
  | .unitTy => .ok .unitTy
  | .star => .ok .star
  | .unitElim z C u body => do
      let c' ← elabTerm defs (z :: env) C
      let u' ← elabTerm defs env u
      let b' ← elabTerm defs env body
      pure (.unitElim c' u' b')
  | .sumTy A B => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs env B
      pure (.sumTy a' b')
  | .inl A B a => do
      let aTy ← elabTerm defs env A
      let bTy ← elabTerm defs env B
      let a'  ← elabTerm defs env a
      pure (.inl aTy bTy a')
  | .inr A B b => do
      let aTy ← elabTerm defs env A
      let bTy ← elabTerm defs env B
      let b'  ← elabTerm defs env b
      pure (.inr aTy bTy b')
  | .caseSum r z C A B scrut xl l xr b => do
      let c'     ← elabTerm defs (z :: env) C
      let aTy    ← elabTerm defs env A
      let bTy    ← elabTerm defs env B
      let scrut' ← elabTerm defs env scrut
      let l'     ← elabTerm defs (xl :: env) l
      let b'     ← elabTerm defs (xr :: env) b
      pure (.caseSum r c' aTy bTy scrut' l' b')
  | .box P => .ok (.box (ofPolyDesc P) .unitTy)
  | .roll P arg => do
      let a' ← elabTerm defs env arg
      pure (.roll (ofPolyDesc P) .unitTy a')
  | .indBox P z M step scrut => do
      let m'     ← elabTerm defs (z :: env) M
      let step'  ← elabTerm defs env step
      let scrut' ← elabTerm defs env scrut
      pure (.indBox (ofPolyDesc P) .unitTy m' step' scrut')
  | .isect x A B => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs (x :: env) B
      pure (.isect a' b')
  | .isectIntro x A B w p => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs (x :: env) B
      let w' ← elabTerm defs env w
      let p' ← elabTerm defs env p
      pure (.isectIntro a' b' w' p')
  | .isectBase m => do
      let m' ← elabTerm defs env m
      pure (.isectBase m')
  | .isectFiber m => do
      let m' ← elabTerm defs env m
      pure (.isectFiber m')
  | .comp A => do
      let a' ← elabTerm defs env A
      pure (.comp a')
  | .ret e => do
      let e' ← elabTerm defs env e
      pure (.ret e')
  | .bindComp q x m k => do
      let m' ← elabTerm defs env m
      let k' ← elabTerm defs (x :: env) k
      pure (.bindComp q m' k')
  | .fixComp self A body => do
      let a' ← elabTerm defs env A
      let b' ← elabTerm defs (self :: env) body
      pure (.fixComp a' b')
  -- Built-in surface sugar:
  | .boolTy => .ok boolTy
  | .trueB => .ok trueB
  | .falseB => .ok falseB
  | .natTy => .ok natTy
  | .natLit n => .ok (natLit n)
  | .succNat n => do
      let n' ← elabTerm defs env n
      pure (succNat n')
  | .dupBox P => .ok (dupBox (ofPolyDesc P))
  | .foldBox P R step scrut => do
      let r'     ← elabTerm defs env R
      let step'  ← elabTerm defs env step
      let scrut' ← elabTerm defs env scrut
      pure (foldBox (ofPolyDesc P) .unitTy r' step' scrut')
  | .ifBool R cond t f => do
      let r' ← elabTerm defs env R
      let c' ← elabTerm defs env cond
      let t' ← elabTerm defs env t
      let f' ← elabTerm defs env f
      pure (ifBool r' c' t' f')
  | .selfUnit => .ok SelfUnit
  | .selfStar => .ok selfStar
  | .selfTrueBool => .ok SelfTrueBool
  | .selfTrue => .ok selfTrue
  | .nary => .ok nary
  | .naryTy n A => do
      let n' ← elabTerm defs env n
      let a' ← elabTerm defs env A
      pure (naryTy n' a')
  | .naryId A => do
      let a' ← elabTerm defs env A
      pure (naryId a')
  | .zeroNeOne => .ok directBoxZeroNeOne

/-- An elaborated top-level declaration carrying self-contained `Core.Term`s. -/
inductive ElabDecl where
  | defDecl (name : String) (ty : Option Term) (body : Term)
  | checkDecl (term : Term) (ty : Term)
  | evalDecl (term : Term)
  deriving DecidableEq, Repr

/-- Elaborates an entire `.gds` program sequentially, inlining earlier `def`s into later ones. -/
def elabProgram (decls : SProgram) : Except String (List ElabDecl) := do
  let rec go (defs : List (String × Term)) (acc : List ElabDecl) :
      List SDecl → Except String (List ElabDecl)
    | [] => .ok acc.reverse
    | .defDecl name ty? body :: rest => do
        let ty' ← match ty? with
          | none    => pure none
          | some ty => some <$> elabTerm defs [] ty
        let body' ← elabTerm defs [] body
        go ((name, body') :: defs) (.defDecl name ty' body' :: acc) rest
    | .checkDecl term ty :: rest => do
        let t'  ← elabTerm defs [] term
        let ty' ← elabTerm defs [] ty
        go defs (.checkDecl t' ty' :: acc) rest
    | .evalDecl term :: rest => do
        let t' ← elabTerm defs [] term
        go defs (.evalDecl t' :: acc) rest
  go [] [] decls

end DisplayedSelf.Surface
