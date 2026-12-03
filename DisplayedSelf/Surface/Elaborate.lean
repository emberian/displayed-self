/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Surface.Syntax
import DisplayedSelf.Core.Syntax
import DisplayedSelf.Core.Checker
import DisplayedSelf.Core.PolarizedData
import DisplayedSelf.Core.EvalCheck
import DisplayedSelf.Core.DependentIsect
import DisplayedSelf.Core.FunctorialBox
import DisplayedSelf.Core.Parametricity
import DisplayedSelf.Core.Refinement
import DisplayedSelf.Mixin.PhaseModule

/-!
# Bidirectional & Contextual Surface-to-Core Elaborator (`DisplayedSelf.Surface.Elaborate`)

Resolves named surface binders into de Bruijn indices with:
1. **O(n) Contextual `def` Resolution**: references to earlier top-level `def`s resolve to
   de Bruijn variables `.var i` against a parallel typing context `Γ_defs` rather than copying
   definition bodies exponentially, and closed executable terms are assembled via a linear-size
   shared let-telescope (`wrapLetTelescope`).
2. **Bidirectional Elaboration (`elabTermBi`)**: uses `Core.Checker.inferTypeM` and `whnfCheck`
   to synthesize or check omitted annotations in `pair^q (a, b)`, `let (x :^q, y) =^r scrut in body`,
   `let () = u in body`, and `case^r scrut of inl x => l | inr y => b`.
3. **Full Sugar Coverage**: desugars `Bool`, `Nat`, numerals, `dupBox`, `foldBox`, `ifBool`,
   `SelfUnit`, `SelfTrueBool`, `nary`, `zeroNeOne`, zero-cost `Refined` / `VecBool` / `v2l` / `l2v`,
   and Sterling–Harper `projStatic` / `WhereStatic` / `inStatic` / `sealModule` / `DepMixin`
   directly into verified `DisplayedSelf.Core.Term` ASTs.
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.Checker
open DisplayedSelf.Core.DependentIsect
open DisplayedSelf.Core.FunctorialBox
open DisplayedSelf.Core.Parametricity
open DisplayedSelf.Core.Refinement
open DisplayedSelf.Mixin.PhaseModule

/-- Default elaboration inference fuel for bidirectional checking/synthesis. -/
def elabCheckFuel : Nat := 256

/-- Default conversion fuel for bidirectional WHNF head inspection. -/
def elabConvFuel : Nat := 24

/-- Counts free occurrences of de Bruijn variable `k` in a `Core.Term` (structural, 0 `partial`). -/
private def countVarOcc (k : Nat) : Term → Nat
  | .var i => if i == k then 1 else 0
  | .univ _ | .empty | .unitTy | .star => 0
  | .pi _ A B | .lam _ A B | .sigma _ A B | .isect A B =>
      countVarOcc k A + countVarOcc (k + 1) B
  | .app _ f a | .absurd f a | .sumTy f a =>
      countVarOcc k f + countVarOcc k a
  | .pair _ A B a b | .isectIntro A B a b =>
      countVarOcc k A + countVarOcc (k + 1) B + countVarOcc k a + countVarOcc k b
  | .letPair _ _ C s b =>
      countVarOcc (k + 1) C + countVarOcc k s + countVarOcc (k + 2) b
  | .eqTy A x y | .inl A x y | .inr A x y =>
      countVarOcc k A + countVarOcc k x + countVarOcc k y
  | .refl x | .box _ x | .nuBox _ x | .isectBase x | .isectFiber x | .comp x | .ret x =>
      countVarOcc k x
  | .eqElim A C r x y p =>
      countVarOcc k A + countVarOcc (k + 1) C + countVarOcc k r +
        countVarOcc k x + countVarOcc k y + countVarOcc k p
  | .unitElim C u b =>
      countVarOcc (k + 1) C + countVarOcc k u + countVarOcc k b
  | .caseSum _ C A B s l r =>
      countVarOcc (k + 1) C + countVarOcc k A + countVarOcc k B + countVarOcc k s +
        countVarOcc (k + 1) l + countVarOcc (k + 1) r
  | .roll _ Pa x | .outNu _ Pa x | .ibox _ _ Pa x =>
      countVarOcc k Pa + countVarOcc k x
  | .indBox _ Pa M st s =>
      countVarOcc k Pa + countVarOcc (k + 1) M + countVarOcc k st + countVarOcc k s
  | .unfoldNu _ Pa S c s =>
      countVarOcc k Pa + countVarOcc k S + countVarOcc k c + countVarOcc k s
  | .iroll _ _ Pa i x =>
      countVarOcc k Pa + countVarOcc k i + countVarOcc k x
  | .indIBox _ _ Pa M st i s =>
      countVarOcc k Pa + countVarOcc (k + 2) M + countVarOcc k st + countVarOcc k i + countVarOcc k s
  | .bindComp _ m b =>
      countVarOcc k m + countVarOcc (k + 1) b
  | .fixComp A b =>
      countVarOcc k A + countVarOcc (k + 1) b

/-- Infers a term's type in `Mode.one`, falling back to `Mode.zero` (for type-level / erased functions). -/
private def inferTypeAnyMode (checkFuel convFuel : Nat) (Γ : Ctx) (t : Term) : Option (Usage × Term) :=
  match inferTypeM checkFuel convFuel .one Γ t with
  | some r => some r
  | none   => inferTypeM checkFuel convFuel .zero Γ t

/-- Finds the innermost de Bruijn index of `x` in binder stack `env`. -/
private def lookupLocal : List String → String → Option Nat
  | [], _ => none
  | y :: ys, x => if y == x then some 0 else (lookupLocal ys x).map (· + 1)

/-- Finds the most recent inline definition binding for `x` (used only in transparent fallback). -/
private def lookupDef : List (String × Term) → String → Option Term
  | [], _ => none
  | (y, t) :: ds, x => if y == x then some t else lookupDef ds x

/-- Wraps a contextual term `body` (with free vars referencing `tel`, newest first) into a closed
linear-size $O(n)$ shared let-telescope `((fun (d1 :^w T1) => ...) v1)`. -/
def wrapLetTelescope : List (Term × Term) → Term → Term
  | [], body => body
  | (ty, val) :: rest, body =>
      wrapLetTelescope rest (.app .omega (.lam .omega ty body) val)

/-- Unshifts a type `T` by 1 binder if variable `0` does not occur freely in `T`. -/
private def unshiftType1 (T : Term) : Option Term :=
  unshiftAt 0 T

/-- Unshifts a type `T` by 2 binders if variables `0` and `1` do not occur freely in `T`. -/
private def unshiftType2 (T : Term) : Option Term := do
  let t1 ← unshiftAt 0 T
  unshiftAt 0 t1

/-- Bidirectional surface-to-core elaborator (`0` `partial`, structural on `STerm`).
- `defs`: optional transparent inline definitions (empty in the $O(n)$ contextual path).
- `env`: binder name stack (local binders + contextual top-level `def`s, newest first).
- `Γ`: parallel typing context for `env` (used for bidirectional inference via `Core.Checker`).
- `expected?`: optional expected `Core.Term` type in `Γ` for checking mode. -/
def elabTermBi (defs : List (String × Term)) (env : List String) (Γ : Ctx)
    (expected? : Option Term) (checkFuel : Nat := elabCheckFuel) (convFuel : Nat := elabConvFuel) :
    STerm → Except String Term
  | .var x =>
      match lookupLocal env x with
      | some i => .ok (.var i)
      | none =>
          match lookupDef defs x with
          | some t => .ok (if env.isEmpty then t else rename (· + env.length) t)
          | none   => .error s!"elaboration error: unbound identifier '{x}'"
  | .univ l => .ok (.univ l)
  | .pi x q A B => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel B
      pure (.pi q a' b')
  | .lam x q A body => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let bodyExp? :=
        match expected? with
        | some E =>
            match whnfCheck convFuel E with
            | .pi _ _ B => some B
            | _         => none
        | none => none
      let b' ← elabTermBi defs (x :: env) (a' :: Γ) bodyExp? checkFuel convFuel body
      pure (.lam q a' b')
  | .lamInferred x q? body => do
      match expected? with
      | some E =>
          match whnfCheck convFuel E with
          | .pi qPi A B =>
              let q := q?.getD qPi
              let b' ← elabTermBi defs (x :: env) (A :: Γ) (some B) checkFuel convFuel body
              pure (.lam q A b')
          | _ =>
              .error s!"elaboration error: cannot infer domain type for unannotated 'fun {x} => ...'; expected type is not a Pi type"
      | none =>
          .error s!"elaboration error: cannot infer domain type for unannotated 'fun {x} => ...'; add an expected Pi type or annotate '({x} : A)'"
  | .app q f a => do
      let f' ← elabTermBi defs env Γ none checkFuel convFuel f
      let argExp? :=
        match inferTypeAnyMode checkFuel convFuel Γ f' with
        | some (_, fTy) =>
            match whnfCheck convFuel fTy with
            | .pi _ A _ => some A
            | _         => none
        | none => none
      let a' ← elabTermBi defs env Γ argExp? checkFuel convFuel a
      pure (.app q f' a')
  | .appInferred f a => do
      let f' ← elabTermBi defs env Γ none checkFuel convFuel f
      let (q, argExp?) :=
        match inferTypeAnyMode checkFuel convFuel Γ f' with
        | some (_, fTy) =>
            match whnfCheck convFuel fTy with
            | .pi qPi A _ => (qPi, some A)
            | _           => (.one, none)
        | none => (.one, none)
      let a' ← elabTermBi defs env Γ argExp? checkFuel convFuel a
      pure (.app q f' a')
  | .letVal x q? val body => do
      let v' ← elabTermBi defs env Γ none checkFuel convFuel val
      let (valUsage, valTy) ← match inferTypeAnyMode checkFuel convFuel Γ v' with
        | some (γ, t') => pure (γ, t')
        | none => .error s!"elaboration error: cannot infer type of let-bound '{x}'; add a type annotation 'let {x} : A = ...'"
      let bodyExp? := expected?.map (rename (· + 1))
      let body' ← elabTermBi defs (x :: env) (valTy :: Γ) bodyExp? checkFuel convFuel body
      let q := match q? with
        | some g => g
        | none =>
            let occ := countVarOcc 0 body'
            if occ > 1 && valUsage.all (· == .zero) then .omega else .one
      pure (.app q (.lam q valTy body') v')
  | .letValTyped x q ty val body => do
      let t' ← elabTermBi defs env Γ none checkFuel convFuel ty
      let v' ← elabTermBi defs env Γ (some t') checkFuel convFuel val
      let bodyExp? := expected?.map (rename (· + 1))
      let body' ← elabTermBi defs (x :: env) (t' :: Γ) bodyExp? checkFuel convFuel body
      pure (.app q (.lam q t' body') v')
  | .sigma x q A B => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel B
      pure (.sigma q a' b')
  | .pair q A x B a b => do
      let aTy ← elabTermBi defs env Γ none checkFuel convFuel A
      let bTy ← elabTermBi defs (x :: env) (aTy :: Γ) none checkFuel convFuel B
      let a'  ← elabTermBi defs env Γ (some aTy) checkFuel convFuel a
      let b'  ← elabTermBi defs env Γ (some (subst0 a' bTy)) checkFuel convFuel b
      pure (.pair q aTy bTy a' b')
  | .pairInferred q a b => do
      -- Bidirectional checking mode first: if expected type is Σ (x :^q A) * B, use A and B!
      match expected? with
      | some E =>
          match whnfCheck convFuel E with
          | .sigma _ aTy bTy =>
              let a' ← elabTermBi defs env Γ (some aTy) checkFuel convFuel a
              let b' ← elabTermBi defs env Γ (some (subst0 a' bTy)) checkFuel convFuel b
              pure (.pair q aTy bTy a' b')
          | _ =>
              -- Fall back to synthesis mode
              let a' ← elabTermBi defs env Γ none checkFuel convFuel a
              let b' ← elabTermBi defs env Γ none checkFuel convFuel b
              let modeA := if q == .zero then Mode.zero else Mode.one
              let aTy ← match inferTypeM checkFuel convFuel modeA Γ a' with
                | some (_, t) => pure t
                | none => .error "elaboration error: cannot infer first component type of 'pair'; add explicit type annotation"
              let bTy ← match inferTypeM checkFuel convFuel .one Γ b' with
                | some (_, t) => pure t
                | none => .error "elaboration error: cannot infer second component type of 'pair'; add explicit type annotation"
              pure (.pair q aTy (rename (· + 1) bTy) a' b')
      | none =>
          let a' ← elabTermBi defs env Γ none checkFuel convFuel a
          let b' ← elabTermBi defs env Γ none checkFuel convFuel b
          let modeA := if q == .zero then Mode.zero else Mode.one
          let aTy ← match inferTypeM checkFuel convFuel modeA Γ a' with
            | some (_, t) => pure t
            | none => .error "elaboration error: cannot infer first component type of 'pair'; add explicit type annotation"
          let bTy ← match inferTypeM checkFuel convFuel .one Γ b' with
            | some (_, t) => pure t
            | none => .error "elaboration error: cannot infer second component type of 'pair'; add explicit type annotation"
          pure (.pair q aTy (rename (· + 1) bTy) a' b')
  | .letPair q r z C x y scrut body => do
      let scrut' ← elabTermBi defs env Γ none checkFuel convFuel scrut
      let (aTy, bTy) :=
        match inferTypeM checkFuel convFuel .one Γ scrut' with
        | some (_, sTy) =>
            match whnfCheck convFuel sTy with
            | .sigma _ A B => (A, B)
            | _            => (.unitTy, .unitTy)
        | none => (.unitTy, .unitTy)
      let sTy := Term.sigma q aTy bTy
      let c'     ← elabTermBi defs (z :: env) (sTy :: Γ) none checkFuel convFuel C
      let body'  ← elabTermBi defs (y :: x :: env) (bTy :: aTy :: Γ)
        (some (pairMotive q aTy bTy c')) checkFuel convFuel body
      pure (.letPair q r c' scrut' body')
  | .letPairInferred q r x y scrut body => do
      let scrut' ← elabTermBi defs env Γ none checkFuel convFuel scrut
      let (aTy, bTy) ←
        match inferTypeM checkFuel convFuel .one Γ scrut' with
        | some (_, sTy) =>
            match whnfCheck convFuel sTy with
            | .sigma _ A B => pure (A, B)
            | _            => .error "elaboration error: 'let (x, y) = ...' scrutinee does not have a Sigma type"
        | none => .error "elaboration error: cannot infer Sigma type of scrutinee in 'let (x, y) = ...'"
      match expected? with
      | some E =>
          let body' ← elabTermBi defs (y :: x :: env) (bTy :: aTy :: Γ)
            (some (rename (· + 2) E)) checkFuel convFuel body
          pure (.letPair q r (rename (· + 1) E) scrut' body')
      | none =>
          let body' ← elabTermBi defs (y :: x :: env) (bTy :: aTy :: Γ) none checkFuel convFuel body
          let bodyTy ← match inferTypeM checkFuel convFuel .one (bTy :: aTy :: Γ) body' with
            | some (_, t) => pure t
            | none => .error "elaboration error: cannot infer body type of 'let (x, y) = ...'; add an explicit 'motive'"
          let outTy ← match unshiftType2 bodyTy with
            | some t => pure t
            | none => .error "elaboration error: body type of 'let (x, y) = ...' depends on pair binders; add an explicit 'motive'"
          pure (.letPair q r (rename (· + 1) outTy) scrut' body')
  | .eqTy A x y => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let x' ← elabTermBi defs env Γ (some a') checkFuel convFuel x
      let y' ← elabTermBi defs env Γ (some a') checkFuel convFuel y
      pure (.eqTy a' x' y')
  | .refl x => do
      let x' ← elabTermBi defs env Γ none checkFuel convFuel x
      pure (.refl x')
  | .eqElim A z C reflCase x y p => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let c' ← elabTermBi defs (z :: env) (a' :: Γ) none checkFuel convFuel C
      let x' ← elabTermBi defs env Γ (some a') checkFuel convFuel x
      let y' ← elabTermBi defs env Γ (some a') checkFuel convFuel y
      let r' ← elabTermBi defs env Γ (some (subst0 x' c')) checkFuel convFuel reflCase
      let p' ← elabTermBi defs env Γ (some (.eqTy a' x' y')) checkFuel convFuel p
      pure (.eqElim a' c' r' x' y' p')
  | .empty => .ok .empty
  | .absurd A e => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let e' ← elabTermBi defs env Γ (some .empty) checkFuel convFuel e
      pure (.absurd a' e')
  | .unitTy => .ok .unitTy
  | .star => .ok .star
  | .unitElim z C u body => do
      let c' ← elabTermBi defs (z :: env) (.unitTy :: Γ) none checkFuel convFuel C
      let u' ← elabTermBi defs env Γ (some .unitTy) checkFuel convFuel u
      let b' ← elabTermBi defs env Γ (some (subst0 .star c')) checkFuel convFuel body
      pure (.unitElim c' u' b')
  | .unitElimInferred u body => do
      let u' ← elabTermBi defs env Γ (some .unitTy) checkFuel convFuel u
      match expected? with
      | some E =>
          let b' ← elabTermBi defs env Γ (some E) checkFuel convFuel body
          pure (.unitElim (rename (· + 1) E) u' b')
      | none =>
          let b' ← elabTermBi defs env Γ none checkFuel convFuel body
          let outTy ← match inferTypeM checkFuel convFuel .one Γ b' with
            | some (_, t) => pure t
            | none => .error "elaboration error: cannot infer body type of 'let () = ...'; add an explicit 'motive'"
          pure (.unitElim (rename (· + 1) outTy) u' b')
  | .sumTy A B => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs env Γ none checkFuel convFuel B
      pure (.sumTy a' b')
  | .inl A B a => do
      let aTy ← elabTermBi defs env Γ none checkFuel convFuel A
      let bTy ← elabTermBi defs env Γ none checkFuel convFuel B
      let a'  ← elabTermBi defs env Γ (some aTy) checkFuel convFuel a
      pure (.inl aTy bTy a')
  | .inlInferred a => do
      match expected? with
      | some E =>
          match whnfCheck convFuel E with
          | .sumTy aTy bTy =>
              let a' ← elabTermBi defs env Γ (some aTy) checkFuel convFuel a
              pure (.inl aTy bTy a')
          | _ =>
              .error "elaboration error: cannot infer sum type for unannotated 'inl'; expected type is not 'A + B'"
      | none =>
          .error "elaboration error: cannot infer sum type for unannotated 'inl'; provide an expected type or write 'inl A B a'"
  | .inr A B b => do
      let aTy ← elabTermBi defs env Γ none checkFuel convFuel A
      let bTy ← elabTermBi defs env Γ none checkFuel convFuel B
      let b'  ← elabTermBi defs env Γ (some bTy) checkFuel convFuel b
      pure (.inr aTy bTy b')
  | .inrInferred b => do
      match expected? with
      | some E =>
          match whnfCheck convFuel E with
          | .sumTy aTy bTy =>
              let b' ← elabTermBi defs env Γ (some bTy) checkFuel convFuel b
              pure (.inr aTy bTy b')
          | _ =>
              .error "elaboration error: cannot infer sum type for unannotated 'inr'; expected type is not 'A + B'"
      | none =>
          .error "elaboration error: cannot infer sum type for unannotated 'inr'; provide an expected type or write 'inr A B b'"
  | .caseSum r z C A B scrut xl l xr b => do
      let aTy    ← elabTermBi defs env Γ none checkFuel convFuel A
      let bTy    ← elabTermBi defs env Γ none checkFuel convFuel B
      let c'     ← elabTermBi defs (z :: env) (.sumTy aTy bTy :: Γ) none checkFuel convFuel C
      let scrut' ← elabTermBi defs env Γ (some (.sumTy aTy bTy)) checkFuel convFuel scrut
      let l'     ← elabTermBi defs (xl :: env) (aTy :: Γ) (some (inlMotive aTy bTy c')) checkFuel convFuel l
      let b'     ← elabTermBi defs (xr :: env) (bTy :: Γ) (some (inrMotive aTy bTy c')) checkFuel convFuel b
      pure (.caseSum r c' aTy bTy scrut' l' b')
  | .caseSumInferred r scrut xl l xr b => do
      let scrut' ← elabTermBi defs env Γ none checkFuel convFuel scrut
      let (aTy, bTy) ←
        match inferTypeM checkFuel convFuel .one Γ scrut' with
        | some (_, sTy) =>
            match whnfCheck convFuel sTy with
            | .sumTy A B => pure (A, B)
            | _          => .error "elaboration error: 'case' scrutinee does not have a sum type 'A + B'"
        | none => .error "elaboration error: cannot infer sum type of 'case' scrutinee; add explicit 'motive ... : A + B'"
      match expected? with
      | some E =>
          let l' ← elabTermBi defs (xl :: env) (aTy :: Γ) (some (rename (· + 1) E)) checkFuel convFuel l
          let b' ← elabTermBi defs (xr :: env) (bTy :: Γ) (some (rename (· + 1) E)) checkFuel convFuel b
          pure (.caseSum r (rename (· + 1) E) aTy bTy scrut' l' b')
      | none =>
          let l' ← elabTermBi defs (xl :: env) (aTy :: Γ) none checkFuel convFuel l
          let lTy ← match inferTypeM checkFuel convFuel .one (aTy :: Γ) l' with
            | some (_, t) => pure t
            | none => .error "elaboration error: cannot infer left branch type of 'case'; add an explicit 'motive'"
          let outTy ← match unshiftType1 lTy with
            | some t => pure t
            | none => .error "elaboration error: branch type of 'case' depends on branch binder; add an explicit 'motive'"
          let b' ← elabTermBi defs (xr :: env) (bTy :: Γ) (some (rename (· + 1) outTy)) checkFuel convFuel b
          pure (.caseSum r (rename (· + 1) outTy) aTy bTy scrut' l' b')
  | .box P => .ok (.box (ofPolyDesc P) .unitTy)
  | .roll P arg => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel arg
      pure (.roll (ofPolyDesc P) .unitTy a')
  | .indBox P z M step scrut => do
      let m'     ← elabTermBi defs (z :: env) (.box (ofPolyDesc P) .unitTy :: Γ) none checkFuel convFuel M
      let step'  ← elabTermBi defs env Γ none checkFuel convFuel step
      let scrut' ← elabTermBi defs env Γ (some (.box (ofPolyDesc P) .unitTy)) checkFuel convFuel scrut
      pure (.indBox (ofPolyDesc P) .unitTy m' step' scrut')
  | .isect x A B => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel B
      pure (.isect a' b')
  | .isectIntro x A B w p => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel B
      let w' ← elabTermBi defs env Γ (some a') checkFuel convFuel w
      let p' ← elabTermBi defs env Γ (some (subst0 w' b')) checkFuel convFuel p
      pure (.isectIntro a' b' w' p')
  | .isectBase m => do
      let m' ← elabTermBi defs env Γ none checkFuel convFuel m
      pure (.isectBase m')
  | .isectFiber m => do
      let m' ← elabTermBi defs env Γ none checkFuel convFuel m
      pure (.isectFiber m')
  | .comp A => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      pure (.comp a')
  | .ret e => do
      let eExp? :=
        match expected? with
        | some E =>
            match whnfCheck convFuel E with
            | .comp A => some A
            | _       => none
        | none => none
      let e' ← elabTermBi defs env Γ eExp? checkFuel convFuel e
      pure (.ret e')
  | .bindComp q x m k => do
      let m' ← elabTermBi defs env Γ none checkFuel convFuel m
      let xTy :=
        match inferTypeM checkFuel convFuel .one Γ m' with
        | some (_, mTy) =>
            match whnfCheck convFuel mTy with
            | .comp A => A
            | _       => .unitTy
        | none => .unitTy
      let kExp? := expected?.map (rename (· + 1))
      let k' ← elabTermBi defs (x :: env) (xTy :: Γ) kExp? checkFuel convFuel k
      pure (.bindComp q m' k')
  | .fixComp self A body => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs (self :: env) (.comp a' :: Γ) (some (.comp (rename (· + 1) a'))) checkFuel convFuel body
      pure (.fixComp a' b')
  -- Built-in surface sugar:
  | .boolTy => .ok boolTy
  | .trueB => .ok trueB
  | .falseB => .ok falseB
  | .natTy => .ok natTy
  | .natLit n => .ok (natLit n)
  | .succNat n => do
      let n' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel n
      pure (succNat n')
  | .listTy A => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      pure (PolarizedData.ListBox a')
  | .nilList A => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      pure (PolarizedData.nilBox a')
  | .consList A x xs => do
      let a'  ← elabTermBi defs env Γ none checkFuel convFuel A
      let x'  ← elabTermBi defs env Γ (some a') checkFuel convFuel x
      let xs' ← elabTermBi defs env Γ (some (PolarizedData.ListBox a')) checkFuel convFuel xs
      pure (PolarizedData.consBox a' x' xs')
  | .mapList A B f xs => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let b' ← elabTermBi defs env Γ none checkFuel convFuel B
      let level (T : Term) : Except String Nat :=
        match inferTypeAnyMode checkFuel convFuel Γ T with
        | some (_, U) =>
            match whnfCheck convFuel U with
            | .univ l => .ok l
            | _ => .error "elaboration error: 'mapList' element type is not a type"
        | none => .error "elaboration error: cannot infer the universe of a 'mapList' element type"
      let l₁ ← level a'
      let l₂ ← level b'
      let f'  ← elabTermBi defs env Γ (some (.pi .one a' (rename (· + 1) b'))) checkFuel convFuel f
      let xs' ← elabTermBi defs env Γ (some (PolarizedData.ListBox a')) checkFuel convFuel xs
      pure (.app .one (.app .omega (.app .zero (.app .zero (PolarizedData.mapList l₁ l₂) a') b') f') xs')
  | .dupBox P => .ok (dupBox (ofPolyDesc P))
  | .foldBox P R step scrut => do
      let r'     ← elabTermBi defs env Γ none checkFuel convFuel R
      let step'  ← elabTermBi defs env Γ none checkFuel convFuel step
      let scrut' ← elabTermBi defs env Γ (some (.box (ofPolyDesc P) .unitTy)) checkFuel convFuel scrut
      pure (foldBox (ofPolyDesc P) .unitTy r' step' scrut')
  | .ifBool R cond t f => do
      let r' ← elabTermBi defs env Γ none checkFuel convFuel R
      let c' ← elabTermBi defs env Γ (some boolTy) checkFuel convFuel cond
      let t' ← elabTermBi defs env Γ (some r') checkFuel convFuel t
      let f' ← elabTermBi defs env Γ (some r') checkFuel convFuel f
      pure (ifBool r' c' t' f')
  | .selfUnit => .ok SelfUnit
  | .selfStar => .ok selfStar
  | .selfTrueBool => .ok SelfTrueBool
  | .selfTrue => .ok selfTrue
  | .nary => .ok nary
  | .naryTy n A => do
      let n' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel n
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      pure (naryTy n' a')
  | .naryId A => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      pure (naryId a')
  | .zeroNeOne => .ok directBoxZeroNeOne
  -- Zero-cost linear refinements & ornaments (`Core.Refinement`):
  | .refined A x P => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let p' ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel P
      pure (Refined a' p')
  | .refineIntro A x P w h => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A
      let p' ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel P
      let w' ← elabTermBi defs env Γ (some a') checkFuel convFuel w
      let h' ← elabTermBi defs env Γ (some (subst0 w' p')) checkFuel convFuel h
      pure (refineIntro a' p' w' h')
  | .refineIntroInferred w h => do
      match expected? with
      | some E =>
          match whnfCheck convFuel E with
          | .isect aTy (.sigma .zero pTy _) =>
              let w' ← elabTermBi defs env Γ (some aTy) checkFuel convFuel w
              let h' ← elabTermBi defs env Γ (some (subst0 w' pTy)) checkFuel convFuel h
              pure (refineIntro aTy pTy w' h')
          | _ =>
              .error "elaboration error: cannot infer Refined type for 2-argument 'refineIntro w h'; expected type is not 'Refined A (x => P)'"
      | none =>
          .error "elaboration error: cannot infer Refined type for 2-argument 'refineIntro w h'; provide an expected type or write 'refineIntro A (x => P) w h'"
  | .refineVal m => do
      let m' ← elabTermBi defs env Γ none checkFuel convFuel m
      pure (refineVal m')
  | .refineProof x P m => do
      let m' ← elabTermBi defs env Γ none checkFuel convFuel m
      let aTy :=
        match inferTypeM checkFuel convFuel .one Γ m' with
        | some (_, mTy) =>
            match whnfCheck convFuel mTy with
            | .isect A _ => A
            | _          => .unitTy
        | none => .unitTy
      let p' ← elabTermBi defs (x :: env) (aTy :: Γ) none checkFuel convFuel P
      pure (refineProof p' m')
  | .listBool => .ok ListBool
  | .nilBool => .ok nilBool
  | .consBool => .ok consBoolFn
  | .lenListBool => .ok lenListBool
  | .lenListBool0 => .ok lenListBool0
  | .appListBool => .ok appListBool
  | .addNat => .ok addNat
  | .vecBool n => do
      let n' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel n
      pure (VecBool n')
  | .v2l n => do
      let n' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel n
      pure (v2l n')
  | .l2v => .ok l2v
  | .vuncons n => do
      let n' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel n
      pure (vuncons n')
  | .appL2appV n m => do
      let n' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel n
      let m' ← elabTermBi defs env Γ (some natTy) checkFuel convFuel m
      pure (appL2appVUncond n' m')
  -- Phase-separated translucent modules (`Mixin.PhaseModule`):
  | .projStatic A₀ m => do
      let a' ← elabTermBi defs env Γ none checkFuel convFuel A₀
      let m' ← elabTermBi defs env Γ none checkFuel convFuel m
      pure (projStatic a' m')
  | .whereStatic A₀ Pkg S => do
      let a'   ← elabTermBi defs env Γ none checkFuel convFuel A₀
      let pkg' ← elabTermBi defs env Γ none checkFuel convFuel Pkg
      let s'   ← elabTermBi defs env Γ (some a') checkFuel convFuel S
      pure (WhereStatic a' pkg' s')
  | .inStatic A₀ x B S impl => do
      let a'    ← elabTermBi defs env Γ none checkFuel convFuel A₀
      let b'    ← elabTermBi defs (x :: env) (a' :: Γ) none checkFuel convFuel B
      let s'    ← elabTermBi defs env Γ (some a') checkFuel convFuel S
      let impl' ← elabTermBi defs env Γ (some (subst0 s' b')) checkFuel convFuel impl
      pure (inStatic a' b' s' impl')
  | .forgetManifest A₀ Pkg S => do
      let a'   ← elabTermBi defs env Γ none checkFuel convFuel A₀
      let pkg' ← elabTermBi defs env Γ none checkFuel convFuel Pkg
      let s'   ← elabTermBi defs env Γ (some a') checkFuel convFuel S
      pure (forgetManifest a' pkg' s')

/-- Backward-compatible single-term elaborator (with empty typing context). -/
def elabTerm (defs : List (String × Term)) (env : List String) (t : STerm) : Except String Term :=
  elabTermBi defs env (List.replicate env.length .unitTy) none elabCheckFuel elabConvFuel t

/-- An elaborated top-level declaration carrying self-contained `Core.Term`s. -/
inductive ElabDecl where
  | defDecl (name : String) (ty : Option Term) (body : Term)
  | checkDecl (term : Term) (ty : Term)
  | evalDecl (term : Term)
  deriving DecidableEq, Repr

/-- Elaborates a `.gds` program into closed `ElabDecl`s using the transparent fallback path
(prefer `Surface.checkSource` for $O(n)$ contextual checking and shared let-telescope execution). -/
def elabProgram (decls : SProgram) : Except String (List ElabDecl) := do
  let rec go (defs : List (String × Term)) (acc : List ElabDecl) :
      List SDecl → Except String (List ElabDecl)
    | [] => .ok acc.reverse
    | .importDecl _ :: rest => go defs acc rest
    | .defDecl name ty? body :: rest => do
        let ty' ← match ty? with
          | none    => pure none
          | some ty => some <$> elabTermBi defs [] [] none elabCheckFuel elabConvFuel ty
        let body' ← elabTermBi defs [] [] ty' elabCheckFuel elabConvFuel body
        go ((name, body') :: defs) (.defDecl name ty' body' :: acc) rest
    | .checkDecl term ty :: rest => do
        let ty' ← elabTermBi defs [] [] none elabCheckFuel elabConvFuel ty
        let t'  ← elabTermBi defs [] [] (some ty') elabCheckFuel elabConvFuel term
        go defs (.checkDecl t' ty' :: acc) rest
    | .evalDecl term :: rest => do
        let t' ← elabTermBi defs [] [] none elabCheckFuel elabConvFuel term
        go defs (.evalDecl t' :: acc) rest
  go [] [] decls

end DisplayedSelf.Surface
