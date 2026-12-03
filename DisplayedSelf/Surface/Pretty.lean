/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.HeapSemantics
import DisplayedSelf.Core.DependentIsect
import DisplayedSelf.Core.Parametricity
import DisplayedSelf.Core.PolarizedData

/-!
# Pretty-Printer for `λ_GDS` Terms, Erased Runtime Terms, and Graded Heaps (`DisplayedSelf.Surface.Pretty`)

Formats de Bruijn `Core.Term`, erased `Core.RTerm`, `PolyDesc`, `Grade`, and graded `HeapConfig`
values into readable `.gds`-compatible syntax with automatic recognition of polynomial `Bool`/`Nat`
literals, `SelfUnit`/`SelfTrueBool`, non-dependent arrows (`-o`, `->`, `-0>`), and physical heap
cell addresses (`@0 :^0`, `@1 :^1`, ...).
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Core
open DisplayedSelf.Core.DependentIsect
open DisplayedSelf.Core.HeapSemantics
open DisplayedSelf.Core.Parametricity (nary naryTy)
open DisplayedSelf.Functorial.Dilemma (PolyDesc)

/-- Pretty-prints a QTT grade (`0`, `1`, `ω`). -/
def prettyGrade : Grade → String
  | .zero  => "0"
  | .one   => "1"
  | .omega => "ω"

/-- Pretty-prints a usage vector as `[g0, g1, ...]`. -/
def prettyUsage (γ : Usage) : String :=
  "[" ++ String.intercalate ", " (γ.map prettyGrade) ++ "]"

/-- Pretty-prints a polynomial functor description `PPolyDesc`, recognizing standard aliases. -/
def prettyPolyDesc : PPolyDesc → String
  | p =>
      if p == ppolyUnit then "PolyUnit"
      else if p == ppolyBool then "PolyBool"
      else if p == ppolyNat then "PolyNat"
      else if p == ppolyListBool then "PolyListBool"
      else if p == ppolyBinTree then "PolyBinTree"
      else prettyPolyRaw p
where
  prettyPolyRaw : PPolyDesc → String
    | .void       => "void"
    | .unit       => "unit"
    | .param      => "A"
    | .recVar     => "X"
    | .sum P₁ P₂  => s!"({prettyPolyRaw P₁} + {prettyPolyRaw P₂})"
    | .prod P₁ P₂ => s!"({prettyPolyRaw P₁} * {prettyPolyRaw P₂})"

/-- Recognizes a polynomial natural number literal encoded over `box polyNat`. -/
def asNatLit : Term → Option Nat
  | .roll P .unitTy (.inl .unitTy (.box P' .unitTy) .star) =>
      if P == ppolyNat && P' == ppolyNat then some 0 else none
  | .roll P .unitTy (.inr .unitTy (.box P' .unitTy) n) =>
      if P == ppolyNat && P' == ppolyNat then
        (asNatLit n).map (· + 1)
      else none
  | _ => none

/-- Recognizes an erased runtime natural literal `rNat n` (when ≥ 1, since `rZero = rTrue = rInl rUnit`). -/
def asRNat : RTerm → Option Nat
  | .rInl .rUnit => some 0
  | .rInr n      => (asRNat n).map (· + 1)
  | _            => none

/-- Generates a fresh readable binder name at binding depth `d`. -/
private def freshName (env : List String) (stem : String := "x") : String :=
  let base := s!"{stem}{env.length}"
  if env.contains base then s!"{stem}{env.length}'" else base

/-- Looks up a de Bruijn variable name in `env`, falling back to `#i`. -/
private def lookupName (env : List String) (i : Nat) : String :=
  match lookupCtx env i with
  | some n => n
  | none   => s!"#{i}"

private def parensIf (cond : Bool) (s : String) : String :=
  if cond then s!"({s})" else s

/-- Pretty-prints a `Core.Term` under a binder name stack `env` (innermost first) and precedence `prec`
(`0` = top-level, `1` = sum/prod, `2` = app, `3` = atom). -/
def prettyTermAux (env : List String) (prec : Nat) (t : Term) : String :=
  if t == boolTy then "Bool"
  else if t == natTy then "Nat"
  else if t == trueB then "true"
  else if t == falseB then "false"
  else if t == SelfUnit then "SelfUnit"
  else if t == selfStar then "selfStar"
  else if t == SelfTrueBool then "SelfTrueBool"
  else if t == selfTrue then "selfTrue"
  else if t == nary then "nary"
  else
    match asNatLit t with
    | some n => toString n
    | none =>
      match t with
      | .var i => lookupName env i
      | .univ l => s!"U{l}"
      | .pi q A B =>
          let s :=
            if !freeIn 0 B then
              let aStr := prettyTermAux env 1 A
              let bStr := prettyTermAux ("_" :: env) 0 B
              match q with
              | .zero  => s!"{aStr} -0> {bStr}"
              | .one   => s!"{aStr} -o {bStr}"
              | .omega => s!"{aStr} -> {bStr}"
            else
              let x := freshName env
              let aStr := prettyTermAux env 0 A
              let bStr := prettyTermAux (x :: env) 0 B
              s!"Pi ({x} :^{prettyGrade q} {aStr}) -> {bStr}"
          parensIf (prec > 0) s
      | .lam q A body =>
          let x := freshName env
          let s := s!"fun ({x} :^{prettyGrade q} {prettyTermAux env 0 A}) => {prettyTermAux (x :: env) 0 body}"
          parensIf (prec > 0) s
      | .app .omega (.app .omega (.indBox P Pa M step n) A) a =>
          if P == ppolyNat && Pa == .unitTy && A == a && Term.app .omega (.app .omega (.indBox P Pa M step n) A) a == naryTy n A then
            parensIf (prec > 2) s!"naryTy {prettyTermAux env 3 n} {prettyTermAux env 3 A}"
          else
            let fStr := prettyTermAux env 2 (.app .omega (.indBox P Pa M step n) A)
            let aStr := prettyTermAux env 3 a
            parensIf (prec > 2) s!"{fStr} @ω {aStr}"
      | .app q f a =>
          let fStr := prettyTermAux env 2 f
          let aStr := prettyTermAux env 3 a
          let s := match q with
            | .one => s!"{fStr} {aStr}"
            | _    => s!"{fStr} @{prettyGrade q} {aStr}"
          parensIf (prec > 2) s
      | .sigma q A B =>
          let s :=
            if !freeIn 0 B then
              let aStr := prettyTermAux env 2 A
              let bStr := prettyTermAux ("_" :: env) 1 B
              match q with
              | .one => s!"{aStr} * {bStr}"
              | _    => s!"{aStr} *^{prettyGrade q} {bStr}"
            else
              let x := freshName env
              s!"Sigma ({x} :^{prettyGrade q} {prettyTermAux env 0 A}) * {prettyTermAux (x :: env) 0 B}"
          parensIf (prec > 1) s
      | .pair q A B a b =>
          let s :=
            if !freeIn 0 B then
              s!"pair^{prettyGrade q} ({prettyTermAux env 0 A}, {prettyTermAux ("_" :: env) 0 B}) ({prettyTermAux env 0 a}, {prettyTermAux env 0 b})"
            else
              let x := freshName env
              s!"pair^{prettyGrade q} ({x} : {prettyTermAux env 0 A}, {prettyTermAux (x :: env) 0 B}) ({prettyTermAux env 0 a}, {prettyTermAux env 0 b})"
          parensIf (prec > 2) s
      | .letPair q r C scrut body =>
          let z := freshName env "z"
          let x := freshName env "x"
          let y := freshName (x :: env) "y"
          let s :=
            s!"let ({x} :^{prettyGrade q}, {y}) =^{prettyGrade r} {prettyTermAux env 0 scrut} motive ({z} => {prettyTermAux (z :: env) 0 C}) in {prettyTermAux (y :: x :: env) 0 body}"
          parensIf (prec > 0) s
      | .eqTy A x y =>
          parensIf (prec > 2) s!"Eq {prettyTermAux env 3 A} {prettyTermAux env 3 x} {prettyTermAux env 3 y}"
      | .refl x =>
          parensIf (prec > 2) s!"refl {prettyTermAux env 3 x}"
      | .eqElim A C r x y p =>
          let z := freshName env "z"
          parensIf (prec > 2)
            s!"eqElim {prettyTermAux env 3 A} ({z} => {prettyTermAux (z :: env) 0 C}) {prettyTermAux env 3 r} {prettyTermAux env 3 x} {prettyTermAux env 3 y} {prettyTermAux env 3 p}"
      | .empty => "Empty"
      | .absurd A e =>
          parensIf (prec > 2) s!"absurd {prettyTermAux env 3 A} {prettyTermAux env 3 e}"
      | .unitTy => "Unit"
      | .star => "()"
      | .unitElim C u body =>
          let z := freshName env "z"
          let s := s!"let () = {prettyTermAux env 0 u} motive ({z} => {prettyTermAux (z :: env) 0 C}) in {prettyTermAux env 0 body}"
          parensIf (prec > 0) s
      | .sumTy A B =>
          parensIf (prec > 1) s!"{prettyTermAux env 2 A} + {prettyTermAux env 1 B}"
      | .inl A B a =>
          parensIf (prec > 2) s!"inl {prettyTermAux env 3 A} {prettyTermAux env 3 B} {prettyTermAux env 3 a}"
      | .inr A B b =>
          parensIf (prec > 2) s!"inr {prettyTermAux env 3 A} {prettyTermAux env 3 B} {prettyTermAux env 3 b}"
      | .caseSum r C A B scrut l b =>
          let z := freshName env "z"
          let xl := freshName env "l"
          let xr := freshName env "r"
          let s :=
            s!"case^{prettyGrade r} {prettyTermAux env 0 scrut} motive ({z} => {prettyTermAux (z :: env) 0 C}) : {prettyTermAux env 2 A} + {prettyTermAux env 2 B} of inl {xl} => {prettyTermAux (xl :: env) 0 l} | inr {xr} => {prettyTermAux (xr :: env) 0 b}"
          parensIf (prec > 0) s
      | .box P Pa =>
          if P == ppolyList then parensIf (prec > 2) s!"List {prettyTermAux env 3 Pa}" else
          parensIf (prec > 2) ((if Pa == .unitTy then s!"Box {prettyPolyDesc P}" else s!"Box {prettyPolyDesc P}" ++ " " ++ prettyTermAux env 3 Pa))
      | .roll P Pa arg =>
          let generic := parensIf (prec > 2) ((if Pa == .unitTy then s!"roll {prettyPolyDesc P}" else s!"roll {prettyPolyDesc P}" ++ " " ++ prettyTermAux env 3 Pa) ++ s!" {prettyTermAux env 3 arg}")
          if P == ppolyList then
            match arg with
            | .inl _ _ _ => parensIf (prec > 2) s!"nil {prettyTermAux env 3 Pa}"
            | .inr _ _ (.pair _ _ _ hd tl) =>
                parensIf (prec > 2) s!"cons {prettyTermAux env 3 Pa} {prettyTermAux env 3 hd} {prettyTermAux env 3 tl}"
            | _ => generic
          else generic
      | .indBox P Pa M step scrut =>
          let z := freshName env "z"
          parensIf (prec > 2)
            ((if Pa == .unitTy then s!"indBox {prettyPolyDesc P}" else s!"indBox {prettyPolyDesc P}" ++ " " ++ prettyTermAux env 3 Pa) ++
              s!" ({z} => {prettyTermAux (z :: env) 0 M}) {prettyTermAux env 3 step} {prettyTermAux env 3 scrut}")
      | .nuBox P Pa =>
          parensIf (prec > 2) ((if Pa == .unitTy then s!"Nu {prettyPolyDesc P}" else s!"Nu {prettyPolyDesc P}" ++ " " ++ prettyTermAux env 3 Pa))
      | .unfoldNu P Pa S coalg seed =>
          parensIf (prec > 2)
            ((if Pa == .unitTy then s!"unfoldNu {prettyPolyDesc P}" else s!"unfoldNu {prettyPolyDesc P}" ++ " " ++ prettyTermAux env 3 Pa) ++
              s!" {prettyTermAux env 3 S} {prettyTermAux env 3 coalg} {prettyTermAux env 3 seed}")
      | .outNu P Pa t =>
          parensIf (prec > 2) ((if Pa == .unitTy then s!"outNu {prettyPolyDesc P}" else s!"outNu {prettyPolyDesc P}" ++ " " ++ prettyTermAux env 3 Pa) ++ s!" {prettyTermAux env 3 t}")
      | .ibox I _ Pa idx =>
          parensIf (prec > 2) ((if Pa == .unitTy then s!"IBox {prettyPolyDesc I}" else s!"IBox {prettyPolyDesc I}" ++ " " ++ prettyTermAux env 3 Pa) ++ s!" {prettyTermAux env 3 idx}")
      | .iroll I _ Pa idx arg =>
          parensIf (prec > 2)
            ((if Pa == .unitTy then s!"iroll {prettyPolyDesc I}" else s!"iroll {prettyPolyDesc I}" ++ " " ++ prettyTermAux env 3 Pa) ++
              s!" {prettyTermAux env 3 idx} {prettyTermAux env 3 arg}")
      | .indIBox I _ Pa M step idx scrut =>
          let i := freshName env "i"
          let z := freshName (i :: env) "z"
          parensIf (prec > 2)
            ((if Pa == .unitTy then s!"indIBox {prettyPolyDesc I}" else s!"indIBox {prettyPolyDesc I}" ++ " " ++ prettyTermAux env 3 Pa) ++
              s!" ({i} {z} => {prettyTermAux (z :: i :: env) 0 M}) {prettyTermAux env 3 step} {prettyTermAux env 3 idx} {prettyTermAux env 3 scrut}")
      | .isect A B =>
          let x := freshName env
          parensIf (prec > 0) s!"Isect ({x} : {prettyTermAux env 0 A}) . {prettyTermAux (x :: env) 0 B}"
      | .isectIntro A B w p =>
          let x := freshName env
          parensIf (prec > 0)
            s!"isectIntro ({x} : {prettyTermAux env 0 A}) . {prettyTermAux (x :: env) 0 B} [{prettyTermAux env 0 w} | {prettyTermAux env 0 p}]"
      | .isectBase m => s!"{prettyTermAux env 3 m}.base"
      | .isectFiber m => s!"{prettyTermAux env 3 m}.fiber"
      | .comp A => parensIf (prec > 2) s!"Comp {prettyTermAux env 3 A}"
      | .ret e => parensIf (prec > 2) s!"ret {prettyTermAux env 3 e}"
      | .bindComp q m k =>
          let x := freshName env
          parensIf (prec > 0) s!"bind ({x} :^{prettyGrade q} <- {prettyTermAux env 0 m}) in {prettyTermAux (x :: env) 0 k}"
      | .fixComp A body =>
          let self := freshName env "self"
          parensIf (prec > 0) s!"fix ({self} : Comp {prettyTermAux env 3 A}) => {prettyTermAux (self :: env) 0 body}"

/-- Pretty-prints a closed (or top-level) `Core.Term`. -/
def prettyTerm (t : Term) : String :=
  prettyTermAux [] 0 t

/-- Pretty-prints an erased untyped `Core.RTerm`. -/
def prettyRTermAux (env : List String) (prec : Nat) (r : RTerm) : String :=
  match r with
  | .rVar i => lookupName env i
  | .rUnit => "()"
  | .rLetUnit u body =>
      parensIf (prec > 0) s!"let () = {prettyRTermAux env 0 u} in {prettyRTermAux env 0 body}"
  | .rLam body =>
      let x := freshName env
      parensIf (prec > 0) s!"λ {x}. {prettyRTermAux (x :: env) 0 body}"
  | .rApp f a =>
      parensIf (prec > 2) s!"{prettyRTermAux env 2 f} {prettyRTermAux env 3 a}"
  | .rPair a b =>
      s!"({prettyRTermAux env 0 a}, {prettyRTermAux env 0 b})"
  | .rLetPair s body =>
      let x := freshName env "x"
      let y := freshName (x :: env) "y"
      parensIf (prec > 0) s!"let ({x}, {y}) = {prettyRTermAux env 0 s} in {prettyRTermAux (y :: x :: env) 0 body}"
  | .rLet s body =>
      let x := freshName env
      parensIf (prec > 0) s!"let {x} = {prettyRTermAux env 0 s} in {prettyRTermAux (x :: env) 0 body}"
  | .rInl a =>
      parensIf (prec > 2) s!"inl {prettyRTermAux env 3 a}"
  | .rInr b =>
      parensIf (prec > 2) s!"inr {prettyRTermAux env 3 b}"
  | .rCaseSum s l b =>
      let xl := freshName env "l"
      let xr := freshName env "r"
      parensIf (prec > 0)
        s!"case {prettyRTermAux env 0 s} of inl {xl} => {prettyRTermAux (xl :: env) 0 l} | inr {xr} => {prettyRTermAux (xr :: env) 0 b}"
  | .rIndBox P step s =>
      parensIf (prec > 2) s!"indBox {prettyPolyDesc P} {prettyRTermAux env 3 step} {prettyRTermAux env 3 s}"
  | .rUnfoldNu P coalg seed =>
      parensIf (prec > 2) s!"unfoldNu {prettyPolyDesc P} {prettyRTermAux env 3 coalg} {prettyRTermAux env 3 seed}"
  | .rOutNu P t =>
      parensIf (prec > 2) s!"outNu {prettyPolyDesc P} {prettyRTermAux env 3 t}"
  | .rIndIBox _ step s =>
      parensIf (prec > 2) s!"indIBox {prettyRTermAux env 3 step} {prettyRTermAux env 3 s}"
  | .rRet e =>
      parensIf (prec > 2) s!"ret {prettyRTermAux env 3 e}"
  | .rBind m k =>
      let x := freshName env
      parensIf (prec > 0) s!"bind {x} <- {prettyRTermAux env 0 m} in {prettyRTermAux (x :: env) 0 k}"
  | .rFix body =>
      let self := freshName env "self"
      parensIf (prec > 0) s!"fix {self}. {prettyRTermAux (self :: env) 0 body}"

/-- Pretty-prints an erased closed `Core.RTerm`. -/
def prettyRTerm (r : RTerm) : String :=
  prettyRTermAux [] 0 r

/-- Pretty-prints a single `HeapEvent`. -/
def prettyHeapEvent : HeapEvent → String
  | .deref addr  => s!"deref @{addr}"
  | .alloc count => s!"alloc {count}"
  | .silent      => "silent"

private def prettyHeapCell (H : Heap) (addr : Nat) : String :=
  match cellAtAddr H addr with
  | none => s!"@{addr} = ?"
  | some c =>
      let olderEnv := (List.range addr).reverse.map (fun a => s!"@{a}")
      let vStr := prettyTermAux olderEnv 0 c.val
      let clipped := if vStr.length > 36 then (vStr.take 33).toString ++ "..." else vStr
      s!"@{addr} :^{prettyGrade c.grade} = {clipped}"

/-- Pretty-prints a graded heap with physical addresses `@0, @1, ...` (oldest first),
windowing cleanly when the heap grows beyond 6 cells. -/
def prettyHeap (H : Heap) : String :=
  if H.isEmpty then "[]"
  else if H.length ≤ 6 then
    let items := (List.range H.length).map (prettyHeapCell H)
    "[" ++ String.intercalate "; " items ++ "]"
  else
    let headItems := [0, 1].map (prettyHeapCell H)
    let tailStart := H.length - 3
    let tailItems := [tailStart, tailStart + 1, tailStart + 2].map (prettyHeapCell H)
    let omitted := H.length - 5
    "[" ++ String.intercalate "; " headItems ++ s!"; ... (+{omitted} cells) ...; " ++
      String.intercalate "; " tailItems ++ "]"

/-- Pretty-prints a full `HeapConfig` (`⟨heap, term⟩`) using `@addr` names for heap variables. -/
def prettyHeapConfig (cfg : HeapConfig) : String :=
  let env := (List.range cfg.heap.length).reverse.map (fun a => s!"@{a}")
  let tStr := prettyTermAux env 0 cfg.term
  let clipped := if tStr.length > 72 then (tStr.take 69).toString ++ "..." else tStr
  s!"heap={prettyHeap cfg.heap} | term={clipped}"

end DisplayedSelf.Surface
