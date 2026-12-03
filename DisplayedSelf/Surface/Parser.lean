/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Surface.Syntax

/-!
# Total Lexer & Recursive-Descent Parser for `.gds` (`DisplayedSelf.Surface.Parser`)

Zero-dependency, total (fuel-decreasing, zero `partial`) lexer and recursive-descent parser
for the `.gds` surface language of `λ_GDS`, supporting both ASCII (`w`, `->`, `-o`, `-0>`, `=>`,
`<-`, `Pi`, `Sigma`, `fun`, `Isect`) and Unicode (`ω`, `→`, `⊸`, `⇒`, `←`, `Π`, `Σ`, `λ`, `ι`)
syntax with `line:col` error diagnostics.
-/

namespace DisplayedSelf.Surface

open DisplayedSelf.Core.Grades
open DisplayedSelf.Functorial.Dilemma (PolyDesc polyUnit polyBool polyNat polyListBool polyBinTree)

/-! ## 1. Lexer -/

inductive TokKind where
  | ident (s : String)
  | strLit (s : String)
  | nat (n : Nat)
  | lparen | rparen | lbrack | rbrack
  | colon | colonEq | comma | dot | pipe | atSign | caret | eqSign
  | arrow      -- `->` or `→`
  | linArrow   -- `-o` or `⊸`
  | zeroArrow  -- `-0>`
  | fatArrow   -- `=>` or `⇒`
  | leftArrow  -- `<-` or `←`
  | plus | star
  | eof
  deriving DecidableEq, Repr, Inhabited

structure Token where
  kind : TokKind
  pos  : Pos
  deriving DecidableEq, Repr, Inhabited

private def isIdentStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def isIdentCont (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\''

private def advancePos (p : Pos) (c : Char) : Pos :=
  if c == '\n' then { line := p.line + 1, col := 1 }
  else { line := p.line, col := p.col + 1 }

private def skipLineComment : List Char → Pos → List Char × Pos
  | [], p => ([], p)
  | '\n' :: cs, p => (cs, advancePos p '\n')
  | c :: cs, p => skipLineComment cs (advancePos p c)

private def skipBlockComment (depth : Nat) : List Char → Pos → Except String (List Char × Pos)
  | [], p => .error s!"{p}: unterminated block comment '/- ... -/'"
  | '/' :: '-' :: cs, p =>
      skipBlockComment (depth + 1) cs { p with col := p.col + 2 }
  | '-' :: '/' :: cs, p =>
      let p' := { p with col := p.col + 2 }
      match depth with
      | 0     => .ok (cs, p')
      | d + 1 => skipBlockComment d cs p'
  | c :: cs, p => skipBlockComment depth cs (advancePos p c)

private def takeIdent (acc : List Char) : List Char → Pos → String × List Char × Pos
  | c :: cs, p =>
      if isIdentCont c then takeIdent (c :: acc) cs (advancePos p c)
      else (String.ofList acc.reverse, c :: cs, p)
  | [], p => (String.ofList acc.reverse, [], p)

private def takeNat (acc : Nat) : List Char → Pos → Nat × List Char × Pos
  | c :: cs, p =>
      if c.isDigit then
        takeNat (acc * 10 + (c.toNat - '0'.toNat)) cs (advancePos p c)
      else (acc, c :: cs, p)
  | [], p => (acc, [], p)

private def takeStringLit (acc : List Char) : List Char → Pos → Except String (String × List Char × Pos)
  | [], p => .error s!"{p}: unterminated string literal"
  | '"' :: cs, p => .ok (String.ofList acc.reverse, cs, advancePos p '"')
  | '\\' :: c :: cs, p =>
      let ch := match c with | 'n' => '\n' | 't' => '\t' | _ => c
      takeStringLit (ch :: acc) cs (advancePos (advancePos p '\\') c)
  | c :: cs, p => takeStringLit (c :: acc) cs (advancePos p c)

/-- Total fuel-bounded tokenizer over `List Char`. -/
private def lexAux : Nat → List Char → Pos → List Token → Except String (List Token)
  | 0, _, p, _ => .error s!"{p}: lexer fuel exhausted"
  | _ + 1, [], p, acc => .ok (({ kind := .eof, pos := p } :: acc).reverse)
  | fuel + 1, c :: cs, p, acc =>
      if c.isWhitespace then
        lexAux fuel cs (advancePos p c) acc
      else match c, cs with
      | '-', '-' :: rest =>
          let (rest', p') := skipLineComment rest { p with col := p.col + 2 }
          lexAux fuel rest' p' acc
      | '/', '-' :: rest => do
          let (rest', p') ← skipBlockComment 0 rest { p with col := p.col + 2 }
          lexAux fuel rest' p' acc
      | '-', '0' :: '>' :: rest =>
          lexAux fuel rest { p with col := p.col + 3 } ({ kind := .zeroArrow, pos := p } :: acc)
      | '-', '>' :: rest =>
          lexAux fuel rest { p with col := p.col + 2 } ({ kind := .arrow, pos := p } :: acc)
      | '-', 'o' :: rest =>
          match rest with
          | d :: _ =>
              if isIdentCont d then .error s!"{p}: unexpected '-o{d}'"
              else lexAux fuel rest { p with col := p.col + 2 } ({ kind := .linArrow, pos := p } :: acc)
          | [] => lexAux fuel rest { p with col := p.col + 2 } ({ kind := .linArrow, pos := p } :: acc)
      | '=', '>' :: rest =>
          lexAux fuel rest { p with col := p.col + 2 } ({ kind := .fatArrow, pos := p } :: acc)
      | '<', '-' :: rest =>
          lexAux fuel rest { p with col := p.col + 2 } ({ kind := .leftArrow, pos := p } :: acc)
      | ':', '=' :: rest =>
          lexAux fuel rest { p with col := p.col + 2 } ({ kind := .colonEq, pos := p } :: acc)
      | '(', rest => lexAux fuel rest (advancePos p c) ({ kind := .lparen, pos := p } :: acc)
      | ')', rest => lexAux fuel rest (advancePos p c) ({ kind := .rparen, pos := p } :: acc)
      | '[', rest => lexAux fuel rest (advancePos p c) ({ kind := .lbrack, pos := p } :: acc)
      | ']', rest => lexAux fuel rest (advancePos p c) ({ kind := .rbrack, pos := p } :: acc)
      | ':', rest => lexAux fuel rest (advancePos p c) ({ kind := .colon, pos := p } :: acc)
      | ',', rest => lexAux fuel rest (advancePos p c) ({ kind := .comma, pos := p } :: acc)
      | '.', rest => lexAux fuel rest (advancePos p c) ({ kind := .dot, pos := p } :: acc)
      | '|', rest => lexAux fuel rest (advancePos p c) ({ kind := .pipe, pos := p } :: acc)
      | '@', rest => lexAux fuel rest (advancePos p c) ({ kind := .atSign, pos := p } :: acc)
      | '^', rest => lexAux fuel rest (advancePos p c) ({ kind := .caret, pos := p } :: acc)
      | '=', rest => lexAux fuel rest (advancePos p c) ({ kind := .eqSign, pos := p } :: acc)
      | '+', rest => lexAux fuel rest (advancePos p c) ({ kind := .plus, pos := p } :: acc)
      | '*', rest => lexAux fuel rest (advancePos p c) ({ kind := .star, pos := p } :: acc)
      | '→', rest => lexAux fuel rest (advancePos p c) ({ kind := .arrow, pos := p } :: acc)
      | '⊸', rest => lexAux fuel rest (advancePos p c) ({ kind := .linArrow, pos := p } :: acc)
      | '⇒', rest => lexAux fuel rest (advancePos p c) ({ kind := .fatArrow, pos := p } :: acc)
      | '←', rest => lexAux fuel rest (advancePos p c) ({ kind := .leftArrow, pos := p } :: acc)
      | 'Π', rest => lexAux fuel rest (advancePos p c) ({ kind := .ident "Pi", pos := p } :: acc)
      | 'Σ', rest => lexAux fuel rest (advancePos p c) ({ kind := .ident "Sigma", pos := p } :: acc)
      | 'λ', rest => lexAux fuel rest (advancePos p c) ({ kind := .ident "fun", pos := p } :: acc)
      | 'ι', rest => lexAux fuel rest (advancePos p c) ({ kind := .ident "Isect", pos := p } :: acc)
      | 'ω', rest => lexAux fuel rest (advancePos p c) ({ kind := .ident "w", pos := p } :: acc)
      | '"', rest => do
          let (s, rest', p') ← takeStringLit [] rest (advancePos p '"')
          lexAux fuel rest' p' ({ kind := .strLit s, pos := p } :: acc)
      | _, _ =>
          if c.isDigit then
            let (n, rest, p') := takeNat (c.toNat - '0'.toNat) cs (advancePos p c)
            lexAux fuel rest p' ({ kind := .nat n, pos := p } :: acc)
          else if isIdentStart c then
            let (s, rest, p') := takeIdent [c] cs (advancePos p c)
            lexAux fuel rest p' ({ kind := .ident s, pos := p } :: acc)
          else
            .error s!"{p}: unexpected character '{c}'"

/-- Tokenizes a `.gds` source string into a list of positioned tokens ending with `.eof`. -/
def tokenize (src : String) : Except String (List Token) :=
  let chars := src.toList
  lexAux (chars.length + 1) chars { line := 1, col := 1 } []

/-! ## 2. Parser Primitives -/

abbrev PState := List Token
abbrev Parser (α : Type) := PState → Except String (α × PState)

private def peekTok (st : PState) : Token :=
  match st with
  | t :: _ => t
  | []     => { kind := .eof, pos := { line := 0, col := 0 } }

private def nextTok (st : PState) : Token × PState :=
  match st with
  | t :: rest => (t, rest)
  | []        => ({ kind := .eof, pos := { line := 0, col := 0 } }, [])

private def expectKind (expected : TokKind) (label : String) : Parser Unit := fun st =>
  let (t, rest) := nextTok st
  if t.kind == expected then .ok ((), rest)
  else .error s!"{t.pos}: expected {label}, got {repr t.kind}"

private def expectKw (kw : String) : Parser Unit := fun st =>
  let (t, rest) := nextTok st
  if t.kind == .ident kw then .ok ((), rest)
  else .error s!"{t.pos}: expected keyword '{kw}', got {repr t.kind}"

private def expectIdent : Parser String := fun st =>
  let (t, rest) := nextTok st
  match t.kind with
  | .ident s => .ok (s, rest)
  | _        => .error s!"{t.pos}: expected identifier, got {repr t.kind}"

private def parseGrade : Parser Grade := fun st =>
  let (t, rest) := nextTok st
  match t.kind with
  | .nat 0       => .ok (.zero, rest)
  | .nat 1       => .ok (.one, rest)
  | .ident "w"   => .ok (.omega, rest)
  | .ident "ω"   => .ok (.omega, rest)
  | .ident "omega" => .ok (.omega, rest)
  | _            => .error s!"{t.pos}: expected grade (0, 1, or w/ω), got {repr t.kind}"

/-- Parses an optional `^q` grade annotation, returning `defaultG` if `^` is absent. -/
private def parseOptCaretGrade (defaultG : Grade) : Parser Grade := fun st =>
  if (peekTok st).kind == .caret then
    let (_, st1) := nextTok st
    parseGrade st1
  else .ok (defaultG, st)

/-- Parses `:^q` or `:` (with default grade `defaultG`). -/
private def parseColonGrade (defaultG : Grade) : Parser Grade := fun st => do
  let (_, st1) ← expectKind .colon "':'" st
  parseOptCaretGrade defaultG st1

/-- Keywords that cannot be used as bare variable references in atom position. -/
private def reservedKeywords : List String :=
  [ "import", "def", "check", "eval"
  , "Pi", "Sigma", "fun", "let", "in", "motive"
  , "case", "of", "inl", "inr"
  , "pair", "Eq", "refl", "eqElim", "absurd"
  , "Box", "roll", "indBox", "Isect", "isectIntro"
  , "Comp", "ret", "bind", "fix"
  , "succ", "dupBox", "foldBox", "ifBool", "naryTy", "naryId"
  , "List", "nil", "cons", "mapList"
  , "Refined", "refineIntro", "refineVal", "refineProof"
  , "VecBool", "v2l", "vuncons", "appL2appV"
  , "projStatic", "WhereStatic", "inStatic", "forgetManifest"
  ]

private def isReserved (s : String) : Bool :=
  reservedKeywords.contains s

/-- Recognizes `U0`, `U1`, `U2`, ... as a universe level literal. -/
private def parseUnivIdent (s : String) : Option Nat :=
  if s.startsWith "U" && s.length > 1 then
    let digits := (s.drop 1).toString
    if digits.toList.all Char.isDigit then digits.toNat? else none
  else none

/-! ## 3. Polynomial Description Parser (`PolyDesc`) -/

/-- Parses a polynomial description atom, also returning `some macroName` if it is a recursive
built-in macro (`PolyNat`, `PolyListBool`, `PolyBinTree`) whose `X` would be captured if nested
inside `+` or `*`. -/
private def parsePolyAtomWithTag : Nat → Parser (PolyDesc × Option String)
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in PolyDesc"
  | fuel + 1, st =>
      let (t, rest) := nextTok st
      match t.kind with
      | .ident "void" | .ident "PolyVoid" => .ok ((.void, none), rest)
      | .ident "unit" | .ident "PolyUnit" => .ok ((polyUnit, none), rest)
      | .ident "recVar" | .ident "X"      => .ok ((.recVar, none), rest)
      | .ident "PolyBool"                 => .ok ((polyBool, none), rest)
      | .ident "PolyNat"                  => .ok ((polyNat, some "PolyNat"), rest)
      | .ident "PolyListBool"             => .ok ((polyListBool, some "PolyListBool"), rest)
      | .ident "PolyBinTree"              => .ok ((polyBinTree, some "PolyBinTree"), rest)
      | .lparen => do
          let (p, st1) ← parsePolySumWithTag fuel rest
          let (_, st2) ← expectKind .rparen "')'" st1
          pure (p, st2)
      | _ => .error s!"{t.pos}: expected polynomial description (PolyNat, PolyBool, PolyUnit, void, unit, X, ...), got {repr t.kind}"
where
  rejectRecMacro (pos : Pos) (op : String) : Option String → Except String Unit
    | none => .ok ()
    | some name =>
        .error s!"{pos}: recursive polynomial macro '{name}' cannot be nested inside '{op}' (its fixpoint variable 'X' would be captured by the enclosing Box); write an explicit polynomial using 'X' or use a sum/product type outside Box"
  parsePolyProdWithTag : Nat → Parser (PolyDesc × Option String)
    | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in PolyDesc"
    | fuel + 1, st => do
        let pos0 := (peekTok st).pos
        let ((lhs, lhsTag), st1) ← parsePolyAtomWithTag fuel st
        if (peekTok st1).kind == .star then
          rejectRecMacro pos0 "*" lhsTag
          let (_, st2) := nextTok st1
          let pos1 := (peekTok st2).pos
          let ((rhs, rhsTag), st3) ← parsePolyProdWithTag fuel st2
          rejectRecMacro pos1 "*" rhsTag
          pure ((.prod lhs rhs, none), st3)
        else pure ((lhs, lhsTag), st1)
  parsePolySumWithTag : Nat → Parser (PolyDesc × Option String)
    | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in PolyDesc"
    | fuel + 1, st => do
        let pos0 := (peekTok st).pos
        let ((lhs, lhsTag), st1) ← parsePolyProdWithTag fuel st
        if (peekTok st1).kind == .plus then
          rejectRecMacro pos0 "+" lhsTag
          let (_, st2) := nextTok st1
          let pos1 := (peekTok st2).pos
          let ((rhs, rhsTag), st3) ← parsePolySumWithTag fuel st2
          rejectRecMacro pos1 "+" rhsTag
          pure ((.sum lhs rhs, none), st3)
        else pure ((lhs, lhsTag), st1)

private def parsePolyAtom (fuel : Nat) : Parser PolyDesc := fun st => do
  let ((p, _), st1) ← parsePolyAtomWithTag fuel st
  pure (p, st1)

/-! ## 4. Expression Parser (`STerm`) -/

/-- Returns `true` if the next token can start an application argument (juxtaposition). -/
private def canStartArg (tk : TokKind) : Bool :=
  match tk with
  | .lparen | .nat _ | .atSign => true
  | .ident s => !isReserved s
  | _ => false

mutual

/-- Parses a full `.gds` expression (`STerm`). -/
private def parseExpr : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted"
  | fuel + 1, st =>
      match (peekTok st).kind with
      | .ident "Pi"         => parsePi fuel st
      | .ident "Sigma"      => parseSigma fuel st
      | .ident "fun"        => parseLam fuel st
      | .ident "let"        => parseLet fuel st
      | .ident "case"       => parseCase fuel st
      | .ident "Isect"      => parseIsect fuel st
      | .ident "isectIntro" => parseIsectIntro fuel st
      | .ident "bind"       => parseBind fuel st
      | .ident "fix"        => parseFix fuel st
      | _                   => parseArrow fuel st

/-- Parses `Pi (x :^q A) ... -> B`. -/
private def parsePi : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in Pi"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "Pi" st
      let (binders, st2) ← parseBinderGroup fuel st1
      let (_, st3) ← expectKind .arrow "'->'" st2
      let (body, st4) ← parseExpr fuel st3
      let res := binders.foldr (fun (x, q, A) acc => .pi x q A acc) body
      pure (res, st4)

/-- Parses `Sigma (x :^q A) * B`. -/
private def parseSigma : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in Sigma"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "Sigma" st
      let (_, st2) ← expectKind .lparen "'('" st1
      let (x, st3) ← expectIdent st2
      let (q, st4) ← parseColonGrade .one st3
      let (A, st5) ← parseExpr fuel st4
      let (_, st6) ← expectKind .rparen "')'" st5
      let (_, st7) ← expectKind .star "'*'" st6
      let (B, st8) ← parseExpr fuel st7
      pure (.sigma x q A B, st8)

/-- Parses `fun (x :^q A) ... => body`, `fun x y => body`, or mixed binders. -/
private def parseLam : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in fun"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "fun" st
      let (binders, st2) ← parseLamBinders fuel st1
      let (_, st3) ← expectKind .fatArrow "'=>'" st2
      let (body, st4) ← parseExpr fuel st3
      let res := binders.foldr (fun b acc =>
        match b with
        | (x, some q, some A) => .lam x q A acc
        | (x, q?, none)       => .lamInferred x q? acc
        | (x, none, some A)   => .lam x .one A acc) body
      pure (res, st4)

/-- Parses one or more lambda binders: `(x :^q A)`, `(x :^q)`, or bare `x`. -/
private def parseLamBinders : Nat → Parser (List (String × Option Grade × Option STerm))
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in fun binders"
  | fuel + 1, st => do
      let (first, st1) ←
        if (peekTok st).kind == .lparen then
          let (_, s1) := nextTok st
          let (x, s2) ← expectIdent s1
          if (peekTok s2).kind == .colon then
            let (q, s3) ← parseColonGrade .one s2
            if (peekTok s3).kind == .rparen then
              pure ((x, some q, none), (nextTok s3).2)
            else
              let (A, s4) ← parseExpr fuel s3
              let (_, s5) ← expectKind .rparen "')'" s4
              pure ((x, some q, some A), s5)
          else
            let (_, s3) ← expectKind .rparen "')'" s2
            pure ((x, none, none), s3)
        else
          let (x, s1) ← expectIdent st
          pure ((x, none, none), s1)
      match (peekTok st1).kind with
      | .lparen =>
          let (more, st2) ← parseLamBinders fuel st1
          pure (first :: more, st2)
      | .ident s =>
          if !isReserved s then
            let (more, st2) ← parseLamBinders fuel st1
            pure (first :: more, st2)
          else
            pure ([first], st1)
      | _ => pure ([first], st1)

/-- Parses one or more parenthesized binders `(x :^q A) (y :^r B) ...`. -/
private def parseBinderGroup : Nat → Parser (List (String × Grade × STerm))
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in binder list"
  | fuel + 1, st => do
      let (_, st1) ← expectKind .lparen "'('" st
      let (x, st2) ← expectIdent st1
      let (q, st3) ← parseColonGrade .one st2
      let (A, st4) ← parseExpr fuel st3
      let (_, st5) ← expectKind .rparen "')'" st4
      if (peekTok st5).kind == .lparen then
        let (more, st6) ← parseBinderGroup fuel st5
        pure ((x, q, A) :: more, st6)
      else
        pure ([(x, q, A)], st5)

/-- Parses `motive (z => C)` or `motive C`. -/
private def parseMotive : Nat → Parser (String × STerm)
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in motive"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "motive" st
      parseBinderOrTerm fuel st1

/-- Parses `(z => body)` if it starts with `(ident => ...)`, else a plain term `(_, C)`. -/
private def parseBinderOrTerm : Nat → Parser (String × STerm)
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in binder-or-term"
  | fuel + 1, st =>
      match st with
      | { kind := .lparen, .. } :: { kind := .ident z, .. } :: { kind := .fatArrow, .. } :: rest => do
          let (C, st1) ← parseExpr fuel rest
          let (_, st2) ← expectKind .rparen "')'" st1
          pure ((z, C), st2)
      | _ => do
          let (C, st1) ← parseExpr fuel st
          pure (("_", C), st1)

/-- Parses `(z => body)` as a single argument (used by `eqElim` and `indBox`). -/
private def parseMotiveArg : Nat → Parser (String × STerm)
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in motive arg"
  | fuel + 1, st =>
      match st with
      | { kind := .lparen, .. } :: { kind := .ident z, .. } :: { kind := .fatArrow, .. } :: rest => do
          let (C, st1) ← parseExpr fuel rest
          let (_, st2) ← expectKind .rparen "')'" st1
          pure ((z, C), st2)
      | _ => do
          let (C, st1) ← parseAtom fuel st
          pure (("_", C), st1)

/-- Parses `let () = u ...`, `let (x :^q, y) =^r scrut ...`, `let (x :^q) = val in body`, or `let x [:^q A] = val in body`. -/
private def parseLet : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in let"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "let" st
      if (peekTok st1).kind == .lparen then
        let (_, st2) := nextTok st1
        if (peekTok st2).kind == .rparen then
          -- `let () = u [motive ...] in body`
          let (_, st3) := nextTok st2
          let (_, st4) ← expectKind .eqSign "'='" st3
          let (u, st5) ← parseExpr fuel st4
          if (peekTok st5).kind == .ident "motive" then
            let ((z, C), st6) ← parseMotive fuel st5
            let (_, st7) ← expectKw "in" st6
            let (body, st8) ← parseExpr fuel st7
            pure (.unitElim z C u body, st8)
          else
            let (_, st6) ← expectKw "in" st5
            let (body, st7) ← parseExpr fuel st6
            pure (.unitElimInferred u body, st7)
        else
          let (x, st3) ← expectIdent st2
          let (q?, st4) ←
            if (peekTok st3).kind == .colon then
              let (q, s) ← parseColonGrade .one st3
              pure (some q, s)
            else pure (none, st3)
          if (peekTok st4).kind == .rparen then
            -- `let (x :^q) = val in body`
            let (_, st5) := nextTok st4
            let (_, st6) ← expectKind .eqSign "'='" st5
            let (val, st7) ← parseExpr fuel st6
            let (_, st8) ← expectKw "in" st7
            let (body, st9) ← parseExpr fuel st8
            pure (.letVal x q? val body, st9)
          else
            -- `let (x :^q, y) =^r scrut [motive ...] in body`
            let q := q?.getD .one
            let (_, st5) ← expectKind .comma "','" st4
            let (y, st6) ← expectIdent st5
            let (_, st7) ← expectKind .rparen "')'" st6
            let (_, st8) ← expectKind .eqSign "'='" st7
            let (r, st9) ← parseOptCaretGrade .one st8
            let (scrut, st10) ← parseExpr fuel st9
            if (peekTok st10).kind == .ident "motive" then
              let ((z, C), st11) ← parseMotive fuel st10
              let (_, st12) ← expectKw "in" st11
              let (body, st13) ← parseExpr fuel st12
              pure (.letPair q r z C x y scrut body, st13)
            else
              let (_, st11) ← expectKw "in" st10
              let (body, st12) ← parseExpr fuel st11
              pure (.letPairInferred q r x y scrut body, st12)
      else
        -- `let x [:^q A] = val in body`
        let (x, st2) ← expectIdent st1
        if (peekTok st2).kind == .colon then
          let (q, s1) ← parseColonGrade .one st2
          if (peekTok s1).kind == .eqSign then
            let (_, st4) ← expectKind .eqSign "'='" s1
            let (val, st5) ← parseExpr fuel st4
            let (_, st6) ← expectKw "in" st5
            let (body, st7) ← parseExpr fuel st6
            pure (.letVal x (some q) val body, st7)
          else
            let (A, s2) ← parseExpr fuel s1
            let (_, st4) ← expectKind .eqSign "'='" s2
            let (val, st5) ← parseExpr fuel st4
            let (_, st6) ← expectKw "in" st5
            let (body, st7) ← parseExpr fuel st6
            pure (.letValTyped x q A val body, st7)
        else
          let (_, st4) ← expectKind .eqSign "'='" st2
          let (val, st5) ← parseExpr fuel st4
          let (_, st6) ← expectKw "in" st5
          let (body, st7) ← parseExpr fuel st6
          pure (.letVal x none val body, st7)

/-- Parses `case^r scrut [motive C : A + B] of inl x => l | inr y => b`. -/
private def parseCase : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in case"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "case" st
      let (r, st2) ← parseOptCaretGrade .one st1
      let (scrut, st3) ← parseExpr fuel st2
      if (peekTok st3).kind == .ident "motive" then
        let ((z, C), st4) ← parseMotive fuel st3
        let (_, st5) ← expectKind .colon "':'" st4
        let (A, st6) ← parseProd fuel st5
        let (_, st7) ← expectKind .plus "'+'" st6
        let (B, st8) ← parseProd fuel st7
        let (_, st9) ← expectKw "of" st8
        let st10 := if (peekTok st9).kind == .pipe then (nextTok st9).2 else st9
        let (_, st11) ← expectKw "inl" st10
        let (xl, st12) ← expectIdent st11
        let (_, st13) ← expectKind .fatArrow "'=>'" st12
        let (l, st14) ← parseExpr fuel st13
        let (_, st15) ← expectKind .pipe "'|'" st14
        let (_, st16) ← expectKw "inr" st15
        let (xr, st17) ← expectIdent st16
        let (_, st18) ← expectKind .fatArrow "'=>'" st17
        let (b, st19) ← parseExpr fuel st18
        pure (.caseSum r z C A B scrut xl l xr b, st19)
      else
        let (_, st4) ← expectKw "of" st3
        let st5 := if (peekTok st4).kind == .pipe then (nextTok st4).2 else st4
        let (_, st6) ← expectKw "inl" st5
        let (xl, st7) ← expectIdent st6
        let (_, st8) ← expectKind .fatArrow "'=>'" st7
        let (l, st9) ← parseExpr fuel st8
        let (_, st10) ← expectKind .pipe "'|'" st9
        let (_, st11) ← expectKw "inr" st10
        let (xr, st12) ← expectIdent st11
        let (_, st13) ← expectKind .fatArrow "'=>'" st12
        let (b, st14) ← parseExpr fuel st13
        pure (.caseSumInferred r scrut xl l xr b, st14)

/-- Parses `Isect (x : A) . B`. -/
private def parseIsect : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in Isect"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "Isect" st
      let (_, st2) ← expectKind .lparen "'('" st1
      let (x, st3) ← expectIdent st2
      let (_, st4) ← expectKind .colon "':'" st3
      let (A, st5) ← parseExpr fuel st4
      let (_, st6) ← expectKind .rparen "')'" st5
      let (_, st7) ← expectKind .dot "'.'" st6
      let (B, st8) ← parseExpr fuel st7
      pure (.isect x A B, st8)

/-- Parses `isectIntro (x : A) . B [w | p]`. -/
private def parseIsectIntro : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in isectIntro"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "isectIntro" st
      let (_, st2) ← expectKind .lparen "'('" st1
      let (x, st3) ← expectIdent st2
      let (_, st4) ← expectKind .colon "':'" st3
      let (A, st5) ← parseExpr fuel st4
      let (_, st6) ← expectKind .rparen "')'" st5
      let (_, st7) ← expectKind .dot "'.'" st6
      let (B, st8) ← parseExpr fuel st7
      let (_, st9) ← expectKind .lbrack "'['" st8
      let (w, st10) ← parseExpr fuel st9
      let (_, st11) ← expectKind .pipe "'|'" st10
      let (p, st12) ← parseExpr fuel st11
      let (_, st13) ← expectKind .rbrack "']'" st12
      pure (.isectIntro x A B w p, st13)

/-- Parses `bind (x :^q <- m) in k`. -/
private def parseBind : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in bind"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "bind" st
      let (_, st2) ← expectKind .lparen "'('" st1
      let (x, st3) ← expectIdent st2
      let (q, st4) ←
        if (peekTok st3).kind == .colon then parseColonGrade .one st3
        else pure (.one, st3)
      let (_, st5) ← expectKind .leftArrow "'<-'" st4
      let (m, st6) ← parseExpr fuel st5
      let (_, st7) ← expectKind .rparen "')'" st6
      let (_, st8) ← expectKw "in" st7
      let (k, st9) ← parseExpr fuel st8
      pure (.bindComp q x m k, st9)

/-- Parses `fix (self : Comp A) => body` or `fix (self : A) => body`. -/
private def parseFix : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in fix"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "fix" st
      let (_, st2) ← expectKind .lparen "'('" st1
      let (self, st3) ← expectIdent st2
      let (_, st4) ← expectKind .colon "':'" st3
      let (A, st5) ←
        if (peekTok st4).kind == .ident "Comp" then
          let (_, st4') := nextTok st4
          parseExpr fuel st4'
        else
          parseExpr fuel st4
      let (_, st6) ← expectKind .rparen "')'" st5
      let (_, st7) ← expectKind .fatArrow "'=>'" st6
      let (body, st8) ← parseExpr fuel st7
      pure (.fixComp self A body, st8)

/-- Parses non-dependent arrows `A -o B`, `A -> B`, `A -0> B` (right-associative). -/
private def parseArrow : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in arrow"
  | fuel + 1, st => do
      let (lhs, st1) ← parseSum fuel st
      match (peekTok st1).kind with
      | .linArrow =>
          let (_, st2) := nextTok st1
          let (rhs, st3) ← parseExpr fuel st2
          pure (.pi "_" .one lhs rhs, st3)
      | .arrow =>
          let (_, st2) := nextTok st1
          let (rhs, st3) ← parseExpr fuel st2
          pure (.pi "_" .omega lhs rhs, st3)
      | .zeroArrow =>
          let (_, st2) := nextTok st1
          let (rhs, st3) ← parseExpr fuel st2
          pure (.pi "_" .zero lhs rhs, st3)
      | _ => pure (lhs, st1)

/-- Parses `A + B` (right-associative). -/
private def parseSum : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in sum"
  | fuel + 1, st => do
      let (lhs, st1) ← parseProd fuel st
      if (peekTok st1).kind == .plus then
        let (_, st2) := nextTok st1
        let (rhs, st3) ← parseSum fuel st2
        pure (.sumTy lhs rhs, st3)
      else pure (lhs, st1)

/-- Parses `A *^q B` and `A * B` (right-associative, default `q = 1`). -/
private def parseProd : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in product"
  | fuel + 1, st => do
      let (lhs, st1) ← parseApp fuel st
      if (peekTok st1).kind == .star then
        let (_, st2) := nextTok st1
        let (q, st3) ← parseOptCaretGrade .one st2
        let (rhs, st4) ← parseProd fuel st3
        pure (.sigma "_" q lhs rhs, st4)
      else pure (lhs, st1)

/-- Parses prefix keyword forms or left-associative function application `f @q a` / `f a`. -/
private def parseApp : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in application"
  | fuel + 1, st =>
      match (peekTok st).kind with
      | .ident "pair" => parsePair fuel st
      | .ident "Eq" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          let (x, st3) ← parseAtom fuel st2
          let (y, st4) ← parseAtom fuel st3
          pure (.eqTy A x y, st4)
      | .ident "refl" => do
          let (_, st1) := nextTok st
          let (x, st2) ← parseAtom fuel st1
          pure (.refl x, st2)
      | .ident "eqElim" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          let ((z, C), st3) ← parseMotiveArg fuel st2
          let (r, st4) ← parseAtom fuel st3
          let (x, st5) ← parseAtom fuel st4
          let (y, st6) ← parseAtom fuel st5
          let (p, st7) ← parseAtom fuel st6
          pure (.eqElim A z C r x y p, st7)
      | .ident "absurd" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          let (e, st3) ← parseAtom fuel st2
          pure (.absurd A e, st3)
      | .ident "inl" => do
          let (_, st1) := nextTok st
          let (e1, st2) ← parseAtom fuel st1
          if canStartArg (peekTok st2).kind then
            let (e2, st3) ← parseAtom fuel st2
            let (e3, st4) ← parseAtom fuel st3
            pure (.inl e1 e2 e3, st4)
          else
            pure (.inlInferred e1, st2)
      | .ident "inr" => do
          let (_, st1) := nextTok st
          let (e1, st2) ← parseAtom fuel st1
          if canStartArg (peekTok st2).kind then
            let (e2, st3) ← parseAtom fuel st2
            let (e3, st4) ← parseAtom fuel st3
            pure (.inr e1 e2 e3, st4)
          else
            pure (.inrInferred e1, st2)
      | .ident "Box" => do
          let (_, st1) := nextTok st
          let (P, st2) ← parsePolyAtom fuel st1
          pure (.box P, st2)
      | .ident "roll" => do
          let (_, st1) := nextTok st
          let (P, st2) ← parsePolyAtom fuel st1
          let (arg, st3) ← parseAtom fuel st2
          pure (.roll P arg, st3)
      | .ident "indBox" => do
          let (_, st1) := nextTok st
          let (P, st2) ← parsePolyAtom fuel st1
          let ((z, M), st3) ← parseMotiveArg fuel st2
          let (step, st4) ← parseAtom fuel st3
          let (scrut, st5) ← parseAtom fuel st4
          pure (.indBox P z M step scrut, st5)
      | .ident "Comp" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          pure (.comp A, st2)
      | .ident "ret" => do
          let (_, st1) := nextTok st
          let (e, st2) ← parseAtom fuel st1
          pure (.ret e, st2)
      | .ident "succ" => do
          let (_, st1) := nextTok st
          let (n, st2) ← parseAtom fuel st1
          pure (.succNat n, st2)
      | .ident "List" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          pure (.listTy A, st2)
      | .ident "nil" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          pure (.nilList A, st2)
      | .ident "cons" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          let (x, st3) ← parseAtom fuel st2
          let (xs, st4) ← parseAtom fuel st3
          pure (.consList A x xs, st4)
      | .ident "mapList" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          let (B, st3) ← parseAtom fuel st2
          let (f, st4) ← parseAtom fuel st3
          let (xs, st5) ← parseAtom fuel st4
          pure (.mapList A B f xs, st5)
      | .ident "dupBox" => do
          let (_, st1) := nextTok st
          let (P, st2) ← parsePolyAtom fuel st1
          parseAppTail fuel (.dupBox P) st2
      | .ident "foldBox" => do
          let (_, st1) := nextTok st
          let (P, st2) ← parsePolyAtom fuel st1
          let (R, st3) ← parseAtom fuel st2
          let (step, st4) ← parseAtom fuel st3
          let (scrut, st5) ← parseAtom fuel st4
          parseAppTail fuel (.foldBox P R step scrut) st5
      | .ident "ifBool" => do
          let (_, st1) := nextTok st
          let (R, st2) ← parseAtom fuel st1
          let (c, st3) ← parseAtom fuel st2
          let (t, st4) ← parseAtom fuel st3
          let (f, st5) ← parseAtom fuel st4
          parseAppTail fuel (.ifBool R c t f) st5
      | .ident "naryTy" => do
          let (_, st1) := nextTok st
          let (n, st2) ← parseAtom fuel st1
          let (A, st3) ← parseAtom fuel st2
          pure (.naryTy n A, st3)
      | .ident "naryId" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          parseAppTail fuel (.naryId A) st2
      | .ident "Refined" => do
          let (_, st1) := nextTok st
          let (A, st2) ← parseAtom fuel st1
          let ((x, P), st3) ← parseMotiveArg fuel st2
          pure (.refined A x P, st3)
      | .ident "refineIntro" => do
          let (_, st1) := nextTok st
          let (e1, st2) ← parseAtom fuel st1
          match st2 with
          | { kind := .lparen, .. } :: { kind := .ident _, .. } :: { kind := .fatArrow, .. } :: _ => do
              let ((x, P), st3) ← parseMotiveArg fuel st2
              let (w, st4) ← parseAtom fuel st3
              let (h, st5) ← parseAtom fuel st4
              pure (.refineIntro e1 x P w h, st5)
          | _ => do
              let (e2, st3) ← parseAtom fuel st2
              if canStartArg (peekTok st3).kind then
                let (w, st4) ← parseAtom fuel st3
                let (h, st5) ← parseAtom fuel st4
                pure (.refineIntro e1 "_" e2 w h, st5)
              else
                pure (.refineIntroInferred e1 e2, st3)
      | .ident "refineVal" => do
          let (_, st1) := nextTok st
          let (m, st2) ← parseAtom fuel st1
          parseAppTail fuel (.refineVal m) st2
      | .ident "refineProof" => do
          let (_, st1) := nextTok st
          let ((x, P), st2) ← parseMotiveArg fuel st1
          let (m, st3) ← parseAtom fuel st2
          pure (.refineProof x P m, st3)
      | .ident "VecBool" => do
          let (_, st1) := nextTok st
          let (n, st2) ← parseAtom fuel st1
          pure (.vecBool n, st2)
      | .ident "v2l" => do
          let (_, st1) := nextTok st
          let (n, st2) ← parseAtom fuel st1
          parseAppTail fuel (.v2l n) st2
      | .ident "vuncons" => do
          let (_, st1) := nextTok st
          let (n, st2) ← parseAtom fuel st1
          parseAppTail fuel (.vuncons n) st2
      | .ident "appL2appV" => do
          let (_, st1) := nextTok st
          let (n, st2) ← parseAtom fuel st1
          let (m, st3) ← parseAtom fuel st2
          parseAppTail fuel (.appL2appV n m) st3
      | .ident "projStatic" => do
          let (_, st1) := nextTok st
          let (A₀, st2) ← parseAtom fuel st1
          let (m, st3) ← parseAtom fuel st2
          pure (.projStatic A₀ m, st3)
      | .ident "WhereStatic" => do
          let (_, st1) := nextTok st
          let (A₀, st2) ← parseAtom fuel st1
          let (Pkg, st3) ← parseAtom fuel st2
          let (S, st4) ← parseAtom fuel st3
          pure (.whereStatic A₀ Pkg S, st4)
      | .ident "inStatic" => do
          let (_, st1) := nextTok st
          let (A₀, st2) ← parseAtom fuel st1
          let ((x, B), st3) ← parseMotiveArg fuel st2
          let (S, st4) ← parseAtom fuel st3
          let (impl, st5) ← parseAtom fuel st4
          pure (.inStatic A₀ x B S impl, st5)
      | .ident "forgetManifest" => do
          let (_, st1) := nextTok st
          let (A₀, st2) ← parseAtom fuel st1
          let (Pkg, st3) ← parseAtom fuel st2
          let (S, st4) ← parseAtom fuel st3
          parseAppTail fuel (.forgetManifest A₀ Pkg S) st4
      | _ => do
          let (head, st1) ← parseAtom fuel st
          parseAppTail fuel head st1

/-- Parses `pair^q (x : A, B) (a, b)`, `pair^q (A, B) (a, b)`, or bidirectional `pair^q (a, b)`. -/
private def parsePair : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in pair"
  | fuel + 1, st => do
      let (_, st1) ← expectKw "pair" st
      let (q, st2) ← parseOptCaretGrade .one st1
      let (_, st3) ← expectKind .lparen "'('" st2
      match st3 with
      | { kind := .ident nm, .. } :: { kind := .colon, .. } :: rest => do
          let (A, stA) ← parseExpr fuel rest
          let (_, st5) ← expectKind .comma "','" stA
          let (B, st6) ← parseExpr fuel st5
          let (_, st7) ← expectKind .rparen "')'" st6
          let (_, st8) ← expectKind .lparen "'('" st7
          let (a, st9) ← parseExpr fuel st8
          let (_, st10) ← expectKind .comma "','" st9
          let (b, st11) ← parseExpr fuel st10
          let (_, st12) ← expectKind .rparen "')'" st11
          pure (.pair q A nm B a b, st12)
      | _ => do
          let (e1, st4) ← parseExpr fuel st3
          let (_, st5) ← expectKind .comma "','" st4
          let (e2, st6) ← parseExpr fuel st5
          let (_, st7) ← expectKind .rparen "')'" st6
          if (peekTok st7).kind == .lparen then
            let (_, st8) := nextTok st7
            let (a, st9) ← parseExpr fuel st8
            let (_, st10) ← expectKind .comma "','" st9
            let (b, st11) ← parseExpr fuel st10
            let (_, st12) ← expectKind .rparen "')'" st11
            pure (.pair q e1 "_" e2 a b, st12)
          else
            pure (.pairInferred q e1 e2, st7)

/-- Parses zero or more application arguments (`@q arg` or bare grade-inferred `arg`). -/
private def parseAppTail : Nat → STerm → Parser STerm
  | 0, fn, st => .ok (fn, st)
  | fuel + 1, fn, st =>
      if (peekTok st).kind == .atSign then do
        let (_, st1) := nextTok st
        let (q, st2) ← parseGrade st1
        let (arg, st3) ← parseAtom fuel st2
        parseAppTail fuel (.app q fn arg) st3
      else if canStartArg (peekTok st).kind then do
        let (arg, st1) ← parseAtom fuel st
        parseAppTail fuel (.appInferred fn arg) st1
      else
        .ok (fn, st)

/-- Parses an atomic expression plus any postfix `.base` / `.fiber` projections. -/
private def parseAtom : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in atom"
  | fuel + 1, st => do
      let (base, st1) ← parseAtomCore fuel st
      parsePostfix fuel base st1

private def parsePostfix : Nat → STerm → Parser STerm
  | 0, t, st => .ok (t, st)
  | fuel + 1, t, st =>
      match st with
      | { kind := .dot, .. } :: { kind := .ident "base", .. } :: rest =>
          parsePostfix fuel (.isectBase t) rest
      | { kind := .dot, .. } :: { kind := .ident "fiber", .. } :: rest =>
          parsePostfix fuel (.isectFiber t) rest
      | { kind := .dot, .. } :: { kind := .ident "val", .. } :: rest =>
          parsePostfix fuel (.refineVal t) rest
      | _ => .ok (t, st)

private def parseAtomCore : Nat → Parser STerm
  | 0, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in atom"
  | fuel + 1, st =>
      let (t, rest) := nextTok st
      match t.kind with
      | .lparen =>
          if (peekTok rest).kind == .rparen then
            .ok (.star, (nextTok rest).2)
          else do
            let (e, st1) ← parseExpr fuel rest
            let (_, st2) ← expectKind .rparen "')'" st1
            pure (e, st2)
      | .nat n => .ok (.natLit n, rest)
      | .ident "U" =>
          match (peekTok rest).kind with
          | .nat l => .ok (.univ l, (nextTok rest).2)
          | _      => .error s!"{(peekTok rest).pos}: expected universe level after 'U'"
      | .ident "Empty"        => .ok (.empty, rest)
      | .ident "Unit"         => .ok (.unitTy, rest)
      | .ident "star"         => .ok (.star, rest)
      | .ident "Bool"         => .ok (.boolTy, rest)
      | .ident "true"         => .ok (.trueB, rest)
      | .ident "false"        => .ok (.falseB, rest)
      | .ident "Nat"          => .ok (.natTy, rest)
      | .ident "SelfUnit"     => .ok (.selfUnit, rest)
      | .ident "selfStar"     => .ok (.selfStar, rest)
      | .ident "SelfTrueBool" => .ok (.selfTrueBool, rest)
      | .ident "selfTrue"     => .ok (.selfTrue, rest)
      | .ident "nary"         => .ok (.nary, rest)
      | .ident "zeroNeOne"    => .ok (.zeroNeOne, rest)
      | .ident "ListBool"     => .ok (.listBool, rest)
      | .ident "nilBool"      => .ok (.nilBool, rest)
      | .ident "consBool"     => .ok (.consBool, rest)
      | .ident "lenListBool"  => .ok (.lenListBool, rest)
      | .ident "lenListBool0" => .ok (.lenListBool0, rest)
      | .ident "appListBool"  => .ok (.appListBool, rest)
      | .ident "addNat"       => .ok (.addNat, rest)
      | .ident "l2v"          => .ok (.l2v, rest)
      | .ident s =>
          match parseUnivIdent s with
          | some l => .ok (.univ l, rest)
          | none =>
              if isReserved s then
                .error s!"{t.pos}: unexpected keyword '{s}' in expression atom position"
              else
                .ok (.var s, rest)
      | _ => .error s!"{t.pos}: expected expression, got {repr t.kind}"

end

/-! ## 5. Top-Level Program Parser (`SDecl`, `SProgram`) -/

private def parseDecl (fuel : Nat) : Parser SDecl := fun st =>
  let t := peekTok st
  match t.kind with
  | .ident "import" =>
      let (_, st1) := nextTok st
      let (pTok, st2) := nextTok st1
      match pTok.kind with
      | .strLit path => .ok (.importDecl path, st2)
      | _            => .error s!"{pTok.pos}: expected string literal path after 'import', got {repr pTok.kind}"
  | .ident "def" => do
      let (_, st1) := nextTok st
      let (name, st2) ← expectIdent st1
      let (ty?, st3) ←
        if (peekTok st2).kind == .colon then do
          let (_, st2') := nextTok st2
          let (ty, st3') ← parseExpr fuel st2'
          pure (some ty, st3')
        else pure (none, st2)
      let (_, st4) ← expectKind .colonEq "':='" st3
      let (body, st5) ← parseExpr fuel st4
      pure (.defDecl name ty? body, st5)
  | .ident "check" => do
      let (_, st1) := nextTok st
      let (tm, st2) ← parseExpr fuel st1
      let (_, st3) ← expectKind .colon "':'" st2
      let (ty, st4) ← parseExpr fuel st3
      pure (.checkDecl tm ty, st4)
  | .ident "eval" => do
      let (_, st1) := nextTok st
      let (tm, st2) ← parseExpr fuel st1
      pure (.evalDecl tm, st2)
  | _ => .error s!"{t.pos}: expected top-level declaration ('def', 'check', or 'eval'), got {repr t.kind}"

private def parseProgramAux : Nat → List SDecl → Parser SProgram
  | 0, _, st => .error s!"{(peekTok st).pos}: parser fuel exhausted in program"
  | fuel + 1, acc, st =>
      if (peekTok st).kind == .eof then
        .ok (acc.reverse, st)
      else do
        let (d, st1) ← parseDecl (fuel * 4 + 64) st
        parseProgramAux fuel (d :: acc) st1

/-- Parses a complete `.gds` source file into a list of top-level declarations `SProgram`. -/
def parseProgram (src : String) : Except String SProgram := do
  let toks ← tokenize src
  let fuel := toks.length + 32
  let (prog, _) ← parseProgramAux fuel [] toks
  pure prog

/-- Parses a single `.gds` expression string into `STerm`. -/
def parseTerm (src : String) : Except String STerm := do
  let toks ← tokenize src
  let fuel := toks.length * 4 + 64
  let (tm, rest) ← parseExpr fuel toks
  if (peekTok rest).kind == .eof then
    pure tm
  else
    .error s!"{(peekTok rest).pos}: unexpected trailing token {repr (peekTok rest).kind}"

end DisplayedSelf.Surface
