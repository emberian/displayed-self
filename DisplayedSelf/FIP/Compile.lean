/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.DerivativeFIP
import DisplayedSelf.FIP.CreditStore

/-!
# From Descriptions to Constructor Signatures (`DisplayedSelf.FIP.Compile`)

`GIDesc` fixes the *shape* of a constructor: which fields are stored, and so how many words
its cell occupies. `CreditStore` types programs over constructor signatures `CtorSig`,
whose guards, field types and output indices are semantic (predicates on logical values).
This module is the join.

A `Realization b` is a `CtorSig` for the telescope `b`: its guard, its field slots, its
output index, and a proof that it stores exactly `runtimeArity b` fields. The guard, slots
and output index are chosen by the user; the width is checked against the description.
`Realization.frame` builds the realization of a zipper frame from the realization of the
constructor it suspends, and obtains the width proof from `frame_arity`, with no
computation on numerals. `hasTy_reuse_of_frame` and `hasTy_reuse_from_frame` then state the
side condition of `reuse` for a cell and its frame, in both directions, as a consequence of
that theorem: the slot freed by a destructive match on a constructor is exactly the slot its
frame needs, and conversely.

What is *not* derived is the semantic typing: that `guard`, `slots` and `out` describe the
indexed family `b` faithfully is the user's claim, as it is for any `CtorSig`.
-/

namespace DisplayedSelf.FIP.Compile

open DisplayedSelf.FIP.GIDesc
open DisplayedSelf.FIP.GIDesc.GIBranch
open DisplayedSelf.FIP.DerivativeFIP
open DisplayedSelf.FIP.CreditStore

universe u

variable {I : Type u}

/-- A constructor signature for the telescope `b`, with the width checked. -/
structure Realization {Γ : Type u} (b : GIBranch I Γ) where
  ghosts : Nat
  guard : List LVal → Prop
  slots : List (List LVal → Slot)
  out : List LVal → List LVal
  slots_len : slots.length = runtimeArity b

/-- The signature a realization denotes. -/
def Realization.compile {Γ : Type u} {b : GIBranch I Γ} (R : Realization b) : CtorSig where
  ghosts := R.ghosts
  guard := R.guard
  fields := R.slots
  out := R.out

/-- The width of a compiled signature is the runtime arity of its description. -/
theorem Realization.compile_arity {Γ : Type u} {b : GIBranch I Γ} (R : Realization b) :
    R.compile.arity = runtimeArity b :=
  R.slots_len

/-- The realization of the frame of `b` at position `p`, from a realization of `b`. Its
slots need only be as many as the slots of `R`; that this is the right number for the frame
is `frame_arity`. -/
def Realization.frame {Γ : Type u} {b : GIBranch I Γ} (R : Realization b) (p : RecPos b)
    (ghosts : Nat) (guard : List LVal → Prop) (slots : List (List LVal → Slot))
    (out : List LVal → List LVal) (hlen : slots.length = R.slots.length) :
    Realization (frame b p) where
  ghosts := ghosts
  guard := guard
  slots := slots
  out := out
  slots_len := by rw [hlen, R.slots_len]; exact (frame_arity b p).symm

/-- **A frame is as wide as its constructor, as signatures.** -/
theorem compile_frame_arity {Γ : Type u} (b : GIBranch I Γ) (p : RecPos b)
    (R : Realization b) (R' : Realization (frame b p)) :
    R'.compile.arity = R.compile.arity := by
  rw [R'.compile_arity, R.compile_arity]; exact frame_arity b p

/-- **`reuse` of a frame in the slot of its constructor.** Typing a `reuse` that writes the
frame `R'` into a credit obtained from the constructor `R`: the width side condition of the
rule is discharged by `frame_arity`. -/
theorem hasTy_reuse_of_frame {sg : Sig} {fs : List FunSig} {μ : Nat} {Δ : GhostCtx}
    {Γ Γ' : Ctx} {d tn tag m : Nat} {gs : List LTm} {xs : List Nat} {k : Expr}
    {Q : List Slot → Prop} {Γb : Type u} {b : GIBranch I Γb} {p : RecPos b}
    {R : Realization b} {R' : Realization (frame b p)}
    (hnb : NoBor Γ) (hc : sg.ctor tn tag = some R'.compile)
    (hd : Γ[d]? = some (.own (.credit (m + 1)))) (hcred : R.compile.fields.length = m + 1)
    (hgl : gs.length = R'.compile.ghosts) (hgu : R'.compile.guard (gs.map (LTm.denote Δ)))
    (hta : TakeArgs (Γ.set d .dead) xs (R'.compile.slots (gs.map (LTm.denote Δ))) Γ')
    (hk : HasTy sg fs μ Δ (Γ' ++ [.own (.data tn (R'.compile.out (gs.map (LTm.denote Δ))))]) k Q) :
    HasTy sg fs μ Δ Γ (.reuse d tn tag gs xs k) Q :=
  HasTy.reuse hnb hc hd
    (hcred ▸ compile_frame_arity b p R R') hgl hgu hta hk

/-- **`reuse` of a constructor in the slot of its frame.** The converse: a destructive match
on a frame frees a slot exactly the width of the constructor it suspended. -/
theorem hasTy_reuse_from_frame {sg : Sig} {fs : List FunSig} {μ : Nat} {Δ : GhostCtx}
    {Γ Γ' : Ctx} {d tn tag m : Nat} {gs : List LTm} {xs : List Nat} {k : Expr}
    {Q : List Slot → Prop} {Γb : Type u} {b : GIBranch I Γb} {p : RecPos b}
    {R : Realization b} {R' : Realization (frame b p)}
    (hnb : NoBor Γ) (hc : sg.ctor tn tag = some R.compile)
    (hd : Γ[d]? = some (.own (.credit (m + 1)))) (hcred : R'.compile.fields.length = m + 1)
    (hgl : gs.length = R.compile.ghosts) (hgu : R.compile.guard (gs.map (LTm.denote Δ)))
    (hta : TakeArgs (Γ.set d .dead) xs (R.compile.slots (gs.map (LTm.denote Δ))) Γ')
    (hk : HasTy sg fs μ Δ (Γ' ++ [.own (.data tn (R.compile.out (gs.map (LTm.denote Δ))))]) k Q) :
    HasTy sg fs μ Δ Γ (.reuse d tn tag gs xs k) Q :=
  HasTy.reuse hnb hc hd
    (hcred ▸ (compile_frame_arity b p R R').symm) hgl hgu hta hk

/-- Every constructor of the zipper description is a frame of a constructor of `D`, and its
compiled width (for any realization) is that constructor's. -/
theorem zipper_compiled_widths (D : GIDesc I) (root : I)
    (f : GIBranch (I ⊕ I) PUnit.{u + 1}) (hf : f ∈ (ZipGIDesc D root).branches)
    (R : Realization f) :
    R.compile.arity = 0 ∨
    ∃ b ∈ D.branches, ∃ p : RecPos b, f = frame b p ∧ R.compile.arity = runtimeArity b := by
  rw [R.compile_arity]
  rcases zipGIDesc_frame_arity D root f hf with h | ⟨b, hb, p, hfb, h, -⟩
  · exact .inl h
  · exact .inr ⟨b, hb, p, hfb, h⟩

end DisplayedSelf.FIP.Compile
