/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.CreditStore

/-!
# Closures and the Closure Lock (`DisplayedSelf.FIP.Closure`)

A closure is a defunctionalised cell: a constructor cell whose fields are the captured
values. Nothing is added to the machine. Building a closure is a `reuse`, and calling one is
a match followed by a tail call, so soundness is inherited from `CreditStore`.

What the skew rig contributes is the *grade of a capture*. A value captured at slot grade
`r` and used by the closure at multiplicity `q` is demanded at grade `q · r`. A closure that
may be called many times has `q = omega`, and `omega · uniq = bot`: it cannot capture an
owned value. This is `SkewRig.closure_lock`, and here it is a hypothesis of typing rules.

It is not needed for memory safety. Calling a many-shot closure is a read-only match, and
a read-only match presents owned fields as shared, so a many-shot closure over an owned
field is memory-safe but its body sees shared data where the declared slot says owned. The
lock is the condition under which the declared slots are true of every call, and
`hasTy_callMany` is the rule that uses it: the body of a many-shot closure is typed against
the declared captured entries.
-/

namespace DisplayedSelf.FIP.Closure

open DisplayedSelf.FIP.SkewRig
open DisplayedSelf.FIP.CreditStore

/-- The grade at which a slot's value is demanded of whoever holds it: unique for an owned
slot, shared for a shared slot. -/
def slotGrade : Slot → FIPGrade
  | .own _ => .uniq
  | .shr _ => .omega

/-- Capturing the slots `ss` into a closure called at multiplicity `q`: every capture is
well-moded in the skew rig. -/
def CaptureOK (q : FIPGrade) (ss : List Slot) : Prop :=
  ∀ s ∈ ss, FIPGrade.mul q (slotGrade s) ≠ .bot

/-- Closures called at most once capture anything. -/
theorem capture_once {q : FIPGrade} (hq : q = .uniq ∨ q = .lin) (ss : List Slot) :
    CaptureOK q ss := by
  intro s _
  rcases hq with rfl | rfl <;> cases s <;> simp [slotGrade, FIPGrade.uniq_mul, FIPGrade.lin_mul]

/-- **The closure lock, for slots.** A closure that may be called many times captures
exactly the shared slots. -/
theorem capture_many_iff (ss : List Slot) :
    CaptureOK .omega ss ↔ ∀ s ∈ ss, ∃ T, s = .shr T := by
  constructor
  · intro h s hs
    cases s with
    | own T => exact absurd FIPGrade.omega_mul_uniq (h _ hs)
    | shr T => exact ⟨T, rfl⟩
  · intro h s hs
    obtain ⟨T, rfl⟩ := h s hs
    simp [slotGrade, FIPGrade.mul]

/-- An owned capture is rejected at multiplicity `omega`. -/
theorem capture_many_rejects_owned {T : Ty} {ss : List Slot} (h : Slot.own T ∈ ss) :
    ¬ CaptureOK .omega ss :=
  fun hc => hc _ h FIPGrade.omega_mul_uniq

/-- Under the lock, the view a read-only match gives of the captured fields is exactly the
declared entries. -/
theorem view_many_declared {ss : List Slot} (h : ∀ s ∈ ss, ∃ T, s = .shr T) :
    ss.map (viewEntry true) = ss.map Slot.toEntry := by
  apply List.map_congr_left
  intro s hs
  obtain ⟨T, rfl⟩ := h s hs
  rfl

/-- Without it, they differ: a read-only match presents an owned datum as shared. -/
theorem view_many_owned_differs (tn : Nat) (idx : List LVal) :
    viewEntry true (.own (.data tn idx)) ≠ Slot.toEntry (.own (.data tn idx)) := by
  intro h; cases h

/-- A type name denotes a many-shot closure type: every constructor captures only shared
slots. -/
def ManyClosure (sg : Sig) (tn : Nat) : Prop :=
  ∀ tag c, sg.ctor tn tag = some c → ∀ gw, CaptureOK .omega (c.slots gw)

/-- **Calling a many-shot closure.** A read-only match on a shared closure, whose body is
typed against the *declared* captured entries. The lock makes that sound: it is what
identifies the declared entries with what the match presents. -/
theorem hasTy_callMany {sg : Sig} {fs : List FunSig} {μ : Nat} {Δ : GhostCtx} {Γ : Ctx}
    {x tn : Nat} {idx : List LVal} {brs : Nat → Expr} {Q : List Slot → Prop}
    (hx : Γ[x]? = some (.shr (.data tn idx))) (hclos : ManyClosure sg tn)
    (hbr : ∀ (tag : Nat) (c : CtorSig) (gw : List LVal), sg.ctor tn tag = some c →
      gw.length = c.ghosts → c.guard gw → c.out gw = idx →
      HasTy sg fs μ (Δ ++ gw) (Γ ++ c.entries gw) (brs tag) Q) :
    HasTy sg fs μ Δ Γ (.bmatch x brs) Q := by
  refine HasTy.bmatch (e := .shr (.data tn idx)) hx FIPGrade.omega_derelicts_to_lin rfl ?_
  intro tag c gw hc hl hg ho
  have hv := view_many_declared ((capture_many_iff _).mp (hclos tag c hc gw))
  have := hbr tag c gw hc hl hg ho
  simpa [Entry.isShr, CtorSig.slots, CtorSig.entries, List.map_map] using
    (show HasTy sg fs μ (Δ ++ gw) (Γ ++ (c.slots gw).map (viewEntry true)) (brs tag) Q by
      rw [hv]; exact this)

/-- Build a many-shot closure: write the captured values into a credit, then freeze the
cell. `r` is the register of the new closure. -/
def mkClosMany (d tn tag : Nat) (gs : List LTm) (xs : List Nat) (r : Nat) (k : Expr) : Expr :=
  .reuse d tn tag gs xs (.freeze r k)

theorem set_last (Γ : Ctx) (a b : Entry) : (Γ ++ [a]).set Γ.length b = Γ ++ [b] := by
  induction Γ with
  | nil => rfl
  | cons e Γ ih => simp [ih]

/-- **Constructing a many-shot closure.** -/
theorem hasTy_mkClosMany {sg : Sig} {fs : List FunSig} {μ : Nat} {Δ : GhostCtx} {Γ Γ' : Ctx}
    {d tn tag m r : Nat} {gs : List LTm} {xs : List Nat} {k : Expr} {c : CtorSig}
    {Q : List Slot → Prop} (hclos : ManyClosure sg tn)
    (hnb : NoBor Γ) (hc : sg.ctor tn tag = some c)
    (hd : Γ[d]? = some (.own (.credit (m + 1)))) (hw : c.fields.length = m + 1)
    (hgl : gs.length = c.ghosts) (hgu : c.guard (gs.map (LTm.denote Δ)))
    (hta : TakeArgs (Γ.set d .dead) xs (c.slots (gs.map (LTm.denote Δ))) Γ')
    (hr : Γ'.length = r)
    (hk : HasTy sg fs μ Δ
      (Γ' ++ [.shr (.data tn (c.out (gs.map (LTm.denote Δ))))]) k Q) :
    HasTy sg fs μ Δ Γ (mkClosMany d tn tag gs xs r k) Q := by
  have _ := hclos tag c hc
  refine HasTy.reuse hnb hc hd hw hgl hgu hta ?_
  refine HasTy.freeze (x := r) (tn := tn) (idx := c.out (gs.map (LTm.denote Δ)))
    (by subst hr; simp) ?_
  subst hr
  rw [set_last]
  exact hk

/-- **Capturing one owned register twice is rejected.** In the rig, two uses of a unique
value sum to the error grade (`uniq + uniq = bot`); on the machine, the first use moves the
value out of its register and the second finds it dead. This is the same fact twice. -/
theorem capture_twice_rejected {Γ Γ' : Ctx} {x tn : Nat} {idx : List LVal} {s : Slot}
    (hx : Γ[x]? = some (.own (.data tn idx))) :
    FIPGrade.add .uniq .uniq = .bot ∧
    ¬ TakeArgs Γ [x, x] [.own (.data tn idx), s] Γ' := by
  refine ⟨rfl, ?_⟩
  intro h
  have hlt : x < Γ.length := (List.getElem?_eq_some_iff.mp hx).1
  have hd : (Γ.set x .dead)[x]? = some .dead := List.getElem?_set_self hlt
  cases h with
  | move _ h2 =>
    cases h2 with
    | scalar hx2 _ _ => rw [hd] at hx2; cases hx2
    | move hx2 _ => rw [hd] at hx2; cases hx2
    | share hx2 _ => rw [hd] at hx2; cases hx2

end DisplayedSelf.FIP.Closure
