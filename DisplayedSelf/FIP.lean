/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.SkewRig
import DisplayedSelf.FIP.GIDesc
import DisplayedSelf.FIP.DerivativeFIP
import DisplayedSelf.FIP.CreditStore
import DisplayedSelf.FIP.Examples

/-!
# Zero-Cost Reuse, Twice (`DisplayedSelf.FIP`)

"Zero-cost reuse" names two things. In type theory it is the sharing of one runtime
representation between a datatype and its indexed refinements, because indices and proofs
are erased. In functional compilation it is the overwriting of a consumed constructor cell
by a new one, because the consumer held the only reference. This part mechanizes both and
the fact that joins them.

* `FIP.SkewRig`: the resource algebra. Uniqueness and linearity are graded in opposite
  directions around sharing; scaling is skew-associative; forgetting the distinction is a
  homomorphism onto the `{0, 1, ω}` rig of `Core.Grades`.
* `FIP.GIDesc`: graded indexed descriptions, the physical width `runtimeArity` of a
  constructor, and ornaments by erased fields, which preserve width and whose forgetful map
  is the identity on runtime words.
* `FIP.DerivativeFIP`: the derivative of a description. It classifies one-hole contexts,
  and a zipper frame (context plus parent pointer) is exactly as wide as the constructor it
  suspends, for every description, constructor and position.
* `FIP.CreditStore`: a calculus with sized reuse credits over a store of fixed capacity,
  with progress, preservation, conservation of cells and words, irrelevance of credits at
  mode `0`, and non-interference of erased annotations.
* `FIP.Examples`: in-place reversal of a length-indexed vector, and an in-place edit
  through the derivative zipper of a size-indexed tree.
-/

namespace DisplayedSelf.FIP

section VerifiedReferences
  example := @SkewRig.FIPGrade.uniqueness_linearity_opposite
  example := @SkewRig.FIPGrade.mul_skew_assoc
  example := @SkewRig.FIPGrade.mul_not_assoc
  example := @SkewRig.FIPGrade.closure_lock
  example := @SkewRig.FIPGrade.forgetUniq_hom
  example := @SkewRig.aliasing_corrupts_naive_linear_overwrite
  example := @GIDesc.Orn₀.runtimeArity_eq
  example := @GIDesc.Orn₀.words_forget
  example := @GIDesc.orn₀_arity_invariance
  example := @DerivativeFIP.plugEquiv
  example := @DerivativeFIP.frameEquiv
  example := @DerivativeFIP.derivGIDesc_arity_preservation
  example := @DerivativeFIP.zipGIDesc_frame_arity
  example := @CreditStore.fip_progress
  example := @CreditStore.fip_preservation
  example := @CreditStore.fip_store_conservation
  example := @CreditStore.fip_terminates_callFree
  example := @CreditStore.storeTyped_disjoint
  example := @CreditStore.mode_zero_credit_irrelevance
  example := @CreditStore.zero_ghost_noninterference
  example := @Examples.vrev_fip
  example := @Examples.tree_zipper_fip
end VerifiedReferences

end DisplayedSelf.FIP
