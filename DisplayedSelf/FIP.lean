/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.FIP.SkewRig
import DisplayedSelf.FIP.GIDesc
import DisplayedSelf.FIP.DerivativeFIP
import DisplayedSelf.FIP.CreditStore
import DisplayedSelf.FIP.Compile
import DisplayedSelf.FIP.Conversion
import DisplayedSelf.FIP.Closure
import DisplayedSelf.FIP.Examples
import DisplayedSelf.FIP.OrnamentHeap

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
  mode `0`, non-interference of erased annotations, and termination by a ghost measure
  (`fip_terminates_of_measure`, `fip_total`).
* `FIP.Compile`: descriptions to constructor signatures. A signature realizing a telescope
  has the telescope's width; the signature of a frame is obtained from the signature of its
  constructor by `frame_arity`, and `reuse` of a frame in the slot of its constructor (and
  back) is typed by that theorem.
* `FIP.Conversion`: mode-`0` conversion `Conv₀` as an admissible rule of `HasTy`.
* `FIP.Closure`: closures as defunctionalised cells; the closure lock `omega · uniq = bot`
  as the side condition of the typing rule for calling a many-shot closure.
* `FIP.Examples`: in-place reversal of a length-indexed vector, and in-place descent and
  ascent through the derivative zipper of a size-indexed tree, to any depth; both are
  total-correctness theorems that allocate nothing.
* `FIP.OrnamentHeap`: forgetting the length index of a vector is the identity on the heap,
  for whole structures.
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
  example := @CreditStore.fip_terminates_of_measure
  example := @CreditStore.fip_total
  example := @CreditStore.storeTyped_disjoint
  example := @CreditStore.mode_zero_credit_irrelevance
  example := @CreditStore.zero_ghost_noninterference
  example := @Compile.compile_frame_arity
  example := @Compile.hasTy_reuse_of_frame
  example := @Compile.hasTy_reuse_from_frame
  example := @Conversion.hasTy_conv
  example := @Closure.capture_many_iff
  example := @Closure.hasTy_callMany
  example := @Closure.hasTy_mkClosMany
  example := @Examples.vrev_fip_total
  example := @Examples.zipper_typed
  example := @Examples.tree_zipper_fip_total
  example := @OrnamentHeap.vec_repr_forget_list
end VerifiedReferences

/-- Structured summary `(theoremName, whatItEstablishes)` of Part IV (`DisplayedSelf.FIP`). -/
def summary : List (String × String) :=
  [ ("SkewRig.FIPGrade.uniqueness_linearity_opposite & mul_skew_assoc & closure_lock",
     "Uniqueness and linearity are graded in opposite directions around sharing, scaling is skew-associative, and the closure lock separates many-shot closures from unique cells.")
  , ("SkewRig.FIPGrade.forgetUniq_hom",
     "Forgetting the uniqueness distinction is a homomorphism onto the {0, 1, ω} rig of Core.Grades.")
  , ("GIDesc.Orn₀.runtimeArity_eq & words_forget & orn₀_arity_invariance",
     "Ornaments by erased fields preserve the physical width of every constructor, and the forgetful map is the identity on runtime words.")
  , ("DerivativeFIP.plugEquiv & frameEquiv & zipGIDesc_frame_arity",
     "Derivatives classify one-hole contexts, and a zipper frame is exactly as wide as the constructor it suspends.")
  , ("CreditStore.fip_progress & fip_preservation & fip_store_conservation & fip_total",
     "A sized reuse-credit calculus over a store of fixed capacity: progress, preservation, conservation of cells and words, and termination by a ghost measure.")
  , ("CreditStore.mode_zero_credit_irrelevance & zero_ghost_noninterference",
     "Credits are irrelevant at mode 0 and erased annotations cannot influence the store.")
  , ("Compile.compile_frame_arity & Conversion.hasTy_conv & Closure.hasTy_callMany",
     "Descriptions compile to signatures whose frames reuse their constructor's slot, mode-0 conversion is admissible, and many-shot closures are typed by the closure lock.")
  , ("Examples.vrev_fip_total & tree_zipper_fip_total & OrnamentHeap.vec_repr_forget_list",
     "In-place reversal of a length-indexed vector and in-place zipper traversal of a size-indexed tree allocate nothing at any depth, and forgetting the length index is the identity on the heap.")
  ]

end DisplayedSelf.FIP
