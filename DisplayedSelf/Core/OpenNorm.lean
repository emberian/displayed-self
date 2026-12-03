/-
Copyright (c) 2026. All rights reserved.
-/
import DisplayedSelf.Core.OpenNorm.Fundamental
import DisplayedSelf.Core.OpenNorm.Standardization

/-!
# Open normalization (`DisplayedSelf.Core.OpenNorm`)

A Kripke logical relation over `ParRed`-normalization with neutral types and renaming-quantified
binders, whose fundamental lemma (`DisplayedSelf.Core.OpenNorm.fundamental`) yields:

* `open_normalization`: every well-typed term in a well-formed context is weakly normalizing;
* `normalizeWellTyped`: its `ParRed`-normal form, computed without choice;
* `decidable_conv_wellTyped`: decidability of definitional conversion of well-typed terms;
* `Standardization.parSteps_head_normalization`: the untyped statement, for every term that parallel-reduces
  to a type former.
* `head_normalization`: valid types that reduce to a type former reach it by weak-head evaluation.
-/
