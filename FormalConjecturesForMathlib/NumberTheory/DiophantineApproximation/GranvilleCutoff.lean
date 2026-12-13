/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Explicit cutoff for Granville's radical inequality

The same multiplier occurs in the height bounds for binary forms, rational approximations
and superelliptic curves. Its arguments are the degree and the ceiling of the reciprocal error.

*Reference:* [Effective Granville, Ridout and Roth inequalities](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Challenge.lean).
-/

@[expose] public section

namespace EffectiveGranville

open Real

/-- The multiplier $R(d,m)$ in the explicit height cutoff, with $m = \lceil 1/\varepsilon\rceil$. -/
noncomputable def granvilleCutoff (d m : ℕ) : ℝ :=
  let E := 10 ^ 4 * m
  let s : ℕ := 2 ^ (10 ^ 10 * d * E)
  let L : ℕ := 2 ^ (2 ^ (s ^ 2))
  let S := L ^ 200
  let k : ℕ := 2 ^ ⌈2 * exp (exp (exp S))⌉₊
  let Q := k ^ 2
  let n := Q ^ 2 * ⌈exp k⌉₊
  exp (exp n)

theorem one_lt_granvilleCutoff (d m : ℕ) : 1 < granvilleCutoff d m :=
  one_lt_exp_iff.mpr (exp_pos _)

end EffectiveGranville
