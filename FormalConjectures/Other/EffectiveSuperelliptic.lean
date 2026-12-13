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

public import FormalConjecturesUtil

/-!
# Heights of rational points on superelliptic curves

Write $U$ for the sum of the logarithmic heights of the nonzero coefficients of $f$,
$m$ for its degree and $B=1+U+\log(m+1)$. Let $R$ be the explicit multiplier
`EffectiveGranville.granvilleCutoff`. For $N=2$, the cases $m=5,6$ both allow $a=3$.

*Reference:* [Source statements](https://github.com/saasom/effective-rational-superelliptic/blob/555b63ba9100b310f1805887da2185149d662bd5/SuperellipticChallenge.lean).
-/

@[expose] public section

namespace EffectiveSuperelliptic

open Real EffectiveGranville

/-- The logarithmic height of a rational number in lowest terms. -/
noncomputable def ratHeight (q : ℚ) : ℝ := log (max |(q.num : ℝ)| (q.den : ℝ))

/-- The sum of the logarithmic heights of the nonzero coefficients of $f$. -/
noncomputable def polyCoeffHeightSum (f : Polynomial ℚ) : ℝ :=
  ∑ i ∈ f.support, ratHeight (f.coeff i)

/-- The coefficient height convention agrees with Mathlib on rational numbers. -/
@[category API, AMS 11]
theorem ratHeight_eq_logHeight (q : ℚ) : ratHeight q = Height.logHeight₁ q := by
  simp [ratHeight, Rat.logHeight₁_eq_log_max, Nat.cast_max]

/-- The zero polynomial has empty support. -/
@[category test, AMS 11]
theorem polyCoeffHeightSum_zero : polyCoeffHeightSum 0 = 0 := by
  simp [polyCoeffHeightSum]

/-- Let $f$ be separable over $\mathbb Q$ and let $D=aN$ be $m$ or $m+1$, where
$N\ge 2$ and $a(N-1)\ge 3$. Every affine rational point $(t,s)$ on $s^N=f(t)$,
including those with $s=0$, satisfies $h(t)<2(B+2U+DBR(D,2))$. -/
@[category research solved, AMS 11 14]
theorem effective_rational_superelliptic (f : Polynomial ℚ) (hf : f.Separable)
    (N a : ℕ) (hN : 2 ≤ N) (hlo : f.natDegree ≤ a * N) (hhi : a * N ≤ f.natDegree + 1)
    (hgap : 3 ≤ a * (N - 1)) (t s : ℚ) (hpoint : s ^ N = f.eval t) :
    let U := polyCoeffHeightSum f
    let m := f.natDegree
    let D := a * N
    ratHeight t < 2 * (1 + U + log ((m : ℝ) + 1) + 2 * U +
      (D : ℝ) * (1 + U + log ((m : ℝ) + 1)) * granvilleCutoff D 2) := by
  sorry

end EffectiveSuperelliptic
