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
# Effective Ridout and Roth inequalities

Let $\alpha$ be a real root of an integral polynomial $f$ of degree $d\ge 2$.
Write $h(f)=1+\log\sum_i|f_i|$ and $R$ for `granvilleCutoff`.
For the reduced estimates assume $f$ is primitive and irreducible, $q>0$,
$\gcd(a,q)=1$, $0<\varepsilon\le 1$ and $m=\lceil1/\varepsilon\rceil$.

*Reference:* [Source statements](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Challenge.lean).
-/

@[expose] public section

namespace EffectiveGranville

open Real

/-- Let $a\ne0$ and let $S$ be a finite set of primes.
If $\log q>(h(f)+\sum_{p\in S}\log p)R(d+2,m)$, then
$q^{-2-\varepsilon}<|\alpha-a/q|\prod_{p\in S}|a|_p |q|_p$, with $|p|_p=1/p$. -/
@[category research solved, AMS 11]
theorem effective_ridout (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (S : Finset ℕ) (hS : ∀ l ∈ S, l.Prime) (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1)
    (a q : ℤ) (ha : a ≠ 0) (hq : 0 < q) (hc : IsCoprime a q)
    (hC : (height f + logSum S) * granvilleCutoff (f.natDegree + 2) ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| *
      ∏ l ∈ S, ((padicNorm l (a : ℚ) * padicNorm l (q : ℚ) : ℚ) : ℝ) := by
  sorry

/-- For a reduced fraction with $\log q>h(f)R(d,m)$,
$q^{-2-\varepsilon}<|\alpha-a/q|$. -/
@[category research solved, AMS 11]
theorem effective_roth (f : Polynomial ℤ) (hp : f.IsPrimitive)
    (hi : Irreducible f) (hd : 2 ≤ f.natDegree) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hq : 0 < q) (hc : IsCoprime a q)
    (hC : height f * granvilleCutoff f.natDegree ⌈1 / ε⌉₊ < log q) :
    (q : ℝ) ^ (-2 - ε) < |α - a / q| := by
  sorry

/-- Suppose $f$ is irreducible over $\mathbb Q$. For $n\ge 0$, $x\in\mathbb Z$ and
$y\in\mathbb Z_{>0}$ with $\log y>d h(f)(R(d,n+1)+3)$,
$y^{-2-1/(n+1)}<|\alpha-x/y|$. The fraction need not be reduced. -/
@[category research solved, AMS 11]
theorem effective_roth_unreduced (n : ℕ) (f : Polynomial ℤ) (hd : 2 ≤ f.natDegree)
    (hi : Irreducible (f.map (Int.castRingHom ℚ))) (α : ℝ) (hα : Polynomial.aeval α f = 0)
    (x y : ℤ) (hy : 0 < y)
    (h : (f.natDegree : ℝ) *
      (height f * granvilleCutoff f.natDegree (n + 1) + 3 * height f) < log y) :
    (y : ℝ) ^ (-2 - 1 / ((n : ℝ) + 1)) < |α - x / y| := by
  sorry

end EffectiveGranville
