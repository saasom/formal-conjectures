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
# Explicit height bounds for Thue and Thue–Mahler equations

Let $F$ be the degree-$D$ homogenization of a primitive integral polynomial $f$
separable over $\mathbb Q$. Here $D\ge 3$ and $D-\deg f$ is zero or one, so $F$
can have a simple root at infinity. Write $H=\log\max(|x|,|y|)$,
$h(f)=1+\log\sum_i|f_i|$ and $R$ for `EffectiveGranville.granvilleCutoff`.

*Reference:* [Source statements](https://github.com/saasom/effective-thue-mahler/blob/9f07d16228298c3567e4c901d15151d2aeaf6894/ThueMahlerChallenge.lean).
-/

@[expose] public section

namespace EffectiveThueMahler

open Real EffectiveGranville

/-- Suppose $x,y$ are coprime and every prime divisor of the nonzero value $F(x,y)$
belongs to $S$ or divides $M\ne 0$. For $0<\varepsilon\le 1$,
$$(D-2-\varepsilon)H<\log\operatorname{rad}|M|+\sum_{p\in S}\log p
  + D h(f)R(D,\lceil1/\varepsilon\rceil).$$
At $D=3$, take $\varepsilon<1$ to get a positive coefficient of $H$. -/
@[category research solved, AMS 11]
theorem effective_thue_mahler (f : Polynomial ℤ) (D : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ D) (hg : D ≤ f.natDegree + 1) (hd : 3 ≤ D)
    (M : ℤ) (hM : M ≠ 0) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (x y : ℤ) (hc : IsCoprime x y)
    (hv : homEval f D x y ≠ 0)
    (hsupp : ∀ p ∈ (homEval f D x y).natAbs.primeFactors, p ∈ S ∨ p ∣ M.natAbs) :
    ((D : ℝ) - 2 - ε) * H x y <
      log (rad M.natAbs) + logSum S + (D : ℝ) * height f * granvilleCutoff D ⌈1 / ε⌉₊ := by
  sorry

/-- For every integral solution of $F(x,y)=M\ne 0$, including pairs with a common
factor, $H<2(\log\operatorname{rad}|M|+D h(f)R(D,2))+(\log |M|)/D$. -/
@[category research solved, AMS 11]
theorem effective_thue (f : Polynomial ℤ) (D : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ D) (hg : D ≤ f.natDegree + 1) (hd : 3 ≤ D)
    (M : ℤ) (hM : M ≠ 0) (x y : ℤ) (hv : homEval f D x y = M) :
    H x y < 2 * (log (rad M.natAbs) + (D : ℝ) * height f * granvilleCutoff D 2) +
      log (M.natAbs : ℝ) / (D : ℝ) := by
  sorry

end EffectiveThueMahler
