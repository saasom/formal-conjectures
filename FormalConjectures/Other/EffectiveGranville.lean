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
# Effective Granville inequalities for squarefree binary forms

Let $F$ be the degree-$d$ homogenization of a primitive integral polynomial $f$
separable over $\mathbb Q$. Allowing $d=\deg f+1$ permits one simple root at infinity.
For coprime $a,q$ with $F(a,q)\ne 0$, write $H=\log\max(|a|,|q|)$,
$N=\log\operatorname{rad}|F(a,q)|$ and $h(f)=1+\log\sum_i |f_i|$.
Let $R$ denote `granvilleCutoff` and $m=\lceil 1/\varepsilon\rceil$.

*Reference:* [Source statements](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Challenge.lean).
-/

@[expose] public section

namespace EffectiveGranville

open Real

/-- For $d\ge 2$ and $0<\varepsilon\le 1$, if $H>h(f)R(d,m)$, then
$dH-N<(2+\varepsilon)H$. -/
@[category research solved, AMS 11]
theorem effective_granville (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) (hl : height f * granvilleCutoff d ⌈1 / ε⌉₊ < H a q) :
    (d : ℝ) * H a q - log (rad (homEval f d a q).natAbs) < (2 + ε) * H a q := by
  sorry

/-- For $d\ge 2$ and $0<\varepsilon\le 1$, the bound
$(d-2-\varepsilon)H<N+d h(f)R(d,m)$ holds at every height. -/
@[category research solved, AMS 11]
theorem effective_granville_additive (f : Polynomial ℤ) (d : ℕ)
    (hp : f.IsPrimitive) (hs : (f.map (Int.castRingHom ℚ)).Separable)
    (hf : f.natDegree ≤ d) (hg : d ≤ f.natDegree + 1) (hd : 2 ≤ d)
    (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1) (a q : ℤ) (hc : IsCoprime a q)
    (hv : homEval f d a q ≠ 0) :
    (d - 2 - ε : ℝ) * H a q <
      log (rad (homEval f d a q).natAbs) + d * height f * granvilleCutoff d ⌈1 / ε⌉₊ := by
  sorry

end EffectiveGranville
