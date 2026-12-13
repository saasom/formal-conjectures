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
# Radical growth for binary forms with repeated factors

Let $F$ be a nonzero integral binary form of degree $D$. Its reduced projective
support $S$ of degree $r$ is supplied as data. Write $H=\log\max(|a|,|q|)$,
$N=\log\operatorname{rad}|F(a,q)|$ and $h(S)=1+\log\sum_i|s_i|$.
The multiplier $R$ is `EffectiveGranville.granvilleCutoff`.

*Reference:* [Source statements](https://github.com/saasom/effective-granville-non-squarefree/blob/54972ae3a570ca70937d0aee7ae1eba09ae0e588/NonSquarefreeChallenge.lean).
-/

@[expose] public section

namespace EffectiveNonSquarefreeGranville

open Real EffectiveGranville

/-- The primitive form $S$ has the same affine roots as $F$, each with multiplicity one.
It has a simple root at infinity exactly when $F$ vanishes there. -/
def IsReducedSupport (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) : Prop :=
  f ≠ 0 ∧ f.natDegree ≤ D ∧ s.IsPrimitive ∧ (s.map (Int.castRingHom ℚ)).Separable ∧
  s.natDegree ≤ r ∧ r ≤ s.natDegree + 1 ∧ (r = s.natDegree ↔ D = f.natDegree) ∧
  s.map (Int.castRingHom ℚ) ∣ f.map (Int.castRingHom ℚ) ∧
  ∃ k : ℕ, f.map (Int.castRingHom ℚ) ∣ (s.map (Int.castRingHom ℚ)) ^ k

/-- The constant form $1$ has empty projective support. -/
@[category test, AMS 11]
theorem isReducedSupport_one : IsReducedSupport 1 0 1 0 := by
  simp [IsReducedSupport, Polynomial.isPrimitive_one, Polynomial.separable_one]

/-- The form $Y^2$ has the single point at infinity as its reduced support. -/
@[category test, AMS 11]
theorem isReducedSupport_y_sq : IsReducedSupport 1 2 1 1 := by
  simp [IsReducedSupport, Polynomial.isPrimitive_one, Polynomial.separable_one]

/-- For $r\ge 3$ and $0<\varepsilon\le 1$, every coprime pair with $F(a,q)\ne 0$
satisfies $(r-2-\varepsilon)H<N+r h(S) R(r,\lceil1/\varepsilon\rceil)$. -/
@[category research solved, AMS 11]
theorem effective_non_squarefree_granville_lower
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r)
    (hr : 3 ≤ r) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (a q : ℤ) (hc : IsCoprime a q) (hv : homEval f D a q ≠ 0) :
    (r - 2 - ε : ℝ) * H a q <
      log (rad (homEval f D a q).natAbs) + r * height s * granvilleCutoff r ⌈1 / ε⌉₊ := by
  sorry

/-- The logarithmic radical is nonnegative even at zero, where the product is empty. -/
@[category API, AMS 11]
theorem granville_zero_lower (f : Polynomial ℤ) (D : ℕ) (a q : ℤ) :
    0 ≤ log (rad (homEval f D a q).natAbs) := by
  exact log_nonneg (by exact_mod_cast (show 1 ≤ rad (homEval f D a q).natAbs from rad_pos _))

/-- For every $\varepsilon>0$ there are coprime pairs of arbitrarily large height with
$F(a,q)\ne 0$ and $N<(\max(0,r-2)+\varepsilon)H$. -/
@[category research solved, AMS 11]
theorem non_squarefree_granville_sharp_upper
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r)
    (ε : ℝ) (he : 0 < ε) (M : ℝ) :
    ∃ a q : ℤ, IsCoprime a q ∧ homEval f D a q ≠ 0 ∧ M < H a q ∧
      log (rad (homEval f D a q).natAbs) < (max (r : ℝ) 2 - 2 + ε) * H a q := by
  sorry

/-- Along coprime pairs with $F(a,q)\ne 0$ and $H\to\infty$, the lower limit of
$N/H$ is $\max(0,r-2)$. It is the supremum of all eventual lower bounds. -/
@[category research solved, AMS 11]
theorem exact_liminf_support_exponent
    (f : Polynomial ℤ) (D : ℕ) (s : Polynomial ℤ) (r : ℕ) (hs : IsReducedSupport f D s r) :
    IsLUB {t : ℝ | ∃ M : ℝ, ∀ a q : ℤ, IsCoprime a q → homEval f D a q ≠ 0 →
      M < H a q → t ≤ log (rad (homEval f D a q).natAbs) / H a q} (max (r : ℝ) 2 - 2) := by
  sorry

end EffectiveNonSquarefreeGranville
