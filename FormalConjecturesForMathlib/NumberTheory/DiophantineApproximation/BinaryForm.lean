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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.PrimeFin

/-!
# Heights and values of integral binary forms

A polynomial $f$ and a degree $d\ge\deg f$ specify the homogenization $Y^d f(X/Y)$.
The coefficient formula also covers points at infinity.

*Reference:* [Granville, Ridout and Roth inequalities](https://github.com/saasom/effective-granville-ridout-roth/blob/c9639a711c8d4546fa6b61c793086f47a74edbe7/Challenge.lean).
-/

@[expose] public section

namespace EffectiveGranville

open Real

/-- One plus the logarithm of the sum of the absolute coefficients. -/
noncomputable def height (f : Polynomial ℤ) : ℝ :=
  1 + log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)

/-- Evaluation of the degree-$d$ homogenization at $(a,q)$ for $d\ge\deg f$. -/
def homEval (f : Polynomial ℤ) (d : ℕ) (a q : ℤ) : ℤ :=
  ∑ i ∈ f.support, f.coeff i * a ^ i * q ^ (d - i)

/-- Logarithmic projective height for coprime integral coordinates. -/
noncomputable def H (a q : ℤ) : ℝ := log (max |(a : ℝ)| |(q : ℝ)|)

/-- Product of the distinct prime divisors, with the empty product at $0$ and $1$. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- Sum of the logarithms of the primes in $S$. -/
noncomputable def logSum (S : Finset ℕ) : ℝ := ∑ p ∈ S, log p

theorem homEval_one (f : Polynomial ℤ) (d : ℕ) (a : ℤ) : homEval f d a 1 = f.eval a := by
  simp [homEval, Polynomial.eval_eq_sum, Polynomial.sum]

theorem H_one_zero : H 1 0 = 0 := by
  simp [H]

theorem rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ hp => Nat.pos_of_mem_primeFactors hp

theorem logSum_empty : logSum ∅ = 0 := by
  simp [logSum]

end EffectiveGranville
