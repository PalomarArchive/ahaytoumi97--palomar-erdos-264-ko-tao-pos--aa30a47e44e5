/-
Copyright 2025 The Formal Conjectures Authors.
Copyright 2026 Adam Haytoumi.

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

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Erdős Problem 264: irrationality sequences with $a_n \sim F(n)$

A sequence of natural numbers $a_n$ is an *irrationality sequence* if $\sum_n 1/(a_n + b_n)$ is
irrational for every bounded sequence of integers $b_n$ with $b_n \neq 0$ and $a_n + b_n \neq 0$
for all $n$. Erdős Problem 264 ([erdosproblems.com/264](https://www.erdosproblems.com/264)) asks
whether $2^n$ and $n!$ are irrationality sequences. Kovač and Tao [KoTa24] proved that $2^n$ is
not one. As far as we know, the question for $n!$ is open.

The theorem below is Theorem 2.7 of [KoTa24], for functions $F$ with natural number values: if
$F(n+1)/F(n) \to \infty$, then some irrationality sequence $a_n$ satisfies $a_n \sim F(n)$. For
example, some irrationality sequence is asymptotic to $n!$.

The definition `Erdos264.IsIrrationalitySequence` and the theorem
`Erdos264.erdos_264.variants.ko_tao_pos`, with their docstrings, are verbatim copies from
`FormalConjectures/ErdosProblems/264.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `79ee62f15b78fb47d33c4193315bdec9fa708bf0`. This file has the same `open` declarations as
that file. It omits the attribute `@[category research solved, AMS 11]` of the theorem, because
formal-conjectures defines that attribute. `Erdos264KoTaoPos/FCDefs.lean` contains the same
definition with the same imports.

Notes on the Lean statement:

- Sequences are indexed from $0$.
- The value of `∑'` is $0$ when the series does not converge unconditionally, and $0$ is
  rational. So an irrationality sequence makes every series $\sum_n 1/(a_n + b_n)$ of the
  definition converge.
- The definition does not require $a_n$ to be positive or increasing. [KoTa24] defines these
  sequences, there called *Type 3 irrationality sequences*, among the strictly increasing
  sequences of positive integers.
- In Lean $x / 0 = 0$. So the hypothesis forces $F(n) > 0$ for all large $n$. It allows
  $F(n) = 0$ for finitely many $n$.
- `u ~[atTop] v` means $u_n - v_n = o(v_n)$. Since $F(n) > 0$ for all large $n$, the conclusion
  says that $a_n / F(n) \to 1$.

[KoTa24] V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*,
Acta Math. Hungar. 175 (2025), 572–608. [arXiv:2406.17593](https://arxiv.org/abs/2406.17593).
-/

@[expose] public section

namespace Erdos264

open Filter

open scoped ENNReal Asymptotics

/--
A sequence $a_n$ of integers is called an irrationality sequence if for every bounded sequence of integers $b_n$ with $a_n + b_n \neq 0$ and
$b_n \neq 0$ for all $n$, the sum
$$
  \sum \frac{1}{a_n + b_n}
$$
is irrational.

Note: there are other possible definitions of this concept. See
FormalConjectures/ErdosProblems/263.lean for another possible definition.
-/
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

/--
On the other hand, Kovač and Tao [KoTa24] do prove that for any function $F$ with
$\lim_{n \to \infty} \frac{F(n + 1)}{F(n)} = \infty$ there exists such an irrationality sequence with $a_n \sim F(n)$.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series. arXiv:2406.17593 (2024).
-/
theorem erdos_264.variants.ko_tao_pos {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    ∃ a : ℕ → ℕ, IsIrrationalitySequence a ∧ (fun n ↦ (a n : ℝ)) ~[atTop] fun n ↦ (F n : ℝ) := by
  sorry

end Erdos264
