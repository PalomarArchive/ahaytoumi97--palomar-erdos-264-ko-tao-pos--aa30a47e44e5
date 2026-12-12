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

public import Erdos264KoTaoPos.FCDefs
public import Mathlib.Analysis.Asymptotics.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Rat.Denumerable

/-!
# Erdős Problem 264: the solution of `Challenge.lean`

This file proves `Erdos264.erdos_264.variants.ko_tao_pos`. This is Theorem 2.7 of Kovač–Tao
[KoTa24], for functions $F$ with natural number values. The definition
`Erdos264.IsIrrationalitySequence` is in `Erdos264KoTaoPos/FCDefs.lean`, with the same text and
imports as in `Challenge.lean`.

The proof is in the namespace `Erdos264.KoTaoPos`. It is a deterministic version of the proof
of [KoTa24].

Let $c_n = \min(\lfloor\sqrt{F(n)}\rfloor, \lfloor F(n)/F(n-1)\rfloor)$ (`width`). Fix a
bound $C$, and let the start index $M$ be large (`exists_good`). Take two integer sequences that
stay within $c_k + C$ of $F(k)$ for all $k \ge M$. If their tails from index $M$ have the same
sum, the sequences agree from index $M$ on (`rep_unique`). This follows from `hasSum_injective`,
a version of Lemma 6.2 of [KoTa24]. So for each rational $r$, at most one such tail has the
sum $r$.

A schedule visits every triple $(C, M, r)$ at arbitrarily late stages (`schedule_frequently`).
At stage $n$, with the triple $(C, M, r)$, the sequence `seq F` takes the value $F(n) + c_n$ if
some sequence $x$ of this kind with tail sum $r$ has $|x_n - F(n)| \le C$. Otherwise it takes the
value $F(n)$.

Suppose that a perturbation $x = $ `seq F` $+ b$ with $|b_n| \le C$ has a tail from index $M$
with sum $r$. Take a stage $n \ge M$ with the triple $(C, M, r)$ and with $c_n \ge 2C + 1$. In
the first case of the definition of `seq F`, uniqueness gives a sequence of this kind with the
value $F(n) + c_n + b_n$ at index $n$ and within $C$ of $F(n)$ there. This is impossible,
because $c_n + b_n \ge C + 1$. In the second case, $x$ itself is a sequence of this kind with
$|x_n - F(n)| = |b_n| \le C$. This is impossible too (`seq_add_not_mem_rep`). A rational sum of
the whole series would give a rational sum of the tail (`exists_rat_hasSum_tail`).

The proof in [KoTa24] chooses $a_n$ at random in $\lfloor F(n)\rfloor + \{1, \dots, c_n\}$ and
shows that the bad events have probability $0$.

[KoTa24] V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*,
Acta Math. Hungar. 175 (2025), 572–608. [arXiv:2406.17593](https://arxiv.org/abs/2406.17593).
-/

@[expose] public section

namespace Erdos264

open Filter

open scoped ENNReal Asymptotics

namespace KoTaoPos

/-! ## Definitions -/

/-- The window width $c_n = \min(\lfloor\sqrt{F(n)}\rfloor, \lfloor F(n)/F(n-1)\rfloor)$. -/
def width (F : ℕ → ℕ) (n : ℕ) : ℕ := min (Nat.sqrt (F n)) (F n / F (n - 1))

/-- From index `M` on, `F` grows fast enough for windows of radius `width F n + C`
to separate reciprocal sums. -/
def Good (F : ℕ → ℕ) (C M : ℕ) : Prop :=
  ∀ n ≥ M, 0 < F n ∧ 4 * F n ≤ F (n + 1) ∧ 2 * (width F n + C) ≤ F n ∧
    128 * (width F (n + 1) + C) * F n ^ 2 ≤ F (n + 1) ^ 2

/-- Integer sequences whose terms from index `M` on lie within `width F k + C` of `F k`,
and whose tail from index `M` sums to `r`. -/
def Rep (F : ℕ → ℕ) (C M : ℕ) (r : ℚ) : Set (ℕ → ℤ) :=
  {x | (∀ k ≥ M, |(x k : ℝ) - F k| ≤ width F k + C) ∧
    HasSum (fun k ↦ (1 : ℝ) / x (k + M)) r}

/-- A schedule that visits every triple `(C, M, r)` infinitely often. -/
def schedule (n : ℕ) : ℕ × ℕ × ℚ := Denumerable.ofNat (ℕ × ℕ × ℚ) n.unpair.1

open scoped Classical in
/-- The irrationality sequence. Stage `n` handles the triple `(C, M, r) = schedule n`. It takes
`F n + width F n` if some element of `Rep F C M r` lies within `C` of `F n` at index `n`,
and `F n` otherwise. -/
noncomputable def seq (F : ℕ → ℕ) (n : ℕ) : ℕ :=
  if ∃ x ∈ Rep F (schedule n).1 (schedule n).2.1 (schedule n).2.2,
      |(x n : ℝ) - F n| ≤ (schedule n).1 then F n + width F n else F n

/-! ## Separation of reciprocal sums (no reference to `F`) -/

/-- Geometric growth: $4^j G_m \le G_{m+j}$. -/
theorem growth {G : ℕ → ℝ} (h1 : ∀ n, 4 * G n ≤ G (n + 1)) (m j : ℕ) :
    4 ^ j * G m ≤ G (m + j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc 4 ^ (j + 1) * G m = 4 * (4 ^ j * G m) := by ring
      _ ≤ 4 * G (m + j) := by linarith
      _ ≤ G (m + j + 1) := h1 (m + j)

/-- A point within `d` of `g`, with `2d ≤ g`, lies in `[g/2, 3g/2]`. -/
theorem window_bounds {g d x : ℝ} (hd : 2 * d ≤ g) (hx : |x - g| ≤ d) :
    g / 2 ≤ x ∧ x ≤ 3 * g / 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  constructor <;> linarith

/-- Two distinct integers in the window around `g` have reciprocals at least
$4/(9g^2)$ apart. -/
theorem le_abs_one_div_sub {g d : ℝ} (hg : 0 < g) (hd : 2 * d ≤ g) {x y : ℤ} (hxy : x ≠ y)
    (hx : |(x : ℝ) - g| ≤ d) (hy : |(y : ℝ) - g| ≤ d) :
    4 / (9 * g ^ 2) ≤ |(1 : ℝ) / x - 1 / y| := by
  obtain ⟨hx1, hx2⟩ := window_bounds hd hx
  obtain ⟨hy1, hy2⟩ := window_bounds hd hy
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have h1 : (1 : ℝ) ≤ |(y : ℝ) - x| := by
    have h : (1 : ℤ) ≤ |y - x| := Int.one_le_abs (sub_ne_zero.2 (Ne.symm hxy))
    exact_mod_cast h
  have hsub : (1 : ℝ) / x - 1 / y = (y - x) / (x * y) := by
    field_simp
  have hprod : (x : ℝ) * y ≤ 3 * g / 2 * (3 * g / 2) :=
    mul_le_mul hx2 hy2 hy0.le (by linarith)
  have h9 : 1 * (9 * g ^ 2) ≤ |(y : ℝ) - x| * (9 * g ^ 2) :=
    mul_le_mul_of_nonneg_right h1 (by positivity)
  rw [hsub, abs_div, abs_of_pos (mul_pos hx0 hy0),
    div_le_div_iff₀ (by positivity) (mul_pos hx0 hy0)]
  linarith

/-- Two integers in the window around `g` have reciprocals at most $8d/g^2$ apart. -/
theorem abs_one_div_sub_le {g d : ℝ} (hg : 0 < g) (hd : 2 * d ≤ g) {x y : ℤ}
    (hx : |(x : ℝ) - g| ≤ d) (hy : |(y : ℝ) - g| ≤ d) :
    |(1 : ℝ) / x - 1 / y| ≤ 8 * d / g ^ 2 := by
  obtain ⟨hx1, -⟩ := window_bounds hd hx
  obtain ⟨hy1, -⟩ := window_bounds hd hy
  have hx0 : (0 : ℝ) < x := by linarith
  have hy0 : (0 : ℝ) < y := by linarith
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hx
  have h1 : |(y : ℝ) - x| ≤ 2 * d := by
    have h := abs_sub_le (y : ℝ) g x
    rw [abs_sub_comm g (x : ℝ)] at h
    linarith
  have hsub : (1 : ℝ) / x - 1 / y = (y - x) / (x * y) := by
    field_simp
  have hprod : g / 2 * (g / 2) ≤ (x : ℝ) * y :=
    mul_le_mul hx1 hy1 (by linarith) hx0.le
  have h2 : |(y : ℝ) - x| * g ^ 2 ≤ 2 * d * g ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (sq_nonneg g)
  have h3 : d * (g / 2 * (g / 2)) ≤ d * ((x : ℝ) * y) :=
    mul_le_mul_of_nonneg_left hprod hd0
  rw [hsub, abs_div, abs_of_pos (mul_pos hx0 hy0),
    div_le_div_iff₀ (mul_pos hx0 hy0) (by positivity)]
  linarith

/-- A sequence in the windows has a summable reciprocal series. -/
theorem summable_of_window {G D : ℕ → ℝ} (h0 : ∀ n, 0 < G n)
    (h1 : ∀ n, 4 * G n ≤ G (n + 1)) (h2 : ∀ n, 2 * D n ≤ G n) {x : ℕ → ℤ}
    (hx : ∀ n, |(x n : ℝ) - G n| ≤ D n) :
    Summable fun n ↦ (1 : ℝ) / x n := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).mul_left
      (2 / G 0)) fun n ↦ ?_
  obtain ⟨hx1, -⟩ := window_bounds (h2 n) (hx n)
  have hg : 4 ^ n * G 0 ≤ G n := by simpa using growth h1 0 n
  have hG0 := h0 0
  have hxn : (0 : ℝ) < x n := by linarith [h0 n]
  have hgeo : 2 / G 0 * (1 / 4 : ℝ) ^ n = 2 / (4 ^ n * G 0) := by
    rw [one_div, inv_pow]
    field_simp
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), hgeo,
    div_le_div_iff₀ hxn (by positivity)]
  linarith

/-- The difference at index `j + (m + 1)` is at most $16^{-j} / (16 G_m^2)$ in absolute
value. -/
theorem abs_sub_le_geometric {G D : ℕ → ℝ} (h0 : ∀ n, 0 < G n) (h1 : ∀ n, 4 * G n ≤ G (n + 1))
    (h2 : ∀ n, 2 * D n ≤ G n) (h3 : ∀ n, 128 * D (n + 1) * G n ^ 2 ≤ G (n + 1) ^ 2)
    {x y : ℕ → ℤ} (hx : ∀ n, |(x n : ℝ) - G n| ≤ D n) (hy : ∀ n, |(y n : ℝ) - G n| ≤ D n)
    (m j : ℕ) :
    |(1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1))| ≤ 1 / (16 * G m ^ 2) * (1 / 16) ^ j := by
  rw [show j + (m + 1) = m + j + 1 by omega]
  have hGm := h0 m
  have hGn := h0 (m + j + 1)
  have hD0 : 0 ≤ D (m + j + 1) := (abs_nonneg _).trans (hx (m + j + 1))
  have hsq : (4 ^ j * G m) ^ 2 ≤ G (m + j) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (growth h1 m j) 2
  have hD : D (m + j + 1) * (4 ^ j * G m) ^ 2 ≤ D (m + j + 1) * G (m + j) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq hD0
  have h16 : (1 / 16 : ℝ) ^ j = 1 / (4 ^ j) ^ 2 := by
    rw [one_div, inv_pow, one_div, ← pow_mul, mul_comm, pow_mul]
    norm_num
  refine (abs_one_div_sub_le hGn (h2 _) (hx _) (hy _)).trans ?_
  rw [h16, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [h3 (m + j)]

/-- The differences after index `m` are absolutely summable. -/
theorem summable_abs_sub {G D : ℕ → ℝ} (h0 : ∀ n, 0 < G n) (h1 : ∀ n, 4 * G n ≤ G (n + 1))
    (h2 : ∀ n, 2 * D n ≤ G n) (h3 : ∀ n, 128 * D (n + 1) * G n ^ 2 ≤ G (n + 1) ^ 2)
    {x y : ℕ → ℤ} (hx : ∀ n, |(x n : ℝ) - G n| ≤ D n) (hy : ∀ n, |(y n : ℝ) - G n| ≤ D n)
    (m : ℕ) :
    Summable fun j ↦ |(1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1))| :=
  Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_sub_le_geometric h0 h1 h2 h3 hx hy m)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

/-- The differences after index `m` sum to at most $1/(15 G_m^2)$ in absolute value. -/
theorem tsum_abs_sub_le {G D : ℕ → ℝ} (h0 : ∀ n, 0 < G n) (h1 : ∀ n, 4 * G n ≤ G (n + 1))
    (h2 : ∀ n, 2 * D n ≤ G n) (h3 : ∀ n, 128 * D (n + 1) * G n ^ 2 ≤ G (n + 1) ^ 2)
    {x y : ℕ → ℤ} (hx : ∀ n, |(x n : ℝ) - G n| ≤ D n) (hy : ∀ n, |(y n : ℝ) - G n| ≤ D n)
    (m : ℕ) :
    ∑' j, |(1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1))| ≤ 1 / (15 * G m ^ 2) := by
  have hGm := h0 m
  have hgeo : HasSum (fun j : ℕ ↦ 1 / (16 * G m ^ 2) * (1 / 16 : ℝ) ^ j)
      (1 / (16 * G m ^ 2) * (1 - 1 / 16)⁻¹) :=
    (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine (hasSum_le (abs_sub_le_geometric h0 h1 h2 h3 hx hy m)
    (summable_abs_sub h0 h1 h2 h3 hx hy m).hasSum hgeo).trans (le_of_eq ?_)
  field_simp
  norm_num

/-- A version of Lemma 6.2 of [KoTa24]: two sequences in the windows with the same reciprocal sum
are equal. -/
theorem hasSum_injective {G D : ℕ → ℝ} (h0 : ∀ n, 0 < G n) (h1 : ∀ n, 4 * G n ≤ G (n + 1))
    (h2 : ∀ n, 2 * D n ≤ G n) (h3 : ∀ n, 128 * D (n + 1) * G n ^ 2 ≤ G (n + 1) ^ 2)
    {x y : ℕ → ℤ} (hx : ∀ n, |(x n : ℝ) - G n| ≤ D n) (hy : ∀ n, |(y n : ℝ) - G n| ≤ D n)
    {s : ℝ} (hxs : HasSum (fun n ↦ (1 : ℝ) / x n) s) (hys : HasSum (fun n ↦ (1 : ℝ) / y n) s) :
    x = y := by
  by_contra hne
  have hex : ∃ n, x n ≠ y n := Function.ne_iff.1 hne
  obtain ⟨m, hm, hlt⟩ : ∃ m, x m ≠ y m ∧ ∀ i < m, x i = y i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ not_not.1 (Nat.find_min hex hi)⟩
  have hd0 : HasSum (fun n ↦ (1 : ℝ) / x n - 1 / y n) 0 := by
    simpa using hxs.sub hys
  have hhead : ∑ i ∈ Finset.range (m + 1), ((1 : ℝ) / x i - 1 / y i) = 1 / x m - 1 / y m := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    intro i hi
    rw [hlt i (Finset.mem_range.1 hi), sub_self]
  have htail : HasSum (fun j ↦ (1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1)))
      (-(1 / x m - 1 / y m)) := by
    have h := (hasSum_nat_add_iff' (m + 1)).2 hd0
    rwa [hhead, zero_sub] at h
  have hGm := h0 m
  have hchain : 4 / (9 * G m ^ 2) ≤ 1 / (15 * G m ^ 2) :=
    calc 4 / (9 * G m ^ 2) ≤ |(1 : ℝ) / x m - 1 / y m| :=
        le_abs_one_div_sub hGm (h2 m) hm (hx m) (hy m)
      _ = |∑' j, ((1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1)))| := by
        rw [htail.tsum_eq, abs_neg]
      _ ≤ ∑' j, |(1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1))| :=
        norm_tsum_le_tsum_norm (f := fun j ↦ (1 : ℝ) / x (j + (m + 1)) - 1 / y (j + (m + 1)))
          (summable_abs_sub h0 h1 h2 h3 hx hy m)
      _ ≤ 1 / (15 * G m ^ 2) := tsum_abs_sub_le h0 h1 h2 h3 hx hy m
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hchain
  nlinarith [sq_pos_of_pos hGm]

/-! ## Growth of `F` and of the width -/

/-- For every `K`, eventually `0 < F n` and `K * F n ≤ F (n + 1)`. -/
theorem eventually_mul_le {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) (K : ℕ) :
    ∀ᶠ n in atTop, 0 < F n ∧ K * F n ≤ F (n + 1) := by
  filter_upwards [hF.eventually_ge_atTop ((K : ℝ) + 1)] with n hn
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hpos : 0 < F n := by
    by_contra h
    have h0 : F n = 0 := by omega
    have h1 : (K : ℝ) + 1 ≤ 0 := by simpa [h0] using hn
    linarith
  have hpos' : (0 : ℝ) < F n := by exact_mod_cast hpos
  rw [le_div_iff₀ hpos'] at hn
  have hmul : (K : ℝ) * F n ≤ F (n + 1) := by linarith
  exact ⟨hpos, by exact_mod_cast hmul⟩

/-- `F` tends to infinity. -/
theorem tendsto_atTop {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    atTop.Tendsto F atTop := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_mul_le hF 2)
  have key : ∀ k, k ≤ F (N + k) := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      obtain ⟨hpos, h2⟩ := hN (N + k) (Nat.le_add_right N k)
      have h : F (N + k) + 1 ≤ F (N + k + 1) := by omega
      exact (Nat.succ_le_succ ih).trans h
  refine tendsto_atTop_atTop.2 fun b ↦ ⟨N + b, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := key (b + k)
  rw [← Nat.add_assoc] at h
  omega

/-- The square of the width is at most `F n`. -/
theorem width_sq_le (F : ℕ → ℕ) (n : ℕ) : width F n ^ 2 ≤ F n :=
  (Nat.pow_le_pow_left (min_le_left _ _) 2).trans (Nat.sqrt_le' _)

/-- The width at `n + 1` is at most the ratio `F (n + 1) / F n`. -/
theorem width_succ_mul_le (F : ℕ → ℕ) (n : ℕ) : width F (n + 1) * F n ≤ F (n + 1) := by
  have h : width F (n + 1) ≤ F (n + 1) / F n := by
    unfold width
    rw [Nat.add_sub_cancel]
    exact min_le_right _ _
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)

/-- The width tends to infinity. -/
theorem tendsto_width {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    atTop.Tendsto (width F) atTop := by
  refine tendsto_atTop_atTop.2 fun K ↦ ?_
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 ((tendsto_atTop hF).eventually_ge_atTop (K ^ 2))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 (eventually_mul_le hF K)
  refine ⟨N1 + N2 + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hpos, hmul⟩ := hN2 k (by omega)
  unfold width
  rw [Nat.add_sub_cancel]
  exact le_min (Nat.le_sqrt'.2 (hN1 _ (by omega))) ((Nat.le_div_iff_mul_le hpos).2 hmul)

/-- The width is negligible compared with `F`. -/
theorem width_isLittleO {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    (fun n ↦ (width F n : ℝ)) =o[atTop] fun n ↦ (F n : ℝ) := by
  refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
  filter_upwards [(tendsto_width hF).eventually_ge_atTop ⌈1 / c⌉₊] with n hn
  have hw0 : (0 : ℝ) ≤ width F n := Nat.cast_nonneg _
  have hw : 1 / c ≤ (width F n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hsq : (width F n : ℝ) ^ 2 ≤ F n := by exact_mod_cast width_sq_le F n
  rw [div_le_iff₀ hc] at hw
  have h1 : 1 * (width F n : ℝ) ≤ width F n * c * width F n :=
    mul_le_mul_of_nonneg_right hw hw0
  have h2 : c * (width F n : ℝ) ^ 2 ≤ c * F n := mul_le_mul_of_nonneg_left hsq hc.le
  rw [Real.norm_natCast, Real.norm_natCast]
  linarith

/-- Every `C` has a threshold `M` from which `F` is good. -/
theorem exists_good {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) (C : ℕ) :
    ∃ M, Good F C M := by
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 (eventually_mul_le hF (256 * (C + 1)))
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 ((tendsto_atTop hF).eventually_ge_atTop (4 * C + 16))
  refine ⟨N1 + N2, fun n hn ↦ ?_⟩
  obtain ⟨hpos, hmul⟩ := hN1 n (by omega)
  have hbig : 4 * C + 16 ≤ F n := hN2 n (by omega)
  have h4 : 4 * F n ≤ F (n + 1) :=
    (Nat.mul_le_mul_right (F n) (by omega : 4 ≤ 256 * (C + 1))).trans hmul
  refine ⟨hpos, h4, ?_, ?_⟩
  · have hsq := width_sq_le F n
    have hw : 4 * width F n ≤ F n := by
      rcases Nat.lt_or_ge (width F n) 4 with h | h
      · omega
      · calc 4 * width F n ≤ width F n * width F n := Nat.mul_le_mul_right _ h
          _ = width F n ^ 2 := (sq _).symm
          _ ≤ F n := hsq
    omega
  · have hw := width_succ_mul_le F n
    have hfg : F n ≤ F (n + 1) := by omega
    calc 128 * (width F (n + 1) + C) * F n ^ 2
        = 128 * (width F (n + 1) * F n) * F n + 128 * C * (F n * F n) := by ring
      _ ≤ 128 * F (n + 1) * F n + 128 * C * (F n * F (n + 1)) := by gcongr
      _ ≤ 256 * (C + 1) * F n * F (n + 1) := by
        nlinarith [Nat.zero_le (C * F n * F (n + 1)), Nat.zero_le (F n * F (n + 1))]
      _ ≤ F (n + 1) * F (n + 1) := Nat.mul_le_mul_right _ hmul
      _ = F (n + 1) ^ 2 := (sq _).symm

/-! ## Uniqueness, scheduling and the construction -/

/-- Membership in `Rep`, unfolded. -/
theorem mem_rep_iff {F : ℕ → ℕ} {C M : ℕ} {r : ℚ} {x : ℕ → ℤ} :
    x ∈ Rep F C M r ↔ (∀ k ≥ M, |(x k : ℝ) - F k| ≤ width F k + C) ∧
      HasSum (fun k ↦ (1 : ℝ) / x (k + M)) r :=
  Iff.rfl

/-- Positivity of the shifted sequence `n ↦ F (n + M)`. -/
theorem Good.pos {F : ℕ → ℕ} {C M : ℕ} (hgood : Good F C M) (n : ℕ) :
    (0 : ℝ) < F (n + M) := by
  exact_mod_cast (hgood (n + M) (Nat.le_add_left M n)).1

/-- Growth by a factor `4` of the shifted sequence `n ↦ F (n + M)`. -/
theorem Good.four_mul_le {F : ℕ → ℕ} {C M : ℕ} (hgood : Good F C M) (n : ℕ) :
    4 * (F (n + M) : ℝ) ≤ F (n + 1 + M) := by
  rw [Nat.add_right_comm n 1 M]
  exact_mod_cast (hgood (n + M) (Nat.le_add_left M n)).2.1

/-- The shifted radius `width F (n + M) + C` is at most half of `F (n + M)`. -/
theorem Good.two_mul_le {F : ℕ → ℕ} {C M : ℕ} (hgood : Good F C M) (n : ℕ) :
    2 * ((width F (n + M) : ℝ) + C) ≤ F (n + M) := by
  exact_mod_cast (hgood (n + M) (Nat.le_add_left M n)).2.2.1

/-- The separation inequality for the shifted sequence and radius. -/
theorem Good.mul_sq_le {F : ℕ → ℕ} {C M : ℕ} (hgood : Good F C M) (n : ℕ) :
    128 * ((width F (n + 1 + M) : ℝ) + C) * (F (n + M) : ℝ) ^ 2 ≤ (F (n + 1 + M) : ℝ) ^ 2 := by
  rw [Nat.add_right_comm n 1 M]
  exact_mod_cast (hgood (n + M) (Nat.le_add_left M n)).2.2.2

/-- Two elements of `Rep F C M r` agree from index `M` on, if `F` is good from `M`. -/
theorem rep_unique {F : ℕ → ℕ} {C M : ℕ} (hgood : Good F C M) {r : ℚ} {x y : ℕ → ℤ}
    (hx : x ∈ Rep F C M r) (hy : y ∈ Rep F C M r) :
    ∀ k ≥ M, x k = y k := by
  intro k hk
  obtain ⟨hx1, hx2⟩ := mem_rep_iff.1 hx
  obtain ⟨hy1, hy2⟩ := mem_rep_iff.1 hy
  have key : (fun n ↦ x (n + M)) = fun n ↦ y (n + M) :=
    hasSum_injective (G := fun n ↦ (F (n + M) : ℝ)) (D := fun n ↦ (width F (n + M) : ℝ) + C)
      hgood.pos hgood.four_mul_le hgood.two_mul_le hgood.mul_sq_le
      (fun n ↦ hx1 (n + M) (Nat.le_add_left M n)) (fun n ↦ hy1 (n + M) (Nat.le_add_left M n))
      hx2 hy2
  have h := congrFun key (k - M)
  simp only [Nat.sub_add_cancel hk] at h
  exact h

/-- The schedule visits every triple at arbitrarily late stages. -/
theorem schedule_frequently (t : ℕ × ℕ × ℚ) (N : ℕ) : ∃ n ≥ N, schedule n = t := by
  obtain ⟨e, he⟩ := (Denumerable.eqv (ℕ × ℕ × ℚ)).symm.surjective t
  refine ⟨Nat.pair e N, Nat.right_le_pair _ _, ?_⟩
  rw [schedule, Nat.unpair_pair]
  exact he

/-- `seq F n` is `F n + width F n` if some element of `Rep` for the scheduled triple lies
within `C` of `F n` at index `n`. -/
theorem seq_eq_add {F : ℕ → ℕ} {n C M : ℕ} {r : ℚ} (h : schedule n = (C, M, r))
    (hex : ∃ x ∈ Rep F C M r, |(x n : ℝ) - F n| ≤ C) :
    seq F n = F n + width F n := by
  unfold seq
  rw [h]
  exact ite_eq_left hex

/-- `seq F n` is `F n` if no element of `Rep` for the scheduled triple lies within `C` of
`F n` at index `n`. -/
theorem seq_eq_self {F : ℕ → ℕ} {n C M : ℕ} {r : ℚ} (h : schedule n = (C, M, r))
    (hex : ¬∃ x ∈ Rep F C M r, |(x n : ℝ) - F n| ≤ C) :
    seq F n = F n := by
  unfold seq
  rw [h]
  exact ite_eq_right hex

/-- `seq F n` lies between `F n` and `F n + width F n`. -/
theorem seq_bounds (F : ℕ → ℕ) (n : ℕ) : F n ≤ seq F n ∧ seq F n ≤ F n + width F n := by
  unfold seq
  split_ifs <;> constructor <;> omega

/-- `seq F` is asymptotic to `F`. -/
theorem seq_isEquivalent {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    (fun n ↦ (seq F n : ℝ)) ~[atTop] fun n ↦ (F n : ℝ) := by
  refine Asymptotics.IsLittleO.isEquivalent
    (Asymptotics.IsBigO.trans_isLittleO ?_ (width_isLittleO hF))
  refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
  obtain ⟨h1, h2⟩ := seq_bounds F n
  have h1' : (F n : ℝ) ≤ seq F n := by exact_mod_cast h1
  have h2' : (seq F n : ℝ) ≤ F n + width F n := by exact_mod_cast h2
  rw [Pi.sub_apply, Real.norm_natCast, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  linarith

/-- A sequence with bounded range is bounded in absolute value by a natural number. -/
theorem exists_abs_le {b : ℕ → ℤ} (hu : BddAbove (Set.range b)) (hl : BddBelow (Set.range b)) :
    ∃ C : ℕ, ∀ n, |b n| ≤ C := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨L, hL⟩ := hl
  refine ⟨U.natAbs + L.natAbs, fun n ↦ ?_⟩
  have h1 : b n ≤ U := hU (Set.mem_range_self n)
  have h2 : L ≤ b n := hL (Set.mem_range_self n)
  rw [abs_le]
  constructor <;> omega

/-- If the reciprocal series of an integer sequence is summable with a rational sum, every
tail sums to a rational. -/
theorem exists_rat_hasSum_tail {x : ℕ → ℤ} (hs : Summable fun n ↦ (1 : ℝ) / x n) {q : ℚ}
    (hq : ∑' n, (1 : ℝ) / x n = q) (M : ℕ) :
    ∃ r : ℚ, HasSum (fun k ↦ (1 : ℝ) / x (k + M)) r := by
  refine ⟨q - ∑ i ∈ Finset.range M, (1 : ℚ) / x i, ?_⟩
  have hsplit : ∑ i ∈ Finset.range M, (1 : ℝ) / x i + ∑' k, (1 : ℝ) / x (k + M) = q := by
    rw [← hq]
    exact hs.sum_add_tsum_nat_add M
  have htail : Summable fun k ↦ (1 : ℝ) / x (k + M) :=
    (summable_nat_add_iff (f := fun n ↦ (1 : ℝ) / x n) M).2 hs
  have hval : ∑' k, (1 : ℝ) / x (k + M) =
      ((q - ∑ i ∈ Finset.range M, (1 : ℚ) / x i : ℚ) : ℝ) := by
    push_cast
    linarith
  rw [← hval]
  exact htail.hasSum

/-- The core step: no bounded perturbation of `seq F` lies in `Rep F C M r`. -/
theorem seq_add_not_mem_rep {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) {C M : ℕ} (hgood : Good F C M)
    {b : ℕ → ℤ} (hb : ∀ n, |b n| ≤ C) (r : ℚ) :
    (fun k ↦ (seq F k : ℤ) + b k) ∉ Rep F C M r := by
  intro hx
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((tendsto_width hF).eventually_ge_atTop (2 * C + 1))
  obtain ⟨n, hn, hsched⟩ := schedule_frequently (C, M, r) (M + N)
  have hw : (2 * C + 1 : ℝ) ≤ width F n := by exact_mod_cast hN n (by omega)
  obtain ⟨hb1, hb2⟩ := abs_le.1 (hb n)
  have hb1' : -(C : ℝ) ≤ b n := by exact_mod_cast hb1
  have hb2' : (b n : ℝ) ≤ C := by exact_mod_cast hb2
  by_cases hex : ∃ x ∈ Rep F C M r, |(x n : ℝ) - F n| ≤ C
  · have hseq : seq F n = F n + width F n := seq_eq_add hsched hex
    obtain ⟨x', hx', hx'n⟩ := hex
    have heq : x' n = (seq F n : ℤ) + b n := rep_unique hgood hx' hx n (by omega)
    rw [heq, hseq] at hx'n
    push_cast at hx'n
    have h := (abs_le.1 hx'n).2
    linarith
  · have hseq : seq F n = F n := seq_eq_self hsched hex
    refine hex ⟨_, hx, ?_⟩
    show |(((seq F n : ℤ) + b n : ℤ) : ℝ) - F n| ≤ C
    rw [hseq]
    push_cast
    rw [abs_le]
    constructor <;> linarith

/-- `seq F` is an irrationality sequence. -/
theorem seq_isIrrationalitySequence {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    IsIrrationalitySequence (seq F) := by
  intro b hu hl _ _
  obtain ⟨C, hC⟩ := exists_abs_le hu hl
  obtain ⟨M, hgood⟩ := exists_good hF C
  have hwin : ∀ k, |(((seq F k : ℤ) + b k : ℤ) : ℝ) - F k| ≤ width F k + C := by
    intro k
    obtain ⟨h1, h2⟩ := seq_bounds F k
    have h1' : (F k : ℝ) ≤ seq F k := by exact_mod_cast h1
    have h2' : (seq F k : ℝ) ≤ F k + width F k := by exact_mod_cast h2
    obtain ⟨h3, h4⟩ := abs_le.1 (hC k)
    have h3' : -(C : ℝ) ≤ b k := by exact_mod_cast h3
    have h4' : (b k : ℝ) ≤ C := by exact_mod_cast h4
    have h5 : (0 : ℝ) ≤ width F k := Nat.cast_nonneg _
    push_cast
    rw [abs_le]
    constructor <;> linarith
  have htail : Summable fun n ↦ (1 : ℝ) / (((seq F (n + M) : ℤ) + b (n + M) : ℤ) : ℝ) :=
    summable_of_window (G := fun n ↦ (F (n + M) : ℝ)) (D := fun n ↦ (width F (n + M) : ℝ) + C)
      (x := fun n ↦ (seq F (n + M) : ℤ) + b (n + M))
      hgood.pos hgood.four_mul_le hgood.two_mul_le fun n ↦ hwin (n + M)
  have hsum : Summable fun n ↦ (1 : ℝ) / (((seq F n : ℤ) + b n : ℤ) : ℝ) :=
    (summable_nat_add_iff (f := fun n ↦ (1 : ℝ) / (((seq F n : ℤ) + b n : ℤ) : ℝ)) M).1 htail
  rintro ⟨q, hq⟩
  have hq' : ∑' n, (1 : ℝ) / (((seq F n : ℤ) + b n : ℤ) : ℝ) = q := by
    simp only [Int.cast_add]
    exact hq.symm
  obtain ⟨r, hr⟩ := exists_rat_hasSum_tail hsum hq' M
  exact seq_add_not_mem_rep hF hgood hC r (mem_rep_iff.2 ⟨fun k _ ↦ hwin k, hr⟩)

end KoTaoPos

/--
On the other hand, Kovač and Tao [KoTa24] do prove that for any function $F$ with
$\lim_{n \to \infty} \frac{F(n + 1)}{F(n)} = \infty$ there exists such an irrationality sequence with $a_n \sim F(n)$.

[KoTa24] Kovač, V. and Tao T., On several irrationality problems for Ahmes series. arXiv:2406.17593 (2024).
-/
theorem erdos_264.variants.ko_tao_pos {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    ∃ a : ℕ → ℕ, IsIrrationalitySequence a ∧ (fun n ↦ (a n : ℝ)) ~[atTop] fun n ↦ (F n : ℝ) :=
  ⟨KoTaoPos.seq F, KoTaoPos.seq_isIrrationalitySequence hF, KoTaoPos.seq_isEquivalent hF⟩

end Erdos264
