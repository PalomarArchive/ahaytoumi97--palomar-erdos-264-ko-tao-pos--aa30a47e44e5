# Erdős Problem 264: irrationality sequences with $a_n \sim F(n)$ in Lean 4

This repository proves a theorem of Kovač and Tao in Lean 4: for every function $F$ with
$F(n+1)/F(n) \to \infty$ there is an irrationality sequence $a_n$ with $a_n \sim F(n)$. The
proof is complete: it has no `sorry`, no unproved assumption and no new axiom. It builds with
Lean v4.36.0 and Mathlib v4.36.0 without errors or warnings.

> **This is a formalization of a published theorem, not a new result.** The theorem is
> Theorem 2.7 of Kovač and Tao [KoTa24], for functions $F$ with natural number values. It does
> not answer the question of Erdős Problem 264. See [Status](#status).

## The theorem

A sequence of natural numbers $a_n$ is an *irrationality sequence* if $\sum_n 1/(a_n + b_n)$ is
irrational for every bounded sequence of integers $b_n$ with $b_n \neq 0$ and $a_n + b_n \neq 0$
for all $n$.

**Theorem** ([KoTa24], Theorem 2.7). Let $F : \mathbb{N} \to \mathbb{N}$ be a function with
$F(n+1)/F(n) \to \infty$. Then there is an irrationality sequence $a_n$ with
$a_n / F(n) \to 1$.

`Challenge.lean` states the definition and the theorem:

```lean
def IsIrrationalitySequence (a : ℕ → ℕ) : Prop := ∀ b : ℕ → ℤ,
  BddAbove (Set.range b) → BddBelow (Set.range b) →
  0 ∉ Set.range (fun n ↦ (a n : ℤ) + b n) → 0 ∉ Set.range b →
  Irrational (∑' n, (1 : ℝ) / ((a n : ℤ) + b n))

theorem erdos_264.variants.ko_tao_pos {F : ℕ → ℕ}
    (hF : atTop.Tendsto (fun n ↦ (F (n + 1) : ℝ) / F n) atTop) :
    ∃ a : ℕ → ℕ, IsIrrationalitySequence a ∧ (fun n ↦ (a n : ℝ)) ~[atTop] fun n ↦ (F n : ℝ)
```

Both are verbatim copies from `FormalConjectures/ErdosProblems/264.lean` in
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures) at
commit `79ee62f15b78fb47d33c4193315bdec9fa708bf0`. That file gives the theorem the category
`research solved` and no formal proof.

Notes:

- The function $F(n) = n!$ satisfies the hypothesis. So some irrationality sequence is
  asymptotic to $n!$.
- $F$ has natural number values. [KoTa24] allows positive real values.
- Sequences are indexed from $0$. [KoTa24] indexes them from $1$.
- The value of `∑'` is $0$ when the series does not converge unconditionally, and $0$ is
  rational. So an irrationality sequence makes every series $\sum_n 1/(a_n + b_n)$ of the
  definition converge.
- The definition does not require $a_n$ to be positive or increasing. [KoTa24] defines these
  sequences, there called *Type 3 irrationality sequences*, among the strictly increasing
  sequences of positive integers. The Lean theorem does not state that $a_n$ is positive or
  increasing. The sequence of the proof satisfies $F(n) \le a_n \le F(n) + \sqrt{F(n)}$.
- In Lean $x / 0 = 0$. So the hypothesis forces $F(n) > 0$ for all large $n$. It allows
  $F(n) = 0$ for finitely many $n$.
- `u ~[atTop] v` means $u_n - v_n = o(v_n)$. Since $F(n) > 0$ for all large $n$, the conclusion
  says that $a_n / F(n) \to 1$.

## Layout

The layout follows the [Palomar](https://palomar-registry.org/) registry: a Challenge with the
statement, a Solution that proves it, and a Comparator configuration.

| File | Content |
| --- | --- |
| `Challenge.lean` | The definition and the statement, with `sorry`. It imports only Mathlib. |
| `Solution.lean` | The same statement and its complete proof. |
| `Erdos264KoTaoPos/FCDefs.lean` | The definition of `Challenge.lean`, with the same imports. |
| `comparator.json` | The theorem to compare and the permitted axioms. |
| `formalization.yaml` | Metadata: authors, sources, AI use and review status. |
| `.github/workflows/palomar-preflight.yml` | Runs Palomar's submission checks on GitHub. It starts only by hand. |

## Status

Erdős Problem 264 ([erdosproblems.com/264](https://www.erdosproblems.com/264)) asks whether
$2^n$ and $n!$ are irrationality sequences. Kovač and Tao [KoTa24] proved that $2^n$ is not
one. More generally, no strictly increasing sequence of positive integers with
$\limsup a_{n+1}/a_n < \infty$ is one ([KoTa24], Corollary 2.6). As far as we know, the
question for $n!$ is open. formal-conjectures states it as `Erdos264.erdos_264.parts.ii`, with
the category `research open`.

The theorem of this repository goes in the other direction. Irrationality sequences exist for
every growth with $F(n+1)/F(n) \to \infty$, which is only a little faster than exponential
growth. In particular, the growth of $n!$ alone does not decide the question for $n!$.

The Palomar registry has entries for other statements of formal-conjectures about the same
definition:

- [PALOMAR-2026-12-04-000002](https://palomar-registry.org/entry?id=PALOMAR-2026-12-04-000002&version=1)
  (repository `ChironTheCentaur/formal-conjectures-proofs`) proves
  `Erdos264.erdos_264.variants.ko_tao_neg` and `Erdos264.erdos_264.parts.i`: a criterion of
  [KoTa24] for sequences that are not irrationality sequences, and the case $2^n$.
- [PALOMAR-2026-12-09-000003](https://palomar-registry.org/entry?id=PALOMAR-2026-12-09-000003&version=1)
  (repository `acikgozibrahim032-hub/erdos264-lean4-proof`) proves
  `Erdos264.erdos_264.variants.example`: $2^{2^n}$ is an irrationality sequence.

This repository uses no code from these projects. We searched the Palomar registry and GitHub
code search on 2026-12-12 and found no earlier formal proof of
`Erdos264.erdos_264.variants.ko_tao_pos`.

## Proof architecture

The proof is a deterministic version of the proof in Section 6 of [KoTa24]. All names below are
in the namespace `Erdos264.KoTaoPos` of `Solution.lean`. Write $a_n$ for `seq F n`.

**Setup.** Let $c_n = \min(\lfloor\sqrt{F(n)}\rfloor, \lfloor F(n)/F(n-1)\rfloor)$ (`width`).
This is the choice of [KoTa24]. For $n = 0$, Lean reads $F(n-1)$ as $F(0)$. For every natural
number $K$, the hypothesis gives $F(n) > 0$ and $K F(n) \le F(n+1)$ for all large $n$
(`eventually_mul_le`). So $F(n) \to \infty$ (`tendsto_atTop`) and $c_n \to \infty$
(`tendsto_width`). Since $c_n^2 \le F(n)$, also $c_n = o(F(n))$ (`width_isLittleO`).

For natural numbers $C$ and $M$, the function $F$ is *good from $M$* (`Good F C M`) if these
four conditions hold for all $n \ge M$:

- $F(n) > 0$;
- $4 F(n) \le F(n+1)$;
- $2 (c_n + C) \le F(n)$;
- $128 (c_{n+1} + C) F(n)^2 \le F(n+1)^2$.

For every $C$, the function $F$ is good from some $M$ (`exists_good`). The last condition
holds because $c_{n+1} F(n) \le F(n+1)$ and because $256 (C + 1) F(n) \le F(n+1)$ for all
large $n$.

**Step 1: separation (`hasSum_injective`).** Let $G_n > 0$ and $D_n$ be real numbers with
$4 G_n \le G_{n+1}$, $2 D_n \le G_n$ and $128 D_{n+1} G_n^2 \le G_{n+1}^2$ for all $n$. Let $x$
and $y$ be integer sequences with $|x_n - G_n| \le D_n$ and $|y_n - G_n| \le D_n$ for all $n$.
If the series $\sum_n 1/x_n$ and $\sum_n 1/y_n$ have the same sum, then $x = y$.

Suppose that $x \ne y$, and let $m$ be the first index with $x_m \ne y_m$. Both $x_m$ and $y_m$
lie in $[G_m/2, 3G_m/2]$, and they differ by at least $1$. So
$|1/x_m - 1/y_m| \ge 4/(9 G_m^2)$ (`le_abs_one_div_sub`). For $k > m$,
$|1/x_k - 1/y_k| \le 8 D_k / G_k^2$ (`abs_one_div_sub_le`), and this is at most
$1/(16 G_{k-1}^2)$ by the third condition. Since $G_{m+j} \ge 4^j G_m$ (`growth`), the
difference at index $m + j + 1$ is at most $16^{-j} / (16 G_m^2)$ in absolute value
(`abs_sub_le_geometric`). So the absolute values of the differences after index $m$ sum to at
most $1/(15 G_m^2)$ (`tsum_abs_sub_le`). The two series have the same sum and the same terms
before index $m$. So $1/x_m - 1/y_m$ is minus the sum of the differences after index $m$. This
gives $4/(9 G_m^2) \le 1/(15 G_m^2)$, which is false.

This is the argument of Lemma 6.2 of [KoTa24], with other windows and constants.

**Step 2: uniqueness (`rep_unique`).** For natural numbers $C$ and $M$ and a rational number
$r$, let `Rep F C M r` be the set of integer sequences $x$ with $|x_k - F(k)| \le c_k + C$ for
all $k \ge M$ and with $\sum_{k \ge M} 1/x_k = r$. If $F$ is good from $M$, two elements of
`Rep F C M r` agree at every index $k \ge M$. This is Step 1 for $G_n = F(n + M)$ and
$D_n = c_{n+M} + C$.

**Step 3: the sequence (`seq`).** The function `schedule` maps each stage $n$ to a triple
$(C, M, r)$ of two natural numbers and a rational number. Every triple is the value of
`schedule` at arbitrarily large stages (`schedule_frequently`). Let $(C, M, r)$ be the triple
of stage $n$. Then $a_n = F(n) + c_n$ if some $x$ in `Rep F C M r` has $|x_n - F(n)| \le C$,
and $a_n = F(n)$ otherwise. So $F(n) \le a_n \le F(n) + c_n$ (`seq_bounds`). Since
$c_n = o(F(n))$, this gives $a_n \sim F(n)$ (`seq_isEquivalent`).

**Step 4: the core step (`seq_add_not_mem_rep`).** Let $F$ be good from $M$, and let $b$ be an
integer sequence with $|b_n| \le C$ for all $n$. Then $a + b$ is not in `Rep F C M r`, for
every rational number $r$.

Suppose that $a + b$ is in `Rep F C M r`. Choose a stage $n \ge M$ with the triple $(C, M, r)$
and with $c_n \ge 2C + 1$. There are two cases.

- Some $x$ in `Rep F C M r` has $|x_n - F(n)| \le C$. Then $a_n = F(n) + c_n$. By Step 2,
  $x_n = a_n + b_n$. So $c_n + b_n \le C$. But $c_n + b_n \ge (2C + 1) - C = C + 1$.
- No $x$ in `Rep F C M r` has $|x_n - F(n)| \le C$. Then $a_n = F(n)$. But $x = a + b$ is in
  `Rep F C M r` and $|x_n - F(n)| = |b_n| \le C$.

Both cases are impossible.

**Step 5: conclusion (`seq_isIrrationalitySequence`).** Let $b$ be a bounded integer sequence.
Choose a natural number $C$ with $|b_n| \le C$ for all $n$ (`exists_abs_le`), and choose $M$
such that $F$ is good from $M$. Then $|a_k + b_k - F(k)| \le c_k + C$ for all $k$. The series
$\sum_n 1/(a_n + b_n)$ converges, because $0 < 1/(a_n + b_n) \le 2/F(n)$ for $n \ge M$ and
$F(M + j) \ge 4^j F(M)$ (`summable_of_window`). If its sum were rational, the tail
$\sum_{k \ge M} 1/(a_k + b_k)$ would have a rational sum $r$ (`exists_rat_hasSum_tail`). Then
$a + b$ would be in `Rep F C M r`. This contradicts Step 4.

The proof does not use the conditions $b_n \neq 0$ and $a_n + b_n \neq 0$.

### Differences from the proof of [KoTa24]

| | [KoTa24], Section 6 | This repository |
| --- | --- | --- |
| Choice of $a_n$ | Random for large $n$: uniform in $\lfloor F(n) \rfloor + \{1, \dots, c_n\}$, independent for different $n$ | $F(n)$ or $F(n) + c_n$, by the rule of Step 3 |
| Bad perturbations | For each bound $C$ and rational $q$, the bad event has probability $0$ | Each triple $(C, M, r)$ is excluded at one late stage |
| Separation lemma | Lemma 6.2: windows $-c_n < d_n \le 2c_n$ around $\lfloor F(n) \rfloor$, telescoping bound | `hasSum_injective`: windows of radius $c_n + C$ around $F(n)$, geometric bound |
| Measure theory | Product measure on sequences | None |

[KoTa24] proves more than Theorem 2.7: almost every sequence of its random model is an
irrationality sequence (Proposition 6.1). This repository proves only Theorem 2.7.

### Map of `Solution.lean`

| Part | Declarations |
| --- | --- |
| Definitions | `width`, `Good`, `Rep`, `schedule`, `seq` |
| Separation of reciprocal sums | `growth`, `window_bounds`, `le_abs_one_div_sub`, `abs_one_div_sub_le`, `summable_of_window`, `abs_sub_le_geometric`, `summable_abs_sub`, `tsum_abs_sub_le`, `hasSum_injective` |
| Growth of `F` and of the width | `eventually_mul_le`, `tendsto_atTop`, `width_sq_le`, `width_succ_mul_le`, `tendsto_width`, `width_isLittleO`, `exists_good` |
| Uniqueness, scheduling and the construction | `mem_rep_iff`, `Good.pos`, `Good.four_mul_le`, `Good.two_mul_le`, `Good.mul_sq_le`, `rep_unique`, `schedule_frequently`, `seq_eq_add`, `seq_eq_self`, `seq_bounds`, `seq_isEquivalent`, `exists_abs_le`, `exists_rat_hasSum_tail`, `seq_add_not_mem_rep`, `seq_isIrrationalitySequence` |

The theorem `Erdos264.erdos_264.variants.ko_tao_pos` at the end of the file takes the sequence
`seq F` and combines `seq_isIrrationalitySequence` and `seq_isEquivalent`.

## Verify the proof locally

You need [elan](https://github.com/leanprover/elan). It installs the toolchain named in
`lean-toolchain`. Run these commands from the repository root.

```bash
lake exe cache get   # download the Mathlib build files
lake build           # build the Challenge, the definition file and the Solution
```

`lake build` ends with `Build completed successfully` and prints no warning. The `sorry` in
`Challenge.lean` is the intended statement hole. `lakefile.toml` turns off its warning in that
library only.

**Axioms.** List the axioms of the theorem:

```bash
printf 'import Solution\n#print axioms Erdos264.erdos_264.variants.ko_tao_pos\n' > /tmp/Axioms264.lean
lake env lean /tmp/Axioms264.lean
```

The expected output is:

```text
'Erdos264.erdos_264.variants.ko_tao_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```

These are the standard axioms of Lean and Mathlib. A proof that used `sorry` would also list
`sorryAx`. With `import Challenge` in place of `import Solution`, the output lists `sorryAx`,
because the Challenge has the statement hole.

**Comparator.** Check that `Solution.lean` proves the statement of `Challenge.lean`, with the
same definition and only the permitted axioms of `comparator.json`:

```bash
lake comparator                            # Linux, in a bubblewrap sandbox
lake comparator --inadvisably-no-sandbox   # macOS, which has no bubblewrap
```

The expected last line is `Your solution is okay!`.

**Independent kernels.** Export the theorem with its dependencies. Then replay the export with
con-ron, Lean's `leanchecker` and NanoDa, which ship with the Lean toolchain.

```bash
lake env leanexport Solution -- Erdos264.erdos_264.variants.ko_tao_pos > /tmp/solution264.ndjson
lake env con-ron --jobs=2 --verified /tmp/solution264.ndjson
lake env leanchecker --from-export /tmp/solution264.ndjson
printf '{"use_stdin":false,"export_file_path":"/tmp/solution264.ndjson","permitted_axioms":["propext","Quot.sound","Classical.choice"],"unpermitted_axiom_hard_error":false,"num_threads":4,"nat_extension":true,"string_extension":true}\n' > /tmp/nanoda264.json
lake env nanoda_bin /tmp/nanoda264.json
```

Each command exits with code 0. con-ron prints `accepted ... declarations (--verified)`.
`leanchecker` prints `Lean default kernel accepts the solution`. NanoDa prints nothing.

## Soundness checks

On 2026-12-12, with Lean v4.36.0, the repository passed these checks. They repeat the mechanical
checks of Palomar's submission pipeline, without its sandbox.

- `lake --wfail build` reports no error and no warning.
- `#print axioms` gives `[propext, Classical.choice, Quot.sound]` for the theorem.
- The elaborated statement of the theorem and the elaborated definition are the same in
  `Challenge` and in `Solution`. We compared their output with `pp.all`.
- The 73 constants of `Solution.lean` and `FCDefs.lean`, auxiliary ones included, contain no
  `axiom`, `opaque`, `unsafe` or `partial` declaration. Their dependency closure of 15,725
  constants reaches only the three axioms above.
- `lake comparator` accepts the solution.
- con-ron accepts the 15,000 declarations of the Solution export in `--verified` mode. NanoDa
  and `leanchecker --from-export` accept it too.
- `leanchecker` replays every module of the repository from its `.olean` file, one module per
  call.
- Palomar's source requirements hold. Every `.lean` file begins with `module` and has at most
  10,000 lines. `Challenge.lean` has 97 lines and imports only Mathlib.
- `Solution.lean` and `FCDefs.lean` contain no `sorry`, `admit`, `axiom`, `opaque`, `unsafe`,
  `set_option`, `native_decide`, `implemented_by`, `extern`, meta code, notation or instance.
  Their only attribute is `@[expose]` on the public section.
- A script checked that the definition and the theorem in `Challenge.lean`, with their
  docstrings, are verbatim copies from formal-conjectures, and that `FCDefs.lean` and
  `Solution.lean` repeat them without change.

## Provenance and AI use

Adam Haytoumi directed the work. AI agents in Claude Code did the mathematical work and the
Lean work. Claude Opus 5.5 (Anthropic) read the paper, designed the deterministic proof and
wrote the statements of the Lean lemmas. Claude Fable 5.2 (Anthropic) proved the lemmas in
Lean, ported the proof from Lean v4.33.1 to v4.36.0 and prepared this repository. The Lean
kernel and the checkers above verified the proof. No human has independently reviewed the
mathematics. `formalization.yaml` records the same information.

## References

[KoTa24] V. Kovač and T. Tao, *On several irrationality problems for Ahmes series*, Acta
Mathematica Hungarica 175 (2025), 572–608,
[doi:10.1007/s10474-025-01528-0](https://doi.org/10.1007/s10474-025-01528-0),
[arXiv:2406.17593](https://arxiv.org/abs/2406.17593). The numbers of theorems and lemmas follow
arXiv version 4.

## License

Apache License 2.0, see [`LICENSE`](LICENSE). The definition and the theorem statement in
`Challenge.lean`, `Solution.lean` and `Erdos264KoTaoPos/FCDefs.lean` come from
formal-conjectures, Copyright 2025 The Formal Conjectures Authors, also under the Apache
License 2.0.
