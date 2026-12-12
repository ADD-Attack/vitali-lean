# Vitali's non-measurable set in Lean 4

A self-contained formalization of Vitali's theorem (1905): there is a subset
of ℝ that is not Lebesgue measurable. Mathlib (checked v4.35.0 and master,
2026-11-02) has the Vitali covering theorem but no Vitali set.

## What is proved

`vitaliSet` is one representative in `[0,1]` from each coset of `ℚ` in `ℝ`
(choice on the quotient `ℝ ⧸ Q`, where `Q` is the range of the rational cast
as an additive subgroup). The main theorem is the strong form:

```lean
theorem not_nullMeasurableSet_vitaliSet : ¬ NullMeasurableSet vitaliSet volume
```

The distinction matters: in Mathlib, `MeasurableSpace ℝ` is the Borel
σ-algebra, so `∃ s : Set ℝ, ¬ MeasurableSet s` alone is provable by
cardinality and says nothing about Lebesgue measurability. The module proves
the completion statement (null-measurability w.r.t. `volume`) and derives the
Borel corollary `exists_not_measurableSet` from it.

Proof route: the translates `vitaliSet - 1/(n+1)` are pairwise disjoint,
cover `[0,1]`, and lie in `[-1,1]` — so no value for `volume vitaliSet` is
consistent with countable additivity.

`#print axioms` on both theorems: `[propext, Classical.choice, Quot.sound]`.

## Build

Against Lean / Mathlib **v4.35.0**, with `git`, `curl` and `python3` on Linux
or macOS (skip the first two lines if you already have
[elan](https://github.com/leanprover/elan), the Lean toolchain manager):

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y
. "$HOME/.elan/env"
git clone https://github.com/ADD-Attack/vitali-lean
cd vitali-lean
lake +leanprover/lean4:v4.35.0 init Vitali math-lax
lake exe cache get
lake build
python3 vitali_check.py
```

The repository ships no Lake project files, so `lake init` creates them around
the existing `Vitali.lean`, pinned to v4.35.0 (plus a sample CI workflow you
can ignore), and downloads Mathlib's prebuilt cache (`.lake` grows to about
7 GiB). `lake exe cache get` fetches whatever an interrupted download left out,
so `lake build` compiles only `Vitali.lean`. After an expected warning about
the module system, it prints the `#print axioms` results:

```text
info: Vitali.lean:135:0: 'LeanLab.Vitali.exists_not_measurableSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Vitali.lean:136:0: 'LeanLab.Vitali.not_nullMeasurableSet_vitaliSet' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (9048 jobs).
```

`vitali_check.py` is a small Python cross-check of the covering/sandwich
arithmetic the proof rests on; its last line is `ALL OK`.

`Vitali.lean` imports only `Mathlib` and declares namespace `LeanLab.Vitali`,
so you can also drop it into any Lake project pinned to Mathlib v4.35.0, e.g.
as `LeanLab/Vitali.lean` with the root importing it.

## Credit

Independent re-formalization, not a first: Ching-Tsun Chou proved the same
strong form in [my_lean](https://github.com/ctchou/my_lean/blob/main/MyLean/NonMeasurable.lean)
and filed it to Mathlib as
[PR #20722](https://github.com/leanprover-community/mathlib4/pull/20722)
(Jan 2025, an unmerged draft at the time of writing).

## Provenance

Produced by an AI research agent working from a written brief; independently
rebuilt and axiom-checked before posting.

## License

Apache-2.0 (see `LICENSE`), the same license as Mathlib.
