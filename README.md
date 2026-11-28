# Erdos245Proof

A Lean 4 formalization of the weakened `limsup ≥ 2` variant of
[Erdős Problem 245](https://www.erdosproblems.com/245), packaged for the
[Palomar Registry](https://palomar-registry.org/).

## Theorem formalized

For any infinite set `A : Set ℕ` with zero asymptotic density
`Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) atTop (𝓝 0)`:

```lean
theorem Erdos245.erdos_245.variants.two (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0)) :
    2 ≤ atTop.limsup
      fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard
```

This matches the statement `Erdos245.erdos_245.variants.two` in
[`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/245.lean)
using Mathlib-only imports.

## Proof outline

The formalization takes an elementary shifted-Mann / Dyson $e$-transform
approach (`Erdos245Proof/Proof.lean`):

1. **Shift to `0 ∈ B` (`shifted_blocks`)**: Let $a_0 = \inf (A \cap [1, \infty))$
   and shift $B = \{x - a_0 \mid x \in A,\, x \ge 1\}$ into finite prefixes
   `Bf n = B ∩ [0, n]`.
2. **Finite Mann inequality (`mann_closed`, `mann_finite`)**: Prove
   $p(n + 1) \le q |(X + Y) \cap [0, n]|$ on finite sets $0 \in X, Y \subseteq [0, n]$
   whenever $p \le q$ and $p(m + 1) + q \le q(|X \cap [0, m]| + |Y \cap [0, m]|)$
   for all $m \le n$, by strong induction on $|Y \cap [1, n]|$ via Dyson's
   $e$-transform.
3. **Record minima along `g m`**: Define $g(m) = (2|B \cap [0, m]| - 1)/(m + 1) \in \mathbb{Q}$.
   Zero asymptotic density forces $\liminf_{m \to \infty} g(m) = 0$, producing
   arbitrarily large record minima $N$ where $p = 2|B \cap [0, N]| - 1$ and
   $q = N + 1$ satisfy the Mann density hypothesis, giving
   `|(A + A) ∩ [1, N + 2a₀]| / |A ∩ [1, N + 2a₀]| ≥ (2c(N) - 1) / (c(N) + a₀) → 2`
   and hence `limsup ≥ 2`.

## Repository map

- `Challenge.lean`: statement-only surface (`:= by sorry`) matching
  `Erdos245.erdos_245.variants.two` with minimal Mathlib imports.
- `Solution.lean`: links `Erdos245.erdos_245.variants.two` to
  `Erdos245Proof.erdos_245_variants_two_proof`.
- `Erdos245Proof.lean` and `Erdos245Proof/Proof.lean`: self-contained Lean 4 proof.
- `comparator.json`: `lake comparator` specification for
  `Erdos245.erdos_245.variants.two`.
- `formalization.yaml`: submission metadata (`v0.4` schema).
- `docbuild/`: nested `doc-gen4` project.

## Verification commands

```text
python3 scripts/check-lean-sources.py
lake exe cache get
lake build Challenge
lake --wfail build Erdos245Proof Solution
(cd docbuild && lake build Erdos245Proof:docs)
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Note: `./scripts/verify-comparator.sh` runs `lake comparator` inside `bwrap` and
requires Linux with bubblewrap. Palomar submissions are registered at
[https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
