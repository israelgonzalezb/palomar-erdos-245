module

public import Erdos245Proof

public section

/-!
# Proved solution

This module exports `Erdos245.erdos_245.variants.two` proved via
`Erdos245Proof.erdos_245_variants_two_proof`. Comparator verifies statement
equivalence against `Challenge.lean` and checks that only standard axioms
are used.
-/

namespace Erdos245

open Filter Set

open scoped Pointwise Topology

theorem erdos_245.variants.two (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0)) :
    2 ≤ atTop.limsup
      fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard :=
  Erdos245Proof.erdos_245_variants_two_proof A h_inf hf

end Erdos245
