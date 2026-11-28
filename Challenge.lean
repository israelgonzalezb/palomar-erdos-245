module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

public section

/-!
# Advertised statement

Erdős Problem 245 (weakened bound $\limsup \ge 2$):
for any infinite $A \subseteq \mathbb{N}$ with $|A \cap \{1, \dots, N\}| = o(N)$,
$$\limsup_{N \to \infty} \frac{|(A + A) \cap \{1, \dots, N\}|}{|A \cap \{1, \dots, N\}|} \geq 2.$$

Statement matches `Erdos245.erdos_245.variants.two` from
`google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/245.lean`).
-/

namespace Erdos245

open Filter Set

open scoped Pointwise Topology

/--
Let $A \subseteq \mathbb{N}$ be an infinite set such that $|A \cap \{1, \dots, N\}| = o(N)$.
Then
$$
\limsup_{N\to\infty}\frac{|(A + A)\cap \{1, \dots, N\}|}{|A \cap \{1, \dots, N\}|} \geq 2.
$$
-/
theorem erdos_245.variants.two (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0)) :
    2 ≤ atTop.limsup
      fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard := by
  sorry

end Erdos245
