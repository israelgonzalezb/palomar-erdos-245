module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.EReal.Inv
public import Mathlib.Data.Set.Card
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

public section

/-!
# Proof of Erdős Problem 245 ($\limsup \ge 2$ bound)

Given an infinite set $A \subseteq \mathbb{N}$ of zero asymptotic density, this
module proves the $\limsup_{N \to \infty} |(A + A) \cap \{1, \dots, N\}| /
|A \cap \{1, \dots, N\}| \ge 2$ bound by shifting $A$ by its least positive
element and applying Dyson's $e$-transform (Mann's finite addition inequality)
along record-minimum quotients $(2 |B \cap [0, N]| - 1) / (N + 1)$.
-/

namespace Erdos245Proof

open Filter Set

open scoped Pointwise Topology

/-- Additive-closure base case for the finite Mann inequality on `[0, n]`. -/
private lemma mann_closed (X Y : Finset ℕ) (n p q : ℕ) (_h0X : 0 ∈ X) (_h0Y : 0 ∈ Y)
    (_hpq : p ≤ q) (hadd : ∀ a ∈ X, ∀ b ∈ Y, a + b ≤ n → a + b ∈ X)
    (hdense : ∀ m ≤ n, p * (m + 1) + q ≤
      q * ((X ∩ Finset.Icc 0 m).card + (Y ∩ Finset.Icc 0 m).card)) :
    p * (n + 1) ≤ q * (X ∩ Finset.Icc 0 n).card := by
  classical
  by_cases hY1 : (Y ∩ Finset.Icc 1 n).Nonempty
  · let b₁ : ℕ := (Y ∩ Finset.Icc 1 n).min' hY1
    have hb₁_mem : b₁ ∈ Y ∩ Finset.Icc 1 n := Finset.min'_mem _ hY1
    have hb₁Y : b₁ ∈ Y := (Finset.mem_inter.mp hb₁_mem).1
    have hb₁_pos : 1 ≤ b₁ := (Finset.mem_Icc.mp (Finset.mem_inter.mp hb₁_mem).2).1
    have hb₁_le : b₁ ≤ n := (Finset.mem_Icc.mp (Finset.mem_inter.mp hb₁_mem).2).2
    have hY_pref : ∀ m < b₁, (Y ∩ Finset.Icc 0 m).card ≤ 1 := by
      intro m hm
      have hsub : Y ∩ Finset.Icc 0 m ⊆ {0} := by
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyY, hym⟩
        rcases Finset.mem_Icc.mp hym with ⟨_, hym2⟩
        simp only [Finset.mem_singleton]
        by_contra hy0
        have hy1 : 1 ≤ y := Nat.pos_of_ne_zero hy0
        have hle : b₁ ≤ y := Finset.min'_le _ y
          (Finset.mem_inter.mpr ⟨hyY, Finset.mem_Icc.mpr ⟨hy1, by omega⟩⟩)
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
    have hb₁_base : p * b₁ ≤ q * (X ∩ Finset.Icc 0 (b₁ - 1)).card := by
      have hd := hdense (b₁ - 1) (by omega)
      have h1 : (Y ∩ Finset.Icc 0 (b₁ - 1)).card ≤ 1 := hY_pref (b₁ - 1) (by omega)
      have hm1 : b₁ - 1 + 1 = b₁ := by omega
      rw [hm1] at hd
      nlinarith
    have hshift : ∀ j x : ℕ, x ∈ X → j * b₁ + x ≤ n → j * b₁ + x ∈ X := by
      intro j
      induction j with
      | zero => intro x hx _; simpa using hx
      | succ j ih =>
        intro x hx hle
        have hprev : j * b₁ + x ∈ X := ih x hx (by nlinarith)
        have hstep : (j * b₁ + x) + b₁ ∈ X := hadd _ hprev b₁ hb₁Y (by nlinarith)
        simpa [Nat.succ_mul, add_assoc, add_comm, add_left_comm] using hstep
    let k : ℕ := n / b₁
    let r : ℕ := n % b₁
    have hkr : k * b₁ + r = n := by
      rw [mul_comm]; exact Nat.div_add_mod n b₁
    have hr_lt : r < b₁ := Nat.mod_lt n (by omega)
    have hrem : p * (r + 1) ≤ q * (X ∩ Finset.Icc 0 r).card := by
      have hd := hdense r (by omega)
      have h1 : (Y ∩ Finset.Icc 0 r).card ≤ 1 := hY_pref r hr_lt
      nlinarith
    let fblk : ℕ → Finset ℕ := fun j ↦ (X ∩ Finset.Icc 0 (b₁ - 1)).image (fun x ↦ j * b₁ + x)
    let ftop : Finset ℕ := (X ∩ Finset.Icc 0 r).image (fun x ↦ k * b₁ + x)
    have hdisj_blk : (Finset.range k : Set ℕ).PairwiseDisjoint fblk := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hzi hzj
      rcases Finset.mem_image.mp hzi with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hzj with ⟨y, hy, heq⟩
      have hxlt : x < b₁ := by
        have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).2; omega
      have hylt : y < b₁ := by
        have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hy).2).2; omega
      have : (i * b₁ + x) / b₁ = (j * b₁ + y) / b₁ := congrArg (· / b₁) heq.symm
      rw [mul_comm i b₁, mul_comm j b₁, Nat.mul_add_div (by omega), Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt hxlt, Nat.div_eq_of_lt hylt] at this
      exact hij (by omega)
    have hdisj_top : Disjoint ((Finset.range k).biUnion fblk) ftop := by
      rw [Finset.disjoint_left]
      intro z hzb hzt
      rcases Finset.mem_biUnion.mp hzb with ⟨i, hi, hzi⟩
      rcases Finset.mem_image.mp hzi with ⟨x, hx, rfl⟩
      rcases Finset.mem_image.mp hzt with ⟨y, _, heq⟩
      have hik : i < k := Finset.mem_range.mp hi
      have hxlt : x < b₁ := by
        have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hx).2).2; omega
      nlinarith
    have hsub_all : ((Finset.range k).biUnion fblk) ∪ ftop ⊆ X ∩ Finset.Icc 0 n := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzb | hzt
      · rcases Finset.mem_biUnion.mp hzb with ⟨j, hj, hzj⟩
        rcases Finset.mem_image.mp hzj with ⟨x, hx, rfl⟩
        have hjk : j < k := Finset.mem_range.mp hj
        rcases Finset.mem_inter.mp hx with ⟨hxX, hxI⟩
        have hxle : x ≤ b₁ - 1 := (Finset.mem_Icc.mp hxI).2
        have hj1 : (j + 1) * b₁ ≤ k * b₁ := Nat.mul_le_mul_right b₁ hjk
        rw [add_mul, one_mul] at hj1
        have hle : j * b₁ + x ≤ n := by omega
        exact Finset.mem_inter.mpr ⟨hshift j x hxX hle, Finset.mem_Icc.mpr ⟨by omega, hle⟩⟩
      · rcases Finset.mem_image.mp hzt with ⟨x, hx, rfl⟩
        rcases Finset.mem_inter.mp hx with ⟨hxX, hxI⟩
        have hxle : x ≤ r := (Finset.mem_Icc.mp hxI).2
        have hle : k * b₁ + x ≤ n := by omega
        exact Finset.mem_inter.mpr ⟨hshift k x hxX hle, Finset.mem_Icc.mpr ⟨by omega, hle⟩⟩
    have hcard_blk : ∀ j ∈ Finset.range k, (fblk j).card = (X ∩ Finset.Icc 0 (b₁ - 1)).card :=
      fun j _ ↦ Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
    have hcard_top : ftop.card = (X ∩ Finset.Icc 0 r).card :=
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
    have hcard_union : k * (X ∩ Finset.Icc 0 (b₁ - 1)).card + (X ∩ Finset.Icc 0 r).card ≤
        (X ∩ Finset.Icc 0 n).card := by
      calc
        k * (X ∩ Finset.Icc 0 (b₁ - 1)).card + (X ∩ Finset.Icc 0 r).card
            = ((Finset.range k).biUnion fblk).card + ftop.card := by
              rw [Finset.card_biUnion hdisj_blk, Finset.sum_congr rfl hcard_blk,
                Finset.sum_const, Finset.card_range, smul_eq_mul, hcard_top]
        _ = (((Finset.range k).biUnion fblk) ∪ ftop).card :=
              (Finset.card_union_of_disjoint hdisj_top).symm
        _ ≤ (X ∩ Finset.Icc 0 n).card := Finset.card_le_card hsub_all
    calc
      p * (n + 1) = k * (p * b₁) + p * (r + 1) := by
        have : n + 1 = k * b₁ + (r + 1) := by omega
        rw [this, mul_add]; ring
      _ ≤ k * (q * (X ∩ Finset.Icc 0 (b₁ - 1)).card) + q * (X ∩ Finset.Icc 0 r).card := by
        gcongr
      _ = q * (k * (X ∩ Finset.Icc 0 (b₁ - 1)).card + (X ∩ Finset.Icc 0 r).card) := by ring
      _ ≤ q * (X ∩ Finset.Icc 0 n).card := by gcongr
  · have hY_empty : Y ∩ Finset.Icc 1 n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hY1
    have hY_le : (Y ∩ Finset.Icc 0 n).card ≤ 1 := by
      have hsub : Y ∩ Finset.Icc 0 n ⊆ {0} := by
        intro y hy
        rcases Finset.mem_inter.mp hy with ⟨hyY, hyn⟩
        rcases Finset.mem_Icc.mp hyn with ⟨_, hyn2⟩
        simp only [Finset.mem_singleton]
        by_contra hy0
        have hmem : y ∈ Y ∩ Finset.Icc 1 n :=
          Finset.mem_inter.mpr ⟨hyY, Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hy0, hyn2⟩⟩
        rw [hY_empty] at hmem
        simp at hmem
      exact (Finset.card_le_card hsub).trans (by simp)
    have hd := hdense n le_rfl
    nlinarith

/-- Finite Mann sumset inequality on `[0, n]` via Dyson's $e$-transform. -/
private lemma mann_finite :
    ∀ (k n p q : ℕ) (X Y : Finset ℕ),
      (Y ∩ Finset.Icc 1 n).card = k →
      X ⊆ Finset.Icc 0 n → Y ⊆ Finset.Icc 0 n →
      0 ∈ X → 0 ∈ Y → p ≤ q →
      (∀ m ≤ n, p * (m + 1) + q ≤
        q * ((X ∩ Finset.Icc 0 m).card + (Y ∩ Finset.Icc 0 m).card)) →
      p * (n + 1) ≤ q * ((X + Y) ∩ Finset.Icc 0 n).card := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n p q X Y hk hXn hYn h0X h0Y hpq hdense
    by_cases hclosed_xy : ∀ a ∈ X, ∀ b ∈ Y, a + b ≤ n → a + b ∈ X
    · have h1 : p * (n + 1) ≤ q * (X ∩ Finset.Icc 0 n).card :=
        mann_closed X Y n p q h0X h0Y hpq hclosed_xy hdense
      have hsub : X ∩ Finset.Icc 0 n ⊆ (X + Y) ∩ Finset.Icc 0 n := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzX, hzI⟩
        exact Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨z, hzX, 0, h0Y, add_zero z⟩, hzI⟩
      exact h1.trans (Nat.mul_le_mul_left q (Finset.card_le_card hsub))
    · push Not at hclosed_xy
      let S : Finset ℕ := X.filter (fun a ↦ ∃ b ∈ Y, a + b ≤ n ∧ a + b ∉ X)
      have hSne : S.Nonempty := by
        rcases hclosed_xy with ⟨a, haX, b, hbY, hle, hnot⟩
        exact ⟨a, Finset.mem_filter.mpr ⟨haX, b, hbY, hle, hnot⟩⟩
      let e : ℕ := S.min' hSne
      have he_mem : e ∈ S := Finset.min'_mem S hSne
      have heX : e ∈ X := (Finset.mem_filter.mp he_mem).1
      have he_ex : ∃ b ∈ Y, e + b ≤ n ∧ e + b ∉ X := (Finset.mem_filter.mp he_mem).2
      let X' : Finset ℕ := (X ∪ Y.image (· + e)) ∩ Finset.Icc 0 n
      let Y' : Finset ℕ := Y.filter (fun b ↦ b + e ∈ X)
      have hX'n : X' ⊆ Finset.Icc 0 n := Finset.inter_subset_right
      have hY'n : Y' ⊆ Finset.Icc 0 n := fun y hy ↦ hYn (Finset.mem_filter.mp hy).1
      have hXX' : X ⊆ X' := fun x hx ↦
        Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hx, hXn hx⟩
      have h0X' : 0 ∈ X' := hXX' h0X
      have h0Y' : 0 ∈ Y' := Finset.mem_filter.mpr ⟨h0Y, by simpa using heX⟩
      have hsum_sub : (X' + Y') ∩ Finset.Icc 0 n ⊆ (X + Y) ∩ Finset.Icc 0 n := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzsum, hzI⟩
        rcases Finset.mem_add.mp hzsum with ⟨x, hxX', y, hyY', rfl⟩
        rcases Finset.mem_filter.mp hyY' with ⟨hyY, hyeX⟩
        rcases Finset.mem_union.mp (Finset.mem_inter.mp hxX').1 with hxX | hxim
        · exact Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨x, hxX, y, hyY, rfl⟩, hzI⟩
        · rcases Finset.mem_image.mp hxim with ⟨b₀, hb₀Y, rfl⟩
          refine Finset.mem_inter.mpr ⟨Finset.mem_add.mpr ⟨y + e, hyeX, b₀, hb₀Y, ?_⟩, hzI⟩
          omega
      have hcard_lt : (Y' ∩ Finset.Icc 1 n).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro y hy
          rcases Finset.mem_inter.mp hy with ⟨hyY', hyI⟩
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hyY').1, hyI⟩
        · intro heq
          rcases he_ex with ⟨b₀, hb₀Y, hb₀le, hb₀not⟩
          have hb₀_pos : 1 ≤ b₀ := by
            by_contra h0
            have hb0 : b₀ = 0 := by omega
            rw [hb0, add_zero] at hb₀not
            exact hb₀not heX
          have hb₀_in : b₀ ∈ Y ∩ Finset.Icc 1 n :=
            Finset.mem_inter.mpr ⟨hb₀Y, Finset.mem_Icc.mpr ⟨hb₀_pos, by omega⟩⟩
          rw [← heq] at hb₀_in
          have hb₀_f : b₀ + e ∈ X := (Finset.mem_filter.mp (Finset.mem_inter.mp hb₀_in).1).2
          rw [add_comm] at hb₀_f
          exact hb₀not hb₀_f
      have hdense' : ∀ m ≤ n, p * (m + 1) + q ≤
          q * ((X' ∩ Finset.Icc 0 m).card + (Y' ∩ Finset.Icc 0 m).card) := by
        rcases Nat.eq_zero_or_pos e with he0 | he_pos
        · intro m hm
          have hX'm : X' ∩ Finset.Icc 0 m = (X ∩ Finset.Icc 0 m) ∪ (Y ∩ Finset.Icc 0 m) := by
            ext x
            simp only [X', he0, add_zero, Finset.mem_inter, Finset.mem_union, Finset.mem_image,
              Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hx | ⟨b, hb, rfl⟩, _⟩, hx0m⟩
              · exact Or.inl ⟨hx, hx0m⟩
              · exact Or.inr ⟨hb, hx0m⟩
            · rintro (⟨hx, hx0m⟩ | ⟨hy, hy0m⟩)
              · exact ⟨⟨Or.inl hx, Finset.mem_Icc.mp (hXn hx)⟩, hx0m⟩
              · exact ⟨⟨Or.inr ⟨x, hy, rfl⟩, Finset.mem_Icc.mp (hYn hy)⟩, hy0m⟩
          have hY'm : Y' ∩ Finset.Icc 0 m = (X ∩ Finset.Icc 0 m) ∩ (Y ∩ Finset.Icc 0 m) := by
            ext x
            simp only [Y', he0, add_zero, Finset.mem_inter, Finset.mem_filter]
            tauto
          rw [hX'm, hY'm, Finset.card_union_add_card_inter]
          exact hdense m hm
        · have hYX : Y ⊆ X := by
            intro y hy
            by_contra hyX
            have h0S : 0 ∈ S := Finset.mem_filter.mpr
              ⟨h0X, y, hy, by have := (Finset.mem_Icc.mp (hYn hy)).2; omega, by simpa using hyX⟩
            have he_le := Finset.min'_le S 0 h0S
            omega
          have hadd_lt : ∀ m < e, ∀ a ∈ X, ∀ b ∈ Y, a + b ≤ m → a + b ∈ X := by
            intro m _ a haX b hbY hle
            by_contra hnot
            have hmn := (Finset.mem_Icc.mp (hXn haX)).2
            have haS : a ∈ S := Finset.mem_filter.mpr
              ⟨haX, b, hbY, by omega, hnot⟩
            have := Finset.min'_le S a haS
            omega
          have hpref_X : ∀ m ≤ n, m < e → p * (m + 1) ≤ q * (X ∩ Finset.Icc 0 m).card := by
            intro m hmn hme
            exact mann_closed X Y m p q h0X h0Y hpq (hadd_lt m hme)
              (fun k hk ↦ hdense k (by omega))
          intro m
          induction m using Nat.strong_induction_on with
          | h m ihm =>
            intro hmn
            by_cases hme : m < e
            · have hpX := hpref_X m hmn hme
              have hXsub : X ∩ Finset.Icc 0 m ⊆ X' ∩ Finset.Icc 0 m :=
                Finset.inter_subset_inter_right hXX'
              have h0inY' : 0 ∈ Y' ∩ Finset.Icc 0 m :=
                Finset.mem_inter.mpr ⟨h0Y', Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le m⟩⟩
              have hcardX := Finset.card_le_card hXsub
              have hcardY : 1 ≤ (Y' ∩ Finset.Icc 0 m).card :=
                Finset.card_pos.mpr ⟨0, h0inY'⟩
              nlinarith
            · have hem : e ≤ m := Nat.le_of_not_lt hme
              by_cases hmX' : m ∈ X'
              · have hm1 : 1 ≤ m := by omega
                have hprev := ihm (m - 1) (by omega) (by omega)
                have hXsub : insert m (X' ∩ Finset.Icc 0 (m - 1)) ⊆ X' ∩ Finset.Icc 0 m := by
                  intro z hz
                  rcases Finset.mem_insert.mp hz with rfl | hz'
                  · exact Finset.mem_inter.mpr ⟨hmX', Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩⟩
                  · rcases Finset.mem_inter.mp hz' with ⟨hzX', hzI⟩
                    rcases Finset.mem_Icc.mp hzI with ⟨h0z, hzm1⟩
                    exact Finset.mem_inter.mpr ⟨hzX', Finset.mem_Icc.mpr ⟨h0z, by omega⟩⟩
                have hmnot : m ∉ X' ∩ Finset.Icc 0 (m - 1) := by
                  intro hmem
                  have := (Finset.mem_Icc.mp (Finset.mem_inter.mp hmem).2).2
                  omega
                have hXcard : (X' ∩ Finset.Icc 0 (m - 1)).card + 1 ≤
                    (X' ∩ Finset.Icc 0 m).card := by
                  simpa [Finset.card_insert_of_notMem hmnot] using Finset.card_le_card hXsub
                have hYsub : Y' ∩ Finset.Icc 0 (m - 1) ⊆ Y' ∩ Finset.Icc 0 m := by
                  intro z hz
                  rcases Finset.mem_inter.mp hz with ⟨hzY', hzI⟩
                  rcases Finset.mem_Icc.mp hzI with ⟨h0z, hzm1⟩
                  exact Finset.mem_inter.mpr ⟨hzY', Finset.mem_Icc.mpr ⟨h0z, by omega⟩⟩
                have hYcard := Finset.card_le_card hYsub
                have hpm : m - 1 + 1 = m := by omega
                rw [hpm] at hprev
                nlinarith
              · have hmX : m ∉ X := fun h ↦ hmX' (hXX' h)
                have hmY : m ∉ Y := fun h ↦ hmX (hYX h)
                have hem_lt : e < m := by
                  by_contra hle
                  have : m = e := by omega
                  subst this
                  exact hmX' (hXX' heX)
                by_cases hBmid : (Y ∩ Finset.Icc (m - e + 1) m).Nonempty
                · rcases hBmid with ⟨b₀, hb₀⟩
                  have hb₀Y : b₀ ∈ Y := (Finset.mem_inter.mp hb₀).1
                  have hb₀_lo : m - e + 1 ≤ b₀ :=
                    (Finset.mem_Icc.mp (Finset.mem_inter.mp hb₀).2).1
                  have hb₀_hi : b₀ ≤ m :=
                    (Finset.mem_Icc.mp (Finset.mem_inter.mp hb₀).2).2
                  have hb₀_lt : b₀ < m := by
                    rcases Nat.lt_or_eq_of_le hb₀_hi with hlt | rfl
                    · exact hlt
                    · exact False.elim (hmY hb₀Y)
                  have hb₀_pos : 1 ≤ b₀ := by omega
                  let r : ℕ := m - b₀
                  have hr_lt : r < e := by omega
                  have hr_le : r ≤ n := by omega
                  have hr_base : p * (r + 1) ≤ q * (X ∩ Finset.Icc 0 r).card :=
                    hpref_X r hr_le hr_lt
                  have hprev := ihm (b₀ - 1) (by omega) (by omega)
                  have hbm1 : b₀ - 1 + 1 = b₀ := by omega
                  rw [hbm1] at hprev
                  have hXmap : (X ∩ Finset.Icc 0 r).image (· + b₀) ⊆ X' ∩ Finset.Icc b₀ m := by
                    intro z hz
                    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
                    rcases Finset.mem_inter.mp hx with ⟨hxX, hxI⟩
                    have hxr : x ≤ r := (Finset.mem_Icc.mp hxI).2
                    have hxlt : x < e := by omega
                    have hxb_le : x + b₀ ≤ n := by omega
                    have hxbX : x + b₀ ∈ X := by
                      by_contra hnot
                      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨hxX, b₀, hb₀Y, hxb_le, hnot⟩
                      have := Finset.min'_le S x hxS
                      omega
                    exact Finset.mem_inter.mpr ⟨hXX' hxbX, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
                  have hXhi_card : (X ∩ Finset.Icc 0 r).card ≤ (X' ∩ Finset.Icc b₀ m).card := by
                    have hinj : ((X ∩ Finset.Icc 0 r).image (· + b₀)).card =
                        (X ∩ Finset.Icc 0 r).card :=
                      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
                    rw [← hinj]
                    exact Finset.card_le_card hXmap
                  have hdisj_hi : Disjoint (X' ∩ Finset.Icc 0 (b₀ - 1)) (X' ∩ Finset.Icc b₀ m) := by
                    rw [Finset.disjoint_left]
                    intro z hz1 hz2
                    have h1 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hz1).2).2
                    have h2 := (Finset.mem_Icc.mp (Finset.mem_inter.mp hz2).2).1
                    omega
                  have hunion_sub :
                      (X' ∩ Finset.Icc 0 (b₀ - 1)) ∪ (X' ∩ Finset.Icc b₀ m) ⊆
                        X' ∩ Finset.Icc 0 m := by
                    intro z hz
                    rcases Finset.mem_union.mp hz with hz1 | hz2
                    · rcases Finset.mem_inter.mp hz1 with ⟨hzX', hzI⟩
                      have := Finset.mem_Icc.mp hzI
                      exact Finset.mem_inter.mpr ⟨hzX', Finset.mem_Icc.mpr ⟨this.1, by omega⟩⟩
                    · rcases Finset.mem_inter.mp hz2 with ⟨hzX', hzI⟩
                      have := Finset.mem_Icc.mp hzI
                      exact Finset.mem_inter.mpr ⟨hzX', Finset.mem_Icc.mpr ⟨by omega, this.2⟩⟩
                  have hXsum_card :
                      (X' ∩ Finset.Icc 0 (b₀ - 1)).card + (X' ∩ Finset.Icc b₀ m).card ≤
                        (X' ∩ Finset.Icc 0 m).card := by
                    rw [← Finset.card_union_of_disjoint hdisj_hi]
                    exact Finset.card_le_card hunion_sub
                  have hYsub : Y' ∩ Finset.Icc 0 (b₀ - 1) ⊆ Y' ∩ Finset.Icc 0 m := by
                    intro z hz
                    rcases Finset.mem_inter.mp hz with ⟨hzY', hzI⟩
                    have := Finset.mem_Icc.mp hzI
                    exact Finset.mem_inter.mpr ⟨hzY', Finset.mem_Icc.mpr ⟨this.1, by omega⟩⟩
                  have hYcard := Finset.card_le_card hYsub
                  have hmr : b₀ + (r + 1) = m + 1 := by omega
                  calc
                    p * (m + 1) + q = (p * b₀ + q) + p * (r + 1) := by
                      rw [← hmr, mul_add]; ring
                    _ ≤ q * ((X' ∩ Finset.Icc 0 (b₀ - 1)).card +
                          (Y' ∩ Finset.Icc 0 (b₀ - 1)).card) +
                        q * (X ∩ Finset.Icc 0 r).card := Nat.add_le_add hprev hr_base
                    _ = q * (((X' ∩ Finset.Icc 0 (b₀ - 1)).card +
                          (X ∩ Finset.Icc 0 r).card) + (Y' ∩ Finset.Icc 0 (b₀ - 1)).card) := by
                      ring
                    _ ≤ q * ((X' ∩ Finset.Icc 0 m).card + (Y' ∩ Finset.Icc 0 m).card) := by
                      gcongr
                      exact (Nat.add_le_add_left hXhi_card _).trans hXsum_card
                · have hY_le_me : ∀ b ∈ Y ∩ Finset.Icc 0 m, b ≤ m - e := by
                    intro b hb
                    rcases Finset.mem_inter.mp hb with ⟨hbY, hbI⟩
                    have hbm := (Finset.mem_Icc.mp hbI).2
                    by_contra hgt
                    exact hBmid ⟨b, Finset.mem_inter.mpr ⟨hbY, Finset.mem_Icc.mpr ⟨by omega, hbm⟩⟩⟩
                  let Y₁ : Finset ℕ := (Y ∩ Finset.Icc 0 m).filter (fun b ↦ b + e ∈ X)
                  let Y₂ : Finset ℕ := (Y ∩ Finset.Icc 0 m).filter (fun b ↦ b + e ∉ X)
                  have hY1_sub : Y₁ ⊆ Y' ∩ Finset.Icc 0 m := by
                    intro b hb
                    rcases Finset.mem_filter.mp hb with ⟨hbI, hbe⟩
                    rcases Finset.mem_inter.mp hbI with ⟨hbY, hmI⟩
                    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hbY, hbe⟩, hmI⟩
                  have hY_cov : Y ∩ Finset.Icc 0 m ⊆ Y₁ ∪ Y₂ := by
                    intro b hb
                    by_cases hbe : b + e ∈ X
                    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hb, hbe⟩)
                    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hb, hbe⟩)
                  have hY_card_split : (Y ∩ Finset.Icc 0 m).card ≤ Y₁.card + Y₂.card :=
                    (Finset.card_le_card hY_cov).trans (Finset.card_union_le Y₁ Y₂)
                  have hY2_img : Y₂.image (· + e) ⊆ X' ∩ Finset.Icc 0 m := by
                    intro z hz
                    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
                    have hbI := (Finset.mem_filter.mp hb).1
                    have hbY := (Finset.mem_inter.mp hbI).1
                    have hble := hY_le_me b hbI
                    refine Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr
                      ⟨Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, hbY, rfl⟩),
                       Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩,
                      Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩⟩
                  have hX_sub : X ∩ Finset.Icc 0 m ⊆ X' ∩ Finset.Icc 0 m :=
                    Finset.inter_subset_inter_right hXX'
                  have hdisj_X_Y2 : Disjoint (X ∩ Finset.Icc 0 m) (Y₂.image (· + e)) := by
                    rw [Finset.disjoint_left]
                    intro z hzX hzimg
                    rcases Finset.mem_image.mp hzimg with ⟨b, hb, rfl⟩
                    exact (Finset.mem_filter.mp hb).2 (Finset.mem_inter.mp hzX).1
                  have hsum_cards :
                      (X ∩ Finset.Icc 0 m).card + (Y ∩ Finset.Icc 0 m).card ≤
                        (X' ∩ Finset.Icc 0 m).card + (Y' ∩ Finset.Icc 0 m).card := by
                    have hXcard_add :
                        (X ∩ Finset.Icc 0 m).card + Y₂.card ≤ (X' ∩ Finset.Icc 0 m).card := by
                      have hinj : (Y₂.image (· + e)).card = Y₂.card :=
                        Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)
                      rw [← hinj, ← Finset.card_union_of_disjoint hdisj_X_Y2]
                      exact Finset.card_le_card (Finset.union_subset hX_sub hY2_img)
                    have hY1c := Finset.card_le_card hY1_sub
                    omega
                  have hd := hdense m hmn
                  calc
                    p * (m + 1) + q ≤ q * ((X ∩ Finset.Icc 0 m).card + (Y ∩ Finset.Icc 0 m).card) :=
                      hd
                    _ ≤ q * ((X' ∩ Finset.Icc 0 m).card + (Y' ∩ Finset.Icc 0 m).card) := by
                      gcongr
      have hih := ih (Y' ∩ Finset.Icc 1 n).card hcard_lt n p q X' Y' rfl hX'n hY'n
        h0X' h0Y' hpq hdense'
      exact hih.trans (Nat.mul_le_mul_left q (Finset.card_le_card hsum_sub))

/-- Shift `A ∩ [1, ∞)` by its minimum `a₀` into finite blocks `Bf n` preserving cardinalities. -/
private lemma shifted_blocks (A : Set ℕ) (h_inf : A.Infinite) :
    ∃ (a₀ : ℕ) (Bf : ℕ → Finset ℕ),
      a₀ ∈ A ∧ 1 ≤ a₀ ∧
      (∀ n, 0 ∈ Bf n) ∧ (∀ n, Bf n ⊆ Finset.Icc 0 n) ∧
      (∀ n, 1 ≤ (Bf n).card) ∧
      (∀ m n, m ≤ n → (Bf m).card ≤ (Bf n).card) ∧
      (∀ m n, m ≤ n → Bf n ∩ Finset.Icc 0 m = Bf m) ∧
      (∀ C : ℕ, ∃ N : ℕ, C ≤ (Bf N).card) ∧
      (∀ k : ℕ, (Bf k).card = (A ∩ Icc 1 (k + a₀)).ncard) ∧
      (∀ n : ℕ, ((Bf n + Bf n) ∩ Finset.Icc 0 n).card ≤
        ((A + A) ∩ Icc 1 (n + 2 * a₀)).ncard) := by
  classical
  have hA1_inf : (A ∩ Ici 1).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    exact h_inf ((hfin.union (Set.finite_singleton 0)).subset fun x hx ↦ by
      rcases Nat.eq_zero_or_pos x with rfl | hxpos
      · exact Or.inr rfl
      · exact Or.inl ⟨hx, hxpos⟩)
  let a₀ : ℕ := sInf (A ∩ Ici 1)
  have ha₀_mem : a₀ ∈ A ∩ Ici 1 := Nat.sInf_mem hA1_inf.nonempty
  have ha₀A : a₀ ∈ A := ha₀_mem.1
  have ha₀_pos : 1 ≤ a₀ := ha₀_mem.2
  have ha₀_le : ∀ x ∈ A, 1 ≤ x → a₀ ≤ x := fun x hx h1 ↦ Nat.sInf_le ⟨hx, h1⟩
  let B_set : Set ℕ := (fun x ↦ x - a₀) '' (A ∩ Ici 1)
  have h0B : (0 : ℕ) ∈ B_set := ⟨a₀, ha₀_mem, Nat.sub_self a₀⟩
  have hB_inf : B_set.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    exact hA1_inf ((hfin.image (· + a₀)).subset fun x hx ↦
      ⟨x - a₀, ⟨x, hx, rfl⟩, Nat.sub_add_cancel (ha₀_le x hx.1 hx.2)⟩)
  let Bf : ℕ → Finset ℕ := fun n ↦ (Finset.Icc 0 n).filter (· ∈ B_set)
  refine ⟨a₀, Bf, ha₀A, ha₀_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun n ↦ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, h0B⟩
  · exact fun n ↦ Finset.filter_subset _ _
  · exact fun n ↦ Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le n⟩, h0B⟩⟩
  · intro m n hmn
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_filter.mp hx with ⟨hxI, hxB⟩
    have := Finset.mem_Icc.mp hxI
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨this.1, by omega⟩, hxB⟩
  · intro m n hmn
    ext x
    simp only [Bf, Finset.mem_inter, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨⟨_, hxB⟩, hmI⟩
      exact ⟨hmI, hxB⟩
    · rcases h with ⟨hmI, hxB⟩
      exact ⟨⟨⟨hmI.1, by omega⟩, hxB⟩, hmI⟩
  · intro C
    obtain ⟨S₀, hS₀sub, hS₀card⟩ := hB_inf.exists_subset_card_eq C
    refine ⟨S₀.sup id, ?_⟩
    rw [← hS₀card]
    exact Finset.card_le_card fun x hx ↦
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, Finset.le_sup (f := id) hx⟩,
        hS₀sub (Finset.mem_coe.mpr hx)⟩
  · intro k
    let Af : Finset ℕ := (Finset.Icc 1 (k + a₀)).filter (· ∈ A)
    have hAf_coe : (Af : Set ℕ) = A ∩ Icc 1 (k + a₀) := by
      ext x
      simp [Af, Set.mem_inter_iff, Set.mem_Icc]
      tauto
    have hAf_img : (Bf k).image (· + a₀) = Af := by
      ext x
      simp only [Finset.mem_image, Bf, Af, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨b, ⟨⟨_, hbk⟩, ⟨y, ⟨hyA, hy1⟩, rfl⟩⟩, rfl⟩
        dsimp only at hbk
        have hya : a₀ ≤ y := ha₀_le y hyA hy1
        rw [Nat.sub_add_cancel hya]
        exact ⟨⟨hy1, by omega⟩, hyA⟩
      · rintro ⟨⟨hx1, hxk⟩, hxA⟩
        have hxa : a₀ ≤ x := ha₀_le x hxA hx1
        exact ⟨x - a₀, ⟨⟨Nat.zero_le _, by omega⟩, ⟨x, ⟨hxA, hx1⟩, rfl⟩⟩,
          Nat.sub_add_cancel hxa⟩
    rw [← hAf_coe, Set.ncard_coe_finset, ← hAf_img,
      Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)]
  · intro n
    have hsum_img : (((Bf n + Bf n) ∩ Finset.Icc 0 n).image (· + 2 * a₀) : Set ℕ) ⊆
        (A + A) ∩ Icc 1 (n + 2 * a₀) := by
      intro z hz
      rcases Finset.mem_coe.mp hz with hz'
      rcases Finset.mem_image.mp hz' with ⟨w, hw, rfl⟩
      rcases Finset.mem_inter.mp hw with ⟨hwsum, hwI⟩
      have hwle : w ≤ n := (Finset.mem_Icc.mp hwI).2
      rcases Finset.mem_add.mp hwsum with ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      rcases (Finset.mem_filter.mp hb₁).2 with ⟨x₁, ⟨hx₁A, hx₁pos⟩, rfl⟩
      rcases (Finset.mem_filter.mp hb₂).2 with ⟨x₂, ⟨hx₂A, hx₂pos⟩, rfl⟩
      dsimp only at hwle
      have hx₁a : a₀ ≤ x₁ := ha₀_le x₁ hx₁A hx₁pos
      have hx₂a : a₀ ≤ x₂ := ha₀_le x₂ hx₂A hx₂pos
      have hsum_eq : (x₁ - a₀) + (x₂ - a₀) + 2 * a₀ = x₁ + x₂ := by omega
      rw [hsum_eq]
      exact ⟨Set.add_mem_add hx₁A hx₂A, ⟨by omega, by omega⟩⟩
    have hfinAA : ((A + A) ∩ Icc 1 (n + 2 * a₀)).Finite :=
      (Set.finite_Icc 1 (n + 2 * a₀)).subset Set.inter_subset_right
    have hnc := Set.ncard_le_ncard hsum_img hfinAA
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ (fun _ _ h ↦ by omega)] at hnc
    exact hnc

/--
For any infinite `A : Set ℕ` with `|A ∩ [1, N]| = o(N)`, the sumset expansion ratio satisfies
`limsup_{N → ∞} |(A + A) ∩ [1, N]| / |A ∩ [1, N]| ≥ 2`.
-/
theorem erdos_245_variants_two_proof (A : Set ℕ) (h_inf : A.Infinite)
    (hf : atTop.Tendsto (fun N ↦ (A ∩ Icc 1 ⌊N⌋₊ |>.ncard : ℝ) / N) (𝓝 0)) :
    2 ≤ atTop.limsup
      fun N : ℝ ↦ ((A + A) ∩ Icc 1 ⌊N⌋₊ |>.ncard : EReal)
        / (A ∩ Icc 1 ⌊N⌋₊).ncard := by
  classical
  obtain
    ⟨a₀, Bf, ha₀A, ha₀_pos, hBf0_mem, hBf_sub, hBf_pos, hBf_mono, hBf_inter, hBf_inf, h_card_eq,
      hsum_bound⟩ := shifted_blocks A h_inf
  refine Filter.le_limsup_of_le (h := fun b hb ↦ ?_)
  by_contra! hb2
  have hb_lt2 : max b 1 < (2 : EReal) := max_lt hb2 (EReal.coe_lt_coe_iff.mpr (by norm_num))
  obtain ⟨y, hy_lo, hy_hi⟩ := EReal.exists_between_coe_real hb_lt2
  have hby : b < (y : EReal) := lt_of_le_of_lt (le_max_left _ _) hy_lo
  have hy1 : 1 < y := EReal.coe_lt_coe_iff.mp (lt_of_le_of_lt (le_max_right _ _) hy_lo)
  have hy2 : y < 2 := EReal.coe_lt_coe_iff.mp hy_hi
  let ε : ℝ := 2 - y
  have hε : 0 < ε := by dsimp [ε]; linarith
  rw [Filter.eventually_atTop] at hb
  rcases hb with ⟨R₀, hR₀⟩
  let C : ℕ := max (Nat.ceil R₀ + 1) (Nat.ceil ((2 * (a₀ : ℝ) + 1) / ε) + 1)
  have hCR₀ : R₀ ≤ (C : ℝ) :=
    (Nat.le_ceil R₀).trans (by exact_mod_cast (by omega : Nat.ceil R₀ ≤ C))
  have hCε : 2 * (a₀ : ℝ) + 1 ≤ ε * (C : ℝ) := by
    have h1 : (2 * (a₀ : ℝ) + 1) / ε ≤ (C : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil ((2 * (a₀ : ℝ) + 1) / ε) ≤ C))
    exact (div_le_iff₀ hε).mp h1 |>.trans_eq (mul_comm _ _)
  obtain ⟨N₁, hBfN₁⟩ := hBf_inf C
  let K : ℕ := max C N₁
  have hBfK : C ≤ (Bf K).card := hBfN₁.trans (hBf_mono N₁ K (le_max_right _ _))
  let g : ℕ → ℚ := fun m ↦ ((2 * (Bf m).card - 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)
  have hg_pos : ∀ m : ℕ, (0 : ℚ) < g m := by
    intro m
    have h1 : 1 ≤ 2 * (Bf m).card - 1 := by have := hBf_pos m; omega
    positivity
  obtain ⟨m₀, _, hm₀_min⟩ :=
    Finset.exists_min_image (Finset.Icc 0 K) g ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le K⟩⟩
  have hm₀_pos : (0 : ℝ) < (g m₀ : ℝ) := by exact_mod_cast hg_pos m₀
  let δ : ℝ := (g m₀ : ℝ) / (2 * ((a₀ : ℝ) + 2))
  have hδ : 0 < δ := by positivity
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hf δ hδ
  let M : ℕ := max (K + 1) (Nat.ceil T + 1)
  have hM_ge_T : T ≤ ((M + a₀ : ℕ) : ℝ) :=
    (Nat.le_ceil T).trans (by exact_mod_cast (by omega : Nat.ceil T ≤ M + a₀))
  have hfM := hT ((M + a₀ : ℕ) : ℝ) hM_ge_T
  rw [Real.dist_eq, sub_zero, Nat.floor_natCast, ← h_card_eq M] at hfM
  have hM_nonneg : 0 ≤ ((Bf M).card : ℝ) / ((M + a₀ : ℕ) : ℝ) := by positivity
  have hfM_lt : ((Bf M).card : ℝ) / ((M + a₀ : ℕ) : ℝ) < δ :=
    (abs_of_nonneg hM_nonneg) ▸ hfM
  have hgM_lt : g M < g m₀ := by
    have hratio : ((M + a₀ : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) ≤ (a₀ : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      have : (M + a₀ : ℝ) ≤ ((a₀ : ℝ) + 1) * ((M : ℝ) + 1) := by
        have : (1 : ℝ) ≤ (a₀ : ℝ) := by exact_mod_cast ha₀_pos
        nlinarith [show (0 : ℝ) ≤ (M : ℝ) by positivity]
      push_cast
      linarith
    have hgM_cast : (g M : ℝ) = ((2 * (Bf M).card - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := by
      dsimp only [g]
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
    have hgM_real : (g M : ℝ) ≤ 2 * (((Bf M).card : ℝ) / ((M + a₀ : ℕ) : ℝ)) *
        (((M + a₀ : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
      have hsub_le : ((2 * (Bf M).card - 1 : ℕ) : ℝ) ≤ 2 * ((Bf M).card : ℝ) := by
        have := hBf_pos M
        exact_mod_cast (by omega : 2 * (Bf M).card - 1 ≤ 2 * (Bf M).card)
      have hposM1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have hposMa : (0 : ℝ) < ((M + a₀ : ℕ) : ℝ) := by positivity
      calc
        (g M : ℝ) = ((2 * (Bf M).card - 1 : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ) := hgM_cast
        _ ≤ (2 * ((Bf M).card : ℝ)) / ((M + 1 : ℕ) : ℝ) := by gcongr
        _ = 2 * (((Bf M).card : ℝ) / ((M + a₀ : ℕ) : ℝ)) *
              (((M + a₀ : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := by
          field_simp
    have hlt_real : (g M : ℝ) < (g m₀ : ℝ) := by
      calc
        (g M : ℝ) ≤ 2 * (((Bf M).card : ℝ) / ((M + a₀ : ℕ) : ℝ)) *
              (((M + a₀ : ℕ) : ℝ) / ((M + 1 : ℕ) : ℝ)) := hgM_real
        _ ≤ 2 * (((Bf M).card : ℝ) / ((M + a₀ : ℕ) : ℝ)) * ((a₀ : ℝ) + 1) := by
          gcongr
        _ < 2 * δ * ((a₀ : ℝ) + 2) := by
          have ha2 : (a₀ : ℝ) + 1 < (a₀ : ℝ) + 2 := by linarith
          nlinarith [hfM_lt]
        _ = (g m₀ : ℝ) := by
          dsimp [δ]
          have : (0 : ℝ) < (a₀ : ℝ) + 2 := by positivity
          field_simp
    exact_mod_cast hlt_real
  obtain ⟨N, hNI, hN_min⟩ :=
    Finset.exists_min_image (Finset.Icc 0 M) g ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩⟩
  have hNM : N ≤ M := (Finset.mem_Icc.mp hNI).2
  have hKN : K < N := by
    by_contra hNK
    have hNI' : N ∈ Finset.Icc 0 K := Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩
    have h1 : g m₀ ≤ g N := hm₀_min N hNI'
    have h2 : g N ≤ g M := hN_min M (Finset.mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
    linarith [hgM_lt]
  let p : ℕ := 2 * (Bf N).card - 1
  let q : ℕ := N + 1
  have hpq : p ≤ q := by
    have hg0 : g N ≤ g 0 := hN_min 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le M⟩)
    have hBf0 : (Bf 0).card = 1 := by
      have hsub : Bf 0 = {0} := by
        ext x
        rw [Finset.mem_singleton]
        constructor
        · intro hx
          have := (Finset.mem_Icc.mp (hBf_sub 0 hx)).2
          omega
        · rintro rfl
          exact hBf0_mem 0
      rw [hsub, Finset.card_singleton]
    have hg0_eq : g 0 = 1 := by simp [g, hBf0]
    rw [hg0_eq] at hg0
    have hq_pos : (0 : ℚ) < (q : ℚ) := by positivity
    have hdiv : (p : ℚ) / (q : ℚ) ≤ 1 := hg0
    exact_mod_cast (div_le_one hq_pos).mp hdiv
  have hdense_N : ∀ m ≤ N, p * (m + 1) + q ≤
      q * ((Bf N ∩ Finset.Icc 0 m).card + (Bf N ∩ Finset.Icc 0 m).card) := by
    intro m hm
    rw [hBf_inter m N hm]
    have hgm : g N ≤ g m := hN_min m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)
    have hcross : (p : ℚ) * ((m + 1 : ℕ) : ℚ) ≤ ((2 * (Bf m).card - 1 : ℕ) : ℚ) * (q : ℚ) := by
      have hpos1 : (0 : ℚ) < (q : ℚ) := by positivity
      have hpos2 : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by positivity
      exact (div_le_div_iff₀ hpos1 hpos2).mp hgm
    have hcross_nat : p * (m + 1) ≤ (2 * (Bf m).card - 1) * q := by exact_mod_cast hcross
    have hbf_twice : 2 * (Bf m).card - 1 + 1 = (Bf m).card + (Bf m).card := by
      have := hBf_pos m; omega
    calc
      p * (m + 1) + q ≤ (2 * (Bf m).card - 1) * q + q := Nat.add_le_add_right hcross_nat q
      _ = (2 * (Bf m).card - 1 + 1) * q := by ring
      _ = q * ((Bf m).card + (Bf m).card) := by rw [hbf_twice, mul_comm]
  have hmann_N := mann_finite (Bf N ∩ Finset.Icc 1 N).card N p q (Bf N) (Bf N) rfl
    (hBf_sub N) (hBf_sub N) (hBf0_mem N) (hBf0_mem N) hpq hdense_N
  have hp_le_sum : p ≤ ((Bf N + Bf N) ∩ Finset.Icc 0 N).card := by
    have hmann_N' : q * p ≤ q * ((Bf N + Bf N) ∩ Finset.Icc 0 N).card := by
      dsimp only [q] at *; rwa [mul_comm] at hmann_N
    exact Nat.le_of_mul_le_mul_left hmann_N' (by omega : 0 < q)
  have hnum_le : p ≤ ((A + A) ∩ Icc 1 (N + 2 * a₀)).ncard :=
    hp_le_sum.trans (hsum_bound N)
  have hden_pos : 1 ≤ (A ∩ Icc 1 (N + 2 * a₀)).ncard := by
    have hfinA : (A ∩ Icc 1 (N + 2 * a₀)).Finite :=
      (Set.finite_Icc 1 (N + 2 * a₀)).subset Set.inter_subset_right
    have hmem : a₀ ∈ A ∩ Icc 1 (N + 2 * a₀) := ⟨ha₀A, ⟨ha₀_pos, by omega⟩⟩
    exact Set.ncard_pos hfinA |>.mpr ⟨a₀, hmem⟩
  have hden_le : (A ∩ Icc 1 (N + 2 * a₀)).ncard ≤ (Bf N).card + a₀ := by
    rw [h_card_eq N]
    have hsub : A ∩ Icc 1 (N + 2 * a₀) ⊆
        (A ∩ Icc 1 (N + a₀)) ∪ ↑(Finset.Icc (N + a₀ + 1) (N + 2 * a₀)) := by
      intro x hx
      rcases hx with ⟨hxA, ⟨hx1, hx2⟩⟩
      by_cases hle : x ≤ N + a₀
      · exact Or.inl ⟨hxA, ⟨hx1, hle⟩⟩
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, hx2⟩))
    have hfin1 : (A ∩ Icc 1 (N + a₀)).Finite :=
      (Set.finite_Icc 1 (N + a₀)).subset Set.inter_subset_right
    have hnc1 := Set.ncard_le_ncard hsub (hfin1.union (Finset.finite_toSet _))
    have hnc2 := Set.ncard_union_le (A ∩ Icc 1 (N + a₀)) (Finset.Icc (N + a₀ + 1) (N + 2 * a₀) : Set ℕ)
    rw [Set.ncard_coe_finset] at hnc2
    simp only [Nat.card_Icc] at hnc2
    have hcard_tail : N + 2 * a₀ + 1 - (N + a₀ + 1) = a₀ := by omega
    rw [hcard_tail] at hnc2
    exact hnc1.trans hnc2
  have hBfN_ge_C : C ≤ (Bf N).card := hBfK.trans (hBf_mono K N hKN.le)
  let R : ℝ := ((N + 2 * a₀ : ℕ) : ℝ)
  have hR_ge : R₀ ≤ R := by
    have hCK : C ≤ K := le_max_left _ _
    have hCN : C ≤ N := by omega
    exact hCR₀.trans (by dsimp [R]; exact_mod_cast (by omega : C ≤ N + 2 * a₀))
  have hy_real : y ≤ (((A + A) ∩ Icc 1 (N + 2 * a₀)).ncard : ℝ) /
      ((A ∩ Icc 1 (N + 2 * a₀)).ncard : ℝ) := by
    have hden_real_pos : (0 : ℝ) < ((A ∩ Icc 1 (N + 2 * a₀)).ncard : ℝ) := by
      exact_mod_cast hden_pos
    rw [le_div_iff₀ hden_real_pos]
    have h1 : y * ((A ∩ Icc 1 (N + 2 * a₀)).ncard : ℝ) ≤
        y * (((Bf N).card + a₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hden_le) (zero_le_one.trans hy1.le)
    have h2 : y * (((Bf N).card + a₀ : ℕ) : ℝ) ≤ (p : ℝ) := by
      have hBfC_real : (C : ℝ) ≤ ((Bf N).card : ℝ) := by exact_mod_cast hBfN_ge_C
      have hp_eq : p + 1 = 2 * (Bf N).card := by have := hBf_pos N; omega
      have hp_real : (p : ℝ) = 2 * ((Bf N).card : ℝ) - 1 := by
        have hp_cast : (p : ℝ) + 1 = 2 * ((Bf N).card : ℝ) := by exact_mod_cast hp_eq
        linarith
      have hmul : 2 * (a₀ : ℝ) + 1 ≤ ε * ((Bf N).card : ℝ) :=
        hCε.trans (mul_le_mul_of_nonneg_left hBfC_real hε.le)
      dsimp [ε] at hmul
      push_cast
      nlinarith
    have h3 : (p : ℝ) ≤ (((A + A) ∩ Icc 1 (N + 2 * a₀)).ncard : ℝ) := by
      exact_mod_cast hnum_le
    linarith
  have hy_ereal : (y : EReal) ≤
      (((A + A) ∩ Icc 1 ⌊R⌋₊).ncard : EReal) / ((A ∩ Icc 1 ⌊R⌋₊).ncard : EReal) := by
    have hfl : ⌊R⌋₊ = N + 2 * a₀ := by
      dsimp [R]; exact Nat.floor_natCast (N + 2 * a₀)
    simp only [hfl]
    rw [← EReal.coe_coe_eq_natCast, ← EReal.coe_coe_eq_natCast, ← EReal.coe_div,
      EReal.coe_le_coe_iff]
    exact hy_real
  have hFR_le : (((A + A) ∩ Icc 1 ⌊R⌋₊).ncard : EReal) / ((A ∩ Icc 1 ⌊R⌋₊).ncard : EReal) ≤ b :=
    hR₀ R hR_ge
  exact not_lt_of_ge (hy_ereal.trans hFR_le) hby

end Erdos245Proof
