/-
Copyright (c) 2026 Zehao Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zehao Lin
-/
module

public import Mathlib.Analysis.Complex.AbelLimit

/-!
# Abel means of convergent real sequences

Apply Abel's limit theorem to the forward differences of a convergent sequence.
-/

open Filter Finset Topology

/-- The Abel means of a convergent real sequence tend to the same limit.
The coefficients need not be nonnegative or summable. -/
public theorem Real.tendsto_abelMean_of_tendsto {b : ℕ → ℝ} {l : ℝ}
    (hb : Tendsto b atTop (𝓝 l)) :
    Tendsto (fun x : ℝ ↦ (1 - x) * ∑' n, b n * x ^ n) (𝓝[<] 1) (𝓝 l) := by
  have hd : Tendsto (fun n ↦ ∑ i ∈ range n, (b (i + 1) - b i)) atTop (𝓝 (l - b 0)) := by
    simp_rw [sum_range_sub b]
    exact hb.sub_const _
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := fun n ↦ b (n + 1) - b n) hd
  have hx : Tendsto (fun x : ℝ ↦ x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he := (hx.mul ha).add_const (b 0)
  rw [one_mul, sub_add_cancel] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hx.eventually (lt_mem_nhds zero_lt_one)] with x hx₁ hx₀
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto b hb).exists_norm_le
  have hs : Summable (fun n ↦ b n * x ^ n) := by
    refine Summable.of_norm_bounded ((summable_geometric_of_lt_one hx₀.le hx₁).mul_left C) ?_
    intro n
    rw [norm_mul, norm_pow, Real.norm_of_nonneg hx₀.le]
    exact mul_le_mul_of_nonneg_right (hC _ (Set.mem_range_self n)) (pow_nonneg hx₀.le _)
  have ht := (summable_nat_add_iff 1).mpr hs
  have hsum := hs.tsum_eq_zero_add
  simp only [pow_zero, mul_one] at hsum
  change x * (∑' n : ℕ, (b (n + 1) - b n) * x ^ n) + b 0 = _
  rw [← tsum_mul_left]
  have hdiff : (∑' n : ℕ, x * ((b (n + 1) - b n) * x ^ n)) =
      (∑' n : ℕ, b (n + 1) * x ^ (n + 1)) - x * ∑' n : ℕ, b n * x ^ n := by
    rw [← tsum_mul_left, ← ht.tsum_sub (hs.mul_left x)]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [hdiff]
  linarith
