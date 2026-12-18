import RamanujanPi.Asymptotic
import RamanujanPi.Derivative
import Mathlib.Analysis.Complex.AbelLimit

noncomputable section
namespace RamanujanPi
open Filter Topology Finset

theorem abel_mean {b : ℕ → ℝ} {L : ℝ} (hb : Tendsto b atTop (𝓝 L))
    (hs : ∀ x : ℝ, 0 < x → x < 1 → Summable (fun n => b n * x^n)) :
    Tendsto (fun x : ℝ => (1-x) * ∑' n, b n * x^n) (𝓝[<] 1) (𝓝 L) := by
  have hd : Tendsto (fun n => ∑ i ∈ range n, (b (i+1)-b i)) atTop (𝓝 (L-b 0)) := by
    simp_rw [sum_range_sub b]
    exact hb.sub_const _
  have ha := Real.tendsto_tsum_powerSeries_nhdsWithin_lt (f := fun n => b (n+1)-b n) hd
  have hh := (show Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) from nhdsWithin_le_nhds).mul ha
  have he := hh.add_const (b 0)
  rw [one_mul, sub_add_cancel] at he
  refine he.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hp
  have h := hs x hp hx
  have ht := (summable_nat_add_iff 1).mpr h
  have eq := h.tsum_eq_zero_add
  simp only [pow_zero, mul_one] at eq
  change x * (∑' n : ℕ, (b (n+1) - b n) * x^n) + b 0 = _
  rw [← tsum_mul_left]
  have hh : (∑' n : ℕ, x * ((b (n+1)-b n)*x^n)) =
      (∑' n : ℕ, b (n+1)*x^(n+1)) - x * (∑' n : ℕ, b n*x^n) := by
    rw [← tsum_mul_left, ← ht.tsum_sub (h.mul_left x)]
    apply tsum_congr
    intro n
    rw [pow_succ]
    ring
  rw [hh]
  linarith

def Y (x : ℝ) := ordinaryHypergeometric (1/4 : ℝ) (3/4) 1 x

theorem Y_series : Y = fun x : ℝ => ∑' n, a n * x^n := by
  funext x
  rw [Y, ordinaryHypergeometric_eq_tsum]
  simp only [smul_eq_mul, a, ordinaryHypergeometricCoefficient]

theorem a_bound (n : ℕ) : a n ≤ 1 := by
  induction n with
  | zero => norm_num [a, ordinaryHypergeometricCoefficient]
  | succ n ih =>
    rw [a_step]
    refine le_trans (mul_le_of_le_one_right (a_pos n).le ?_) ih
    apply (div_le_one (by positivity)).2
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem a_zero : Tendsto a atTop (𝓝 0) := by
  have ht := coeff_limit.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  field_simp

theorem Y_limit : Tendsto (fun x => (1-x)*Y x) (𝓝[<] 1) (𝓝 0) := by
  rw [Y_series]
  exact abel_mean a_zero fun x hp hx =>
    bounded_series a a_pos a_bound (by rw [abs_of_pos hp]; exact hx)

theorem P_limit : Tendsto (fun x => x*(1-x)*deriv Y x) (𝓝[<] 1)
    (𝓝 (1 / (Real.sqrt 2 * Real.pi))) := by
  have ht := abel_mean coeff_limit (by
    intro x hp hx
    have hs : Summable (fun n : ℕ => (n:ℝ)*x^n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1
        (r := x) (by rw [Real.norm_eq_abs, abs_of_pos hp]; exact hx)
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
    · have := a_pos n
      positivity
    · exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Nat.cast_nonneg n) (a_bound n)) (by positivity))
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hp
  have h : |x| < 1 := by rw [abs_of_pos hp]; exact hx
  rw [Y_series, (bounded_deriv a a_pos a_bound h).deriv, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

end RamanujanPi
