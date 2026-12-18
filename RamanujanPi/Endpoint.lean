import RamanujanPi.Asymptotic
import RamanujanPi.Derivative
import QSeries.AbelMean

noncomputable section
namespace RamanujanPi
open Filter Topology Finset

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
  exact Real.tendsto_abelMean_of_tendsto a_zero

theorem P_limit : Tendsto (fun x => x*(1-x)*deriv Y x) (𝓝[<] 1)
    (𝓝 (1 / (Real.sqrt 2 * Real.pi))) := by
  have ht := Real.tendsto_abelMean_of_tendsto coeff_limit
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
