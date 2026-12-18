import RamanujanPi.Endpoint
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

namespace RamanujanPi
open Real Set

theorem a_log_bound (n : ℕ) : (3*(n:ℝ)+1)*a n ≤ 1 := by
  induction n with
  | zero => norm_num [a, ordinaryHypergeometricCoefficient]
  | succ n ih =>
    rw [a_step, Nat.cast_succ, ← mul_assoc, ← mul_div_assoc]
    apply (div_le_one (by positivity)).mpr
    have hn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
    have ha := a_pos n
    calc
      _ = ((3*n+1)*a n)*(16*(n+1:ℝ)^2) - (7*(n:ℝ)+4)*a n := by ring
      _ ≤ _ := sub_le_self _ (by positivity) |>.trans
        (mul_le_of_le_one_left (by positivity) ih)

theorem Y_bounds {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    1 ≤ Y x ∧ Y x ≤ 1 + (-log (1-x))/3 := by
  have hp := hx.1
  have ha : |x| < 1 := by rw [abs_of_pos hp]; exact hx.2
  have hs := bounded_series a a_pos a_bound ha
  have ht := (summable_nat_add_iff 1).mpr hs
  have hl := (Real.hasSum_pow_div_log_of_abs_lt_one ha).div_const (3:ℝ)
  simp only [Y_series, hs.tsum_eq_zero_add]
  have hz : a 0 = 1 := by norm_num [a, ordinaryHypergeometricCoefficient]
  simp only [hz, pow_zero, mul_one]
  constructor
  · exact le_add_of_nonneg_right (tsum_nonneg fun n => (mul_pos (a_pos _) (pow_pos hp _)).le)
  · apply add_le_add_right
    rw [← hl.tsum_eq]
    apply ht.tsum_le_tsum _ hl.summable
    intro n
    have hn := a_log_bound (n+1)
    rw [Nat.cast_succ] at hn
    have h : a (n+1) ≤ 1 / ((n+1:ℝ)*3) := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith [a_pos (n+1)]
    rw [mul_comm (a (n+1))]
    convert mul_le_mul_of_nonneg_left h (pow_pos hp (n+1)).le using 1
    field_simp

theorem Y_small {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hb : 1/4097 ≤ x) :
    Y (1-x) < √29 * Y x := by
  have hh : 1-x ∈ Ioo (0:ℝ) 1 := ⟨sub_pos.mpr hx.2, sub_lt_self _ hx.1⟩
  have hl : -log x ≤ 13 := by
    rw [← log_inv]
    calc
      _ ≤ log ((2:ℝ)^13) := log_le_log (inv_pos.mpr hx.1)
        ((inv_le_comm₀ hx.1 (by positivity)).mpr (by norm_num; linarith))
      _ ≤ 13 := by
        rw [log_pow]
        norm_num
        linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hq : (16:ℝ)/3 < √29 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29), Real.sqrt_nonneg 29]
  have hy := (Y_bounds hh).2
  rw [sub_sub_cancel] at hy
  exact lt_of_lt_of_le (by linarith : Y (1-x) < √29)
    (le_mul_of_one_le_right (by positivity) (Y_bounds hx).1)

theorem a_lower (n : ℕ) : 3/16 ≤ (n+1:ℝ)*a (n+1) := by
  induction n with
  | zero => norm_num [a_step, a, ordinaryHypergeometricCoefficient]
  | succ n ih =>
    apply ih.trans
    rw [a_step (n+1), Nat.cast_succ]
    have hp := a_pos (n+1)
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem Y_lower {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    1 + 3/16 * (-log (1-x)) ≤ Y x := by
  have hp := hx.1
  have ha : |x| < 1 := by rw [abs_of_pos hp]; exact hx.2
  have hs := bounded_series a a_pos a_bound ha
  have ht := (summable_nat_add_iff 1).mpr hs
  have hl := (Real.hasSum_pow_div_log_of_abs_lt_one ha).mul_left (3/16)
  have hz : a 0 = 1 := by norm_num [a, ordinaryHypergeometricCoefficient]
  simp only [Y_series, hs.tsum_eq_zero_add, hz, pow_zero, mul_one]
  apply add_le_add_right
  rw [← hl.tsum_eq]
  apply hl.summable.tsum_le_tsum _ ht
  intro n
  have hh := a_lower n
  have hn : 0 < x^(n+1) := pow_pos hp _
  field_simp
  linarith

end RamanujanPi
