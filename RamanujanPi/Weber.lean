import RamanujanPi.Pullback

noncomputable section
namespace RamanujanPi

def unit29 := (Real.sqrt 29 - 5) / 2
def Z2 (x : ℝ) := -256*x / (x-64)^2

theorem unit29_pos : 0 < unit29 := by
  unfold unit29
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29), Real.sqrt_nonneg 29]

theorem unit29_sq : unit29^2 = 1 - 5 * unit29 := by
  unfold unit29
  linear_combination (1/4) * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)

theorem unit29_six : unit29^6 = 9801 - 1820 * Real.sqrt 29 := by
  have h : unit29^6 = 701 - 3640 * unit29 := by
    linear_combination (unit29^4 - 5*unit29^3 + 26*unit29^2 - 135*unit29 + 701) * unit29_sq
  rw [h, unit29]
  ring

theorem unit29_twelve : 1 + unit29^12 = 19602 * unit29^6 := by
  rw [show unit29^12 = (unit29^6)^2 by ring, unit29_six]
  linear_combination 1820^2 * Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)

theorem alpha_radical : alpha = 1/2 - 910/9801 * Real.sqrt 29 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)
  have hp : 0 < 1820 / 9801 * Real.sqrt 29 := by positivity
  have he : Real.sqrt (1-z) = 1820 / 9801 * Real.sqrt 29 := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos hp).2
    unfold z
    linear_combination (1820/9801)^2 * h
  rw [alpha, he]
  ring

theorem alpha_unit : alpha = unit29^12 / (1 + unit29^12) := by
  have hp := unit29_pos
  rw [eq_div_iff (by positivity), unit29_twelve, show unit29^12 = (unit29^6)^2 by ring,
    unit29_six, alpha_radical]
  ring

theorem weber_normalization : Z2 (-64 * unit29^12) = z := by
  rw [← alpha_spec, arg, alpha_unit, Z2]
  have hp := unit29_pos
  rw [show -64 * unit29^12 - 64 = -64 * (1 + unit29^12) by ring, mul_pow]
  field_simp
  ring

end RamanujanPi
