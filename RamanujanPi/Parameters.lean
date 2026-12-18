import RamanujanPi.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section
namespace RamanujanPi

/-- On the small branch of 4α(1-α) = z, the multiplier for n is forced. -/
theorem slope {α : ℝ} (h : 4 * α * (1 - α) = z) (ha : α ≤ 1/2) :
    Real.sqrt 58 * (1 - 2 * α) = 2 * Real.sqrt 2 / 9801 * 26390 := by
  have he : (1 - 2 * α)^2 = 1 - z := by rw [← h]; ring
  have hsq : (Real.sqrt 58 * (1 - 2 * α))^2 =
      (2 * Real.sqrt 2 / 9801 * 26390)^2 := by
    rw [mul_pow, he, Real.sq_sqrt (by norm_num), mul_pow, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num [z]
  have hp : 0 ≤ 1 - 2 * α := by linarith
  exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq

end RamanujanPi
