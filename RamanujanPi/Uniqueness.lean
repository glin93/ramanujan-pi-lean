import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace RamanujanPi
open Set

/-- Uniqueness at the singular endpoint via two applications of the mean value bound. -/
theorem zero_of_flux {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (f d : ℝ → ℂ) (hf : f 0 = 0) (hd : d 0 = 0)
    (df : ∀ x ∈ Icc 0 b, HasDerivAt f (d x) x)
    (flux : ∀ x ∈ Icc 0 b, HasDerivAt
      (fun t : ℝ => (t : ℂ) * (1-t) * d t) (3/16 * f x) x) : f b = 0 := by
  have hc : ContinuousOn f (Icc 0 b) :=
    fun x hx => (df x hx).continuousAt.continuousWithinAt
  obtain ⟨a, ha, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hb) hc.norm
  have hM := norm_nonneg (f a)
  have hflux : ∀ x ∈ Icc 0 b, ‖(x : ℂ) * (1-x) * d x‖ ≤ 3/16 * ‖f a‖ * x := by
    intro x hx
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun t : ℝ => (t : ℂ) * (1-t) * d t)
      (f' := fun t => 3/16 * f t) (C := 3/16 * ‖f a‖)
      (fun y hy => (flux y hy).hasDerivWithinAt)
      (fun y hy => by
        rw [norm_mul]
        norm_num
        have hya : ‖f y‖ ≤ ‖f a‖ := hmax (Ico_subset_Icc_self hy)
        gcongr) x hx
    simpa using h
  have bound : ∀ x ∈ Ico 0 b, ‖d x‖ ≤ ‖f a‖ := by
    intro x hx
    rcases hx.1.eq_or_lt with he|hp
    · simp [← he, hd]
    have h := hflux x (Ico_subset_Icc_self hx)
    rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hp, abs_of_nonneg (by linarith [hx.2] : 0 ≤ 1-x)] at h
    have hl : (1-x)*‖d x‖ ≤ 3/16 * ‖f a‖ := by
      apply le_of_mul_le_mul_left _ hp
      linarith
    nlinarith [mul_nonneg (show 0 ≤ 1/2-x by linarith [hx.2]) (norm_nonneg (d x))]
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun x hx => (df x hx).hasDerivWithinAt) bound a ha
  rw [hf, sub_zero, sub_zero] at h
  have hba : ‖f b‖ ≤ ‖f a‖ := hmax (right_mem_Icc.mpr hb)
  have ha2 : 0 ≤ 1/2-a := by linarith [ha.2]
  exact norm_le_zero_iff.mp (by nlinarith [mul_nonneg hM ha2])

end RamanujanPi
