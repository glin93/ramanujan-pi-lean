import RamanujanPi.Derivative

noncomputable section
namespace RamanujanPi

def arg (t : ℝ) := 4 * t * (1 - t)
def alpha : ℝ := (1 - Real.sqrt (1 - z)) / 2
def U (t : ℝ) := F (arg t)

theorem alpha_spec : arg alpha = z := by
  have h := Real.sq_sqrt (show 0 ≤ 1 - z by norm_num [z])
  unfold arg alpha
  nlinarith

theorem alpha_small : alpha < 1 / 2 := by
  have h := Real.sqrt_pos.mpr (show 0 < 1 - z by norm_num [z])
  unfold alpha
  linarith

theorem alpha_pos : 0 < alpha := by
  have h := alpha_small
  have hp : 0 < arg alpha := by rw [alpha_spec]; norm_num [z]
  unfold arg at hp
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (by linarith : 4 * alpha ≤ 0) (by linarith : 0 ≤ 1 - alpha))) hp

theorem deriv_U {t : ℝ} (ht : |arg t| < 1) :
    deriv U t = deriv F (arg t) * (4 * (1 - 2*t)) := by
  have ha : HasDerivAt arg (4 * (1 - 2*t)) t := by
    unfold arg
    convert! ((hasDerivAt_id' t).const_mul (4 : ℝ)).mul
      ((hasDerivAt_id' t).const_sub 1) using 1
    all_goals first | rfl | ring_nf
  have hf := (hasDerivAt_F ht).differentiableAt.hasDerivAt
  exact (hf.comp t ha).deriv

theorem modular_target : Formula ↔
    Real.pi⁻¹ = (2 * Real.sqrt 2 * 1103 / 9801) * U alpha +
      Real.sqrt 58 * alpha * (1-alpha) * deriv U alpha := by
  have hz : |arg alpha| < 1 := by rw [alpha_spec]; norm_num [z]
  have hs := slope (α := alpha) alpha_spec alpha_small.le
  rw [analytic_target, deriv_U hz, U, alpha_spec]
  have h : Real.sqrt 58 * alpha * (1-alpha) * (4 * (1 - 2*alpha)) =
      2 * Real.sqrt 2 / 9801 * 26390 * z := by
    rw [← hs, ← alpha_spec]
    unfold arg
    all_goals first | rfl | ring_nf
  rw [mul_comm (deriv F z), ← mul_assoc (Real.sqrt 58 * alpha * (1-alpha)), h]
  ring_nf

end RamanujanPi

namespace RamanujanPi

/-- Sufficient period identities. The derivative at the complementary point is
    Y'(1-α), without the minus sign from differentiating the composite. -/
theorem of_periods (Y : ℝ → ℝ)
    (hsq : U =ᶠ[nhds alpha] fun t => Y t ^ 2)
    (hd : DifferentiableAt ℝ Y alpha)
    (hw : Real.sqrt 2 * alpha * (1-alpha) *
      (deriv Y alpha * Y (1-alpha) + Y alpha * deriv Y (1-alpha)) = Real.pi⁻¹)
    (hr : Y (1-alpha) = Real.sqrt 29 * Y alpha)
    (hc : alpha * (1-alpha) *
      (deriv Y (1-alpha) - Real.sqrt 29 * deriv Y alpha) = 2206 / 9801 * Y alpha) :
    Formula := by
  apply modular_target.mpr
  have h58 : Real.sqrt 58 = Real.sqrt 2 * Real.sqrt 29 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hu := ((hd.hasDerivAt.pow 2).congr_of_eventuallyEq hsq).deriv
  rw [← hw, hr, h58, hu, hsq.eq_of_nhds]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  linear_combination Real.sqrt 2 * Y alpha * hc

end RamanujanPi
