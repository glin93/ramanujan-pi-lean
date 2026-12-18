import Mathlib.Analysis.Calculus.Deriv.Pow
import RamanujanPi.Target
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
namespace RamanujanPi

def F (x : ℝ) := ∑' n : ℕ, coeff n * x^n

theorem coeff_bound (n : ℕ) : coeff n ≤ 1 := by
  induction n with
  | zero => simp [coeff, poch]
  | succ n ih => exact (coeff_le n).trans ih

section
variable (coeff : ℕ → ℝ) (coeff_pos : ∀ n, 0 < coeff n) (coeff_bound : ∀ n, coeff n ≤ 1)
include coeff_pos coeff_bound

theorem bounded_series {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => coeff n * x^n) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg x) hx)
  intro n
  rw [norm_mul, Real.norm_eq_abs, abs_of_pos (coeff_pos n), norm_pow, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (coeff_bound n)

theorem bounded_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt (fun x => ∑' n : ℕ, coeff n * x^n) (∑' n : ℕ, coeff n * (n * x^(n-1))) x := by
  obtain ⟨r, hxr, hr⟩ := exists_between hx
  have hr0 : 0 < r := lt_of_le_of_lt (abs_nonneg x) hxr
  have hu : Summable (fun n : ℕ => (n : ℝ) * r^n / r) := by
    simpa using (summable_pow_mul_geometric_of_norm_lt_one 1
      (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr0])).div_const r
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => coeff n * y^n)
    (g' := fun n y => coeff n * (n * y^(n-1))) hu
    (isOpen_Ioo (a := -r) (b := r)) isPreconnected_Ioo ?_ ?_
    (abs_lt.mp hxr) (bounded_series coeff coeff_pos coeff_bound hx) (abs_lt.mp hxr)
  · intro n y _
    exact (hasDerivAt_pow n y).const_mul _
  · intro n y hy
    have h := (abs_lt.mpr hy).le
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (coeff_pos n), norm_mul,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n), norm_pow, Real.norm_eq_abs]
    apply le_trans (mul_le_of_le_one_left (by positivity) (coeff_bound n))
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ r, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (by positivity)

end

theorem series_summable {x : ℝ} (hx : |x| < 1) :
    Summable (fun n : ℕ => coeff n * x^n) :=
  bounded_series coeff coeff_pos coeff_bound hx

theorem hasDerivAt_F {x : ℝ} (hx : |x| < 1) :
    HasDerivAt F (∑' n : ℕ, coeff n * (n * x^(n-1))) x :=
  bounded_deriv coeff coeff_pos coeff_bound hx

theorem euler_moment {x : ℝ} (hx : |x| < 1) :
    x * deriv F x = ∑' n : ℕ, (n : ℝ) * (coeff n * x^n) := by
  rw [(hasDerivAt_F hx).deriv, ← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp
  | succ n => rw [Nat.succ_sub_one, pow_succ]; ring

theorem analytic_target : Formula ↔
    Real.pi⁻¹ = 2 * Real.sqrt 2 / 9801 * (1103 * F z + 26390 * (z * deriv F z)) := by
  rw [euler_moment (by norm_num [z] : |z| < 1)]
  exact moments

end RamanujanPi
