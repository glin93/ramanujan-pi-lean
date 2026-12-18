import Mathlib.Analysis.Complex.RealDeriv
import RamanujanPi.Core
import RamanujanPi.Clausen
import RamanujanPi.Gauss

noncomputable section
namespace RamanujanPi

theorem poch_cast (x : ℝ) (n : ℕ) :
    (poch x n : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ) := by
  unfold poch
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast
    rfl

def H (x : ℝ) : ℂ :=
  ordinaryHypergeometric (1/8 : ℂ) (3/8) 1 (x : ℂ)

theorem clausen_quartic {x : ℝ} (hx : |x| < 1) : H x ^ 2 = (F x : ℂ) := by
  have he : H x = ((∑' k, eighth k * x^k : ℝ) : ℂ) := by
    unfold H
    rw [ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
    apply tsum_congr
    intro n
    have h (u : ℝ) : (((ascPochhammer ℝ n).eval u : ℝ) : ℂ) =
        (ascPochhammer ℂ n).eval (u : ℂ) := poch_cast u n
    simp only [eighth, ordinaryHypergeometricCoefficient, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_inv, h, Complex.ofReal_natCast,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [he, ← Complex.ofReal_pow, clausen_real hx]

end RamanujanPi
#print axioms RamanujanPi.clausen_quartic

namespace RamanujanPi

def G (w : ℂ) := ordinaryHypergeometric (1/8 : ℂ) (3/8) 1 w

theorem G_diff {w : ℂ} (hw : ‖w‖ < 1) : DifferentiableAt ℂ G w := by
  let p := ordinaryHypergeometricSeries ℂ (1/8 : ℂ) (3/8) 1
  have hr : p.radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn := Nat.cast_nonneg (α := ℝ) n
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg Complex.re h <;>
      norm_num [Complex.div_re] at he <;> linarith
  have hmem : w ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, hr]
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr hw
  exact ((p.hasFPowerSeriesOnBall (by rw [hr]; norm_num)).analyticAt_of_mem hmem).differentiableAt

theorem deriv_clausen {x : ℝ} (hx : |x| < 1) :
    deriv F x = (2 * G x * deriv G x).re := by
  have hd := (G_diff (w := (x : ℂ)) (by simpa using hx)).hasDerivAt.pow 2
  have he : F =ᶠ[nhds x] (fun y : ℝ => (G y ^ 2).re) := by
    filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds hx] with y hy
    change F y = (H y ^ 2).re
    rw [clausen_quartic hy, Complex.ofReal_re]
  simpa using (hd.real_of_complex.congr_of_eventuallyEq he).deriv

theorem quartic_target : Formula ↔
    Real.pi⁻¹ = 2 * Real.sqrt 2 / 9801 *
      (1103 * (G z ^ 2).re + 26390 * (z * (2 * G z * deriv G z).re)) := by
  have hz : |z| < 1 := by norm_num [z]
  have hv : (G z ^ 2).re = F z := congrArg Complex.re (clausen_quartic hz)
  rw [analytic_target, hv, deriv_clausen hz]

end RamanujanPi
#print axioms RamanujanPi.quartic_target
