import Mathlib.Analysis.Complex.RealDeriv
import RamanujanPi
import Clausen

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

theorem coeff_cast (n : ℕ) :
    (coeff n : ℂ) = generalizedHypergeometricCoefficient
      (1/4 : ℂ) (3/4) (1/2) 1 1 n := by
  unfold coeff generalizedHypergeometricCoefficient
  simp only [Complex.ofReal_div, Complex.ofReal_mul, poch_cast, Complex.ofReal_pow,
    Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat, ascPochhammer_eval_one]
  field_simp

def H (x : ℝ) : ℂ :=
  ordinaryHypergeometric (1/8 : ℂ) (3/8) 1 (x : ℂ)

theorem clausen_quartic {x : ℝ} (hx : |x| < 1) : H x ^ 2 = (F x : ℂ) := by
  have hn (k : ℕ) : (k : ℂ) ≠ -1 := by
    intro h
    have he := congrArg Complex.re h
    simp at he
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have h := clausen_formula (1/8) (3/8)
    (by convert hn using 1; norm_num)
    (by convert hn using 1; norm_num)
    (z := (x : ℂ)) (by simpa using hx)
  rw [show (1/8 : ℂ) + 3/8 + 1/2 = 1 by norm_num,
    show 2 * (1/8 : ℂ) + 2 * (3/8) = 1 by norm_num,
    show 2 * (1/8 : ℂ) = 1/4 by norm_num,
    show 2 * (3/8 : ℂ) = 3/4 by norm_num,
    show (1/8 : ℂ) + 3/8 = 1/2 by norm_num] at h
  unfold H F
  rw [h, generalizedHypergeometric_eq_tsum, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [Complex.ofReal_mul, Complex.ofReal_pow, coeff_cast, smul_eq_mul]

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
