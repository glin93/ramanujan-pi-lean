import RamanujanPi.Proof.Bridge

noncomputable section
namespace RamanujanPi
open Set

def Yc (w : ℂ) := ordinaryHypergeometric (1/4 : ℂ) (3/4) 1 w
def Q (w : ℂ) := 4*w*(1-w)
def D (w : ℂ) := deriv G (Q w) * (4*(1-2*w))

private theorem nonpole (n : ℕ) : (n : ℂ) ≠ -1 := by
  intro h
  have he := congrArg Complex.re h
  simp at he
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem Yc_analytic {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ Yc w := by
  let p := ordinaryHypergeometricSeries ℂ (1/4 : ℂ) (3/4) 1
  have hr : p.radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn := Nat.cast_nonneg (α := ℝ) n
    refine ⟨?_, ?_, nonpole n⟩ <;> intro h <;> have he := congrArg Complex.re h <;>
      norm_num [Complex.div_re] at he <;> linarith
  have hmem : w ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, hr, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hw
  exact (p.hasFPowerSeriesOnBall (by rw [hr]; norm_num)).analyticAt_of_mem hmem

theorem G_analytic {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ G w := by
  let p := ordinaryHypergeometricSeries ℂ (1/8 : ℂ) (3/8) 1
  have hr : p.radius = 1 := by
    apply ordinaryHypergeometricSeries_radius_eq_one
    intro n
    have hn := Nat.cast_nonneg (α := ℝ) n
    refine ⟨?_, ?_, nonpole n⟩ <;> intro h <;> have he := congrArg Complex.re h <;>
      norm_num [Complex.div_re] at he <;> linarith
  have hmem : w ∈ Metric.eball (0 : ℂ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right, hr, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hw
  exact (p.hasFPowerSeriesOnBall (by rw [hr]; norm_num)).analyticAt_of_mem hmem

theorem dQ (w : ℂ) : HasDerivAt Q (4*(1-2*w)) w := by
  unfold Q
  convert! ((hasDerivAt_id' w).const_mul (4 : ℂ)).mul
    ((hasDerivAt_id' w).const_sub 1) using 1
  ring

theorem Yflux {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (fun u => u*(1-u)*deriv Yc u) (3/16 * Yc w) w := by
  have he := hyper_ode (a := 1/4) (b := 3/4) (by norm_num) (by norm_num) hw
  push_cast at he
  change w*(w-1)*deriv (deriv Yc) w + ((1/4+3/4+1)*w-1)*deriv Yc w +
    1/4*(3/4)*Yc w = 0 at he
  have hi := hasDerivAt_id' w
  convert! (hi.mul (hi.const_sub 1)).mul
    (Yc_analytic hw).deriv.differentiableAt.hasDerivAt using 1
  simp only [Pi.mul_apply]
  linear_combination he

theorem Gflux {w : ℂ} (hw : ‖Q w‖ < 1) :
    HasDerivAt (fun u => u*(1-u)*D u) (3/16 * G (Q w)) w := by
  have he := hyper_ode (a := 1/8) (b := 3/8) (by norm_num) (by norm_num) hw
  push_cast at he
  change Q w*(Q w-1)*deriv (deriv G) (Q w) + ((1/8+3/8+1)*Q w-1)*deriv G (Q w) +
    1/8*(3/8)*G (Q w) = 0 at he
  have hd := (G_analytic hw).deriv.differentiableAt
  have hi := hasDerivAt_id' w
  have hq := ((hi.const_mul 2).const_sub 1).const_mul 4
  convert! (hi.mul (hi.const_sub 1)).mul
    ((hd.hasDerivAt.comp w (dQ w)).mul hq) using 1
  simp only [Pi.mul_apply, Function.comp_apply]
  unfold Q at *
  linear_combination 4 * he

end RamanujanPi

namespace RamanujanPi
open Set

theorem qnorm {x : ℝ} (hx : 0 ≤ x) (hl : x < 1/2) : ‖Q x‖ < 1 := by
  have he : Q x = (arg x : ℂ) := by unfold Q arg; push_cast; rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  unfold arg
  constructor <;> nlinarith

theorem quadratic {b : ℝ} (hb : 0 ≤ b) (hl : b < 1/2) : G (Q b) = Yc b := by
  have hz : ‖(0 : ℂ)‖ < 1 := by simp
  have h1 := hyper_ode (a := 1/8) (b := 3/8) (by norm_num) (by norm_num) hz
  push_cast at h1
  have h2 := hyper_ode (a := 1/4) (b := 3/4) (by norm_num) (by norm_num) hz
  push_cast at h2
  change (0 : ℂ)*(0-1)*deriv (deriv G) 0 + ((1/8+3/8+1)*0-1)*deriv G 0 +
    1/8*(3/8)*G 0 = 0 at h1
  change (0 : ℂ)*(0-1)*deriv (deriv Yc) 0 + ((1/4+3/4+1)*0-1)*deriv Yc 0 +
    1/4*(3/4)*Yc 0 = 0 at h2
  have hg0 : G 0 = 1 := by simp [G]
  have hy0 : Yc 0 = 1 := by simp [Yc]
  have hn (x : ℝ) (hx : x ∈ Icc 0 b) : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx.1]
    linarith [hx.2]
  apply sub_eq_zero.mp
  apply zero_of_flux hb hl.le (fun t => G (Q t) - Yc t) (fun t => D t - deriv Yc t)
  · simp [Q, hg0, hy0]
  · rw [hg0] at h1
    rw [hy0] at h2
    simp [D, Q]
    linear_combination -4 * h1 + h2
  · intro x hx
    have hg := (G_diff (qnorm hx.1 (hx.2.trans_lt hl))).hasDerivAt.comp (x : ℂ) (dQ x)
    exact hg.comp_ofReal.sub (Yc_analytic (hn x hx)).differentiableAt.hasDerivAt.comp_ofReal
  · intro x hx
    simpa only [mul_sub] using ((Gflux (qnorm hx.1 (hx.2.trans_lt hl))).comp_ofReal.fun_sub
      (Yflux (hn x hx)).comp_ofReal)

end RamanujanPi
#print axioms RamanujanPi.quadratic

namespace RamanujanPi


theorem Y_cast (x : ℝ) : (Y x : ℂ) = Yc x := by
  unfold Y Yc
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  have h (u : ℝ) : (((ascPochhammer ℝ n).eval u : ℝ) : ℂ) =
      (ascPochhammer ℂ n).eval (u : ℂ) := poch_cast u n
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv, h, Complex.ofReal_natCast,
    Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

theorem Y_deriv {x : ℝ} (hx : |x| < 1) : HasDerivAt Y (deriv Yc x).re x := by
  have he : Y = fun y : ℝ => (Yc y).re := by
    funext y
    rw [← Y_cast, Complex.ofReal_re]
  rw [he]
  exact (Yc_analytic (w := x) (by simpa using hx)).differentiableAt.hasDerivAt.real_of_complex

theorem square_U {x : ℝ} (hx : 0 ≤ x) (hl : x < 1/2) : U x = Y x ^ 2 := by
  have he : Q x = (arg x : ℂ) := by unfold Q arg; push_cast; rfl
  have hn := qnorm hx hl
  rw [he, Complex.norm_real, Real.norm_eq_abs] at hn
  apply Complex.ofReal_injective
  rw [U, Complex.ofReal_pow, Y_cast, ← quadratic hx hl, he]
  exact (clausen_quartic hn).symm

theorem of_three_identities
    (hw : Real.sqrt 2 * alpha * (1-alpha) *
      (deriv Y alpha * Y (1-alpha) + Y alpha * deriv Y (1-alpha)) = Real.pi⁻¹)
    (hr : Y (1-alpha) = Real.sqrt 29 * Y alpha)
    (hc : alpha * (1-alpha) *
      (deriv Y (1-alpha) - Real.sqrt 29 * deriv Y alpha) = 2206 / 9801 * Y alpha) :
    Formula := by
  refine of_periods Y ?_ ?_ hw hr hc
  · filter_upwards [Ioo_mem_nhds alpha_pos alpha_small] with x hx
    exact square_U hx.1.le hx.2
  · exact (Y_deriv (by rw [abs_of_pos alpha_pos]; linarith [alpha_small])).differentiableAt

end RamanujanPi
#print axioms RamanujanPi.of_three_identities
