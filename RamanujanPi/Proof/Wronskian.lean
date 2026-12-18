import RamanujanPi.Proof.Quadratic

noncomputable section
namespace RamanujanPi
open Set

def P (x : ℝ) := x * (1-x) * deriv Y x
def W (x : ℝ) := P x * Y (1-x) + Y x * P (1-x)

theorem Yd {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt Y (deriv Y x) x :=
  (Y_deriv (by rw [abs_of_pos hx.1]; exact hx.2)).differentiableAt.hasDerivAt

theorem Pd {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt P (3/16 * Y x) x := by
  have hn : ‖(x : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx.1]
    exact hx.2
  have h := (Yflux hn).real_of_complex
  have he : P =ᶠ[nhds x] fun t : ℝ => ((t : ℂ)*(1-t)*deriv Yc t).re := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
    have ha : |t| < 1 := by rw [abs_of_pos ht.1]; exact ht.2
    rw [P, (Y_deriv ha).deriv]
    simp [Complex.mul_re, Complex.mul_im]
  have hh := h.congr_of_eventuallyEq he
  rw [← Y_cast] at hh
  simpa [Complex.mul_re, Complex.div_re] using hh

theorem Wd {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt W 0 x := by
  have hb : 1-x ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hi := (hasDerivAt_id' x).const_sub 1
  convert! ((Pd hx).mul ((Yd hb).comp x hi)).add
    ((Yd hx).mul ((Pd hb).comp x hi)) using 1
  simp only [Function.comp_apply, P]
  ring

theorem W_constant {x y : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) :
    W x = W y :=
  isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun _ ht => (Wd ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (Wd ht).deriv) hx hy

theorem W_mid :
    Real.sqrt 2 * alpha * (1-alpha) *
      (deriv Y alpha * Y (1-alpha) + Y alpha * deriv Y (1-alpha)) =
    Real.sqrt 2 / 2 * Y (1/2) * deriv Y (1/2) := by
  have hm := W_constant (x := alpha) (y := 1/2)
    ⟨alpha_pos, by linarith [alpha_small]⟩ ⟨by norm_num, by norm_num⟩
  unfold W P at hm
  rw [show (1:ℝ)-1/2 = 1/2 by norm_num] at hm
  linear_combination Real.sqrt 2 * hm

end RamanujanPi
#print axioms RamanujanPi.W_mid

namespace RamanujanPi
open Filter Topology Set

theorem Yprime_cont_zero : ContinuousAt (deriv Y) 0 := by
  have hc : ContinuousAt (fun x : ℝ => (deriv Yc x).re) 0 := by
    have ha := (Yc_analytic (w := ((0:ℝ):ℂ)) (by simp)).deriv.continuousAt
    exact Complex.continuous_re.continuousAt.comp (ha.comp Complex.continuous_ofReal.continuousAt)
  apply hc.congr
  filter_upwards [isOpen_lt continuous_abs continuous_const |>.mem_nhds
    (by norm_num : |(0:ℝ)| < 1)] with x hx
  exact (Y_deriv hx).deriv.symm

theorem W_limit : Tendsto W (𝓝[<] 1) (𝓝 (1 / (Real.sqrt 2 * Real.pi))) := by
  have h : Tendsto (fun x : ℝ => x) (𝓝[<] 1) (𝓝 1) := nhdsWithin_le_nhds
  have ht : Tendsto (fun x : ℝ => 1-x) (𝓝[<] 1) (𝓝 0) := by
    simpa using h.const_sub 1
  have hy := (Y_deriv (by norm_num : |(0:ℝ)| < 1)).continuousAt.tendsto.comp ht
  have hd := Yprime_cont_zero.tendsto.comp ht
  have he := (P_limit.mul hy).add ((Y_limit.mul h).mul hd)
  have hz : Y 0 = 1 := by simp [Y]
  rw [hz, mul_one, zero_mul, zero_mul, add_zero] at he
  refine he.congr' (Eventually.of_forall fun x => ?_)
  simp only [Function.comp_apply, W, P]
  ring

theorem wronskian {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    Real.sqrt 2 * t * (1-t) * (deriv Y t * Y (1-t) + Y t * deriv Y (1-t)) =
      Real.pi⁻¹ := by
  have he : Tendsto W (𝓝[<] 1) (𝓝 (W t)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with x hx hp
    exact W_constant ht ⟨hp,hx⟩
  have hv := tendsto_nhds_unique he W_limit
  calc
    _ = Real.sqrt 2 * W t := by unfold W P; ring
    _ = _ := by rw [hv]; field_simp

theorem of_modular_values
    (hr : Y (1-alpha) = Real.sqrt 29 * Y alpha)
    (hc : alpha * (1-alpha) *
      (deriv Y (1-alpha) - Real.sqrt 29 * deriv Y alpha) = 2206 / 9801 * Y alpha) :
    Formula :=
  of_three_identities (wronskian ⟨alpha_pos, by linarith [alpha_small]⟩) hr hc

end RamanujanPi
#print axioms RamanujanPi.wronskian
#print axioms RamanujanPi.of_modular_values
