import RamanujanPi.Proof.Reduction
import RamanujanPi.Velocity

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

def R (x : ℝ) := Y (1-x) / Y x

theorem period_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < Y x := by
  have hx0 := hx.1
  have hs := bounded_series a a_pos a_bound (x := x)
    (by rw [abs_of_pos hx0]; exact hx.2)
  rw [Y_series]
  exact hs.tsum_pos (fun n => (mul_pos (a_pos n) (pow_pos hx0 n)).le) 0
    (mul_pos (a_pos 0) (pow_pos hx0 0))

theorem dR {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    HasDerivAt R (-Real.pi⁻¹ / (Real.sqrt 2 * x * (1-x) * Y x ^ 2)) x := by
  have h1 : 0 < 1-x := sub_pos.mpr hx.2
  have h0 := hx.1
  have hy := period_pos hx
  have hb : 1-x ∈ Ioo (0:ℝ) 1 := ⟨h1, by linarith⟩
  convert! ((Yd hb).comp x ((hasDerivAt_id' x).const_sub 1)).div (Yd hx) hy.ne' using 1
  rw [← wronskian hx]
  simp only [Function.comp_apply]
  field_simp
  ring

theorem inside_X (t : ℝ) : X t ∈ Ioo (0:ℝ) 1 := by
  have hp := S_pos t
  unfold X
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem inside_B (t : ℝ) : B t ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (inside_X (-t)).2, sub_lt_self _ (inside_X (-t)).1⟩

theorem dR_path {Z : ℝ → ℝ} {h u : ℝ} (hz : Z h ∈ Ioo (0:ℝ) 1)
    (hd : HasDerivAt Z (12 * Z h * (1-Z h) * (u / C h)) h) :
    HasDerivAt (fun t => R (Z t))
      ((-12 * Real.pi⁻¹ / (Real.sqrt 2 * C h)) * (u / Y (Z h)^2)) h := by
  have hz0 := hz.1
  have hz1 := sub_pos.mpr hz.2
  have hc := C_pos h
  have hy := period_pos hz
  convert! (dR hz).comp h hd using 1
  field_simp

def RatioTransform : Prop := ∀ᶠ t in 𝓝 (0:ℝ), R (X t) = 29 * R (B t)

theorem period_of_ratio (hr : RatioTransform) : PeriodTransform := by
  have hd := D_smooth.eventually_analyticAt
  have hn : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℝ))
  unfold RatioTransform at hr
  filter_upwards [eventually_eventually_nhds.mpr hr, hd, hn.eventually hd,
    M_relation, signs, Mdiff.continuousAt.eventually (lt_mem_nhds Mpos)] with h he hx hb hm hs hp
  have hX := dR_path (inside_X h) (dX hx.differentiableAt)
  have hB := dR_path (inside_B h) (dB hb.differentiableAt)
  have hu := hX.unique ((hB.const_mul 29).congr_of_eventuallyEq he)
  have hk : -12 * Real.pi⁻¹ / (Real.sqrt 2 * C h) ≠ 0 := by
    have := C_pos h
    exact div_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero Real.pi_ne_zero)) (by positivity)
  rw [mul_left_comm (29:ℝ)] at hu
  have ht := mul_left_cancel₀ hk hu
  have px := period_pos (inside_X h)
  have pb := period_pos (inside_B h)
  have hm0 := hs.2
  apply (sq_eq_sq₀ pb.le (mul_pos hp px).le).mp
  rw [mul_pow]
  field_simp at ht
  apply mul_left_cancel₀ hm0.ne'
  linear_combination ht - Y (X h)^2 * hm

theorem of_ratio (hr : RatioTransform) : Formula :=
  of_period_transform (period_of_ratio hr)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_ratio
