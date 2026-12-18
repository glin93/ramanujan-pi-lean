import RamanujanPi.Proof.Wronskian
import RamanujanPi.Curve

noncomputable section
namespace RamanujanPi.Weber29

theorem multiplier_at_center {c v M : ℝ → ℝ}
    (hc : DifferentiableAt ℝ c 0) (hv : DifferentiableAt ℝ v 0)
    (hm : DifferentiableAt ℝ M 0) (hc0 : c 0 = Real.sqrt 29)
    (hv0 : v 0 = 0) (hp : 0 < M 0)
    (h : ∀ᶠ t in nhds (0:ℝ), (c t-v t)*M t^2 = 29*(c t+v t)) :
    M 0 = Real.sqrt 29 ∧ deriv M 0 = deriv v 0 := by
  have h0 := h.self_of_nhds
  rw [hc0, hv0, sub_zero, add_zero, mul_comm (29:ℝ)] at h0
  have hs : (Real.sqrt 29)^2 = 29 := Real.sq_sqrt (by norm_num)
  have he : M 0 = Real.sqrt 29 :=
    (sq_eq_sq₀ hp.le (by positivity)).mp ((mul_left_cancel₀ (by positivity) h0).trans hs.symm)
  refine ⟨he, ?_⟩
  have hl := (hc.hasDerivAt.sub hv.hasDerivAt).mul (hm.hasDerivAt.pow 2)
  have hr := (hc.hasDerivAt.add hv.hasDerivAt).const_mul 29
  have hu := hl.unique (hr.congr_of_eventuallyEq h)
  simp only [Pi.pow_apply, Pi.sub_apply, hc0, hv0, he, Nat.cast_ofNat, Nat.reduceSub, pow_one, hs] at hu
  linear_combination hu / 58 - deriv M 0 / 29 * hs

theorem of_local_transformation {c v M X B f : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 2) (hf0 : f 2 = 5)
    (hcurve : ∀ᶠ t in nhds (2:ℝ), curve (f t) t = 0)
    (hc : DifferentiableAt ℝ c 0) (hv : DifferentiableAt ℝ v 0)
    (hm : DifferentiableAt ℝ M 0) (hc0 : c 0 = Real.sqrt 29)
    (hv0 : v 0 = 0) (hv' : deriv v 0 = 8 * deriv f 2) (hp : 0 < M 0)
    (hmul : ∀ᶠ t in nhds (0:ℝ), (c t-v t)*M t^2 = 29*(c t+v t))
    (hx : X 0 = alpha) (hb : B 0 = 1-alpha)
    (hdx : HasDerivAt X (12 * alpha * (1-alpha)) 0)
    (hdb : HasDerivAt B (12 * alpha * (1-alpha)) 0)
    (ht : ∀ᶠ t in nhds (0:ℝ), Y (B t) = M t * Y (X t)) :
    Formula := by
  obtain ⟨hm0, hd⟩ := multiplier_at_center hc hv hm hc0 hv0 hp hmul
  have h1 := ht.self_of_nhds
  rw [hx, hb, hm0] at h1
  apply of_modular_values h1
  have hxa := Yd (x := X 0) (by rw [hx]; exact ⟨alpha_pos, by linarith [alpha_small]⟩)
  have hba := Yd (x := B 0) (by rw [hb]; exact ⟨by linarith [alpha_small], by linarith [alpha_pos]⟩)
  have hl := hba.comp 0 hdb
  have hr := hm.hasDerivAt.mul (hxa.comp 0 hdx)
  have hu := hl.unique (hr.congr_of_eventuallyEq ht)
  simp only [Function.comp_apply, hx, hb, hm0, hd, hv', tangent hf hf0 hcurve] at hu
  linear_combination hu / 12

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_local_transformation
