import RamanujanPi.Proof.Euler

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

/-- First-order equations with an auxiliary function intended to be E₂(q). -/
def FirstOrder (A : ℝ → ℝ) : Prop := ∀ q ∈ Ioo (0:ℝ) 1,
  HasDerivAt A ((A q ^ 2 - (1 + 3*xq q)*lambert q ^ 2)/(12*q)) q ∧
  dl q = (A q * lambert q + (3*xq q - 1)*lambert q ^ 2)/6

theorem euler_of_system {A : ℝ → ℝ} (hs : FirstOrder A) : EulerIdentity := by
  intro q hq
  have hp := hq.1
  have hl : HasDerivAt lambert (dl q / q) q := by
    rw [dl, mul_div_cancel_left₀ _ hp.ne']
    exact (lambert_deriv (by rw [abs_of_pos hp]; exact hq.2)).differentiableAt.hasDerivAt
  have he : dl =ᶠ[𝓝 q] fun t => (A t * lambert t + (3*xq t - 1)*lambert t ^ 2)/6 := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht using (hs t ht).2
  have hd := ((((hs q hq).1.mul hl).add ((((dxq hq).const_mul 3).sub_const 1).mul
    (hl.pow 2))).div_const 6).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, (hs q hq).2]
  simp only [Pi.pow_apply]
  field_simp
  ring

theorem of_system_product {A : ℝ → ℝ} (hs : FirstOrder A) (hp : ProductIdentity) :
    Formula := of_euler_product (euler_of_system hs) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_system_product
