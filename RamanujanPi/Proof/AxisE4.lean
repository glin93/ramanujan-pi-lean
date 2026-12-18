import RamanujanPi.Proof.RamanujanD
import RamanujanPi.Proof.AxisE2
noncomputable section
namespace RamanujanPi.Weber29
open Set ModularForm EisensteinSeries Complex ArithmeticFunction
open scoped ArithmeticFunction.sigma

theorem eis4_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    E₄ (axis q hq) = (eis4 q : ℂ) := by
  rw [E₄, q_expansion_bernoulli _ ⟨2,rfl⟩, axis_exp hq]
  norm_num [show bernoulli 4 = -1 / 30 by decide +kernel, eis4, ofReal_tsum]

/-- The two polynomial identities evaluated on the imaginary axis. -/
def AxisIdentities : Prop := ∀ q, ∀ hq : q ∈ Ioo (0:ℝ) 1,
  let z := axis q hq
  let w := axis (q^2) (sq_mem hq)
  E₄ z + 4*E₄ w = 5 * (2*E2 w - E2 z)^2 ∧
  (E₄ z - E₄ w)*discriminant z = 16*(16*E₄ w - E₄ z)*discriminant w

theorem poly_of_axis (h : AxisIdentities) : PolyLevel eis4 := by
  intro q hq
  have hh := h q hq
  dsimp only at hh
  rw [← lambert_eq_E2 hq, eis4_eq, eis4_eq] at hh
  exact ⟨by exact_mod_cast hh.1, hh.2⟩

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.eis4_eq
#print axioms RamanujanPi.Weber29.poly_of_axis

namespace RamanujanPi.Weber29

theorem of_axis_half (hd : RamanujanD eis4) (ha : AxisIdentities)
    (hp : HalfProduct) : Formula := of_poly_half hd (poly_of_axis ha) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_axis_half

namespace RamanujanPi.Weber29
theorem of_axis_product (ha : AxisIdentities) (hp : HalfProduct) : Formula :=
  of_axis_half ramanujanD_eis4 ha hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_axis_product
