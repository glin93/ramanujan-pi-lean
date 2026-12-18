import RamanujanPi.Proof.Flux

noncomputable section
namespace RamanujanPi.Weber29
open Set

/-- A differential equation entirely in the product coordinate and Lambert series. -/
def EulerIdentity : Prop := ∀ q ∈ Ioo (0:ℝ) 1, DifferentiableAt ℝ dl q ∧
    8 * lambert q * (q * deriv dl q) - 12 * dl q ^ 2 =
      3 * xq q * (1-xq q) * lambert q ^ 4

theorem flux_of_euler (he : EulerIdentity) : FluxIdentity := by
  intro q hq
  obtain ⟨hd, hg⟩ := he q hq
  have hp := Hpos hq
  have hq0 := hq.1
  have hl := ((Hder hq).pow 3).const_mul 2
  convert! hd.hasDerivAt.div hl (by simp only [Pi.pow_apply]; positivity) using 1
  simp only [weight, Kq, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  rw [← Hsq hq] at hg ⊢
  field_simp
  nlinarith only [hg]

theorem of_euler_product (he : EulerIdentity) (hp : ProductIdentity) : Formula :=
  of_lambert_product (lambert_of_flux (flux_of_euler he)) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_euler_product
