import RamanujanPi.Proof.Multiplier
import RamanujanPi.Coordinates

noncomputable section
namespace RamanujanPi.Weber29

theorem center_multiplier :
    M 0 = Real.sqrt 29 ∧ deriv M 0 = 8824 / 3267 := by
  obtain ⟨h,hd⟩ := multiplier_at_center dC0.differentiableAt dV0.differentiableAt
    Mdiff C0 V0 Mpos M_relation
  exact ⟨h, by rw [hd, dV0.deriv, branch_slope]; norm_num⟩

/-- The remaining analytic transformation for the specific implicit branch. -/
def PeriodTransform : Prop := ∀ᶠ h in nhds (0:ℝ), Y (B h) = M h * Y (X h)

theorem of_period_transform (h : PeriodTransform) : Formula :=
  of_local_transformation branch_analytic.differentiableAt branch_center branch_curve
    dC0.differentiableAt dV0.differentiableAt Mdiff C0 V0 dV0.deriv Mpos M_relation
    X0 B0 dX0 dB0 h

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.center_multiplier
#print axioms RamanujanPi.Weber29.of_period_transform
