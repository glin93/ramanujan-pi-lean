import RamanujanPi.Proof.CertBridge

noncomputable section
open PolyCert
namespace RamanujanPi.Weber29.Certificate
open CertExpr Filter Topology

theorem eval_residual (t : ℝ) :
    onZ residual t = cleared29 t (t^29 * implicitZ t^24) (onZ V t) (onZ N t)
      (onZ A t) (onZ C t) (onZ (D A) t) (onZ (D C) t) := by
  simp only [residual,T2,S2,S,at_add,at_sub,at_mul,at_atom,cleared29]
  push_cast
  ring

theorem residue : Residue29 partialV polyN polyP := by
  filter_upwards [implicitZ_curve,eval_A,eval_DA,eval_D C] with t ht ha hda hdc
  have h : onZ residual t = 0 := by
    rw [onZ,identity,eval_B,ht,zero_mul]
  rw [eval_residual,eval_V,eval_N,ha,hda,hdc,eval_C] at h
  exact h

end RamanujanPi.Weber29.Certificate

/-- Ramanujan's 1103 series, with convergence included in the conclusion. -/
theorem ramanujan_1103 : RamanujanPi.Formula :=
  RamanujanPi.Weber29.of_polynomial_goal RamanujanPi.Weber29.Certificate.residue

theorem ramanujan_1103_textbook :
    Real.pi⁻¹ = (2 * Real.sqrt 2 / 9801) * ∑' n, RamanujanPi.term n :=
  RamanujanPi.textbook_form.mp ramanujan_1103

#print axioms ramanujan_1103
#print axioms ramanujan_1103_textbook
