import PolyCert.Deriv
import RamanujanPi.Proof.PolynomialGoal

noncomputable section
namespace RamanujanPi.Weber29.Certificate
open PolyCert PolyCert.CertExpr Filter Topology

def onZ (p : CertExpr) (t : ℝ) := ev t (implicitZ t) p

theorem along_formula (p : CertExpr) :
    alongD partialV (onZ p) =ᶠ[𝓝 0] fun t =>
      24*t*(partialV t*onZ (dx p) t - partialU t*onZ (dy p) t) := by
  filter_upwards [implicit_partial,implicitZ_analytic.eventually_analyticAt] with t ht ha
  have hd := ev_deriv (hasDerivAt_id' t) ha.differentiableAt.hasDerivAt p
  unfold alongD onZ
  rw [hd.deriv,eq_neg_of_add_eq_zero_left ht]
  ring

end RamanujanPi.Weber29.Certificate
#print axioms RamanujanPi.Weber29.Certificate.along_formula
