import CertExpr
import PolynomialGoal

noncomputable section
namespace RamanujanPi.Weber29.CertExpr
open Filter Topology

theorem ev_deriv {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t) (p : CertExpr) :
    HasDerivAt (fun u => ev (x u) (y u) p)
      (ev (x t) (y t) (dx p)*x' + ev (x t) (y t) (dy p)*y') t := by
  induction p with
  | atom c i j =>
    convert! ((hx.pow i).const_mul (c:ℝ)).mul (hy.pow j) using 1
    simp only [dx,dy,ev,Int.cast_mul,Int.cast_natCast,Pi.pow_apply]
    ring
  | add p q hp hq =>
    convert! hp.add hq using 1
    simp only [dx,dy,ev_add]
    ring
  | mul p q hp hq =>
    convert! hp.mul hq using 1
    simp only [dx,dy,ev,ev_add]
    ring

def onZ (p : CertExpr) (t : ℝ) := ev t (implicitZ t) p

theorem along_formula (p : CertExpr) :
    alongD partialV (onZ p) =ᶠ[𝓝 0] fun t =>
      24*t*(partialV t*onZ (dx p) t - partialU t*onZ (dy p) t) := by
  filter_upwards [implicit_partial,implicitZ_analytic.eventually_analyticAt] with t ht ha
  have hd := ev_deriv (hasDerivAt_id' t) ha.differentiableAt.hasDerivAt p
  unfold alongD onZ
  rw [hd.deriv,eq_neg_of_add_eq_zero_left ht]
  ring

end RamanujanPi.Weber29.CertExpr
#print axioms RamanujanPi.Weber29.CertExpr.along_formula
