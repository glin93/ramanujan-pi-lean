import RamanujanPi.Curve
import Mathlib.Analysis.Calculus.ImplicitContDiff

noncomputable section
namespace RamanujanPi.Weber29
open Filter Topology

private def eqn (p : ℝ × ℝ) := curve p.2 p.1 / 35228505312

set_option maxHeartbeats 1500000 in
private theorem smooth : ContDiffAt ℝ ⊤ eqn (2,5) := by
  unfold eqn curve
  fun_prop

private theorem regular :
    ((fderiv ℝ eqn (2,5)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
  have ha : DifferentiableAt ℝ (fun x => leftFactor x 2) 5 := by
    unfold leftFactor
    fun_prop
  have hd : HasDerivAt (fun x => eqn (2,x)) 1 5 := by
    have he : (fun x => eqn (2,x)) =
        fun x => (x-5)*leftFactor x 2 / 35228505312 := by
      funext x
      simp [eqn, factor]
    rw [he]
    convert! (((hasDerivAt_id' (5:ℝ)).sub_const 5).mul ha.hasDerivAt).div_const
      35228505312 using 1
    norm_num [left_value]
  have hi : HasFDerivAt (fun x : ℝ => ((2:ℝ),x)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 5 := by
    exact (hasFDerivAt_const (𝕜 := ℝ) (2:ℝ) (5:ℝ)).prodMk (hasFDerivAt_id _)
  have h := hd.hasFDerivAt.unique ((smooth.differentiableAt (by simp)).hasFDerivAt.comp 5 hi)
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, by rw [← h]; ext; simp⟩

def branch := smooth.implicitFunction (by simp) regular

theorem branch_center : branch 2 = 5 :=
  smooth.implicitFunction_apply_self (by simp) regular

theorem branch_analytic : AnalyticAt ℝ branch 2 :=
  (smooth.contDiffAt_implicitFunction (by simp) regular).analyticAt

theorem branch_curve : ∀ᶠ t in 𝓝 (2:ℝ), curve (branch t) t = 0 := by
  filter_upwards [smooth.eventually_apply_implicitFunction (by simp) regular] with t ht
  change curve (branch t) t / 35228505312 = curve 5 2 / 35228505312 at ht
  simpa [root] using ht

theorem branch_unique : ∀ᶠ p : ℝ × ℝ in 𝓝 (2,5), curve p.2 p.1 = 0 ↔ branch p.1 = p.2 := by
  filter_upwards [smooth.eventually_apply_eq_iff_implicitFunction (by simp) regular] with p hp
  simpa [eqn, root, branch] using hp

theorem branch_slope : deriv branch 2 = 1103/3267 :=
  tangent branch_analytic.differentiableAt branch_center branch_curve

end RamanujanPi.Weber29
