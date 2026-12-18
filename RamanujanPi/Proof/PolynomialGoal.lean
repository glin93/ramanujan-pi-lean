import RamanujanPi.Proof.Clear29

noncomputable section
namespace RamanujanPi.Weber29
open Filter Topology

def planeB (p : ℝ × ℝ) := branchXY p.1 p.2
def partialU (t : ℝ) := fderiv ℝ planeB (t,implicitZ t) (1,0)
def partialV (t : ℝ) := fderiv ℝ planeB (t,implicitZ t) (0,1)
def polyP (t : ℝ) := implicitZ t * partialV t
def polyN (t : ℝ) := 29*polyP t - 24*t*partialU t

set_option maxHeartbeats 2000000 in
theorem plane_analytic (p : ℝ × ℝ) : AnalyticAt ℝ planeB p := by
  apply ContDiffAt.analyticAt
  unfold planeB branchXY
  fun_prop

theorem partialV_analytic : AnalyticAt ℝ partialV 0 := by
  have ha : AnalyticAt ℝ (fun t => (t,implicitZ t)) 0 :=
    analyticAt_id.prod implicitZ_analytic
  have hb := (plane_analytic (0,implicitZ 0)).fderiv.comp
    (f := fun t => (t,implicitZ t)) ha
  exact ((ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)).analyticAt _).comp hb

theorem partialV_zero : partialV 0 = -128 := by
  have hi := (hasDerivAt_const (implicitZ 0) (0:ℝ)).prodMk (hasDerivAt_id' (implicitZ 0))
  have hd := (plane_analytic (0,implicitZ 0)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun z : ℝ => ((0:ℝ),z)) (implicitZ 0) hi
  exact hd.unique (branchXY_regular _)

theorem implicit_partial :
    ∀ᶠ t in 𝓝 (0:ℝ), partialU t + deriv implicitZ t * partialV t = 0 := by
  have he : (fun _ : ℝ => (0:ℝ)) =ᶠ[𝓝 0] planeB ∘ (fun t => (t,implicitZ t)) :=
    implicitZ_curve.mono fun _ h => h.symm
  filter_upwards [he.eventuallyEq_nhds,implicitZ_analytic.eventually_analyticAt] with t ht ha
  have hi := (hasDerivAt_id' t).prodMk ha.differentiableAt.hasDerivAt
  have hd := (plane_analytic (t,implicitZ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun x => (x,implicitZ x)) t hi
  have hh := (hd.congr_of_eventuallyEq ht).unique (hasDerivAt_const t (0:ℝ))
  rw [show ((1:ℝ),deriv implicitZ t) = (1,0) + deriv implicitZ t • ((0,1) : ℝ × ℝ)
    by ext <;> simp, map_add, map_smul, smul_eq_mul] at hh
  exact hh

theorem polyN_eq : polyN =ᶠ[𝓝 0] fun t => H29 t * polyP t := by
  have hz := implicitZ_analytic.continuousAt.eventually_ne
    (show implicitZ 0 ≠ 0 by rw [implicitZ_zero]; norm_num)
  filter_upwards [implicit_partial,hz] with t ht hn
  unfold polyN H29 polyP
  rw [eq_neg_of_add_eq_zero_left ht]
  field_simp
  ring

theorem of_polynomial_goal (hr : Residue29 partialV polyN polyP) : Formula := by
  have hv : partialV 0 ≠ 0 := by rw [partialV_zero]; norm_num
  have hp : polyP 0 ≠ 0 := by rw [polyP,implicitZ_zero,partialV_zero]; norm_num
  exact of_branch_equation (branch_of_residue partialV_analytic
    (implicitZ_analytic.mul partialV_analytic) hv hp polyN_eq hr)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_polynomial_goal
