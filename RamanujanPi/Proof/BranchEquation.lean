import RamanujanPi.Proof.BranchJets

noncomputable section
namespace RamanujanPi.Weber29
open Filter Topology Set

def pot29 (t : ℝ) := 216*t/(1+t)^2
def BranchEquation : Prop := ∀ᶠ t in 𝓝 (0:ℝ),
  pot29 t + 24*t*deriv J29 t = J29 t^2/2 +
    pot29 (t^29*implicitZ t^24)*H29 t^2

variable {q : ℝ}

theorem candidateY_deriv (hq : q ∈ Ioo (0:ℝ) 1)
    (hz : AnalyticAt ℝ implicitZ (tau29 q)) (hn : implicitZ (tau29 q) ≠ 0) :
    HasDerivAt candidateY (candidateY q * candidateK q / q) q := by
  have hp := hq.1
  have hd := hz.differentiableAt.hasDerivAt.comp (h := tau29) q (tau_deriv hq)
  convert! ((root_deriv hq).pow 29).mul hd using 1
  change rootU q^29 * implicitZ (tau29 q) * candidateK q / q = _
  simp only [candidateK,H29,Pi.pow_apply,Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub]
  field_simp

theorem candidateK_deriv (hq : q ∈ Ioo (0:ℝ) 1)
    (ha : AnalyticAt ℝ H29 (tau29 q)) (hn : H29 (tau29 q) ≠ 0) :
    HasDerivAt candidateK (candidateK q * candidateM q / q) q := by
  have hp := hq.1
  have hd := ha.differentiableAt.hasDerivAt.comp (h := tau29) q (tau_deriv hq)
  convert! (speed_deriv hq).mul hd using 1
  simp only [candidateK,candidateM,J29,Function.comp_apply]
  field_simp

theorem candidateM_deriv (hq : q ∈ Ioo (0:ℝ) 1) (ha : AnalyticAt ℝ J29 (tau29 q))
    (he : pot29 (tau29 q) + 24*tau29 q*deriv J29 (tau29 q) = J29 (tau29 q)^2/2 +
      pot29 (tau29 q^29*implicitZ (tau29 q)^24)*H29 (tau29 q)^2) :
    HasDerivAt candidateM
      ((candidateM q^2/2 + potential (candidateY q)*candidateK q^2)/q) q := by
  have hp := hq.1
  have hd := ha.differentiableAt.hasDerivAt.comp (h := tau29) q (tau_deriv hq)
  have hv : potential (candidateY q) = pot29 (tau29 q^29*implicitZ (tau29 q)^24) := by
    unfold potential candidateY pot29 tau29
    rw [mul_pow,pow_right_comm (rootU q) 29 24]
  convert! (accel_deriv hq).add ((speed_deriv hq).mul hd) using 1
  rw [hv,show potential (rootU q) = pot29 (tau29 q) from rfl]
  simp only [candidateM,candidateK,Function.comp_apply]
  linear_combination -(speed q^2/q)*he

theorem of_branch_equation (he : BranchEquation) : Formula := by
  apply of_curve_solution (y := candidateY) (k := candidateK) (m := candidateM) _ candidate_curve
  refine ⟨?_,candidate_limit,candidateK_limit,candidateM_limit⟩
  have hz := implicitZ_analytic.continuousAt.eventually_ne
    (show implicitZ 0 ≠ 0 by rw [implicitZ_zero]; norm_num)
  have hh := H29_analytic.continuousAt.eventually_ne (show H29 0 ≠ 0 by rw [H29_zero]; norm_num)
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1),candidate_pos,
    tau_limit.eventually implicitZ_analytic.eventually_analyticAt,
    tau_limit.eventually H29_analytic.eventually_analyticAt,
    tau_limit.eventually J29_analytic.eventually_analyticAt,
    tau_limit.eventually hz,tau_limit.eventually hh,tau_limit.eventually he]
    with q hq hp h1 h2 h3 hn1 hn2 h
  exact ⟨hp,candidateY_deriv hq h1 hn1,candidateK_deriv hq h2 hn2,candidateM_deriv hq h3 h⟩

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_branch_equation
