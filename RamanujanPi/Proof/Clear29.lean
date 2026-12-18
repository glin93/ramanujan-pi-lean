import RamanujanPi.Proof.BranchEquation

noncomputable section
namespace RamanujanPi.Weber29
open Filter Topology

def cleared29 (t s V N A C DA DC : ℝ) :=
  432*t*V*C^2*(1+s)^2 + 2*(1+t)^2*(1+s)^2*(DA*C-A*DC) -
    (1+t)^2*(1+s)^2*V*A^2 - 432*s*(1+t)^2*V^3*N^4

set_option maxHeartbeats 1000000 in
theorem clear_ratio29 {t s V N P A C DA DC h j dj : ℝ}
    (ht : 1+t ≠ 0) (hs : 1+s ≠ 0) (hv : V ≠ 0) (hc : C ≠ 0)
    (hN : N = h*P) (hA : A = j*C) (hC : C = V*P*N)
    (hd : DA*C-A*DC = 24*t*V*C^2*dj)
    (hz : cleared29 t s V N A C DA DC = 0) :
    pot29 t + 24*t*dj = j^2/2 + pot29 s*h^2 := by
  have hpow : V^3*N^4 = V*C^2*h^2 := by rw [hC,hN]; ring
  have hn : 2*V*C^2*(1+t)^2*(1+s)^2 ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  unfold cleared29 at hz
  rw [hd,hA,show 432*s*(1+t)^2*V^3*N^4 = 432*s*(1+t)^2*(V*C^2*h^2) by
    rw [mul_assoc _ (V^3),hpow]] at hz
  have h₁ : (1+t)^2 * pot29 t = 216*t := by unfold pot29; field_simp
  have h₂ : (1+s)^2 * pot29 s = 216*s := by unfold pot29; field_simp
  linear_combination hz + 2*V*C^2*(1+s)^2*h₁ - 2*V*C^2*(1+t)^2*h^2*h₂

theorem cross_deriv {a b f : ℝ → ℝ} {t : ℝ}
    (hb : DifferentiableAt ℝ b t)
    (hf : DifferentiableAt ℝ f t) (he : a =ᶠ[𝓝 t] fun u => f u*b u) :
    deriv a t*b t - a t*deriv b t = b t^2*deriv f t := by
  have hd := (hf.hasDerivAt.mul hb.hasDerivAt).congr_of_eventuallyEq he
  rw [hd.deriv,he.eq_of_nhds]
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.clear_ratio29

namespace RamanujanPi.Weber29
open Filter Topology

def alongD (V f : ℝ → ℝ) (t : ℝ) := 24*t*V t*deriv f t

def numeratorJ (V N P : ℝ → ℝ) (t : ℝ) :=
  alongD V N t * P t - N t * alongD V P t

def denominatorJ (V N P : ℝ → ℝ) (t : ℝ) := V t*P t*N t

theorem numeratorJ_eq {V N P : ℝ → ℝ}
    (hn : N =ᶠ[𝓝 0] fun t => H29 t * P t)
    (hp : AnalyticAt ℝ P 0) :
    numeratorJ V N P =ᶠ[𝓝 0] fun t => J29 t * denominatorJ V N P t := by
  have hh := H29_analytic.continuousAt.eventually_ne (show H29 0 ≠ 0 by rw [H29_zero]; norm_num)
  filter_upwards [hn.eventuallyEq_nhds,hp.eventually_analyticAt,
    H29_analytic.eventually_analyticAt,hh] with t he hpt hht hne
  have hd := cross_deriv hpt.differentiableAt hht.differentiableAt he
  unfold numeratorJ alongD J29 denominatorJ
  rw [he.eq_of_nhds] at hd ⊢
  field_simp
  linear_combination t*V t*hd

def Residue29 (V N P : ℝ → ℝ) : Prop :=
  let A := numeratorJ V N P
  let C := denominatorJ V N P
  ∀ᶠ t in 𝓝 (0:ℝ), cleared29 t (t^29*implicitZ t^24) (V t) (N t)
    (A t) (C t) (alongD V A t) (alongD V C t) = 0

theorem branch_of_residue {V N P : ℝ → ℝ}
    (hv : AnalyticAt ℝ V 0) (hp : AnalyticAt ℝ P 0) (hv0 : V 0 ≠ 0) (hp0 : P 0 ≠ 0)
    (hn : N =ᶠ[𝓝 0] fun t => H29 t * P t)
    (hr : Residue29 V N P) : BranchEquation := by
  let C := denominatorJ V N P
  have ha : AnalyticAt ℝ N 0 := (H29_analytic.mul hp).congr hn.symm
  have hc : AnalyticAt ℝ C 0 := (hv.mul hp).mul ha
  have hc0 : C 0 ≠ 0 := by
    unfold C denominatorJ
    rw [hn.eq_of_nhds,H29_zero]
    exact mul_ne_zero (mul_ne_zero hv0 hp0) (mul_ne_zero (by norm_num) hp0)
  have h1 : ContinuousAt (fun t => 1+t^29*implicitZ t^24) 0 := by
    have := implicitZ_analytic.continuousAt
    fun_prop
  have h2 : ContinuousAt (fun t : ℝ => 1+t) 0 := by fun_prop
  have hj := numeratorJ_eq (V := V) hn hp
  filter_upwards [hr,hn,hj.eventuallyEq_nhds,hv.continuousAt.eventually_ne hv0,
    hc.continuousAt.eventually_ne hc0,hc.eventually_analyticAt,J29_analytic.eventually_analyticAt,
    h1.eventually_ne (by norm_num : (1:ℝ)+0^29*implicitZ 0^24 ≠ 0),
    h2.eventually_ne (by norm_num : (1:ℝ)+0 ≠ 0)] with t hz he hje hvt hct hc' hj' hs ht
  refine clear_ratio29 ht hs hvt hct he hje.eq_of_nhds rfl ?_ hz
  have hd := cross_deriv hc'.differentiableAt hj'.differentiableAt hje
  unfold alongD
  linear_combination 24*t*V t*hd

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.branch_of_residue
