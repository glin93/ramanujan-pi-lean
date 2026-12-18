import RamanujanPi.Proof.Unique29

noncomputable section
namespace RamanujanPi.Weber29
open Filter Topology

private def eq29 (p : ℝ × ℝ) := branchXY p.1 p.2 / (-128)

set_option maxHeartbeats 2000000 in
private theorem smooth29 : ContDiffAt ℝ ⊤ eq29 (0,1/128) := by
  unfold eq29 branchXY
  fun_prop

private theorem regularZ :
    ((fderiv ℝ eq29 (0,1/128)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ)).IsInvertible := by
  have hd : HasDerivAt (fun z => eq29 (0,z)) 1 (1/128) := by
    convert! (branchXY_regular (1/128)).div_const (-128) using 1
    norm_num
  have hi : HasFDerivAt (fun z : ℝ => ((0:ℝ),z)) (ContinuousLinearMap.inr ℝ ℝ ℝ)
      (1/128) := by
    exact (hasFDerivAt_const (𝕜 := ℝ) (0:ℝ) (1/128:ℝ)).prodMk (hasFDerivAt_id _)
  have h := hd.hasFDerivAt.unique
    ((smooth29.differentiableAt (by simp)).hasFDerivAt.comp (1/128) hi)
  exact ⟨ContinuousLinearEquiv.refl ℝ ℝ, by rw [← h]; ext; simp⟩

def implicitZ := smooth29.implicitFunction (by simp) regularZ

theorem implicitZ_zero : implicitZ 0 = 1/128 :=
  smooth29.implicitFunction_apply_self (by simp) regularZ

theorem implicitZ_analytic : AnalyticAt ℝ implicitZ 0 :=
  (smooth29.contDiffAt_implicitFunction (by simp) regularZ).analyticAt

theorem implicitZ_curve : ∀ᶠ t in 𝓝 (0:ℝ), branchXY t (implicitZ t) = 0 := by
  filter_upwards [smooth29.eventually_apply_implicitFunction (by simp) regularZ] with t ht
  change branchXY t (implicitZ t) / (-128) = branchXY 0 (1/128) / (-128) at ht
  rw [branchXY_center] at ht
  simpa using ht

def candidateY (q : ℝ) := rootU q^29 * implicitZ (rootU q^24)

theorem candidate_curve :
    ∀ᶠ q in 𝓝[>] (0:ℝ), curveXY (rootU q) (candidateY q) = 0 := by
  have ht := root_zero.pow 24
  norm_num at ht
  filter_upwards [ht.eventually implicitZ_curve] with q hq
  rw [candidateY,branchXY_eq,hq,mul_zero]

theorem candidate_limit :
    Tendsto (fun q => candidateY q/rootU q^29) (𝓝[>] 0) (𝓝 (1/128)) := by
  have ht := root_zero.pow 24
  norm_num at ht
  have hz := implicitZ_analytic.continuousAt.tendsto.comp ht
  rw [implicitZ_zero] at hz
  refine hz.congr' (Eventually.of_forall fun q => ?_)
  exact (mul_div_cancel_left₀ _ (pow_pos (rootU_pos q) 29).ne').symm

theorem candidate_pos : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < candidateY q := by
  filter_upwards [candidate_limit.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1/128))]
    with q hq
  exact (div_pos_iff_of_pos_right (pow_pos (rootU_pos q) 29)).mp hq

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.implicitZ_analytic
#print axioms RamanujanPi.Weber29.candidate_curve
#print axioms RamanujanPi.Weber29.candidate_limit
