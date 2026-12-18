import Ramanujan1103
import AxisE4

namespace RamanujanPi.Weber29.Trajectory
open Filter Topology Set

theorem initial : Initial29 candidateY candidateK candidateM := by
  have hv : partialV 0 ≠ 0 := by rw [partialV_zero]; norm_num
  have hp : polyP 0 ≠ 0 := by rw [polyP,implicitZ_zero,partialV_zero]; norm_num
  have he : BranchEquation := (branch_of_residue partialV_analytic
    (implicitZ_analytic.mul partialV_analytic) hv hp polyN_eq Certificate.residue)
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

theorem localCurve : LocalWeber := by
  filter_upwards [candidate_curve,unique29 initial] with q hq he
  rwa [he] at hq

theorem shared : HalfProduct := half_of_weber (weber_of_local localCurve)

theorem direct : Formula := of_half_product shared
theorem viaDisc : Formula := of_disc_half disc_identity shared
theorem axisProof : AxisIdentities := by
  intro q hq
  dsimp only
  rw [← lambert_eq_E2 hq, eis4_eq, eis4_eq]
  exact ⟨by exact_mod_cast weight_four hq, disc_identity q hq⟩

theorem viaAxis : Formula := of_axis_half ramanujanD_eis4 axisProof shared
theorem viaAxisProduct : Formula := of_axis_product axisProof shared

open Real

theorem fullProduct : ProductIdentity := by
  have he : ∀ᶠ s in atBot, residual29 s = 0 := by
    have ht : Tendsto exp atBot (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_atBot, Eventually.of_forall exp_pos⟩
    filter_upwards [ht.eventually localCurve, eventually_lt_atBot (0:ℝ)] with s h hs
    rwa [residual_eq hs]
  obtain ⟨s,hs⟩ := eventually_atBot.1 he
  obtain ⟨t,ht⟩ := exists_lt (min s 0)
  have hzero : residual29 =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (lt_min_iff.mp ht).1] with r hr using hs r (le_of_lt hr)
  have hall := residual_analytic.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Iio (show t ∈ Iio (0:ℝ) from (lt_min_iff.mp ht).2) hzero
  intro q hq
  have h := hall (show log q ∈ Iio (0:ℝ) from log_neg hq.1 hq.2)
  rw [residual_eq (log_neg hq.1 hq.2),exp_log hq.1] at h
  have e := curveXY_to_curve (rootU_pos q) (rootU_pos (q^29)) h
  rwa [rootU_sq, rootU_sq] at e

theorem directFull : Formula :=
  of_modular_equation (modular_of_products inversion fullProduct)

theorem control : Formula := by
  apply of_half_product
  exact shared

#print axioms directFull
#print axioms control

theorem viaFull : Formula :=
  of_poly_product ramanujanD_eis4 (fun q hq => ⟨weight_four hq, disc_identity q hq⟩) fullProduct

theorem germ : ∀ᶠ q in 𝓝[>] (0:ℝ), regular29 q = 0 := by
  filter_upwards [localCurve,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with q he hp ht
  rw [regular_eq (show q ∈ Ioo (0:ℝ) 1 from ⟨hp,ht⟩)] at he
  exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ (rootU_pos q).ne')

theorem viaOrder : Formula := by
  apply of_positive_derivatives
  have hz := regular_analytic.frequently_zero_iff_eventually_zero.mp
    (germ.frequently.filter_mono (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from fun _ h => ne_of_gt h)))
  intro n _
  have le : (↑(n+1) : ℕ∞) ≤ analyticOrderAt regular29 0 := by
    rw [analyticOrderAt_eq_top.mpr hz]
    exact le_top
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero regular_analytic).mp le n (by omega)

#print axioms viaOrder
#print axioms viaFull
#print axioms viaAxisProduct
#print axioms direct
#print axioms viaDisc
#print axioms viaAxis
end RamanujanPi.Weber29.Trajectory
