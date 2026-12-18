import RamanujanPi.Proof.DeltaRatio

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Real Topology

theorem log_limit : Tendsto (fun q => ∑' n, logFactor q n) (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ht := hi.div (hi.const_sub 1) (by norm_num)
  simp only [zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with q hq
    have hp : 0 < q := hq
    exact tsum_nonneg (fun n => log_nonneg (by have : 0 ≤ q^(n+1) := by positivity
                                               linarith))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (by norm_num : (0:ℝ)<1))] with q hp hq
  have h : q ∈ Ioo (0:ℝ) 1 := ⟨hp,hq⟩
  have hsum := (hasSum_geometric_of_lt_one h.1.le h.2).mul_left q
  change (∑' n, logFactor q n) ≤ q/(1-q)
  rw [div_eq_mul_inv, ← hsum.tsum_eq]
  apply (logFactor_summable h).tsum_le_tsum _ hsum.summable
  intro n
  simpa [logFactor, pow_succ', mul_comm] using
    log_le_sub_one_of_pos (show 0 < 1+q^(n+1) by have := h.1; positivity)

theorem prod_slope : Tendsto (fun q => prodQ q/q) (𝓝[>] 0) (𝓝 64) := by
  have hg := Gq_dzero.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [Gq_zero] at hg
  have h := hg.mul ((log_limit.rexp.pow 24).const_mul 64)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
    (by norm_num : (0:ℝ)<1))] with q hp hq
  have ht : q ∈ Ioo (0:ℝ) 1 := ⟨hp,hq⟩
  have h0 := ht.1
  rw [prodQ,Uq_power ht]
  field_simp

theorem gap_prod {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : prodQ q = gapQ q := by
  have hl : Tendsto quotientQ (𝓝[>] 0) (𝓝 1) := by
    have h := prod_slope.div gap_slope (by norm_num)
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hp : 0 < x := hx
    exact div_div_div_cancel_right₀ hp.ne' (prodQ x) (gapQ x)
  have he := by_boundary (fun _ ht => quotient_deriv ht) hl hq
  exact (div_eq_one_iff_eq (gap_pos hq).ne').mp he

theorem real_identity {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) :
    4 * (eis4 q - eis4 (q ^ 2)) = Uq q ^ 12 * (16 * eis4 (q ^ 2) - eis4 q) := by
  have hh := gap_prod hq
  unfold prodQ gapQ at hh
  nlinarith only [hh, weight_four hq, Gq_eq hq,
    congrArg (fun z : ℝ => z * Uq q^12) (Gq_eq hq)]

theorem level_two : LevelTwo eis4 :=
  level_of_real fun _ hq => ⟨weight_four hq, real_identity hq⟩

theorem disc_identity : DiscIdentity := by
  intro q hq
  have hr := real_identity hq
  have hc : 4*((eis4 q:ℂ)-eis4 (q^2)) = (Uq q:ℂ)^12*(16*eis4 (q^2)-eis4 q) := by
    exact_mod_cast hr
  linear_combination (discQ q hq*hc + (16*(eis4 (q^2):ℂ)-eis4 q)*discQ_eq hq)/4

theorem inversion : Inversion := by
  have hs := system_of_weight_four ramanujanD_eis4 level_two
  exact inversion_of_lambert (lambert_of_flux (flux_of_euler (euler_of_system hs)))

theorem of_half_product (hp : HalfProduct) : Formula :=
  of_modular_equation (modular_of_half inversion hp)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.disc_identity
#print axioms RamanujanPi.Weber29.inversion
#print axioms RamanujanPi.Weber29.of_half_product
