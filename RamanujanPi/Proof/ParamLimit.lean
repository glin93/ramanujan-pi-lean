import RamanujanPi.Proof.Reparam29

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology Real

theorem root_power {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    rootU q^24 = 64*q*exp (∑' n, logFactor q n)^24 := by
  rw [show 24=2*12 by rfl,pow_mul,rootU_sq,Uq_power hq]

theorem root_slope :
    Tendsto (fun q => rootU q^24/q) (𝓝[>] 0) (𝓝 64) := by
  have h := (log_limit.rexp.pow 24).const_mul 64
  norm_num at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with q hq
  have hp := hq.1
  rw [root_power hq]
  field_simp

theorem root_zero : Tendsto rootU (𝓝[>] 0) (𝓝 0) := by
  have h := root_slope.mul (show Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds)
  have ht : Tendsto (fun q => rootU q^24) (𝓝[>] 0) (𝓝 0) := by
    norm_num at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q hq using div_mul_cancel₀ _
      (show 0 < q from hq).ne'
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds (pow_pos hε 24))] with q hq
  rw [Real.dist_eq,sub_zero,abs_of_pos (rootU_pos q)]
  exact lt_of_not_ge fun he => not_le_of_gt (show rootU q^24 < ε^24 from hq)
    (pow_le_pow_left₀ hε.le he 24)

variable {y : ℝ → ℝ}

theorem param_zero (hp : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < y q)
    (hy : Tendsto (fun q => y q/rootU q^29) (𝓝[>] 0) (𝓝 (1/128))) :
    Tendsto (param y) (𝓝[>] 0) (𝓝[>] 0) := by
  have ht : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    have h := hy.mul (root_zero.pow 29)
    norm_num at h
    refine h.congr' (Eventually.of_forall fun q => ?_)
    exact div_mul_cancel₀ _ (pow_pos (rootU_pos q) 29).ne'
  have hu := (ht.pow 24).div_const 64
  norm_num at hu
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp.mono (fun _ h => (param_mem h).1)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (hp.mono fun _ h => (param_mem h).1.le) ?_
  filter_upwards [hp] with q hq
  have hi := param_mem hq
  have hl : 0 ≤ ∑' n, logFactor (param y q) n := by
    apply tsum_nonneg
    intro n
    exact log_nonneg (le_add_of_nonneg_right (pow_nonneg hi.1.le _))
  change param y q ≤ y q^24/64
  rw [← param_root hq,root_power hi]
  have ha := one_le_pow₀ (one_le_exp_iff.mpr hl) (n := 24)
  nlinarith [mul_le_mul_of_nonneg_left ha hi.1.le]

theorem param_limit (hp : ∀ᶠ q in 𝓝[>] (0:ℝ), 0 < y q)
    (hy : Tendsto (fun q => y q/rootU q^29) (𝓝[>] 0) (𝓝 (1/128))) :
    Tendsto (fun q => param y q/q^29) (𝓝[>] 0) (𝓝 1) := by
  have h := ((hy.pow 24).mul (root_slope.pow 29)).div
    (root_slope.comp (param_zero hp hy)) (by norm_num)
  norm_num at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin,hp] with q hq hi
  have h0 : 0 < q := hq
  have hx := rootU_pos q
  have ht := (param_mem hi).1
  change (y q / rootU q ^ 29)^24 * (rootU q ^ 24 / q)^29 /
    (rootU (param y q)^24 / param y q) = param y q / q^29
  rw [param_root hi]
  field_simp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.param_limit
