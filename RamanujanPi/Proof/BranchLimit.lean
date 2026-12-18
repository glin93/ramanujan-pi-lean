import RamanujanPi.Proof.WeberProduct

noncomputable section
namespace RamanujanPi.Weber29
open Set Real Filter Topology

theorem root_ratio (q : ℝ) :
    rootU (q^29) / rootU q ^ 29 =
      exp ((∑' n, logFactor (q^29) n)-29*(∑' n, logFactor q n))/128 := by
  have hx := rootU_pos q
  have hy := rootU_pos (q^29)
  apply (pow_left_inj₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  rw [div_pow,div_pow,rootU_sq,pow_right_comm (rootU q) 29 2,rootU_sq,
    Uq,Uq,log_pow,mul_pow, ← exp_nat_mul, ← exp_nat_mul]
  have hs : √2 ^ 29 = 16384 * √2 := by
    rw [show 29=2*14+1 by rfl,pow_succ,pow_mul,Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hs]
  field_simp
  rw [mul_assoc (16384:ℝ), ← exp_add, mul_comm _ ((128:ℝ)^2), show (128:ℝ)^2=16384 by norm_num]
  congr 2
  push_cast
  ring

theorem branch_limit :
    Tendsto (fun q => rootU (q^29) / rootU q ^ 29) (𝓝[>] 0) (𝓝 (1/128)) := by
  have hi : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun q : ℝ => q^29) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.pow 29, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq using pow_pos (show 0 < q from hq) 29
  have h := ((log_limit.comp hp).sub (log_limit.const_mul 29)).rexp.div_const 128
  norm_num at h
  refine h.congr' ?_
  exact Eventually.of_forall (fun q => (root_ratio q).symm)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.branch_limit
