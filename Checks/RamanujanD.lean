import EisensteinJet

noncomputable section
namespace RamanujanPi.Weber29
open Set

theorem diag_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    q * (∑' n, ejet n q) = (∑' n, gridB q (n,n)) + ∑' n, momentQ q 2 n := by
  have hb : Summable fun n => gridB q (n,n) :=
    (gridB_sum hq).comp_injective (i := fun n => (n,n)) (by intro a b h; exact (Prod.mk.inj h).1)
  rw [← tsum_mul_left, ← hb.tsum_add (momentQ_sum hq 2)]
  apply tsum_congr
  intro n
  have hp : 0 < 1-q^(n+1) := sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 (Nat.succ_ne_zero n))
  simp only [gridB, pair_diag, momentQ, ejet, fracQ, Nat.cast_add, Nat.cast_one]
  field_simp
  rw [pow_succ q n]
  ring

theorem single_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∑' n, singleQ q n = (5*(∑' n, momentQ q 3 n) - 6*(∑' n, momentQ q 2 n)
      + (∑' n, momentQ q 1 n))/6 := by
  have hs := (((momentQ_sum hq 3).hasSum.mul_left 5).sub
    ((momentQ_sum hq 2).hasSum.mul_left 6)).add (momentQ_sum hq 1).hasSum
  exact (hs.div_const 6).tsum_eq

theorem ramanujanD_eis4 : RamanujanD eis4 := by
  intro q hq
  have h := convolution hq
  rw [single_sum hq] at h
  have he : eis2 q = 1 - 24 * ∑' n, momentQ q 1 n := by
    simp [eis2, momentQ, eterm, fracQ, mul_div_assoc]
  have hp := hq.1
  convert! eis2_deriv hq using 1
  rw [he, eis4_moment hq]
  apply (div_eq_iff (by positivity : (12:ℝ)*q ≠ 0)).2
  linear_combination -288 * h + 288 * diag_deriv hq

theorem of_axis_product (ha : AxisIdentities) (hp : HalfProduct) : Formula :=
  of_axis_half ramanujanD_eis4 ha hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.ramanujanD_eis4
#print axioms RamanujanPi.Weber29.of_axis_product
