import RamanujanPi.Proof.DeltaEquation

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

def gapQ (q : ℝ) := lambert q^2-Gq q
def prodQ (q : ℝ) := Gq q * Uq q^12
def quotientQ (q : ℝ) := prodQ q / gapQ q

theorem gap_pos {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : 0 < gapQ q := by
  have hp := hq.1
  have ht := hq.2
  have hh (n : ℕ) : momentQ (q^2) 3 n < momentQ q 3 n := by
    have ha := sub_pos.mpr (pow_lt_one₀ hp.le ht (Nat.succ_ne_zero n))
    have hb := sub_pos.mpr (pow_lt_one₀ (sq_mem hq).1.le (sq_mem hq).2 (Nat.succ_ne_zero n))
    unfold momentQ fracQ
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [div_lt_div_iff₀ hb ha]
    have hc := pow_lt_pow_left₀ (show q^2 < q by nlinarith) (sq_nonneg q) (Nat.succ_ne_zero n)
    simp only [Nat.succ_eq_add_one] at *
    linarith
  have he : eis4 (q^2) < eis4 q := by
    rw [eis4_moment (sq_mem hq), eis4_moment hq]
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ (by norm_num)
    exact (momentQ_sum (sq_mem hq) 3).tsum_lt_tsum (fun n => (hh n).le) (hh 0)
      (momentQ_sum hq 3)
  unfold gapQ
  linarith [weight_four hq, Gq_eq hq]

theorem quotient_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt quotientQ 0 q := by
  have hp := hq.1
  have hd := (gap_pos hq).ne'
  have ha := (Gq_equation hq).mul ((Uq_deriv hq).pow 12)
  have hb := ((L_equation hq).pow 2).sub (Gq_equation hq)
  convert! ha.div hb hd using 1
  simp only [Pi.pow_apply, Pi.sub_apply, Pi.mul_apply, Nat.cast_ofNat, Nat.reduceSub]
  symm
  apply div_eq_zero_iff.mpr
  left
  field_simp
  ring

theorem gap_slope : Tendsto (fun q => gapQ q/q) (𝓝[>] 0) (𝓝 64) := by
  have h : HasDerivAt gapQ 64 0 := by
    convert! (L_dzero.pow 2).sub Gq_dzero using 1
    norm_num [lambert_zero]
  simpa [gapQ,lambert_zero,Gq_zero,div_eq_mul_inv,mul_comm] using! h.tendsto_slope_zero_right

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.quotient_deriv
#print axioms RamanujanPi.Weber29.gap_slope
