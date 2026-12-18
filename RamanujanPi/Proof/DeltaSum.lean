import RamanujanPi.Proof.DeltaGrid

noncomputable section
namespace RamanujanPi.Weber29
open Set Finset

def sign4 (q : ℝ) (n : ℕ) := signG (n+1)*momentQ q 4 n

theorem sign4_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable (sign4 q) := by
  apply Summable.of_norm_bounded (momentQ_sum hq 4)
  intro n
  have hn : 0 ≤ momentQ q 4 n := momentQ_nonneg hq 4 n
  rcases bit_cases (n+1) with h|h <;>
    rw [sign4, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, signG, h] <;> norm_num

theorem lineG {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (fun n => aG q n/2 - sign4 q n) ((∑' n, gridG q (n,n)) -
      8 * (∑' n, aG q n) * (∑' n, tG q n)) := by
  have hs := along.hasSum_iff.mpr (cancelG hq)
  apply hs.sigma
  intro k
  have he : ∀ i : Fin k, (stripeG q ∘ along) ⟨k,i⟩ =
      gRow (k+1) i.val * fracQ q (k+1) := by
    intro i
    change weightG (i.val+1) (k-1-i.val+1) *
      fracQ q (i.val+1+(k-1-i.val+1)) = _
    rw [show i.val+1+(k-1-i.val+1)=k+1 by omega,
      show k-1-i.val+1=k+1-(i.val+1) by omega]
    rfl
  simp_rw [he]
  convert! hasSum_fintype (fun i : Fin k => gRow (k+1) i.val * fracQ q (k+1)) using 1
  rw [← sum_mul, Fin.sum_univ_eq_sum_range, delta_line]
  unfold aG sign4 momentQ
  ring

def dtermG (n : ℕ) (q : ℝ) :=
  signG (n+1)*((n:ℝ)+1)^4*q^n/(1-q^(n+1))^2

theorem sum_derivG {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    q * (∑' n, dtermG n q) = (∑' n, aG q n)/2 +
      8 * (∑' n, aG q n) * (∑' n, tG q n) := by
  have hh := (lineG hq).unique (((aG_sum hq).hasSum.div_const 2).sub (sign4_sum hq).hasSum)
  have hb : Summable fun n => gridG q (n,n) :=
    (gridG_sum hq).comp_injective (i := fun n => (n,n)) (by intro a b h; exact (Prod.mk.inj h).1)
  rw [show (∑' n, aG q n)/2 + 8 * (∑' n, aG q n) * (∑' n, tG q n) =
      (∑' n, gridG q (n,n)) + (∑' n, sign4 q n) by linarith only [hh],
      ← hb.tsum_add (sign4_sum hq), ← tsum_mul_left]
  apply tsum_congr
  intro n
  have hp : 0 < 1-q^(n+1) := sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 (Nat.succ_ne_zero n))
  simp only [gridG, baseG_diag, sign4, momentQ, dtermG, fracQ, Nat.cast_add, Nat.cast_one]
  field_simp
  rw [pow_succ q n]
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.sum_derivG
