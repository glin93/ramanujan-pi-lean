import RamanujanPi.Proof.Convolution

noncomputable section
namespace RamanujanPi.Weber29
open Set

def momentQ (q : ℝ) (k n : ℕ) := ((n:ℝ)+1)^k * fracQ q (n+1)

theorem momentQ_nonneg {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    0 ≤ momentQ q k := by
  intro n
  have hp := hq.1
  have hd : 0 < 1-q^(n+1) := sub_pos.mpr (pow_lt_one₀ hp.le hq.2 (Nat.succ_ne_zero n))
  change 0 ≤ ((n:ℝ)+1)^k * (q^(n+1)/(1-q^(n+1)))
  positivity

theorem momentQ_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (k : ℕ) :
    Summable (momentQ q k) := by
  have hp := hq.1
  have ht := hq.2
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one k
    (r := q) (by rw [Real.norm_eq_abs, abs_of_pos hp]; exact ht))
  refine Summable.of_nonneg_of_le (momentQ_nonneg hq k) ?_ (h.div_const (1-q))
  intro n
  simp only [momentQ, fracQ, Nat.cast_add, Nat.cast_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (sub_pos.mpr ht)
    (sub_le_sub_left (pow_le_of_le_one hp.le ht.le (Nat.succ_ne_zero n)) 1)

theorem moment_pair {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (j k : ℕ) :
    Summable fun p : ℕ × ℕ => momentQ q j p.1 * momentQ q k p.2 :=
  (momentQ_sum hq j).mul_of_nonneg (momentQ_sum hq k)
    (momentQ_nonneg hq j) (momentQ_nonneg hq k)

def gridB (q : ℝ) (p : ℕ × ℕ) := pairB q (p.1+1) (p.2+1)

theorem gridB_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable (gridB q) := by
  apply (((moment_pair hq 2 0).add (moment_pair hq 0 2)).sub (moment_pair hq 1 1)).congr
  rintro ⟨m,n⟩
  simp [gridB, pairB, kernelW, momentQ]
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.momentQ_sum
#print axioms RamanujanPi.Weber29.gridB_sum
