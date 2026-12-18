import RamanujanPi.Derivative
import RamanujanPi.Asymptotic
import Mathlib.Analysis.Normed.Ring.InfiniteSum

noncomputable section
namespace RamanujanPi
open Finset

def eighth (k : ℕ) := ordinaryHypergeometricCoefficient (1/8 : ℝ) (3/8) 1 k

theorem eighth_step (k : ℕ) :
    eighth (k+1) = eighth k * ((k+1/8)*(k+3/8)/(k+1:ℝ)^2) := by
  simp only [eighth, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
    ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private def edge (n k : ℕ) := (k:ℝ)^2 * (2*k - 3*n) * eighth k * eighth (n-k)

private def cubic (n : ℕ) := (1/4+n:ℝ)*(1/2+n)*(3/4+n)

set_option maxHeartbeats 800000 in
private theorem telescope (n k : ℕ) (hk : k ≤ n) :
    ((n:ℝ)+1)^3 * (eighth k * eighth (n+1-k)) -
      cubic n * (eighth k * eighth (n-k)) = edge (n+1) (k+1) - edge (n+1) k := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  unfold edge cubic
  rw [show k+j+1-k=j+1 by omega, show k+j-k=j by omega,
      show k+j+1-(k+1)=j by omega, eighth_step j, eighth_step k]
  push_cast
  field_simp
  ring

/-- The Cauchy square satisfies the same first-order recurrence as the quartic coefficients. -/
theorem eighth_square (n : ℕ) :
    ∑ k ∈ range (n+1), eighth k * eighth (n-k) = coeff n := by
  induction n with
  | zero => norm_num [eighth, ordinaryHypergeometricCoefficient, coeff, poch]
  | succ n ih =>
    have ht := sum_congr (s₁ := range (n+1)) rfl
      (fun k hk => telescope n k (Nat.le_of_lt_succ (mem_range.mp hk)))
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ih, sum_range_sub] at ht
    rw [sum_range_succ, coeff_step]
    unfold edge cubic at ht
    simp only [Nat.sub_self, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at ht
    rw [Nat.sub_self, ← mul_div_assoc, eq_div_iff (by positivity)]
    linear_combination ht

theorem eighth_pos (n : ℕ) : 0 < eighth n := by
  induction n with
  | zero => norm_num [eighth, ordinaryHypergeometricCoefficient]
  | succ n ih => rw [eighth_step]; positivity

theorem eighth_bound (n : ℕ) : eighth n ≤ 1 := by
  induction n with
  | zero => norm_num [eighth, ordinaryHypergeometricCoefficient]
  | succ n ih =>
    rw [eighth_step]
    apply le_trans (mul_le_of_le_one_right (eighth_pos n).le _) ih
    apply (div_le_one (by positivity)).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem clausen_real {x : ℝ} (hx : |x| < 1) :
    (∑' k, eighth k * x^k)^2 = F x := by
  have hs := bounded_series eighth eighth_pos eighth_bound hx
  rw [sq, tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm' hs.norm hs hs.norm hs]
  apply tsum_congr
  intro n
  rw [← eighth_square, sum_mul]
  apply sum_congr rfl
  intro k hk
  rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]

end RamanujanPi
