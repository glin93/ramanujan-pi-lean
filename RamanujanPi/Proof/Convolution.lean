import RamanujanPi.Proof.Eis4

noncomputable section
namespace RamanujanPi.Weber29
open Set Finset

def kernelW (a b : ℝ) := a^2 + a*b + b^2
def fracQ (q : ℝ) (n : ℕ) := q^n/(1-q^n)

theorem frac_split {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    fracQ q m * fracQ q n = fracQ q (m+n) * (1+fracQ q m+fracQ q n) := by
  have h (i : ℕ) (hi : 0 < i) : 0 < 1-q^i :=
    sub_pos.mpr (pow_lt_one₀ hq.1.le hq.2 hi.ne')
  have hm' := h m hm
  have hn' := h n hn
  have hmn := h (m+n) (by omega)
  unfold fracQ
  field_simp
  rw [pow_add]
  ring

theorem kernel_shift (m n : ℕ) :
    kernelW m n = kernelW m (↑(m+n) : ℝ) - 2*(m:ℝ)*(↑(m+n) : ℝ) := by
  unfold kernelW
  push_cast
  ring

theorem kernel_sum (k : ℕ) :
    ∑ m ∈ range k, kernelW m ((k:ℝ)-m) =
      (5*(k:ℝ)^3+k)/6 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have hh : ∀ m : ℕ, kernelW m ((k:ℝ)+1-m) =
        kernelW m ((k:ℝ)-m) + (2*(k:ℝ)+1) - m := by
      intro m
      unfold kernelW
      ring
    simp_rw [hh]
    rw [sum_sub_distrib, sum_add_distrib, ih, sum_const, card_range, nsmul_eq_mul]
    have hs : ∑ m ∈ range k, (m:ℝ) = (k:ℝ)*((k:ℝ)-1)/2 := by
      clear ih hh
      induction k with
      | zero => simp
      | succ n hn =>
        rw [sum_range_succ, hn, Nat.cast_succ]
        ring
    rw [hs]
    unfold kernelW
    ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.frac_split
#print axioms RamanujanPi.Weber29.kernel_sum

namespace RamanujanPi.Weber29

def pairB (q : ℝ) (m n : ℕ) :=
  (kernelW m n - 2*(m:ℝ)*n)*fracQ q m*fracQ q n

theorem pair_diag (q : ℝ) (n : ℕ) : pairB q n n = (n:ℝ)^2 * fracQ q n ^ 2 := by
  unfold pairB kernelW
  ring

theorem pair_split {q : ℝ} (hq : q ∈ Set.Ioo (0:ℝ) 1) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) :
    pairB q m n + 2*((m:ℝ)*fracQ q m)*((n:ℝ)*fracQ q n) =
      kernelW m n * fracQ q (m+n) + pairB q m (m+n) + pairB q (m+n) n := by
  unfold pairB kernelW
  push_cast
  linear_combination ((m:ℝ)^2 + (m:ℝ)*n + (n:ℝ)^2) * frac_split hq hm hn

open Finset in
theorem kernel_pos_sum (k : ℕ) :
    ∑ m ∈ range k, kernelW (↑(m+1)) ((k:ℝ)-m) =
      (5*((k:ℝ)+1)^3-6*((k:ℝ)+1)^2+((k:ℝ)+1))/6 := by
  have h := kernel_sum (k+1)
  rw [sum_range_succ', Nat.cast_succ] at h
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub] at h ⊢
  rw [eq_sub_of_add_eq h]
  unfold kernelW
  push_cast
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.pair_split
#print axioms RamanujanPi.Weber29.kernel_pos_sum
