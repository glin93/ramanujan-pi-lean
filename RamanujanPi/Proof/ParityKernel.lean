import RamanujanPi.Proof.RamanujanD

noncomputable section
namespace RamanujanPi.Weber29
open Finset

def bitQ (n : ℕ) : ℝ := ↑(n%2)
def wOdd (a b : ℕ) := ((a:ℝ)*bitQ b + (b:ℝ)*bitQ a)^2
def bOdd (a b : ℕ) := wOdd a b - 4*a*b*bitQ a*bitQ b

theorem odd_shift (m n : ℕ) : wOdd m n = bOdd m (m+n) := by
  unfold bOdd wOdd bitQ
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm|hm <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;>
    rw [Nat.add_mod, hm, hn] <;> norm_num
  ring

theorem odd_comm (m n : ℕ) : bOdd m n = bOdd n m := by
  unfold bOdd wOdd
  ring

theorem odd_diag (m : ℕ) : bOdd m m = 0 := by
  unfold bOdd wOdd
  ring

theorem wOdd_even (n m : ℕ) (hm : m ≤ 2*n) :
    wOdd m (2*n-m) = ((2:ℝ)*n)^2 * bitQ m := by
  unfold wOdd bitQ
  rw [show (2*n-m)%2=m%2 by omega, Nat.cast_sub hm]
  rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;> rw [h] <;> push_cast <;> ring

theorem wOdd_odd (n m : ℕ) (hm : m < n) :
    wOdd (2*m+1) (2*n+1-(2*m+1)) + wOdd (2*m+2) (2*n+1-(2*m+2)) =
      (2*((n:ℝ)-m))^2 + (2*((m:ℝ)+1))^2 := by
  unfold wOdd bitQ
  rw [show (2*m+1)%2=1 by omega, show (2*m+2)%2=0 by omega,
    show (2*n+1-(2*m+1))%2=0 by omega, show (2*n+1-(2*m+2))%2=1 by omega,
    Nat.cast_sub (by omega : 2*m+1 ≤ 2*n+1), Nat.cast_sub (by omega : 2*m+2 ≤ 2*n+1)]
  push_cast
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.odd_shift

namespace RamanujanPi.Weber29
open Finset

theorem sum_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range (2*n), f i = ∑ i ∈ range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ]
    ring

theorem sum_square_succ (n : ℕ) :
    ∑ i ∈ range n, ((i:ℝ)+1)^2 = n*((n:ℝ)+1)*(2*n+1)/6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    ring

theorem odd_line (n : ℕ) :
    ∑ i ∈ range (2*n), wOdd (i+1) (2*n+1-(i+1)) =
      ((2*(n:ℝ)+1)^3-(2*n+1))/3 := by
  rw [sum_pairs]
  have h : ∀ i ∈ range n, wOdd (2*i+1) (2*n+1-(2*i+1)) +
      wOdd (2*i+1+1) (2*n+1-(2*i+1+1)) =
      4*((↑(n-1-i):ℝ)+1)^2 + 4*((i:ℝ)+1)^2 := by
    intro i hi
    have hi' := mem_range.mp hi
    rw [wOdd_odd n i hi', Nat.cast_sub (by omega : i ≤ n-1),
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  rw [sum_congr rfl h, sum_add_distrib, ← mul_sum, ← mul_sum,
    sum_range_reflect (fun i => ((i:ℝ)+1)^2) n, sum_square_succ]
  ring

theorem even_line (n : ℕ) :
    ∑ i ∈ range (2*n-1), wOdd (i+1) (2*n-(i+1)) = (2*(n:ℝ))^3/2 := by
  cases n with
  | zero => simp
  | succ n =>
    let k := n+1
    let f := fun i => wOdd (i+1) (2*k-(i+1))
    have hz : f (2*k-1) = 0 := by
      unfold f
      rw [show 2*k-1+1 = 2*k by unfold k; omega, wOdd_even k _ le_rfl]
      simp [bitQ]
    have he : ∑ i ∈ range (2*k), f i = ∑ i ∈ range (2*k-1), f i := by
      simpa only [show 2*k-1+1 = 2*k by unfold k; omega, hz, add_zero] using
        sum_range_succ f (2*k-1)
    change ∑ i ∈ range (2*k-1), f i = (2*(k:ℝ))^3/2
    rw [← he, sum_pairs]
    have h : ∀ i ∈ range k, f (2*i)+f (2*i+1) = (2*(k:ℝ))^2 := by
      intro i hi
      have hi' := mem_range.mp hi
      unfold f
      rw [wOdd_even k _ (by omega), wOdd_even k _ (by omega)]
      simp [bitQ, show (2*i+1)%2=1 by omega, show (2*i+1+1)%2=0 by omega]
    rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul]
    ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.odd_line
#print axioms RamanujanPi.Weber29.even_line
