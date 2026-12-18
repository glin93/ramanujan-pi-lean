import RamanujanPi.Proof.ParityKernel

noncomputable section
open QSeries
namespace RamanujanPi.Weber29
open Set

def oddTerm (q : ℝ) (n : ℕ) := momentQ q 1 n * bitQ (n+1)
def oddGrid (q : ℝ) (p : ℕ × ℕ) :=
  bOdd (p.1+1) (p.2+1) * fracQ q (p.1+1) * fracQ q (p.2+1)

theorem bit_cases (n : ℕ) : bitQ n = 0 ∨ bitQ n = 1 := by
  rcases (show n%2=0 ∨ n%2=1 by omega) with h|h <;> simp [bitQ,h]

theorem oddTerm_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Summable (oddTerm q) ∧ 0 ≤ oddTerm q := by
  have hh (n : ℕ) : 0 ≤ oddTerm q n ∧ oddTerm q n ≤ momentQ q 1 n := by
    rcases bit_cases (n+1) with h|h <;> simp [oddTerm,h] <;> exact momentQ_nonneg hq 1 n
  exact ⟨Summable.of_nonneg_of_le (fun n => (hh n).1) (fun n => (hh n).2)
    (momentQ_sum hq 1), fun n => (hh n).1⟩

theorem oddGrid_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable (oddGrid q) := by
  have hf (n : ℕ) : 0 ≤ fracQ q (n+1) := by simpa [momentQ] using momentQ_nonneg hq 0 n
  have hh (a b : ℕ) : 0 ≤ bOdd a b ∧ bOdd a b ≤ (a:ℝ)^2 + (b:ℝ)^2 := by
    unfold bOdd wOdd
    rcases bit_cases a with ha|ha <;> rcases bit_cases b with hb|hb <;>
      rw [ha,hb] <;> constructor <;> nlinarith [sq_nonneg ((a:ℝ)-b)]
  refine Summable.of_nonneg_of_le ?_ ?_ ((moment_pair hq 2 0).add (moment_pair hq 0 2))
  · intro p
    exact mul_nonneg (mul_nonneg (hh _ _).1 (hf _)) (hf _)
  · rintro ⟨a,b⟩
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hh (a+1) (b+1)).2 (hf a)) (hf b))
    simp [momentQ]
    exact le_of_eq (by ring)

def oddStripe (q : ℝ) (p : ℕ × ℕ) :=
  wOdd (p.1+1) (p.2+1) * fracQ q ((p.1+1)+(p.2+1))

theorem odd_pair {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (p : ℕ × ℕ) :
    oddStripe q p = oddGrid q p + 4*(oddTerm q p.1*oddTerm q p.2) -
      (oddGrid q (upGrid p) + oddGrid q (lowGrid p)) := by
  rcases p with ⟨m,n⟩
  simp only [oddStripe, oddGrid, upGrid, lowGrid, oddTerm, momentQ, pow_one,
    show m+n+1+1=m+1+(n+1) by omega]
  rw [← odd_shift, odd_comm (m+1+(n+1)), Nat.add_comm (m+1) (n+1),
    ← odd_shift, Nat.add_comm (n+1) (m+1),
    show wOdd (n+1) (m+1) = wOdd (m+1) (n+1) by unfold wOdd; ring]
  unfold bOdd
  push_cast
  linear_combination -wOdd (m+1) (n+1) * frac_split hq (Nat.succ_pos m) (Nat.succ_pos n)

theorem cancel_odd {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (oddStripe q) ((∑' n, oddGrid q (n,n)) + 4 * (∑' n, oddTerm q n)^2) := by
  have hb := oddGrid_sum hq
  have hu := hb.comp_injective upGrid_injective
  have hl := hb.comp_injective lowGrid_injective
  have hp := (oddTerm_sum hq).1.mul_of_nonneg (oddTerm_sum hq).1 (oddTerm_sum hq).2 (oddTerm_sum hq).2
  have ht := tsum_eq_diagonal_add_triangles hb
  have he : (∑' p : ℕ × ℕ, oddTerm q p.1 * oddTerm q p.2) =
      (∑' n, oddTerm q n)^2 := by
    rw [hp.tsum_prod, sq]
    simp only [tsum_mul_left, tsum_mul_right]
  have h := (hb.hasSum.add (hp.hasSum.mul_left 4)).sub (hu.hasSum.add hl.hasSum)
  rw [ht, he] at h
  simp only [Function.comp_apply] at h
  convert! h using 1
  · exact funext (odd_pair hq)
  · ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.cancel_odd
