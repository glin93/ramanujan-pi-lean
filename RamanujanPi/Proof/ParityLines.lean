import RamanujanPi.Proof.ParityGrid

noncomputable section
namespace RamanujanPi.Weber29
open Set Finset

def lineQ (q : ℝ) (k : ℕ) :=
  (∑ i ∈ range k, wOdd (i+1) (k+1-(i+1))) * fracQ q (k+1)

theorem line_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (lineQ q) (4 * (∑' n, oddTerm q n)^2) := by
  have h := cancel_odd hq
  simp only [oddGrid, odd_diag, zero_mul, tsum_zero, zero_add] at h
  have hs := along.hasSum_iff.mpr h
  apply hs.sigma
  intro k
  have he : ∀ i : Fin k, (oddStripe q ∘ along) ⟨k,i⟩ =
      wOdd (i.val+1) (k+1-(i.val+1)) * fracQ q (k+1) := by
    intro i
    change wOdd (i.val+1) (k-1-i.val+1) *
      fracQ q (i.val+1+(k-1-i.val+1)) = _
    rw [show i.val+1+(k-1-i.val+1)=k+1 by omega,
      show k-1-i.val+1=k+1-(i.val+1) by omega]
  simp_rw [he]
  rw [lineQ, ← Fin.sum_univ_eq_sum_range (fun i => wOdd (i+1) (k+1-(i+1))) k,
    sum_mul]
  exact hasSum_fintype _

def paired (f : ℕ → ℝ) (n : ℕ) := f (2*n) + f (2*n+1)

theorem paired_sum {f : ℕ → ℝ} {s : ℝ} (hs : HasSum f s) : HasSum (paired f) s := by
  have he : Summable fun n => f (2*n) :=
    hs.summable.comp_injective (i := fun n => 2*n) (by intro a b h; dsimp at h; omega)
  have ho : Summable fun n => f (2*n+1) :=
    hs.summable.comp_injective (i := fun n => 2*n+1) (by intro a b h; dsimp at h; omega)
  rw [← hs.tsum_eq, ← tsum_even_add_odd he ho]
  exact he.hasSum.add ho.hasSum

theorem even_frac (q : ℝ) (n : ℕ) :
    fracQ q (2*n+1+1) = fracQ (q^2) (n+1) := by
  rw [show 2*n+1+1=2*(n+1) by omega, fracQ, fracQ, pow_mul]

theorem pair_line (q : ℝ) (n : ℕ) :
    3 * paired (lineQ q) n =
    paired (momentQ q 3) n + 4*momentQ (q^2) 3 n - paired (oddTerm q) n := by
  have he := even_line (n+1)
  rw [show 2*(n+1)=2*n+1+1 by omega, Nat.add_sub_cancel] at he
  unfold paired lineQ oddTerm momentQ bitQ
  rw [odd_line, he, even_frac, show (2*n+1)%2=1 by omega,
    show (2*n+1+1)%2=0 by omega]
  push_cast
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.line_sum
#print axioms RamanujanPi.Weber29.pair_line
