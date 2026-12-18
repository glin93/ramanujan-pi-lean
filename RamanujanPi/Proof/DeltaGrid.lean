import RamanujanPi.Proof.DeltaBound

noncomputable section
open QSeries
namespace RamanujanPi.Weber29
open Set

def aG (q : ℝ) (n : ℕ) := multG (n+1)*momentQ q 1 n
def tG (q : ℝ) (n : ℕ) := signG (n+1)*momentQ q 3 n

theorem aG_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable (aG q) := by
  apply Summable.of_norm_bounded ((momentQ_sum hq 1).mul_left 2)
  intro n
  have hn : 0 ≤ momentQ q 1 n := momentQ_nonneg hq 1 n
  rcases bit_cases (n+1) with h|h <;>
    rw [aG, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, multG, h] <;>
    norm_num
  linarith

theorem tG_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable (tG q) := by
  apply Summable.of_norm_bounded (momentQ_sum hq 3)
  intro n
  have hn : 0 ≤ momentQ q 3 n := momentQ_nonneg hq 3 n
  rcases bit_cases (n+1) with h|h <;>
    rw [tG, Real.norm_eq_abs, abs_mul, abs_of_nonneg hn, signG, h] <;> norm_num

theorem grid_mul {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g) :
    HasSum (fun p : ℕ × ℕ => f p.1*g p.2) ((∑' n, f n)*(∑' n, g n)) := by
  have h : Summable (fun p : ℕ × ℕ => f p.1*g p.2) :=
    (hf.norm.mul_norm hg.norm).of_norm
  rw [← show (∑' p : ℕ × ℕ, f p.1*g p.2) = (∑' n, f n)*(∑' n, g n) by
    rw [h.tsum_prod]; simp only [tsum_mul_left, tsum_mul_right]]
  exact h.hasSum

def stripeG (q : ℝ) (p : ℕ × ℕ) :=
  weightG (p.1+1) (p.2+1) * fracQ q ((p.1+1)+(p.2+1))

theorem pairG {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) (p : ℕ × ℕ) :
    stripeG q p = gridG q p -
      4*(aG q p.1*tG q p.2 + tG q p.1*aG q p.2) -
      (gridG q (upGrid p) + gridG q (lowGrid p)) := by
  rcases p with ⟨m,n⟩
  simp only [stripeG, gridG, upGrid, lowGrid, aG, tG, momentQ, pow_one,
    show m+n+1+1=m+1+(n+1) by omega]
  rw [← weightG_shift, baseG_symm (m+1+(n+1)), Nat.add_comm (m+1) (n+1),
    ← weightG_shift, Nat.add_comm (n+1) (m+1), weightG_symm (n+1) (m+1)]
  unfold baseG
  push_cast
  linear_combination -weightG (m+1) (n+1) * frac_split hq (Nat.succ_pos m) (Nat.succ_pos n)

theorem cancelG {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (stripeG q) ((∑' n, gridG q (n,n)) -
      8 * (∑' n, aG q n) * (∑' n, tG q n)) := by
  have hb := gridG_sum hq
  have hu := hb.comp_injective upGrid_injective
  have hl := hb.comp_injective lowGrid_injective
  have hp := (grid_mul (aG_sum hq) (tG_sum hq)).add (grid_mul (tG_sum hq) (aG_sum hq))
  have h := (hb.hasSum.sub (hp.mul_left 4)).sub (hu.hasSum.add hl.hasSum)
  rw [tsum_eq_diagonal_add_triangles hb] at h
  simp only [Function.comp_apply] at h
  convert! h using 1
  · exact funext (pairG hq)
  · ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.cancelG
