import RamanujanPi.Proof.Absolute
import QSeries.Triangles

noncomputable section
open QSeries
namespace RamanujanPi.Weber29
open Set

def stripe (q : ℝ) (p : ℕ × ℕ) :=
  kernelW (↑(p.1+1)) (↑(p.2+1)) * fracQ q ((p.1+1)+(p.2+1))

theorem cancel_grid {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasSum (stripe q) ((∑' n, gridB q (n,n)) + 2 * (∑' n, momentQ q 1 n)^2) := by
  have hb := gridB_sum hq
  have hu := hb.comp_injective upGrid_injective
  have hl := hb.comp_injective lowGrid_injective
  have hp := moment_pair hq 1 1
  have ht := tsum_eq_diagonal_add_triangles hb
  have he : (∑' p : ℕ × ℕ, momentQ q 1 p.1 * momentQ q 1 p.2) =
      (∑' n, momentQ q 1 n)^2 := by
    rw [hp.tsum_prod, sq]
    simp only [tsum_mul_left, tsum_mul_right]
  have h := (hb.hasSum.add (hp.hasSum.mul_left 2)).sub (hu.hasSum.add hl.hasSum)
  rw [ht, he] at h
  simp only [Function.comp_apply] at h
  convert! h using 1
  · funext p
    obtain ⟨m,n⟩ := p
    have hs := pair_split hq (Nat.succ_pos m) (Nat.succ_pos n)
    simp only [stripe, gridB, momentQ, pow_one, upGrid, lowGrid]
    simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one,
      show m+1+(n+1) = m+n+1+1 by omega] at hs ⊢
    linear_combination -hs
  · ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.cancel_grid
