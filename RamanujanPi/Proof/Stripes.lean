import RamanujanPi.Proof.CancelGrid

noncomputable section
namespace RamanujanPi.Weber29
open Set Finset

private theorem fin_heq {a b m : ℕ} (h : a = b) (ha : m < a) (hb : m < b) :
    HEq (⟨m,ha⟩ : Fin a) (⟨m,hb⟩ : Fin b) := by
  subst b
  rfl

def along : (Σ k : ℕ, Fin k) ≃ ℕ × ℕ where
  toFun p := (p.2.val, p.1-1-p.2.val)
  invFun p := ⟨p.1+p.2+1, ⟨p.1,by omega⟩⟩
  left_inv := by
    rintro ⟨k,⟨m,hm⟩⟩
    dsimp
    have hk : m+(k-1-m)+1=k := by omega
    exact Sigma.ext hk (fin_heq hk _ _)
  right_inv := by
    rintro ⟨m,n⟩
    simp

def singleQ (q : ℝ) (k : ℕ) :=
  (5*momentQ q 3 k - 6*momentQ q 2 k + momentQ q 1 k)/6

theorem along_sum (q : ℝ) (k : ℕ) :
    ∑' i : Fin k, stripe q (along ⟨k,i⟩) = singleQ q k := by
  rw [tsum_fintype]
  have hh : ∀ i : Fin k, stripe q (along ⟨k,i⟩) =
      kernelW (↑(i.val+1)) ((k:ℝ)-i.val) * fracQ q (k+1) := by
    intro i
    change kernelW (↑(i.val+1)) (↑(k-1-i.val+1)) *
      fracQ q (i.val+1+(k-1-i.val+1)) = _
    rw [show i.val+1+(k-1-i.val+1)=k+1 by omega,
      show k-1-i.val+1=k-i.val by omega, Nat.cast_sub i.isLt.le]
  simp_rw [hh]
  rw [← sum_mul, Fin.sum_univ_eq_sum_range
    (fun i => kernelW (↑(i+1)) ((k:ℝ)-i)) k, kernel_pos_sum]
  unfold singleQ momentQ
  ring

theorem convolution {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∑' k, singleQ q k = (∑' n, gridB q (n,n)) + 2 * (∑' n, momentQ q 1 n)^2 := by
  have h := cancel_grid hq
  have hs := h.summable.comp_injective along.injective
  rw [← h.tsum_eq, ← along.tsum_eq (stripe q)]
  exact (tsum_congr (along_sum q)).symm.trans hs.tsum_sigma.symm

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.convolution
