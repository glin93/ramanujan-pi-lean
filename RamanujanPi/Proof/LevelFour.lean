import RamanujanPi.Proof.ParityLines

noncomputable section
namespace RamanujanPi.Weber29
open Set

theorem odd_moment {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∑' n, momentQ q 1 n = (∑' n, oddTerm q n) + 2 * ∑' n, momentQ (q^2) 1 n := by
  have hl := paired_sum (momentQ_sum hq 1).hasSum
  have hr := (paired_sum (oddTerm_sum hq).1.hasSum).add
    ((momentQ_sum (sq_mem hq) 1).hasSum.mul_left 2)
  apply hl.unique
  convert! hr using 1
  funext n
  simp only [paired, oddTerm, momentQ, bitQ, even_frac,
    show (2*n+1)%2=1 by omega, show (2*n+1+1)%2=0 by omega]
  push_cast
  ring

theorem lambert_odd {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    lambert q = 1+24*∑' n, oddTerm q n := by
  have he (t : ℝ) : eis2 t = 1-24*∑' n, momentQ t 1 n := by
    simp [eis2, momentQ, eterm, fracQ, mul_div_assoc]
  rw [doubling hq, he, he, odd_moment hq]
  ring

theorem odd_convolution {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    3*(4*(∑' n, oddTerm q n)^2) =
      (∑' n, momentQ q 3 n) + 4*(∑' n, momentQ (q^2) 3 n) - ∑' n, oddTerm q n := by
  have hl := (paired_sum (line_sum hq)).mul_left 3
  have hr := ((paired_sum (momentQ_sum hq 3).hasSum).add
    ((momentQ_sum (sq_mem hq) 3).hasSum.mul_left 4)).sub (paired_sum (oddTerm_sum hq).1.hasSum)
  apply hl.unique
  convert! hr using 1
  exact funext (pair_line q)

theorem weight_four {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    eis4 q + 4*eis4 (q^2) = 5*lambert q^2 := by
  rw [eis4_moment hq, eis4_moment (sq_mem hq), lambert_odd hq]
  linear_combination -240 * odd_convolution hq

def DiscIdentity : Prop := ∀ q, ∀ hq : q ∈ Ioo (0:ℝ) 1,
  ((eis4 q:ℂ)-eis4 (q^2)) * discQ q hq =
    16 * (16*(eis4 (q^2):ℂ)-eis4 q) * discQ (q^2) (sq_mem hq)

theorem of_disc_half (hd : DiscIdentity) (hp : HalfProduct) : Formula :=
  of_poly_half ramanujanD_eis4 (fun q hq => ⟨weight_four hq, hd q hq⟩) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.weight_four
#print axioms RamanujanPi.Weber29.of_disc_half
