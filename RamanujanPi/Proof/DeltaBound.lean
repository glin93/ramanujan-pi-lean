import RamanujanPi.Proof.DeltaLines

noncomputable section
namespace RamanujanPi.Weber29
open Set

private theorem mono4 {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    {a b : ℕ} (ha : a ≤ 4) (hb : b ≤ 4) :
    0 ≤ x^a*y^b ∧ x^a*y^b ≤ x^4*y^4 := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  constructor
  · positivity
  · gcongr

set_option maxHeartbeats 1000000 in
theorem baseG_bound {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    |baseG m n| ≤ 200*((m:ℝ)^4*n^4) := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hy : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 := mono4 hx hy (by decide : 0 ≤ 4) (by decide : 4 ≤ 4)
  have h1 := mono4 hx hy (by decide : 1 ≤ 4) (by decide : 3 ≤ 4)
  have h2 := mono4 hx hy (by decide : 2 ≤ 4) (by decide : 2 ≤ 4)
  have h3 := mono4 hx hy (by decide : 3 ≤ 4) (by decide : 1 ≤ 4)
  have h4 := mono4 hx hy (by decide : 4 ≤ 4) (by decide : 0 ≤ 4)
  simp only [pow_zero, pow_one, one_mul, mul_one] at h0 h1 h3 h4
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm'|hm' <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn'|hn' <;>
    simp [baseG,weightG,multG,signG,bitQ,hm',hn',abs_le] <;>
    constructor <;> linarith only [h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

def gridG (q : ℝ) (p : ℕ × ℕ) :=
  baseG (p.1+1) (p.2+1) * fracQ q (p.1+1) * fracQ q (p.2+1)

theorem gridG_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable (gridG q) := by
  have hf (n : ℕ) : 0 ≤ fracQ q (n+1) := by simpa [momentQ] using momentQ_nonneg hq 0 n
  apply Summable.of_norm_bounded ((moment_pair hq 4 4).mul_left 200)
  rintro ⟨a,b⟩
  simp only [gridG, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf a), abs_of_nonneg (hf b)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (baseG_bound (Nat.succ_pos a) (Nat.succ_pos b)) (hf a)) (hf b))
  simp only [momentQ, Nat.cast_add, Nat.cast_one, Nat.succ_eq_add_one]
  exact le_of_eq (by ring)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.gridG_sum
