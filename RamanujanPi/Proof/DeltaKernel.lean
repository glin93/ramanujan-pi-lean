import RamanujanPi.Proof.LevelFour

noncomputable section
namespace RamanujanPi.Weber29

def signG (n : ℕ) : ℝ := 1-2*bitQ n
def multG (n : ℕ) : ℝ := -1-bitQ n

def weightG (m n : ℕ) : ℝ :=
  let x : ℝ := m
  let y : ℝ := n
  if m%2=0 then
    if n%2=0 then (x^2+x*y+y^2)^2
    else -y^4-2*x*y^3+3*x^2*y^2+4*x^3*y
  else
    if n%2=0 then -x^4-2*y*x^3+3*y^2*x^2+4*y^3*x
    else -4*x*y^3-9*x^2*y^2-4*x^3*y

def baseG (m n : ℕ) : ℝ := weightG m n +
  4*(multG m*m*signG n*n^3 + multG n*n*signG m*m^3)

theorem weightG_shift (m n : ℕ) : weightG m n = baseG m (m+n) := by
  unfold baseG multG signG bitQ weightG
  rcases (show m%2=0 ∨ m%2=1 by omega) with hm|hm <;>
    rcases (show n%2=0 ∨ n%2=1 by omega) with hn|hn <;>
    simp [Nat.add_mod,hm,hn] <;> ring

theorem weightG_symm (m n : ℕ) : weightG m n = weightG n m := by
  unfold weightG
  split_ifs <;> ring

theorem baseG_symm (m n : ℕ) : baseG m n = baseG n m := by
  unfold baseG
  rw [weightG_symm m n]
  ring

theorem baseG_diag (m : ℕ) : baseG m m = signG m * m^4 := by
  simpa [weightG,signG,bitQ] using (weightG_shift m 0).symm
    |>.trans (show weightG m 0 = signG m*m^4 by
      rcases (show m%2=0 ∨ m%2=1 by omega) with h|h <;> simp [weightG,signG,bitQ,h] <;> ring)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.weightG_shift
#print axioms RamanujanPi.Weber29.baseG_diag
