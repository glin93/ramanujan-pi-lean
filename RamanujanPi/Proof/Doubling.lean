import RamanujanPi.Proof.System29

noncomputable section
namespace RamanujanPi.Weber29
open Set

def eterm (n : ℕ) (q : ℝ) := ((n:ℝ)+1)*q^(n+1)/(1-q^(n+1))
def eis2 (q : ℝ) := 1 - 24 * ∑' n, eterm n q

theorem eterm_sum {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : Summable fun n => eterm n q := by
  have hp := hq.1
  have ht := hq.2
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 1
    (r := q) (by rw [Real.norm_eq_abs, abs_of_pos hp]; exact ht))
  apply Summable.of_nonneg_of_le _ _ (h.div_const (1-q))
  · intro n
    have hn := pow_lt_one₀ hp.le ht (Nat.succ_ne_zero n)
    unfold eterm
    positivity
  · intro n
    simp only [eterm, Nat.cast_add, Nat.cast_one, pow_one]
    exact div_le_div_of_nonneg_left (by positivity) (by linarith)
      (sub_le_sub_left (pow_le_of_le_one hp.le ht.le (Nat.succ_ne_zero n)) 1)

theorem sq_mem {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : q^2 ∈ Ioo (0:ℝ) 1 :=
  ⟨pow_pos hq.1 _, pow_lt_one₀ hq.1.le hq.2 (by decide)⟩

theorem doubling {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    lambert q = 2 * eis2 (q^2) - eis2 q := by
  have hp := hq.1
  have hh : (fun n => lterm n q) = fun n => eterm n q - 2 * eterm n (q^2) := by
    funext n
    have hn := pow_lt_one₀ hp.le hq.2 (Nat.succ_ne_zero n)
    unfold lterm eterm
    rw [pow_right_comm, show 1-(q^(n+1))^2 = (1-q^(n+1))*(1+q^(n+1)) by ring]
    have hd : 0 < 1-q^(n+1) := sub_pos.mpr hn
    field_simp
    ring
  rw [lambert_sum, hh, (eterm_sum hq).tsum_sub ((eterm_sum (sq_mem hq)).mul_left 2),
    tsum_mul_left, eis2, eis2]
  ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.doubling
