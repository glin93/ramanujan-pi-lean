import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

noncomputable section
namespace RamanujanPi

def term (n : ℕ) : ℝ :=
  (Nat.factorial (4*n) : ℝ) * (1103 + 26390 * (n : ℝ)) /
    ((Nat.factorial n : ℝ)^4 * 396^(4*n))

def poch (x : ℝ) (n : ℕ) : ℝ := (ascPochhammer ℝ n).eval x

theorem factorial_four (n : ℕ) :
    (Nat.factorial (4*n) : ℝ) =
    256^n * poch (1/4) n * poch (1/2) n * poch (3/4) n * Nat.factorial n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    rw [show 4 * (n+1) = 4*n+4 by omega]
    simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ih,
      poch, ascPochhammer_succ_eval, pow_succ]
    push_cast
    ring

/-- Coefficient of ₃F₂(1/4,1/2,3/4;1,1;z). -/
def coeff (n : ℕ) : ℝ :=
  poch (1/4) n * poch (1/2) n * poch (3/4) n / (Nat.factorial n : ℝ)^3

def z : ℝ := 1 / 99^4

theorem term_eq (n : ℕ) :
    term n = (1103 + 26390 * (n : ℝ)) * coeff n * z^n := by
  unfold term coeff z
  rw [factorial_four, pow_mul, show (396 : ℝ)^4 = 256 * 99^4 by norm_num,
    mul_pow, div_pow, one_pow]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by positivity
  field_simp

theorem term_pos (n : ℕ) : 0 < term n := by
  unfold term
  positivity

theorem coeff_pos (n : ℕ) : 0 < coeff n := by
  have h := term_pos n
  rw [term_eq] at h
  by_contra! hn
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn) (by unfold z; positivity))) h

theorem coeff_step (n : ℕ) :
    coeff (n+1) = coeff n *
      ((1/4 + n) * (1/2 + n) * (3/4 + n) / (1 + (n : ℝ))^3) := by
  simp only [coeff, poch, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
  rw [add_comm (n : ℝ) 1]
  field_simp

theorem coeff_le (n : ℕ) : coeff (n+1) ≤ coeff n := by
  rw [coeff_step]
  apply mul_le_of_le_one_right (coeff_pos n).le
  apply (div_le_one (by positivity)).2
  rw [pow_succ, sq]
  gcongr <;> norm_num

/-- Uniform bound, including the unusually large first ratio. -/
theorem term_step (n : ℕ) : term (n+1) ≤ (25 * z) * term n := by
  rw [term_eq, term_eq, pow_succ, Nat.cast_add, Nat.cast_one]
  have hz : 0 < z := by unfold z; positivity
  have hc := coeff_pos n
  have hc' := coeff_pos (n+1)
  calc
    _ ≤ (25 * (1103 + 26390 * (n : ℝ))) * coeff n * (z^n * z) := by
      gcongr
      · linarith [Nat.cast_nonneg (α := ℝ) n]
      · exact coeff_le n
    _ = _ := by ring

theorem summable_term : Summable term := by
  apply summable_of_ratio_norm_eventually_le (r := 25*z) (by norm_num [z])
  exact Filter.Eventually.of_forall fun n => by
    simpa only [Real.norm_eq_abs, abs_of_pos (term_pos _)] using term_step n

end RamanujanPi
