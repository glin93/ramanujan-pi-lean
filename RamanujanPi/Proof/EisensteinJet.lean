import RamanujanPi.Proof.Stripes

noncomputable section
namespace RamanujanPi.Weber29
open Set ArithmeticFunction
open scoped ArithmeticFunction.sigma

def ejet (n : ℕ) (q : ℝ) := ((n:ℝ)+1)^2*q^n/(1-q^(n+1))^2

theorem ejet_bound {q r : ℝ} (hq : q ∈ Ioo (0:ℝ) r) (hr : r < 1) (n : ℕ) :
    1-r ≤ 1-q^(n+1) :=
  sub_le_sub_left ((pow_le_of_le_one hq.1.le (hq.2.trans hr).le
    (Nat.succ_ne_zero n)).trans hq.2.le) 1

theorem eis2_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt eis2 (-(24 * ∑' n, ejet n q)) q := by
  obtain ⟨r,hqr,hr⟩ := exists_between hq.2
  have hr0 := hq.1.trans hqr
  have h : HasDerivAt (fun y => ∑' n, eterm n y) (∑' n, ejet n q) q := by
    refine hasDerivAt_tsum_of_isPreconnected (g := eterm) (g' := ejet)
      (major_sum hr0 hr) (isOpen_Ioo (a := 0) (b := r)) isPreconnected_Ioo ?_ ?_
      (show q ∈ Ioo (0:ℝ) r from ⟨hq.1,hqr⟩) (eterm_sum hq) ⟨hq.1,hqr⟩
    · intro n y hy
      have hp := (sub_pos.mpr hr).trans_le (ejet_bound hy hr n)
      have hi := hasDerivAt_pow (n+1) y
      convert! (hi.const_mul ((n:ℝ)+1)).div (hi.const_sub 1) hp.ne' using 1
      simp only [ejet, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      ring
    · intro n y hy
      have hb := ejet_bound hy hr n
      have h0 := sub_pos.mpr hr
      have hp := h0.trans_le hb
      have hy0 := hy.1
      have hyr := hy.2
      rw [ejet, major, Real.norm_eq_abs, abs_of_pos (by positivity)]
      gcongr
  exact (h.const_mul 24).const_sub 1

theorem eis4_moment {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    eis4 q = 1 + 240 * ∑' n, momentQ q 3 n := by
  rw [eis4, ← tsum_pow_div_one_sub_eq_tsum_sigma
    (show ‖q‖ < 1 by rw [Real.norm_eq_abs, abs_of_pos hq.1]; exact hq.2)]
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ => (n:ℝ)^3*q^n/(1-q^n))]
  simp [momentQ, fracQ, mul_div_assoc]

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.eis2_deriv
#print axioms RamanujanPi.Weber29.eis4_moment
