import RamanujanPi.Proof.DeltaSum

noncomputable section
namespace RamanujanPi.Weber29
open Set

def Gq (q : ℝ) := 1+16*∑' n, tG q n

def major4 (r : ℝ) (n : ℕ) := ((n:ℝ)+1)^4*r^n/(1-r)^2

theorem major4_sum {r : ℝ} (hr : 0 < r) (hr1 : r < 1) : Summable (major4 r) := by
  have h := (summable_nat_add_iff 1).mpr (summable_pow_mul_geometric_of_norm_lt_one 4
    (r := r) (by rw [Real.norm_eq_abs, abs_of_pos hr]; exact hr1))
  refine ((h.div_const r).div_const ((1-r)^2)).congr ?_
  intro n
  simp only [major4, Nat.cast_add, Nat.cast_one, pow_succ r]
  field_simp

theorem minus_bound {x r : ℝ} (hx : |x| < r) (hr : r < 1) (n : ℕ) :
    1-r ≤ 1-x^(n+1) := by
  have h : |x|^(n+1) ≤ |x| :=
    pow_le_of_le_one (abs_nonneg _) (hx.trans hr).le (Nat.succ_ne_zero _)
  rw [← abs_pow] at h
  linarith [le_abs_self (x^(n+1))]

theorem Gq_deriv {x : ℝ} (hx : |x| < 1) :
    HasDerivAt Gq (16 * ∑' n, dtermG n x) x := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr0 := (abs_nonneg x).trans_lt hxr
  have h : HasDerivAt (fun y => ∑' n, tG y n) (∑' n, dtermG n x) x := by
    refine hasDerivAt_tsum_of_isPreconnected (g := fun n y => tG y n) (g' := dtermG)
      (major4_sum hr0 hr) (isOpen_Ioo (a := -r) (b := r)) isPreconnected_Ioo ?_ ?_
      (show (0:ℝ) ∈ Ioo (-r) r by exact ⟨neg_neg_of_pos hr0,hr0⟩)
      (by simp [tG,momentQ,fracQ]) (abs_lt.mp hxr)
    · intro n y hy
      have hp := (sub_pos.mpr hr).trans_le (minus_bound (abs_lt.mpr hy) hr n)
      have hi := hasDerivAt_pow (n+1) y
      convert! ((hi.div (hi.const_sub 1) hp.ne').const_mul (((n:ℝ)+1)^3)).const_mul
        (signG (n+1)) using 1
      simp only [dtermG, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      ring
    · intro n y hy
      have hyr := abs_lt.mpr hy
      have hb := minus_bound hyr hr n
      have h0 := sub_pos.mpr hr
      have hp := h0.trans_le hb
      have hs : |signG (n+1)| = 1 := by
        rcases bit_cases (n+1) with e|e <;> rw [signG,e] <;> norm_num
      rw [dtermG, major4, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, hs, one_mul,
        abs_pow, abs_pow, abs_pow, abs_of_pos hp, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      gcongr
  exact (h.const_mul 16).const_add 1

theorem Gq_zero : Gq 0 = 1 := by simp [Gq,tG,momentQ,fracQ]

theorem Gq_dzero : HasDerivAt Gq (-16) 0 := by
  have h := Gq_deriv (x := 0) (by norm_num)
  rw [tsum_eq_single 0 (fun n hn => by simp [dtermG, zero_pow hn])] at h
  norm_num [dtermG, signG, bitQ] at h
  exact h

theorem L_dzero : HasDerivAt lambert 24 0 := by
  have h := lambert_deriv (x := 0) (by norm_num)
  rw [tsum_eq_single 0 (fun n hn => by simp [jet, zero_pow hn])] at h
  norm_num [jet] at h
  exact h

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.Gq_deriv
#print axioms RamanujanPi.Weber29.Gq_dzero
