import RamanujanPi.Proof.Discriminant
import Mathlib.Analysis.Calculus.Deriv.MeanValue

noncomputable section
namespace RamanujanPi.Weber29
open Set Real Topology

def termL (n : ℕ) (x : ℝ) := ((n:ℝ)+1)*x^n / (1+x^(n+1))
def lambert (q : ℝ) := 1 + 24 * q * ∑' n, termL n q

theorem log_sum_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (fun x => ∑' n, logFactor x n) (∑' n, termL n q) q := by
  obtain ⟨r,hr,hr1⟩ := exists_between hq.2
  have hp := hq.1.trans hr
  have hu : Summable (fun n : ℕ => ((n:ℝ)+1) * r^n) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := r)
      (by rw [Real.norm_eq_abs,abs_of_pos hp]; exact hr1)
    simpa [add_mul] using h.add (summable_geometric_of_lt_one hp.le hr1)
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n x => logFactor x n)
    (g' := termL) hu (isOpen_Ioo (a := 0) (b := r)) isPreconnected_Ioo ?_ ?_
    ⟨hq.1,hr⟩ (logFactor_summable hq) ⟨hq.1,hr⟩
  · intro n x hx
    have hx0 := hx.1
    unfold logFactor termL
    simpa using! ((hasDerivAt_pow (n+1) x).const_add 1).log (by positivity)
  · intro n x hx
    have hx0 := hx.1
    unfold termL
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0.le hx.2.le _) (by positivity))

theorem Uq_deriv {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Uq (Uq q * lambert q / (12*q)) q := by
  have hp := hq.1
  have hd := ((Real.hasDerivAt_log hp.ne').div_const 12).fun_add
    ((log_sum_deriv hq).const_mul 2)
  convert! hd.exp.const_mul (Real.sqrt 2) using 1
  unfold Uq lambert
  field_simp
  ring

theorem dOdds {s : ℝ} (hs : 0 < s) :
    HasDerivAt odds (12*odds s*(1-odds s)/s) s := by
  have hd := hasDerivAt_pow 12 s
  convert! hd.div (hd.const_add 1) (by positivity) using 1
  unfold odds
  push_cast
  field_simp

def logNome (s : ℝ) := -√2 * π * T s

theorem dLogNome {s : ℝ} (hs : 0 < s) :
    HasDerivAt logNome (12 / (s * Y (odds s)^2)) s := by
  have hx := odds_inside hs
  have hp := period_pos hx
  have hx0 := hx.1
  have hx1 := sub_pos.mpr hx.2
  convert! ((dR hx).comp s (dOdds hs)).const_mul (-√2 * π) using 1
  have hpi := Real.pi_pos
  field_simp

theorem logNome_mono : StrictMonoOn logNome (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · exact fun x hx => (dLogNome hx).continuousAt.continuousWithinAt
  · intro s hs
    have hp : 0 < s := interior_subset hs
    have hy := period_pos (odds_inside hp)
    rw [(dLogNome hp).deriv]
    positivity


def LambertIdentity : Prop := ∀ q ∈ Ioo (0:ℝ) 1, Y (odds (Uq q)) ^ 2 = lambert q

theorem logNome_one : logNome 1 = Real.log q0 := by
  have he : T 1 = 1 := by
    have hp := T_pos (s := 1) one_pos
    have ht := T_inv (s := 1) one_pos
    rw [inv_one, ← one_div, eq_div_iff hp.ne'] at ht
    nlinarith
  rw [logNome, he, mul_one, q0, Real.log_exp]

theorem reverse_log (hl : LambertIdentity) {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    logNome (Uq q) = Real.log q := by
  let F := fun x => logNome (Uq x) - Real.log x
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt F 0 x := by
    have hp := Uq_pos x
    have hy := period_pos (odds_inside hp)
    have hx0 := hx.1
    convert! ((dLogNome hp).comp x (Uq_deriv hx)).fun_sub
      (Real.hasDerivAt_log hx0.ne') using 1
    rw [← hl x hx]
    field_simp
    ring
  have he := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (f := F) (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx => (hd x hx).deriv) hq q0_inside
  unfold F at he
  rw [Uq_q0, logNome_one, sub_self] at he
  exact sub_eq_zero.mp he

theorem inversion_of_lambert (hl : LambertIdentity) : Inversion := by
  intro s hs
  apply logNome_mono.injOn (Uq_pos _) hs
  rw [reverse_log hl (nome_inside hs), nome, Real.log_exp]
  rfl

theorem of_lambert_product (hl : LambertIdentity) (hp : ProductIdentity) : Formula :=
  of_products (inversion_of_lambert hl) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.inversion_of_lambert
#print axioms RamanujanPi.Weber29.of_lambert_product
