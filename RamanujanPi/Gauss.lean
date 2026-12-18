import Mathlib.Analysis.Complex.CauchyIntegral
import RamanujanPi.Asymptotic
import RamanujanPi.Derivative
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace RamanujanPi.Gauss
open Filter Topology

variable {c : ℕ → ℂ} {x : ℂ}
def moment (c : ℕ → ℂ) (d : ℕ) (x : ℂ) := ∑' n : ℕ, (n:ℂ)^d * c n * x^n

theorem summ (hc : ∀ n, ‖c n‖ ≤ 1) (d : ℕ) (hx : ‖x‖ < 1) :
    Summable (fun n : ℕ => (n:ℂ)^d * c n * x^n) := by
  apply Summable.of_norm_bounded (summable_pow_mul_geometric_of_norm_lt_one d
    (r := ‖x‖) (by simpa using hx))
  intro n
  simp only [norm_mul, norm_pow, Complex.norm_natCast]
  gcongr
  exact mul_le_of_le_one_right (by positivity) (hc n)

def slope (c : ℕ → ℂ) (d n : ℕ) (x : ℂ) := (n:ℂ)^d * c n * (n * x^(n-1))

theorem diff (hc : ∀ n, ‖c n‖ ≤ 1) (d : ℕ) (hx : ‖x‖ < 1) :
    HasDerivAt (moment c d) (∑' n, slope c d n x) x ∧
    Summable (fun n => slope c d n x) := by
  obtain ⟨r,hxr,hr⟩ := exists_between hx
  have hr0 := (norm_nonneg x).trans_lt hxr
  have hu := (summable_pow_mul_geometric_of_norm_lt_one (d+1)
    (r := r) (by rwa [Real.norm_eq_abs, abs_of_pos hr0])).div_const r
  have hball : x ∈ Metric.ball (0:ℂ) r := by simpa using hxr
  have hb (n : ℕ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) r) :
      ‖slope c d n w‖ ≤ (n:ℝ)^(d+1) * r^n / r := by
    have hw' : ‖w‖ ≤ r := le_of_lt (by simpa using hw)
    simp only [slope, norm_mul, norm_pow, Complex.norm_natCast]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) (hc n)) (by positivity))
    cases n with
    | zero => simp
    | succ n =>
      rw [pow_succ r, ← mul_assoc _ (r^n) r, mul_div_cancel_right₀ _ hr0.ne', pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw' _) (by positivity))
        (by positivity)
  exact ⟨hasDerivAt_tsum_of_isPreconnected (g := fun (n : ℕ) w => (n:ℂ)^d*c n*w^n)
    (g' := slope c d) hu Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (fun n w _ => (hasDerivAt_pow n w).const_mul _) hb hball (summ hc d hx) hball,
    Summable.of_norm_bounded hu (fun n => hb n x hball)⟩

theorem euler (hc : ∀ n, ‖c n‖ ≤ 1) (d : ℕ) (hx : ‖x‖ < 1) :
    x * deriv (moment c d) x = moment c (d+1) x := by
  rw [(diff hc d hx).1.deriv, ← tsum_mul_left]
  apply tsum_congr
  intro n
  cases n with
  | zero => simp [slope]
  | succ n => simp only [slope, Nat.add_sub_cancel, pow_succ x, pow_succ]; ring

theorem ode {a b : ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (hs : ∀ n : ℕ, ((n:ℂ)+1)^2*c (n+1) = (n+a)*(n+b)*c n)
    (hx : ‖x‖ < 1) :
    x*(x-1)*deriv (deriv (moment c 0)) x + ((a+b+1)*x-1)*deriv (moment c 0) x +
      a*b*moment c 0 x = 0 := by
  have he : (fun w => w * deriv (moment c 0) w) =ᶠ[𝓝 x] moment c 1 :=
    (isOpen_lt continuous_norm continuous_const |>.eventually_mem hx).mono
      (fun _ h => euler hc 0 h)
  have hd := (diff hc 1 hx).1.congr_of_eventuallyEq he
  have hf := (diff hc 0 hx).1.differentiableAt
  have hd' : DifferentiableAt ℂ (deriv (moment c 0)) x := by
    apply AnalyticAt.differentiableAt
    apply AnalyticAt.deriv
    exact DifferentiableOn.analyticAt (s := Metric.ball 0 1)
      (fun y hy => (diff hc 0 (by simpa using hy : ‖y‖ < 1)).1.differentiableAt.differentiableWithinAt)
      (Metric.isOpen_ball.mem_nhds (by simpa using hx))
  have h := hd.unique ((hasDerivAt_id' x).mul hd'.hasDerivAt)
  have hr : ∑' n, slope c 1 n x = moment c 2 x + (a+b)*moment c 1 x + a*b*moment c 0 x := by
    rw [(diff hc 1 hx).2.tsum_eq_zero_add, show slope c 1 0 x = 0 by simp [slope], zero_add]
    unfold moment
    rw [← tsum_mul_left, ← tsum_mul_left, ← (summ hc 2 hx).tsum_add ((summ hc 1 hx).mul_left _),
      ← ((summ hc 2 hx).add ((summ hc 1 hx).mul_left _)).tsum_add ((summ hc 0 hx).mul_left _)]
    apply tsum_congr
    intro n
    simp only [slope, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    linear_combination x^n * hs n
  rw [← euler hc 1 hx, (diff hc 1 hx).1.deriv, ← euler hc 0 hx, h] at hr
  linear_combination -hr

end RamanujanPi.Gauss

namespace RamanujanPi
open Gauss

theorem hyper_ode {a b : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (hb : b ∈ Set.Icc (0:ℝ) 1)
    {x : ℂ} (hx : ‖x‖ < 1) :
    let f : ℂ → ℂ := ordinaryHypergeometric (a:ℂ) (b:ℂ) 1
    x*(x-1)*deriv (deriv f) x + (((a:ℂ)+b+1)*x-1)*deriv f x + a*b*f x = 0 := by
  let c := ordinaryHypergeometricCoefficient (a:ℂ) (b:ℂ) 1
  have hs (n : ℕ) : ((n:ℂ)+1)^2*c (n+1) = (n+(a:ℂ))*(n+(b:ℂ))*c n := by
    simp only [c, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hn2 : 1+(n:ℂ) ≠ 0 := by rwa [add_comm]
    have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    field_simp
    ring
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := by
    induction n with
    | zero => norm_num [c,ordinaryHypergeometricCoefficient]
    | succ n ih =>
      have e := congrArg norm (hs n)
      have eq (r : ℝ) (hr : 0 ≤ r) : ‖(n:ℂ)+r‖ = n+r := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity)]
      rw [norm_mul _ (c (n+1)), norm_mul _ (c n), norm_mul _ ((n:ℂ)+b), norm_pow, eq a ha.1, eq b hb.1,
        ← Complex.ofReal_one, eq 1 zero_le_one] at e
      apply le_of_mul_le_mul_left _ (show 0 < ((n:ℝ)+1)^2 by positivity)
      rw [e, mul_one, sq]
      exact (mul_le_of_le_one_right (by have := ha.1; have := hb.1; positivity) ih).trans
        (mul_le_mul (by gcongr; exact ha.2) (by gcongr; exact hb.2)
          (by have := hb.1; positivity) (by positivity))
  have hem : (ordinaryHypergeometric (a:ℂ) (b:ℂ) 1 : ℂ → ℂ) = moment c 0 := by
    funext w
    simp [ordinaryHypergeometric_eq_tsum, moment, c, ordinaryHypergeometricCoefficient]
  dsimp only
  rw [hem]
  exact ode hc hs hx

end RamanujanPi
