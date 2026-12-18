import RamanujanPi.Proof.WeightFour

noncomputable section
namespace RamanujanPi.Weber29
open Set ModularForm UpperHalfPlane
open scoped Real

def axis (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) : ℍ :=
  ⟨((-Real.log q / (2*π) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, add_zero, mul_one]
    exact div_pos (neg_pos.mpr (Real.log_neg hq.1 hq.2)) (by positivity)⟩

theorem axis_exp {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    Complex.exp (2 * π * Complex.I * axis q hq) = (q:ℂ) := by
  have h : Complex.exp ((Real.log q:ℝ):ℂ) = (q:ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_log hq.1]
  refine Eq.trans (congrArg Complex.exp ?_) h
  change 2 * (π:ℂ) * Complex.I * (((-Real.log q / (2*π) : ℝ) : ℂ) * Complex.I) = _
  push_cast
  have hn : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  simp [Complex.I_sq]

def discQ (q : ℝ) (hq : q ∈ Ioo (0:ℝ) 1) := discriminant (axis q hq)

theorem discQ_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    (Uq q : ℂ)^12 * discQ q hq = 64 * discQ (q^2) (sq_mem hq) := by
  apply disc_product hq _ _ (axis_exp hq)
  rw [axis_exp (sq_mem hq), Complex.ofReal_pow]

def PolyLevel (C : ℝ → ℝ) : Prop := ∀ q, ∀ hq : q ∈ Ioo (0:ℝ) 1,
  C q + 4*C (q^2) = 5 * lambert q ^ 2 ∧
  ((C q:ℂ)-C (q^2)) * discQ q hq =
    16 * (16*(C (q^2):ℂ)-C q) * discQ (q^2) (sq_mem hq)

theorem level_of_real {C : ℝ → ℝ}
    (h : ∀ q ∈ Ioo (0 : ℝ) 1, C q + 4 * C (q ^ 2) = 5 * lambert q ^ 2 ∧
      4 * (C q - C (q ^ 2)) = Uq q ^ 12 * (16 * C (q ^ 2) - C q)) : LevelTwo C := by
  intro q hq
  obtain ⟨hs, hr⟩ := h q hq
  have hp := Uq_pos q
  have ha : C q = (1+3*xq q)*lambert q^2 := by
    unfold xq odds
    field_simp
    linear_combination ((1+4*Uq q^12)*hs + hr)/5
  exact ⟨ha, by linear_combination (hs-ha)/4⟩

theorem level_of_poly {C : ℝ → ℝ} (h : PolyLevel C) : LevelTwo C := by
  apply level_of_real
  intro q hq
  obtain ⟨hs,hd⟩ := h q hq
  have hr : 4*(C q-C (q^2)) = Uq q^12*(16*C (q^2)-C q) := by
    suffices he : 4*((C q:ℂ)-C (q^2)) = (Uq q:ℂ)^12*(16*C (q^2)-C q) by
      exact_mod_cast he
    apply mul_right_cancel₀ (show discQ q hq ≠ 0 from discriminant_ne_zero _)
    linear_combination 4*hd - (16*(C (q^2):ℂ)-C q)*discQ_eq hq
  exact ⟨hs, hr⟩

theorem of_poly_product {C : ℝ → ℝ} (hr : RamanujanD C) (ht : PolyLevel C)
    (hp : ProductIdentity) : Formula :=
  of_weight_four_product hr (level_of_poly ht) hp

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.of_poly_product
