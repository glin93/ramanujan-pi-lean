import RamanujanPi.Proof.CertDeriv
import RamanujanPi.Proof.PackedProof

noncomputable section
open PolyCert
namespace RamanujanPi.Weber29.Certificate
open CertExpr Filter Topology

set_option maxHeartbeats 1500000 in
theorem eval_B (t z : ℝ) : ev t z B = branchXY t z := by
  simp only [B,ev,branchXY]
  push_cast
  ring

theorem eval_U (t : ℝ) : onZ U t = partialU t := by
  have hx := hasDerivAt_id' t
  have hy := hasDerivAt_const t (implicitZ t)
  have h := ev_deriv hx hy B
  simp only [eval_B,mul_one,mul_zero,add_zero] at h
  exact h.unique ((plane_analytic (t,implicitZ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun a => (a,implicitZ t)) t (hx.prodMk hy))

theorem eval_V (t : ℝ) : onZ V t = partialV t := by
  have hx := hasDerivAt_const (implicitZ t) t
  have hy := hasDerivAt_id' (implicitZ t)
  have h := ev_deriv hx hy B
  simp only [eval_B,mul_one,mul_zero,zero_add] at h
  exact h.unique ((plane_analytic (t,implicitZ t)).differentiableAt.hasFDerivAt.comp_hasDerivAt
    (f := fun a => (t,a)) (implicitZ t) (hx.prodMk hy))

@[simp] theorem at_mul (p q : CertExpr) (t : ℝ) :
    onZ (p*q) t = onZ p t * onZ q t := rfl
@[simp] theorem at_add (p q : CertExpr) (t : ℝ) :
    onZ (p+q) t = onZ p t + onZ q t := rfl
@[simp] theorem at_sub (p q : CertExpr) (t : ℝ) :
    onZ (p-q) t = onZ p t - onZ q t := ev_sub _ _ _ _
@[simp] theorem at_atom (c : ℤ) (i j : ℕ) (t : ℝ) :
    onZ (atom c i j) t = (c:ℝ)*t^i*implicitZ t^j := rfl

theorem eval_D (p : CertExpr) : onZ (D p) =ᶠ[𝓝 0] alongD partialV (onZ p) := by
  refine EventuallyEq.trans (Eventually.of_forall fun t => ?_) (along_formula p).symm
  simp [D,eval_V,eval_U]

theorem eval_P : onZ P = polyP := by
  funext t
  simp [P,polyP,eval_V]

theorem eval_N : onZ N = polyN := by
  funext t
  simp [N,polyN,eval_P,eval_U]

theorem eval_A : onZ A =ᶠ[𝓝 0] numeratorJ partialV polyN polyP := by
  filter_upwards [eval_D N,eval_D P] with t hn hp
  rw [A,at_sub,at_mul,at_mul,hn,hp,eval_N,eval_P]
  rfl

theorem eval_C : onZ C = denominatorJ partialV polyN polyP := by
  funext t
  rw [C,at_mul,at_mul,eval_V,eval_P,eval_N]
  rfl

theorem eval_DA : onZ (D A) =ᶠ[𝓝 0] alongD partialV (numeratorJ partialV polyN polyP) := by
  filter_upwards [eval_D A,eval_A.eventuallyEq_nhds] with t h he
  rw [h,alongD,alongD,he.deriv_eq]

end RamanujanPi.Weber29.Certificate
#print axioms RamanujanPi.Weber29.Certificate.eval_DA
