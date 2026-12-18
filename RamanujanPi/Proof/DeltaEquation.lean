import RamanujanPi.Proof.DeltaDeriv

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

theorem Gq_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    15*Gq q = 16*eis4 (q^2)-eis4 q := by
  have h : ∑' n, tG q n = 16*(∑' n, momentQ (q^2) 3 n) - ∑' n, momentQ q 3 n := by
    apply (paired_sum (tG_sum hq).hasSum).unique
    convert! (((momentQ_sum (sq_mem hq) 3).hasSum.mul_left 16).sub
      (paired_sum (momentQ_sum hq 3).hasSum)) using 1
    funext n
    simp only [paired,tG,signG,bitQ,momentQ,even_frac,
      show (2*n+1)%2=1 by omega,show (2*n+1+1)%2=0 by omega]
    push_cast
    ring
  rw [Gq,h,eis4_moment (sq_mem hq),eis4_moment hq]
  ring

theorem aG_eq {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    24*(∑' n, aG q n) = eis2 q - lambert q := by
  have h : ∑' n, aG q n = -(∑' n, momentQ q 1 n) - ∑' n, oddTerm q n := by
    apply (aG_sum hq).hasSum.unique
    convert! ((momentQ_sum hq 1).hasSum.neg.sub (oddTerm_sum hq).1.hasSum) using 1
    funext n
    unfold aG multG oddTerm
    ring
  have he : eis2 q = 1-24*∑' n, momentQ q 1 n := by
    simp [eis2,momentQ,eterm,fracQ,mul_div_assoc]
  rw [he,lambert_odd hq,h]
  ring

theorem Gq_equation {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt Gq ((eis2 q-lambert q)*Gq q/(3*q)) q := by
  have hp := hq.1
  convert! Gq_deriv (x := q) (by rw [abs_of_pos hp]; exact hq.2) using 1
  rw [← aG_eq hq, Gq]
  field_simp
  nlinarith only [sum_derivG hq]

theorem L_equation {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt lambert ((eis2 q*lambert q+2*lambert q^2-3*Gq q)/(6*q)) q := by
  have he : lambert =ᶠ[𝓝 q] fun t => 2 * eis2 (t^2) - eis2 t := by
    filter_upwards [isOpen_Ioo.mem_nhds hq] with t ht using doubling ht
  have hs := (ramanujanD_eis4 (q^2) (sq_mem hq)).comp (h := fun t : ℝ => t^2) q
    (hasDerivAt_pow 2 q)
  have hl := ((hs.const_mul 2).sub (ramanujanD_eis4 q hq)).congr_of_eventuallyEq he
  have hp := hq.1
  have ht := weight_four hq
  rw [doubling hq] at ht
  convert! hl using 1
  rw [doubling hq]
  norm_num
  field_simp
  nlinarith only [ht,Gq_eq hq]

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.Gq_equation
#print axioms RamanujanPi.Weber29.L_equation
