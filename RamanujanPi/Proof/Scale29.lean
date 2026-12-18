import RamanujanPi.Proof.Schwarzian29

noncomputable section
namespace RamanujanPi.Weber29
open Set Filter Topology

def systemAt (Y K M : ℝ → ℝ) (q : ℝ) : Prop :=
  HasDerivAt Y (Y q*K q/q) q ∧
  HasDerivAt K (K q*M q/q) q ∧
  HasDerivAt M ((M q^2/2+potential (Y q)*K q^2)/q) q

theorem base_system {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    systemAt rootU speed accel q :=
  ⟨root_deriv hq, speed_deriv hq, accel_deriv hq⟩

def Y29 (q : ℝ) := rootU (q^29)
def K29 (q : ℝ) := 29*speed (q^29)
def M29 (q : ℝ) := 29*accel (q^29)

theorem scale_system {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    systemAt Y29 K29 M29 q := by
  have hp := hq.1
  have ht : q^29 ∈ Ioo (0:ℝ) 1 := ⟨pow_pos hp _,pow_lt_one₀ hp.le hq.2 (by decide)⟩
  have hd := hasDerivAt_pow 29 q
  refine ⟨?_,?_,?_⟩
  · convert! (root_deriv ht).comp (h := fun x : ℝ => x^29) q hd using 1
    norm_num [Y29,K29]
    field_simp
  · convert! ((speed_deriv ht).comp (h := fun x : ℝ => x^29) q hd).const_mul 29 using 1
    norm_num [K29,M29]
    field_simp
  · convert! ((accel_deriv ht).comp (h := fun x : ℝ => x^29) q hd).const_mul 29 using 1
    norm_num [K29,M29,Y29]
    field_simp

theorem K29_limit : Tendsto K29 (𝓝[>] 0) (𝓝 (29/24)) := by
  have hh : ContinuousAt K29 0 := by
    have ht : ContinuousAt lambert ((0:ℝ)^29) := by simpa using L_dzero.continuousAt
    exact ((ht.comp (f := fun x : ℝ => x^29) (continuousAt_id.pow 29)).div_const 24).const_mul 29
  simpa [K29,speed,lambert_zero,div_eq_mul_inv] using
    hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))

theorem M29_limit : Tendsto M29 (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun q : ℝ => q) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : Tendsto (fun q : ℝ => q^29) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hi.pow 29, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq using pow_pos (show 0 < q from hq) 29
  have hl := L_dzero.continuousAt.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [lambert_zero] at hl
  simpa using! (((dl_zero.div hl one_ne_zero).comp hp).const_mul 29)

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.scale_system
#print axioms RamanujanPi.Weber29.K29_limit
#print axioms RamanujanPi.Weber29.M29_limit
