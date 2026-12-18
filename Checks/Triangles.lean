import Absolute

noncomputable section
namespace RamanujanPi.Weber29
open Set

def upGrid (p : ℕ × ℕ) := (p.1, p.1+p.2+1)
def lowGrid (p : ℕ × ℕ) := (p.1+p.2+1, p.2)

def joinGrid : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → ℕ × ℕ
  | .inl n => (n,n)
  | .inr (.inl p) => upGrid p
  | .inr (.inr p) => lowGrid p

theorem join_bij : Function.Bijective joinGrid := by
  constructor
  · rintro (m | (⟨a,b⟩ | ⟨a,b⟩)) (n | (⟨c,d⟩ | ⟨c,d⟩)) h <;>
      simp [joinGrid, upGrid, lowGrid] at * <;> omega
  · rintro ⟨a,b⟩
    rcases lt_trichotomy a b with h | h | h
    · exact ⟨.inr (.inl (a,b-a-1)), Prod.ext rfl (show a+(b-a-1)+1=b by omega)⟩
    · subst b
      exact ⟨.inl a,rfl⟩
    · exact ⟨.inr (.inr (a-b-1,b)), Prod.ext (show a-b-1+b+1=a by omega) rfl⟩

theorem up_inj : Function.Injective upGrid := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [upGrid] at *
  omega

theorem low_inj : Function.Injective lowGrid := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp [lowGrid] at *
  omega

theorem triangles {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    ∑' p, f p = (∑' n, f (n,n)) +
      ((∑' p, f (upGrid p)) + ∑' p, f (lowGrid p)) := by
  let e := Equiv.ofBijective joinGrid join_bij
  have hs := hf.comp_injective e.injective
  have hr := hs.comp_injective Sum.inr_injective
  rw [← e.tsum_eq f]
  refine (Summable.tsum_sum (f := f ∘ e) (hs.comp_injective Sum.inl_injective) hr).trans ?_
  exact congrArg ((∑' n, f (n,n)) + ·)
    (Summable.tsum_sum (f := (f ∘ e) ∘ Sum.inr)
      (hr.comp_injective Sum.inl_injective) (hr.comp_injective Sum.inr_injective))

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.triangles
