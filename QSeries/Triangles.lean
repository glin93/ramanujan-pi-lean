/-
Copyright (c) 2026 Zehao Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zehao Lin
-/
module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Decomposing a double series into two triangles and the diagonal
-/

@[expose] public section

namespace QSeries

/-- Parametrize pairs above the diagonal. -/
def upGrid (p : ℕ × ℕ) := (p.1, p.1 + p.2 + 1)

/-- Parametrize pairs below the diagonal. -/
def lowGrid (p : ℕ × ℕ) := (p.1 + p.2 + 1, p.2)

/-- Combine the diagonal and both triangles into a single enumeration. -/
def joinGrid : ℕ ⊕ ((ℕ × ℕ) ⊕ (ℕ × ℕ)) → ℕ × ℕ
  | .inl n => (n, n)
  | .inr (.inl p) => upGrid p
  | .inr (.inr p) => lowGrid p

theorem joinGrid_bijective : Function.Bijective joinGrid := by
  constructor
  · rintro (m | (⟨a, b⟩ | ⟨a, b⟩)) (n | (⟨c, d⟩ | ⟨c, d⟩)) h <;>
      simp [joinGrid, upGrid, lowGrid] at * <;> omega
  · rintro ⟨a, b⟩
    rcases lt_trichotomy a b with h | h | h
    · exact ⟨.inr (.inl (a, b - a - 1)), Prod.ext rfl (show a + (b - a - 1) + 1 = b by omega)⟩
    · subst b
      exact ⟨.inl a, rfl⟩
    · exact ⟨.inr (.inr (a - b - 1, b)), Prod.ext (show a - b - 1 + b + 1 = a by omega) rfl⟩

theorem upGrid_injective : Function.Injective upGrid := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp [upGrid] at *
  omega

theorem lowGrid_injective : Function.Injective lowGrid := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp [lowGrid] at *
  omega

/-- Split a summable double series into its diagonal and two strict triangles. -/
theorem tsum_eq_diagonal_add_triangles {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f : ℕ × ℕ → E} (hf : Summable f) :
    ∑' p, f p = (∑' n, f (n, n)) +
      ((∑' p, f (upGrid p)) + ∑' p, f (lowGrid p)) := by
  let e := Equiv.ofBijective joinGrid joinGrid_bijective
  have hs := hf.comp_injective e.injective
  have hr := hs.comp_injective Sum.inr_injective
  rw [← e.tsum_eq f]
  refine (Summable.tsum_sum (f := f ∘ e) (hs.comp_injective Sum.inl_injective) hr).trans ?_
  exact congrArg ((∑' n, f (n, n)) + ·)
    (Summable.tsum_sum (f := (f ∘ e) ∘ Sum.inr)
      (hr.comp_injective Sum.inl_injective) (hr.comp_injective Sum.inr_injective))

end QSeries
