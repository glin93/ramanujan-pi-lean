/-
Copyright (c) 2026 Zehao Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zehao Lin
-/
module

public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import PolyCert.Radix

/-!
# Bounds for Kronecker substitution
-/

@[expose] public section

namespace PolyCert
open Finset

/-- Integer evaluation, bound on coefficient mass, and bound on the first degree. -/
structure Packed where
  value : ℤ
  mass : ℤ
  degree : ℕ

namespace Packed

/-- Pack one monomial. -/
def mono (b : ℤ) (s : ℕ) (c : ℤ) (i j : ℕ) : Packed :=
  ⟨c * b ^ i * (b ^ s) ^ j, |c|, i⟩

/-- Combine bounds for addition. -/
def plus (u v : Packed) : Packed :=
  ⟨u.value + v.value, u.mass + v.mass, max u.degree v.degree⟩

/-- Combine bounds for multiplication. -/
def times (u v : Packed) : Packed :=
  ⟨u.value * v.value, u.mass * v.mass, u.degree + v.degree⟩

variable {R : Type*} [CommRing R]

/-- A finite family of monomials witnesses the bounds and both evaluations. -/
def Valid (b : ℤ) (s : ℕ) (x y : R) (u : Packed) (z : R) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → ℤ) (i j : ι → ℕ),
    (∀ k, i k ≤ u.degree) ∧
    (∑ k, |c k|) = u.mass ∧
    (∑ k, c k * b ^ (i k) * (b ^ s) ^ (j k)) = u.value ∧
    (∑ k, (c k : R) * x ^ (i k) * y ^ (j k)) = z

variable {b : ℤ} {s : ℕ} {x y : R} {u v : Packed} {z w : R}

theorem valid_mono (c : ℤ) (i j : ℕ) :
    Valid b s x y (mono b s c i j) ((c : R) * x ^ i * y ^ j) := by
  refine ⟨Unit, inferInstance, fun _ => c, fun _ => i, fun _ => j, ?_⟩
  simp [mono]

theorem Valid.plus (hu : Valid b s x y u z) (hv : Valid b s x y v w) :
    Valid b s x y (u.plus v) (z + w) := by
  obtain ⟨I, fI, c, i, j, h1, h2, h3, h4⟩ := hu
  obtain ⟨J, fJ, d, k, l, g1, g2, g3, g4⟩ := hv
  refine ⟨I ⊕ J, inferInstance, Sum.elim c d, Sum.elim i k, Sum.elim j l, ?_, ?_, ?_, ?_⟩
  · rintro (a|a)
    · exact le_max_of_le_left (h1 a)
    · exact le_max_of_le_right (g1 a)
  · simp [Fintype.sum_sum_type, Packed.plus, h2, g2]
  · simp [Fintype.sum_sum_type, Packed.plus, h3, g3]
  · simp [Fintype.sum_sum_type, h4, g4]

theorem Valid.times (hu : Valid b s x y u z) (hv : Valid b s x y v w) :
    Valid b s x y (u.times v) (z * w) := by
  obtain ⟨I, fI, c, i, j, h1, h2, h3, h4⟩ := hu
  obtain ⟨J, fJ, d, k, l, g1, g2, g3, g4⟩ := hv
  refine ⟨I × J, inferInstance, fun a => c a.1 * d a.2,
    fun a => i a.1 + k a.2, fun a => j a.1 + l a.2,
    fun a => Nat.add_le_add (h1 a.1) (g1 a.2), ?_, ?_, ?_⟩
  · simp only [Packed.times, Fintype.sum_prod_type, abs_mul, ← h2, ← g2, sum_mul_sum]
  · simp only [Packed.times, Fintype.sum_prod_type, ← h3, ← g3, sum_mul_sum, pow_add]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro d _
    ring
  · simp only [Fintype.sum_prod_type, ← h4, ← g4, sum_mul_sum, pow_add, Int.cast_mul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro d _
    ring

theorem Valid.zero (hu : Valid b s x y u z) (hb : 0 < b) (hs : u.degree < s)
    (hc : u.mass < b) (hv : u.value = 0) : z = 0 := by
  obtain ⟨I, fI, c, i, j, h1, h2, h3, h4⟩ := hu
  let e := fun k => i k + s * j k
  have he : ∑ k, c k * b ^ (e k) = 0 := by
    simpa only [e, pow_add, pow_mul, mul_assoc] using h3.trans hv
  have hh := radix_zero univ b hb (univ.sup e) e c
    (fun n => x ^ (n % s) * y ^ (n / s)) (fun _ h => le_sup h) (h2.trans_lt hc) he
  rw [← h4, ← hh]
  apply sum_congr rfl
  intro k _
  have hi := (h1 k).trans_lt hs
  rw [show e k = i k + s * j k from rfl, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi, Nat.add_mul_div_left _ _ (Nat.zero_le _ |>.trans_lt hi),
    Nat.div_eq_of_lt hi, zero_add, mul_assoc]

end Packed
end PolyCert
