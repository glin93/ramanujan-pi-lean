/-
Copyright (c) 2026 Zehao Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zehao Lin
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Signed radix expansions with repeated exponents
-/

@[expose] public section

namespace PolyCert
open Finset

/-- A signed radix expansion with small total coefficient mass is unambiguous,
even when exponents repeat. Any ring-valued weighting of the same digits vanishes. -/
theorem radix_zero {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι) (b : ℤ) (hb : 0 < b) (n : ℕ)
    (e : ι → ℕ) (c : ι → ℤ) (w : ℕ → R)
    (he : ∀ i ∈ s, e i ≤ n) (hc : ∑ i ∈ s, |c i| < b)
    (hz : ∑ i ∈ s, c i * b ^ (e i) = 0) :
    ∑ i ∈ s, (c i : R) * w (e i) = 0 := by
  induction n generalizing s w e with
  | zero =>
    have ha : ∀ i ∈ s, e i = 0 := fun i hi => Nat.eq_zero_of_le_zero (he i hi)
    have h0 : ∑ i ∈ s, c i = 0 := by
      rw [← hz]
      exact sum_congr rfl (fun i hi => by rw [ha i hi, pow_zero, mul_one])
    calc
      _ = ∑ i ∈ s, (c i : R) * w 0 := sum_congr rfl fun i hi => by rw [ha i hi]
      _ = 0 := by rw [← sum_mul, ← Int.cast_sum, h0]; simp
  | succ n ih =>
    let l := s.filter fun i => e i = 0
    let r := s.filter fun i => ¬ e i = 0
    have hl : ∀ i ∈ l, e i = 0 := fun _ h => (mem_filter.mp h).2
    have hr : ∀ i ∈ r, e i - 1 + 1 = e i := fun i h =>
      Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mem_filter.mp h).2)
    have bound (t : Finset ι) (ht : t ⊆ s) : ∑ i ∈ t, |c i| < b :=
      lt_of_le_of_lt (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => abs_nonneg _)) hc
    have hsplit : (∑ i ∈ l, c i) + b * (∑ i ∈ r, c i * b ^ (e i - 1)) = 0 := by
      rw [mul_sum, ← hz, ← sum_filter_add_sum_filter_not s (fun i => e i = 0)]
      congr 1
      · exact sum_congr rfl fun i hi => by rw [hl i hi, pow_zero, mul_one]
      · exact sum_congr rfl fun i hi => by
          rw [← mul_assoc, mul_comm b, mul_assoc, ← pow_succ', hr i hi]
    have h0 : ∑ i ∈ l, c i = 0 := by
      have hlt := lt_of_le_of_lt (abs_sum_le_sum_abs c l) (bound l (filter_subset _ _))
      have hd : b ∣ ∑ i ∈ l, c i := ⟨-(∑ i ∈ r, c i * b ^ (e i - 1)), by
        rw [mul_neg]; exact eq_neg_of_add_eq_zero_left hsplit⟩
      by_contra hne
      apply (not_le.mpr hlt) (Int.le_of_dvd (abs_pos.mpr hne) _)
      rcases abs_choice (∑ i ∈ l, c i) with h | h <;> rw [h]
      · exact hd
      · exact dvd_neg.mpr hd
    rw [h0, zero_add] at hsplit
    have htail := ih r (fun i => e i - 1) (fun j => w (j + 1))
      (fun i hi => Nat.sub_le_iff_le_add.mpr (he i (mem_filter.mp hi).1))
      (bound r (filter_subset _ _)) ((mul_eq_zero.mp hsplit).resolve_left hb.ne')
    rw [← sum_filter_add_sum_filter_not s (fun i => e i = 0)]
    change (∑ i ∈ l, (c i : R) * w (e i)) + (∑ i ∈ r, (c i : R) * w (e i)) = 0
    have ha : ∑ i ∈ l, (c i : R) * w (e i) = 0 := by
      calc
        _ = ∑ i ∈ l, (c i : R) * w 0 := sum_congr rfl fun i hi => by rw [hl i hi]
        _ = 0 := by rw [← sum_mul, ← Int.cast_sum, h0]; simp
    rw [ha, zero_add, ← htail]
    exact sum_congr rfl fun i hi => by rw [hr i hi]

end PolyCert
