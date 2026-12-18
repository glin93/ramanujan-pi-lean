import RamanujanPi.Proof.DeltaKernel

noncomputable section
namespace RamanujanPi.Weber29
open Finset

def prim1 (x y : ℝ) :=
  (6+24*x+20*x^2-16*x^3-16*x^4)*y + (36*x+96*x^2+48*x^3)*y^2 +
    (-24-64*x-32*x^2)*y^3

def prim2 (x y : ℝ) :=
  (3+24*x+52*x^2+48*x^3+16*x^4)*y - (36+108*x+120*x^2+48*x^3)*y^2 +
    (24+48*x+32*x^2)*y^3 + 8*y^4

def gRow (k i : ℕ) := weightG (i+1) (k-(i+1))

set_option maxHeartbeats 800000

theorem row1 (n i : ℕ) (hi : i < n) :
    gRow (2*n+1) (2*i) + gRow (2*n+1) (2*i+1) =
      prim1 n ((i:ℝ)+1) - prim1 n i := by
  unfold gRow weightG prim1
  rw [show (2*i+1)%2=1 by omega, show (2*i+1+1)%2=0 by omega,
    show (2*n+1-(2*i+1))%2=0 by omega,
    show (2*n+1-(2*i+1+1))%2=1 by omega,
    Nat.cast_sub (by omega : 2*i+1 ≤ 2*n+1),
    Nat.cast_sub (by omega : 2*i+1+1 ≤ 2*n+1)]
  norm_num
  ring

theorem rows1 (n : ℕ) :
    ∑ i ∈ range (2*n), gRow (2*n+1) i = prim1 n n := by
  rw [sum_pairs, sum_congr rfl (fun i hi => row1 n i (mem_range.mp hi))]
  simp_rw [← Nat.cast_add_one]
  rw [sum_range_sub (fun i => prim1 n i)]
  simp [prim1]

theorem row2 (n i : ℕ) (hi : i < n) :
    gRow (2*n+2) (2*i) + gRow (2*n+2) (2*i+1) =
      prim2 n ((i:ℝ)+1) - prim2 n i := by
  unfold gRow weightG prim2
  rw [show (2*i+1)%2=1 by omega, show (2*i+1+1)%2=0 by omega,
    show (2*n+2-(2*i+1))%2=1 by omega,
    show (2*n+2-(2*i+1+1))%2=0 by omega,
    Nat.cast_sub (by omega : 2*i+1 ≤ 2*n+2),
    Nat.cast_sub (by omega : 2*i+1+1 ≤ 2*n+2)]
  norm_num
  ring

theorem rows2 (n : ℕ) :
    ∑ i ∈ range (2*n), gRow (2*n+2) i = prim2 n n := by
  rw [sum_pairs, sum_congr rfl (fun i hi => row2 n i (mem_range.mp hi))]
  simp_rw [← Nat.cast_add_one]
  rw [sum_range_sub (fun i => prim2 n i)]
  simp [prim2]

theorem delta_line (k : ℕ) :
    ∑ i ∈ range k, gRow (k+1) i =
      multG (k+1)*((k:ℝ)+1)/2 - signG (k+1)*((k:ℝ)+1)^4 := by
  obtain ⟨n, rfl | rfl⟩ : ∃ n, k = 2*n ∨ k = 2*n+1 := ⟨k/2,by omega⟩
  · rw [rows1]
    simp [prim1, multG, signG, bitQ, show (2*n+1)%2=1 by omega]
    ring
  · rw [sum_range_succ, rows2]
    unfold gRow weightG prim2 multG signG bitQ
    rw [show 2*n+1+1-(2*n+1)=1 by omega,
      show (2*n+1)%2=1 by omega, show (2*n+1+1)%2=0 by omega]
    norm_num
    ring

end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.delta_line
