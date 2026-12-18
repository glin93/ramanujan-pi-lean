import Packed

namespace RamanujanPi.Weber29

inductive CertExpr where
  | atom (c : ℤ) (i j : ℕ)
  | add (p q : CertExpr)
  | mul (p q : CertExpr)

namespace CertExpr
instance : Add CertExpr := ⟨add⟩
instance : Mul CertExpr := ⟨mul⟩

def neg (p : CertExpr) := atom (-1) 0 0 * p
instance : Sub CertExpr := ⟨fun p q => p + neg q⟩

noncomputable def ev (x y : ℝ) : CertExpr → ℝ
  | atom c i j => (c:ℝ)*x^i*y^j
  | add p q => ev x y p + ev x y q
  | mul p q => ev x y p * ev x y q

def pack (b : ℤ) (s : ℕ) : CertExpr → Packed
  | atom c i j => Packed.mono b s c i j
  | add p q => (pack b s p).plus (pack b s q)
  | mul p q => (pack b s p).times (pack b s q)

theorem valid (x y : ℝ) (b : ℤ) (s : ℕ) (p : CertExpr) :
    Packed.Valid b s x y (pack b s p) (ev x y p) := by
  induction p with
  | atom c i j => exact Packed.valid_mono c i j
  | add _ _ h g => exact h.plus g
  | mul _ _ h g => exact h.times g

def check (b : ℤ) (s : ℕ) (p : CertExpr) : Bool :=
  let a := pack b s p
  decide (0 < b) && decide (a.degree < s) && decide (a.mass < b) && decide (a.value = 0)

theorem check_sound {b : ℤ} {s : ℕ} {p : CertExpr} (h : check b s p = true) (x y : ℝ) :
    ev x y p = 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  exact (valid x y b s p).zero h.1.1.1 h.1.1.2 h.1.2 h.2

def dx : CertExpr → CertExpr
  | atom c i j => atom (c*i) (i-1) j
  | add p q => dx p + dx q
  | mul p q => dx p * q + p * dx q

def dy : CertExpr → CertExpr
  | atom c i j => atom (c*j) i (j-1)
  | add p q => dy p + dy q
  | mul p q => dy p * q + p * dy q

@[simp] theorem ev_add (x y : ℝ) (p q : CertExpr) :
    ev x y (p+q) = ev x y p + ev x y q := rfl
@[simp] theorem ev_mul (x y : ℝ) (p q : CertExpr) :
    ev x y (p*q) = ev x y p * ev x y q := rfl
@[simp] theorem ev_sub (x y : ℝ) (p q : CertExpr) :
    ev x y (p-q) = ev x y p - ev x y q := by
  change ev x y p + ev x y (atom (-1) 0 0)*ev x y q = _
  simp [ev,sub_eq_add_neg]

end CertExpr
end RamanujanPi.Weber29
#print axioms RamanujanPi.Weber29.CertExpr.check_sound
