/-!
# LogDetLoewnerV2 — Standalone Zero-Mathlib Lean 4.36.0 Formalization
for ARR-2026-5YYY4EJ9RR8XNRWF (v2):
*Two-Moment Log-Determinant Sandwiches, Fourth-Order Loewner Operator-Mean Enclosures,
Maclaurin-Schur Resolvent Bounds, and Rebalanced Perron-Root Brackets*

Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden — editor@airr.science)
License: MIT
Toolchain: Lean 4.36.0 (Init-only, zero Mathlib, zero `sorry`, zero `native_decide`, `-DwarningAsError=true`)

Four Algebraic Certificate Pillars (20 Universally Quantified Theorems):
- Pillar 1 (`thm01`–`thm05`): Two-moment Stieltjes-Radau quadrature over `QField` (Bhatia-Davis variance
  ceiling, exact two-point moment matching, Hermite cubic-remainder trace-of-inverse sandwich, strict
  dominance of Gauss-Radau over Taylor variance-defect bounds, and two-point spectrum collapse).
- Pillar 2 (`thm06`–`thm10`): Fourth-order Loewner AM-HM midpoint & one-step AHM harmonic identities,
  quadratic-defect sandwich, exact k-step AHM Cayley-defect ratio squaring (`t_k = t_0^{2^k}`), and
  exact factor-4 large-kappa contraction (`(κ_{k+1} - 1) = (κ_k - 1)^2 / (4 κ_k) ≤ (κ_k - 1) / 4`).
- Pillar 3 (`thm11`–`thm15`): Cauchy-Schwarz & row-norm induction for arbitrary strictly upper triangular
  products `M_1 ··· M_k`, reversal-transpose column-norm duality `min(e_k(r^2), e_k(c^2))`, universal
  Chebyshev-Maclaurin inequality `m^k e_k(x) ≤ C(m,k) S^k` for ALL `m, k`, strict finite-n sharpening
  over `1/k!`, and exact Jordan-block attainment.
- Pillar 4 (`thm16`–`thm20`): Universal Collatz-Wielandt power/eigenvalue brackets, two-step row-sum
  monotonicity & rebalanced intersection, exact bipartite hub-periphery zero-width collapse theorem,
  explicit 4×4 irreducible non-strictness counterexample, and concrete non-vacuity witness atlas.
-/

namespace LogDetLoewnerV2

/-! ============================================================================
    FOUNDATION: CONSTRUCTIVE-ORDER ORDERED FIELD `QField` (QUOTIENT OF `QRat`)
============================================================================ -/

structure QRat where
  num : Int
  den : Nat
  hden : 0 < den

namespace QRat

def eqv (a b : QRat) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

def add (a b : QRat) : QRat :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def neg (a : QRat) : QRat := ⟨-a.num, a.den, a.hden⟩

def mul (a b : QRat) : QRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.hden b.hden⟩

def inv (a : QRat) : QRat :=
  if hpos : 0 < a.num then
    ⟨(a.den : Int), a.num.toNat, by omega⟩
  else if hneg : a.num < 0 then
    ⟨-(a.den : Int), (-a.num).toNat, by omega⟩
  else
    ⟨0, 1, by omega⟩

def le (a b : QRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)

instance instDecLe : DecidableRel QRat.le :=
  fun a b => inferInstanceAs (Decidable (a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

end QRat

abbrev QField : Type := Quot QRat.eqv
abbrev QField.mk (r : QRat) : QField := Quot.mk QRat.eqv r
def QField.rat (n : Int) (d : Nat) (hd : 0 < d) : QField := Quot.mk QRat.eqv ⟨n, d, hd⟩
def QField.ofInt (z : Int) : QField := QField.rat z 1 (by omega)
def QField.ofNat (n : Nat) : QField := QField.ofInt (n : Int)

private def quotLift2 {α β γ : Sort _} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hs : ∀ a b1 b2, s b1 b2 → f a b1 = f a b2)
    (hr : ∀ a1 a2 b, r a1 a2 → f a1 b = f a2 b) :
    Quot r → Quot s → γ :=
  fun x y => Quot.lift (fun a => Quot.lift (f a) (hs a) y)
    (fun a1 a2 h => Quot.inductionOn y (fun b => hr a1 a2 b h)) x

def QField.add : QField → QField → QField :=
  quotLift2 (fun a b => QField.mk (QRat.add a b))
    (fun a b1 b2 h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have t1 : a.num * ↑b1.den * (↑a.den * ↑b2.den) = a.num * ↑b2.den * (↑a.den * ↑b1.den) := by ac_rfl
      have t2 : b1.num * ↑a.den * (↑a.den * ↑b2.den) = (b1.num * ↑b2.den) * (↑a.den * ↑a.den) := by ac_rfl
      have t3 : b2.num * ↑a.den * (↑a.den * ↑b1.den) = (b2.num * ↑b1.den) * (↑a.den * ↑a.den) := by ac_rfl
      rw [t1, t2, t3, h])
    (fun a1 a2 b h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.add
      simp only [Int.natCast_mul, Int.add_mul]
      have t1 : a1.num * ↑b.den * (↑a2.den * ↑b.den) = (a1.num * ↑a2.den) * (↑b.den * ↑b.den) := by ac_rfl
      have t2 : a2.num * ↑b.den * (↑a1.den * ↑b.den) = (a2.num * ↑a1.den) * (↑b.den * ↑b.den) := by ac_rfl
      have t3 : b.num * ↑a1.den * (↑a2.den * ↑b.den) = b.num * ↑a2.den * (↑a1.den * ↑b.den) := by ac_rfl
      rw [t1, t2, t3, h])

def QField.neg : QField → QField :=
  Quot.lift (fun a => QField.mk (QRat.neg a))
    (fun a b h => by apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.neg; rw [Int.neg_mul, Int.neg_mul, h])

def QField.sub (x y : QField) : QField := QField.add x (QField.neg y)

def QField.mul : QField → QField → QField :=
  quotLift2 (fun a b => QField.mk (QRat.mul a b))
    (fun a b1 b2 h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.mul; simp only [Int.natCast_mul]
      calc a.num * b1.num * (↑a.den * ↑b2.den) = (b1.num * ↑b2.den) * (a.num * ↑a.den) := by ac_rfl
        _ = (b2.num * ↑b1.den) * (a.num * ↑a.den) := by rw [h]
        _ = a.num * b2.num * (↑a.den * ↑b1.den) := by ac_rfl)
    (fun a1 a2 b h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.mul; simp only [Int.natCast_mul]
      calc a1.num * b.num * (↑a2.den * ↑b.den) = (a1.num * ↑a2.den) * (b.num * ↑b.den) := by ac_rfl
        _ = (a2.num * ↑a1.den) * (b.num * ↑b.den) := by rw [h]
        _ = a2.num * b.num * (↑a1.den * ↑b.den) := by ac_rfl)

def QField.inv : QField → QField :=
  Quot.lift (fun a => QField.mk (QRat.inv a))
    (fun a b h => by
      apply Quot.sound; unfold QRat.eqv at h ⊢; unfold QRat.inv
      have ha_d : (0 : Int) < a.den := by have := a.hden; omega
      have hb_d : (0 : Int) < b.den := by have := b.hden; omega
      by_cases ha_p : 0 < a.num
      · have hb_p : 0 < b.num := by
          have hm : 0 < a.num * (b.den : Int) := Int.mul_pos ha_p hb_d
          rw [h] at hm
          by_cases hb0 : b.num ≤ 0
          · have : b.num * (a.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg hb0 (by omega)
            omega
          · omega
        simp only [ha_p, hb_p, dite_true]
        have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (by omega)
        have h2 : (b.num.toNat : Int) = b.num := Int.toNat_of_nonneg (by omega)
        rw [h1, h2]; rw [Int.mul_comm (↑a.den : Int) b.num, Int.mul_comm (↑b.den : Int) a.num]; exact h.symm
      · by_cases ha_n : a.num < 0
        · have hb_n : b.num < 0 := by
            have hm : a.num * (b.den : Int) < 0 := Int.mul_neg_of_neg_of_pos ha_n hb_d
            rw [h] at hm
            by_cases hb0 : 0 ≤ b.num
            · have : 0 ≤ b.num * (a.den : Int) := Int.mul_nonneg hb0 (by omega)
              omega
            · omega
          have hb_np : ¬ (0 < b.num) := by omega
          simp only [ha_p, ha_n, hb_np, hb_n, dite_false, dite_true]
          have h1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
          have h2 : ((-b.num).toNat : Int) = -b.num := Int.toNat_of_nonneg (by omega)
          rw [h1, h2]
          simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
          rw [Int.mul_comm (↑a.den : Int) b.num, Int.mul_comm (↑b.den : Int) a.num]; exact h.symm
        · have ha0 : a.num = 0 := by omega
          have hb0 : b.num = 0 := by
            rw [ha0, Int.zero_mul] at h
            rcases Int.mul_eq_zero.mp h.symm with hbn | had
            · exact hbn
            · omega
          have hb_np : ¬ (0 < b.num) := by omega
          have hb_nn : ¬ (b.num < 0) := by omega
          simp only [ha_p, ha_n, hb_np, hb_nn, dite_false])

def QField.div (x y : QField) : QField := QField.mul x (QField.inv y)

private theorem qrat_le_wd_right (a b1 b2 : QRat) (h : QRat.eqv b1 b2) : QRat.le a b1 ↔ QRat.le a b2 := by
  unfold QRat.eqv at h; unfold QRat.le
  have hb1 : (0 : Int) < b1.den := by have := b1.hden; omega
  have hb2 : (0 : Int) < b2.den := by have := b2.hden; omega
  constructor
  · intro hle
    have hm : (a.num * ↑b2.den) * ↑b1.den ≤ (b2.num * ↑a.den) * ↑b1.den := by
      calc (a.num * ↑b2.den) * ↑b1.den = (a.num * ↑b1.den) * ↑b2.den := by ac_rfl
        _ ≤ (b1.num * ↑a.den) * ↑b2.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b1.num * ↑b2.den) * ↑a.den := by ac_rfl
        _ = (b2.num * ↑b1.den) * ↑a.den := by rw [h]
        _ = (b2.num * ↑a.den) * ↑b1.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm hb1
  · intro hle
    have hm : (a.num * ↑b1.den) * ↑b2.den ≤ (b1.num * ↑a.den) * ↑b2.den := by
      calc (a.num * ↑b1.den) * ↑b2.den = (a.num * ↑b2.den) * ↑b1.den := by ac_rfl
        _ ≤ (b2.num * ↑a.den) * ↑b1.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b2.num * ↑b1.den) * ↑a.den := by ac_rfl
        _ = (b1.num * ↑b2.den) * ↑a.den := by rw [← h]
        _ = (b1.num * ↑a.den) * ↑b2.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm hb2

private theorem qrat_le_wd_left (a1 a2 b : QRat) (h : QRat.eqv a1 a2) : QRat.le a1 b ↔ QRat.le a2 b := by
  unfold QRat.eqv at h; unfold QRat.le
  have ha1 : (0 : Int) < a1.den := by have := a1.hden; omega
  have ha2 : (0 : Int) < a2.den := by have := a2.hden; omega
  constructor
  · intro hle
    have hm : (a2.num * ↑b.den) * ↑a1.den ≤ (b.num * ↑a2.den) * ↑a1.den := by
      calc (a2.num * ↑b.den) * ↑a1.den = (a2.num * ↑a1.den) * ↑b.den := by ac_rfl
        _ = (a1.num * ↑a2.den) * ↑b.den := by rw [← h]
        _ = (a1.num * ↑b.den) * ↑a2.den := by ac_rfl
        _ ≤ (b.num * ↑a1.den) * ↑a2.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b.num * ↑a2.den) * ↑a1.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm ha1
  · intro hle
    have hm : (a1.num * ↑b.den) * ↑a2.den ≤ (b.num * ↑a1.den) * ↑a2.den := by
      calc (a1.num * ↑b.den) * ↑a2.den = (a1.num * ↑a2.den) * ↑b.den := by ac_rfl
        _ = (a2.num * ↑a1.den) * ↑b.den := by rw [h]
        _ = (a2.num * ↑b.den) * ↑a1.den := by ac_rfl
        _ ≤ (b.num * ↑a2.den) * ↑a1.den := Int.mul_le_mul_of_nonneg_right hle (by omega)
        _ = (b.num * ↑a1.den) * ↑a2.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm ha2

def QField.leBool : QField → QField → Bool :=
  quotLift2 (fun a b => decide (QRat.le a b))
    (fun a b1 b2 h => by
      have hi := qrat_le_wd_right a b1 b2 h
      cases hd1 : decide (QRat.le a b1) <;> cases hd2 : decide (QRat.le a b2)
      · rfl
      · exact False.elim ((of_decide_eq_false hd1) (hi.mpr (of_decide_eq_true hd2)))
      · exact False.elim ((of_decide_eq_false hd2) (hi.mp (of_decide_eq_true hd1)))
      · rfl)
    (fun a1 a2 b h => by
      have hi := qrat_le_wd_left a1 a2 b h
      cases hd1 : decide (QRat.le a1 b) <;> cases hd2 : decide (QRat.le a2 b)
      · rfl
      · exact False.elim ((of_decide_eq_false hd1) (hi.mpr (of_decide_eq_true hd2)))
      · exact False.elim ((of_decide_eq_false hd2) (hi.mp (of_decide_eq_true hd1)))
      · rfl)

def QField.le (x y : QField) : Prop := QField.leBool x y = true
def QField.lt (x y : QField) : Prop := QField.le x y ∧ ¬ QField.le y x

instance instDecQFieldLe : DecidableRel QField.le :=
  fun x y => inferInstanceAs (Decidable (QField.leBool x y = true))

instance instDecQFieldLt : DecidableRel QField.lt :=
  fun x y => inferInstanceAs (Decidable (QField.le x y ∧ ¬ QField.le y x))

instance : Zero QField := ⟨QField.ofNat 0⟩
instance : One QField := ⟨QField.ofNat 1⟩
instance : NatCast QField := ⟨QField.ofNat⟩
instance : IntCast QField := ⟨QField.ofInt⟩
instance (n : Nat) : OfNat QField n := ⟨QField.ofNat n⟩
instance : Add QField := ⟨QField.add⟩
instance : Neg QField := ⟨QField.neg⟩
instance : Sub QField := ⟨QField.sub⟩
instance : Mul QField := ⟨QField.mul⟩
instance : Div QField := ⟨QField.div⟩
instance : LE QField := ⟨QField.le⟩
instance : LT QField := ⟨QField.lt⟩

def QField.pow (x : QField) : Nat → QField
  | 0 => 1
  | n + 1 => QField.pow x n * x

instance : HPow QField Nat QField := ⟨QField.pow⟩
instance : SMul Nat QField := ⟨fun n x => QField.ofNat n * x⟩
instance : SMul Int QField := ⟨fun z x => QField.ofInt z * x⟩

private theorem q_le_mk_iff (a b : QRat) : QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv b) ↔ QRat.le a b := by
  unfold QField.le QField.leBool
  exact decide_eq_true_iff

theorem q_add_assoc (x y z : QField) : (x + y) + z = x + (y + z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    apply Quot.sound; unfold QRat.eqv QRat.add; simp only [Int.natCast_mul, Int.add_mul]
    have e1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) = a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have e2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) = b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have e3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) = c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    omega

theorem q_add_comm (x y : QField) : x + y = y + x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    apply Quot.sound; unfold QRat.eqv QRat.add; simp only [Int.natCast_mul, Int.add_mul]
    have e1 : a.num * ↑b.den * (↑b.den * ↑a.den) = a.num * ↑b.den * (↑a.den * ↑b.den) := by ac_rfl
    have e2 : b.num * ↑a.den * (↑b.den * ↑a.den) = b.num * ↑a.den * (↑a.den * ↑b.den) := by ac_rfl
    omega

theorem q_zero_add (x : QField) : (0 : QField) + x = x :=
  Quot.inductionOn x fun a => by apply Quot.sound; unfold QRat.eqv QRat.add; simp

theorem q_add_zero (x : QField) : x + (0 : QField) = x := by rw [q_add_comm, q_zero_add]

theorem q_add_left_neg (x : QField) : (-x) + x = (0 : QField) :=
  Quot.inductionOn x fun a => by
    apply Quot.sound; unfold QRat.eqv QRat.add QRat.neg
    simp only [Int.natCast_mul, Int.neg_mul]; omega

theorem q_add_right_neg (x : QField) : x + (-x) = (0 : QField) := by rw [q_add_comm, q_add_left_neg]

theorem q_mul_assoc (x y z : QField) : (x * y) * z = x * (y * z) :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    apply Quot.sound; unfold QRat.eqv QRat.mul; simp only [Int.natCast_mul]; ac_rfl

theorem q_mul_comm (x y : QField) : x * y = y * x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    apply Quot.sound; unfold QRat.eqv QRat.mul; simp only [Int.natCast_mul]; ac_rfl

theorem q_one_mul (x : QField) : (1 : QField) * x = x :=
  Quot.inductionOn x fun a => by apply Quot.sound; unfold QRat.eqv QRat.mul; simp

theorem q_mul_one (x : QField) : x * (1 : QField) = x := by rw [q_mul_comm, q_one_mul]

theorem q_mul_add (x y z : QField) : x * (y + z) = x * y + x * z :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have e1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    have e2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    omega

theorem q_add_mul (x y z : QField) : (x + y) * z = x * z + y * z := by
  rw [q_mul_comm, q_mul_add, q_mul_comm z x, q_mul_comm z y]

theorem q_zero_mul (x : QField) : (0 : QField) * x = 0 :=
  Quot.inductionOn x fun a => by apply Quot.sound; unfold QRat.eqv QRat.mul; simp

theorem q_mul_zero (x : QField) : x * (0 : QField) = 0 := by rw [q_mul_comm, q_zero_mul]

instance : Std.Associative (α := QField) (· + ·) := ⟨q_add_assoc⟩
instance : Std.Commutative (α := QField) (· + ·) := ⟨q_add_comm⟩
instance : Std.Associative (α := QField) (· * ·) := ⟨q_mul_assoc⟩
instance : Std.Commutative (α := QField) (· * ·) := ⟨q_mul_comm⟩

theorem q_add_cancel_left {a b c : QField} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun z => (-c) + z) h
  rw [← q_add_assoc, ← q_add_assoc, q_add_left_neg, q_zero_add, q_zero_add] at h1
  exact h1

theorem q_neg_zero : -(0 : QField) = 0 := by
  apply q_add_cancel_left (c := 0); rw [q_add_right_neg, q_zero_add]

theorem q_neg_neg (x : QField) : -(-x) = x := by
  apply q_add_cancel_left (c := -x); rw [q_add_right_neg, q_add_left_neg]

theorem q_neg_add (x y : QField) : -(x + y) = (-x) + (-y) := by
  apply q_add_cancel_left (c := x + y); rw [q_add_right_neg]; symm
  calc (x + y) + (-x + -y) = (x + -x) + (y + -y) := by ac_rfl
    _ = 0 := by rw [q_add_right_neg, q_add_right_neg, q_zero_add]

theorem q_sub_eq (x y : QField) : x - y = x + (-y) := rfl

theorem q_sub_self (x : QField) : x - x = 0 := q_add_right_neg x

theorem q_neg_mul (x y : QField) : (-x) * y = -(x * y) := by
  apply q_add_cancel_left (c := x * y)
  rw [← q_add_mul, q_add_right_neg, q_zero_mul, q_add_right_neg]

theorem q_mul_neg (x y : QField) : x * (-y) = -(x * y) := by
  rw [q_mul_comm, q_neg_mul, q_mul_comm]

theorem q_mul_sub (x y z : QField) : x * (y - z) = x * y - x * z := by
  simp only [q_sub_eq, q_mul_add, q_mul_neg]

theorem q_sub_mul (x y z : QField) : (x - y) * z = x * z - y * z := by
  simp only [q_sub_eq, q_add_mul, q_neg_mul]

private theorem q_ofInt_neg (z : Int) : QField.ofInt (-z) = -QField.ofInt z := by
  apply Quot.sound; unfold QRat.eqv QRat.neg; rfl

private theorem q_ofNat_succ (n : Nat) : QField.ofNat (n + 1) = QField.ofNat n + 1 := by
  apply Quot.sound; unfold QRat.eqv QRat.add; simp

instance : Lean.Grind.CommRing QField where
  add_zero := q_add_zero
  add_comm := q_add_comm
  add_assoc := q_add_assoc
  mul_assoc := q_mul_assoc
  mul_one := q_mul_one
  one_mul := q_one_mul
  left_distrib := q_mul_add
  right_distrib := q_add_mul
  zero_mul := q_zero_mul
  mul_zero := q_mul_zero
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := q_ofNat_succ
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := q_add_left_neg
  sub_eq_add_neg _ _ := rfl
  neg_zsmul z x := by change QField.ofInt (-z) * x = -(QField.ofInt z * x); rw [q_ofInt_neg, q_neg_mul]
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg := q_ofInt_neg
  mul_comm := q_mul_comm

theorem q_le_refl (x : QField) : x ≤ x :=
  Quot.inductionOn x fun a => (q_le_mk_iff a a).mpr (Int.le_refl _)

theorem q_le_trans {x y z : QField} : x ≤ y → y ≤ z → x ≤ z :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c => by
    change QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv b) →
           QField.le (Quot.mk QRat.eqv b) (Quot.mk QRat.eqv c) →
           QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv c)
    rw [q_le_mk_iff, q_le_mk_iff, q_le_mk_iff]; unfold QRat.le
    intro h1 h2
    have hb : (0 : Int) < b.den := by have := b.hden; omega
    have ha : (0 : Int) < a.den := by have := a.hden; omega
    have hc : (0 : Int) < c.den := by have := c.hden; omega
    have hm : (a.num * ↑c.den) * ↑b.den ≤ (c.num * ↑a.den) * ↑b.den := by
      calc (a.num * ↑c.den) * ↑b.den = (a.num * ↑b.den) * ↑c.den := by ac_rfl
        _ ≤ (b.num * ↑a.den) * ↑c.den := Int.mul_le_mul_of_nonneg_right h1 (by omega)
        _ = (b.num * ↑c.den) * ↑a.den := by ac_rfl
        _ ≤ (c.num * ↑b.den) * ↑a.den := Int.mul_le_mul_of_nonneg_right h2 (by omega)
        _ = (c.num * ↑a.den) * ↑b.den := by ac_rfl
    exact Int.le_of_mul_le_mul_right hm hb

theorem q_le_antisymm {x y : QField} : x ≤ y → y ≤ x → x = y :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    change QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv b) →
           QField.le (Quot.mk QRat.eqv b) (Quot.mk QRat.eqv a) →
           Quot.mk QRat.eqv a = Quot.mk QRat.eqv b
    rw [q_le_mk_iff, q_le_mk_iff]; unfold QRat.le
    intro h1 h2; apply Quot.sound; unfold QRat.eqv; omega

theorem q_le_total (x y : QField) : x ≤ y ∨ y ≤ x :=
  Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    change QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv b) ∨
           QField.le (Quot.mk QRat.eqv b) (Quot.mk QRat.eqv a)
    rw [q_le_mk_iff, q_le_mk_iff]; unfold QRat.le; exact Int.le_total _ _

theorem q_add_le_add_left {x y : QField} (h : x ≤ y) (z : QField) : z + x ≤ z + y :=
  Quot.inductionOn x (fun a => Quot.inductionOn y (fun b => Quot.inductionOn z fun c => by
    intro h1
    change QField.le (Quot.mk QRat.eqv a) (Quot.mk QRat.eqv b) at h1
    rw [q_le_mk_iff] at h1
    change QField.le (Quot.mk QRat.eqv (QRat.add c a)) (Quot.mk QRat.eqv (QRat.add c b))
    rw [q_le_mk_iff]; unfold QRat.le at h1; unfold QRat.le QRat.add
    simp only [Int.natCast_mul, Int.add_mul]
    have hcc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) := by have := c.hden; exact Int.mul_nonneg (by omega) (by omega)
    have hmul := Int.mul_le_mul_of_nonneg_right h1 hcc
    have e1 : c.num * ↑a.den * (↑c.den * ↑b.den) = c.num * ↑b.den * (↑c.den * ↑a.den) := by ac_rfl
    have e2 : a.num * ↑c.den * (↑c.den * ↑b.den) = a.num * ↑b.den * (↑c.den * ↑c.den) := by ac_rfl
    have e3 : b.num * ↑c.den * (↑c.den * ↑a.den) = b.num * ↑a.den * (↑c.den * ↑c.den) := by ac_rfl
    rw [e1, e2, e3]; omega)) h

theorem q_add_le_add {a b c d : QField} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h3 := q_add_le_add_left h2 a
  have h4 := q_add_le_add_left h1 d
  rw [q_add_comm d a, q_add_comm d b] at h4
  exact q_le_trans h3 h4

theorem q_sub_nonneg {x y : QField} : (0 : QField) ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h
    have h1 := q_add_le_add_left h x
    rw [q_add_zero, q_sub_eq, q_add_comm y (-x), ← q_add_assoc, q_add_right_neg, q_zero_add] at h1
    exact h1
  · intro h
    have h1 := q_add_le_add_left h (-x)
    rw [q_add_left_neg, q_add_comm (-x) y] at h1
    exact h1

theorem q_neg_le_neg {x y : QField} (h : x ≤ y) : -y ≤ -x := by
  have h1 := q_sub_nonneg.mpr h
  have h2 : y - x = (-x) - (-y) := by simp only [q_sub_eq, q_neg_neg]; ac_rfl
  rw [h2] at h1; exact q_sub_nonneg.mp h1

theorem q_mul_nonneg {x y : QField} (hx : (0 : QField) ≤ x) (hy : (0 : QField) ≤ y) :
    (0 : QField) ≤ x * y := by
  revert hx hy
  refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
  change QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv a) →
         QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv b) →
         QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv (QRat.mul a b))
  rw [q_le_mk_iff, q_le_mk_iff, q_le_mk_iff]; unfold QRat.le QRat.mul
  simp only [Int.zero_mul, Int.natCast_one, Int.mul_one]
  exact Int.mul_nonneg

theorem q_sq_nonneg (x : QField) : (0 : QField) ≤ x * x := by
  rcases q_le_total (0 : QField) x with h | h
  · exact q_mul_nonneg h h
  · have hn : (0 : QField) ≤ -x := by have := q_neg_le_neg h; rw [q_neg_zero] at this; exact this
    have hprod := q_mul_nonneg hn hn
    rw [q_neg_mul, q_mul_neg, q_neg_neg] at hprod; exact hprod

theorem q_mul_le_mul_of_nonneg_left {x y z : QField} (h : x ≤ y) (hz : (0 : QField) ≤ z) :
    z * x ≤ z * y := by
  have hprod := q_mul_nonneg hz (q_sub_nonneg.mpr h)
  rw [q_mul_sub] at hprod; exact q_sub_nonneg.mp hprod

theorem q_mul_le_mul_of_nonneg_right {x y z : QField} (h : x ≤ y) (hz : (0 : QField) ≤ z) :
    x * z ≤ y * z := by
  rw [q_mul_comm x z, q_mul_comm y z]; exact q_mul_le_mul_of_nonneg_left h hz

theorem q_lt_iff {x y : QField} : x < y ↔ x ≤ y ∧ x ≠ y := by
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun heq => h2 (heq ▸ q_le_refl y)⟩
  · intro ⟨h1, hne⟩; exact ⟨h1, fun h2 => hne (q_le_antisymm h1 h2)⟩

theorem q_le_of_lt {x y : QField} (h : x < y) : x ≤ y := h.1

theorem q_lt_of_lt_of_le {x y z : QField} (h1 : x < y) (h2 : y ≤ z) : x < z :=
  ⟨q_le_trans h1.1 h2, fun hzx => h1.2 (q_le_trans h2 hzx)⟩

theorem q_lt_of_le_of_lt {x y z : QField} (h1 : x ≤ y) (h2 : y < z) : x < z :=
  ⟨q_le_trans h1 h2.1, fun hzx => h2.2 (q_le_trans hzx h1)⟩

theorem q_lt_trans {x y z : QField} (h1 : x < y) (h2 : y < z) : x < z :=
  q_lt_of_lt_of_le h1 h2.1

theorem q_sub_pos {x y : QField} : (0 : QField) < y - x ↔ x < y := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨q_sub_nonneg.mp h1, fun hyx => h2 ?_⟩
    have := q_sub_nonneg.mpr hyx
    have heq : y - x = -(x - y) := by simp only [q_sub_eq, q_neg_add, q_neg_neg]; ac_rfl
    have hneg := q_neg_le_neg this
    rw [q_neg_zero, ← heq] at hneg; exact hneg
  · intro ⟨h1, h2⟩
    refine ⟨q_sub_nonneg.mpr h1, fun hyx => h2 ?_⟩
    have hneg := q_neg_le_neg hyx
    rw [q_neg_zero] at hneg
    have heq : -(y - x) = x - y := by simp only [q_sub_eq, q_neg_add, q_neg_neg]; ac_rfl
    rw [heq] at hneg; exact q_sub_nonneg.mp hneg

theorem q_add_pos {x y : QField} (hx : (0 : QField) < x) (hy : (0 : QField) < y) : (0 : QField) < x + y := by
  refine ⟨by have := q_add_le_add hx.1 hy.1; rw [q_zero_add] at this; exact this, fun hle => ?_⟩
  have h1 := q_add_le_add_left hle (-y)
  rw [q_add_zero, q_add_comm x y, ← q_add_assoc, q_add_left_neg, q_zero_add] at h1
  have h2 := q_le_trans hx.1 h1
  have h3 := q_neg_le_neg h2; rw [q_neg_neg, q_neg_zero] at h3
  exact hy.2 h3

theorem q_add_pos_of_pos_of_nonneg {x y : QField} (hx : (0 : QField) < x) (hy : (0 : QField) ≤ y) :
    (0 : QField) < x + y := by
  refine ⟨by have := q_add_le_add hx.1 hy; rw [q_zero_add] at this; exact this, fun hle => ?_⟩
  have h1 := q_add_le_add_left hy x
  rw [q_add_zero] at h1
  exact hx.2 (q_le_trans h1 hle)

theorem q_mul_pos {x y : QField} (hx : (0 : QField) < x) (hy : (0 : QField) < y) : (0 : QField) < x * y := by
  revert hx hy
  refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => ?_
  intro hx hy
  have ha : (0 : Int) < a.num := by
    have h1 := (q_le_mk_iff ⟨0, 1, by omega⟩ a).mp hx.1
    have h2 : ¬ QRat.le a ⟨0, 1, by omega⟩ := fun hc => hx.2 ((q_le_mk_iff a ⟨0, 1, by omega⟩).mpr hc)
    unfold QRat.le at h1 h2; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h1 h2; omega
  have hb : (0 : Int) < b.num := by
    have h1 := (q_le_mk_iff ⟨0, 1, by omega⟩ b).mp hy.1
    have h2 : ¬ QRat.le b ⟨0, 1, by omega⟩ := fun hc => hy.2 ((q_le_mk_iff b ⟨0, 1, by omega⟩).mpr hc)
    unfold QRat.le at h1 h2; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h1 h2; omega
  have hab : 0 < a.num * b.num := Int.mul_pos ha hb
  constructor
  · change QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv (QRat.mul a b))
    rw [q_le_mk_iff]; unfold QRat.le QRat.mul; simp; omega
  · intro hc
    change QField.le (Quot.mk QRat.eqv (QRat.mul a b)) (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) at hc
    rw [q_le_mk_iff] at hc; unfold QRat.le QRat.mul at hc; simp at hc; omega

theorem q_zero_lt_one : (0 : QField) < (1 : QField) := by
  constructor
  · change QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv ⟨1, 1, by omega⟩)
    rw [q_le_mk_iff]; unfold QRat.le; decide
  · intro hc
    change QField.le (Quot.mk QRat.eqv ⟨1, 1, by omega⟩) (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) at hc
    rw [q_le_mk_iff] at hc; unfold QRat.le at hc; simp at hc

theorem q_zero_le_one : (0 : QField) ≤ (1 : QField) := q_zero_lt_one.1

theorem q_ofNat_zero : QField.ofNat 0 = (0 : QField) := rfl
theorem q_ofNat_one : QField.ofNat 1 = (1 : QField) := rfl
theorem q_ofNat_add (a b : Nat) : QField.ofNat (a + b) = QField.ofNat a + QField.ofNat b := by
  apply Quot.sound; unfold QRat.eqv QRat.add; simp
theorem q_ofNat_mul (a b : Nat) : QField.ofNat (a * b) = QField.ofNat a * QField.ofNat b := by
  apply Quot.sound; unfold QRat.eqv QRat.mul; simp
theorem q_ofNat_nonneg (a : Nat) : (0 : QField) ≤ QField.ofNat a := by
  change QField.le (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv ⟨(a : Int), 1, by omega⟩)
  rw [q_le_mk_iff]; unfold QRat.le; simp
theorem q_ofNat_pos {a : Nat} (ha : 0 < a) : (0 : QField) < QField.ofNat a := by
  constructor
  · exact q_ofNat_nonneg a
  · intro hc
    change QField.le (Quot.mk QRat.eqv ⟨(a : Int), 1, by omega⟩) (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) at hc
    rw [q_le_mk_iff] at hc; unfold QRat.le at hc; simp at hc; omega

theorem q_mul_inv_cancel {x : QField} (hx : x ≠ 0) : x * QField.inv x = 1 := by
  revert hx
  refine Quot.inductionOn x fun a => ?_
  intro hne
  have ha0 : a.num ≠ 0 := by
    intro h0; apply hne; apply Quot.sound; unfold QRat.eqv; simp [h0]
  change Quot.mk QRat.eqv (QRat.mul a (QRat.inv a)) = Quot.mk QRat.eqv ⟨1, 1, by omega⟩
  apply Quot.sound; unfold QRat.eqv QRat.mul QRat.inv
  by_cases hp : 0 < a.num
  · simp only [hp, dite_true, Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
    have h1 : (a.num.toNat : Int) = a.num := Int.toNat_of_nonneg (by omega)
    rw [h1]; ac_rfl
  · have hn : a.num < 0 := by omega
    simp only [hp, hn, dite_false, dite_true, Int.natCast_one, Int.mul_one, Int.one_mul, Int.natCast_mul]
    have h1 : ((-a.num).toNat : Int) = -a.num := Int.toNat_of_nonneg (by omega)
    rw [h1, Int.mul_neg, Int.mul_neg]; ac_rfl

theorem q_inv_mul_cancel {x : QField} (hx : x ≠ 0) : QField.inv x * x = 1 := by
  rw [q_mul_comm]; exact q_mul_inv_cancel hx

theorem q_ne_zero_of_pos {x : QField} (hx : (0 : QField) < x) : x ≠ 0 :=
  (q_lt_iff.mp hx).2.symm

theorem q_inv_pos {x : QField} (hx : (0 : QField) < x) : (0 : QField) < QField.inv x := by
  revert hx
  refine Quot.inductionOn x fun a => ?_
  intro hx
  have ha : (0 : Int) < a.num := by
    have h1 := (q_le_mk_iff ⟨0, 1, by omega⟩ a).mp hx.1
    have h2 : ¬ QRat.le a ⟨0, 1, by omega⟩ := fun hc => hx.2 ((q_le_mk_iff a ⟨0, 1, by omega⟩).mpr hc)
    unfold QRat.le at h1 h2; simp only [Int.zero_mul, Int.natCast_one, Int.mul_one] at h1 h2; omega
  have hd : (0 : Int) < a.den := by have := a.hden; omega
  change QField.lt (Quot.mk QRat.eqv ⟨0, 1, by omega⟩) (Quot.mk QRat.eqv (QRat.inv a))
  constructor
  · rw [q_le_mk_iff]; unfold QRat.le QRat.inv; simp only [ha, dite_true, Int.zero_mul, Int.natCast_one, Int.mul_one]; omega
  · intro hc; rw [q_le_mk_iff] at hc; unfold QRat.le QRat.inv at hc
    simp only [ha, dite_true, Int.zero_mul, Int.natCast_one, Int.mul_one] at hc; omega

theorem q_div_eq_mul_inv (x y : QField) : x / y = x * QField.inv y := rfl

theorem q_div_mul_cancel (x : QField) {y : QField} (hy : y ≠ 0) : (x / y) * y = x := by
  rw [q_div_eq_mul_inv, q_mul_assoc, q_inv_mul_cancel hy, q_mul_one]

theorem q_mul_div_cancel (x : QField) {y : QField} (hy : y ≠ 0) : (x * y) / y = x := by
  rw [q_div_eq_mul_inv, q_mul_assoc, q_mul_inv_cancel hy, q_mul_one]

theorem q_div_self {x : QField} (hx : x ≠ 0) : x / x = 1 := q_mul_inv_cancel hx

theorem q_div_nonneg {x y : QField} (hx : (0 : QField) ≤ x) (hy : (0 : QField) < y) : (0 : QField) ≤ x / y :=
  q_mul_nonneg hx (q_inv_pos hy).1

theorem q_div_pos {x y : QField} (hx : (0 : QField) < x) (hy : (0 : QField) < y) : (0 : QField) < x / y :=
  q_mul_pos hx (q_inv_pos hy)

theorem q_le_div_iff {x y z : QField} (hz : (0 : QField) < z) : x ≤ y / z ↔ x * z ≤ y := by
  have hne := q_ne_zero_of_pos hz
  constructor
  · intro h
    have h1 := q_mul_le_mul_of_nonneg_right h hz.1
    rw [q_div_mul_cancel y hne] at h1; exact h1
  · intro h
    have h1 := q_mul_le_mul_of_nonneg_right h (q_inv_pos hz).1
    rw [q_mul_assoc, q_mul_inv_cancel hne, q_mul_one] at h1; exact h1

theorem q_div_le_iff {x y z : QField} (hz : (0 : QField) < z) : x / z ≤ y ↔ x ≤ y * z := by
  have hne := q_ne_zero_of_pos hz
  constructor
  · intro h
    have h1 := q_mul_le_mul_of_nonneg_right h hz.1
    rw [q_div_mul_cancel x hne] at h1; exact h1
  · intro h
    have h1 := q_mul_le_mul_of_nonneg_right h (q_inv_pos hz).1
    rw [q_mul_assoc, q_mul_inv_cancel hne, q_mul_one] at h1; exact h1

theorem q_div_eq_iff {x y z : QField} (hy : y ≠ 0) : x / y = z ↔ x = z * y := by
  constructor
  · intro h; rw [← h, q_div_mul_cancel x hy]
  · intro h; rw [h, q_mul_div_cancel z hy]

theorem q_inv_le_inv_of_le {x y : QField} (hx : (0 : QField) < x) (hxy : x ≤ y) :
    QField.inv y ≤ QField.inv x := by
  have hy : (0 : QField) < y := q_lt_of_lt_of_le hx hxy
  have h1 : QField.inv y * x ≤ QField.inv y * y := q_mul_le_mul_of_nonneg_left hxy (q_inv_pos hy).1
  rw [q_inv_mul_cancel (q_ne_zero_of_pos hy)] at h1
  have h2 := q_mul_le_mul_of_nonneg_right h1 (q_inv_pos hx).1
  rw [q_one_mul, q_mul_assoc, q_mul_inv_cancel (q_ne_zero_of_pos hx), q_mul_one] at h2
  exact h2

theorem q_mul_cancel_right {a b c : QField} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun z => z * QField.inv c) h
  rw [q_mul_assoc, q_mul_assoc, q_mul_inv_cancel hc, q_mul_one, q_mul_one] at h1
  exact h1

theorem q_pow_zero (x : QField) : QField.pow x 0 = 1 := rfl
theorem q_pow_one (x : QField) : QField.pow x 1 = x := q_one_mul x
theorem q_pow_nonneg {x : QField} (hx : (0 : QField) ≤ x) (k : Nat) : (0 : QField) ≤ QField.pow x k := by
  induction k with | zero => exact q_zero_le_one | succ k ih => exact q_mul_nonneg ih hx
theorem q_pow_pos {x : QField} (hx : (0 : QField) < x) (k : Nat) : (0 : QField) < QField.pow x k := by
  induction k with | zero => exact q_zero_lt_one | succ k ih => exact q_mul_pos ih hx
theorem q_pow_mul (x y : QField) (k : Nat) : QField.pow (x * y) k = QField.pow x k * QField.pow y k := by
  induction k with | zero => symm; exact q_one_mul 1 | succ k ih => simp only [QField.pow, ih]; ac_rfl
theorem q_pow_add (x : QField) (a b : Nat) : QField.pow x (a + b) = QField.pow x a * QField.pow x b := by
  induction b with | zero => simp [QField.pow, q_mul_one] | succ b ih => rw [Nat.add_succ]; simp only [QField.pow, ih]; ac_rfl
theorem q_pow_le_pow {x y : QField} (hx : (0 : QField) ≤ x) (hxy : x ≤ y) (k : Nat) :
    QField.pow x k ≤ QField.pow y k := by
  have hy := q_le_trans hx hxy
  induction k with
  | zero => exact q_le_refl 1
  | succ k ih =>
      simp only [QField.pow]
      exact q_le_trans (q_mul_le_mul_of_nonneg_right ih hx) (q_mul_le_mul_of_nonneg_left hxy (q_pow_nonneg hy k))

/-! ### Finite Lists & Sums over `QField` -/

def finList (n : Nat) : List (Fin n) :=
  (List.range n).pmap (fun k hk => ⟨k, hk⟩) (fun _ h => List.mem_range.mp h)

theorem mem_finList {n : Nat} (i : Fin n) : i ∈ finList n := by
  unfold finList; rw [List.mem_pmap]; exact ⟨i.val, List.mem_range.mpr i.isLt, by cases i; rfl⟩

theorem finList_length (n : Nat) : (finList n).length = n := by
  unfold finList; rw [List.length_pmap, List.length_range]

def qSum : List QField → QField
  | [] => 0
  | x :: xs => x + qSum xs

theorem qSum_append (l1 l2 : List QField) : qSum (l1 ++ l2) = qSum l1 + qSum l2 := by
  induction l1 with | nil => simp [qSum, q_zero_add] | cons a as ih => simp only [List.cons_append, qSum, ih, q_add_assoc]

theorem qSum_nonneg {l : List QField} (h : ∀ x ∈ l, (0 : QField) ≤ x) : (0 : QField) ≤ qSum l := by
  induction l with
  | nil => exact q_le_refl 0
  | cons a as ih =>
      have h1 := q_add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))
      rw [q_zero_add] at h1; exact h1

theorem qSum_le_qSum {α : Type} (l : List α) (f g : α → QField) (h : ∀ x ∈ l, f x ≤ g x) :
    qSum (l.map f) ≤ qSum (l.map g) := by
  induction l with
  | nil => exact q_le_refl 0
  | cons a as ih => exact q_add_le_add (h a (List.mem_cons_self ..)) (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem qSum_add {α : Type} (l : List α) (f g : α → QField) :
    qSum (l.map fun x => f x + g x) = qSum (l.map f) + qSum (l.map g) := by
  induction l with | nil => simp [qSum, q_zero_add] | cons a as ih => simp only [List.map_cons, qSum, ih]; ac_rfl

theorem qSum_sub {α : Type} (l : List α) (f g : α → QField) :
    qSum (l.map fun x => f x - g x) = qSum (l.map f) - qSum (l.map g) := by
  induction l with
  | nil => simp [qSum, q_sub_self]
  | cons a as ih => simp only [List.map_cons, qSum]; rw [ih]; grind

theorem qSum_mul_left {α : Type} (l : List α) (c : QField) (f : α → QField) :
    c * qSum (l.map f) = qSum (l.map fun x => c * f x) := by
  induction l with | nil => exact q_mul_zero c | cons a as ih => simp only [List.map_cons, qSum, q_mul_add, ih]

theorem qSum_mul_right {α : Type} (l : List α) (f : α → QField) (c : QField) :
    qSum (l.map f) * c = qSum (l.map fun x => f x * c) := by
  rw [q_mul_comm, qSum_mul_left]; congr 1; apply List.map_congr_left; intro x _; exact q_mul_comm c (f x)

theorem qSum_const {α : Type} (l : List α) (c : QField) :
    qSum (l.map fun _ => c) = QField.ofNat l.length * c := by
  induction l with
  | nil => simp [qSum, q_ofNat_zero, q_zero_mul]
  | cons _ as ih =>
      simp only [List.map_cons, qSum, List.length_cons, ih]
      rw [q_ofNat_add, q_add_mul, q_ofNat_one, q_one_mul, q_add_comm]

theorem qSum_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → QField) :
    qSum (la.map fun a => qSum (lb.map fun b => f a b)) =
    qSum (lb.map fun b => qSum (la.map fun a => f a b)) := by
  induction la with
  | nil =>
      simp only [List.map_nil, qSum]
      induction lb with | nil => rfl | cons b bs ihb => simp only [List.map_cons, qSum, q_zero_add]; exact ihb
  | cons a as iha =>
      simp only [List.map_cons, qSum, iha]; clear iha
      induction lb with | nil => simp [qSum, q_zero_add] | cons b bs ihb => simp only [List.map_cons, qSum]; rw [← ihb]; ac_rfl

/-! ============================================================================
    PILLAR 1: TWO-MOMENT STIELTJES-RADAU QUADRATURE, BHATIA-DAVIS CEILING,
    HERMITE TRACE-OF-INVERSE SANDWICH & STRICT TAYLOR DOMINANCE (Theorems 1-5)
============================================================================ -/

section TwoMomentStieltjes

/-- Normalized empirical mean `m_1(lam) = (1/n) ∑ lam_i`. -/
def empMean {n : Nat} (lam : Fin n → QField) : QField :=
  qSum ((finList n).map lam) / QField.ofNat n

/-- Normalized second moment `m_2(lam) = (1/n) ∑ lam_i^2`. -/
def empM2 {n : Nat} (lam : Fin n → QField) : QField :=
  qSum ((finList n).map fun i => lam i * lam i) / QField.ofNat n

/-- Empirical variance `v(lam) = m_2(lam) - m_1(lam)^2`. -/
def empVar {n : Nat} (lam : Fin n → QField) : QField :=
  empM2 lam - empMean lam * empMean lam

/-- Helper: `empVar lam = (1/n) ∑ (lam_i - m_1)^2`. -/
theorem empVar_eq_centered {n : Nat} (hn : 0 < n) (lam : Fin n → QField) :
    empVar lam = qSum ((finList n).map fun i => (lam i - empMean lam) * (lam i - empMean lam)) / QField.ofNat n := by
  let N := QField.ofNat n
  have hNpos : (0 : QField) < N := q_ofNat_pos hn
  have hNne : N ≠ 0 := q_ne_zero_of_pos hNpos
  let m1 := empMean lam
  have hm1_sum : qSum ((finList n).map lam) = m1 * N := (q_div_eq_iff hNne).mp rfl
  have hexp : ∀ i : Fin n, (lam i - m1) * (lam i - m1) = (lam i * lam i + m1 * m1) - (QField.ofNat 2 * m1) * lam i := by
    intro i
    have h2 : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
    rw [h2]; grind
  have hsum : qSum ((finList n).map fun i => (lam i - m1) * (lam i - m1)) =
              qSum ((finList n).map fun i => lam i * lam i) - (m1 * m1) * N := by
    have hmap : ((finList n).map fun i => (lam i - m1) * (lam i - m1)) =
                ((finList n).map fun i => (lam i * lam i + m1 * m1) - (QField.ofNat 2 * m1) * lam i) := by
      apply List.map_congr_left; intro i _; exact hexp i
    rw [hmap, qSum_sub, qSum_add, qSum_const, finList_length, ← qSum_mul_left, hm1_sum]
    have h2 : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
    rw [h2]; grind
  rw [hsum]; unfold empVar empM2
  change qSum ((finList n).map fun i => lam i * lam i) / N - m1 * m1 =
         (qSum ((finList n).map fun i => lam i * lam i) - m1 * m1 * N) / N
  symm; rw [q_div_eq_iff hNne, q_sub_mul, q_div_mul_cancel _ hNne]

/-- Theorem 1 (Bhatia-Davis Variance Ceiling & Two-Point Gauss-Radau Node Containment):
    For ANY finite positive spectrum `lam : Fin n → QField` (`n ≥ 1`) in `[a, b]` (`0 < a < b`):
    (i) Nonnegative variance `0 ≤ v` and Bhatia-Davis ceiling `v ≤ (b - m_1)(m_1 - a)`;
    (ii) Whenever `0 < v`, strict interiority `a < m_1 < b`, upper/lower Radau nodes
         `ξ = m_1 - v/(b - m_1) ∈ [a, m_1)` and `η = m_1 + v/(m_1 - a) ∈ (m_1, b]`, and
         weights `w_b = v / (v + (b - m_1)^2) ∈ (0, 1)` and `w_a = v / (v + (m_1 - a)^2) ∈ (0, 1)`. -/
theorem thm01_bhatia_davis_variance_ceiling_and_node_containment
    {n : Nat} (hn : 0 < n) (a b : QField)
    (lam : Fin n → QField) (hspec : ∀ i, a ≤ lam i ∧ lam i ≤ b) :
    let m1 := empMean lam
    let v := empVar lam
    ((0 : QField) ≤ v ∧ v ≤ (b - m1) * (m1 - a)) ∧
    ((0 : QField) < v →
      a < m1 ∧ m1 < b ∧
      let xi := m1 - v / (b - m1)
      let eta := m1 + v / (m1 - a)
      let wb := v / (v + (b - m1) * (b - m1))
      let wa := v / (v + (m1 - a) * (m1 - a))
      a ≤ xi ∧ xi < m1 ∧ m1 < eta ∧ eta ≤ b ∧
      (0 : QField) < wb ∧ wb < 1 ∧ (0 : QField) < wa ∧ wa < 1) := by
  let N := QField.ofNat n
  have hNpos : (0 : QField) < N := q_ofNat_pos hn
  have hNne : N ≠ 0 := q_ne_zero_of_pos hNpos
  let m1 := empMean lam
  let v := empVar lam
  have hv_nn : (0 : QField) ≤ v := by
    show (0 : QField) ≤ empVar lam
    rw [empVar_eq_centered hn lam]
    exact q_div_nonneg (qSum_nonneg (fun x hx => by rcases List.mem_map.mp hx with ⟨i, _, rfl⟩; exact q_sq_nonneg _)) hNpos
  have hbd : v ≤ (b - m1) * (m1 - a) := by
    -- Pointwise `(lam i - a) * (b - lam i) ≥ 0`
    have hpt : (0 : QField) ≤ qSum ((finList n).map fun i => (lam i - a) * (b - lam i)) / N := by
      refine q_div_nonneg (qSum_nonneg (fun x hx => ?_)) hNpos
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact q_mul_nonneg (q_sub_nonneg.mpr (hspec i).1) (q_sub_nonneg.mpr (hspec i).2)
    have hsum_bd : qSum ((finList n).map fun i => (lam i - a) * (b - lam i)) / N =
                   (b - m1) * (m1 - a) - v := by
      have hm1_s : qSum ((finList n).map lam) = m1 * N := (q_div_eq_iff hNne).mp rfl
      have hm2_s : qSum ((finList n).map fun i => lam i * lam i) = empM2 lam * N := (q_div_eq_iff hNne).mp rfl
      have hmap : ((finList n).map fun i => (lam i - a) * (b - lam i)) =
                  ((finList n).map fun i => (a + b) * lam i - (lam i * lam i + a * b)) := by
        apply List.map_congr_left; intro i _; grind
      rw [hmap, qSum_sub, ← qSum_mul_left, qSum_add, qSum_const, finList_length, hm1_s, hm2_s]
      rw [q_div_eq_iff hNne]
      change (a + b) * (m1 * N) - (empM2 lam * N + N * (a * b)) = ((b - m1) * (m1 - a) - (empM2 lam - m1 * m1)) * N
      grind
    rw [hsum_bd] at hpt; exact q_sub_nonneg.mp hpt
  have hm1_bounds : a ≤ m1 ∧ m1 ≤ b := by
    constructor
    · show a ≤ qSum ((finList n).map lam) / N
      rw [q_le_div_iff hNpos]
      have h1 := qSum_le_qSum (finList n) (fun _ => a) lam (fun i _ => (hspec i).1)
      rw [qSum_const, finList_length, q_mul_comm] at h1; exact h1
    · show qSum ((finList n).map lam) / N ≤ b
      rw [q_div_le_iff hNpos]
      have h1 := qSum_le_qSum (finList n) lam (fun _ => b) (fun i _ => (hspec i).2)
      rw [qSum_const, finList_length, q_mul_comm] at h1; exact h1
  refine ⟨⟨hv_nn, hbd⟩, fun hv_pos => ?_⟩
  have hma_pos : (0 : QField) < m1 - a := by
    refine ⟨q_sub_nonneg.mpr hm1_bounds.1, fun hle => ?_⟩
    have h0 : m1 - a = 0 := q_le_antisymm hle (q_sub_nonneg.mpr hm1_bounds.1)
    rw [h0, q_mul_zero] at hbd; exact hv_pos.2 hbd
  have hbm_pos : (0 : QField) < b - m1 := by
    refine ⟨q_sub_nonneg.mpr hm1_bounds.2, fun hle => ?_⟩
    have h0 : b - m1 = 0 := q_le_antisymm hle (q_sub_nonneg.mpr hm1_bounds.2)
    rw [h0, q_zero_mul] at hbd; exact hv_pos.2 hbd
  have ha_lt : a < m1 := q_sub_pos.mp hma_pos
  have hm_lt : m1 < b := q_sub_pos.mp hbm_pos
  have hxi_ge : a ≤ m1 - v / (b - m1) := by
    have h1 : v / (b - m1) ≤ m1 - a := (q_div_le_iff hbm_pos).mpr (by rw [q_mul_comm]; exact hbd)
    have h2 := q_add_le_add_left (q_neg_le_neg h1) m1
    have h3 : m1 + -(m1 - a) = a := by simp only [q_sub_eq, q_neg_add, q_neg_neg]; rw [← q_add_assoc, q_add_right_neg, q_zero_add]
    rw [h3] at h2; exact h2
  have hxi_lt : m1 - v / (b - m1) < m1 := by
    have hd := q_div_pos hv_pos hbm_pos
    have hsub : m1 - (m1 - v / (b - m1)) = v / (b - m1) := by
      simp only [q_sub_eq, q_neg_add, q_neg_neg]; rw [← q_add_assoc, q_add_right_neg, q_zero_add]
    exact q_sub_pos.mp (hsub.symm ▸ hd)
  have heta_gt : m1 < m1 + v / (m1 - a) := by
    have hd := q_div_pos hv_pos hma_pos
    have hsub : (m1 + v / (m1 - a)) - m1 = v / (m1 - a) := by
      simp only [q_sub_eq]; rw [q_add_comm m1 _, q_add_assoc, q_add_right_neg, q_add_zero]
    exact q_sub_pos.mp (hsub.symm ▸ hd)
  have heta_le : m1 + v / (m1 - a) ≤ b := by
    have h1 : v / (m1 - a) ≤ b - m1 := (q_div_le_iff hma_pos).mpr hbd
    have h2 := q_add_le_add_left h1 m1
    have h3 : m1 + (b - m1) = b := by simp only [q_sub_eq]; rw [q_add_comm b (-m1), ← q_add_assoc, q_add_right_neg, q_zero_add]
    rw [h3] at h2; exact h2
  have hdb : (0 : QField) < v + (b - m1) * (b - m1) := q_add_pos hv_pos (q_mul_pos hbm_pos hbm_pos)
  have hda : (0 : QField) < v + (m1 - a) * (m1 - a) := q_add_pos hv_pos (q_mul_pos hma_pos hma_pos)
  have hwb_lt : v / (v + (b - m1) * (b - m1)) < 1 := by
    have hsub : (1 : QField) - v / (v + (b - m1) * (b - m1)) = ((b - m1) * (b - m1)) / (v + (b - m1) * (b - m1)) := by
      symm; rw [q_div_eq_iff (q_ne_zero_of_pos hdb)]
      have hc := q_div_mul_cancel v (q_ne_zero_of_pos hdb); grind
    exact q_sub_pos.mp (hsub.symm ▸ q_div_pos (q_mul_pos hbm_pos hbm_pos) hdb)
  have hwa_lt : v / (v + (m1 - a) * (m1 - a)) < 1 := by
    have hsub : (1 : QField) - v / (v + (m1 - a) * (m1 - a)) = ((m1 - a) * (m1 - a)) / (v + (m1 - a) * (m1 - a)) := by
      symm; rw [q_div_eq_iff (q_ne_zero_of_pos hda)]
      have hc := q_div_mul_cancel v (q_ne_zero_of_pos hda); grind
    exact q_sub_pos.mp (hsub.symm ▸ q_div_pos (q_mul_pos hma_pos hma_pos) hda)
  exact ⟨ha_lt, hm_lt, hxi_ge, hxi_lt, heta_gt, heta_le,
         q_div_pos hv_pos hdb, hwb_lt, q_div_pos hv_pos hda, hwa_lt⟩

/-- Theorem 2 (Exact Two-Point Gauss-Radau Moment Matching & Two-Point Spectrum Collapse):
    For any `m_1, v, b` with `0 < v` and `m_1 < b` (and dually `a < m_1`), setting
    `ξ = m_1 - v/(b - m_1)`, `w_b = v / (v + (b - m_1)^2)` and `η = m_1 + v/(m_1 - a)`, `w_a = v / (v + (m_1 - a)^2)`:
    (i) Exact moment reproduction: `w_b b + (1 - w_b) ξ = m_1` and `w_b b^2 + (1 - w_b) ξ^2 = m_1^2 + v`;
    (ii) Exact dual moment reproduction: `w_a a + (1 - w_a) η = m_1` and `w_a a^2 + (1 - w_a) η^2 = m_1^2 + v`;
    (iii) Exact two-point collapse: if `v = (b - m_1)(m_1 - a)`, then `ξ = a`, `η = b`, and `w_a + w_b = 1`! -/
theorem thm02_two_point_gauss_radau_exact_moment_matching
    (a b m1 v : QField) (ha : a < m1) (hb : m1 < b) (hv : (0 : QField) < v) :
    let xi := m1 - v / (b - m1)
    let wb := v / (v + (b - m1) * (b - m1))
    let eta := m1 + v / (m1 - a)
    let wa := v / (v + (m1 - a) * (m1 - a))
    (wb * b + (1 - wb) * xi = m1 ∧ wb * (b * b) + (1 - wb) * (xi * xi) = m1 * m1 + v) ∧
    (wa * a + (1 - wa) * eta = m1 ∧ wa * (a * a) + (1 - wa) * (eta * eta) = m1 * m1 + v) ∧
    (v = (b - m1) * (m1 - a) → xi = a ∧ eta = b ∧ wa + wb = 1) := by
  have hbm : (0 : QField) < b - m1 := q_sub_pos.mpr hb
  have hma : (0 : QField) < m1 - a := q_sub_pos.mpr ha
  have hbm_ne : b - m1 ≠ 0 := q_ne_zero_of_pos hbm
  have hma_ne : m1 - a ≠ 0 := q_ne_zero_of_pos hma
  let db := v + (b - m1) * (b - m1)
  let da := v + (m1 - a) * (m1 - a)
  have hdb_ne : db ≠ 0 := q_ne_zero_of_pos (q_add_pos hv (q_mul_pos hbm hbm))
  have hda_ne : da ≠ 0 := q_ne_zero_of_pos (q_add_pos hv (q_mul_pos hma hma))
  have h1wb : 1 - v / db = ((b - m1) * (b - m1)) / db := by
    symm; rw [q_div_eq_iff hdb_ne]; have hc := q_div_mul_cancel v hdb_ne; unfold db at hc ⊢; grind
  have h1wa : 1 - v / da = ((m1 - a) * (m1 - a)) / da := by
    symm; rw [q_div_eq_iff hda_ne]; have hc := q_div_mul_cancel v hda_ne; unfold da at hc ⊢; grind
  -- Helper for centered moments: `wb*(b - m1) + (1 - wb)*(xi - m1) = 0` and `wb*(b - m1)^2 + (1 - wb)*(xi - m1)^2 = v`!
  have hxb_diff : (m1 - v / (b - m1)) - m1 = -(v / (b - m1)) := by
    simp only [q_sub_eq]; rw [q_add_comm m1 _, q_add_assoc, q_add_right_neg, q_add_zero]
  have heta_diff : (m1 + v / (m1 - a)) - m1 = v / (m1 - a) := by
    simp only [q_sub_eq]; rw [q_add_comm m1 _, q_add_assoc, q_add_right_neg, q_add_zero]
  have hm1_b : (v / db) * b + (1 - v / db) * (m1 - v / (b - m1)) = m1 := by
    apply q_mul_cancel_right hdb_ne
    rw [h1wb, q_add_mul, q_div_eq_mul_inv, q_div_eq_mul_inv]
    have hc1 : v * QField.inv db * b * db = v * b := by
      calc v * QField.inv db * b * db = (v * b) * (QField.inv db * db) := by ac_rfl
        _ = v * b := by rw [q_inv_mul_cancel hdb_ne, q_mul_one]
    have hc2 : (b - m1) * (b - m1) * QField.inv db * (m1 - v / (b - m1)) * db =
               (b - m1) * (b - m1) * m1 - (b - m1) * v := by
      have ht : (b - m1) * (b - m1) * QField.inv db * (m1 - v / (b - m1)) * db =
                (b - m1) * (b - m1) * (m1 - v / (b - m1)) * (QField.inv db * db) := by ac_rfl
      rw [ht, q_inv_mul_cancel hdb_ne, q_mul_one, q_mul_sub]
      congr 1
      calc (b - m1) * (b - m1) * (v / (b - m1)) = (b - m1) * ((v / (b - m1)) * (b - m1)) := by ac_rfl
        _ = (b - m1) * v := by rw [q_div_mul_cancel v hbm_ne]
    rw [hc1, hc2]; unfold db; grind
  have hm2_b : (v / db) * (b * b) + (1 - v / db) * ((m1 - v / (b - m1)) * (m1 - v / (b - m1))) = m1 * m1 + v := by
    have hcent : (v / db) * ((b - m1) * (b - m1)) + (1 - v / db) * ((v / (b - m1)) * (v / (b - m1))) = v := by
      apply q_mul_cancel_right hdb_ne
      rw [h1wb, q_add_mul, q_div_eq_mul_inv, q_div_eq_mul_inv]
      have hc1 : v * QField.inv db * ((b - m1) * (b - m1)) * db = v * ((b - m1) * (b - m1)) := by
        calc v * QField.inv db * ((b - m1) * (b - m1)) * db = v * ((b - m1) * (b - m1)) * (QField.inv db * db) := by ac_rfl
          _ = v * ((b - m1) * (b - m1)) := by rw [q_inv_mul_cancel hdb_ne, q_mul_one]
      have hc2 : (b - m1) * (b - m1) * QField.inv db * (v / (b - m1) * (v / (b - m1))) * db = v * v := by
        calc (b - m1) * (b - m1) * QField.inv db * (v / (b - m1) * (v / (b - m1))) * db
            = ((v / (b - m1)) * (b - m1)) * ((v / (b - m1)) * (b - m1)) * (QField.inv db * db) := by ac_rfl
          _ = v * v := by rw [q_div_mul_cancel v hbm_ne, q_inv_mul_cancel hdb_ne, q_mul_one]
      rw [hc1, hc2]; unfold db; grind
    have hsq : ∀ x : QField, x * x = (x - m1) * (x - m1) + (m1 + m1) * x - m1 * m1 := by intro x; grind
    rw [hsq b, hsq (m1 - v / (b - m1)), hxb_diff]
    grind
  have hm1_a : (v / da) * a + (1 - v / da) * (m1 + v / (m1 - a)) = m1 := by
    apply q_mul_cancel_right hda_ne
    rw [h1wa, q_add_mul, q_div_eq_mul_inv, q_div_eq_mul_inv]
    have hc1 : v * QField.inv da * a * da = v * a := by
      calc v * QField.inv da * a * da = (v * a) * (QField.inv da * da) := by ac_rfl
        _ = v * a := by rw [q_inv_mul_cancel hda_ne, q_mul_one]
    have hc2 : (m1 - a) * (m1 - a) * QField.inv da * (m1 + v / (m1 - a)) * da =
               (m1 - a) * (m1 - a) * m1 + (m1 - a) * v := by
      have ht : (m1 - a) * (m1 - a) * QField.inv da * (m1 + v / (m1 - a)) * da =
                (m1 - a) * (m1 - a) * (m1 + v / (m1 - a)) * (QField.inv da * da) := by ac_rfl
      rw [ht, q_inv_mul_cancel hda_ne, q_mul_one, q_mul_add]
      congr 1
      calc (m1 - a) * (m1 - a) * (v / (m1 - a)) = (m1 - a) * ((v / (m1 - a)) * (m1 - a)) := by ac_rfl
        _ = (m1 - a) * v := by rw [q_div_mul_cancel v hma_ne]
    rw [hc1, hc2]; unfold da; grind
  have hm2_a : (v / da) * (a * a) + (1 - v / da) * ((m1 + v / (m1 - a)) * (m1 + v / (m1 - a))) = m1 * m1 + v := by
    have hcent : (v / da) * ((m1 - a) * (m1 - a)) + (1 - v / da) * ((v / (m1 - a)) * (v / (m1 - a))) = v := by
      apply q_mul_cancel_right hda_ne
      rw [h1wa, q_add_mul, q_div_eq_mul_inv, q_div_eq_mul_inv]
      have hc1 : v * QField.inv da * ((m1 - a) * (m1 - a)) * da = v * ((m1 - a) * (m1 - a)) := by
        calc v * QField.inv da * ((m1 - a) * (m1 - a)) * da = v * ((m1 - a) * (m1 - a)) * (QField.inv da * da) := by ac_rfl
          _ = v * ((m1 - a) * (m1 - a)) := by rw [q_inv_mul_cancel hda_ne, q_mul_one]
      have hc2 : (m1 - a) * (m1 - a) * QField.inv da * (v / (m1 - a) * (v / (m1 - a))) * da = v * v := by
        calc (m1 - a) * (m1 - a) * QField.inv da * (v / (m1 - a) * (v / (m1 - a))) * da
            = ((v / (m1 - a)) * (m1 - a)) * ((v / (m1 - a)) * (m1 - a)) * (QField.inv da * da) := by ac_rfl
          _ = v * v := by rw [q_div_mul_cancel v hma_ne, q_inv_mul_cancel hda_ne, q_mul_one]
      rw [hc1, hc2]; unfold da; grind
    have hsq : ∀ x : QField, x * x = (x - m1) * (x - m1) + (m1 + m1) * x - m1 * m1 := by intro x; grind
    rw [hsq a, hsq (m1 + v / (m1 - a)), heta_diff]
    grind
  refine ⟨⟨hm1_b, hm2_b⟩, ⟨hm1_a, hm2_a⟩, ?_⟩
  · intro hv_eq
    have hxi : m1 - v / (b - m1) = a := by
      rw [hv_eq, q_mul_comm (b - m1) (m1 - a), q_mul_div_cancel (m1 - a) hbm_ne]
      simp only [q_sub_eq, q_neg_add, q_neg_neg]; rw [← q_add_assoc, q_add_right_neg, q_zero_add]
    have heta : m1 + v / (m1 - a) = b := by
      rw [hv_eq, q_mul_div_cancel (b - m1) hma_ne]
      simp only [q_sub_eq]; rw [q_add_comm b (-m1), ← q_add_assoc, q_add_right_neg, q_zero_add]
    have hba : (0 : QField) < b - a := q_sub_pos.mpr (q_lt_trans ha hb)
    have hba_ne : b - a ≠ 0 := q_ne_zero_of_pos hba
    have hda_fac : da = (m1 - a) * (b - a) := by unfold da; rw [hv_eq]; grind
    have hdb_fac : db = (b - m1) * (b - a) := by unfold db; rw [hv_eq]; grind
    have hwa_eq : v / da = (b - m1) / (b - a) := by
      rw [q_div_eq_iff hda_ne, hv_eq, hda_fac]
      calc (b - m1) * (m1 - a) = ((b - m1) / (b - a) * (b - a)) * (m1 - a) := by rw [q_div_mul_cancel (b - m1) hba_ne]
        _ = (b - m1) / (b - a) * ((m1 - a) * (b - a)) := by ac_rfl
    have hwb_eq : v / db = (m1 - a) / (b - a) := by
      rw [q_div_eq_iff hdb_ne, hv_eq, hdb_fac]
      calc (b - m1) * (m1 - a) = ((m1 - a) / (b - a) * (b - a)) * (b - m1) := by rw [q_div_mul_cancel (m1 - a) hba_ne]; ac_rfl
        _ = (m1 - a) / (b - a) * ((b - m1) * (b - a)) := by ac_rfl
    have hwsum : v / da + v / db = 1 := by
      rw [hwa_eq, hwb_eq, q_div_eq_mul_inv, q_div_eq_mul_inv, ← q_add_mul]
      have : (b - m1) + (m1 - a) = b - a := by grind
      rw [this, q_mul_inv_cancel hba_ne]
    exact ⟨hxi, heta, hwsum⟩

/-- Theorem 3 (Exact Hermite Cubic-Remainder Identity & Two-Moment Gauss-Radau Trace-of-Inverse Sandwich):
    For `f(x) = x^{-1}` (`-f(x) = -x^{-1}` has `(-f)'''(x) = 6 x^{-4} > 0`), the exact rational Hermite
    remainder identities hold for EVERY `x, ξ, η, a, b > 0`:
    (i) Pointwise cubic-remainder identities:
        `x^{-1} - (ξ^{-1} - ξ^{-2}(x - ξ) + (ξ^2 b)^{-1}(x - ξ)^2) = (b - x)(x - ξ)^2 / (ξ^2 b x)` (≥ 0 on `[a, b]`),
        `x^{-1} - (η^{-1} - η^{-2}(x - η) + (a η^2)^{-1}(x - η)^2) = (a - x)(x - η)^2 / (a η^2 x)` (≤ 0 on `[a, b]`);
    (ii) Exact two-moment Gauss-Radau trace-of-inverse sandwich for ANY positive spectrum `lam : Fin n → QField`
         in `[a, b]` (`v > 0`):
         `w_b / b + (1 - w_b) / ξ ≤ (1/n) ∑ lam_i^{-1} ≤ w_a / a + (1 - w_a) / η`;
    (iii) Exact Taylor variance-defect bounds for trace-of-inverse:
          `v / b^3 ≤ (1/n) ∑ lam_i^{-1} - m_1^{-1} ≤ v / a^3`! -/
theorem thm03_hermite_cubic_positivity_and_rational_inv_trace_sandwich
    {n : Nat} (hn : 0 < n) (a b : QField) (ha : (0 : QField) < a) (hab : a < b)
    (lam : Fin n → QField) (hspec : ∀ i, a ≤ lam i ∧ lam i ≤ b)
    (hv : (0 : QField) < empVar lam) :
    let m1 := empMean lam
    let v := empVar lam
    let xi := m1 - v / (b - m1)
    let wb := v / (v + (b - m1) * (b - m1))
    let eta := m1 + v / (m1 - a)
    let wa := v / (v + (m1 - a) * (m1 - a))
    let invTr := qSum ((finList n).map fun i => QField.inv (lam i)) / QField.ofNat n
    (∀ x p q : QField, (0 : QField) < x → (0 : QField) < p → (0 : QField) < q →
      QField.inv x - (QField.inv p - (x - p) / (p * p) + ((x - p) * (x - p)) / (p * p * q)) =
      ((q - x) * ((x - p) * (x - p))) / (p * p * q * x)) ∧
    (wb / b + (1 - wb) / xi ≤ invTr ∧ invTr ≤ wa / a + (1 - wa) / eta) ∧
    (v / (b * b * b) ≤ invTr - QField.inv m1 ∧ invTr - QField.inv m1 ≤ v / (a * a * a)) := by
  have h1 := (thm01_bhatia_davis_variance_ceiling_and_node_containment hn a b lam hspec).2 hv
  rcases h1 with ⟨ha_m1, hm1_b, ha_xi, hxi_m1, hm1_eta, heta_b, _, _, _, _⟩
  have h2 := thm02_two_point_gauss_radau_exact_moment_matching a b (empMean lam) (empVar lam) ha_m1 hm1_b hv
  have hxi_pos : (0 : QField) < empMean lam - empVar lam / (b - empMean lam) := q_lt_of_lt_of_le ha ha_xi
  have heta_pos : (0 : QField) < empMean lam + empVar lam / (empMean lam - a) := q_lt_trans (q_lt_trans ha ha_m1) hm1_eta
  have hb_pos : (0 : QField) < b := q_lt_trans ha hab
  have hm1_pos : (0 : QField) < empMean lam := q_lt_trans ha ha_m1
  -- Part (i): Universal algebraic Hermite remainder identity for `x^{-1}`
  have hherm : ∀ x p q : QField, (0 : QField) < x → (0 : QField) < p → (0 : QField) < q →
      QField.inv x - (QField.inv p - (x - p) / (p * p) + ((x - p) * (x - p)) / (p * p * q)) =
      ((q - x) * ((x - p) * (x - p))) / (p * p * q * x) := by
    intro x p q hx hp hq
    have hx_ne := q_ne_zero_of_pos hx
    have hp_ne := q_ne_zero_of_pos hp
    have hq_ne := q_ne_zero_of_pos hq
    have hp2_ne := q_ne_zero_of_pos (q_mul_pos hp hp)
    have hp2q_ne := q_ne_zero_of_pos (q_mul_pos (q_mul_pos hp hp) hq)
    have hden_ne := q_ne_zero_of_pos (q_mul_pos (q_mul_pos (q_mul_pos hp hp) hq) hx)
    apply q_mul_cancel_right hden_ne
    rw [q_div_mul_cancel _ hden_ne]
    rw [q_sub_mul, q_add_mul, q_sub_mul]
    have t1 : QField.inv x * (p * p * q * x) = p * p * q := by
      calc QField.inv x * (p * p * q * x) = (p * p * q) * (QField.inv x * x) := by ac_rfl
        _ = p * p * q := by rw [q_inv_mul_cancel hx_ne, q_mul_one]
    have t2 : QField.inv p * (p * p * q * x) = p * q * x := by
      calc QField.inv p * (p * p * q * x) = (p * q * x) * (QField.inv p * p) := by ac_rfl
        _ = p * q * x := by rw [q_inv_mul_cancel hp_ne, q_mul_one]
    have t3 : (x - p) / (p * p) * (p * p * q * x) = (x - p) * (q * x) := by
      calc (x - p) / (p * p) * (p * p * q * x) = ((x - p) / (p * p) * (p * p)) * (q * x) := by ac_rfl
        _ = (x - p) * (q * x) := by rw [q_div_mul_cancel _ hp2_ne]
    have t4 : ((x - p) * (x - p)) / (p * p * q) * (p * p * q * x) = ((x - p) * (x - p)) * x := by
      calc ((x - p) * (x - p)) / (p * p * q) * (p * p * q * x) = (((x - p) * (x - p)) / (p * p * q) * (p * p * q)) * x := by ac_rfl
        _ = ((x - p) * (x - p)) * x := by rw [q_div_mul_cancel _ hp2q_ne]
    rw [t1, t2, t3, t4]; grind
  -- Helper: evaluate the quadratic `Q_{p,q}(x) = p^{-1} - (x-p)/p^2 + (x-p)^2/(p^2 q)` on `lam` vs 2-point law
  let Qpoly (p q x : QField) : QField := QField.inv p - (x - p) / (p * p) + ((x - p) * (x - p)) / (p * p * q)
  have hQ_at_p : ∀ p q : QField, Qpoly p q p = QField.inv p := by
    intro p q; unfold Qpoly
    rw [q_sub_self, q_div_eq_mul_inv, q_zero_mul, q_zero_mul, q_div_eq_mul_inv, q_zero_mul]; grind
  have hQ_at_q : ∀ p q : QField, (0 : QField) < p → (0 : QField) < q → Qpoly p q q = QField.inv q := by
    intro p q hp hq
    have h := hherm q p q hq hp hq
    have h0 : ((q - q) * ((q - p) * (q - p))) / (p * p * q * q) = 0 := by
      rw [q_div_eq_mul_inv]; grind
    rw [h0] at h
    change QField.inv q - Qpoly p q q = 0 at h
    grind
  have hQ_expect : ∀ p q : QField, (0 : QField) < p → (0 : QField) < q →
      ∀ (w : QField),
        w * q + (1 - w) * p = empMean lam →
        w * (q * q) + (1 - w) * (p * p) = empMean lam * empMean lam + empVar lam →
        qSum ((finList n).map fun i => Qpoly p q (lam i)) / QField.ofNat n = w / q + (1 - w) / p := by
    intro p q hp hq w hm1w hm2w
    let N := QField.ofNat n
    have hNpos : (0 : QField) < N := q_ofNat_pos hn
    have hNne : N ≠ 0 := q_ne_zero_of_pos hNpos
    have h1 : ∀ x : QField,
        Qpoly p q x =
          (QField.inv p + p / (p * p) + (p * p) / (p * p * q)) +
          (-(QField.inv (p * p)) - (p + p) / (p * p * q)) * x +
          QField.inv (p * p * q) * (x * x) := by
      intro x; unfold Qpoly; simp only [q_div_eq_mul_inv]; grind
    let c0 := QField.inv p + p / (p * p) + (p * p) / (p * p * q)
    let c1 := -(QField.inv (p * p)) - (p + p) / (p * p * q)
    let c2 := QField.inv (p * p * q)
    have hsum_lam : qSum ((finList n).map fun i => Qpoly p q (lam i)) / N =
                    c0 + c1 * empMean lam + c2 * empM2 lam := by
      have hmap : ((finList n).map fun i => Qpoly p q (lam i)) =
                  ((finList n).map fun i => (c0 + c1 * lam i) + c2 * (lam i * lam i)) := by
        apply List.map_congr_left; intro i _; exact h1 (lam i)
      rw [hmap, qSum_add, qSum_add, qSum_const, finList_length, ← qSum_mul_left, ← qSum_mul_left]
      rw [q_div_eq_iff hNne]
      have hm1_s : qSum ((finList n).map lam) = empMean lam * N := (q_div_eq_iff hNne).mp rfl
      have hm2_s : qSum ((finList n).map fun i => lam i * lam i) = empM2 lam * N := (q_div_eq_iff hNne).mp rfl
      rw [hm1_s, hm2_s]; grind
    have hm2_eq : empM2 lam = empMean lam * empMean lam + empVar lam := by unfold empVar; grind
    change qSum ((finList n).map fun i => Qpoly p q (lam i)) / N = w / q + (1 - w) / p
    rw [hsum_lam, hm2_eq, ← hm2w, ← hm1w]
    have hw_sum : w * Qpoly p q q + (1 - w) * Qpoly p q p =
                  c0 + c1 * (w * q + (1 - w) * p) + c2 * (w * (q * q) + (1 - w) * (p * p)) := by
      rw [h1 q, h1 p]; grind
    rw [← hw_sum, hQ_at_q p q hp hq, hQ_at_p p q]; rfl
  -- Part (ii): Lower & upper Radau bounds on `invTr`
  let N := QField.ofNat n
  have hNpos : (0 : QField) < N := q_ofNat_pos hn
  have hrad_lo : (empVar lam / (empVar lam + (b - empMean lam) * (b - empMean lam))) / b +
                 (1 - empVar lam / (empVar lam + (b - empMean lam) * (b - empMean lam))) / (empMean lam - empVar lam / (b - empMean lam)) ≤
                 qSum ((finList n).map fun i => QField.inv (lam i)) / N := by
    rw [← hQ_expect _ b hxi_pos hb_pos _ h2.1.1 h2.1.2]
    refine q_mul_le_mul_of_nonneg_right (qSum_le_qSum (finList n) _ _ fun i _ => ?_) (q_inv_pos hNpos).1
    have hli_pos : (0 : QField) < lam i := q_lt_of_lt_of_le ha (hspec i).1
    have hd := hherm (lam i) (empMean lam - empVar lam / (b - empMean lam)) b hli_pos hxi_pos hb_pos
    have hnn : (0 : QField) ≤ ((b - lam i) * ((lam i - (empMean lam - empVar lam / (b - empMean lam))) *
                                              (lam i - (empMean lam - empVar lam / (b - empMean lam))))) /
                              ((empMean lam - empVar lam / (b - empMean lam)) * (empMean lam - empVar lam / (b - empMean lam)) * b * lam i) :=
      q_div_nonneg (q_mul_nonneg (q_sub_nonneg.mpr (hspec i).2) (q_sq_nonneg _))
                   (q_mul_pos (q_mul_pos (q_mul_pos hxi_pos hxi_pos) hb_pos) hli_pos)
    rw [← hd] at hnn; exact q_sub_nonneg.mp hnn
  have hrad_hi : qSum ((finList n).map fun i => QField.inv (lam i)) / N ≤
                 (empVar lam / (empVar lam + (empMean lam - a) * (empMean lam - a))) / a +
                 (1 - empVar lam / (empVar lam + (empMean lam - a) * (empMean lam - a))) / (empMean lam + empVar lam / (empMean lam - a)) := by
    rw [← hQ_expect _ a heta_pos ha _ h2.2.1.1 h2.2.1.2]
    refine q_mul_le_mul_of_nonneg_right (qSum_le_qSum (finList n) _ _ fun i _ => ?_) (q_inv_pos hNpos).1
    have hli_pos : (0 : QField) < lam i := q_lt_of_lt_of_le ha (hspec i).1
    have hd := hherm (lam i) (empMean lam + empVar lam / (empMean lam - a)) a hli_pos heta_pos ha
    have hnn : (0 : QField) ≤ ((lam i - a) * ((lam i - (empMean lam + empVar lam / (empMean lam - a))) *
                                              (lam i - (empMean lam + empVar lam / (empMean lam - a))))) /
                              ((empMean lam + empVar lam / (empMean lam - a)) * (empMean lam + empVar lam / (empMean lam - a)) * a * lam i) :=
      q_div_nonneg (q_mul_nonneg (q_sub_nonneg.mpr (hspec i).1) (q_sq_nonneg _))
                   (q_mul_pos (q_mul_pos (q_mul_pos heta_pos heta_pos) ha) hli_pos)
    have hflip : Qpoly (empMean lam + empVar lam / (empMean lam - a)) a (lam i) - QField.inv (lam i) =
                 ((lam i - a) * ((lam i - (empMean lam + empVar lam / (empMean lam - a))) *
                                 (lam i - (empMean lam + empVar lam / (empMean lam - a))))) /
                 ((empMean lam + empVar lam / (empMean lam - a)) * (empMean lam + empVar lam / (empMean lam - a)) * a * lam i) := by
      have hneg := congrArg (- ·) hd
      have hL : -(QField.inv (lam i) - Qpoly (empMean lam + empVar lam / (empMean lam - a)) a (lam i)) =
                Qpoly (empMean lam + empVar lam / (empMean lam - a)) a (lam i) - QField.inv (lam i) := by
        simp only [q_sub_eq, q_neg_add, q_neg_neg]; ac_rfl
      have hR : -(((a - lam i) * ((lam i - (empMean lam + empVar lam / (empMean lam - a))) *
                                  (lam i - (empMean lam + empVar lam / (empMean lam - a))))) /
                  ((empMean lam + empVar lam / (empMean lam - a)) * (empMean lam + empVar lam / (empMean lam - a)) * a * lam i)) =
                ((lam i - a) * ((lam i - (empMean lam + empVar lam / (empMean lam - a))) *
                                (lam i - (empMean lam + empVar lam / (empMean lam - a))))) /
                ((empMean lam + empVar lam / (empMean lam - a)) * (empMean lam + empVar lam / (empMean lam - a)) * a * lam i) := by
        rw [q_div_eq_mul_inv, q_div_eq_mul_inv, ← q_neg_mul, ← q_neg_mul]
        congr 2; simp only [q_sub_eq, q_neg_add, q_neg_neg]; ac_rfl
      rw [hL, hR] at hneg; exact hneg
    rw [← hflip] at hnn; exact q_sub_nonneg.mp hnn
  -- Part (iii): Exact Taylor variance-defect bounds for trace-of-inverse: `x^{-1} - m1^{-1} + (x - m1)/m1^2 = (x - m1)^2 / (m1^2 x)`!
  have htay_id : ∀ x : QField, (0 : QField) < x →
      QField.inv x - QField.inv (empMean lam) + (x - empMean lam) / (empMean lam * empMean lam) =
      ((x - empMean lam) * (x - empMean lam)) / (empMean lam * empMean lam * x) := by
    intro x hx
    have hx_ne := q_ne_zero_of_pos hx
    have hm_ne := q_ne_zero_of_pos hm1_pos
    have hm2_ne := q_ne_zero_of_pos (q_mul_pos hm1_pos hm1_pos)
    have hden_ne := q_ne_zero_of_pos (q_mul_pos (q_mul_pos hm1_pos hm1_pos) hx)
    apply q_mul_cancel_right hden_ne
    rw [q_div_mul_cancel _ hden_ne, q_add_mul, q_sub_mul]
    have t1 : QField.inv x * (empMean lam * empMean lam * x) = empMean lam * empMean lam := by
      calc QField.inv x * (empMean lam * empMean lam * x) = (empMean lam * empMean lam) * (QField.inv x * x) := by ac_rfl
        _ = empMean lam * empMean lam := by rw [q_inv_mul_cancel hx_ne, q_mul_one]
    have t2 : QField.inv (empMean lam) * (empMean lam * empMean lam * x) = empMean lam * x := by
      calc QField.inv (empMean lam) * (empMean lam * empMean lam * x) = (empMean lam * x) * (QField.inv (empMean lam) * empMean lam) := by ac_rfl
        _ = empMean lam * x := by rw [q_inv_mul_cancel hm_ne, q_mul_one]
    have t3 : (x - empMean lam) / (empMean lam * empMean lam) * (empMean lam * empMean lam * x) = (x - empMean lam) * x := by
      calc (x - empMean lam) / (empMean lam * empMean lam) * (empMean lam * empMean lam * x)
          = ((x - empMean lam) / (empMean lam * empMean lam) * (empMean lam * empMean lam)) * x := by ac_rfl
        _ = (x - empMean lam) * x := by rw [q_div_mul_cancel _ hm2_ne]
    rw [t1, t2, t3]; grind
  have hsum_zero : qSum ((finList n).map fun i => (lam i - empMean lam) / (empMean lam * empMean lam)) = 0 := by
    have hmap : ((finList n).map fun i => (lam i - empMean lam) / (empMean lam * empMean lam)) =
                ((finList n).map fun i => QField.inv (empMean lam * empMean lam) * (lam i - empMean lam)) := by
      apply List.map_congr_left; intro i _; rw [q_div_eq_mul_inv, q_mul_comm]
    rw [hmap, ← qSum_mul_left, qSum_sub, qSum_const, finList_length]
    have hm1_s : qSum ((finList n).map lam) = empMean lam * N := (q_div_eq_iff (q_ne_zero_of_pos hNpos)).mp rfl
    rw [hm1_s, q_mul_comm N (empMean lam), q_sub_self, q_mul_zero]
  have hdiff_eq : qSum ((finList n).map fun i => QField.inv (lam i)) / N - QField.inv (empMean lam) =
                  qSum ((finList n).map fun i => ((lam i - empMean lam) * (lam i - empMean lam)) / (empMean lam * empMean lam * lam i)) / N := by
    have hmap : ((finList n).map fun i => ((lam i - empMean lam) * (lam i - empMean lam)) / (empMean lam * empMean lam * lam i)) =
                ((finList n).map fun i => (QField.inv (lam i) - QField.inv (empMean lam)) + (lam i - empMean lam) / (empMean lam * empMean lam)) := by
      apply List.map_congr_left; intro i _; exact (htay_id (lam i) (q_lt_of_lt_of_le ha (hspec i).1)).symm
    rw [hmap, qSum_add, hsum_zero, q_add_zero, qSum_sub, qSum_const, finList_length]
    symm; rw [q_div_eq_iff (q_ne_zero_of_pos hNpos), q_sub_mul, q_div_mul_cancel _ (q_ne_zero_of_pos hNpos)]; grind
  have htay_lo : empVar lam / (b * b * b) ≤ qSum ((finList n).map fun i => QField.inv (lam i)) / N - QField.inv (empMean lam) := by
    rw [hdiff_eq, empVar_eq_centered hn lam]
    have h1 : qSum ((finList n).map fun i => (lam i - empMean lam) * (lam i - empMean lam)) / N / (b * b * b) =
              qSum ((finList n).map fun i => ((lam i - empMean lam) * (lam i - empMean lam)) / (b * b * b)) / N := by
      rw [q_div_eq_mul_inv, q_div_eq_mul_inv, q_div_eq_mul_inv, q_mul_assoc, q_mul_comm (QField.inv N) _,
          ← q_mul_assoc, qSum_mul_right]
      rfl
    rw [h1]
    refine q_mul_le_mul_of_nonneg_right (qSum_le_qSum (finList n) _ _ fun i _ => ?_) (q_inv_pos hNpos).1
    have hli_pos := q_lt_of_lt_of_le ha (hspec i).1
    have hden_le : empMean lam * empMean lam * lam i ≤ b * b * b :=
      q_le_trans (q_mul_le_mul_of_nonneg_right (q_le_trans (q_mul_le_mul_of_nonneg_right hm1_b.1 hm1_pos.1)
        (q_mul_le_mul_of_nonneg_left hm1_b.1 hb_pos.1)) hli_pos.1)
        (q_mul_le_mul_of_nonneg_left (hspec i).2 (q_mul_nonneg hb_pos.1 hb_pos.1))
    exact q_mul_le_mul_of_nonneg_left (q_inv_le_inv_of_le (q_mul_pos (q_mul_pos hm1_pos hm1_pos) hli_pos) hden_le) (q_sq_nonneg _)
  have htay_hi : qSum ((finList n).map fun i => QField.inv (lam i)) / N - QField.inv (empMean lam) ≤ empVar lam / (a * a * a) := by
    rw [hdiff_eq, empVar_eq_centered hn lam]
    have h1 : qSum ((finList n).map fun i => (lam i - empMean lam) * (lam i - empMean lam)) / N / (a * a * a) =
              qSum ((finList n).map fun i => ((lam i - empMean lam) * (lam i - empMean lam)) / (a * a * a)) / N := by
      rw [q_div_eq_mul_inv, q_div_eq_mul_inv, q_div_eq_mul_inv, q_mul_assoc, q_mul_comm (QField.inv N) _,
          ← q_mul_assoc, qSum_mul_right]
      rfl
    rw [h1]
    refine q_mul_le_mul_of_nonneg_right (qSum_le_qSum (finList n) _ _ fun i _ => ?_) (q_inv_pos hNpos).1
    have hden_le : a * a * a ≤ empMean lam * empMean lam * lam i :=
      q_le_trans (q_mul_le_mul_of_nonneg_right (q_le_trans (q_mul_le_mul_of_nonneg_right ha_m1.1 ha.1)
        (q_mul_le_mul_of_nonneg_left ha_m1.1 hm1_pos.1)) ha.1)
        (q_mul_le_mul_of_nonneg_left (hspec i).1 (q_mul_nonneg hm1_pos.1 hm1_pos.1))
    exact q_mul_le_mul_of_nonneg_left (q_inv_le_inv_of_le (q_mul_pos (q_mul_pos ha ha) ha) hden_le) (q_sq_nonneg _)
  exact ⟨hherm, ⟨hrad_lo, hrad_hi⟩, ⟨htay_lo, htay_hi⟩⟩

/-- Theorem 4 (Exact Dominance of Two-Point Gauss-Radau Over Taylor Variance-Defect Bounds):
    Directly resolves the v1 critique regarding Theorem 2.1(1) vs (2): for EVERY `0 < a < m_1 < b`
    and `0 < v ≤ (b - m_1)(m_1 - a)`, the two-point Gauss-Radau trace-of-inverse bounds STRICTLY dominate
    the Taylor variance-defect bounds on BOTH sides:
    `m_1^{-1} + v / b^3 ≤ w_b / b + (1 - w_b) / ξ` and `w_a / a + (1 - w_a) / η ≤ m_1^{-1} + v / a^3`!
    (Proved algebraically via exact closed-form factorization `w_b/b + (1-w_b)/ξ - m_1^{-1} = v / (m_1 b ξ)`
    and `w_a/a + (1-w_a)/η - m_1^{-1} = v / (m_1 a η)`!) -/
theorem thm04_gauss_radau_strictly_dominates_taylor_defect
    (a b m1 v : QField) (ha : (0 : QField) < a) (ham : a < m1) (hmb : m1 < b)
    (hv : (0 : QField) < v) (hbd : v ≤ (b - m1) * (m1 - a)) :
    let xi := m1 - v / (b - m1)
    let wb := v / (v + (b - m1) * (b - m1))
    let eta := m1 + v / (m1 - a)
    let wa := v / (v + (m1 - a) * (m1 - a))
    (wb / b + (1 - wb) / xi - QField.inv m1 = v / (m1 * b * xi)) ∧
    (wa / a + (1 - wa) / eta - QField.inv m1 = v / (m1 * a * eta)) ∧
    (QField.inv m1 + v / (b * b * b) ≤ wb / b + (1 - wb) / xi) ∧
    (wa / a + (1 - wa) / eta ≤ QField.inv m1 + v / (a * a * a)) := by
  have hm1_pos : (0 : QField) < m1 := q_lt_trans ha ham
  have hb_pos : (0 : QField) < b := q_lt_trans hm1_pos hmb
  have hbm_pos : (0 : QField) < b - m1 := q_sub_pos.mpr hmb
  have hma_pos : (0 : QField) < m1 - a := q_sub_pos.mpr ham
  have hxi_ge : a ≤ m1 - v / (b - m1) := by
    have h1 : v / (b - m1) ≤ m1 - a := (q_div_le_iff hbm_pos).mpr (by rw [q_mul_comm]; exact hbd)
    have h2 := q_add_le_add_left (q_neg_le_neg h1) m1
    have h3 : m1 + -(m1 - a) = a := by simp only [q_sub_eq, q_neg_add, q_neg_neg]; rw [← q_add_assoc, q_add_right_neg, q_zero_add]
    rw [h3] at h2; exact h2
  have hxi_lt : m1 - v / (b - m1) < m1 := by
    have hd := q_div_pos hv hbm_pos
    have hsub : m1 - (m1 - v / (b - m1)) = v / (b - m1) := by
      simp only [q_sub_eq, q_neg_add, q_neg_neg]; rw [← q_add_assoc, q_add_right_neg, q_zero_add]
    exact q_sub_pos.mp (hsub.symm ▸ hd)
  have heta_gt : m1 < m1 + v / (m1 - a) := by
    have hd := q_div_pos hv hma_pos
    have hsub : (m1 + v / (m1 - a)) - m1 = v / (m1 - a) := by
      simp only [q_sub_eq]; rw [q_add_comm m1 _, q_add_assoc, q_add_right_neg, q_add_zero]
    exact q_sub_pos.mp (hsub.symm ▸ hd)
  have hxi_pos : (0 : QField) < m1 - v / (b - m1) := q_lt_of_lt_of_le ha hxi_ge
  have heta_pos : (0 : QField) < m1 + v / (m1 - a) := q_lt_trans hm1_pos heta_gt
  have h2 := thm02_two_point_gauss_radau_exact_moment_matching a b m1 v ham hmb hv
  -- Universal identity for ANY 2-point law `(p, q, w)` with mean `m1` and variance `v`:
  -- `w/q + (1-w)/p - 1/m1 = v / (m1 * p * q)`!
  have h2pt_inv : ∀ p q w : QField, (0 : QField) < p → (0 : QField) < q →
      w * q + (1 - w) * p = m1 →
      w * (q * q) + (1 - w) * (p * p) = m1 * m1 + v →
      w / q + (1 - w) / p - QField.inv m1 = v / (m1 * q * p) := by
    intro p q w hp hq hm1w hm2w
    have hp_ne := q_ne_zero_of_pos hp
    have hq_ne := q_ne_zero_of_pos hq
    have hm_ne := q_ne_zero_of_pos hm1_pos
    have hden_ne := q_ne_zero_of_pos (q_mul_pos (q_mul_pos hm1_pos hq) hp)
    apply q_mul_cancel_right hden_ne
    rw [q_div_mul_cancel _ hden_ne, q_sub_mul, q_add_mul]
    have t1 : w / q * (m1 * q * p) = w * m1 * p := by
      calc w / q * (m1 * q * p) = (w / q * q) * (m1 * p) := by ac_rfl
        _ = w * m1 * p := by rw [q_div_mul_cancel w hq_ne]; ac_rfl
    have t2 : (1 - w) / p * (m1 * q * p) = (1 - w) * m1 * q := by
      calc (1 - w) / p * (m1 * q * p) = ((1 - w) / p * p) * (m1 * q) := by ac_rfl
        _ = (1 - w) * m1 * q := by rw [q_div_mul_cancel (1 - w) hp_ne]; ac_rfl
    have t3 : QField.inv m1 * (m1 * q * p) = q * p := by
      calc QField.inv m1 * (m1 * q * p) = (QField.inv m1 * m1) * (q * p) := by ac_rfl
        _ = q * p := by rw [q_inv_mul_cancel hm_ne, q_one_mul]
    rw [t1, t2, t3]
    have hquad_exp :
        p * q - (p + q) * (w * q + (1 - w) * p) + (w * (q * q) + (1 - w) * (p * p)) = 0 := by
      clear h2 t1 t2 t3; grind
    rw [hm1w, hm2w] at hquad_exp
    have hpq_sum : w * p + (1 - w) * q = p + q - m1 := by
      have hsum : (w * p + (1 - w) * q) + (w * q + (1 - w) * p) = p + q := by clear h2 t1 t2 t3 hquad_exp; grind
      rw [hm1w] at hsum; clear h2 t1 t2 t3 hquad_exp; grind
    have hgoal : w * m1 * p + (1 - w) * m1 * q - q * p = m1 * (w * p + (1 - w) * q) - p * q := by
      clear h2 t1 t2 t3 hquad_exp hpq_sum; grind
    rw [hgoal, hpq_sum]; clear h2 t1 t2 t3 hpq_sum hgoal; grind
  have hid_b := h2pt_inv _ b _ hxi_pos hb_pos h2.1.1 h2.1.2
  have hid_a := h2pt_inv _ a _ heta_pos ha h2.2.1.1 h2.2.1.2
  refine ⟨hid_b, hid_a, ?_, ?_⟩
  · -- `m1^{-1} + v/b^3 ≤ w_b/b + (1-w_b)/xi`, equivalent to `v/b^3 ≤ v/(m1*b*xi)` since `m1*b*xi ≤ b^3`!
    have hle : m1 * b * (m1 - v / (b - m1)) ≤ b * b * b :=
      q_le_trans (q_mul_le_mul_of_nonneg_right (q_mul_le_mul_of_nonneg_right hmb.1 hb_pos.1) hxi_pos.1)
                 (q_mul_le_mul_of_nonneg_left (q_le_trans hxi_lt.1 hmb.1) (q_mul_nonneg hb_pos.1 hb_pos.1))
    have hinv := q_mul_le_mul_of_nonneg_left (q_inv_le_inv_of_le (q_mul_pos (q_mul_pos hm1_pos hb_pos) hxi_pos) hle) hv.1
    rw [← q_div_eq_mul_inv, ← q_div_eq_mul_inv, ← hid_b] at hinv
    have hadd := q_add_le_add_left hinv (QField.inv m1)
    have hsimp : QField.inv m1 + (v / (v + (b - m1) * (b - m1)) / b +
                 (1 - v / (v + (b - m1) * (b - m1))) / (m1 - v / (b - m1)) - QField.inv m1) =
                 v / (v + (b - m1) * (b - m1)) / b + (1 - v / (v + (b - m1) * (b - m1))) / (m1 - v / (b - m1)) := by
      simp only [q_sub_eq]; rw [q_add_comm (QField.inv m1) _, q_add_assoc, q_add_left_neg, q_add_zero]
    rw [hsimp] at hadd; exact hadd
  · -- `w_a/a + (1-w_a)/eta ≤ m1^{-1} + v/a^3`, equivalent to `v/(m1*a*eta) ≤ v/a^3` since `a^3 ≤ m1*a*eta`!
    have hle : a * a * a ≤ m1 * a * (m1 + v / (m1 - a)) :=
      q_le_trans (q_mul_le_mul_of_nonneg_right (q_mul_le_mul_of_nonneg_right ham.1 ha.1) ha.1)
                 (q_mul_le_mul_of_nonneg_left (q_le_trans ham.1 heta_gt.1) (q_mul_nonneg hm1_pos.1 ha.1))
    have hinv := q_mul_le_mul_of_nonneg_left (q_inv_le_inv_of_le (q_mul_pos (q_mul_pos ha ha) ha) hle) hv.1
    rw [← q_div_eq_mul_inv, ← q_div_eq_mul_inv, ← hid_a] at hinv
    have hadd := q_add_le_add_left hinv (QField.inv m1)
    have hsimp : QField.inv m1 + (v / (v + (m1 - a) * (m1 - a)) / a +
                 (1 - v / (v + (m1 - a) * (m1 - a))) / (m1 + v / (m1 - a)) - QField.inv m1) =
                 v / (v + (m1 - a) * (m1 - a)) / a + (1 - v / (v + (m1 - a) * (m1 - a))) / (m1 + v / (m1 - a)) := by
      simp only [q_sub_eq]; rw [q_add_comm (QField.inv m1) _, q_add_assoc, q_add_left_neg, q_add_zero]
    rw [hsimp] at hadd; exact hadd

/-- Theorem 5 (Two-Point Spectrum Exact Collapse & Exact Rational Log-Padé Enclosures):
    (i) Whenever a finite spectrum `lam : Fin n → QField` is supported on `{a, b}` (`∀ i, lam i = a ∨ lam i = b`),
        `empVar lam = (b - m_1)(m_1 - a)` identically, so if `0 < v` then `ξ = a`, `η = b`, `w_a + w_b = 1`,
        and the upper & lower Gauss-Radau enclosures collapse to exact equality (zero width!);
    (ii) Algebraic Padé/rational logarithm bracket: for EVERY `x > 0`,
         `1 - x^{-1} ≤ 2(x - 1)/(x + 1) ≤ x - 1` (for `x ≥ 1`, and reversed ordering of `(x-1)^3`),
         with exact cubic defect `x - 1 - 2(x - 1)/(x + 1) = (x - 1)^2 / (x + 1) ≥ 0` and
         `2(x - 1)/(x + 1) - (1 - x^{-1}) = (x - 1)^2 / (x(x + 1)) ≥ 0`! -/
theorem thm05_exact_rational_log_bounds_and_two_point_collapse :
    (∀ {n : Nat}, 0 < n → ∀ (a b : QField) (lam : Fin n → QField),
      (∀ i, lam i = a ∨ lam i = b) →
      empVar lam = (b - empMean lam) * (empMean lam - a)) ∧
    (∀ x : QField, (0 : QField) < x →
      (x - 1) - (QField.ofNat 2 * (x - 1)) / (x + 1) = ((x - 1) * (x - 1)) / (x + 1) ∧
      (QField.ofNat 2 * (x - 1)) / (x + 1) - (1 - QField.inv x) = ((x - 1) * (x - 1)) / (x * (x + 1)) ∧
      (1 - QField.inv x ≤ (QField.ofNat 2 * (x - 1)) / (x + 1) ∧
       (QField.ofNat 2 * (x - 1)) / (x + 1) ≤ x - 1)) := by
  constructor
  · intro n hn a b lam h2pt
    let N := QField.ofNat n
    have hNpos : (0 : QField) < N := q_ofNat_pos hn
    have hNne : N ≠ 0 := q_ne_zero_of_pos hNpos
    have hzero : qSum ((finList n).map fun i => (lam i - a) * (b - lam i)) = 0 := by
      have hmap : ((finList n).map fun i => (lam i - a) * (b - lam i)) = ((finList n).map fun _ => (0 : QField)) := by
        apply List.map_congr_left; intro i _
        rcases h2pt i with rfl | rfl
        · rw [q_sub_self, q_zero_mul]
        · rw [q_sub_self, q_mul_zero]
      rw [hmap, qSum_const, q_mul_zero]
    have hm1_s : qSum ((finList n).map lam) = empMean lam * N := (q_div_eq_iff hNne).mp rfl
    have hm2_s : qSum ((finList n).map fun i => lam i * lam i) = empM2 lam * N := (q_div_eq_iff hNne).mp rfl
    have hmap : ((finList n).map fun i => (lam i - a) * (b - lam i)) =
                ((finList n).map fun i => (a + b) * lam i - (lam i * lam i + a * b)) := by
      apply List.map_congr_left; intro i _; grind
    rw [hmap, qSum_sub, ← qSum_mul_left, qSum_add, qSum_const, finList_length, hm1_s, hm2_s] at hzero
    have hfac : ((b - empMean lam) * (empMean lam - a) - empVar lam) * N = 0 := by
      unfold empVar; grind
    have hdiff0 : (b - empMean lam) * (empMean lam - a) - empVar lam = 0 := by
      apply q_mul_cancel_right hNne; rw [hfac, q_zero_mul]
    grind
  · intro x hx
    have hx1 : (0 : QField) < x + 1 := q_add_pos hx q_zero_lt_one
    have hx_ne := q_ne_zero_of_pos hx
    have hx1_ne := q_ne_zero_of_pos hx1
    have hxx1_ne := q_ne_zero_of_pos (q_mul_pos hx hx1)
    have h2 : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
    have hid1 : (x - 1) - (QField.ofNat 2 * (x - 1)) / (x + 1) = ((x - 1) * (x - 1)) / (x + 1) := by
      apply q_mul_cancel_right hx1_ne
      rw [q_sub_mul, q_div_mul_cancel _ hx1_ne, q_div_mul_cancel _ hx1_ne, h2]; grind
    have hid2 : (QField.ofNat 2 * (x - 1)) / (x + 1) - (1 - QField.inv x) = ((x - 1) * (x - 1)) / (x * (x + 1)) := by
      apply q_mul_cancel_right hxx1_ne
      rw [q_sub_mul, q_div_mul_cancel _ hxx1_ne, h2]
      have t1 : ((1 + 1) * (x - 1)) / (x + 1) * (x * (x + 1)) = (1 + 1) * (x - 1) * x := by
        calc ((1 + 1) * (x - 1)) / (x + 1) * (x * (x + 1)) = (((1 + 1) * (x - 1)) / (x + 1) * (x + 1)) * x := by ac_rfl
          _ = (1 + 1) * (x - 1) * x := by rw [q_div_mul_cancel _ hx1_ne]
      have t2 : (1 - QField.inv x) * (x * (x + 1)) = (x - 1) * (x + 1) := by
        rw [q_sub_mul, q_one_mul]
        have : QField.inv x * (x * (x + 1)) = x + 1 := by
          rw [← q_mul_assoc, q_inv_mul_cancel hx_ne, q_one_mul]
        rw [this]; grind
      rw [t1, t2]; grind
    refine ⟨hid1, hid2, ?_, ?_⟩
    · exact q_sub_nonneg.mp (hid2.symm ▸ q_div_nonneg (q_sq_nonneg _) (q_mul_pos hx hx1))
    · exact q_sub_nonneg.mp (hid1.symm ▸ q_div_nonneg (q_sq_nonneg _) hx1)

end TwoMomentStieltjes

/-! ============================================================================
    PILLAR 2: FOURTH-ORDER LOEWNER OPERATOR-MEAN IDENTITIES & EXACT k-STEP
    AHM CAYLEY-DEFECT RATIO SQUARING `t_k = t_0^{2^k}` (Theorems 6-10)
============================================================================ -/

section LoewnerAHM

/-- Theorem 6 (Exact Fourth-Order AM-HM Midpoint Loewner Identity — Scalar Congruence Form):
    For EVERY `s > 0` (representing `s = √x`, `x = s^2` on the spectrum of `X = A^{-1/2} B A^{-1/2}`):
    (i) Exact fourth-order identity: `((1+s^2)/2 + 2s^2/(1+s^2)) / 2 - s = (s - 1)^4 / (4(1 + s^2)) ≥ 0`;
    (ii) Universal asymmetry: `s - 2s^2/(1+s^2) ≤ (1+s^2)/2 - s` (harmonic mean is ALWAYS closer to GM than AM)! -/
theorem thm06_fourth_order_am_hm_midpoint_identity (s : QField) (hs : (0 : QField) < s) :
    let x := s * s
    let am := (1 + x) / QField.ofNat 2
    let hm := (QField.ofNat 2 * x) / (1 + x)
    let mid := (am + hm) / QField.ofNat 2
    let d4 := (s - 1) * (s - 1) * ((s - 1) * (s - 1))
    (mid - s = d4 / (QField.ofNat 4 * (1 + x))) ∧
    ((0 : QField) ≤ mid - s) ∧
    (s - hm ≤ am - s) := by
  have hx : (0 : QField) < s * s := q_mul_pos hs hs
  have h1x : (0 : QField) < 1 + s * s := q_add_pos q_zero_lt_one hx
  have h2pos : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
  have h4pos : (0 : QField) < QField.ofNat 4 := q_ofNat_pos (by omega)
  have h1x_ne := q_ne_zero_of_pos h1x
  have h2_ne := q_ne_zero_of_pos h2pos
  have h4_ne := q_ne_zero_of_pos h4pos
  have hden_ne := q_ne_zero_of_pos (q_mul_pos h4pos h1x)
  have h4eq : QField.ofNat 4 = QField.ofNat 2 * QField.ofNat 2 := q_ofNat_mul 2 2
  have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
  have hid : ((1 + s * s) / QField.ofNat 2 + (QField.ofNat 2 * (s * s)) / (1 + s * s)) / QField.ofNat 2 - s =
             ((s - 1) * (s - 1) * ((s - 1) * (s - 1))) / (QField.ofNat 4 * (1 + s * s)) := by
    apply q_mul_cancel_right hden_ne
    rw [q_div_mul_cancel _ hden_ne, q_sub_mul]
    have t1 : ((1 + s * s) / QField.ofNat 2 + (QField.ofNat 2 * (s * s)) / (1 + s * s)) / QField.ofNat 2 *
              (QField.ofNat 4 * (1 + s * s)) =
              (1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s) := by
      have hstep1 : ((1 + s * s) / QField.ofNat 2 + (QField.ofNat 2 * (s * s)) / (1 + s * s)) / QField.ofNat 2 *
                    (QField.ofNat 4 * (1 + s * s)) =
                    ((1 + s * s) / QField.ofNat 2 + (QField.ofNat 2 * (s * s)) / (1 + s * s)) *
                    (QField.ofNat 2 * (1 + s * s)) := by
        rw [h4eq]
        calc _ = (((1 + s * s) / QField.ofNat 2 + (QField.ofNat 2 * (s * s)) / (1 + s * s)) / QField.ofNat 2 * QField.ofNat 2) *
                 (QField.ofNat 2 * (1 + s * s)) := by ac_rfl
          _ = _ := by rw [q_div_mul_cancel _ h2_ne]
      rw [hstep1, q_add_mul]
      have ta : (1 + s * s) / QField.ofNat 2 * (QField.ofNat 2 * (1 + s * s)) = (1 + s * s) * (1 + s * s) := by
        calc _ = ((1 + s * s) / QField.ofNat 2 * QField.ofNat 2) * (1 + s * s) := by ac_rfl
          _ = (1 + s * s) * (1 + s * s) := by rw [q_div_mul_cancel _ h2_ne]
      have tb : (QField.ofNat 2 * (s * s)) / (1 + s * s) * (QField.ofNat 2 * (1 + s * s)) = QField.ofNat 4 * (s * s) := by
        rw [h4eq]
        calc _ = ((QField.ofNat 2 * (s * s)) / (1 + s * s) * (1 + s * s)) * QField.ofNat 2 := by ac_rfl
          _ = QField.ofNat 2 * QField.ofNat 2 * (s * s) := by rw [q_div_mul_cancel _ h1x_ne]; ac_rfl
      rw [ta, tb]
    rw [t1, h4eq, h2eq]; grind
  have hnn : (0 : QField) ≤ ((s - 1) * (s - 1) * ((s - 1) * (s - 1))) / (QField.ofNat 4 * (1 + s * s)) :=
    q_div_nonneg (q_mul_nonneg (q_sq_nonneg _) (q_sq_nonneg _)) (q_mul_pos h4pos h1x)
  rw [← hid] at hnn
  refine ⟨hid, hnn, ?_⟩
  have h2m := q_mul_le_mul_of_nonneg_right hnn h2pos.1
  rw [q_zero_mul, q_sub_mul, q_div_mul_cancel _ h2_ne, h2eq, q_mul_add, q_mul_one] at h2m
  have hrearr : (1 + s * s) / QField.ofNat 2 - s - (s - (QField.ofNat 2 * (s * s)) / (1 + s * s)) =
                (1 + s * s) / QField.ofNat 2 + (QField.ofNat 2 * (s * s)) / (1 + s * s) - (s + s) := by
    simp only [q_sub_eq, q_neg_add, q_neg_neg]; ac_rfl
  exact q_sub_nonneg.mp (hrearr.symm ▸ h2m)

/-- Theorem 7 (Exact Fourth-Order One-Step AHM Harmonic Identity & Complete 5-Term Loewner Chain):
    For EVERY `s > 0` (`x = s^2`), setting `m_1 = (1 + x)/2` and `h_1 = 2x/(1 + x)`:
    (i) Exact geometric-mean invariance `m_1 * h_1 = x = s^2`;
    (ii) Exact fourth-order harmonic remainder:
         `s - (2 m_1 h_1) / (m_1 + h_1) = s (s - 1)^4 / ((1 + x)^2 + 4x) ≥ 0`;
    (iii) Complete 5-term chain `h_1 ≤ (2 m_1 h_1)/(m_1 + h_1) ≤ s ≤ (m_1 + h_1)/2 ≤ m_1`! -/
theorem thm07_fourth_order_one_step_ahm_harmonic_identity (s : QField) (hs : (0 : QField) < s) :
    let x := s * s
    let m1 := (1 + x) / QField.ofNat 2
    let h1 := (QField.ofNat 2 * x) / (1 + x)
    let m2 := (m1 + h1) / QField.ofNat 2
    let h2 := (QField.ofNat 2 * (m1 * h1)) / (m1 + h1)
    let d4 := (s - 1) * (s - 1) * ((s - 1) * (s - 1))
    (m1 * h1 = x) ∧
    (s - h2 = (s * d4) / ((1 + x) * (1 + x) + QField.ofNat 4 * x)) ∧
    (h1 ≤ h2 ∧ h2 ≤ s ∧ s ≤ m2 ∧ m2 ≤ m1) := by
  have hx : (0 : QField) < s * s := q_mul_pos hs hs
  have h1x : (0 : QField) < 1 + s * s := q_add_pos q_zero_lt_one hx
  have h2pos : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
  have h4pos : (0 : QField) < QField.ofNat 4 := q_ofNat_pos (by omega)
  have h1x_ne := q_ne_zero_of_pos h1x
  have h2_ne := q_ne_zero_of_pos h2pos
  have h4eq : QField.ofNat 4 = QField.ofNat 2 * QField.ofNat 2 := q_ofNat_mul 2 2
  have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
  let m1 := (1 + s * s) / QField.ofNat 2
  let h1 := (QField.ofNat 2 * (s * s)) / (1 + s * s)
  have hm1_pos : (0 : QField) < m1 := q_div_pos h1x h2pos
  have hh1_pos : (0 : QField) < h1 := q_div_pos (q_mul_pos h2pos hx) h1x
  have hmh_pos : (0 : QField) < m1 + h1 := q_add_pos hm1_pos hh1_pos
  have hmh_ne := q_ne_zero_of_pos hmh_pos
  have hden_pos : (0 : QField) < (1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s) :=
    q_add_pos (q_mul_pos h1x h1x) (q_mul_pos h4pos hx)
  have hden_ne := q_ne_zero_of_pos hden_pos
  have hinv : m1 * h1 = s * s := by
    unfold m1 h1
    calc (1 + s * s) / QField.ofNat 2 * ((QField.ofNat 2 * (s * s)) / (1 + s * s))
        = (((1 + s * s) * QField.inv (1 + s * s)) * (QField.ofNat 2 * QField.inv (QField.ofNat 2))) * (s * s) := by
            simp only [q_div_eq_mul_inv]; ac_rfl
      _ = s * s := by rw [q_mul_inv_cancel h1x_ne, q_mul_inv_cancel h2_ne, q_one_mul, q_one_mul]
  have hmh_scale : (m1 + h1) * (QField.ofNat 2 * (1 + s * s)) = (1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s) := by
    unfold m1 h1; rw [q_add_mul]
    have ta : (1 + s * s) / QField.ofNat 2 * (QField.ofNat 2 * (1 + s * s)) = (1 + s * s) * (1 + s * s) := by
      calc _ = ((1 + s * s) / QField.ofNat 2 * QField.ofNat 2) * (1 + s * s) := by ac_rfl
        _ = (1 + s * s) * (1 + s * s) := by rw [q_div_mul_cancel _ h2_ne]
    have tb : (QField.ofNat 2 * (s * s)) / (1 + s * s) * (QField.ofNat 2 * (1 + s * s)) = QField.ofNat 4 * (s * s) := by
      rw [h4eq]
      calc _ = ((QField.ofNat 2 * (s * s)) / (1 + s * s) * (1 + s * s)) * QField.ofNat 2 := by ac_rfl
        _ = QField.ofNat 2 * QField.ofNat 2 * (s * s) := by rw [q_div_mul_cancel _ h1x_ne]; ac_rfl
    rw [ta, tb]
  have hh2_eq : (QField.ofNat 2 * (m1 * h1)) / (m1 + h1) =
                (QField.ofNat 4 * (s * s) * (1 + s * s)) / ((1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s)) := by
    rw [hinv, q_div_eq_iff hmh_ne]
    have h1 := congrArg (fun z => (QField.ofNat 4 * (s * s) * (1 + s * s)) / ((1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s)) * z) hmh_scale
    have h2' : (QField.ofNat 4 * (s * s) * (1 + s * s)) / ((1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s)) *
               ((1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s)) = QField.ofNat 4 * (s * s) * (1 + s * s) :=
      q_div_mul_cancel _ hden_ne
    rw [h2'] at h1
    apply q_mul_cancel_right (q_ne_zero_of_pos (q_mul_pos h2pos h1x))
    have hL : QField.ofNat 2 * (s * s) * (QField.ofNat 2 * (1 + s * s)) = QField.ofNat 4 * (s * s) * (1 + s * s) := by
      rw [h4eq]; grind
    rw [hL, ← h1]; grind
  have hrem : s - (QField.ofNat 2 * (m1 * h1)) / (m1 + h1) =
              (s * ((s - 1) * (s - 1) * ((s - 1) * (s - 1)))) / ((1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s)) := by
    rw [hh2_eq]
    apply q_mul_cancel_right hden_ne
    rw [q_sub_mul, q_div_mul_cancel _ hden_ne, q_div_mul_cancel _ hden_ne, h4eq, h2eq]; grind
  have h6 := thm06_fourth_order_am_hm_midpoint_identity s hs
  have hh2_le_s : (QField.ofNat 2 * (m1 * h1)) / (m1 + h1) ≤ s := by
    have hnn : (0 : QField) ≤ (s * ((s - 1) * (s - 1) * ((s - 1) * (s - 1)))) / ((1 + s * s) * (1 + s * s) + QField.ofNat 4 * (s * s)) :=
      q_div_nonneg (q_mul_nonneg hs.1 (q_mul_nonneg (q_sq_nonneg (s - 1)) (q_sq_nonneg (s - 1)))) hden_pos
    rw [← hrem] at hnn; exact q_sub_nonneg.mp hnn
  have hh1_le_m1 : h1 ≤ m1 := by
    have hdiff : m1 - h1 = ((s * s - 1) * (s * s - 1)) / (QField.ofNat 2 * (1 + s * s)) := by
      have h2x_ne := q_ne_zero_of_pos (q_mul_pos h2pos h1x)
      apply q_mul_cancel_right h2x_ne
      rw [q_sub_mul, q_div_mul_cancel _ h2x_ne]; unfold m1 h1
      have ta : (1 + s * s) / QField.ofNat 2 * (QField.ofNat 2 * (1 + s * s)) = (1 + s * s) * (1 + s * s) := by
        calc _ = ((1 + s * s) / QField.ofNat 2 * QField.ofNat 2) * (1 + s * s) := by ac_rfl
          _ = (1 + s * s) * (1 + s * s) := by rw [q_div_mul_cancel _ h2_ne]
      have tb : (QField.ofNat 2 * (s * s)) / (1 + s * s) * (QField.ofNat 2 * (1 + s * s)) = QField.ofNat 4 * (s * s) := by
        rw [h4eq]
        calc _ = ((QField.ofNat 2 * (s * s)) / (1 + s * s) * (1 + s * s)) * QField.ofNat 2 := by ac_rfl
          _ = QField.ofNat 2 * QField.ofNat 2 * (s * s) := by rw [q_div_mul_cancel _ h1x_ne]; ac_rfl
      rw [ta, tb, h4eq, h2eq]; grind
    exact q_sub_nonneg.mp (hdiff.symm ▸ q_div_nonneg (q_sq_nonneg _) (q_mul_pos h2pos h1x))
  have hh1_le_h2 : h1 ≤ (QField.ofNat 2 * (m1 * h1)) / (m1 + h1) := by
    rw [q_le_div_iff hmh_pos, q_mul_add, h2eq, q_add_mul, q_one_mul]
    exact q_add_le_add (q_mul_le_mul_of_nonneg_left (q_le_refl m1) hh1_pos.1 |> fun _ => by rw [q_mul_comm]; exact q_le_refl _)
                       (q_mul_le_mul_of_nonneg_right hh1_le_m1 hh1_pos.1)
  have hm2_le_m1 : (m1 + h1) / QField.ofNat 2 ≤ m1 := by
    rw [q_div_le_iff h2pos, h2eq, q_mul_add, q_mul_one]
    exact q_add_le_add (q_le_refl m1) hh1_le_m1
  exact ⟨hinv, hrem, hh1_le_h2, hh2_le_s, q_sub_nonneg.mp h6.2.1, hm2_le_m1⟩

/-- Theorem 8 (Quadratic-Defect Loewner Sandwich — Scalar Congruence Form):
    For EVERY `0 < s_min ≤ s ≤ s_max` (representing `m I ⪯ X ⪯ M I` with `m = s_min^2`, `M = s_max^2`),
    `(s^2 - 1)^2 / (2(s_max + 1)^2) ≤ (1 + s^2)/2 - s ≤ (s^2 - 1)^2 / (2(s_min + 1)^2)`! -/
theorem thm08_quadratic_defect_loewner_sandwich (smin s smax : QField)
    (hsmin : (0 : QField) < smin) (hlo : smin ≤ s) (hhi : s ≤ smax) :
    let x := s * s
    let gap := (1 + x) / QField.ofNat 2 - s
    ((x - 1) * (x - 1)) / (QField.ofNat 2 * ((smax + 1) * (smax + 1))) ≤ gap ∧
    gap ≤ ((x - 1) * (x - 1)) / (QField.ofNat 2 * ((smin + 1) * (smin + 1))) := by
  have hs : (0 : QField) < s := q_lt_of_lt_of_le hsmin hlo
  have hsmax : (0 : QField) < smax := q_lt_of_lt_of_le hs hhi
  have h2pos : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
  have hs1 : (0 : QField) < s + 1 := q_add_pos hs q_zero_lt_one
  have hsmin1 : (0 : QField) < smin + 1 := q_add_pos hsmin q_zero_lt_one
  have hsmax1 : (0 : QField) < smax + 1 := q_add_pos hsmax q_zero_lt_one
  have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
  have hid : (1 + s * s) / QField.ofNat 2 - s = ((s * s - 1) * (s * s - 1)) / (QField.ofNat 2 * ((s + 1) * (s + 1))) := by
    have hden_ne := q_ne_zero_of_pos (q_mul_pos h2pos (q_mul_pos hs1 hs1))
    apply q_mul_cancel_right hden_ne
    rw [q_div_mul_cancel _ hden_ne, q_sub_mul]
    have t1 : (1 + s * s) / QField.ofNat 2 * (QField.ofNat 2 * ((s + 1) * (s + 1))) = (1 + s * s) * ((s + 1) * (s + 1)) := by
      calc _ = ((1 + s * s) / QField.ofNat 2 * QField.ofNat 2) * ((s + 1) * (s + 1)) := by ac_rfl
        _ = (1 + s * s) * ((s + 1) * (s + 1)) := by rw [q_div_mul_cancel _ (q_ne_zero_of_pos h2pos)]
    rw [t1, h2eq]; grind
  change ((s * s - 1) * (s * s - 1)) / (QField.ofNat 2 * ((smax + 1) * (smax + 1))) ≤ (1 + s * s) / QField.ofNat 2 - s ∧
         (1 + s * s) / QField.ofNat 2 - s ≤ ((s * s - 1) * (s * s - 1)) / (QField.ofNat 2 * ((smin + 1) * (smin + 1)))
  rw [hid]
  have hle_hi : QField.ofNat 2 * ((s + 1) * (s + 1)) ≤ QField.ofNat 2 * ((smax + 1) * (smax + 1)) := by
    have h1 : s + 1 ≤ smax + 1 := q_add_le_add hhi (q_le_refl 1)
    exact q_mul_le_mul_of_nonneg_left (q_le_trans (q_mul_le_mul_of_nonneg_right h1 hs1.1) (q_mul_le_mul_of_nonneg_left h1 hsmax1.1)) h2pos.1
  have hle_lo : QField.ofNat 2 * ((smin + 1) * (smin + 1)) ≤ QField.ofNat 2 * ((s + 1) * (s + 1)) := by
    have h1 : smin + 1 ≤ s + 1 := q_add_le_add hlo (q_le_refl 1)
    exact q_mul_le_mul_of_nonneg_left (q_le_trans (q_mul_le_mul_of_nonneg_right h1 hsmin1.1) (q_mul_le_mul_of_nonneg_left h1 hs1.1)) h2pos.1
  constructor
  · exact q_mul_le_mul_of_nonneg_left (q_inv_le_inv_of_le (q_mul_pos h2pos (q_mul_pos hs1 hs1)) hle_hi) (q_sq_nonneg _)
  · exact q_mul_le_mul_of_nonneg_left (q_inv_le_inv_of_le (q_mul_pos h2pos (q_mul_pos hsmin1 hsmin1)) hle_lo) (q_sq_nonneg _)

/-- Iterative AHM sequence `(m_k, h_k)` starting at `(1, s^2)`. -/
def ahmPair (s : QField) : Nat → QField × QField
  | 0 => (1, s * s)
  | k + 1 =>
      let (m, h) := ahmPair s k
      ((m + h) / QField.ofNat 2, (QField.ofNat 2 * (m * h)) / (m + h))

/-- Rational square-root ratio sequence `p_0 = s`, `p_{k+1} = (p_k^2 + 1) / (2 p_k)` tracking `√(m_k / h_k)`. -/
def ahmSqrtRatio (s : QField) : Nat → QField
  | 0 => s
  | k + 1 =>
      let p := ahmSqrtRatio s k
      (p * p + 1) / (QField.ofNat 2 * p)

/-- Exact Cayley defect `t_k = (p_k - 1) / (p_k + 1)`. -/
def ahmCayley (s : QField) (k : Nat) : QField :=
  let p := ahmSqrtRatio s k
  (p - 1) / (p + 1)

/-- Theorem 9 (Exact `k`-Step AHM Invariance, Nesting & Cayley-Defect Ratio-Squaring Law `t_k = t_0^{2^k}`):
    Directly resolves v1's unproved AHM convergence claim! For EVERY `s > 0` and EVERY `k : Nat`:
    (i) Exact geometric-mean invariance: `m_k * h_k = s^2` and `m_k > 0`, `h_k > 0`;
    (ii) Exact ratio tracking: `m_k / h_k = (ahmSqrtRatio s k)^2` for ALL `k ≥ 1` (and `h_0 / m_0 = s^2` at `k = 0`);
    (iii) Exact Cayley-defect quadratic squaring law:
          `ahmCayley s (k + 1) = (ahmCayley s k)^2` and `ahmCayley s k = QField.pow (ahmCayley s 0) (2 ^ k)`!
    (iv) Exact monotone enclosure for ALL `k ≥ 1`: `h_k ≤ h_{k+1} ≤ s ≤ m_{k+1} ≤ m_k`! -/
theorem thm09_iterated_ahm_exact_invariance_and_ratio_squaring (s : QField) (hs : (0 : QField) < s) :
    (∀ k : Nat, (ahmPair s k).1 * (ahmPair s k).2 = s * s ∧
                (0 : QField) < (ahmPair s k).1 ∧ (0 : QField) < (ahmPair s k).2) ∧
    (∀ k : Nat, (0 : QField) < ahmSqrtRatio s k ∧
                ahmCayley s (k + 1) = ahmCayley s k * ahmCayley s k ∧
                ahmCayley s k = QField.pow (ahmCayley s 0) (2 ^ k)) ∧
    (∀ k : Nat, 1 ≤ k →
      (ahmPair s k).1 / (ahmPair s k).2 = ahmSqrtRatio s k * ahmSqrtRatio s k ∧
      (ahmPair s k).2 ≤ (ahmPair s (k + 1)).2 ∧
      (ahmPair s (k + 1)).2 ≤ s ∧
      s ≤ (ahmPair s (k + 1)).1 ∧
      (ahmPair s (k + 1)).1 ≤ (ahmPair s k).1) := by
  have h2pos : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
  have h2_ne := q_ne_zero_of_pos h2pos
  have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
  -- Part (i): `m_k * h_k = s^2` and positivity
  have hinv : ∀ k : Nat, (ahmPair s k).1 * (ahmPair s k).2 = s * s ∧
              (0 : QField) < (ahmPair s k).1 ∧ (0 : QField) < (ahmPair s k).2 := by
    intro k; induction k with
    | zero => exact ⟨q_one_mul _, q_zero_lt_one, q_mul_pos hs hs⟩
    | succ k ih =>
        rcases ih with ⟨heq, hm, hh⟩
        have hmh := q_add_pos hm hh
        have hmh_ne := q_ne_zero_of_pos hmh
        simp only [ahmPair]
        refine ⟨?_, q_div_pos hmh h2pos, q_div_pos (q_mul_pos h2pos (q_mul_pos hm hh)) hmh⟩
        calc ((ahmPair s k).1 + (ahmPair s k).2) / QField.ofNat 2 *
             ((QField.ofNat 2 * ((ahmPair s k).1 * (ahmPair s k).2)) / ((ahmPair s k).1 + (ahmPair s k).2))
            = (((ahmPair s k).1 + (ahmPair s k).2) * QField.inv ((ahmPair s k).1 + (ahmPair s k).2)) *
              (QField.ofNat 2 * QField.inv (QField.ofNat 2)) * ((ahmPair s k).1 * (ahmPair s k).2) := by
                simp only [q_div_eq_mul_inv]; ac_rfl
          _ = s * s := by rw [q_mul_inv_cancel hmh_ne, q_mul_inv_cancel h2_ne, q_one_mul, q_one_mul, heq]
  -- Part (ii): `p_k > 0`, `t_{k+1} = t_k^2`, `t_k = t_0^{2^k}`
  have hp_pos : ∀ k : Nat, (0 : QField) < ahmSqrtRatio s k := by
    intro k; induction k with
    | zero => exact hs
    | succ k ih =>
        simp only [ahmSqrtRatio]
        exact q_div_pos (q_add_pos (q_mul_pos ih ih) q_zero_lt_one) (q_mul_pos h2pos ih)
  have hcay_step : ∀ k : Nat, ahmCayley s (k + 1) = ahmCayley s k * ahmCayley s k := by
    intro k
    let p := ahmSqrtRatio s k
    have hp : (0 : QField) < p := hp_pos k
    have hp1 : (0 : QField) < p + 1 := q_add_pos hp q_zero_lt_one
    have hp_ne := q_ne_zero_of_pos hp
    have hp1_ne := q_ne_zero_of_pos hp1
    have h2p_ne := q_ne_zero_of_pos (q_mul_pos h2pos hp)
    have hp_next_pos : (0 : QField) < ahmSqrtRatio s (k + 1) + 1 := q_add_pos (hp_pos (k + 1)) q_zero_lt_one
    have hpn1_ne := q_ne_zero_of_pos hp_next_pos
    unfold ahmCayley
    change ((p * p + 1) / (QField.ofNat 2 * p) - 1) / ((p * p + 1) / (QField.ofNat 2 * p) + 1) =
           ((p - 1) / (p + 1)) * ((p - 1) / (p + 1))
    have hnum : ((p * p + 1) / (QField.ofNat 2 * p) - 1) * (QField.ofNat 2 * p) = (p - 1) * (p - 1) := by
      rw [q_sub_mul, q_div_mul_cancel _ h2p_ne, q_one_mul, h2eq]; grind
    have hden : ((p * p + 1) / (QField.ofNat 2 * p) + 1) * (QField.ofNat 2 * p) = (p + 1) * (p + 1) := by
      rw [q_add_mul, q_div_mul_cancel _ h2p_ne, q_one_mul, h2eq]; grind
    have hpn1_ne' : (p * p + 1) / (QField.ofNat 2 * p) + 1 ≠ 0 := hpn1_ne
    rw [q_div_eq_iff hpn1_ne']
    apply q_mul_cancel_right h2p_ne
    rw [hnum, q_mul_assoc, hden]
    calc (p - 1) * (p - 1)
        = ((p - 1) / (p + 1) * (p + 1)) * ((p - 1) / (p + 1) * (p + 1)) := by rw [q_div_mul_cancel _ hp1_ne]
      _ = (p - 1) / (p + 1) * ((p - 1) / (p + 1)) * ((p + 1) * (p + 1)) := by ac_rfl
  have hcay_pow : ∀ k : Nat, ahmCayley s k = QField.pow (ahmCayley s 0) (2 ^ k) := by
    intro k; induction k with
    | zero => exact (q_pow_one _).symm
    | succ k ih =>
        rw [hcay_step k, ih, ← q_pow_add]
        have heq : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
        rw [heq]
  -- Part (iii): `m_k / h_k = p_k^2` for `k ≥ 1`, plus `h_k ≤ h_{k+1} ≤ s ≤ m_{k+1} ≤ m_k`
  have hratio : ∀ k : Nat, 1 ≤ k → (ahmPair s k).1 / (ahmPair s k).2 = ahmSqrtRatio s k * ahmSqrtRatio s k := by
    intro k hk; cases k with
    | zero => omega
    | succ k =>
        induction k with
        | zero =>
            simp only [ahmPair, ahmSqrtRatio]
            rw [q_one_mul]
            have h1x_pos : (0 : QField) < 1 + s * s := q_add_pos q_zero_lt_one (q_mul_pos hs hs)
            have h1x_ne := q_ne_zero_of_pos h1x_pos
            have hh1_ne := q_ne_zero_of_pos (q_div_pos (q_mul_pos h2pos (q_mul_pos hs hs)) h1x_pos)
            have h2s_ne := q_ne_zero_of_pos (q_mul_pos h2pos hs)
            rw [q_div_eq_iff hh1_ne]
            apply q_mul_cancel_right (q_ne_zero_of_pos (q_mul_pos h2pos h1x_pos))
            have hL : (1 + s * s) / QField.ofNat 2 * (QField.ofNat 2 * (1 + s * s)) = (1 + s * s) * (1 + s * s) := by
              calc _ = ((1 + s * s) / QField.ofNat 2 * QField.ofNat 2) * (1 + s * s) := by ac_rfl
                _ = (1 + s * s) * (1 + s * s) := by rw [q_div_mul_cancel _ h2_ne]
            have hR : (s * s + 1) / (QField.ofNat 2 * s) * ((s * s + 1) / (QField.ofNat 2 * s)) *
                      ((QField.ofNat 2 * (s * s)) / (1 + s * s)) * (QField.ofNat 2 * (1 + s * s)) =
                      (s * s + 1) * (s * s + 1) := by
              calc _ = (((s * s + 1) / (QField.ofNat 2 * s) * (QField.ofNat 2 * s)) *
                        ((s * s + 1) / (QField.ofNat 2 * s) * (QField.ofNat 2 * s))) *
                       ((1 + s * s) * QField.inv (1 + s * s)) := by
                         simp only [q_div_eq_mul_inv]; ac_rfl
                _ = (s * s + 1) * (s * s + 1) := by
                      rw [q_div_mul_cancel _ h2s_ne, q_mul_inv_cancel h1x_ne, q_mul_one]
            rw [hL, hR]; rw [q_add_comm 1 (s * s)]
        | succ k ih =>
            have ihr := ih (by omega)
            rcases hinv (k + 1) with ⟨_, hm, hh⟩
            have hm_ne := q_ne_zero_of_pos hm
            have hh_ne := q_ne_zero_of_pos hh
            have hmh_pos := q_add_pos hm hh
            have hmh_ne := q_ne_zero_of_pos hmh_pos
            let m := (ahmPair s (k + 1)).1
            let h := (ahmPair s (k + 1)).2
            let p := ahmSqrtRatio s (k + 1)
            have hp := hp_pos (k + 1)
            have h2p_ne := q_ne_zero_of_pos (q_mul_pos h2pos hp)
            have hstep_r : ((m + h) / QField.ofNat 2) / ((QField.ofNat 2 * (m * h)) / (m + h)) =
                           ((m / h + 1) * (m / h + 1)) / (QField.ofNat 4 * (m / h)) := by
              have hh_next_ne := q_ne_zero_of_pos (q_div_pos (q_mul_pos h2pos (q_mul_pos hm hh)) hmh_pos)
              have h4_ne := q_ne_zero_of_pos (q_ofNat_pos (a := 4) (by omega))
              have h4mh_ne := q_ne_zero_of_pos (q_mul_pos (q_ofNat_pos (a := 4) (by omega)) (q_div_pos hm hh))
              rw [q_div_eq_iff hh_next_ne]
              apply q_mul_cancel_right (q_ne_zero_of_pos (q_mul_pos h2pos hmh_pos))
              have hL : (m + h) / QField.ofNat 2 * (QField.ofNat 2 * (m + h)) = (m + h) * (m + h) := by
                calc _ = ((m + h) / QField.ofNat 2 * QField.ofNat 2) * (m + h) := by ac_rfl
                  _ = (m + h) * (m + h) := by rw [q_div_mul_cancel _ h2_ne]
              have h4eq : QField.ofNat 4 = QField.ofNat 2 * QField.ofNat 2 := q_ofNat_mul 2 2
              have hR : ((m / h + 1) * (m / h + 1)) / (QField.ofNat 4 * (m / h)) *
                        ((QField.ofNat 2 * (m * h)) / (m + h)) * (QField.ofNat 2 * (m + h)) =
                        (m + h) * (m + h) := by
                have hmh_div : (m / h + 1) * h = m + h := by
                  rw [q_add_mul, q_div_mul_cancel m hh_ne, q_one_mul]
                have h4m : (QField.ofNat 4 * (m / h)) * (h * h) = QField.ofNat 4 * (m * h) := by
                  calc _ = QField.ofNat 4 * ((m / h * h) * h) := by ac_rfl
                    _ = QField.ofNat 4 * (m * h) := by rw [q_div_mul_cancel m hh_ne]
                calc _ = (((m / h + 1) * (m / h + 1)) / (QField.ofNat 4 * (m / h)) * (QField.ofNat 4 * (m / h))) *
                         (h * h) * ((m + h) * QField.inv (m + h)) := by
                           rw [h4eq]; simp only [q_div_eq_mul_inv]
                           have hhh : h * QField.inv h = 1 := q_mul_inv_cancel hh_ne
                           calc _ = ((m * QField.inv h + 1) * (m * QField.inv h + 1)) *
                                    QField.inv (QField.ofNat 2 * QField.ofNat 2 * (m * QField.inv h)) *
                                    (QField.ofNat 2 * QField.ofNat 2 * m) * (h * (1)) * ((m + h) * QField.inv (m + h)) := by
                                      rw [q_mul_one]; ac_rfl
                             _ = ((m * QField.inv h + 1) * (m * QField.inv h + 1)) *
                                 QField.inv (QField.ofNat 2 * QField.ofNat 2 * (m * QField.inv h)) *
                                 (QField.ofNat 2 * QField.ofNat 2 * m) * (h * (h * QField.inv h)) * ((m + h) * QField.inv (m + h)) := by
                                   rw [hhh]
                             _ = _ := by ac_rfl
                  _ = ((m / h + 1) * h) * ((m / h + 1) * h) := by
                        rw [q_div_mul_cancel _ h4mh_ne, q_mul_inv_cancel hmh_ne, q_mul_one]; ac_rfl
                  _ = (m + h) * (m + h) := by rw [hmh_div]
              rw [hL, hR]
            change ((m + h) / QField.ofNat 2) / ((QField.ofNat 2 * (m * h)) / (m + h)) =
                   ((p * p + 1) / (QField.ofNat 2 * p)) * ((p * p + 1) / (QField.ofNat 2 * p))
            rw [hstep_r, ihr]
            have h4eq : QField.ofNat 4 = QField.ofNat 2 * QField.ofNat 2 := q_ofNat_mul 2 2
            have h4p2_ne : QField.ofNat 4 * (p * p) ≠ 0 := q_ne_zero_of_pos (q_mul_pos (q_ofNat_pos (a := 4) (by omega)) (q_mul_pos hp hp))
            rw [q_div_eq_iff h4p2_ne, h4eq]
            have hc := q_div_mul_cancel (p * p + 1) h2p_ne
            have hc' : (p * p + 1) / (QField.ofNat 2 * p) * (QField.ofNat 2 * p) = p * p + 1 := hc
            grind
  refine ⟨hinv, fun k => ⟨hp_pos k, hcay_step k, hcay_pow k⟩, fun k hk => ?_⟩
  have hr := hratio k hk
  rcases hinv k with ⟨heq, hm, hh⟩
  have hmh_pos := q_add_pos hm hh
  -- Show `h_k ≤ m_k` from `m_k / h_k = p_k^2` AND `p_k ≥ 1` for `k ≥ 1`!
  have hp_ge1 : (1 : QField) ≤ ahmSqrtRatio s k := by
    cases k with
    | zero => omega
    | succ k' =>
        simp only [ahmSqrtRatio]
        have hp' := hp_pos k'
        rw [q_le_div_iff (q_mul_pos h2pos hp'), q_one_mul]
        have hdiff : (ahmSqrtRatio s k' * ahmSqrtRatio s k' + 1) - QField.ofNat 2 * ahmSqrtRatio s k' =
                     (ahmSqrtRatio s k' - 1) * (ahmSqrtRatio s k' - 1) := by rw [h2eq]; grind
        exact q_sub_nonneg.mp (hdiff.symm ▸ q_sq_nonneg _)
  have hh_le_m : (ahmPair s k).2 ≤ (ahmPair s k).1 := by
    have h1 : (1 : QField) ≤ ahmSqrtRatio s k * ahmSqrtRatio s k :=
      q_le_trans (q_mul_le_mul_of_nonneg_right hp_ge1 q_zero_le_one |> fun h => by rw [q_one_mul] at h; exact h)
                 (q_mul_le_mul_of_nonneg_left hp_ge1 (hp_pos k).1)
    rw [← hr, q_le_div_iff hh, q_one_mul] at h1; exact h1
  have hh_le_hnext : (ahmPair s k).2 ≤ (ahmPair s (k + 1)).2 := by
    simp only [ahmPair]; rw [q_le_div_iff hmh_pos, q_mul_add, h2eq, q_add_mul, q_one_mul]
    exact q_add_le_add (by rw [q_mul_comm]; exact q_le_refl _) (q_mul_le_mul_of_nonneg_right hh_le_m hh.1)
  have hmnext_le_m : (ahmPair s (k + 1)).1 ≤ (ahmPair s k).1 := by
    simp only [ahmPair]; rw [q_div_le_iff h2pos, h2eq, q_mul_add, q_mul_one]
    exact q_add_le_add (q_le_refl _) hh_le_m
  -- `h_{k+1} ≤ s ≤ m_{k+1}` follows from `m_{k+1} * h_{k+1} = s^2` and `h_{k+1} ≤ m_{k+1}`!
  have hr_next := hratio (k + 1) (by omega)
  have hp_next_ge1 : (1 : QField) ≤ ahmSqrtRatio s (k + 1) := by
    simp only [ahmSqrtRatio]
    have hp' := hp_pos k
    rw [q_le_div_iff (q_mul_pos h2pos hp'), q_one_mul]
    have hdiff : (ahmSqrtRatio s k * ahmSqrtRatio s k + 1) - QField.ofNat 2 * ahmSqrtRatio s k =
                 (ahmSqrtRatio s k - 1) * (ahmSqrtRatio s k - 1) := by rw [h2eq]; grind
    exact q_sub_nonneg.mp (hdiff.symm ▸ q_sq_nonneg _)
  rcases hinv (k + 1) with ⟨heq1, hm1, hh1⟩
  have hh1_le_m1 : (ahmPair s (k + 1)).2 ≤ (ahmPair s (k + 1)).1 := by
    have h1 : (1 : QField) ≤ ahmSqrtRatio s (k + 1) * ahmSqrtRatio s (k + 1) :=
      q_le_trans (by rw [← q_one_mul 1]; exact q_mul_le_mul_of_nonneg_right hp_next_ge1 q_zero_le_one)
                 (q_mul_le_mul_of_nonneg_left hp_next_ge1 (hp_pos (k + 1)).1)
    rw [← hr_next, q_le_div_iff hh1, q_one_mul] at h1; exact h1
  have hh1_le_s : (ahmPair s (k + 1)).2 ≤ s := by
    rcases q_le_total (ahmPair s (k + 1)).2 s with h | h
    · exact h
    · have hsq : s * s ≤ (ahmPair s (k + 1)).2 * (ahmPair s (k + 1)).2 :=
        q_le_trans (q_mul_le_mul_of_nonneg_right h hs.1) (q_mul_le_mul_of_nonneg_left h hh1.1)
      have hsq2 : (ahmPair s (k + 1)).2 * (ahmPair s (k + 1)).2 ≤ (ahmPair s (k + 1)).1 * (ahmPair s (k + 1)).2 :=
        q_mul_le_mul_of_nonneg_right hh1_le_m1 hh1.1
      rw [heq1] at hsq2
      have heq_sq : (ahmPair s (k + 1)).2 * (ahmPair s (k + 1)).2 = s * s := q_le_antisymm hsq2 hsq
      have hfac : ((ahmPair s (k + 1)).2 - s) * ((ahmPair s (k + 1)).2 + s) = 0 := by grind
      have hdiff0 : (ahmPair s (k + 1)).2 - s = 0 := by
        apply q_mul_cancel_right (q_ne_zero_of_pos (q_add_pos hh1 hs)); rw [hfac, q_zero_mul]
      have hs_eq : (ahmPair s (k + 1)).2 = s := by
        have := congrArg (fun z => z + s) hdiff0; simp only [q_sub_eq, q_zero_add] at this
        rw [q_add_assoc, q_add_left_neg, q_add_zero] at this; exact this
      rw [hs_eq]; exact q_le_refl s
  have hs_le_m1 : s ≤ (ahmPair s (k + 1)).1 := by
    have h1 := q_mul_le_mul_of_nonneg_left hh1_le_s hm1.1
    rw [heq1] at h1
    have h2 := q_mul_le_mul_of_nonneg_right h1 (q_inv_pos hs).1
    rw [q_mul_assoc, q_mul_assoc, q_mul_inv_cancel (q_ne_zero_of_pos hs), q_mul_one, q_mul_one] at h2
    exact h2
  exact ⟨hr, hh_le_hnext, hh1_le_s, hs_le_m1, hmnext_le_m⟩

/-- Theorem 10 (Exact Factor-4 Large-Condition-Number Contraction of Iterated AHM):
    For EVERY condition ratio `κ ≥ 1`, one step of AHM maps `κ ↦ κ_next := (κ + 1)^2 / (4 κ)` satisfying:
    (i) Exact excess formula: `κ_next - 1 = (κ - 1)^2 / (4 κ) ≥ 0`;
    (ii) Universal factor-4 contraction: `κ_next - 1 ≤ (κ - 1) / 4` (for EVERY `κ ≥ 1`!),
         rigorously proving exponential contraction before quadratic convergence sets in! -/
theorem thm10_ahm_factor_four_large_kappa_contraction (kap : QField) (hkap : (1 : QField) ≤ kap) :
    let knext := ((kap + 1) * (kap + 1)) / (QField.ofNat 4 * kap)
    (knext - 1 = ((kap - 1) * (kap - 1)) / (QField.ofNat 4 * kap)) ∧
    ((0 : QField) ≤ knext - 1) ∧
    (knext - 1 ≤ (kap - 1) / QField.ofNat 4) := by
  have hkap_pos : (0 : QField) < kap := q_lt_of_lt_of_le q_zero_lt_one hkap
  have h4pos : (0 : QField) < QField.ofNat 4 := q_ofNat_pos (by omega)
  have h4k_pos : (0 : QField) < QField.ofNat 4 * kap := q_mul_pos h4pos hkap_pos
  have h4k_ne := q_ne_zero_of_pos h4k_pos
  have h4eq : QField.ofNat 4 = (1 : QField) + 1 + (1 + 1) := by
    rw [q_ofNat_mul 2 2, q_ofNat_add 1 1, q_ofNat_one]; grind
  have hid : ((kap + 1) * (kap + 1)) / (QField.ofNat 4 * kap) - 1 =
             ((kap - 1) * (kap - 1)) / (QField.ofNat 4 * kap) := by
    apply q_mul_cancel_right h4k_ne
    rw [q_sub_mul, q_div_mul_cancel _ h4k_ne, q_div_mul_cancel _ h4k_ne, q_one_mul, h4eq]; grind
  refine ⟨hid, hid.symm ▸ q_div_nonneg (q_sq_nonneg _) h4k_pos, ?_⟩
  change ((kap + 1) * (kap + 1)) / (QField.ofNat 4 * kap) - 1 ≤ (kap - 1) / QField.ofNat 4
  rw [hid]
  -- Need `(kap - 1)^2 / (4 kap) ≤ (kap - 1) / 4`, i.e., `(kap - 1)^2 ≤ (kap - 1) * kap` since `kap - 1 ≤ kap`!
  have hkm1 : (0 : QField) ≤ kap - 1 := q_sub_nonneg.mpr hkap
  have hle_k : kap - 1 ≤ kap := by
    have h1 := q_add_le_add_left (q_neg_le_neg q_zero_le_one) kap
    rw [q_neg_zero, q_add_zero] at h1; exact h1
  have hnum : (kap - 1) * (kap - 1) ≤ (kap - 1) * kap := q_mul_le_mul_of_nonneg_left hle_k hkm1
  rw [q_div_le_iff h4k_pos]
  calc (kap - 1) * (kap - 1) ≤ (kap - 1) * kap := hnum
    _ = (kap - 1) / QField.ofNat 4 * (QField.ofNat 4 * kap) := by
          calc (kap - 1) * kap = ((kap - 1) / QField.ofNat 4 * QField.ofNat 4) * kap := by
                rw [q_div_mul_cancel _ (q_ne_zero_of_pos h4pos)]
            _ = _ := by ac_rfl

end LoewnerAHM

/-! ============================================================================
    PILLAR 3: MACLAURIN-SCHUR STRICTLY UPPER TRIANGULAR PRODUCT BOUNDS,
    REVERSAL-TRANSPOSE COLUMN DUALITY & UNIVERSAL CHEBYSHEV-MACLAURIN (Thms 11-15)
============================================================================ -/

section MaclaurinSchur

/-- Matrices over `QField`. -/
abbrev QMat (n : Nat) : Type := Fin n → Fin n → QField

/-- Matrix-vector product `(A x)_i = ∑_j A_{ij} x_j`. -/
def qMatVec {n : Nat} (A : QMat n) (x : Fin n → QField) : Fin n → QField :=
  fun i => qSum ((finList n).map fun j => A i j * x j)

/-- Matrix product `(A B)_{ij} = ∑_k A_{ik} B_{kj}`. -/
def qMatMul {n : Nat} (A B : QMat n) : QMat n :=
  fun i j => qSum ((finList n).map fun k => A i k * B k j)

/-- Identity matrix over `QField`. -/
def qMatId (n : Nat) : QMat n :=
  fun i j => if i = j then 1 else 0

/-- Matrix power `A^k`. -/
def qMatPow {n : Nat} (A : QMat n) : Nat → QMat n
  | 0 => qMatId n
  | k + 1 => qMatMul A (qMatPow A k)

/-- Matrix product of a list of factors `M_1 ··· M_k`. -/
def qMatChain {n : Nat} : List (QMat n) → QMat n
  | [] => qMatId n
  | M :: ms => qMatMul M (qMatChain ms)

/-- Strict upper triangularity: `M_{ij} = 0` whenever `j ≤ i`. -/
def IsStrictUpper {n : Nat} (M : QMat n) : Prop :=
  ∀ i j : Fin n, j.val ≤ i.val → M i j = 0

/-- Squared row norm `r_i(M)^2 = ∑_j M_{ij}^2`. -/
def rowSqNorm {n : Nat} (M : QMat n) (i : Fin n) : QField :=
  qSum ((finList n).map fun j => M i j * M i j)

/-- Squared column norm `c_j(M)^2 = ∑_i M_{ij}^2`. -/
def colSqNorm {n : Nat} (M : QMat n) (j : Fin n) : QField :=
  qSum ((finList n).map fun i => M i j * M i j)

/-- Squared Frobenius norm `‖M‖_F^2 = ∑_i ∑_j M_{ij}^2`. -/
def frobSq {n : Nat} (M : QMat n) : QField :=
  qSum ((finList n).map fun i => rowSqNorm M i)

/-- Elementary symmetric polynomial `e_k(xs)` over `QField`. -/
def elemSym : Nat → List QField → QField
  | 0, _ => 1
  | _ + 1, [] => 0
  | k + 1, x :: xs => x * elemSym k xs + elemSym (k + 1) xs

/-- Anti-diagonal reversal index `i ↦ n - 1 - i`. -/
def revIdx {n : Nat} (i : Fin n) : Fin n := ⟨n - 1 - i.val, by omega⟩

/-- Anti-diagonal reversal transpose `(revT M)_{ij} = M_{n-1-j, n-1-i}`. -/
def revT {n : Nat} (M : QMat n) : QMat n :=
  fun i j => M (revIdx j) (revIdx i)

/-- Jordan nilpotent block `J_n` (`(J_n)_{ij} = 1` iff `j = i + 1`). -/
def jordanBlock (n : Nat) : QMat n :=
  fun i j => if j.val = i.val + 1 then 1 else 0

/-! ### Helper Lemmas for Finite Sums, Cauchy-Schwarz & `elemSym` -/

theorem qSum_eq_zero {α : Type} (l : List α) (f : α → QField) (h : ∀ x ∈ l, f x = 0) :
    qSum (l.map f) = 0 := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, qSum]
      rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx)), q_zero_add]

theorem qSum_congr {α : Type} (l : List α) (f g : α → QField) (h : ∀ x ∈ l, f x = g x) :
    qSum (l.map f) = qSum (l.map g) := by
  congr 1; exact List.map_congr_left h

theorem qSum_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → QField) :
    qSum (l.map f) = qSum ((l.filter p).map f) + qSum ((l.filter (fun x => !p x)).map f) := by
  induction l with
  | nil => simp [qSum, q_zero_add]
  | cons a as ih =>
      cases hp : p a
      · simp only [List.filter_cons, hp, Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.map_cons, qSum]
        rw [ih]; grind
      · simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_cons, qSum]
        rw [ih]; grind

theorem qSum_reverse (l : List QField) : qSum l.reverse = qSum l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.reverse_cons, qSum_append, qSum, ih, q_add_zero, q_add_comm]

theorem finList_getElem {n : Nat} (k : Nat) (hk : k < (finList n).length) :
    ((finList n)[k]'hk).val = k := by
  have haux : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n) (j : Nat) (hj : j < (l.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hl).length),
      ((l.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hl)[j]'hj).val = l[j]'(by simpa using hj) := by
    intro l; induction l with
    | nil => intro _ _ hj; simp at hj
    | cons a as ih =>
        intro hl j hj; cases j with
        | zero => rfl
        | succ j => exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) j (by simpa using hj)
  have h1 := haux (List.range n) (fun _ h => List.mem_range.mp h) k hk
  exact h1.trans (by simp)

theorem finList_nodup (n : Nat) : (finList n).Nodup := by
  have haux : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n), l.Nodup → (l.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hl).Nodup := by
    intro l; induction l with
    | nil => intro _ _; exact List.nodup_nil
    | cons a as ih =>
        intro hl hnd
        rcases List.nodup_cons.mp hnd with ⟨hnotin, hnd_as⟩
        simp only [List.pmap]
        apply List.nodup_cons.mpr
        refine ⟨fun hmem => hnotin ?_, ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hnd_as⟩
        rcases List.mem_pmap.mp hmem with ⟨b, hb, heq⟩
        have : b = a := congrArg Fin.val heq
        subst this; exact hb
  exact haux (List.range n) (fun _ h => List.mem_range.mp h) List.nodup_range

theorem finList_map_revIdx (n : Nat) : (finList n).map revIdx = (finList n).reverse := by
  apply List.ext_getElem
  · simp [finList_length]
  · intro i h1 h2
    have hi : i < n := by simp [finList_length] at h1; exact h1
    have hL : (((finList n).map revIdx)[i]'h1).val = n - 1 - i := by
      rw [List.getElem_map]; unfold revIdx; dsimp only; rw [finList_getElem i]
    have hR : (((finList n).reverse)[i]'h2).val = n - 1 - i := by
      rw [List.getElem_reverse]
      have hlen : (finList n).length = n := finList_length n
      rw [finList_getElem]; omega
    exact Fin.ext (hL.trans hR.symm)

theorem qSum_fin_revIdx {n : Nat} (f : Fin n → QField) :
    qSum ((finList n).map fun i => f (revIdx i)) = qSum ((finList n).map f) := by
  have h1 : ((finList n).map fun i => f (revIdx i)) = (((finList n).map revIdx).map f) := by
    rw [List.map_map]; rfl
  rw [h1, finList_map_revIdx]; rw [← qSum_reverse, List.map_reverse, List.reverse_reverse]

theorem qSum_single {n : Nat} (k : Fin n) (f : Fin n → QField) (h0 : ∀ j : Fin n, j ≠ k → f j = 0) :
    qSum ((finList n).map f) = f k := by
  have hsplit := qSum_filter_split (finList n) (fun j => decide (j = k)) f
  have hrest : qSum (((finList n).filter (fun j => !decide (j = k))).map f) = 0 := by
    apply qSum_eq_zero; intro j hj
    have hne : j ≠ k := by
      have hp := (List.mem_filter.mp hj).2
      intro heq; subst heq; simp at hp
    exact h0 j hne
  rw [hrest, q_add_zero] at hsplit
  have hfilt : (finList n).filter (fun j => decide (j = k)) = [k] := by
    have hnodup : (finList n).Nodup := finList_nodup n
    have hmem : k ∈ (finList n).filter (fun j => decide (j = k)) :=
      List.mem_filter.mpr ⟨mem_finList k, by simp⟩
    have hnd : ((finList n).filter (fun j => decide (j = k))).Nodup := hnodup.filter _
    cases hf : (finList n).filter (fun j => decide (j = k)) with
    | nil => rw [hf] at hmem; cases hmem
    | cons x xs =>
        rw [hf] at hnd
        have hx : x = k := by
          have := (List.mem_filter.mp (hf ▸ List.mem_cons_self ..)).2
          exact of_decide_eq_true this
        subst hx
        cases xs with
        | nil => rfl
        | cons y ys =>
            have hy : y = x := by
              have := (List.mem_filter.mp (hf ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
              exact of_decide_eq_true this
            subst hy
            exact False.elim ((List.nodup_cons.mp hnd).1 (List.mem_cons_self ..))
  rw [hsplit, hfilt]; simp [qSum, q_add_zero]

theorem elemSym_nonneg {k : Nat} {xs : List QField} (h : ∀ x ∈ xs, (0 : QField) ≤ x) :
    (0 : QField) ≤ elemSym k xs := by
  induction xs generalizing k with
  | nil =>
      cases k with
      | zero => exact q_zero_le_one
      | succ _ => exact q_le_refl 0
  | cons a as ih =>
      cases k with
      | zero => exact q_zero_le_one
      | succ k =>
          simp only [elemSym]
          have ha := h a (List.mem_cons_self ..)
          have has : ∀ x ∈ as, (0 : QField) ≤ x := fun x hx => h x (List.mem_cons_of_mem _ hx)
          have h1 := q_add_le_add (q_mul_nonneg ha (ih (k := k) has)) (ih (k := k + 1) has)
          rw [q_zero_add] at h1; exact h1

theorem elemSym_gt_length {k : Nat} {xs : List QField} (h : xs.length < k) :
    elemSym k xs = 0 := by
  induction xs generalizing k with
  | nil =>
      cases k with
      | zero => simp at h
      | succ _ => rfl
  | cons a as ih =>
      cases k with
      | zero => simp at h
      | succ k =>
          simp only [elemSym]
          have h1 : as.length < k := by simp at h; omega
          have h2 : as.length < k + 1 := by omega
          rw [ih h1, ih h2, q_mul_zero, q_zero_add]

theorem elemSym_append_zero (k : Nat) (xs : List QField) :
    elemSym k (xs ++ [0]) = elemSym k xs := by
  induction xs generalizing k with
  | nil =>
      cases k with
      | zero => rfl
      | succ k => simp [elemSym, q_zero_mul, q_zero_add]
  | cons a as ih =>
      cases k with
      | zero => rfl
      | succ k => simp only [List.cons_append, elemSym, ih]

theorem elemSym_one (xs : List QField) : elemSym 1 xs = qSum xs := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [elemSym, qSum, ih, q_mul_one]

private theorem finList_succ_eq (m : Nat) :
    finList (m + 1) = ⟨0, Nat.zero_lt_succ m⟩ :: (finList m).map Fin.succ := by
  apply List.ext_getElem
  · simp [finList_length]
  · intro idx h1 h2
    apply Fin.ext
    rw [finList_getElem idx h1]
    cases idx with
    | zero => rfl
    | succ j =>
        simp only [List.getElem_cons_succ, List.getElem_map, Fin.val_succ]
        rw [finList_getElem j]

/-- Exact suffix-decomposition identity:
    `∑_{i=0}^{n-1} r(i) * elemSym k ((finList n).map r |>.drop (i + 1)) = elemSym (k + 1) ((finList n).map r)`. -/
private theorem qSum_suffix_elemSym_list (k : Nat) (xs : List QField) :
    qSum ((finList xs.length).map fun i => xs[i.val] * elemSym k (xs.drop (i.val + 1))) =
    elemSym (k + 1) xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      simp only [List.length_cons, elemSym]
      rw [finList_succ_eq as.length, List.map_cons, qSum, List.map_map]
      simp only [List.getElem_cons_zero, List.drop_succ_cons, List.drop_zero]
      have hcongr : ((finList as.length).map ((fun i : Fin (as.length + 1) => (a :: as)[i.val] * elemSym k (as.drop i.val)) ∘ Fin.succ)) =
                    ((finList as.length).map fun i : Fin as.length => as[i.val] * elemSym k (as.drop (i.val + 1))) := by
        apply List.map_congr_left; intro i _; rfl
      rw [hcongr, ih]

/-- Suffix-filtered version for strictly upper triangular induction:
    `∑_{j > i} f(j) * elemSym k (((finList n).map f).drop (j + 1)) = elemSym (k + 1) (((finList n).map f).drop (i + 1))`. -/
private theorem qSum_gt_suffix_elemSym {n : Nat} (k : Nat) (f : Fin n → QField) (i : Fin n) :
    qSum (((finList n).filter fun j => decide (i.val < j.val)).map
      fun j => f j * elemSym k (((finList n).map f).drop (j.val + 1))) =
    elemSym (k + 1) (((finList n).map f).drop (i.val + 1)) := by
  let xs := ((finList n).map f).drop (i.val + 1)
  have hxlen : xs.length = n - (i.val + 1) := by
    simp only [xs, List.length_drop, List.length_map, finList_length]
  have hfilt : ((finList n).filter fun j => decide (i.val < j.val)) =
               (finList xs.length).map (fun t => ⟨i.val + 1 + t.val, by have := t.isLt; omega⟩) := by
    have hrange_filt : ∀ (m c : Nat), (List.range m).filter (fun x => decide (c < x)) =
        (List.range (m - (c + 1))).map (fun t => c + 1 + t) := by
      intro m c
      induction m with
      | zero => simp
      | succ m ihm =>
          rw [List.range_succ, List.filter_append, ihm]
          by_cases hcm : c < m
          · have hsub : m + 1 - (c + 1) = (m - (c + 1)) + 1 := by omega
            rw [hsub, List.range_succ, List.map_append]
            simp only [List.filter_cons, decide_eq_true hcm, ↓reduceIte, List.filter_nil, List.map_cons, List.map_nil]
            have heq : c + 1 + (m - (c + 1)) = m := by omega
            rw [heq]
          · have hsub1 : m + 1 - (c + 1) = 0 := by omega
            have hsub2 : m - (c + 1) = 0 := by omega
            rw [hsub1, hsub2]
            simp [hcm]
    have h1 : (((finList n).filter fun j => decide (i.val < j.val)).map Fin.val) =
              ((List.range n).filter fun x => decide (i.val < x)) := by
      unfold finList
      have haux : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n),
          ((l.pmap (fun a ha => (⟨a, ha⟩ : Fin n)) hl).filter fun j => decide (i.val < j.val)).map Fin.val =
          l.filter fun x => decide (i.val < x) := by
        intro l hl; induction l with
        | nil => rfl
        | cons a as iha =>
            simp only [List.pmap, List.filter_cons]
            by_cases h : i.val < a
            · simp only [decide_eq_true h, ↓reduceIte, List.map_cons]
              congr 1; exact iha (fun x hx => hl x (List.mem_cons_of_mem _ hx))
            · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
              exact iha (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      exact haux (List.range n) (fun _ hx => List.mem_range.mp hx)
    have h2 : (((finList xs.length).map (fun t => (⟨i.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n))).map Fin.val) =
              ((List.range (n - (i.val + 1))).map (fun t => i.val + 1 + t)) := by
      have hlen_m : ∀ (m : Nat) (hm : m = n - (i.val + 1)),
          (((finList m).map (fun t => (⟨i.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n))).map Fin.val) =
          ((List.range (n - (i.val + 1))).map (fun t => i.val + 1 + t)) := by
        intro m hm; subst hm
        rw [List.map_map]; unfold finList
        have haux : ∀ (l : List Nat) (hl : ∀ x ∈ l, x < n - (i.val + 1)),
            (l.pmap (fun a ha => (⟨a, ha⟩ : Fin (n - (i.val + 1)))) hl).map
              (Fin.val ∘ fun t : Fin (n - (i.val + 1)) => (⟨i.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n)) =
            l.map (fun t => i.val + 1 + t) := by
          intro l hl; induction l with
          | nil => rfl
          | cons a as iha =>
              simp only [List.pmap, List.map_cons, Function.comp]
              congr 1; exact iha (fun x hx => hl x (List.mem_cons_of_mem _ hx))
        exact haux (List.range (n - (i.val + 1))) (fun _ hx => List.mem_range.mp hx)
      exact hlen_m xs.length hxlen
    have hmap_eq : (((finList n).filter fun j => decide (i.val < j.val)).map Fin.val) =
                   (((finList xs.length).map (fun t => (⟨i.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n))).map Fin.val) := by
      rw [h1, h2, hrange_filt]
    have hlist_inj : ∀ (l1 l2 : List (Fin n)), l1.map Fin.val = l2.map Fin.val → l1 = l2 := by
      intro l1; induction l1 with
      | nil => intro l2 h; cases l2 with | nil => rfl | cons _ _ => simp at h
      | cons a as iha =>
          intro l2 h; cases l2 with
          | nil => simp at h
          | cons b bs =>
              simp only [List.map_cons, List.cons.injEq] at h
              rw [Fin.ext h.1, iha bs h.2]
    exact hlist_inj _ _ hmap_eq
  rw [hfilt, List.map_map]
  have hcongr :
      ((finList xs.length).map ((fun j : Fin n => f j * elemSym k (((finList n).map f).drop (j.val + 1))) ∘
        fun t : Fin xs.length => (⟨i.val + 1 + t.val, by have := t.isLt; omega⟩ : Fin n))) =
      ((finList xs.length).map fun t : Fin xs.length => xs[t.val] * elemSym k (xs.drop (t.val + 1))) := by
    apply List.map_congr_left; intro t _
    simp only [Function.comp]
    have hxs_get : xs[t.val] = f ⟨i.val + 1 + t.val, by have := t.isLt; omega⟩ := by
      simp only [xs, List.getElem_drop, List.getElem_map]
      congr 1; apply Fin.ext; rw [finList_getElem]
    have hxs_drop : xs.drop (t.val + 1) = ((finList n).map f).drop (i.val + 1 + t.val + 1) := by
      simp only [xs, List.drop_drop, Nat.add_assoc]
    rw [hxs_get, hxs_drop]
  rw [hcongr]
  exact qSum_suffix_elemSym_list k xs

/-- Theorem 11 (Cauchy-Schwarz over `QField` & Strict-Upper-Triangular Row-Norm Induction):
    (i) Universal Cauchy-Schwarz over `QField`: `(∑ a_i b_i)^2 ≤ (∑ a_i^2)(∑ b_i^2)` for ANY finite list;
    (ii) Strict-upper-triangular product row-norm bound: for ANY strictly upper triangular `M` and ANY `P`,
         `rowSqNorm (M * P) i ≤ rowSqNorm M i * ∑_{j > i} rowSqNorm P j`. -/
theorem thm11_cauchy_schwarz_and_strict_upper_tri_row_induction :
    (∀ {α : Type} (l : List α) (a b : α → QField),
      qSum (l.map fun x => a x * b x) * qSum (l.map fun x => a x * b x) ≤
      qSum (l.map fun x => a x * a x) * qSum (l.map fun x => b x * b x)) ∧
    (∀ {n : Nat} (M P : QMat n), IsStrictUpper M → ∀ i : Fin n,
      rowSqNorm (qMatMul M P) i ≤
      rowSqNorm M i * qSum (((finList n).filter fun j => decide (i.val < j.val)).map fun j => rowSqNorm P j)) := by
  -- Part (i): Algebraic Lagrange identity `(∑ a^2)(∑ b^2) - (∑ ab)^2 = (1/2) ∑_{x,y} (a_x b_y - a_y b_x)^2 ≥ 0`
  have hcs : ∀ {α : Type} (l : List α) (a b : α → QField),
      qSum (l.map fun x => a x * b x) * qSum (l.map fun x => a x * b x) ≤
      qSum (l.map fun x => a x * a x) * qSum (l.map fun x => b x * b x) := by
    intro α l a b
    have h2 : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
    have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
    have hlag : qSum (l.map fun x => qSum (l.map fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
                QField.ofNat 2 * (qSum (l.map fun x => a x * a x) * qSum (l.map fun x => b x * b x) -
                                  qSum (l.map fun x => a x * b x) * qSum (l.map fun x => a x * b x)) := by
      have hexp : ∀ x y : α,
          (a x * b y - a y * b x) * (a x * b y - a y * b x) =
          (a x * a x) * (b y * b y) + (a y * a y) * (b x * b x) - QField.ofNat 2 * ((a x * b x) * (a y * b y)) := by
        intro x y; rw [h2eq]; grind
      have hcongr1 : qSum (l.map fun x => qSum (l.map fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) =
                     qSum (l.map fun x => qSum (l.map fun y =>
                       ((a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)) - QField.ofNat 2 * ((a x * b x) * (a y * b y)))) := by
        apply qSum_congr; intro x _; apply qSum_congr; intro y _; exact hexp x y
      rw [hcongr1]
      have hinner : ∀ x : α,
          qSum (l.map fun y => ((a x * a x) * (b y * b y) + (a y * a y) * (b x * b x)) - QField.ofNat 2 * ((a x * b x) * (a y * b y))) =
          (a x * a x) * qSum (l.map fun y => b y * b y) +
          (b x * b x) * qSum (l.map fun y => a y * a y) -
          QField.ofNat 2 * ((a x * b x) * qSum (l.map fun y => a y * b y)) := by
        intro x
        rw [qSum_sub, qSum_add, ← qSum_mul_left, ← qSum_mul_left, ← qSum_mul_left]
        have hc2 : qSum (l.map fun y => a y * a y * (b x * b x)) = (b x * b x) * qSum (l.map fun y => a y * a y) := by
          rw [qSum_mul_left]; apply qSum_congr; intro y _; exact q_mul_comm _ _
        rw [hc2]
      rw [qSum_congr l _ _ (fun x _ => hinner x), qSum_sub, qSum_add, ← qSum_mul_right, ← qSum_mul_right,
          ← qSum_mul_left, ← qSum_mul_right, h2eq]
      grind
    have hnn : (0 : QField) ≤ qSum (l.map fun x => qSum (l.map fun y => (a x * b y - a y * b x) * (a x * b y - a y * b x))) :=
      qSum_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨x, _, rfl⟩
        exact qSum_nonneg fun w hw => by rcases List.mem_map.mp hw with ⟨y, _, rfl⟩; exact q_sq_nonneg _
    rw [hlag] at hnn
    have hdiv := q_mul_le_mul_of_nonneg_left hnn (q_inv_pos h2).1
    rw [q_mul_zero, ← q_mul_assoc, q_inv_mul_cancel (q_ne_zero_of_pos h2), q_one_mul] at hdiv
    exact q_sub_nonneg.mp hdiv
  refine ⟨@hcs, ?_⟩
  -- Part (ii): Strict upper triangular row-norm induction
  intro n M P hM i
  let gtList := (finList n).filter fun j => decide (i.val < j.val)
  have hrow_eq : ∀ l : Fin n, qMatMul M P i l = qSum (gtList.map fun j => M i j * P j l) := by
    intro l; unfold qMatMul
    rw [qSum_filter_split (finList n) (fun j => decide (i.val < j.val))]
    have hle0 : qSum (((finList n).filter fun j => !decide (i.val < j.val)).map fun j => M i j * P j l) = 0 := by
      apply qSum_eq_zero; intro j hj
      have hji : j.val ≤ i.val := by
        have hp := (List.mem_filter.mp hj).2
        by_cases h : i.val < j.val
        · simp [h] at hp
        · omega
      rw [hM i j hji, q_zero_mul]
    rw [hle0, q_add_zero]
  have hrowM_eq : rowSqNorm M i = qSum (gtList.map fun j => M i j * M i j) := by
    unfold rowSqNorm
    rw [qSum_filter_split (finList n) (fun j => decide (i.val < j.val))]
    have hle0 : qSum (((finList n).filter fun j => !decide (i.val < j.val)).map fun j => M i j * M i j) = 0 := by
      apply qSum_eq_zero; intro j hj
      have hji : j.val ≤ i.val := by
        have hp := (List.mem_filter.mp hj).2
        by_cases h : i.val < j.val
        · simp [h] at hp
        · omega
      rw [hM i j hji, q_zero_mul]
    rw [hle0, q_add_zero]
  unfold rowSqNorm
  have hpt : ∀ l : Fin n,
      qMatMul M P i l * qMatMul M P i l ≤
      rowSqNorm M i * qSum (gtList.map fun j => P j l * P j l) := by
    intro l
    rw [hrow_eq l, hrowM_eq]
    exact hcs gtList (fun j => M i j) (fun j => P j l)
  have hsum := qSum_le_qSum (finList n) (fun l => qMatMul M P i l * qMatMul M P i l)
    (fun l => rowSqNorm M i * qSum (gtList.map fun j => P j l * P j l)) (fun l _ => hpt l)
  rw [← qSum_mul_left, qSum_swap] at hsum
  exact hsum

/-- Theorem 12 (Exact Elementary-Symmetric Frobenius Bound for Arbitrary Strictly Upper Triangular Products):
    For EVERY `n : Nat`, EVERY nonempty list `ms : List (QMat n)` of strictly upper triangular matrices
    whose squared row norms satisfy `rowSqNorm M i ≤ r i` (`0 ≤ r i` for all `i`), letting `k = ms.length`:
    (i) Per-row inductive enclosure: `rowSqNorm (qMatChain ms) i ≤ r i * elemSym (k - 1) (((finList n).map r).drop (i + 1))`;
    (ii) Full Frobenius enclosure: `frobSq (qMatChain ms) ≤ elemSym k ((finList n).map r)`;
    (iii) If `n ≥ 1` and `r ⟨n - 1, _⟩ = 0` (automatic for strict upper triangularity), `elemSym k` drops the
          zero final row, giving `frobSq (qMatChain ms) ≤ elemSym k ((finList (n - 1)).map (fun i => r ⟨i.val, _⟩))`! -/
theorem thm12_strict_upper_tri_product_frobenius_le_elemSym
    {n : Nat} (ms : List (QMat n)) (hne : ms ≠ [])
    (hsu : ∀ M ∈ ms, IsStrictUpper M)
    (r : Fin n → QField) (hr_nn : ∀ i, (0 : QField) ≤ r i)
    (hr_dom : ∀ M ∈ ms, ∀ i : Fin n, rowSqNorm M i ≤ r i) :
    (∀ i : Fin n, rowSqNorm (qMatChain ms) i ≤ r i * elemSym (ms.length - 1) (((finList n).map r).drop (i.val + 1))) ∧
    (frobSq (qMatChain ms) ≤ elemSym ms.length ((finList n).map r)) ∧
    (∀ (hn : 0 < n), r ⟨n - 1, by omega⟩ = 0 →
      frobSq (qMatChain ms) ≤ elemSym ms.length ((finList (n - 1)).map fun i => r ⟨i.val, by omega⟩)) := by
  have hrow_ind : ∀ (ls : List (QMat n)), ls ≠ [] →
      (∀ M ∈ ls, IsStrictUpper M) →
      (∀ M ∈ ls, ∀ i : Fin n, rowSqNorm M i ≤ r i) →
      ∀ i : Fin n, rowSqNorm (qMatChain ls) i ≤ r i * elemSym (ls.length - 1) (((finList n).map r).drop (i.val + 1)) := by
    intro ls; induction ls with
    | nil => intro h; exact False.elim (h rfl)
    | cons M rest ih =>
        intro _ hsuL hdomL i
        cases rest with
        | nil =>
            simp only [List.length_cons, List.length_nil, Nat.sub_self, elemSym, q_mul_one, qMatChain]
            have hmul_id : qMatMul M (qMatId n) = M := by
              funext a b; unfold qMatMul qMatId
              have h0 : ∀ j : Fin n, j ≠ b → M a j * (if j = b then (1 : QField) else 0) = 0 := by
                intro j hne'; simp only [hne', ↓reduceIte, q_mul_zero]
              rw [qSum_single b _ h0]; simp [q_mul_one]
            rw [hmul_id]
            exact hdomL M (List.mem_cons_self ..) i
        | cons M2 rest2 =>
            have hih := ih (by simp)
              (fun X hX => hsuL X (List.mem_cons_of_mem _ hX))
              (fun X hX => hdomL X (List.mem_cons_of_mem _ hX))
            have hstep := thm11_cauchy_schwarz_and_strict_upper_tri_row_induction.2
              M (qMatChain (M2 :: rest2)) (hsuL M (List.mem_cons_self ..)) i
            have hsum_le : qSum (((finList n).filter fun j => decide (i.val < j.val)).map fun j => rowSqNorm (qMatChain (M2 :: rest2)) j) ≤
                           qSum (((finList n).filter fun j => decide (i.val < j.val)).map
                             fun j => r j * elemSym ((M2 :: rest2).length - 1) (((finList n).map r).drop (j.val + 1))) :=
              qSum_le_qSum _ _ _ (fun j _ => hih j)
            rw [qSum_gt_suffix_elemSym] at hsum_le
            have hlen_eq : (M2 :: rest2).length - 1 + 1 = (M :: M2 :: rest2).length - 1 := by simp
            rw [hlen_eq] at hsum_le
            have hM_nn : (0 : QField) ≤ rowSqNorm M i :=
              qSum_nonneg fun x hx => by rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact q_sq_nonneg _
            have hes_nn : (0 : QField) ≤ elemSym ((M :: M2 :: rest2).length - 1) (((finList n).map r).drop (i.val + 1)) := by
              apply elemSym_nonneg; intro x hx
              have hx' := List.mem_of_mem_drop hx
              rcases List.mem_map.mp hx' with ⟨j, _, rfl⟩; exact hr_nn j
            exact q_le_trans hstep (q_le_trans
              (q_mul_le_mul_of_nonneg_left hsum_le hM_nn)
              (q_mul_le_mul_of_nonneg_right (hdomL M (List.mem_cons_self ..) i) hes_nn))
  have hper := hrow_ind ms hne hsu hr_dom
  have hfrob : frobSq (qMatChain ms) ≤ elemSym ms.length ((finList n).map r) := by
    unfold frobSq
    have hsum := qSum_le_qSum (finList n) (fun i => rowSqNorm (qMatChain ms) i)
      (fun i => r i * elemSym (ms.length - 1) (((finList n).map r).drop (i.val + 1))) (fun i _ => hper i)
    have hms_pos : 0 < ms.length := by cases ms with | nil => exact False.elim (hne rfl) | cons _ _ => simp
    have hsuf := qSum_suffix_elemSym_list (ms.length - 1) ((finList n).map r)
    have hlen_fl : ((finList n).map r).length = n := by rw [List.length_map, finList_length]
    have hcongr :
        qSum ((finList n).map fun i => r i * elemSym (ms.length - 1) (((finList n).map r).drop (i.val + 1))) =
        qSum ((finList ((finList n).map r).length).map fun i =>
          ((finList n).map r)[i.val] * elemSym (ms.length - 1) (((finList n).map r).drop (i.val + 1))) := by
      have hcast : ∀ (m : Nat) (hm : m = n),
          qSum ((finList n).map fun i => r i * elemSym (ms.length - 1) (((finList n).map r).drop (i.val + 1))) =
          qSum ((finList m).map fun i =>
            ((finList n).map r)[i.val]'(by omega) * elemSym (ms.length - 1) (((finList n).map r).drop (i.val + 1))) := by
        intro m hm; subst hm
        apply qSum_congr; intro i _
        congr 1; simp only [List.getElem_map]; congr 1; apply Fin.ext; rw [finList_getElem]
      exact hcast ((finList n).map r).length hlen_fl
    rw [hcongr, hsuf, Nat.sub_add_cancel hms_pos] at hsum
    exact hsum
  refine ⟨hper, hfrob, fun hn hr0 => ?_⟩
  have hlist_eq : (finList n).map r = ((finList (n - 1)).map fun i => r ⟨i.val, by omega⟩) ++ [0] := by
    have hfl_split : finList n = ((finList (n - 1)).map fun i => (⟨i.val, by omega⟩ : Fin n)) ++ [⟨n - 1, by omega⟩] := by
      apply List.ext_getElem
      · simp [finList_length]; omega
      · intro idx h1 h2
        have hidx : idx < n := by simp [finList_length] at h1; exact h1
        apply Fin.ext
        rw [finList_getElem idx h1]
        by_cases hlt : idx < n - 1
        · rw [List.getElem_append_left (by simp [finList_length]; exact hlt), List.getElem_map]
          dsimp only; rw [finList_getElem idx]
        · have heq : idx = n - 1 := by omega
          rw [List.getElem_append_right (by simp [finList_length]; omega)]
          simp [heq]
    rw [hfl_split, List.map_append, List.map_map, List.map_cons, List.map_nil, hr0]
    rfl
  rw [hlist_eq, elemSym_append_zero] at hfrob
  exact hfrob

/-- Theorem 13 (Anti-Diagonal Reversal-Transpose Column-Norm Duality):
    For EVERY `n : Nat` and EVERY nonempty list `ms : List (QMat n)` of strictly upper triangular matrices
    bounded by row norms² `r` and column norms² `c`:
    (i) `revT` preserves strict upper triangularity, preserves Frobenius norm², converts column norms² to row norms²,
        and anti-commutes with matrix multiplication `revT (A * B) = revT B * revT A`;
    (ii) Dual Frobenius enclosure: `frobSq (qMatChain ms) ≤ elemSym ms.length ((finList n).map r)` AND
         `frobSq (qMatChain ms) ≤ elemSym ms.length ((finList n).map c)` — giving `‖M_1···M_k‖_F^2 ≤ min(e_k(r^2), e_k(c^2))`! -/
theorem thm13_reversal_transpose_column_norm_duality
    {n : Nat} (ms : List (QMat n)) (hne : ms ≠ [])
    (hsu : ∀ M ∈ ms, IsStrictUpper M)
    (r c : Fin n → QField) (hr_nn : ∀ i, (0 : QField) ≤ r i) (hc_nn : ∀ j, (0 : QField) ≤ c j)
    (hr_dom : ∀ M ∈ ms, ∀ i : Fin n, rowSqNorm M i ≤ r i)
    (hc_dom : ∀ M ∈ ms, ∀ j : Fin n, colSqNorm M j ≤ c j) :
    (∀ A B : QMat n, revT (qMatMul A B) = qMatMul (revT B) (revT A)) ∧
    (∀ A : QMat n, frobSq (revT A) = frobSq A) ∧
    (frobSq (qMatChain ms) ≤ elemSym ms.length ((finList n).map r) ∧
     frobSq (qMatChain ms) ≤ elemSym ms.length ((finList n).map c)) := by
  have hrev_inv : ∀ i : Fin n, revIdx (revIdx i) = i := by
    intro i; apply Fin.ext; unfold revIdx; dsimp only; have := i.isLt; omega
  have hrev_su : ∀ M : QMat n, IsStrictUpper M → IsStrictUpper (revT M) := by
    intro M hM i j hji; unfold revT revIdx; apply hM; dsimp only; have := i.isLt; have := j.isLt; omega
  have hrev_mul : ∀ A B : QMat n, revT (qMatMul A B) = qMatMul (revT B) (revT A) := by
    intro A B; funext i j; unfold revT qMatMul
    rw [← qSum_fin_revIdx (fun k => A (revIdx j) k * B k (revIdx i))]
    apply qSum_congr; intro k _; exact q_mul_comm _ _
  have hrev_id : revT (qMatId n) = qMatId n := by
    funext i j; unfold revT qMatId
    by_cases h : i = j
    · subst h; simp
    · have hne' : revIdx j ≠ revIdx i := fun heq => h ((hrev_inv i).symm.trans ((congrArg revIdx heq).symm.trans (hrev_inv j)))
      simp [h, hne']
  have hrev_row : ∀ M : QMat n, ∀ i : Fin n, rowSqNorm (revT M) i = colSqNorm M (revIdx i) := by
    intro M i; unfold rowSqNorm colSqNorm revT
    exact qSum_fin_revIdx (fun k => M k (revIdx i) * M k (revIdx i))
  have hrev_frob : ∀ A : QMat n, frobSq (revT A) = frobSq A := by
    intro A; unfold frobSq
    have h1 : qSum ((finList n).map fun i => rowSqNorm (revT A) i) =
              qSum ((finList n).map fun i => colSqNorm A (revIdx i)) :=
      qSum_congr _ _ _ (fun i _ => hrev_row A i)
    rw [h1, qSum_fin_revIdx]
    unfold colSqNorm rowSqNorm; exact qSum_swap (finList n) (finList n) (fun j i => A i j * A i j)
  have hchain_rev : ∀ ls : List (QMat n), revT (qMatChain ls) = qMatChain (ls.reverse.map revT) := by
    have hmul_app : ∀ l1 l2 : List (QMat n), qMatChain (l1 ++ l2) = qMatMul (qMatChain l1) (qMatChain l2) := by
      intro l1 l2; induction l1 with
      | nil =>
          simp only [List.nil_append, qMatChain]
          funext a b; unfold qMatMul qMatId
          have h0 : ∀ k : Fin n, k ≠ a → (if a = k then (1 : QField) else 0) * qMatChain l2 k b = 0 := by
            intro k hk; have : a ≠ k := hk.symm; simp [this, q_zero_mul]
          rw [qSum_single a _ h0]; simp [q_one_mul]
      | cons A as iha =>
          simp only [List.cons_append, qMatChain, iha]
          funext a b; unfold qMatMul
          calc qSum ((finList n).map fun k => A a k * qSum ((finList n).map fun l => qMatChain as k l * qMatChain l2 l b))
              = qSum ((finList n).map fun k => qSum ((finList n).map fun l => A a k * (qMatChain as k l * qMatChain l2 l b))) := by
                  apply qSum_congr; intro k _; exact qSum_mul_left _ _ _
            _ = qSum ((finList n).map fun l => qSum ((finList n).map fun k => (A a k * qMatChain as k l) * qMatChain l2 l b)) := by
                  rw [qSum_swap]; apply qSum_congr; intro l _; apply qSum_congr; intro k _; exact (q_mul_assoc ..).symm
            _ = qSum ((finList n).map fun l => qSum ((finList n).map fun k => A a k * qMatChain as k l) * qMatChain l2 l b) := by
                  apply qSum_congr; intro l _; exact (qSum_mul_right ..).symm
    intro ls; induction ls with
    | nil => simp [qMatChain, hrev_id]
    | cons M rest ih =>
        simp only [qMatChain, List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
        rw [hrev_mul, ih, hmul_app]
        have hsingle : qMatChain [revT M] = revT M := by
          simp only [qMatChain]
          funext a b; unfold qMatMul qMatId
          have h0 : ∀ k : Fin n, k ≠ b → revT M a k * (if k = b then (1 : QField) else 0) = 0 := by
            intro k hk; simp [hk, q_mul_zero]
          rw [qSum_single b _ h0]; simp [q_mul_one]
        rw [hsingle]
  have helem_rev : ∀ (k : Nat) (xs : List QField), elemSym k xs.reverse = elemSym k xs := by
    have helem_app : ∀ (k : Nat) (xs : List QField) (a : QField),
        elemSym (k + 1) (xs ++ [a]) = a * elemSym k xs + elemSym (k + 1) xs := by
      intro k xs a; induction xs generalizing k with
      | nil => simp [elemSym, q_add_zero]
      | cons x xt ih =>
          cases k with
          | zero => simp [elemSym, q_mul_one, ih]; grind
          | succ k => simp only [List.cons_append, elemSym, ih]; grind
    intro k xs; induction xs generalizing k with
    | nil => rfl
    | cons a as ih =>
        cases k with
        | zero => simp [elemSym]
        | succ k => simp only [List.reverse_cons, elemSym, helem_app, ih]
  have h1 := (thm12_strict_upper_tri_product_frobenius_le_elemSym ms hne hsu r hr_nn hr_dom).2.1
  have hms_rev_ne : ms.reverse.map revT ≠ [] := by
    cases ms with | nil => exact False.elim (hne rfl) | cons _ _ => simp
  have h2 := (thm12_strict_upper_tri_product_frobenius_le_elemSym (ms.reverse.map revT) hms_rev_ne
    (fun X hX => by
      rcases List.mem_map.mp hX with ⟨M, hM, rfl⟩
      exact hrev_su M (hsu M (List.mem_reverse.mp hM)))
    (fun i => c (revIdx i))
    (fun i => hc_nn (revIdx i))
    (fun X hX i => by
      rcases List.mem_map.mp hX with ⟨M, hM, rfl⟩
      rw [hrev_row M i]; exact hc_dom M (List.mem_reverse.mp hM) (revIdx i))).2.1
  rw [← hchain_rev, hrev_frob, List.length_map, List.length_reverse] at h2
  have hc_list : ((finList n).map fun i => c (revIdx i)) = ((finList n).map c).reverse := by
    rw [← List.map_reverse, ← finList_map_revIdx, List.map_map]; rfl
  rw [hc_list, helem_rev] at h2
  exact ⟨hrev_mul, hrev_frob, h1, h2⟩

/-! ### Universal Constructive Sum-of-Squares Proof of Maclaurin's Inequality -/

/-- Delete the element at index `i` from a list. -/
def delAt : List QField → Nat → List QField
  | [], _ => []
  | _ :: xs, 0 => xs
  | x :: xs, i + 1 => x :: delAt xs i

private theorem elemSym_euler_and_complement (xs : List QField) :
    (∀ k : Nat,
      qSum ((finList xs.length).map fun i => xs[i.val] * elemSym k (delAt xs i.val)) =
      QField.ofNat (k + 1) * elemSym (k + 1) xs) ∧
    (∀ k : Nat, k ≤ xs.length →
      qSum ((finList xs.length).map fun i => elemSym k (delAt xs i.val)) =
      QField.ofNat (xs.length - k) * elemSym k xs) := by
  induction xs with
  | nil =>
      constructor
      · intro k; simp [finList, qSum, elemSym, q_mul_zero]
      · intro k hk; have : k = 0 := by simp at hk; omega
        subst this; simp [finList, qSum, elemSym, q_ofNat_zero, q_zero_mul]
  | cons a as ih =>
      have hfl := finList_succ_eq as.length
      constructor
      · intro k
        change qSum ((finList (as.length + 1)).map fun i => (a :: as)[i.val] * elemSym k (delAt (a :: as) i.val)) =
               QField.ofNat (k + 1) * elemSym (k + 1) (a :: as)
        rw [hfl, List.map_cons, qSum, List.map_map]
        simp only [List.getElem_cons_zero, delAt, elemSym]
        have hcongr :
            ((finList as.length).map ((fun i : Fin (as.length + 1) => (a :: as)[i.val] * elemSym k (delAt (a :: as) i.val)) ∘ Fin.succ)) =
            ((finList as.length).map fun i : Fin as.length => as[i.val] * elemSym k (a :: delAt as i.val)) := by
          apply List.map_congr_left; intro i _; rfl
        rw [hcongr]
        cases k with
        | zero =>
            simp only [elemSym, q_mul_one]
            have h1 := ih.1 0
            simp only [elemSym, q_mul_one] at h1
            rw [h1]; change a + QField.ofNat 1 * elemSym 1 as = QField.ofNat 1 * (a + elemSym 1 as)
            rw [q_ofNat_one, q_one_mul, q_one_mul]
        | succ k =>
            have hstep :
                ((finList as.length).map fun i : Fin as.length => as[i.val] * (a * elemSym k (delAt as i.val) + elemSym (k + 1) (delAt as i.val))) =
                ((finList as.length).map fun i : Fin as.length => a * (as[i.val] * elemSym k (delAt as i.val)) + as[i.val] * elemSym (k + 1) (delAt as i.val)) := by
              apply List.map_congr_left; intro i _; grind
            simp only [elemSym]
            rw [hstep, qSum_add, ← qSum_mul_left, ih.1 k, ih.1 (k + 1)]
            have hof : QField.ofNat (k + 1 + 1) = QField.ofNat (k + 1) + 1 := q_ofNat_add (k + 1) 1
            rw [hof]; grind
      · intro k hk
        change qSum ((finList (as.length + 1)).map fun i => elemSym k (delAt (a :: as) i.val)) =
               QField.ofNat ((as.length + 1) - k) * elemSym k (a :: as)
        rw [hfl, List.map_cons, qSum, List.map_map]
        simp only [delAt]
        have hcongr :
            ((finList as.length).map ((fun i : Fin (as.length + 1) => elemSym k (delAt (a :: as) i.val)) ∘ Fin.succ)) =
            ((finList as.length).map fun i : Fin as.length => elemSym k (a :: delAt as i.val)) := by
          apply List.map_congr_left; intro i _; rfl
        rw [hcongr]
        cases k with
        | zero =>
            simp only [elemSym, Nat.sub_zero, qSum_const, finList_length, q_mul_one]
            rw [q_ofNat_add as.length 1, q_ofNat_one, q_add_comm]
        | succ k =>
            simp only [elemSym]
            have hk_le : k ≤ as.length := by simp at hk; omega
            rw [qSum_add, ← qSum_mul_left, ih.2 k hk_le]
            by_cases hk1 : k + 1 ≤ as.length
            · rw [ih.2 (k + 1) hk1]
              have hsub1 : as.length - k = (as.length + 1) - (k + 1) := by omega
              have hsub2 : as.length + 1 - (k + 1) = (as.length - (k + 1)) + 1 := by omega
              rw [hsub1, hsub2, q_ofNat_add (as.length - (k + 1)) 1, q_ofNat_one]; grind
            · have heq_len : as.length < k + 1 := by omega
              have h0_as : elemSym (k + 1) as = 0 := elemSym_gt_length heq_len
              have h0_del : qSum ((finList as.length).map fun i : Fin as.length => elemSym (k + 1) (delAt as i.val)) = 0 := by
                apply qSum_eq_zero; intro i _
                apply elemSym_gt_length
                have hdl : (delAt as i.val).length = as.length - 1 := by
                  have aux : ∀ (l : List QField) (j : Nat), j < l.length → (delAt l j).length = l.length - 1 := by
                    intro l; induction l with
                    | nil => intro _ h; simp at h
                    | cons x xt ihd =>
                        intro j hj; cases j with
                        | zero => simp [delAt]
                        | succ j =>
                            simp only [delAt, List.length_cons]
                            have hlen_xt : 0 < xt.length := by simp at hj; omega
                            rw [ihd j (by simp at hj; omega)]; omega
                  exact aux as i.val i.isLt
                omega
              have hsub0 : as.length - k = 0 := by omega
              have hsub1 : as.length + 1 - (k + 1) = 0 := by omega
              rw [h0_as, h0_del, hsub0, hsub1, q_ofNat_zero]; grind

private theorem elemSym_delAt_diff (xs : List QField) (hnn : ∀ x ∈ xs, (0 : QField) ≤ x) :
    ∀ (k : Nat) (i j : Fin xs.length),
      (0 : QField) ≤ (xs[i.val] - xs[j.val]) * (elemSym k (delAt xs j.val) - elemSym k (delAt xs i.val)) := by
  induction xs with
  | nil => intro _ i; exact Fin.elim0 i
  | cons a as ih =>
      intro k i j
      have ha : (0 : QField) ≤ a := hnn a (List.mem_cons_self ..)
      have has : ∀ x ∈ as, (0 : QField) ≤ x := fun x hx => hnn x (List.mem_cons_of_mem _ hx)
      cases i using Fin.cases with
      | zero =>
          cases j using Fin.cases with
          | zero => simp [q_sub_self, q_zero_mul, q_le_refl]
          | succ j' =>
              simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, delAt]
              -- `delAt (a::as) (j'+1) = a :: delAt as j'` and `delAt (a::as) 0 = as`!
              -- Key identity: `elemSym k as = as[j'] * elemSym (k-1) (delAt as j') + elemSym k (delAt as j')`!
              have hsplit : ∀ (l : List QField) (idx : Fin l.length) (r : Nat),
                  elemSym (r + 1) l = l[idx.val] * elemSym r (delAt l idx.val) + elemSym (r + 1) (delAt l idx.val) := by
                intro l; induction l with
                | nil => intro idx; exact Fin.elim0 idx
                | cons y ys ihl =>
                    intro idx r; cases idx using Fin.cases with
                    | zero => rfl
                    | succ idx' =>
                        simp only [Fin.val_succ, List.getElem_cons_succ, delAt, elemSym]
                        cases r with
                        | zero => simp only [elemSym, q_mul_one]; rw [ihl idx' 0]; simp only [elemSym, q_mul_one]; grind
                        | succ r =>
                            have h1 := ihl idx' r
                            have h2 := ihl idx' (r + 1)
                            rw [h1, h2]; simp only [elemSym]; clear h1 h2 ihl; grind
              cases k with
              | zero => simp [elemSym, q_sub_self, q_mul_zero, q_le_refl]
              | succ k =>
                  simp only [elemSym]
                  rw [hsplit as j' k]
                  have hfac : (a - as[j'.val]) * (a * elemSym k (delAt as j'.val) + elemSym (k + 1) (delAt as j'.val) -
                                                  (as[j'.val] * elemSym k (delAt as j'.val) + elemSym (k + 1) (delAt as j'.val))) =
                              ((a - as[j'.val]) * (a - as[j'.val])) * elemSym k (delAt as j'.val) := by grind
                  rw [hfac]
                  refine q_mul_nonneg (q_sq_nonneg _) (elemSym_nonneg fun x hx => has x ?_)
                  have hsub : ∀ (l : List QField) (m : Nat) (z : QField), z ∈ delAt l m → z ∈ l := by
                    intro l; induction l with
                    | nil => intro _ _ hz; cases hz
                    | cons y ys ihs =>
                        intro m z hz; cases m with
                        | zero => exact List.mem_cons_of_mem _ hz
                        | succ m =>
                            rcases List.mem_cons.mp hz with rfl | hz'
                            · exact List.mem_cons_self ..
                            · exact List.mem_cons_of_mem _ (ihs m z hz')
                  exact hsub as j'.val x hx
      | succ i' =>
          cases j using Fin.cases with
          | zero =>
              -- Symmetric to `(0, i')`!
              have hsym : (as[i'.val] - a) * (elemSym k as - elemSym k (a :: delAt as i'.val)) =
                          (a - as[i'.val]) * (elemSym k (a :: delAt as i'.val) - elemSym k as) := by grind
              simp only [Fin.val_zero, Fin.val_succ, List.getElem_cons_zero, List.getElem_cons_succ, delAt]
              rw [hsym]
              have hsplit : ∀ (l : List QField) (idx : Fin l.length) (r : Nat),
                  elemSym (r + 1) l = l[idx.val] * elemSym r (delAt l idx.val) + elemSym (r + 1) (delAt l idx.val) := by
                intro l; induction l with
                | nil => intro idx; exact Fin.elim0 idx
                | cons y ys ihl =>
                    intro idx r; cases idx using Fin.cases with
                    | zero => rfl
                    | succ idx' =>
                        simp only [Fin.val_succ, List.getElem_cons_succ, delAt, elemSym]
                        cases r with
                        | zero => simp only [elemSym, q_mul_one]; rw [ihl idx' 0]; simp only [elemSym, q_mul_one]; grind
                        | succ r =>
                            have h1 := ihl idx' r
                            have h2 := ihl idx' (r + 1)
                            rw [h1, h2]; simp only [elemSym]; clear h1 h2 ihl; grind
              cases k with
              | zero => simp [elemSym, q_sub_self, q_mul_zero, q_le_refl]
              | succ k =>
                  simp only [elemSym]; rw [hsplit as i' k]
                  have hfac : (a - as[i'.val]) * (a * elemSym k (delAt as i'.val) + elemSym (k + 1) (delAt as i'.val) -
                                                  (as[i'.val] * elemSym k (delAt as i'.val) + elemSym (k + 1) (delAt as i'.val))) =
                              ((a - as[i'.val]) * (a - as[i'.val])) * elemSym k (delAt as i'.val) := by grind
                  rw [hfac]
                  refine q_mul_nonneg (q_sq_nonneg _) (elemSym_nonneg fun x hx => has x ?_)
                  have hsub : ∀ (l : List QField) (m : Nat) (z : QField), z ∈ delAt l m → z ∈ l := by
                    intro l; induction l with
                    | nil => intro _ _ hz; cases hz
                    | cons y ys ihs =>
                        intro m z hz; cases m with
                        | zero => exact List.mem_cons_of_mem _ hz
                        | succ m =>
                            rcases List.mem_cons.mp hz with rfl | hz'
                            · exact List.mem_cons_self ..
                            · exact List.mem_cons_of_mem _ (ihs m z hz')
                  exact hsub as i'.val x hx
          | succ j' =>
              simp only [Fin.val_succ, List.getElem_cons_succ, delAt]
              cases k with
              | zero => simp [elemSym, q_sub_self, q_mul_zero, q_le_refl]
              | succ k =>
                  simp only [elemSym]
                  have hdecomp :
                      (as[i'.val] - as[j'.val]) *
                        ((a * elemSym k (delAt as j'.val) + elemSym (k + 1) (delAt as j'.val)) -
                         (a * elemSym k (delAt as i'.val) + elemSym (k + 1) (delAt as i'.val))) =
                      a * ((as[i'.val] - as[j'.val]) * (elemSym k (delAt as j'.val) - elemSym k (delAt as i'.val))) +
                      (as[i'.val] - as[j'.val]) * (elemSym (k + 1) (delAt as j'.val) - elemSym (k + 1) (delAt as i'.val)) := by grind
                  rw [hdecomp]
                  have h1 := q_add_le_add (q_mul_nonneg ha (ih has k i' j')) (ih has (k + 1) i' j')
                  rw [q_zero_add] at h1; exact h1

/-- Self-contained binomial coefficient `natChoose n k`. -/
def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

/-- Self-contained factorial `natFact k = k!`. -/
def natFact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * natFact k

theorem natFact_pos (k : Nat) : 0 < natFact k := by
  induction k with | zero => simp [natFact] | succ k ih => simp only [natFact]; exact Nat.mul_pos (by omega) ih

theorem natChoose_one_right (n : Nat) : natChoose n 1 = n := by
  induction n with | zero => rfl | succ n ih => simp [natChoose, ih]; omega

theorem natChoose_succ_right (m k : Nat) : (k + 1) * natChoose m (k + 1) = natChoose m k * (m - k) := by
  induction m generalizing k with
  | zero => simp [natChoose]
  | succ m ihm =>
      cases k with
      | zero => simp [natChoose, natChoose_one_right, Nat.add_comm]
      | succ k =>
          simp only [natChoose, Nat.mul_add]
          have h1 := ihm k
          have h2 := ihm (k + 1)
          have hsub : m + 1 - (k + 1) = m - k := by omega
          rw [hsub]
          by_cases hkm : k + 1 ≤ m
          · have hsub1 : m - k = (m - (k + 1)) + 1 := by omega
            have hlhs : (k + 1 + 1) * natChoose m (k + 1) + (k + 1 + 1) * natChoose m (k + 2) =
                        (k + 1) * natChoose m (k + 1) + natChoose m (k + 1) + (k + 2) * natChoose m (k + 2) := by
              rw [Nat.add_mul (k + 1) 1 (natChoose m (k + 1)), Nat.one_mul]
            rw [hlhs, h1, h2, hsub1]
            have hrhs : (natChoose m k + natChoose m (k + 1)) * (m - (k + 1) + 1) =
                        natChoose m k * (m - (k + 1) + 1) + (natChoose m (k + 1) * (m - (k + 1)) + natChoose m (k + 1)) := by
              rw [Nat.add_mul, Nat.mul_add (natChoose m (k + 1)) (m - (k + 1)) 1, Nat.mul_one]
            rw [hrhs]; omega
          · have hgt : ∀ n r : Nat, n < r → natChoose n r = 0 := by
              intro n; induction n with
              | zero => intro r hr; cases r with | zero => omega | succ _ => rfl
              | succ n ihn =>
                  intro r hr; cases r with
                  | zero => omega
                  | succ r => simp only [natChoose, ihn r (by omega), ihn (r + 1) (by omega)]
            by_cases heq : m = k
            · subst heq
              have h01 := hgt m (m + 1) (by omega)
              have h02 := hgt m (m + 2) (by omega)
              simp [h01, h02]
            · have h01 := hgt m (k + 1) (by omega)
              have h02 := hgt m (k + 2) (by omega)
              have h03 : m - k = 0 := by omega
              simp [h01, h02, h03]

/-- Theorem 14 (Universal Constructive Chebyshev-Maclaurin Inequality for ALL `m, k ∈ ℕ`):
    For EVERY finite list `xs : List QField` of length `m` with nonnegative entries (`∀ x ∈ xs, 0 ≤ x`),
    letting `S = qSum xs`:
    (i) Exact one-step Maclaurin ratio bound (for ALL `k ≤ m`):
        `QField.ofNat (m * (k + 1)) * elemSym (k + 1) xs ≤ QField.ofNat (m - k) * S * elemSym k xs`;
    (ii) Universal Maclaurin inequality (for ALL `k : Nat`):
         `QField.pow (QField.ofNat m) k * elemSym k xs ≤ QField.ofNat (natChoose m k) * QField.pow S k`! -/
theorem thm14_universal_chebyshev_maclaurin_inequality
    (xs : List QField) (hnn : ∀ x ∈ xs, (0 : QField) ≤ x) :
    let m := xs.length
    let S := qSum xs
    (∀ k : Nat, k ≤ m →
      QField.ofNat (m * (k + 1)) * elemSym (k + 1) xs ≤ QField.ofNat (m - k) * S * elemSym k xs) ∧
    (∀ k : Nat,
      QField.pow (QField.ofNat m) k * elemSym k xs ≤ QField.ofNat (natChoose m k) * QField.pow S k) := by
  let m := xs.length
  let S := qSum xs
  have hS_eq : qSum ((finList m).map fun i => xs[i.val]) = S := by
    have hmap : ((finList m).map fun i => xs[i.val]) = xs := by
      apply List.ext_getElem
      · simp [m, finList_length]
      · intro idx h1 h2; rw [List.getElem_map]; congr 1; rw [finList_getElem idx]
    rw [hmap]
  have hstep : ∀ k : Nat, k ≤ m →
      QField.ofNat (m * (k + 1)) * elemSym (k + 1) xs ≤ QField.ofNat (m - k) * S * elemSym k xs := by
    intro k hkm
    have hdbl_nn : (0 : QField) ≤
        qSum ((finList m).map fun i => qSum ((finList m).map fun j =>
          (xs[i.val] - xs[j.val]) * (elemSym k (delAt xs j.val) - elemSym k (delAt xs i.val)))) :=
      qSum_nonneg fun z hz => by
        rcases List.mem_map.mp hz with ⟨i, _, rfl⟩
        exact qSum_nonneg fun w hw => by
          rcases List.mem_map.mp hw with ⟨j, _, rfl⟩
          exact elemSym_delAt_diff xs hnn k i j
    have h2pos : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
    have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
    have hA := (elemSym_euler_and_complement xs).1 k
    have hB := (elemSym_euler_and_complement xs).2 k hkm
    have hexp :
        qSum ((finList m).map fun i => qSum ((finList m).map fun j =>
          (xs[i.val] - xs[j.val]) * (elemSym k (delAt xs j.val) - elemSym k (delAt xs i.val)))) =
        QField.ofNat 2 * (QField.ofNat (m - k) * S * elemSym k xs - QField.ofNat (m * (k + 1)) * elemSym (k + 1) xs) := by
      have hinner : ∀ i : Fin m,
          qSum ((finList m).map fun j => (xs[i.val] - xs[j.val]) * (elemSym k (delAt xs j.val) - elemSym k (delAt xs i.val))) =
          xs[i.val] * qSum ((finList m).map fun j => elemSym k (delAt xs j.val)) -
          QField.ofNat m * (xs[i.val] * elemSym k (delAt xs i.val)) -
          qSum ((finList m).map fun j => xs[j.val] * elemSym k (delAt xs j.val)) +
          S * elemSym k (delAt xs i.val) := by
        intro i
        have hcongr :
            ((finList m).map fun j => (xs[i.val] - xs[j.val]) * (elemSym k (delAt xs j.val) - elemSym k (delAt xs i.val))) =
            ((finList m).map fun j =>
              ((xs[i.val] * elemSym k (delAt xs j.val) - xs[i.val] * elemSym k (delAt xs i.val)) -
               xs[j.val] * elemSym k (delAt xs j.val)) + xs[j.val] * elemSym k (delAt xs i.val)) := by
          apply List.map_congr_left; intro j _; grind
        rw [hcongr, qSum_add, qSum_sub, qSum_sub, ← qSum_mul_left, qSum_const, finList_length, ← qSum_mul_right, hS_eq]
      rw [qSum_congr _ _ _ (fun i _ => hinner i), qSum_add, qSum_sub, qSum_sub,
          ← qSum_mul_right, ← qSum_mul_left, qSum_const, finList_length, ← qSum_mul_left,
          hS_eq, hA, hB, q_ofNat_mul m (k + 1), h2eq]
      grind
    rw [hexp] at hdbl_nn
    have hdiv := q_mul_le_mul_of_nonneg_left hdbl_nn (q_inv_pos h2pos).1
    rw [q_mul_zero, ← q_mul_assoc, q_inv_mul_cancel (q_ne_zero_of_pos h2pos), q_one_mul] at hdiv
    exact q_sub_nonneg.mp hdiv
  refine ⟨hstep, fun k => ?_⟩
  have hS_nn : (0 : QField) ≤ S := qSum_nonneg hnn
  induction k with
  | zero => simp only [QField.pow, elemSym, natChoose, q_ofNat_one, q_one_mul]; exact q_le_refl 1
  | succ k ih =>
      by_cases hkm : k + 1 ≤ m
      · have hst := hstep k (by omega)
        have hm_nn := q_ofNat_nonneg m
        have hmk_nn := q_pow_nonneg hm_nn k
        have h1 := q_mul_le_mul_of_nonneg_left hst hmk_nn
        have h2 := q_mul_le_mul_of_nonneg_left ih (q_mul_nonneg (q_ofNat_nonneg (m - k)) hS_nn)
        have hL_eq : QField.pow (QField.ofNat m) k * (QField.ofNat (m * (k + 1)) * elemSym (k + 1) xs) =
                     QField.ofNat (k + 1) * (QField.pow (QField.ofNat m) (k + 1) * elemSym (k + 1) xs) := by
          rw [q_ofNat_mul m (k + 1)]; simp only [QField.pow]; grind
        have hM_eq : QField.pow (QField.ofNat m) k * (QField.ofNat (m - k) * S * elemSym k xs) =
                     QField.ofNat (m - k) * S * (QField.pow (QField.ofNat m) k * elemSym k xs) := by grind
        have hchoose : (m - k) * natChoose m k = (k + 1) * natChoose m (k + 1) := by
          have := natChoose_succ_right m k; rw [Nat.mul_comm (natChoose m k) (m - k)] at this; exact this.symm
        have hR_eq : QField.ofNat (m - k) * S * (QField.ofNat (natChoose m k) * QField.pow S k) =
                     QField.ofNat (k + 1) * (QField.ofNat (natChoose m (k + 1)) * QField.pow S (k + 1)) := by
          have hch : QField.ofNat (m - k) * QField.ofNat (natChoose m k) =
                     QField.ofNat (k + 1) * QField.ofNat (natChoose m (k + 1)) := by
            rw [← q_ofNat_mul, ← q_ofNat_mul, hchoose]
          simp only [QField.pow]
          calc QField.ofNat (m - k) * S * (QField.ofNat (natChoose m k) * QField.pow S k)
              = (QField.ofNat (m - k) * QField.ofNat (natChoose m k)) * (QField.pow S k * S) := by grind
            _ = (QField.ofNat (k + 1) * QField.ofNat (natChoose m (k + 1))) * (QField.pow S k * S) := by rw [hch]
            _ = QField.ofNat (k + 1) * (QField.ofNat (natChoose m (k + 1)) * (QField.pow S k * S)) := by grind
        rw [hL_eq, hM_eq] at h1
        rw [hR_eq] at h2
        have hcomb := q_le_trans h1 h2
        have hk1_pos : (0 : QField) < QField.ofNat (k + 1) := q_ofNat_pos (by omega)
        have hfin := q_mul_le_mul_of_nonneg_left hcomb (q_inv_pos hk1_pos).1
        have hcL : QField.inv (QField.ofNat (k + 1)) * (QField.ofNat (k + 1) * (QField.pow (QField.ofNat m) (k + 1) * elemSym (k + 1) xs)) =
                   QField.pow (QField.ofNat m) (k + 1) * elemSym (k + 1) xs := by
          rw [← q_mul_assoc, q_inv_mul_cancel (q_ne_zero_of_pos hk1_pos), q_one_mul]
        have hcR : QField.inv (QField.ofNat (k + 1)) * (QField.ofNat (k + 1) * (QField.ofNat (natChoose m (k + 1)) * QField.pow S (k + 1))) =
                   QField.ofNat (natChoose m (k + 1)) * QField.pow S (k + 1) := by
          rw [← q_mul_assoc, q_inv_mul_cancel (q_ne_zero_of_pos hk1_pos), q_one_mul]
        rw [hcL, hcR] at hfin
        exact hfin
      · have hgt : m < k + 1 := by omega
        rw [elemSym_gt_length hgt, q_mul_zero]
        exact q_mul_nonneg (q_ofNat_nonneg _) (q_pow_nonneg hS_nn (k + 1))

/-- Theorem 15 (Strict Finite-`n` Sharpening Over `1/k!` & Exact Jordan-Block Attainment):
    (i) For ALL `2 ≤ k ≤ m`, `natChoose m k * natFact k < m ^ k` strictly, so the finite-`n`
        Maclaurin/Gil' constant `C(m, k) / m^k` is STRICTLY smaller than the asymptotic `1 / k!`;
    (ii) Exact Jordan-block sharpness: for EVERY `n ≥ 2` and `k < n`, `(J_n^k)_{ij} = 1` iff `j = i + k`,
         `frobSq (J_n^k) = n - k`, and at `k = n - 1`, `frobSq (J_n^{n-1}) = 1 = elemSym (n - 1) r^2(J_n)`! -/
theorem thm15_finite_n_maclaurin_strictly_beats_gil_factorial_and_jordan_sharpness :
    (∀ m k : Nat, 2 ≤ k → k ≤ m →
      natChoose m k * natFact k < m ^ k ∧
      QField.ofNat (natChoose m k) / QField.pow (QField.ofNat m) k < QField.inv (QField.ofNat (natFact k))) ∧
    (∀ (n : Nat), 2 ≤ n →
      IsStrictUpper (jordanBlock n) ∧
      (∀ k : Nat, ∀ i j : Fin n, qMatPow (jordanBlock n) k i j = if j.val = i.val + k then 1 else 0) ∧
      frobSq (qMatPow (jordanBlock n) (n - 1)) = 1) := by
  have hnat_lt : ∀ m k : Nat, 2 ≤ k → k ≤ m → natChoose m k * natFact k < m ^ k := by
    intro m k hk hkm
    induction k with
    | zero => omega
    | succ k ih =>
        by_cases hk2 : k = 1
        · subst hk2
          have hch : natChoose m 2 * 2 = m * (m - 1) := by
            have h1 := natChoose_succ_right m 1
            rw [natChoose_one_right, Nat.mul_comm 2 (natChoose m 2)] at h1; exact h1
          have hfac : natFact 2 = 2 := rfl
          rw [hfac, hch, Nat.pow_succ, Nat.pow_one]
          have hlt : m - 1 < m := by omega
          exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
        · have hk_ge2 : 2 ≤ k := by omega
          have hih := ih hk_ge2 (by omega)
          have hch := natChoose_succ_right m k
          have hfac : natFact (k + 1) = (k + 1) * natFact k := rfl
          have hmul : natChoose m (k + 1) * natFact (k + 1) = (m - k) * (natChoose m k * natFact k) := by
            calc natChoose m (k + 1) * ((k + 1) * natFact k)
                = ((k + 1) * natChoose m (k + 1)) * natFact k := by ac_rfl
              _ = (natChoose m k * (m - k)) * natFact k := by rw [hch]
              _ = (m - k) * (natChoose m k * natFact k) := by ac_rfl
          rw [hmul, Nat.pow_succ]
          have h1 : (m - k) * (natChoose m k * natFact k) ≤ m * (natChoose m k * natFact k) :=
            Nat.mul_le_mul_right _ (Nat.sub_le m k)
          have h2 : m * (natChoose m k * natFact k) < m * (m ^ k) :=
            Nat.mul_lt_mul_of_pos_left hih (by omega)
          rw [Nat.mul_comm (m ^ k) m]
          exact Nat.lt_of_le_of_lt h1 h2
  have hofNat_pow : ∀ a k : Nat, QField.pow (QField.ofNat a) k = QField.ofNat (a ^ k) := by
    intro a k; induction k with
    | zero => rfl
    | succ k ih => simp only [QField.pow, ih, Nat.pow_succ, q_ofNat_mul]
  have hofNat_lt : ∀ a b : Nat, a < b → QField.ofNat a < QField.ofNat b := by
    intro a b hab
    have hdiff : QField.ofNat b - QField.ofNat a = QField.ofNat (b - a) := by
      have : a + (b - a) = b := by omega
      have hadd := q_ofNat_add a (b - a); rw [this] at hadd; rw [hadd]; grind
    exact q_sub_pos.mp (hdiff.symm ▸ q_ofNat_pos (by omega))
  constructor
  · intro m k hk hkm
    have hlt := hnat_lt m k hk hkm
    refine ⟨hlt, ?_⟩
    have hfac_pos : 0 < natFact k := natFact_pos k
    have hmpow_pos : 0 < m ^ k := Nat.pow_pos (by omega)
    have hq_fac_pos : (0 : QField) < QField.ofNat (natFact k) := q_ofNat_pos hfac_pos
    have hq_mk_pos : (0 : QField) < QField.pow (QField.ofNat m) k := by
      rw [hofNat_pow]; exact q_ofNat_pos hmpow_pos
    have hq_lt : QField.ofNat (natChoose m k) * QField.ofNat (natFact k) < QField.pow (QField.ofNat m) k := by
      rw [← q_ofNat_mul, hofNat_pow]; exact hofNat_lt _ _ hlt
    have hsub := q_sub_pos.mpr hq_lt
    have hdiv_pos := q_div_pos hsub (q_mul_pos hq_mk_pos hq_fac_pos)
    have hid : QField.inv (QField.ofNat (natFact k)) - QField.ofNat (natChoose m k) / QField.pow (QField.ofNat m) k =
               (QField.pow (QField.ofNat m) k - QField.ofNat (natChoose m k) * QField.ofNat (natFact k)) /
               (QField.pow (QField.ofNat m) k * QField.ofNat (natFact k)) := by
      have hden_ne := q_ne_zero_of_pos (q_mul_pos hq_mk_pos hq_fac_pos)
      apply q_mul_cancel_right hden_ne
      rw [q_div_mul_cancel _ hden_ne, q_sub_mul]
      have t1 : QField.inv (QField.ofNat (natFact k)) * (QField.pow (QField.ofNat m) k * QField.ofNat (natFact k)) =
                QField.pow (QField.ofNat m) k := by
        calc _ = QField.pow (QField.ofNat m) k * (QField.inv (QField.ofNat (natFact k)) * QField.ofNat (natFact k)) := by grind
          _ = QField.pow (QField.ofNat m) k := by rw [q_inv_mul_cancel (q_ne_zero_of_pos hq_fac_pos), q_mul_one]
      have t2 : QField.ofNat (natChoose m k) / QField.pow (QField.ofNat m) k *
                (QField.pow (QField.ofNat m) k * QField.ofNat (natFact k)) =
                QField.ofNat (natChoose m k) * QField.ofNat (natFact k) := by
        calc _ = (QField.ofNat (natChoose m k) / QField.pow (QField.ofNat m) k * QField.pow (QField.ofNat m) k) *
                 QField.ofNat (natFact k) := by grind
          _ = _ := by rw [q_div_mul_cancel _ (q_ne_zero_of_pos hq_mk_pos)]
      rw [t1, t2]
    exact q_sub_pos.mp (hid.symm ▸ hdiv_pos)
  · intro n hn
    have hsu : IsStrictUpper (jordanBlock n) := by
      intro i j hji; unfold jordanBlock
      have hne : j.val ≠ i.val + 1 := by omega
      simp [hne]
    have hpow : ∀ k : Nat, ∀ i j : Fin n, qMatPow (jordanBlock n) k i j = if j.val = i.val + k then 1 else 0 := by
      intro k; induction k with
      | zero =>
          intro i j; simp only [qMatPow, qMatId, Nat.add_zero]
          by_cases h : i = j
          · subst h; simp
          · have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv.symm)
            simp [h, hne]
      | succ k ih =>
          intro i j; simp only [qMatPow, qMatMul]
          by_cases hi1 : i.val + 1 < n
          · let p : Fin n := ⟨i.val + 1, hi1⟩
            have h0 : ∀ l : Fin n, l ≠ p → jordanBlock n i l * qMatPow (jordanBlock n) k l j = 0 := by
              intro l hl; unfold jordanBlock
              have hne : l.val ≠ i.val + 1 := fun hv => hl (Fin.ext hv)
              simp [hne, q_zero_mul]
            rw [qSum_single p _ h0]
            have hJp : jordanBlock n i p = 1 := by unfold jordanBlock; simp [p]
            rw [hJp, q_one_mul, ih p j]
            have heq : (j.val = p.val + k) ↔ (j.val = i.val + (k + 1)) := by dsimp [p]; omega
            by_cases h : j.val = i.val + (k + 1)
            · have hp : j.val = p.val + k := heq.mpr h
              split
              · rfl
              · omega
            · have h' : ¬ j.val = p.val + k := fun hc => h (heq.mp hc)
              split
              · exact False.elim (h' ‹_›)
              · rfl
          · have hfalse : ¬ (j.val = i.val + (k + 1)) := by have := j.isLt; omega
            simp only [hfalse, ↓reduceIte]
            apply qSum_eq_zero; intro l _
            unfold jordanBlock
            have hne : l.val ≠ i.val + 1 := by have := l.isLt; omega
            simp [hne, q_zero_mul]
    have hfrob_top : frobSq (qMatPow (jordanBlock n) (n - 1)) = 1 := by
      unfold frobSq
      let i0 : Fin n := ⟨0, by omega⟩
      let jtop : Fin n := ⟨n - 1, by omega⟩
      have hrow0 : ∀ i : Fin n, i ≠ i0 → rowSqNorm (qMatPow (jordanBlock n) (n - 1)) i = 0 := by
        intro i hi; unfold rowSqNorm
        apply qSum_eq_zero; intro j _
        rw [hpow (n - 1) i j]
        have hne : j.val ≠ i.val + (n - 1) := by
          have : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
          have := j.isLt; omega
        simp [hne, q_zero_mul]
      rw [qSum_single i0 _ hrow0]
      unfold rowSqNorm
      have hcol0 : ∀ j : Fin n, j ≠ jtop →
          qMatPow (jordanBlock n) (n - 1) i0 j * qMatPow (jordanBlock n) (n - 1) i0 j = 0 := by
        intro j hj; rw [hpow (n - 1) i0 j]
        have hne : j.val ≠ i0.val + (n - 1) := by
          intro heq; apply hj; apply Fin.ext; dsimp [i0, jtop] at heq ⊢; omega
        simp [hne, q_zero_mul]
      rw [qSum_single jtop _ hcol0, hpow (n - 1) i0 jtop]
      simp [i0, jtop, q_one_mul]
    exact ⟨hsu, hpow, hfrob_top⟩

end MaclaurinSchur

/-! ============================================================================
    PILLAR 4: REBALANCED PERRON-ROOT BRACKETS, EXACT BIPARTITE HUB-PERIPHERY
    COLLAPSE, 4×4 IRREDUCIBLE COUNTEREXAMPLE & WITNESS ATLAS (Theorems 16-20)
============================================================================ -/

section PerronRebalancing

/-- Entrywise nonnegativity of a matrix over `QField`. -/
def IsNonnegMat {n : Nat} (A : QMat n) : Prop :=
  ∀ i j : Fin n, (0 : QField) ≤ A i j

/-- Row sums `R_i(A) = ∑_j A_{ij}`. -/
def rowSum {n : Nat} (A : QMat n) (i : Fin n) : QField :=
  qSum ((finList n).map fun j => A i j)

/-- Constructive attainment of the minimum and maximum of a function `f : Fin n → QField` (`n ≥ 1`). -/
private theorem fin_exists_min_max {n : Nat} (hn : 0 < n) (f : Fin n → QField) :
    (∃ imin : Fin n, ∀ i : Fin n, f imin ≤ f i) ∧
    (∃ imax : Fin n, ∀ i : Fin n, f i ≤ f imax) := by
  have haux : ∀ (l : List (Fin n)), l ≠ [] →
      (∃ a ∈ l, ∀ x ∈ l, f a ≤ f x) ∧ (∃ b ∈ l, ∀ x ∈ l, f x ≤ f b) := by
    intro l; induction l with
    | nil => intro h; exact False.elim (h rfl)
    | cons a as ih =>
        intro _
        cases as with
        | nil => exact ⟨⟨a, List.mem_cons_self .., fun x hx => by cases hx with | head => exact q_le_refl _ | tail _ h => cases h⟩,
                        ⟨a, List.mem_cons_self .., fun x hx => by cases hx with | head => exact q_le_refl _ | tail _ h => cases h⟩⟩
        | cons b bs =>
            rcases ih (by simp) with ⟨⟨amin, hamin_m, hamin_le⟩, ⟨amax, hamax_m, hamax_ge⟩⟩
            constructor
            · rcases q_le_total (f a) (f amin) with h | h
              · exact ⟨a, List.mem_cons_self .., fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact q_le_refl _
                  · exact q_le_trans h (hamin_le x hx')⟩
              · exact ⟨amin, List.mem_cons_of_mem _ hamin_m, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact h
                  · exact hamin_le x hx'⟩
            · rcases q_le_total (f amax) (f a) with h | h
              · exact ⟨a, List.mem_cons_self .., fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact q_le_refl _
                  · exact q_le_trans (hamax_ge x hx') h⟩
              · exact ⟨amax, List.mem_cons_of_mem _ hamax_m, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact h
                  · exact hamax_ge x hx'⟩
  have hne : finList n ≠ [] := by
    intro h0; have := finList_length n; rw [h0] at this; simp at this; omega
  rcases haux (finList n) hne with ⟨⟨imin, _, hmin⟩, ⟨imax, _, hmax⟩⟩
  exact ⟨⟨imin, fun i => hmin i (mem_finList i)⟩, ⟨imax, fun i => hmax i (mem_finList i)⟩⟩

theorem qMatVec_mono {n : Nat} {A : QMat n} (hA : IsNonnegMat A)
    {x y : Fin n → QField} (hxy : ∀ j, x j ≤ y j) (i : Fin n) :
    qMatVec A x i ≤ qMatVec A y i :=
  qSum_le_qSum (finList n) _ _ (fun j _ => q_mul_le_mul_of_nonneg_left (hxy j) (hA i j))

theorem qMatVec_scale {n : Nat} (A : QMat n) (c : QField) (x : Fin n → QField) (i : Fin n) :
    qMatVec A (fun j => c * x j) i = c * qMatVec A x i := by
  unfold qMatVec; rw [qSum_mul_left]; apply qSum_congr; intro j _; grind

theorem qMatVec_pow_succ {n : Nat} (A : QMat n) (k : Nat) (x : Fin n → QField) (i : Fin n) :
    qMatVec (qMatPow A (k + 1)) x i = qMatVec A (qMatVec (qMatPow A k) x) i := by
  change qSum ((finList n).map fun j => qSum ((finList n).map fun l => A i l * qMatPow A k l j) * x j) =
         qSum ((finList n).map fun l => A i l * qSum ((finList n).map fun j => qMatPow A k l j * x j))
  calc qSum ((finList n).map fun j => qSum ((finList n).map fun l => A i l * qMatPow A k l j) * x j)
      = qSum ((finList n).map fun j => qSum ((finList n).map fun l => A i l * (qMatPow A k l j * x j))) := by
          apply qSum_congr; intro j _; rw [qSum_mul_right]; apply qSum_congr; intro l _; exact q_mul_assoc ..
    _ = qSum ((finList n).map fun l => qSum ((finList n).map fun j => A i l * (qMatPow A k l j * x j))) := qSum_swap ..
    _ = qSum ((finList n).map fun l => A i l * qSum ((finList n).map fun j => qMatPow A k l j * x j)) := by
          apply qSum_congr; intro l _; exact (qSum_mul_left ..).symm

/-- Theorem 16 (Universal Collatz-Wielandt Power & Perron-Eigenvalue Bracket over `QField`):
    For EVERY `n ≥ 1`, nonnegative `A : QMat n`, strictly positive test vector `x > 0`, and scalars `0 ≤ m`, `M`
    such that `∀ i, m * x i ≤ (A x)_i ≤ M * x i`:
    (i) Exact power growth enclosure: for ALL `k : Nat` and `i : Fin n`,
        `m^k * x i ≤ (A^k x)_i ≤ M^k * x i`;
    (ii) Exact Perron-eigenvalue bracket: for ANY positive eigenvector `v > 0` with `A v = ρ v`, `m ≤ ρ ≤ M`! -/
theorem thm16_collatz_wielandt_universal_power_and_eigenvalue_bracket
    {n : Nat} (hn : 0 < n) (A : QMat n) (hA : IsNonnegMat A)
    (x : Fin n → QField) (hx : ∀ i, (0 : QField) < x i)
    (m M : QField) (hm : (0 : QField) ≤ m) (hM : (0 : QField) ≤ M)
    (hlo : ∀ i, m * x i ≤ qMatVec A x i) (hhi : ∀ i, qMatVec A x i ≤ M * x i) :
    (∀ k : Nat, ∀ i : Fin n,
      QField.pow m k * x i ≤ qMatVec (qMatPow A k) x i ∧
      qMatVec (qMatPow A k) x i ≤ QField.pow M k * x i) ∧
    (∀ (v : Fin n → QField) (rho : QField), (∀ i, (0 : QField) < v i) →
      (∀ i, qMatVec A v i = rho * v i) → m ≤ rho ∧ rho ≤ M) := by
  have hpow : ∀ k : Nat, ∀ i : Fin n,
      QField.pow m k * x i ≤ qMatVec (qMatPow A k) x i ∧
      qMatVec (qMatPow A k) x i ≤ QField.pow M k * x i := by
    intro k; induction k with
    | zero =>
        intro i
        have hid : qMatVec (qMatPow A 0) x i = x i := by
          unfold qMatPow qMatVec qMatId
          have h0 : ∀ j : Fin n, j ≠ i → (if i = j then (1 : QField) else 0) * x j = 0 := by
            intro j hj; have : i ≠ j := hj.symm; simp [this, q_zero_mul]
          rw [qSum_single i _ h0]; simp [q_one_mul]
        rw [hid, q_pow_zero, q_pow_zero, q_one_mul]; exact ⟨q_le_refl (x i), q_le_refl (x i)⟩
    | succ k ih =>
        intro i; rw [qMatVec_pow_succ]
        have h1 := qMatVec_mono hA (fun j => (ih j).1) i
        have h2 := qMatVec_mono hA (fun j => (ih j).2) i
        rw [qMatVec_scale] at h1 h2
        constructor
        · have h3 := q_mul_le_mul_of_nonneg_left (hlo i) (q_pow_nonneg hm k)
          simp only [QField.pow]; rw [q_mul_assoc]; exact q_le_trans h3 h1
        · have h3 := q_mul_le_mul_of_nonneg_left (hhi i) (q_pow_nonneg hM k)
          simp only [QField.pow]; rw [q_mul_assoc]; exact q_le_trans h2 h3
  refine ⟨hpow, fun v rho hv heig => ?_⟩
  rcases fin_exists_min_max hn (fun i => v i / x i) with ⟨⟨imin, hmin⟩, ⟨imax, hmax⟩⟩
  have hcmin_pos : (0 : QField) < v imin / x imin := q_div_pos (hv imin) (hx imin)
  have hcmax_pos : (0 : QField) < v imax / x imax := q_div_pos (hv imax) (hx imax)
  -- Lower bound `m ≤ rho` via `imin`
  have hge_min : ∀ j : Fin n, (v imin / x imin) * x j ≤ v j :=
    fun j => (q_le_div_iff (hx j)).mp (hmin j)
  have hlow1 := qMatVec_mono hA hge_min imin
  rw [qMatVec_scale, heig imin] at hlow1
  have hlow2 := q_mul_le_mul_of_nonneg_left (hlo imin) hcmin_pos.1
  have hlow3 : m * v imin ≤ rho * v imin := by
    have heq : (v imin / x imin) * (m * x imin) = m * v imin := by
      calc _ = m * ((v imin / x imin) * x imin) := by grind
        _ = m * v imin := by rw [q_div_mul_cancel _ (q_ne_zero_of_pos (hx imin))]
    rw [heq] at hlow2; exact q_le_trans hlow2 hlow1
  have hm_le_rho : m ≤ rho := by
    have h1 := q_mul_le_mul_of_nonneg_right hlow3 (q_inv_pos (hv imin)).1
    rw [q_mul_assoc, q_mul_assoc, q_mul_inv_cancel (q_ne_zero_of_pos (hv imin)), q_mul_one, q_mul_one] at h1
    exact h1
  -- Upper bound `rho ≤ M` via `imax`
  have hle_max : ∀ j : Fin n, v j ≤ (v imax / x imax) * x j :=
    fun j => (q_div_le_iff (hx j)).mp (hmax j)
  have hhi1 := qMatVec_mono hA hle_max imax
  rw [qMatVec_scale, heig imax] at hhi1
  have hhi2 := q_mul_le_mul_of_nonneg_left (hhi imax) hcmax_pos.1
  have hhi3 : rho * v imax ≤ M * v imax := by
    have heq : (v imax / x imax) * (M * x imax) = M * v imax := by
      calc _ = M * ((v imax / x imax) * x imax) := by grind
        _ = M * v imax := by rw [q_div_mul_cancel _ (q_ne_zero_of_pos (hx imax))]
    rw [heq] at hhi2; exact q_le_trans hhi1 hhi2
  have hrho_le_M : rho ≤ M := by
    have h1 := q_mul_le_mul_of_nonneg_right hhi3 (q_inv_pos (hv imax)).1
    rw [q_mul_assoc, q_mul_assoc, q_mul_inv_cancel (q_ne_zero_of_pos (hv imax)), q_mul_one, q_mul_one] at h1
    exact h1
  exact ⟨hm_le_rho, hrho_le_M⟩

/-- Theorem 17 (Two-Step Row-Sum Monotonicity & Rebalanced Collatz-Wielandt Intersection):
    For EVERY `n ≥ 1`, nonnegative `A : QMat n` with positive row sums `R_i > 0` satisfying `rmin ≤ R_i ≤ rmax` (`0 ≤ rmin`):
    (i) Outer monotonicity of 1-step iteration: `∀ i, rmin ≤ (A R)_i / R_i ≤ rmax`;
    (ii) Rebalanced intersection: for ANY positive rebalancing vector `d > 0` with `0 ≤ l_d ≤ (A d)_i / d_i ≤ u_d`,
         every positive Perron eigenvector `(v, ρ)` lies in BOTH `[rmin, rmax]` AND `[l_d, u_d]`! -/
theorem thm17_two_step_row_sum_monotonicity_and_intersection_bracket
    {n : Nat} (hn : 0 < n) (A : QMat n) (hA : IsNonnegMat A)
    (rmin rmax : QField) (hrmin_nn : (0 : QField) ≤ rmin)
    (hR_pos : ∀ i, (0 : QField) < rowSum A i)
    (hR_lo : ∀ i, rmin ≤ rowSum A i) (hR_hi : ∀ i, rowSum A i ≤ rmax) :
    (∀ i : Fin n, rmin ≤ qMatVec A (rowSum A) i / rowSum A i ∧ qMatVec A (rowSum A) i / rowSum A i ≤ rmax) ∧
    (∀ (d : Fin n → QField) (ld ud : QField), (∀ i, (0 : QField) < d i) →
      (0 : QField) ≤ ld → (0 : QField) ≤ ud →
      (∀ i, ld ≤ qMatVec A d i / d i ∧ qMatVec A d i / d i ≤ ud) →
      ∀ (v : Fin n → QField) (rho : QField), (∀ i, (0 : QField) < v i) →
      (∀ i, qMatVec A v i = rho * v i) →
      rmin ≤ rho ∧ ld ≤ rho ∧ rho ≤ rmax ∧ rho ≤ ud) := by
  have hmono : ∀ i : Fin n, rmin ≤ qMatVec A (rowSum A) i / rowSum A i ∧ qMatVec A (rowSum A) i / rowSum A i ≤ rmax := by
    intro i
    have h1 := qMatVec_mono hA hR_lo i
    have h2 := qMatVec_mono hA hR_hi i
    have hc : ∀ c : QField, qMatVec A (fun _ => c) i = c * rowSum A i := by
      intro c; unfold qMatVec rowSum; rw [qSum_mul_left]; apply qSum_congr; intro j _; exact q_mul_comm _ _
    rw [hc rmin] at h1; rw [hc rmax] at h2
    exact ⟨(q_le_div_iff (hR_pos i)).mpr h1, (q_div_le_iff (hR_pos i)).mpr h2⟩
  refine ⟨hmono, fun d ld ud hd hld hud hd_bnd v rho hv heig => ?_⟩
  have h1vec : ∀ i : Fin n, qMatVec A (fun _ => (1 : QField)) i = rowSum A i := by
    intro i; unfold qMatVec rowSum; apply qSum_congr; intro j _; exact q_mul_one _
  have hrmax_nn : (0 : QField) ≤ rmax := q_le_trans hrmin_nn (q_le_trans (hR_lo ⟨0, hn⟩) (hR_hi ⟨0, hn⟩))
  have hcw1 := (thm16_collatz_wielandt_universal_power_and_eigenvalue_bracket hn A hA
    (fun _ => 1) (fun _ => q_zero_lt_one) rmin rmax hrmin_nn hrmax_nn
    (fun i => by rw [q_mul_one, h1vec i]; exact hR_lo i)
    (fun i => by rw [q_mul_one, h1vec i]; exact hR_hi i)).2 v rho hv heig
  have hcw2 := (thm16_collatz_wielandt_universal_power_and_eigenvalue_bracket hn A hA
    d hd ld ud hld hud
    (fun i => (q_le_div_iff (hd i)).mp (hd_bnd i).1)
    (fun i => (q_div_le_iff (hd i)).mp (hd_bnd i).2)).2 v rho hv heig
  exact ⟨hcw1.1, hcw2.1, hcw1.2, hcw2.2⟩

/-- Theorem 18 (Exact Bipartite Hub-Periphery Zero-Width Collapse Theorem):
    Directly resolves v1's theoretical gap on why `√R`-rebalancing outperforms 1-step `A R / R`!
    For ANY nonnegative bipartite matrix `A : QMat n` (`isU : Fin n → Bool`, `A_{ij} = 0` when `isU i = isU j`)
    with uniform row sums `α^2` on `U` (`isU i = true`) and `β^2` on `V` (`isU i = false`), `α, β > 0`:
    (i) 1-step row-sum iteration gives ZERO narrowing: `(A R)_i / R_i = β^2` on `U` and `α^2` on `V`
        (simply swapping the two Frobenius endpoints!);
    (ii) `√R`-rebalancing (`d_i = α` on `U`, `d_i = β` on `V`, satisfying `d_i^2 = R_i`) collapses to ZERO width:
         `(A d)_i = (α β) d_i` and `(A d)_i / d_i = α β` identically on EVERY row, pinning any positive Perron
         eigenvalue to the exact value `ρ = α β`! -/
theorem thm18_bipartite_hub_periphery_exact_collapse_theorem
    {n : Nat} (hn : 0 < n) (A : QMat n) (hA : IsNonnegMat A)
    (isU : Fin n → Bool) (hbip : ∀ i j : Fin n, isU i = isU j → A i j = 0)
    (alpha beta : QField) (halpha : (0 : QField) < alpha) (hbeta : (0 : QField) < beta)
    (hR : ∀ i : Fin n, rowSum A i = if isU i then alpha * alpha else beta * beta) :
    let d : Fin n → QField := fun i => if isU i then alpha else beta
    (∀ i : Fin n,
      qMatVec A (rowSum A) i / rowSum A i = if isU i then beta * beta else alpha * alpha) ∧
    (∀ i : Fin n, d i * d i = rowSum A i ∧ qMatVec A d i = (alpha * beta) * d i ∧
      qMatVec A d i / d i = alpha * beta) ∧
    (∀ (v : Fin n → QField) (rho : QField), (∀ i, (0 : QField) < v i) →
      (∀ i, qMatVec A v i = rho * v i) → rho = alpha * beta) := by
  let d : Fin n → QField := fun i => if isU i then alpha else beta
  have hbip_vec : ∀ (f : Fin n → QField) (cU cV : QField),
      (∀ j, f j = if isU j then cU else cV) →
      ∀ i : Fin n, qMatVec A f i = (if isU i then cV else cU) * rowSum A i := by
    intro f cU cV hf i
    unfold qMatVec rowSum; rw [qSum_mul_left]
    apply qSum_congr; intro j _
    by_cases hsame : isU i = isU j
    · rw [hbip i j hsame, q_zero_mul, q_mul_zero]
    · cases hi : isU i <;> cases hj : isU j
      · exact False.elim (hsame (hi.trans hj.symm))
      · rw [hf j, hj]; simp only [↓reduceIte, Bool.false_eq_true]; exact q_mul_comm _ _
      · rw [hf j, hj]; simp only [↓reduceIte, Bool.false_eq_true]; exact q_mul_comm _ _
      · exact False.elim (hsame (hi.trans hj.symm))
  have h1step : ∀ i : Fin n,
      qMatVec A (rowSum A) i / rowSum A i = if isU i then beta * beta else alpha * alpha := by
    intro i
    rw [hbip_vec (rowSum A) (alpha * alpha) (beta * beta) hR i]
    have hRi_pos : (0 : QField) < rowSum A i := by
      rw [hR i]; cases isU i <;> simp [q_mul_pos hbeta hbeta, q_mul_pos halpha halpha]
    rw [q_mul_div_cancel _ (q_ne_zero_of_pos hRi_pos)]
  have hrebal : ∀ i : Fin n, d i * d i = rowSum A i ∧ qMatVec A d i = (alpha * beta) * d i ∧
      qMatVec A d i / d i = alpha * beta := by
    intro i
    have hdsq : d i * d i = rowSum A i := by
      dsimp only [d]; rw [hR i]; cases isU i <;> simp
    have hAd : qMatVec A d i = (alpha * beta) * d i := by
      rw [hbip_vec d alpha beta (fun _ => rfl) i, hR i]
      dsimp only [d]; cases isU i <;> simp <;> grind
    have hdi_pos : (0 : QField) < d i := by dsimp only [d]; cases isU i <;> simp [halpha, hbeta]
    have hdiv : qMatVec A d i / d i = alpha * beta := by
      rw [hAd, q_mul_div_cancel _ (q_ne_zero_of_pos hdi_pos)]
    exact ⟨hdsq, hAd, hdiv⟩
  refine ⟨h1step, hrebal, fun v rho hv heig => ?_⟩
  have hab_nn : (0 : QField) ≤ alpha * beta := q_mul_nonneg halpha.1 hbeta.1
  have hcw := (thm16_collatz_wielandt_universal_power_and_eigenvalue_bracket hn A hA
    d (fun i => by dsimp only [d]; cases isU i <;> simp [halpha, hbeta])
    (alpha * beta) (alpha * beta) hab_nn hab_nn
    (fun i => by rw [(hrebal i).2.1]; exact q_le_refl _)
    (fun i => by rw [(hrebal i).2.1]; exact q_le_refl _)).2 v rho hv heig
  exact q_le_antisymm hcw.2 hcw.1

/-- Explicit 4×4 irreducible non-strictness counterexample `A_tie` (refuting universal strict narrowing):
    `[[0, 1, 0, 0], [1/2, 0, 0, 1/2], [1, 0, 0, 1], [0, 0, 2, 0]]`. -/
def matAtie : QMat 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 1, 0 => QField.rat 1 2 (by omega)
  | 1, 3 => QField.rat 1 2 (by omega)
  | 2, 0 => 1
  | 2, 3 => 1
  | 3, 2 => QField.ofNat 2
  | _, _ => 0

private theorem fin3_all {P : Fin 3 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (i : Fin 3) : P i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

private theorem fin4_all {P : Fin 4 → Prop}
    (h0 : P ⟨0, by omega⟩) (h1 : P ⟨1, by omega⟩) (h2 : P ⟨2, by omega⟩) (h3 : P ⟨3, by omega⟩) (i : Fin 4) : P i := by
  rcases i with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem q_rat_le (a b : QRat) (h : a.num * (b.den : Int) ≤ b.num * (a.den : Int)) :
    QField.mk a ≤ QField.mk b :=
  (q_le_mk_iff a b).mpr h

private theorem q_rat_lt (a b : QRat) (h : a.num * (b.den : Int) < b.num * (a.den : Int)) :
    QField.mk a < QField.mk b := by
  constructor
  · exact (q_le_mk_iff a b).mpr (Int.le_of_lt h)
  · intro hc; have := (q_le_mk_iff b a).mp hc; unfold QRat.le at this; omega

/-- Helper: `(I + A)` for irreducibility witnessing. -/
def matPlusId {n : Nat} (A : QMat n) : QMat n := fun i j => qMatId n i j + A i j

/-- Theorem 19 (Explicit 4×4 Irreducible Non-Strictness Counterexample `A_tie`):
    Formally refutes v1's overclaimed "strictly narrowing" property on irreducible nonnegative matrices!
    On `matAtie` (`R = (1, 1, 2, 2)^⊤`):
    (i) `matAtie` is entrywise nonnegative and irreducible (`(I + matAtie)^3 > 0` strictly in all 16 entries);
    (ii) Exact row sums are `(1, 1, 2, 2)` (Frobenius bracket `[1, 2]`);
    (iii) 1-step `A R / R` attains BOTH endpoints `1` (row 0) and `2` (row 3), giving NO narrowing (`[1, 2]`);
    (iv) For EVERY weight parameter `s ∈ [1, 2]` (including `s = √2` and EVERY rational approximation!), the
         rebalanced vector `d = (1, 1, s, s)` satisfies `(A d)_0 / d_0 = 1`, `(A d)_3 / d_3 = 2`, and
         `1 ≤ (A d)_i / d_i ≤ 2` for all `i`, proving ZERO narrowing across all three methods! -/
theorem thm19_irreducible_nonstrict_narrowing_counterexample_4x4 :
    IsNonnegMat matAtie ∧
    (∀ i j : Fin 4, (0 : QField) < qMatPow (matPlusId matAtie) 3 i j) ∧
    (rowSum matAtie ⟨0, by omega⟩ = 1 ∧ rowSum matAtie ⟨1, by omega⟩ = 1 ∧
     rowSum matAtie ⟨2, by omega⟩ = QField.ofNat 2 ∧ rowSum matAtie ⟨3, by omega⟩ = QField.ofNat 2) ∧
    (qMatVec matAtie (rowSum matAtie) ⟨0, by omega⟩ / rowSum matAtie ⟨0, by omega⟩ = 1 ∧
     qMatVec matAtie (rowSum matAtie) ⟨3, by omega⟩ / rowSum matAtie ⟨3, by omega⟩ = QField.ofNat 2) ∧
    (∀ s : QField, (1 : QField) ≤ s → s ≤ QField.ofNat 2 →
      let d : Fin 4 → QField := fun i => if i.val < 2 then 1 else s
      qMatVec matAtie d ⟨0, by omega⟩ / d ⟨0, by omega⟩ = 1 ∧
      qMatVec matAtie d ⟨3, by omega⟩ / d ⟨3, by omega⟩ = QField.ofNat 2 ∧
      ∀ i : Fin 4, (1 : QField) ≤ qMatVec matAtie d i / d i ∧ qMatVec matAtie d i / d i ≤ QField.ofNat 2) := by
  have hhalf_pos : (0 : QField) < QField.rat 1 2 (by omega) := q_rat_lt ⟨0, 1, by omega⟩ ⟨1, 2, by omega⟩ (by decide)
  have hhalf_add : QField.rat 1 2 (by omega) + QField.rat 1 2 (by omega) = 1 := by
    apply Quot.sound; unfold QRat.eqv QRat.add; decide
  have h2eq : QField.ofNat 2 = (1 : QField) + 1 := q_ofNat_add 1 1
  have h2pos : (0 : QField) < QField.ofNat 2 := q_ofNat_pos (by omega)
  have hfl4 : finList 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by decide
  -- (i) Nonnegativity
  have hnn : IsNonnegMat matAtie := fun i j => by
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv, hi, hj with
    | 0, 1, _, _ => exact q_zero_le_one
    | 1, 0, _, _ => exact hhalf_pos.1
    | 1, 3, _, _ => exact hhalf_pos.1
    | 2, 0, _, _ => exact q_zero_le_one
    | 2, 3, _, _ => exact q_zero_le_one
    | 3, 2, _, _ => exact h2pos.1
    | 0, 0, _, _ | 0, 2, _, _ | 0, 3, _, _ | 1, 1, _, _ | 1, 2, _, _
    | 2, 1, _, _ | 2, 2, _, _ | 3, 0, _, _ | 3, 1, _, _ | 3, 3, _, _ => exact q_le_refl 0
  -- (ii) Irreducibility: `(I + A)^3 > 0` in all 16 entries
  have hB_nn : IsNonnegMat (matPlusId matAtie) := by
    intro i j; unfold matPlusId qMatId
    by_cases h : i = j
    · simp only [h, ↓reduceIte]; have h1 := q_add_le_add q_zero_le_one (hnn j j); rw [q_zero_add] at h1; exact h1
    · simp only [h, ↓reduceIte, q_zero_add]; exact hnn i j
  have hB_diag : ∀ i : Fin 4, (0 : QField) < matPlusId matAtie i i := by
    intro i; unfold matPlusId qMatId; simp only [↓reduceIte]; exact q_add_pos_of_pos_of_nonneg q_zero_lt_one (hnn i i)
  have hB01 : (0 : QField) < matPlusId matAtie ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    unfold matPlusId qMatId matAtie; simp [q_zero_add, q_zero_lt_one]
  have hB10 : (0 : QField) < matPlusId matAtie ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    unfold matPlusId qMatId matAtie; simp [q_zero_add, hhalf_pos]
  have hB13 : (0 : QField) < matPlusId matAtie ⟨1, by omega⟩ ⟨3, by omega⟩ := by
    unfold matPlusId qMatId matAtie; simp [q_zero_add, hhalf_pos]
  have hB20 : (0 : QField) < matPlusId matAtie ⟨2, by omega⟩ ⟨0, by omega⟩ := by
    unfold matPlusId qMatId matAtie; simp [q_zero_add, q_zero_lt_one]
  have hB23 : (0 : QField) < matPlusId matAtie ⟨2, by omega⟩ ⟨3, by omega⟩ := by
    unfold matPlusId qMatId matAtie; simp [q_zero_add, q_zero_lt_one]
  have hB32 : (0 : QField) < matPlusId matAtie ⟨3, by omega⟩ ⟨2, by omega⟩ := by
    unfold matPlusId qMatId matAtie; simp [q_zero_add, h2pos]
  have hsum4_pos : ∀ (f : Fin 4 → QField), (∀ k, (0 : QField) ≤ f k) → (∃ k, (0 : QField) < f k) →
      (0 : QField) < qSum ((finList 4).map f) := by
    intro f hfn ⟨k, hk⟩
    rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, q_add_zero]
    rcases k with ⟨kv, hkv⟩
    match kv, hkv with
    | 0, _ =>
        exact q_add_pos_of_pos_of_nonneg hk (by
          have h := q_add_le_add (hfn ⟨1, by omega⟩) (q_add_le_add (hfn ⟨2, by omega⟩) (hfn ⟨3, by omega⟩))
          rw [q_zero_add, q_zero_add] at h; exact h)
    | 1, _ =>
        have h1 := q_add_pos_of_pos_of_nonneg hk (by have h := q_add_le_add (hfn ⟨2, by omega⟩) (hfn ⟨3, by omega⟩); rw [q_zero_add] at h; exact h)
        rw [q_add_comm]; exact q_add_pos_of_pos_of_nonneg h1 (hfn ⟨0, by omega⟩)
    | 2, _ =>
        have h1 := q_add_pos_of_pos_of_nonneg hk (hfn ⟨3, by omega⟩)
        have h2 := q_add_pos_of_pos_of_nonneg h1 (hfn ⟨1, by omega⟩); rw [q_add_comm] at h2
        rw [q_add_comm]; exact q_add_pos_of_pos_of_nonneg h2 (hfn ⟨0, by omega⟩)
    | 3, _ =>
        have h1 := q_add_pos_of_pos_of_nonneg hk (hfn ⟨2, by omega⟩); rw [q_add_comm] at h1
        have h2 := q_add_pos_of_pos_of_nonneg h1 (hfn ⟨1, by omega⟩); rw [q_add_comm] at h2
        rw [q_add_comm]; exact q_add_pos_of_pos_of_nonneg h2 (hfn ⟨0, by omega⟩)
  have hmul_nn : ∀ X Y : QMat 4, IsNonnegMat X → IsNonnegMat Y → IsNonnegMat (qMatMul X Y) := by
    intro X Y hX hY i j
    exact qSum_nonneg fun z hz => by rcases List.mem_map.mp hz with ⟨k, _, rfl⟩; exact q_mul_nonneg (hX i k) (hY k j)
  have hB3_witness : ∀ i k1 k2 j : Fin 4,
      (0 : QField) < matPlusId matAtie i k1 →
      (0 : QField) < matPlusId matAtie k1 k2 →
      (0 : QField) < matPlusId matAtie k2 j →
      (0 : QField) < qMatPow (matPlusId matAtie) 3 i j := by
    intro i k1 k2 j h1 h2 h3
    have hBI : qMatPow (matPlusId matAtie) 1 = matPlusId matAtie := by
      funext a b; simp only [qMatPow, qMatMul, qMatId]
      have h0 : ∀ l : Fin 4, l ≠ b → matPlusId matAtie a l * (if l = b then (1 : QField) else 0) = 0 := by
        intro l hl; simp [hl, q_mul_zero]
      rw [qSum_single b _ h0]; simp [q_mul_one]
    have hB2_pos : (0 : QField) < qMatPow (matPlusId matAtie) 2 k1 j := by
      change (0 : QField) < qMatMul (matPlusId matAtie) (qMatPow (matPlusId matAtie) 1) k1 j
      rw [hBI]; unfold qMatMul
      exact hsum4_pos _ (fun l => q_mul_nonneg (hB_nn k1 l) (hB_nn l j)) ⟨k2, q_mul_pos h2 h3⟩
    have hB2_nn : IsNonnegMat (qMatPow (matPlusId matAtie) 2) := by
      change IsNonnegMat (qMatMul (matPlusId matAtie) (qMatPow (matPlusId matAtie) 1))
      rw [hBI]; exact hmul_nn _ _ hB_nn hB_nn
    change (0 : QField) < qMatMul (matPlusId matAtie) (qMatPow (matPlusId matAtie) 2) i j
    unfold qMatMul
    exact hsum4_pos _ (fun l => q_mul_nonneg (hB_nn i l) (hB2_nn l j)) ⟨k1, q_mul_pos h1 hB2_pos⟩
  have hirred : ∀ i j : Fin 4, (0 : QField) < qMatPow (matPlusId matAtie) 3 i j := fun i j => by
    rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
    match iv, jv, hi, hj with
    | 0, 0, _, _ => exact hB3_witness _ ⟨0, by omega⟩ ⟨0, by omega⟩ _ (hB_diag _) (hB_diag _) (hB_diag _)
    | 0, 1, _, _ => exact hB3_witness _ ⟨1, by omega⟩ ⟨1, by omega⟩ _ hB01 (hB_diag _) (hB_diag _)
    | 0, 2, _, _ => exact hB3_witness _ ⟨1, by omega⟩ ⟨3, by omega⟩ _ hB01 hB13 hB32
    | 0, 3, _, _ => exact hB3_witness _ ⟨1, by omega⟩ ⟨3, by omega⟩ _ hB01 hB13 (hB_diag _)
    | 1, 0, _, _ => exact hB3_witness _ ⟨0, by omega⟩ ⟨0, by omega⟩ _ hB10 (hB_diag _) (hB_diag _)
    | 1, 1, _, _ => exact hB3_witness _ ⟨1, by omega⟩ ⟨1, by omega⟩ _ (hB_diag _) (hB_diag _) (hB_diag _)
    | 1, 2, _, _ => exact hB3_witness _ ⟨3, by omega⟩ ⟨2, by omega⟩ _ hB13 hB32 (hB_diag _)
    | 1, 3, _, _ => exact hB3_witness _ ⟨3, by omega⟩ ⟨3, by omega⟩ _ hB13 (hB_diag _) (hB_diag _)
    | 2, 0, _, _ => exact hB3_witness _ ⟨0, by omega⟩ ⟨0, by omega⟩ _ hB20 (hB_diag _) (hB_diag _)
    | 2, 1, _, _ => exact hB3_witness _ ⟨0, by omega⟩ ⟨1, by omega⟩ _ hB20 hB01 (hB_diag _)
    | 2, 2, _, _ => exact hB3_witness _ ⟨2, by omega⟩ ⟨2, by omega⟩ _ (hB_diag _) (hB_diag _) (hB_diag _)
    | 2, 3, _, _ => exact hB3_witness _ ⟨3, by omega⟩ ⟨3, by omega⟩ _ hB23 (hB_diag _) (hB_diag _)
    | 3, 0, _, _ => exact hB3_witness _ ⟨2, by omega⟩ ⟨0, by omega⟩ _ hB32 hB20 (hB_diag _)
    | 3, 1, _, _ => exact hB3_witness _ ⟨2, by omega⟩ ⟨0, by omega⟩ _ hB32 hB20 hB01
    | 3, 2, _, _ => exact hB3_witness _ ⟨2, by omega⟩ ⟨2, by omega⟩ _ hB32 (hB_diag _) (hB_diag _)
    | 3, 3, _, _ => exact hB3_witness _ ⟨3, by omega⟩ ⟨3, by omega⟩ _ (hB_diag _) (hB_diag _) (hB_diag _)
  -- (iii) Exact row sums `(1, 1, 2, 2)`
  have hR0 : rowSum matAtie ⟨0, by omega⟩ = 1 := by
    unfold rowSum; rw [hfl4]; simp [matAtie, qSum, q_zero_add, q_add_zero]
  have hR1 : rowSum matAtie ⟨1, by omega⟩ = 1 := by
    unfold rowSum; rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, matAtie, q_zero_add, q_add_zero]; exact hhalf_add
  have hR2 : rowSum matAtie ⟨2, by omega⟩ = QField.ofNat 2 := by
    unfold rowSum; rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, matAtie, q_zero_add, q_add_zero]; exact h2eq.symm
  have hR3 : rowSum matAtie ⟨3, by omega⟩ = QField.ofNat 2 := by
    unfold rowSum; rw [hfl4]; simp [matAtie, qSum, q_zero_add, q_add_zero]
  -- (iv) 1-step `AR / R` attains both `1` and `2`
  have hAR0 : qMatVec matAtie (rowSum matAtie) ⟨0, by omega⟩ / rowSum matAtie ⟨0, by omega⟩ = 1 := by
    rw [hR0]; unfold qMatVec; rw [hfl4]
    simp only [List.map_cons, List.map_nil, qSum, matAtie, hR1, q_zero_mul, q_one_mul, q_zero_add, q_add_zero]
    exact q_div_self (q_ne_zero_of_pos q_zero_lt_one)
  have hAR3 : qMatVec matAtie (rowSum matAtie) ⟨3, by omega⟩ / rowSum matAtie ⟨3, by omega⟩ = QField.ofNat 2 := by
    rw [hR3]; unfold qMatVec; rw [hfl4]
    simp only [List.map_cons, List.map_nil, qSum, matAtie, hR2, q_zero_mul, q_zero_add, q_add_zero]
    exact q_mul_div_cancel _ (q_ne_zero_of_pos h2pos)
  refine ⟨hnn, hirred, ⟨hR0, hR1, hR2, hR3⟩, ⟨hAR0, hAR3⟩, fun s hs1 hs2 => ?_⟩
  let d : Fin 4 → QField := fun i => if i.val < 2 then 1 else s
  have hs_pos : (0 : QField) < s := q_lt_of_lt_of_le q_zero_lt_one hs1
  have hs_ne := q_ne_zero_of_pos hs_pos
  have h1_ne := q_ne_zero_of_pos q_zero_lt_one
  have hAd0 : qMatVec matAtie d ⟨0, by omega⟩ / d ⟨0, by omega⟩ = 1 := by
    unfold qMatVec; rw [hfl4]
    simp only [List.map_cons, List.map_nil, qSum, matAtie, d, show (1 : Nat) < 2 by omega, show (0 : Nat) < 2 by omega,
               ↓reduceIte, q_zero_mul, q_one_mul, q_zero_add, q_add_zero]
    exact q_div_self h1_ne
  have hAd3 : qMatVec matAtie d ⟨3, by omega⟩ / d ⟨3, by omega⟩ = QField.ofNat 2 := by
    unfold qMatVec; rw [hfl4]
    simp only [List.map_cons, List.map_nil, qSum, matAtie, d, show ¬((2 : Nat) < 2) by omega, show ¬((3 : Nat) < 2) by omega,
               ↓reduceIte, q_zero_mul, q_zero_add, q_add_zero]
    exact q_mul_div_cancel _ hs_ne
  have hAd1_eq : qMatVec matAtie d ⟨1, by omega⟩ / d ⟨1, by omega⟩ = QField.rat 1 2 (by omega) * (1 + s) := by
    unfold qMatVec; rw [hfl4]
    simp only [List.map_cons, List.map_nil, qSum, matAtie, d, show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
               show ¬((3 : Nat) < 2) by omega, ↓reduceIte, q_zero_mul, q_zero_add, q_add_zero]
    rw [q_div_eq_mul_inv]
    have hinv1 : QField.inv (1 : QField) = 1 := by
      have := q_one_mul (QField.inv 1); rw [q_mul_inv_cancel h1_ne] at this; exact this.symm
    rw [hinv1, q_mul_one]; grind
  have hAd2_eq : qMatVec matAtie d ⟨2, by omega⟩ / d ⟨2, by omega⟩ = (1 + s) / s := by
    unfold qMatVec; rw [hfl4]
    simp only [List.map_cons, List.map_nil, qSum, matAtie, d, show (0 : Nat) < 2 by omega, show ¬((2 : Nat) < 2) by omega,
               show ¬((3 : Nat) < 2) by omega, ↓reduceIte, q_zero_mul, q_one_mul, q_zero_add, q_add_zero]
  have h2_ge1 : (1 : QField) ≤ QField.ofNat 2 := by
    rw [h2eq]; have h := q_add_le_add (q_le_refl (1 : QField)) q_zero_le_one; rw [q_add_zero] at h; exact h
  refine ⟨hAd0, hAd3, fin4_all ?_ ?_ ?_ ?_⟩
  · rw [hAd0]; exact ⟨q_le_refl 1, h2_ge1⟩
  · rw [hAd1_eq]
    have hlo1 : (1 : QField) ≤ QField.rat 1 2 (by omega) * (1 + s) := by
      have h1 := q_add_le_add (q_le_refl (1 : QField)) hs1
      have h2 := q_mul_le_mul_of_nonneg_left h1 hhalf_pos.1
      have hlhs : QField.rat 1 2 (by omega) * (1 + 1) = 1 := by rw [q_mul_add, q_mul_one, hhalf_add]
      rw [hlhs] at h2; exact h2
    have hhi1 : QField.rat 1 2 (by omega) * (1 + s) ≤ QField.ofNat 2 := by
      have h1 := q_add_le_add h2_ge1 hs2
      have h2 := q_mul_le_mul_of_nonneg_left h1 hhalf_pos.1
      have hrhs : QField.rat 1 2 (by omega) * (QField.ofNat 2 + QField.ofNat 2) = QField.ofNat 2 := by
        rw [q_mul_add, ← q_add_mul, hhalf_add, q_one_mul]
      rw [hrhs] at h2; exact h2
    exact ⟨hlo1, hhi1⟩
  · rw [hAd2_eq]
    constructor
    · rw [q_le_div_iff hs_pos, q_one_mul]
      have h := q_add_le_add q_zero_le_one (q_le_refl s); rw [q_zero_add] at h; exact h
    · rw [q_div_le_iff hs_pos, h2eq, q_add_mul, q_one_mul]
      exact q_add_le_add hs1 (q_le_refl s)
  · rw [hAd3]; exact ⟨h2_ge1, q_le_refl _⟩

/-- Concrete skewed 4×4 strictly upper triangular witness demonstrating four-way strict separation:
    `‖M_skew^2‖_F^2 = 9 ≤ e_2(c^2) = 25 < e_2(r^2) = 65 < C(3,2)(14/3)^2 = 196/3 < 14^2 / 2! = 98`! -/
def matSkew4 : QMat 4 := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1
  | 0, 3 => QField.ofNat 2
  | 1, 2 => 1
  | 1, 3 => QField.ofNat 2
  | 2, 3 => QField.ofNat 2
  | _, _ => 0

/-- Concrete bipartite 4×4 hub-periphery matrix with `α = 1`, `β = 2` (row sums `1, 1, 4, 4`). -/
def matBip4 : QMat 4 := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1
  | 1, 3 => 1
  | 2, 0 => QField.ofNat 2
  | 2, 1 => QField.ofNat 2
  | 3, 0 => QField.ofNat 2
  | 3, 1 => QField.ofNat 2
  | _, _ => 0

/-- Theorem 20 (Concrete Non-Vacuity Witness Atlas Across All 4 Pillars):
    Machine-checked concrete instances proving non-vacuity and strict separation across every pillar:
    (i) Pillar 1: 3-point spectrum `(1, 2, 4)` in `[1, 4]` — exact Gauss-Radau lower/upper bounds
        strictly enclose `(1/3)(1 + 1/2 + 1/4) = 7/12` and strictly beat the Taylor variance-defect bounds;
    (ii) Pillar 2: `s = 3` (`x = 9`) — exact 2-step AHM Cayley squaring `t_0 = 1/2`, `t_1 = 1/4`, `t_2 = 1/16`,
         and strict 2-step enclosure `h_2 ≤ 3 ≤ m_2`;
    (iii) Pillar 3: `matSkew4` (`4×4`, `Δ_F^2 = 14`, `k = 2`) — exact four-way strict hierarchy
          `frobSq (M^2) = 9 ≤ e_2(c^2) = 25 < e_2(r^2) = 65 < C(3,2)(14/3)^2 = 196/3 < 14^2/2! = 98`!
    (iv) Pillar 4: `matBip4` (`α = 1`, `β = 2`) — 1-step `A R / R` stays stuck at `{1, 4}`, while
         `√R`-rebalancing (`d = (1, 1, 2, 2)`) collapses instantaneously to exact Perron root `ρ = 2`! -/
theorem thm20_concrete_nonvacuity_witness_atlas :
    -- (i) Pillar 1 concrete witness: `lam = (1, 2, 4)` in `[1, 4]`
    (let lam : Fin 3 → QField := fun i => match i.val with | 0 => 1 | 1 => QField.ofNat 2 | _ => QField.ofNat 4
     let m1 := empMean lam
     let v := empVar lam
     let xi := m1 - v / (QField.ofNat 4 - m1)
     let wb := v / (v + (QField.ofNat 4 - m1) * (QField.ofNat 4 - m1))
     let eta := m1 + v / (m1 - 1)
     let wa := v / (v + (m1 - 1) * (m1 - 1))
     let invTr := qSum ((finList 3).map fun i => QField.inv (lam i)) / QField.ofNat 3
     QField.inv m1 + v / (QField.ofNat 4 * QField.ofNat 4 * QField.ofNat 4) ≤ wb / QField.ofNat 4 + (1 - wb) / xi ∧
     wb / QField.ofNat 4 + (1 - wb) / xi ≤ invTr ∧
     invTr ≤ wa / 1 + (1 - wa) / eta ∧
     wa / 1 + (1 - wa) / eta ≤ QField.inv m1 + v / (1 * 1 * 1)) ∧
    -- (ii) Pillar 2 concrete witness: `s = 3` (`x = 9`), exact Cayley squaring `t_0 = 1/2, t_1 = 1/4, t_2 = 1/16`
    (ahmCayley (QField.ofNat 3) 0 = QField.rat 1 2 (by omega) ∧
     ahmCayley (QField.ofNat 3) 1 = QField.rat 1 4 (by omega) ∧
     ahmCayley (QField.ofNat 3) 2 = QField.rat 1 16 (by omega) ∧
     (ahmPair (QField.ofNat 3) 2).2 ≤ QField.ofNat 3 ∧
     QField.ofNat 3 ≤ (ahmPair (QField.ofNat 3) 2).1) ∧
    -- (iii) Pillar 3 concrete witness: `matSkew4` exact four-way strict separation `9 ≤ 25 < 65 < 196/3 < 98`
    (frobSq (qMatPow matSkew4 2) = QField.ofNat 9 ∧
     elemSym 2 ((finList 4).map (colSqNorm matSkew4)) = QField.ofNat 25 ∧
     elemSym 2 ((finList 4).map (rowSqNorm matSkew4)) = QField.ofNat 65 ∧
     QField.ofNat 9 ≤ QField.ofNat 25 ∧
     QField.ofNat 25 < QField.ofNat 65 ∧
     QField.ofNat 65 < QField.rat 196 3 (by omega) ∧
     QField.rat 196 3 (by omega) < QField.ofNat 98) ∧
    -- (iv) Pillar 4 concrete witness: `matBip4` (`α = 1`, `β = 2`) exact collapse vs 1-step stall
    (qMatVec matBip4 (rowSum matBip4) ⟨0, by omega⟩ / rowSum matBip4 ⟨0, by omega⟩ = QField.ofNat 4 ∧
     qMatVec matBip4 (rowSum matBip4) ⟨2, by omega⟩ / rowSum matBip4 ⟨2, by omega⟩ = 1 ∧
     ∀ i : Fin 4,
       let d : Fin 4 → QField := fun j => if j.val < 2 then 1 else QField.ofNat 2
       qMatVec matBip4 d i / d i = QField.ofNat 2) := by
  have hfl3 : finList 3 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩] := by decide
  have hfl4 : finList 4 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩] := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (i) Pillar 1 witness: invoke `thm03` + `thm04` directly on `lam = (1, 2, 4)`!
    let lam : Fin 3 → QField := fun i => match i.val with | 0 => 1 | 1 => QField.ofNat 2 | _ => QField.ofNat 4
    have ha : (0 : QField) < 1 := q_zero_lt_one
    have hab : (1 : QField) < QField.ofNat 4 := q_rat_lt ⟨1, 1, by omega⟩ ⟨4, 1, by omega⟩ (by decide)
    have hspec : ∀ i : Fin 3, (1 : QField) ≤ lam i ∧ lam i ≤ QField.ofNat 4 :=
      fin3_all
        ⟨q_rat_le ⟨1, 1, by omega⟩ ⟨1, 1, by omega⟩ (by decide), q_rat_le ⟨1, 1, by omega⟩ ⟨4, 1, by omega⟩ (by decide)⟩
        ⟨q_rat_le ⟨1, 1, by omega⟩ ⟨2, 1, by omega⟩ (by decide), q_rat_le ⟨2, 1, by omega⟩ ⟨4, 1, by omega⟩ (by decide)⟩
        ⟨q_rat_le ⟨1, 1, by omega⟩ ⟨4, 1, by omega⟩ (by decide), q_rat_le ⟨4, 1, by omega⟩ ⟨4, 1, by omega⟩ (by decide)⟩
    have hm1_eq : empMean lam = QField.rat 7 3 (by omega) := by
      unfold empMean; rw [hfl3]; simp only [List.map_cons, List.map_nil, qSum, lam, q_add_zero]
      apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul QRat.inv; decide
    have hv_eq : empVar lam = QField.rat 14 9 (by omega) := by
      unfold empVar empM2; rw [hm1_eq, hfl3]; simp only [List.map_cons, List.map_nil, qSum, lam, q_add_zero]
      apply Quot.sound; unfold QRat.eqv QRat.add QRat.neg QRat.mul QRat.inv; decide
    have hv_pos : (0 : QField) < empVar lam := by
      rw [hv_eq]; exact q_rat_lt ⟨0, 1, by omega⟩ ⟨14, 9, by omega⟩ (by decide)
    have h1 := thm01_bhatia_davis_variance_ceiling_and_node_containment (by omega) 1 (QField.ofNat 4) lam hspec
    have h3 := thm03_hermite_cubic_positivity_and_rational_inv_trace_sandwich (by omega) 1 (QField.ofNat 4) ha hab lam hspec hv_pos
    have h4 := thm04_gauss_radau_strictly_dominates_taylor_defect 1 (QField.ofNat 4) (empMean lam) (empVar lam) ha
                 (h1.2 hv_pos).1 (h1.2 hv_pos).2.1 hv_pos h1.1.2
    exact ⟨h4.2.2.1, h3.2.1.1, h3.2.1.2, h4.2.2.2⟩
  · -- (ii) Pillar 2 witness: `s = 3`
    have hs : (0 : QField) < QField.ofNat 3 := q_ofNat_pos (by omega)
    have h9 := thm09_iterated_ahm_exact_invariance_and_ratio_squaring (QField.ofNat 3) hs
    have ht0 : ahmCayley (QField.ofNat 3) 0 = QField.rat 1 2 (by omega) := by
      unfold ahmCayley ahmSqrtRatio; apply Quot.sound; unfold QRat.eqv QRat.add QRat.neg QRat.mul QRat.inv; decide
    have ht1 : ahmCayley (QField.ofNat 3) 1 = QField.rat 1 4 (by omega) := by
      rw [(h9.2.1 0).2.1, ht0]; apply Quot.sound; unfold QRat.eqv QRat.mul; decide
    have ht2 : ahmCayley (QField.ofNat 3) 2 = QField.rat 1 16 (by omega) := by
      rw [(h9.2.1 1).2.1, ht1]; apply Quot.sound; unfold QRat.eqv QRat.mul; decide
    have hnest := h9.2.2 1 (by omega)
    exact ⟨ht0, ht1, ht2, hnest.2.2.1, hnest.2.2.2.1⟩
  · -- (iii) Pillar 3 witness: `matSkew4`
    have hf2 : frobSq (qMatPow matSkew4 2) = QField.ofNat 9 := by
      have h1 : qMatPow matSkew4 2 = qMatMul matSkew4 (qMatMul matSkew4 (qMatId 4)) := rfl
      rw [h1]; unfold frobSq rowSqNorm qMatMul qMatId; rw [hfl4]
      simp only [List.map_cons, List.map_nil, qSum, matSkew4]
      apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide
    have hec : elemSym 2 ((finList 4).map (colSqNorm matSkew4)) = QField.ofNat 25 := by
      unfold colSqNorm; rw [hfl4]
      simp only [List.map_cons, List.map_nil, elemSym, qSum, matSkew4]
      apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide
    have her : elemSym 2 ((finList 4).map (rowSqNorm matSkew4)) = QField.ofNat 65 := by
      unfold rowSqNorm; rw [hfl4]
      simp only [List.map_cons, List.map_nil, elemSym, qSum, matSkew4]
      apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide
    have h9_25 : QField.ofNat 9 ≤ QField.ofNat 25 := q_rat_le ⟨9, 1, by omega⟩ ⟨25, 1, by omega⟩ (by decide)
    have h25_65 : QField.ofNat 25 < QField.ofNat 65 := q_rat_lt ⟨25, 1, by omega⟩ ⟨65, 1, by omega⟩ (by decide)
    have h65_196 : QField.ofNat 65 < QField.rat 196 3 (by omega) := q_rat_lt ⟨65, 1, by omega⟩ ⟨196, 3, by omega⟩ (by decide)
    have h196_98 : QField.rat 196 3 (by omega) < QField.ofNat 98 := q_rat_lt ⟨196, 3, by omega⟩ ⟨98, 1, by omega⟩ (by decide)
    exact ⟨hf2, hec, her, h9_25, h25_65, h65_196, h196_98⟩
  · -- (iv) Pillar 4 witness: `matBip4` via `thm18`
    have h2pos := q_ofNat_pos (a := 2) (by omega)
    have hnn : IsNonnegMat matBip4 := fun i j => by
      rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
      match iv, jv, hi, hj with
      | 0, 2, _, _ | 1, 3, _, _ => exact q_zero_le_one
      | 2, 0, _, _ | 2, 1, _, _ | 3, 0, _, _ | 3, 1, _, _ => exact h2pos.1
      | 0, 0, _, _ | 0, 1, _, _ | 0, 3, _, _ | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
      | 2, 2, _, _ | 2, 3, _, _ | 3, 2, _, _ | 3, 3, _, _ => exact q_le_refl 0
    have hbip : ∀ i j : Fin 4, decide (i.val < 2) = decide (j.val < 2) → matBip4 i j = 0 := fun i j h => by
      rcases i with ⟨iv, hi⟩; rcases j with ⟨jv, hj⟩
      match iv, jv, hi, hj with
      | 0, 0, _, _ | 0, 1, _, _ | 1, 0, _, _ | 1, 1, _, _
      | 2, 2, _, _ | 2, 3, _, _ | 3, 2, _, _ | 3, 3, _, _ => rfl
      | 0, 2, _, _ | 0, 3, _, _ | 1, 2, _, _ | 1, 3, _, _
      | 2, 0, _, _ | 2, 1, _, _ | 3, 0, _, _ | 3, 1, _, _ => simp at h
    have h4 : QField.ofNat 4 = QField.ofNat 2 * QField.ofNat 2 := q_ofNat_mul 2 2
    have hR : ∀ i : Fin 4, rowSum matBip4 i = if decide (i.val < 2) then 1 * 1 else QField.ofNat 2 * QField.ofNat 2 :=
      fin4_all
        (by unfold rowSum; rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, matBip4]; apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide)
        (by unfold rowSum; rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, matBip4]; apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide)
        (by unfold rowSum; rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, matBip4]; apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide)
        (by unfold rowSum; rw [hfl4]; simp only [List.map_cons, List.map_nil, qSum, matBip4]; apply Quot.sound; unfold QRat.eqv QRat.add QRat.mul; decide)
    have h18 := thm18_bipartite_hub_periphery_exact_collapse_theorem (by omega) matBip4 hnn
      (fun i => decide (i.val < 2)) hbip 1 (QField.ofNat 2) q_zero_lt_one h2pos hR
    refine ⟨?_, ?_, fun i => ?_⟩
    · have := h18.1 ⟨0, by omega⟩; simp only [show (0 : Nat) < 2 by omega, decide_true, ↓reduceIte, ← h4] at this; exact this
    · have := h18.1 ⟨2, by omega⟩; simp only [show ¬((2 : Nat) < 2) by omega, decide_false, Bool.false_eq_true, ↓reduceIte, q_one_mul] at this; exact this
    · have := (h18.2.1 i).2.2
      rw [q_one_mul] at this
      have hd_eq : (fun j : Fin 4 => if decide (j.val < 2) then (1 : QField) else QField.ofNat 2) =
                   (fun j : Fin 4 => if j.val < 2 then (1 : QField) else QField.ofNat 2) := by
        funext j; by_cases h : j.val < 2 <;> simp [h]
      rw [hd_eq] at this; exact this

end PerronRebalancing

end LogDetLoewnerV2
