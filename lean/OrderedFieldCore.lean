/-
  OrderedFieldCore.lean
  Standalone zero-Mathlib Lean 4.36.0 algebraic core for ARR-2025-4MV7NKFB2G9KXV82 v2:
    (1) Linearly ordered commutative field `OrdField F` (extending `Lean.Grind.Field`)
        with constructive exact rational instance `QField`
    (2) Finite summations (`natSum`, `finSum`) and powers (`natF`, `powF`)
    (3) AM-GM, Cauchy-Schwarz over `Fin n`, Brahmagupta-Fibonacci Hellinger identity,
        Hellinger-vs-TV quadratic domination, and coarse-graining Bhattacharyya contraction
    (4) Monotone Maclaurin lower brackets for `2 * atanh((u-1)/(u+1)) = ln(u)` and the
        exact Log-Hellinger algebraic inequality `(u^2 - 1) * L_M((u-1)/(u+1)) >= 4 (u - 1)^2`
    (5) Discrete-time and continuous-time 4-strong-convexity KL dissipation lower bounds
-/

namespace MaintenanceConstraint

open Classical

/-- Linearly ordered commutative field extending Lean 4 core's `Lean.Grind.Field`. -/
class OrdField (F : Type) extends Lean.Grind.Field F, LT F, LE F where
  le_iff_lt_or_eq : ∀ a b : F, a ≤ b ↔ a < b ∨ a = b
  zero_lt_one : (0 : F) < 1
  lt_irrefl : ∀ a : F, ¬ (a < a)
  lt_trans : ∀ {a b c : F}, a < b → b < c → a < c
  lt_total : ∀ a b : F, a < b ∨ a = b ∨ b < a
  add_lt_add_left : ∀ {a b : F}, a < b → ∀ c : F, c + a < c + b
  mul_pos : ∀ {a b : F}, (0 : F) < a → (0 : F) < b → (0 : F) < a * b

section FieldBasics

variable {F : Type} [OrdField F]

def natF : Nat → F
  | 0 => 0
  | n + 1 => natF n + 1

def powF (x : F) : Nat → F
  | 0 => 1
  | n + 1 => powF x n * x

theorem lt_asymm_f {a b : F} (h1 : a < b) (h2 : b < a) : False :=
  OrdField.lt_irrefl a (OrdField.lt_trans h1 h2)

theorem ne_of_lt_f {a b : F} (h : a < b) : a ≠ b :=
  fun heq => OrdField.lt_irrefl a (heq ▸ h)

theorem ne_of_gt_f {a b : F} (h : b < a) : a ≠ b :=
  fun heq => OrdField.lt_irrefl b (heq ▸ h)

theorem le_refl_f (a : F) : a ≤ a := (OrdField.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_lt_f {a b : F} (h : a < b) : a ≤ b := (OrdField.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem le_trans_f {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_lt_f (OrdField.lt_trans h1 h2)
    · exact le_of_lt_f h1
  · exact h2

theorem lt_of_le_of_lt_f {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h2

theorem lt_of_lt_of_le_f {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OrdField.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact OrdField.lt_trans h1 h2
  · exact h1

theorem le_antisymm_f {a b : F} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OrdField.le_iff_lt_or_eq b a).mp h2 with h2 | rfl
    · exact False.elim (lt_asymm_f h1 h2)
    · rfl
  · rfl

theorem add_lt_add_right_f {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  have h1 := OrdField.add_lt_add_left h c
  have e1 : c + a = a + c := by grind
  have e2 : c + b = b + c := by grind
  rw [e1, e2] at h1; exact h1

theorem add_le_add_left_f {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (OrdField.add_lt_add_left h c)
  · exact le_refl_f _

theorem add_le_add_right_f {a b : F} (h : a ≤ b) (c : F) : a + c ≤ b + c := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (add_lt_add_right_f h c)
  · exact le_refl_f _

theorem add_le_add_f {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans_f (add_le_add_right_f h1 c) (add_le_add_left_f h2 b)

theorem add_lt_add_f {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  OrdField.lt_trans (add_lt_add_right_f h1 c) (OrdField.add_lt_add_left h2 b)

theorem add_pos_f {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a + b := by
  have h := add_lt_add_f ha hb
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h; exact h

theorem add_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a + b := by
  have h := add_le_add_f ha hb
  have e : (0 : F) + 0 = 0 := by grind
  rw [e] at h; exact h

theorem sub_pos_of_lt_f {a b : F} (h : a < b) : (0 : F) < b - a := by
  have h1 := add_lt_add_right_f h (-a)
  have e1 : a + -a = (0 : F) := by grind
  have e2 : b + -a = b - a := by grind
  rw [e1, e2] at h1; exact h1

theorem lt_of_sub_pos_f {a b : F} (h : (0 : F) < b - a) : a < b := by
  have h1 := add_lt_add_right_f h a
  have e1 : (0 : F) + a = a := by grind
  have e2 : (b - a) + a = b := by grind
  rw [e1, e2] at h1; exact h1

theorem sub_nonneg_of_le_f {a b : F} (h : a ≤ b) : (0 : F) ≤ b - a := by
  rcases (OrdField.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_lt_f (sub_pos_of_lt_f h)
  · have e : a - a = (0 : F) := by grind
    rw [e]; exact le_refl_f 0

theorem le_of_sub_nonneg_f {a b : F} (h : (0 : F) ≤ b - a) : a ≤ b := by
  rcases (OrdField.le_iff_lt_or_eq 0 (b - a)).mp h with h | heq
  · exact le_of_lt_f (lt_of_sub_pos_f h)
  · have : a = b := by grind
    rw [this]; exact le_refl_f b

theorem neg_pos_of_neg_f {a : F} (h : a < 0) : (0 : F) < -a := by
  have h1 := sub_pos_of_lt_f h
  have e : (0 : F) - a = -a := by grind
  rw [e] at h1; exact h1

theorem neg_le_neg_f {a b : F} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg_f
  have e : -a - -b = b - a := by grind
  rw [e]; exact sub_nonneg_of_le_f h

theorem sub_le_sub_f {a b c d : F} (h1 : a ≤ b) (h2 : d ≤ c) : a - c ≤ b - d := by
  have e1 : a - c = a + -c := by grind
  have e2 : b - d = b + -d := by grind
  rw [e1, e2]; exact add_le_add_f h1 (neg_le_neg_f h2)

theorem mul_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b) : (0 : F) ≤ a * b := by
  rcases (OrdField.le_iff_lt_or_eq 0 a).mp ha with ha | ha
  · rcases (OrdField.le_iff_lt_or_eq 0 b).mp hb with hb | hb
    · exact le_of_lt_f (OrdField.mul_pos ha hb)
    · rw [← hb]; have e : a * 0 = (0 : F) := by grind
      rw [e]; exact le_refl_f 0
  · rw [← ha]; have e : (0 : F) * b = 0 := by grind
    rw [e]; exact le_refl_f 0

theorem mul_lt_mul_of_pos_left_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : c * a < c * b := by
  apply lt_of_sub_pos_f
  have e : c * b - c * a = c * (b - a) := by grind
  rw [e]; exact OrdField.mul_pos hc (sub_pos_of_lt_f h)

theorem mul_lt_mul_of_pos_right_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : a * c < b * c := by
  have h1 := mul_lt_mul_of_pos_left_f h hc
  have e1 : c * a = a * c := by grind
  have e2 : c * b = b * c := by grind
  rw [e1, e2] at h1; exact h1

theorem mul_le_mul_of_nonneg_left_f {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg_f
  have e : c * b - c * a = c * (b - a) := by grind
  rw [e]; exact mul_nonneg_f hc (sub_nonneg_of_le_f h)

theorem mul_le_mul_of_nonneg_right_f {a b c : F} (h : a ≤ b) (hc : (0 : F) ≤ c) : a * c ≤ b * c := by
  have h1 := mul_le_mul_of_nonneg_left_f h hc
  have e1 : c * a = a * c := by grind
  have e2 : c * b = b * c := by grind
  rw [e1, e2] at h1; exact h1

theorem sq_nonneg_f (a : F) : (0 : F) ≤ a * a := by
  rcases OrdField.lt_total a 0 with h | rfl | h
  · have hn := neg_pos_of_neg_f h
    have hp := OrdField.mul_pos hn hn
    have e : (-a) * (-a) = a * a := by grind
    rw [e] at hp; exact le_of_lt_f hp
  · have e : (0 : F) * 0 = 0 := by grind
    rw [e]; exact le_refl_f 0
  · exact le_of_lt_f (OrdField.mul_pos h h)

theorem sq_pos_of_ne_zero_f {a : F} (ha : a ≠ 0) : (0 : F) < a * a := by
  rcases OrdField.lt_total a 0 with h | rfl | h
  · have hn := neg_pos_of_neg_f h
    have hp := OrdField.mul_pos hn hn
    have e : (-a) * (-a) = a * a := by grind
    rw [e] at hp; exact hp
  · exact False.elim (ha rfl)
  · exact OrdField.mul_pos h h

theorem sq_le_sq_of_nonneg_f {a b : F} (_ha : (0 : F) ≤ a) (hb : (0 : F) ≤ b)
    (h : a * a ≤ b * b) : a ≤ b := by
  rcases OrdField.lt_total a b with hlt | rfl | hgt
  · exact le_of_lt_f hlt
  · exact le_refl_f a
  · have hpos : (0 : F) < a - b := sub_pos_of_lt_f hgt
    have hsum : (0 : F) < a + b := by
      have hb0 : (0 : F) < a := lt_of_le_of_lt_f hb hgt
      have h1 := add_le_add_left_f hb a
      have e : a + 0 = a := by grind
      rw [e] at h1
      exact lt_of_lt_of_le_f hb0 h1
    have hdiff : (0 : F) < a * a - b * b := by
      have e : a * a - b * b = (a - b) * (a + b) := by grind
      rw [e]; exact OrdField.mul_pos hpos hsum
    have hcontra : b * b < a * a := lt_of_sub_pos_f hdiff
    exact False.elim (OrdField.lt_irrefl _ (lt_of_le_of_lt_f h hcontra))

theorem inv_pos_f {a : F} (ha : (0 : F) < a) : (0 : F) < a⁻¹ := by
  have hne : a ≠ 0 := ne_of_gt_f ha
  rcases OrdField.lt_total a⁻¹ 0 with h | h | h
  · have hp := OrdField.mul_pos ha (neg_pos_of_neg_f h)
    have e : a * (-a⁻¹) = -(1 : F) := by grind
    rw [e] at hp
    have h2 := add_pos_f OrdField.zero_lt_one hp
    have e2 : (1 : F) + -(1 : F) = 0 := by grind
    rw [e2] at h2; exact False.elim (OrdField.lt_irrefl 0 h2)
  · have e : a * a⁻¹ = 1 := by grind
    rw [h] at e
    have e0 : a * 0 = (0 : F) := by grind
    rw [e0] at e
    exact False.elim (ne_of_lt_f OrdField.zero_lt_one e)
  · exact h

theorem div_pos_f {a b : F} (ha : (0 : F) < a) (hb : (0 : F) < b) : (0 : F) < a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]; exact OrdField.mul_pos ha (inv_pos_f hb)

theorem div_nonneg_f {a b : F} (ha : (0 : F) ≤ a) (hb : (0 : F) < b) : (0 : F) ≤ a / b := by
  have e : a / b = a * b⁻¹ := by grind
  rw [e]; exact mul_nonneg_f ha (le_of_lt_f (inv_pos_f hb))

theorem div_le_div_of_pos_f {a b c : F} (h : a ≤ b) (hc : (0 : F) < c) : a / c ≤ b / c := by
  have e1 : a / c = a * c⁻¹ := by grind
  have e2 : b / c = b * c⁻¹ := by grind
  rw [e1, e2]; exact mul_le_mul_of_nonneg_right_f h (le_of_lt_f (inv_pos_f hc))

theorem div_lt_div_of_pos_f {a b c : F} (h : a < b) (hc : (0 : F) < c) : a / c < b / c := by
  have e1 : a / c = a * c⁻¹ := by grind
  have e2 : b / c = b * c⁻¹ := by grind
  rw [e1, e2]; exact mul_lt_mul_of_pos_right_f h (inv_pos_f hc)

theorem le_div_iff_mul_le_f {a b c : F} (hc : (0 : F) < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f hc)
    have e : (b / c) * c = b := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_pos_f h hc
    have e : (a * c) / c = a := by grind
    rw [e] at h1; exact h1

theorem div_le_iff_le_mul_f {a b c : F} (hc : (0 : F) < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right_f h (le_of_lt_f hc)
    have e : (a / c) * c = a := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := div_le_div_of_pos_f h hc
    have e : (b * c) / c = b := by grind
    rw [e] at h1; exact h1

theorem div_lt_iff_lt_mul_f {a b c : F} (hc : (0 : F) < c) : a / c < b ↔ a < b * c := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right_f h hc
    have e : (a / c) * c = a := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := div_lt_div_of_pos_f h hc
    have e : (b * c) / c = b := by grind
    rw [e] at h1; exact h1

theorem lt_div_iff_mul_lt_f {a b c : F} (hc : (0 : F) < c) : a < b / c ↔ a * c < b := by
  have hne : c ≠ 0 := ne_of_gt_f hc
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right_f h hc
    have e : (b / c) * c = b := by grind
    rw [e] at h1; exact h1
  · intro h
    have h1 := div_lt_div_of_pos_f h hc
    have e : (a * c) / c = a := by grind
    rw [e] at h1; exact h1

theorem two_pos_f : (0 : F) < (2 : F) := by
  have e : (2 : F) = 1 + 1 := by grind
  rw [e]; exact add_pos_f OrdField.zero_lt_one OrdField.zero_lt_one

theorem four_pos_f : (0 : F) < (4 : F) := by
  have e : (4 : F) = 2 + 2 := by grind
  rw [e]; exact add_pos_f two_pos_f two_pos_f

theorem natF_nonneg (n : Nat) : (0 : F) ≤ natF n := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    change (0 : F) ≤ natF k + 1
    exact add_nonneg_f ih (le_of_lt_f OrdField.zero_lt_one)

theorem natF_pos {n : Nat} (hn : 0 < n) : (0 : F) < natF n := by
  cases n with
  | zero => omega
  | succ k =>
    change (0 : F) < natF k + 1
    have h0 : (0 : F) ≤ natF k := natF_nonneg k
    have h1 := add_le_add_right_f h0 (1 : F)
    have e : (0 : F) + 1 = 1 := by grind
    rw [e] at h1
    exact lt_of_lt_of_le_f OrdField.zero_lt_one h1

theorem powF_nonneg {x : F} (hx : (0 : F) ≤ x) (n : Nat) : (0 : F) ≤ powF x n := by
  induction n with
  | zero => exact le_of_lt_f OrdField.zero_lt_one
  | succ k ih => exact mul_nonneg_f ih hx

theorem powF_pos {x : F} (hx : (0 : F) < x) (n : Nat) : (0 : F) < powF x n := by
  induction n with
  | zero => exact OrdField.zero_lt_one
  | succ k ih => exact OrdField.mul_pos ih hx

theorem powF_le_one {x : F} (hx0 : (0 : F) ≤ x) (hx1 : x ≤ 1) (n : Nat) : powF x n ≤ 1 := by
  induction n with
  | zero => exact le_refl_f 1
  | succ k ih =>
    have h1 := mul_le_mul_of_nonneg_right_f ih hx0
    have e : (1 : F) * x = x := by grind
    rw [e] at h1; exact le_trans_f h1 hx1

/-- Exact Bernoulli inequality `(1 + d)^n >= 1 + n * d` for `d >= 0`. -/
theorem bernoulli_ineq_f {d : F} (hd : (0 : F) ≤ d) (n : Nat) :
    1 + natF n * d ≤ powF (1 + d) n := by
  induction n with
  | zero =>
    change 1 + (0 : F) * d ≤ 1
    have e : (1 : F) + (0 : F) * d = 1 := by grind
    rw [e]; exact le_refl_f 1
  | succ k ih =>
    change 1 + (natF k + 1) * d ≤ powF (1 + d) k * (1 + d)
    have h1d : (0 : F) ≤ 1 + d := add_nonneg_f (le_of_lt_f OrdField.zero_lt_one) hd
    have hmul := mul_le_mul_of_nonneg_right_f ih h1d
    have hquad : (0 : F) ≤ natF k * (d * d) := mul_nonneg_f (natF_nonneg k) (sq_nonneg_f d)
    have hstep : 1 + (natF k + 1) * d ≤ (1 + natF k * d) * (1 + d) := by
      apply le_of_sub_nonneg_f
      have e : (1 + natF k * d) * (1 + d) - (1 + (natF k + 1) * d) = natF k * (d * d) := by grind
      rw [e]; exact hquad
    exact le_trans_f hstep hmul

/-- Exact sum over `0 .. n-1` in `F`. -/
def natSum (n : Nat) (f : Nat → F) : F :=
  match n with
  | 0 => 0
  | k + 1 => natSum k f + f k

theorem natSum_nonneg (n : Nat) (f : Nat → F) (hf : ∀ k, k < n → (0 : F) ≤ f k) :
    (0 : F) ≤ natSum n f := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    change (0 : F) ≤ natSum k f + f k
    exact add_nonneg_f (ih fun j hj => hf j (by omega)) (hf k (by omega))

theorem natSum_le_natSum (n : Nat) (f g : Nat → F) (hfg : ∀ k, k < n → f k ≤ g k) :
    natSum n f ≤ natSum n g := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    change natSum k f + f k ≤ natSum k g + g k
    exact add_le_add_f (ih fun j hj => hfg j (by omega)) (hfg k (by omega))

/-- Exact finite sum over `Fin n`. -/
def finSum : {n : Nat} → (Fin n → F) → F
  | 0, _ => 0
  | _ + 1, f => finSum (fun i : Fin _ => f i.castSucc) + f ⟨_, Nat.lt_succ_self _⟩

theorem finSum_zero (n : Nat) : finSum (fun _ : Fin n => (0 : F)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => change finSum (fun _ : Fin k => (0 : F)) + 0 = 0; rw [ih]; grind

theorem finSum_add {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => change (0 : F) = 0 + 0; grind
  | succ k ih =>
    change finSum (fun i : Fin k => f i.castSucc + g i.castSucc) +
      (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) =
      (finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) +
      (finSum (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih]; grind

theorem finSum_sub {n : Nat} (f g : Fin n → F) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => change (0 : F) = 0 - 0; grind
  | succ k ih =>
    change finSum (fun i : Fin k => f i.castSucc - g i.castSucc) +
      (f ⟨k, Nat.lt_succ_self k⟩ - g ⟨k, Nat.lt_succ_self k⟩) =
      (finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) -
      (finSum (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih]; grind

theorem finSum_smul_left {n : Nat} (c : F) (f : Fin n → F) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => change (0 : F) = c * 0; grind
  | succ k ih =>
    change finSum (fun i : Fin k => c * f i.castSucc) + c * f ⟨k, Nat.lt_succ_self k⟩ =
      c * (finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩)
    rw [ih]; grind

theorem finSum_smul_right {n : Nat} (f : Fin n → F) (c : F) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => change (0 : F) = 0 * c; grind
  | succ k ih =>
    change finSum (fun i : Fin k => f i.castSucc * c) + f ⟨k, Nat.lt_succ_self k⟩ * c =
      (finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) * c
    rw [ih]; grind

theorem finSum_nonneg {n : Nat} (f : Fin n → F) (hf : ∀ i, (0 : F) ≤ f i) :
    (0 : F) ≤ finSum f := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    change (0 : F) ≤ finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    exact add_nonneg_f (ih (fun i => f i.castSucc) (fun i => hf i.castSucc)) (hf _)

theorem finSum_le_finSum {n : Nat} (f g : Fin n → F) (hfg : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => exact le_refl_f 0
  | succ k ih =>
    change finSum (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ ≤
      finSum (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    exact add_le_add_f (ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hfg i.castSucc)) (hfg _)

theorem finSum_comm {n m : Nat} (f : Fin n → Fin m → F) :
    finSum (fun i => finSum (fun j => f i j)) = finSum (fun j => finSum (fun i => f i j)) := by
  induction n with
  | zero =>
    change (0 : F) = finSum (fun _ : Fin m => (0 : F))
    rw [finSum_zero]
  | succ k ih =>
    change finSum (fun i : Fin k => finSum (fun j => f i.castSucc j)) +
      finSum (fun j => f ⟨k, Nat.lt_succ_self k⟩ j) =
      finSum (fun j => finSum (fun i : Fin k => f i.castSucc j) + f ⟨k, Nat.lt_succ_self k⟩ j)
    rw [ih, finSum_add]

theorem finSum_congr {n : Nat} {f g : Fin n → F} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  have heq : f = g := funext h
  rw [heq]

theorem finSum2_eq (f : Fin 2 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  change (0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩ = f ⟨0, by omega⟩ + f ⟨1, by omega⟩
  grind

theorem finSum4_eq (f : Fin 4 → F) :
    finSum f = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩ := by
  change (((0 + f ⟨0, by omega⟩) + f ⟨1, by omega⟩) + f ⟨2, by omega⟩) + f ⟨3, by omega⟩ =
    f ⟨0, by omega⟩ + f ⟨1, by omega⟩ + f ⟨2, by omega⟩ + f ⟨3, by omega⟩
  grind

/-! ### Headline Algebraic Inequalities over `OrdField F` -/

/-- Exact AM-GM inequality via square-root witness: if `s >= 0` and `s * s = x * y`
    with `x >= 0, y >= 0`, then `2 * s <= x + y` (and `2 * s = x + y` iff `x = y`). -/
theorem am_gm_sq {x y s : F} (hx : (0 : F) ≤ x) (hy : (0 : F) ≤ y)
    (hs : (0 : F) ≤ s) (hsq : s * s = x * y) :
    2 * s ≤ x + y := by
  have h1 : (0 : F) ≤ (x - y) * (x - y) := sq_nonneg_f (x - y)
  have hsqle : (2 * s) * (2 * s) ≤ (x + y) * (x + y) := by
    apply le_of_sub_nonneg_f
    have e : (x + y) * (x + y) - (2 * s) * (2 * s) = (x - y) * (x - y) := by grind
    rw [e]; exact h1
  exact sq_le_sq_of_nonneg_f (mul_nonneg_f (le_of_lt_f two_pos_f) hs) (add_nonneg_f hx hy) hsqle

theorem am_gm_sq_eq_iff {x y s : F} (hx : (0 : F) ≤ x) (hy : (0 : F) ≤ y)
    (hs : (0 : F) ≤ s) (hsq : s * s = x * y) :
    2 * s = x + y ↔ x = y := by
  constructor
  · intro heq
    have h0 : (x - y) * (x - y) = 0 := by
      have e : (x - y) * (x - y) = (x + y) * (x + y) - (2 * s) * (2 * s) := by grind
      rw [e, heq]; grind
    rcases OrdField.lt_total x y with hlt | he | hgt
    · have hne : x - y ≠ 0 := fun hsub => ne_of_lt_f hlt (by grind)
      have hpos := sq_pos_of_ne_zero_f hne
      rw [h0] at hpos; exact False.elim (OrdField.lt_irrefl 0 hpos)
    · exact he
    · have hne : x - y ≠ 0 := fun hsub => ne_of_gt_f hgt (by grind)
      have hpos := sq_pos_of_ne_zero_f hne
      rw [h0] at hpos; exact False.elim (OrdField.lt_irrefl 0 hpos)
  · intro hxy
    subst hxy
    have hsq' : s * s = x * x := hsq
    have hle1 : s ≤ x := sq_le_sq_of_nonneg_f hs hx (by rw [hsq']; exact le_refl_f _)
    have hle2 : x ≤ s := sq_le_sq_of_nonneg_f hx hs (by rw [hsq']; exact le_refl_f _)
    have hsx : s = x := le_antisymm_f hle1 hle2
    grind

/-- Exact Cauchy-Schwarz inequality over `Fin n` via Lagrange double-sum identity. -/
theorem lagrange_identity_finSum {n : Nat} (a b : Fin n → F) :
    2 * (finSum (fun i => a i * a i) * finSum (fun i => b i * b i) -
         finSum (fun i => a i * b i) * finSum (fun i => a i * b i)) =
    finSum (fun i => finSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) := by
  have expand : ∀ i j : Fin n,
      (a i * b j - a j * b i) * (a i * b j - a j * b i) =
      (a i * a i) * (b j * b j) + (a j * a j) * (b i * b i) - 2 * ((a i * b i) * (a j * b j)) := by
    intro i j; grind
  have h1 : finSum (fun i => finSum (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) =
            finSum (fun i => finSum (fun j =>
              ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) - 2 * ((a i * b i) * (a j * b j)))) :=
    finSum_congr fun i => finSum_congr fun j => expand i j
  rw [h1]
  have hsplit : ∀ i : Fin n,
      finSum (fun j => ((a i * a i) * (b j * b j) + (a j * a j) * (b i * b i)) -
                        2 * ((a i * b i) * (a j * b j))) =
      (a i * a i) * finSum (fun j => b j * b j) +
      finSum (fun j => a j * a j) * (b i * b i) -
      2 * ((a i * b i) * finSum (fun j => a j * b j)) := by
    intro i
    rw [finSum_sub, finSum_add, finSum_smul_left, finSum_smul_right,
        finSum_smul_left, finSum_smul_left]
  rw [finSum_congr hsplit, finSum_sub, finSum_add, finSum_smul_right, finSum_smul_left,
      finSum_smul_left, finSum_smul_right]
  grind

theorem cauchy_schwarz_finSum {n : Nat} (a b : Fin n → F) :
    finSum (fun i => a i * b i) * finSum (fun i => a i * b i) ≤
    finSum (fun i => a i * a i) * finSum (fun i => b i * b i) := by
  have hlag := lagrange_identity_finSum a b
  have hnn : (0 : F) ≤ finSum (fun i => finSum (fun j =>
      (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    finSum_nonneg _ fun i => finSum_nonneg _ fun j => sq_nonneg_f _
  rw [← hlag] at hnn
  apply le_of_sub_nonneg_f
  have h2 := div_nonneg_f hnn two_pos_f
  have hne2 : (2 : F) ≠ 0 := ne_of_gt_f two_pos_f
  have e : (2 * (finSum (fun i => a i * a i) * finSum (fun i => b i * b i) -
                 finSum (fun i => a i * b i) * finSum (fun i => a i * b i))) / 2 =
           finSum (fun i => a i * a i) * finSum (fun i => b i * b i) -
           finSum (fun i => a i * b i) * finSum (fun i => a i * b i) := by grind
  rw [e] at h2; exact h2

/-- Coarse-graining contraction of Bhattacharyya affinity on any block of size `n`:
    if `a_i >= 0, b_i >= 0` represent `sqrt(mu_i), sqrt(pi_i)` on a block `B`, and
    `M_block >= 0` satisfies `M_block^2 = (sum a_i^2)(sum b_i^2)`, then
    `sum a_i b_i <= M_block`. -/
theorem cauchy_schwarz_coarse_graining_block {n : Nat} (a b : Fin n → F) (M_block : F)
    (ha : ∀ i, (0 : F) ≤ a i) (hb : ∀ i, (0 : F) ≤ b i)
    (hM : (0 : F) ≤ M_block)
    (hMsq : M_block * M_block = finSum (fun i => a i * a i) * finSum (fun i => b i * b i)) :
    finSum (fun i => a i * b i) ≤ M_block := by
  have hcs := cauchy_schwarz_finSum a b
  rw [← hMsq] at hcs
  exact sq_le_sq_of_nonneg_f (finSum_nonneg _ fun i => mul_nonneg_f (ha i) (hb i)) hM hcs

/-- Brahmagupta-Fibonacci exact Hellinger identity:
    for `p^2 + q^2 = 1` and `r^2 + s^2 = 1`, `1 - (p r + q s)^2 = (p s - q r)^2`. -/
theorem brahmagupta_fibonacci_hellinger_identity {p q r s : F}
    (hpq : p * p + q * q = 1) (hrs : r * r + s * s = 1) :
    1 - (p * r + q * s) * (p * r + q * s) = (p * s - q * r) * (p * s - q * r) := by
  have e : (p * r + q * s) * (p * r + q * s) + (p * s - q * r) * (p * s - q * r) =
           (p * p + q * q) * (r * r + s * s) := by grind
  rw [hpq, hrs] at e
  grind

/-- Exact quadratic domination of Hellinger defect over linear probability margin:
    for `p^2 + q^2 = 1` and `r^2 + s^2 = 1`,
    `(p^2 - r^2)^2 <= (p s - q r)^2`. -/
theorem hellinger_ge_sq_diff {p q r s : F}
    (hpq : p * p + q * q = 1) (hrs : r * r + s * s = 1) :
    (p * p - r * r) * (p * p - r * r) ≤ (p * s - q * r) * (p * s - q * r) := by
  have hfactor : p * p - r * r = (p * s - q * r) * (p * s + q * r) := by
    have e1 : (p * s - q * r) * (p * s + q * r) = p * p * (s * s) - q * q * (r * r) := by grind
    have hs2 : s * s = 1 - r * r := by grind
    have hq2 : q * q = 1 - p * p := by grind
    rw [e1, hs2, hq2]; grind
  have hsum_le : (p * s + q * r) * (p * s + q * r) ≤ 1 := by
    have e : 1 - (p * s + q * r) * (p * s + q * r) = (p * r - q * s) * (p * r - q * s) := by
      have id1 : (p * s + q * r) * (p * s + q * r) + (p * r - q * s) * (p * r - q * s) =
                 (p * p + q * q) * (r * r + s * s) := by grind
      rw [hpq, hrs] at id1; grind
    apply le_of_sub_nonneg_f
    rw [e]; exact sq_nonneg_f _
  have h_nn : (0 : F) ≤ (p * s - q * r) * (p * s - q * r) := sq_nonneg_f _
  have hmul := mul_le_mul_of_nonneg_left_f hsum_le h_nn
  have e_lhs : (p * p - r * r) * (p * p - r * r) =
               ((p * s - q * r) * (p * s - q * r)) * ((p * s + q * r) * (p * s + q * r)) := by
    rw [hfactor]; grind
  have e_rhs : ((p * s - q * r) * (p * s - q * r)) * 1 = (p * s - q * r) * (p * s - q * r) := by grind
  rw [e_lhs]
  exact le_trans_f hmul (by rw [e_rhs]; exact le_refl_f _)

/-! ### Monotone Maclaurin Lower Brackets for `ln(u) = 2 atanh((u-1)/(u+1))` & Log-Hellinger -/

/-- `M`-th partial sum of `2 * atanh(t) = 2 * sum_{k=0}^M t^(2k+1) / (2k+1)`. -/
def atanhTwicePartial (M : Nat) (t : F) : F :=
  2 * natSum (M + 1) (fun k => powF t (2 * k + 1) / natF (2 * k + 1))

theorem atanhTwicePartial_mono {t : F} (ht : (0 : F) ≤ t) (M : Nat) :
    atanhTwicePartial M t ≤ atanhTwicePartial (M + 1) t := by
  unfold atanhTwicePartial
  apply mul_le_mul_of_nonneg_left_f _ (le_of_lt_f two_pos_f)
  change natSum (M + 1) (fun k => powF t (2 * k + 1) / natF (2 * k + 1)) ≤
         natSum (M + 1) (fun k => powF t (2 * k + 1) / natF (2 * k + 1)) +
         powF t (2 * (M + 1) + 1) / natF (2 * (M + 1) + 1)
  have hterm : (0 : F) ≤ powF t (2 * (M + 1) + 1) / natF (2 * (M + 1) + 1) :=
    div_nonneg_f (powF_nonneg ht _) (natF_pos (by omega))
  have hadd := add_le_add_left_f hterm (natSum (M + 1) (fun k => powF t (2 * k + 1) / natF (2 * k + 1)))
  have e : natSum (M + 1) (fun k => powF t (2 * k + 1) / natF (2 * k + 1)) + 0 =
           natSum (M + 1) (fun k => powF t (2 * k + 1) / natF (2 * k + 1)) := by grind
  rw [e] at hadd; exact hadd

theorem atanhTwicePartial_ge_linear {t : F} (ht : (0 : F) ≤ t) (M : Nat) :
    2 * t ≤ atanhTwicePartial M t := by
  induction M with
  | zero =>
    change 2 * t ≤ 2 * (0 + (1 * t) / (0 + 1))
    have h1 : ((0 : F) + 1) ≠ 0 := ne_of_gt_f (by
      have e : (0 : F) + 1 = 1 := by grind
      rw [e]; exact OrdField.zero_lt_one)
    have e : 2 * (0 + (1 * t) / (0 + 1)) = 2 * t := by grind
    rw [e]; exact le_refl_f _
  | succ k ih =>
    exact le_trans_f ih (atanhTwicePartial_mono ht k)

/-- Exact Log-Hellinger algebraic core: for every `u >= 1` and every `M : Nat`,
    `(u^2 - 1) * (2 * atanhTwicePartial M ((u - 1) / (u + 1))) >= 4 * (u - 1)^2`,
    which yields `(a - b) * ln(a / b) >= 4 * (sqrt a - sqrt b)^2` in the `M -> infinity` limit. -/
theorem log_hellinger_partial_sum_bound {u : F} (hu : (1 : F) ≤ u) (M : Nat) :
    4 * ((u - 1) * (u - 1)) ≤
    (u * u - 1) * (2 * atanhTwicePartial M ((u - 1) / (u + 1))) := by
  have hu1_pos : (0 : F) < u + 1 := by
    have h0 : (0 : F) < 1 := OrdField.zero_lt_one
    have hu_pos : (0 : F) < u := lt_of_lt_of_le_f h0 hu
    exact add_pos_f hu_pos h0
  have hu1_ne : u + 1 ≠ 0 := ne_of_gt_f hu1_pos
  have hsub_nn : (0 : F) ≤ u - 1 := sub_nonneg_of_le_f hu
  have ht_nn : (0 : F) ≤ (u - 1) / (u + 1) := div_nonneg_f hsub_nn hu1_pos
  have hatanh := atanhTwicePartial_ge_linear ht_nn M
  have h2 := mul_le_mul_of_nonneg_left_f hatanh (le_of_lt_f two_pos_f)
  have hu2_nn : (0 : F) ≤ u * u - 1 := by
    have e : u * u - 1 = (u - 1) * (u + 1) := by grind
    rw [e]; exact mul_nonneg_f hsub_nn (le_of_lt_f hu1_pos)
  have hmul := mul_le_mul_of_nonneg_left_f h2 hu2_nn
  have e_lhs : (u * u - 1) * (2 * (2 * ((u - 1) / (u + 1)))) = 4 * ((u - 1) * (u - 1)) := by grind
  rw [e_lhs] at hmul; exact hmul

/-! ### 4-Strong-Convexity Binary-KL Maintenance Dissipation Floors -/

/-- Exact discrete-time 4-strong-convexity contraction theorem:
    if `g` is 4-strongly convex at `p' = (1 - lam) * p + lam * piB` with `g(piB) = 0`, then
    `g(p) - g(p') >= lam * g(p) + 2 * lam * (1 - lam) * (p - piB)^2`. -/
theorem strong_convexity_discrete_kl_step {gp gp' lam p piB : F}
    (hstrong : gp' ≤ (1 - lam) * gp - 2 * lam * (1 - lam) * ((p - piB) * (p - piB))) :
    lam * gp + 2 * lam * (1 - lam) * ((p - piB) * (p - piB)) ≤ gp - gp' := by
  apply le_of_sub_nonneg_f
  have h1 := sub_nonneg_of_le_f hstrong
  have e : gp - gp' - (lam * gp + 2 * lam * (1 - lam) * ((p - piB) * (p - piB))) =
           (1 - lam) * gp - 2 * lam * (1 - lam) * ((p - piB) * (p - piB)) - gp' := by grind
  rw [e]; exact h1

/-- Combining 4-strong convexity with Pinsker `g(p) >= 2 (p - piB)^2` gives the exact
    asymptotically sharp rational floor `Delta D_2 >= 2 * lam * (2 - lam) * (p - piB)^2`. -/
theorem strong_convexity_discrete_pinsker_floor {gp gp' lam p piB : F}
    (hlam : (0 : F) ≤ lam)
    (hpinsker : 2 * ((p - piB) * (p - piB)) ≤ gp)
    (hstrong : gp' ≤ (1 - lam) * gp - 2 * lam * (1 - lam) * ((p - piB) * (p - piB))) :
    2 * lam * (2 - lam) * ((p - piB) * (p - piB)) ≤ gp - gp' := by
  have hstep := strong_convexity_discrete_kl_step hstrong
  have hmul := mul_le_mul_of_nonneg_left_f hpinsker hlam
  have hadd := add_le_add_right_f hmul (2 * lam * (1 - lam) * ((p - piB) * (p - piB)))
  have e : lam * (2 * ((p - piB) * (p - piB))) + 2 * lam * (1 - lam) * ((p - piB) * (p - piB)) =
           2 * lam * (2 - lam) * ((p - piB) * (p - piB)) := by grind
  rw [e] at hadd
  exact le_trans_f hadd hstep

/-- Continuous-time 4-strong-convexity dissipation rate floor:
    from `0 = g(piB) >= g(p) + g'(p)*(piB - p) + 2*(p - piB)^2` and Pinsker `g(p) >= 2*(p - piB)^2`,
    `gamma * (p - piB) * g'(p) >= gamma * (g(p) + 2*(p - piB)^2) >= 4 * gamma * (p - piB)^2`. -/
theorem strong_convexity_continuous_kl_rate {gp gprime gamma p piB : F}
    (hgamma : (0 : F) ≤ gamma)
    (hpinsker : 2 * ((p - piB) * (p - piB)) ≤ gp)
    (hconv : gp + gprime * (piB - p) + 2 * ((p - piB) * (p - piB)) ≤ 0) :
    4 * gamma * ((p - piB) * (p - piB)) ≤ gamma * ((p - piB) * gprime) := by
  have h1 : gp + 2 * ((p - piB) * (p - piB)) ≤ (p - piB) * gprime := by
    apply le_of_sub_nonneg_f
    have h0 := sub_nonneg_of_le_f hconv
    have e : (p - piB) * gprime - (gp + 2 * ((p - piB) * (p - piB))) =
             0 - (gp + gprime * (piB - p) + 2 * ((p - piB) * (p - piB))) := by grind
    rw [e]; exact h0
  have h2 : 4 * ((p - piB) * (p - piB)) ≤ gp + 2 * ((p - piB) * (p - piB)) := by
    have ha := add_le_add_right_f hpinsker (2 * ((p - piB) * (p - piB)))
    have e : 2 * ((p - piB) * (p - piB)) + 2 * ((p - piB) * (p - piB)) =
             4 * ((p - piB) * (p - piB)) := by grind
    rw [e] at ha; exact ha
  have h3 := mul_le_mul_of_nonneg_left_f (le_trans_f h2 h1) hgamma
  have e : gamma * (4 * ((p - piB) * (p - piB))) = 4 * gamma * ((p - piB) * (p - piB)) := by grind
  rw [e] at h3; exact h3

end FieldBasics

/-! ### Constructive Exact Rational Field `QField` -/

private structure QRaw where
  num : Int
  den : Int
  den_pos : 0 < den

private def qEq (a b : QRaw) : Prop := a.num * b.den = b.num * a.den

/-- Quotient rational field `QField`, constructively witnessing `OrdField`. -/
def QField : Type := Quot qEq

namespace QField

def ofInt (z : Int) : QField := Quot.mk qEq ⟨z, 1, by omega⟩
def ofRat (p q : Int) (hq : 0 < q) : QField := Quot.mk qEq ⟨p, q, hq⟩

private def qAddRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def qMulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

private def qNegRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

private def qInvRaw (a : QRaw) : QRaw :=
  if h1 : 0 < a.num then ⟨a.den, a.num, h1⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by omega⟩

private def qAdd : QField → QField → QField :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk qEq (qAddRaw a b)) (by
      intro b1 b2 hb; apply Quot.sound; unfold qEq qAddRaw at *; dsimp; grind))
    (by
      intro a1 a2 ha; funext y; refine Quot.inductionOn y fun b => ?_
      apply Quot.sound; unfold qEq qAddRaw at *; dsimp; grind)

private def qMul : QField → QField → QField :=
  Quot.lift
    (fun a => Quot.lift (fun b => Quot.mk qEq (qMulRaw a b)) (by
      intro b1 b2 hb; apply Quot.sound; unfold qEq qMulRaw at *; dsimp; grind))
    (by
      intro a1 a2 ha; funext y; refine Quot.inductionOn y fun b => ?_
      apply Quot.sound; unfold qEq qMulRaw at *; dsimp; grind)

private def qNeg : QField → QField :=
  Quot.lift (fun a => Quot.mk qEq (qNegRaw a)) (by
    intro a1 a2 ha; apply Quot.sound; unfold qEq qNegRaw at *; dsimp; grind)

private def qInv : QField → QField :=
  Quot.lift (fun a => Quot.mk qEq (qInvRaw a)) (by
    intro a b hab
    have hab' : a.num * b.den = b.num * a.den := hab
    have had := a.den_pos
    have hbd := b.den_pos
    apply Quot.sound
    unfold qEq qInvRaw
    split <;> rename_i h1
    · have hbpos : 0 < b.num := by
        have : 0 < b.num * a.den := by rw [← hab']; exact Int.mul_pos h1 hbd
        exact Classical.byContradiction fun hnb => by
          have : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
      simp only [hbpos, ↓reduceDIte]; grind
    · split <;> rename_i h2
      · have hbn1 : ¬ (0 < b.num) := by
          intro hbp
          have : 0 < a.num * b.den := by rw [hab']; exact Int.mul_pos hbp had
          have : a.num * b.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
          omega
        have hbn2 : b.num < 0 := by
          have : b.num * a.den < 0 := by
            rw [← hab']
            have := Int.mul_pos (show 0 < -a.num by omega) hbd
            grind
          exact Classical.byContradiction fun hnb => by
            have : 0 ≤ b.num * a.den := Int.mul_nonneg (by omega) (by omega)
            omega
        simp only [hbn1, hbn2, ↓reduceDIte]; grind
      · have ha0 : a.num = 0 := by omega
        have hb0 : b.num = 0 := by
          have : b.num * a.den = 0 := by rw [← hab', ha0]; simp
          rcases Int.mul_eq_zero.mp this with h | h
          · exact h
          · omega
        simp [hb0])

private def qLt : QField → QField → Prop :=
  Quot.lift
    (fun a => Quot.lift (fun b => a.num * b.den < b.num * a.den) (by
      intro b1 b2 hb
      have hb' : b1.num * b2.den = b2.num * b1.den := hb
      have h1 := b1.den_pos; have h2 := b2.den_pos
      apply propext; constructor <;> intro hlt
      · have hm := Int.mul_lt_mul_of_pos_right hlt h2
        have e1 : a.num * b1.den * b2.den = (a.num * b2.den) * b1.den := by grind
        have e2 : b1.num * a.den * b2.den = (b2.num * a.den) * b1.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega)
      · have hm := Int.mul_lt_mul_of_pos_right hlt h1
        have e1 : a.num * b2.den * b1.den = (a.num * b1.den) * b2.den := by grind
        have e2 : b2.num * a.den * b1.den = (b1.num * a.den) * b2.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega)))
    (by
      intro a1 a2 ha; funext y; refine Quot.inductionOn y fun b => ?_
      have ha' : a1.num * a2.den = a2.num * a1.den := ha
      have h1 := a1.den_pos; have h2 := a2.den_pos
      apply propext; constructor <;> intro hlt
      · have hm := Int.mul_lt_mul_of_pos_right hlt h2
        have e1 : a1.num * b.den * a2.den = (a2.num * b.den) * a1.den := by grind
        have e2 : b.num * a1.den * a2.den = (b.num * a2.den) * a1.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega)
      · have hm := Int.mul_lt_mul_of_pos_right hlt h1
        have e1 : a2.num * b.den * a1.den = (a1.num * b.den) * a2.den := by grind
        have e2 : b.num * a2.den * a1.den = (b.num * a1.den) * a2.den := by grind
        rw [e1, e2] at hm
        exact Int.lt_of_mul_lt_mul_right hm (by omega))

private def qPowNat (x : QField) : Nat → QField
  | 0 => ofInt 1
  | n + 1 => qMul (qPowNat x n) x

private def qPowInt (x : QField) : Int → QField
  | .ofNat n => qPowNat x n
  | .negSucc n => qInv (qPowNat x (n + 1))

instance : Zero QField := ⟨ofInt 0⟩
instance : One QField := ⟨ofInt 1⟩
instance : Add QField := ⟨qAdd⟩
instance : Mul QField := ⟨qMul⟩
instance : Neg QField := ⟨qNeg⟩
instance : Sub QField := ⟨fun x y => qAdd x (qNeg y)⟩
instance : Inv QField := ⟨qInv⟩
instance : Div QField := ⟨fun x y => qMul x (qInv y)⟩
instance : HPow QField Nat QField := ⟨qPowNat⟩
instance : HPow QField Int QField := ⟨qPowInt⟩
instance : NatCast QField := ⟨fun n => ofInt n⟩
instance : IntCast QField := ⟨ofInt⟩
instance : OfNat QField n := ⟨ofInt n⟩
instance : SMul Nat QField := ⟨fun n x => qMul (ofInt n) x⟩
instance : SMul Int QField := ⟨fun z x => qMul (ofInt z) x⟩
instance : LT QField := ⟨qLt⟩
instance : LE QField := ⟨fun x y => qLt x y ∨ x = y⟩

instance instOrdFieldQField : OrdField QField where
  add_zero := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qAddRaw; dsimp; grind)
  add_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by unfold qEq qAddRaw; dsimp; grind)
  add_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qAddRaw; dsimp; grind)
  mul_assoc := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  mul_one := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  one_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  left_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qAddRaw qMulRaw; dsimp; grind)
  right_distrib := fun x y z => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c => Quot.sound (by unfold qEq qAddRaw qMulRaw; dsimp; grind)
  zero_mul := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  mul_zero := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => Quot.sound (by unfold qEq qAddRaw; dsimp; omega)
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qAddRaw qNegRaw; dsimp; grind)
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun k x => Quot.inductionOn x fun a => Quot.sound (by unfold qEq qMulRaw qNegRaw; dsimp; grind)
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun _ => rfl
  mul_comm := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.sound (by unfold qEq qMulRaw; dsimp; grind)
  div_eq_mul_inv := fun _ _ => rfl
  zero_ne_one := fun h => by
    have hlt : (0 : QField) < 1 := by change (0 : Int) * 1 < 1 * 1; omega
    have h0 : (0 : QField) < 0 := Eq.subst (motive := fun x => (0 : QField) < x) h.symm hlt
    exact Int.lt_irrefl _ h0
  inv_zero := rfl
  mul_inv_cancel := fun {x} hx => Quot.inductionOn x (fun a ha => by
    have hnz : a.num ≠ 0 := by
      intro h0; apply ha; exact Quot.sound (by unfold qEq; dsimp; grind)
    apply Quot.sound; unfold qEq qMulRaw qInvRaw
    split <;> rename_i h1
    · dsimp; grind
    · split <;> rename_i h2
      · dsimp; grind
      · omega) hx
  zpow_zero := fun _ => rfl
  zpow_succ := fun _ _ => rfl
  zpow_neg := fun x k => by
    cases k with
    | ofNat n =>
        cases n with
        | zero => exact Quot.sound (by unfold qEq qInvRaw; dsimp)
        | succ m => rfl
    | negSucc m =>
        change qPowNat x (m + 1) = qInv (qInv (qPowNat x (m + 1)))
        generalize qPowNat x (m + 1) = y
        refine Quot.inductionOn y fun a => ?_
        apply Quot.sound; unfold qEq qInvRaw
        split <;> rename_i h1
        · have had := a.den_pos
          simp only [had, ↓reduceDIte]
        · split <;> rename_i h2
          · have had := a.den_pos
            have h1' : ¬ (0 < -a.den) := by omega
            have h2' : -a.den < 0 := by omega
            simp only [h1', h2', ↓reduceDIte]; grind
          · have h0 : a.num = 0 := by omega
            simp [h0]
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  zero_lt_one := by change (0 : Int) * 1 < 1 * 1; omega
  lt_irrefl := fun x => Quot.inductionOn x fun a => Int.lt_irrefl _
  lt_trans := fun {x y z} => Quot.inductionOn x fun a => Quot.inductionOn y fun b =>
    Quot.inductionOn z fun c hab hbc => by
      change a.num * c.den < c.num * a.den
      have hab' : a.num * b.den < b.num * a.den := hab
      have hbc' : b.num * c.den < c.num * b.den := hbc
      have ha := a.den_pos; have hb := b.den_pos; have hc := c.den_pos
      have h1 := Int.mul_lt_mul_of_pos_right hab' hc
      have h2 := Int.mul_lt_mul_of_pos_right hbc' ha
      have h3 : (a.num * c.den) * b.den < (c.num * a.den) * b.den := by
        have e1 : (a.num * c.den) * b.den = a.num * b.den * c.den := by grind
        have e2 : b.num * a.den * c.den = b.num * c.den * a.den := by grind
        have e3 : (c.num * a.den) * b.den = c.num * b.den * a.den := by grind
        rw [e1, e3]; exact Int.lt_trans h1 (by rw [e2]; exact h2)
      exact Int.lt_of_mul_lt_mul_right h3 (by omega)
  lt_total := fun x y => Quot.inductionOn x fun a => Quot.inductionOn y fun b => by
    change a.num * b.den < b.num * a.den ∨ Quot.mk qEq a = Quot.mk qEq b ∨ b.num * a.den < a.num * b.den
    rcases Int.lt_trichotomy (a.num * b.den) (b.num * a.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quot.sound h))
    · exact Or.inr (Or.inr h)
  add_lt_add_left := fun {x y} hxy z => by
    revert hxy
    refine Quot.inductionOn x fun a => Quot.inductionOn y fun b => Quot.inductionOn z fun c hab => ?_
    change (c.num * a.den + a.num * c.den) * (c.den * b.den) <
           (c.num * b.den + b.num * c.den) * (c.den * a.den)
    have hab' : a.num * b.den < b.num * a.den := hab
    have hcc : 0 < c.den * c.den := Int.mul_pos c.den_pos c.den_pos
    have hm := Int.mul_lt_mul_of_pos_right hab' hcc
    have e1 : (c.num * a.den + a.num * c.den) * (c.den * b.den) =
              c.num * c.den * a.den * b.den + a.num * b.den * (c.den * c.den) := by grind
    have e2 : (c.num * b.den + b.num * c.den) * (c.den * a.den) =
              c.num * c.den * a.den * b.den + b.num * a.den * (c.den * c.den) := by grind
    rw [e1, e2]; omega
  mul_pos := fun {x y} hx hy => by
    revert hx hy
    refine Quot.inductionOn x fun a => Quot.inductionOn y fun b ha hb => ?_
    change (0 : Int) * (a.den * b.den) < (a.num * b.num) * 1
    have ha' : 0 < a.num := by
      have : (0 : Int) * a.den < a.num * 1 := ha; omega
    have hb' : 0 < b.num := by
      have : (0 : Int) * b.den < b.num * 1 := hb; omega
    have hm := Int.mul_pos ha' hb'
    omega

theorem ofRat_lt_ofRat {p1 q1 p2 q2 : Int} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * q2 < p2 * q1) : ofRat p1 q1 hq1 < ofRat p2 q2 hq2 := h

theorem ofRat_eq_ofRat {p1 q1 p2 q2 : Int} (hq1 : 0 < q1) (hq2 : 0 < q2)
    (h : p1 * q2 = p2 * q1) : ofRat p1 q1 hq1 = ofRat p2 q2 hq2 := Quot.sound h

theorem ofRat_add {p1 q1 p2 q2 : Int} (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ofRat p1 q1 hq1 + ofRat p2 q2 hq2 = ofRat (p1 * q2 + p2 * q1) (q1 * q2) (Int.mul_pos hq1 hq2) :=
  rfl

theorem ofRat_sub {p1 q1 p2 q2 : Int} (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ofRat p1 q1 hq1 - ofRat p2 q2 hq2 = ofRat (p1 * q2 - p2 * q1) (q1 * q2) (Int.mul_pos hq1 hq2) :=
  Quot.sound (by unfold qEq qAddRaw qNegRaw; dsimp; grind)

theorem ofRat_mul {p1 q1 p2 q2 : Int} (hq1 : 0 < q1) (hq2 : 0 < q2) :
    ofRat p1 q1 hq1 * ofRat p2 q2 hq2 = ofRat (p1 * p2) (q1 * q2) (Int.mul_pos hq1 hq2) :=
  rfl

theorem ofRat_div_pos {p1 q1 p2 q2 : Int} (hq1 : 0 < q1) (hp2 : 0 < p2) (hq2 : 0 < q2) :
    ofRat p1 q1 hq1 / ofRat p2 q2 hq2 = ofRat (p1 * q2) (q1 * p2) (Int.mul_pos hq1 hp2) :=
  Quot.sound (by unfold qEq qMulRaw qInvRaw; simp only [hp2, ↓reduceDIte])

theorem ofNat_eq_ofRat (n : Nat) : (OfNat.ofNat n : QField) = ofRat (n : Int) 1 (by omega) := rfl

theorem ofRat_pos {p q : Int} (hp : 0 < p) (hq : 0 < q) : (0 : QField) < ofRat p q hq := by
  change (0 : Int) * q < p * 1; omega

theorem ofRat_neg {p q : Int} (hp : p < 0) (hq : 0 < q) : ofRat p q hq < (0 : QField) := by
  change p * 1 < (0 : Int) * q; omega

end QField

end MaintenanceConstraint
