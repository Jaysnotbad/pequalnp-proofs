import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24689 : (∀ (N w : ℕ), w < 2 ^ N → (w = 2 ^ N - 1 ↔ ∀ t : ℕ, t < N → Nat.testBit w t = true)) := by
  intro N w hw
  constructor
  · rintro rfl t ht
    rw [Nat.testBit_two_pow_sub_one]
    simp [ht]
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hi : i < N
    · simp [hi, h i hi]
    · simp only [hi, decide_false]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by norm_num) (by omega)))
