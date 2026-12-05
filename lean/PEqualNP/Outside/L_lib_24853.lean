import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24853 : (
  ∀ (r n m : ℕ) (prv : List ℕ), 1 ≤ n →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.prev 1, PEqualNP.UniformTemplate.Rule.not 1, PEqualNP.UniformTemplate.Rule.prev 8, PEqualNP.UniformTemplate.Rule.prev 7, PEqualNP.UniformTemplate.Rule.and 3 2, PEqualNP.UniformTemplate.Rule.and 4 1, PEqualNP.UniformTemplate.Rule.or 5 6, PEqualNP.UniformTemplate.Rule.not 7]
    let c : List ℕ := PEqualNP.UniformTemplate.round n r m T prv
    (∀ t : ℕ, t < n ^ r → Nat.testBit (PEqualNP.UniformTemplate.getRel prv 1) t = false) →
    ∀ t : ℕ, t < n ^ r →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel c 7) t = true ↔ Nat.testBit (PEqualNP.UniformTemplate.getRel prv 8) t = true)
  ) := by
  intro r n m prv hn T c h t ht
  have key : PEqualNP.UniformTemplate.getRel c 7 =
      (PEqualNP.UniformTemplate.getRel prv 8 &&& ((2 ^ (n ^ r) - 1) ^^^ PEqualNP.UniformTemplate.getRel prv 1)) |||
      (PEqualNP.UniformTemplate.getRel prv 7 &&& PEqualNP.UniformTemplate.getRel prv 1) := by
    simp [c, T, PEqualNP.UniformTemplate.round, PEqualNP.UniformTemplate.evalRule,
      PEqualNP.UniformTemplate.getRel]
  have h1 := h t ht
  rw [key, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and, Nat.testBit_xor,
    Nat.testBit_two_pow_sub_one, h1]
  simp [ht]
