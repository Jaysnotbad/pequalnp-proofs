import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24820 : (
  ∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
    let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.eq 1 1, PEqualNP.UniformTemplate.Rule.lt 2 1, PEqualNP.UniformTemplate.Rule.ex 2 2, PEqualNP.UniformTemplate.Rule.not 3]
    let s : List ℕ := PEqualNP.UniformTemplate.iter n 2 m T k (T.map fun _ => 0)
    ∀ t : ℕ, t < n ^ 2 →
      (Nat.testBit (PEqualNP.UniformTemplate.getRel s 4) t = true ↔ PEqualNP.UniformTemplate.dig n t 1 = 0)
  ) := by
  intro n m k hn hk T s t ht
  have hmask : ∀ (N : ℕ) (p : ℕ → Bool) (t : ℕ), Nat.testBit (PEqualNP.UniformTemplate.maskOf N p) t = (decide (t < N) && p t) := by
    intro N p
    induction N with
    | zero => intro t; simp [PEqualNP.UniformTemplate.maskOf]
    | succ N ih =>
      intro t
      have e : PEqualNP.UniformTemplate.maskOf (N + 1) p = if p N = true then PEqualNP.UniformTemplate.maskOf N p ||| 1 <<< N else PEqualNP.UniformTemplate.maskOf N p := by
        simp only [PEqualNP.UniformTemplate.maskOf, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [e]
      by_cases hp : p N = true
      · rw [if_pos hp, Nat.testBit_or, ih, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
        rcases Nat.lt_trichotomy t N with h | h | h
        · simp [h, show N ≠ t by omega, show t < N + 1 by omega]
        · subst h; simp [hp]
        · simp [show ¬ t < N by omega, show ¬ t < N + 1 by omega, show N ≠ t by omega]
      · rw [if_neg hp, ih]
        rcases Nat.lt_trichotomy t N with h | h | h
        · simp [h, show t < N + 1 by omega]
        · subst h; simp at hp; simp [hp]
        · simp [show ¬ t < N by omega, show ¬ t < N + 1 by omega]
  have hround : ∀ prv, PEqualNP.UniformTemplate.round n 2 m T prv = PEqualNP.UniformTemplate.round n 2 m T [] := by
    intro prv
    simp [PEqualNP.UniformTemplate.round, PEqualNP.UniformTemplate.evalRule, T]
  have hiter : ∀ j s0, PEqualNP.UniformTemplate.iter n 2 m T (j + 1) s0 = PEqualNP.UniformTemplate.round n 2 m T [] := by
    intro j
    induction j with
    | zero => intro s0; exact hround s0
    | succ j ih => intro s0; exact ih _
  obtain ⟨k', hk'⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hs : s = PEqualNP.UniformTemplate.round n 2 m T [] := by
    show PEqualNP.UniformTemplate.iter n 2 m T k _ = _
    rw [hk']; exact hiter k' _
  have key : PEqualNP.UniformTemplate.getRel s 4 = (2 ^ (n ^ 2) - 1) ^^^
      PEqualNP.UniformTemplate.maskOf (n ^ 2) (fun t => (List.range n).any fun v =>
        Nat.testBit (PEqualNP.UniformTemplate.maskOf (n ^ 2) fun t =>
          decide (PEqualNP.UniformTemplate.dig n t 2 < PEqualNP.UniformTemplate.dig n t 1))
          (PEqualNP.UniformTemplate.setDig n t 2 v)) := by
    rw [hs]
    simp [PEqualNP.UniformTemplate.round, PEqualNP.UniformTemplate.evalRule,
      PEqualNP.UniformTemplate.getRel, T]
  have hn0 : 0 < n := hn
  have hq : t / n < n := Nat.div_lt_of_lt_mul (by rw [pow_two] at ht; exact ht)
  have hqm : t / n % n = t / n := Nat.mod_eq_of_lt hq
  have hdm : n * (t / n) + t % n = t := Nat.div_add_mod t n
  have ha : t % n < n := Nat.mod_lt _ hn0
  have hd1 : PEqualNP.UniformTemplate.dig n t 1 = t % n := by
    simp [PEqualNP.UniformTemplate.dig]
  have hd : ∀ v, v < n → PEqualNP.UniformTemplate.setDig n t 2 v < n ^ 2 ∧
      PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t 2 v) 2 = v ∧
      PEqualNP.UniformTemplate.dig n (PEqualNP.UniformTemplate.setDig n t 2 v) 1 = t % n := by
    intro v hv
    have hset : PEqualNP.UniformTemplate.setDig n t 2 v = t % n + v * n := by
      simp only [PEqualNP.UniformTemplate.setDig, PEqualNP.UniformTemplate.dig]
      norm_num [hqm]
      rw [Nat.mul_comm n (t / n)] at hdm
      omega
    rw [hset]
    refine ⟨?_, ?_, ?_⟩
    · have : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
      rw [add_mul, one_mul] at this
      rw [pow_two]; omega
    · simp only [PEqualNP.UniformTemplate.dig]
      norm_num
      rw [Nat.add_mul_div_right _ _ hn0, Nat.div_eq_of_lt ha, zero_add]
      exact Nat.mod_eq_of_lt hv
    · simp only [PEqualNP.UniformTemplate.dig]
      norm_num
  have hany : ((List.range n).any fun v =>
        Nat.testBit (PEqualNP.UniformTemplate.maskOf (n ^ 2) fun t =>
          decide (PEqualNP.UniformTemplate.dig n t 2 < PEqualNP.UniformTemplate.dig n t 1))
          (PEqualNP.UniformTemplate.setDig n t 2 v)) = decide (0 < t % n) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, hmask, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨v, hv, _, h⟩
      obtain ⟨_, h2, h3⟩ := hd v hv
      simp only [h2, h3] at h
      exact lt_of_le_of_lt (Nat.zero_le v) h
    · intro h
      obtain ⟨h1, h2, h3⟩ := hd 0 hn0
      exact ⟨0, hn0, h1, by simp only [h2, h3]; exact h⟩
  rw [key, Nat.testBit_xor, hmask, Nat.testBit_two_pow_sub_one, hd1, hany]
  simp [ht, Nat.pos_iff_ne_zero]
