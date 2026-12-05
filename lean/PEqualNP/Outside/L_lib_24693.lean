import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24693 : (
  ∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (a b : ℕ),
    let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.eq a b :: B)) prv;
    ∀ t : ℕ, Nat.testBit (PEqualNP.UniformTemplate.getRel s (A.length + 1)) t =
      (decide (t < n ^ r) && (PEqualNP.UniformTemplate.dig n t a == PEqualNP.UniformTemplate.dig n t b))
  ) := by
  intro n r m A B prv a b
  have P : ∀ rl : PEqualNP.UniformTemplate.Rule,
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv) (A.length + 1) =
        PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) rl ∧
      (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv).take A.length = PEqualNP.UniformTemplate.round n r m A prv := by
    intro rl
    have hlen : ∀ (L : List PEqualNP.UniformTemplate.Rule) (X : List ℕ),
        (L.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) X).length = X.length + L.length := by
      intro L
      induction L with
      | nil => intro X; simp
      | cons x L ih => intro X; simp only [List.foldl_cons, ih]; simp; omega
    have hpre : ∀ (L : List PEqualNP.UniformTemplate.Rule) (X : List ℕ), ∃ Y,
        L.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) X = X ++ Y := by
      intro L
      induction L with
      | nil => intro X; exact ⟨[], by simp⟩
      | cons x L ih =>
        intro X
        obtain ⟨Y, hY⟩ := ih (X ++ [PEqualNP.UniformTemplate.evalRule n r m prv X x])
        exact ⟨[PEqualNP.UniformTemplate.evalRule n r m prv X x] ++ Y, by simp [List.foldl_cons, hY]⟩
    have hc := hlen A []
    obtain ⟨Y, hY⟩ := hpre B (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] ++ [PEqualNP.UniformTemplate.evalRule n r m prv (A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) []) rl])
    simp only [PEqualNP.UniformTemplate.round, List.foldl_append, List.foldl_cons]
    rw [hY]
    generalize A.foldl (fun cur rl => cur ++ [PEqualNP.UniformTemplate.evalRule n r m prv cur rl]) [] = cur at hc hY ⊢
    simp only [List.length_nil, zero_add] at hc
    refine ⟨?_, ?_⟩
    · simp [PEqualNP.UniformTemplate.getRel, List.getD_eq_getElem?_getD, List.getElem?_append_right, hc]
    · rw [List.append_assoc, ← hc]
      exact List.take_left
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
  intro s t
  have h1 : PEqualNP.UniformTemplate.getRel s (A.length + 1) = PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) (PEqualNP.UniformTemplate.Rule.eq a b) := (P _).1
  rw [h1]
  simp only [PEqualNP.UniformTemplate.evalRule]
  exact hmask _ _ _
