import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_24695 : (
  ∀ (n r m : ℕ) (A B : List PEqualNP.UniformTemplate.Rule) (prv : List ℕ) (i k : ℕ),
    1 ≤ i → i ≤ A.length → 1 ≤ k → k ≤ A.length →
    let s : List ℕ := PEqualNP.UniformTemplate.round n r m (A ++ (PEqualNP.UniformTemplate.Rule.and i k :: B)) prv;
    PEqualNP.UniformTemplate.getRel s (A.length + 1) = PEqualNP.UniformTemplate.getRel s i &&& PEqualNP.UniformTemplate.getRel s k
  ) := by
  intro n r m A B prv i k hi1 hiA hk1 hkA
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
  have hget : ∀ (rl : PEqualNP.UniformTemplate.Rule) (i : ℕ), 1 ≤ i → i ≤ A.length →
      PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m (A ++ (rl :: B)) prv) i = PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.round n r m A prv) i := by
    intro rl i h1 h2
    rw [← (P rl).2]
    simp [PEqualNP.UniformTemplate.getRel, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i - 1 < A.length by omega)]
  intro s
  have h1 : PEqualNP.UniformTemplate.getRel s (A.length + 1) = PEqualNP.UniformTemplate.evalRule n r m prv (PEqualNP.UniformTemplate.round n r m A prv) (PEqualNP.UniformTemplate.Rule.and i k) := (P _).1
  rw [h1, hget _ i hi1 hiA, hget _ k hk1 hkA]
  simp only [PEqualNP.UniformTemplate.evalRule]
