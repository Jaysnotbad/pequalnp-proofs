import PEqualNP.Defs
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Tauto

namespace PEqualNP.Outside.V_meta_124006__k8
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

abbrev BFn (n : ℕ) := (Fin n → Bool) → Bool

def wiresFrom (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

theorem wiresFrom_append (gs gs' : List Gate) (w : List Bool) :
    wiresFrom (gs ++ gs') w = wiresFrom gs' (wiresFrom gs w) := by
  simp [wiresFrom, List.foldl_append]

theorem wiresFrom_prefix (gs : List Gate) : ∀ w : List Bool,
    ∃ t : List Bool, wiresFrom gs w = w ++ t ∧ t.length = gs.length := by
  induction gs with
  | nil => intro w; exact ⟨[], by simp [wiresFrom], rfl⟩
  | cons g gs ih =>
    intro w
    obtain ⟨t, ht, hl⟩ := ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
    refine ⟨g.op.eval (g.inputs.map fun i => w.getD i false) :: t, ?_, by simp [hl]⟩
    have : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [this, ht]; simp

theorem length_wiresFrom (gs : List Gate) (w : List Bool) :
    (wiresFrom gs w).length = w.length + gs.length := by
  obtain ⟨t, ht, hl⟩ := wiresFrom_prefix gs w
  rw [ht]; simp [hl]

theorem getD_wiresFrom (gs : List Gate) (w : List Bool) (i : ℕ) (h : i < w.length) :
    (wiresFrom gs w).getD i false = w.getD i false := by
  obtain ⟨t, ht, _⟩ := wiresFrom_prefix gs w
  rw [ht, List.getD_append _ _ _ _ h]

def Ok (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

def gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union {n : ℕ} (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp {n : ℕ} (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom {n : ℕ} (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree {n : ℕ} (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom {n : ℕ} (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs {n : ℕ} (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def Cnt {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) : Prop :=
  ∀ W : Finset ℕ, (W.biUnion fun j => L.getD j ∅).card ≤ t + W.card

theorem cnt_inputs {n : ℕ} : Cnt 0 (inputSupps n) := by
  intro W
  refine le_trans Finset.card_biUnion_le ?_
  rw [zero_add, Finset.card_eq_sum_ones]
  apply Finset.sum_le_sum
  intro j _
  by_cases hjn : j < n
  · simp [inputSupps, hjn]
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem cnt_step {n : ℕ} (t : ℕ) (L : List (Finset (Fin n))) (g : Gate) (hg : g.inputs.length ≤ 2)
    (h : Cnt t L) : Cnt (t + 1) (L ++ [gateSupp L g]) := by
  intro W
  by_cases hW : L.length ∈ W
  · have hsub : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        ⊆ ((W.erase L.length ∪ g.inputs.toFinset).biUnion fun j => L.getD j ∅) := by
      intro i hi
      rw [Finset.mem_biUnion] at hi ⊢
      obtain ⟨j, hjW, hij⟩ := hi
      by_cases hjl : j = L.length
      · subst hjl
        rw [getD_snoc_eq] at hij
        obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g i).1 hij
        exact ⟨a, Finset.mem_union_right _ (List.mem_toFinset.2 ha), hia⟩
      · rw [getD_snoc_ne _ _ _ _ hjl] at hij
        exact ⟨j, Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hjl, hjW⟩), hij⟩
    have hc1 : (W.erase L.length ∪ g.inputs.toFinset).card ≤ (W.card - 1) + 2 := by
      refine le_trans (Finset.card_union_le _ _) ?_
      rw [Finset.card_erase_of_mem hW]
      exact Nat.add_le_add_left (le_trans (List.toFinset_card_le _) hg) _
    have hWpos : 1 ≤ W.card := Finset.card_pos.2 ⟨_, hW⟩
    have := h (W.erase L.length ∪ g.inputs.toFinset)
    have := Finset.card_le_card hsub
    omega
  · have heq : (W.biUnion fun j => (L ++ [gateSupp L g]).getD j ∅)
        = (W.biUnion fun j => L.getD j ∅) := by
      apply Finset.biUnion_congr rfl
      intro j hj
      exact getD_snoc_ne _ _ _ _ (fun e => hW (e ▸ hj))
    rw [heq]
    have := h W
    omega

theorem cnt_suppsFrom {n : ℕ} (gs : List Gate) : ∀ (t : ℕ) (L : List (Finset (Fin n))),
    (∀ g ∈ gs, Ok g) → Cnt t L → Cnt (t + gs.length) (suppsFrom gs L) := by
  induction gs with
  | nil => intro t L _ h; exact h
  | cons g gs ih =>
    intro t L hok h
    have := ih (t + 1) (L ++ [gateSupp L g]) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
      (cnt_step t L g (hok g List.mem_cons_self).2 h)
    rw [List.length_cons, show t + (gs.length + 1) = t + 1 + gs.length by omega]
    exact this

theorem dep_lower_set (n : ℕ) (f : (Fin n → Bool) → Bool) (T : Finset (Fin n))
    (hdep : ∀ i ∈ T, ∃ x : Fin n → Bool, f (Function.update x i (!x i)) ≠ f x)
    (s : ℕ) (h : HasCircuitSize n f s) : T.card ≤ s + 1 := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set S := (suppsFrom C.gates (inputSupps n)).getD C.output ∅ with hS
  have hall : T ⊆ S := by
    intro i hiT
    by_contra hi
    obtain ⟨x, hx⟩ := hdep i hiT
    apply hx
    have hag := (agree_wiresFrom (Function.update x i (!x i)) x C.gates _ _ _
      (agree_inputs _ _)).2.2 C.output (by
        intro k hk
        have : k ≠ i := fun e => hi (e ▸ hk)
        simp [Function.update_of_ne this])
    rw [← hev, ← hev]
    exact hag
  have hc := cnt_suppsFrom C.gates 0 (inputSupps n) ok cnt_inputs {C.output}
  simp only [Finset.singleton_biUnion, Finset.card_singleton, zero_add] at hc
  rw [← hS] at hc
  have := Finset.card_le_card hall
  omega

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

abbrev Stat := Sum Bool ℕ

def statVal (w : List Bool) : Stat → Bool
  | Sum.inl c => c
  | Sum.inr j => w.getD j false

def statValid (m : ℕ) : Stat → Prop
  | Sum.inl _ => True
  | Sum.inr j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | Sum.inl c :: _ => (none, Sum.inl (!c))
  | Sum.inr j :: _ => (some ⟨GateOp.not, [j]⟩, Sum.inr m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl true)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c && d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inr j else Sum.inl false)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.and, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Sum.inl false)
  | [Sum.inl c] => (none, Sum.inl c)
  | [Sum.inr j] => (none, Sum.inr j)
  | [Sum.inl c, Sum.inl d] => (none, Sum.inl (c || d))
  | [Sum.inl c, Sum.inr j] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inl c] => (none, bif c then Sum.inl true else Sum.inr j)
  | [Sum.inr j, Sum.inr k] => (some ⟨GateOp.or, [j, k]⟩, Sum.inr m)
  | _ => (none, Sum.inl false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Sum.inl false)

def CleanG (m : ℕ) (g : Gate) : Prop :=
  (g.op = GateOp.not ∧ ∃ j, j < m ∧ g.inputs = [j]) ∨
  ((g.op = GateOp.and ∨ g.op = GateOp.or) ∧ ∃ j k, j < m ∧ k < m ∧ g.inputs = [j, k])

theorem cleanG_lt {m : ℕ} {g : Gate} (h : CleanG m g) : ∀ a ∈ g.inputs, a < m := by
  rcases h with ⟨_, j, hj, hin⟩ | ⟨_, j, k, hj, hk, hin⟩
  · intro a ha; simp [hin] at ha; omega
  · intro a ha; simp [hin] at ha; rcases ha with rfl | rfl <;> omega

def CleanL (n : ℕ) (gs : List Gate) : Prop :=
  ∀ p g, gs[p]? = some g → CleanG (n + p) g

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_clean (op : GateOp) (m : ℕ) (ins : List Stat)
    (hv : ∀ s ∈ ins, statValid m s) :
    ∀ g ∈ (simplify op m ins).1, CleanG m g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg
    subst hg
    exact Or.inr ⟨Or.inl rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg
    subst hg
    exact Or.inr ⟨Or.inr rfl, _, _, hv (Sum.inr _) (by simp), hv (Sum.inr _) (by simp), rfl⟩
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;> simp [simpNot] at hg
    subst hg
    exact Or.inl ⟨rfl, _, hv (Sum.inr _) (by simp), rfl⟩
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Sum.inl c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, statValid w.length s) :
    statValid (w.length + (simplify op w.length ins).1.toList.length) (simplify op w.length ins).2 ∧
    statVal (wiresFrom (simplify op w.length ins).1.toList w) (simplify op w.length ins).2
      = op.eval (ins.map (statVal w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, statValid, statVal, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, statValid, statVal, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, statValid, statVal, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem elim_cons (n : ℕ) (g : Gate) (gs : List Gate) (acc : List Stat × List Gate) :
    elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl

theorem elim_append (n : ℕ) (pre post : List Gate) (acc : List Stat × List Gate) :
    elim n (pre ++ post) acc = elim n post (elim n pre acc) := by
  simp [elim, List.foldl_append]

theorem elim_fst_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).1.length = acc.1.length + gs.length := by
  induction gs with
  | nil => intro acc; rfl
  | cons g gs ih =>
    intro acc
    rw [elim_cons, ih]
    simp only [elimStep, List.length_append, List.length_cons, List.length_nil]
    omega

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    rw [elim_cons, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
      omega
    rw [elim_cons, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Sum.inl false) = Sum.inl c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    rw [elim_cons, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false))).1
        omega
      omega

theorem statValid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, statValid m s → statValid m' s
  | Sum.inl _, _ => trivial
  | Sum.inr _, hj => lt_of_lt_of_le hj h

theorem statVal_append (w t : List Bool) : ∀ s : Stat, statValid w.length s →
    statVal (w ++ t) s = statVal w s
  | Sum.inl _, _ => rfl
  | Sum.inr _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false)) ∧
    statVal (wiresFrom acc.2 y) (acc.1.getD i (Sum.inl false)) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (statVal w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, _⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show statValid (n + (acc.2 ++ r.1.toList).length) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) ∧
      statVal (wiresFrom (acc.2 ++ r.1.toList) y) ((acc.1 ++ [r.2]).getD i (Sum.inl false)) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨statValid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, statVal_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

theorem elim_clean (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, Ok g) → (∀ i, statValid (n + acc.2.length) (acc.1.getD i (Sum.inl false))) →
    CleanL n acc.2 → CleanL n (elim n gs acc).2 := by
  induction gs with
  | nil => intro acc _ _ hc; exact hc
  | cons g gs ih =>
    intro acc hok hv hc
    have hstep := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    apply hstep
    · intro i
      set ins := g.inputs.map fun i => acc.1.getD i (Sum.inl false) with hins
      have hgok := hok g List.mem_cons_self
      have hs := simplify_sound g.op hgok.1 (List.replicate (n + acc.2.length) false) ins
        (by simpa [hins] using hgok.2)
        (by
          intro s hs
          obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
          simpa using hv a)
      simp only [List.length_replicate] at hs
      show statValid (n + (acc.2 ++ _).length) ((acc.1 ++ [_]).getD i (Sum.inl false))
      rw [List.length_append, ← Nat.add_assoc]
      by_cases hil : i = acc.1.length
      · subst hil; rw [getD_snoc_eq]; exact hs.1
      · rw [getD_snoc_ne _ _ _ _ hil]; exact statValid_mono (by omega) _ (hv i)
    · intro p g' hp
      simp only [elimStep] at hp
      by_cases hlt : p < acc.2.length
      · rw [List.getElem?_append_left hlt] at hp
        exact hc p g' hp
      · rw [List.getElem?_append_right (by omega)] at hp
        set r := simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Sum.inl false)) with hr
        cases ho : r.1 with
        | none => simp [ho] at hp
        | some g0 =>
          rw [ho] at hp
          have hp0 : p - acc.2.length = 0 := by
            have := (List.getElem?_eq_some_iff.1 hp).1
            simp at this; omega
          have hpeq : p = acc.2.length := by omega
          rw [hp0] at hp
          simp at hp
          subst hp
          rw [hpeq]
          exact simplify_clean g.op (n + acc.2.length) _ (by
            intro s hs
            obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
            exact hv a) g0 (by rw [← hr, ho]; rfl)

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Sum.inr (i : ℕ)) ++ [Sum.inl b]

theorem initStats_last (n : ℕ) (b : Bool) :
    (initStats n b).getD n (Sum.inl false) = Sum.inl b :=
  getD_snoc_len _ _ _ _ (by simp)

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => (Sum.inr (i : ℕ) : Stat))).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, statValid, statVal, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

def val (gs : List Gate) (n : ℕ) (a : ℕ) : BFn n :=
  fun x => (wiresFrom gs (List.ofFn x)).getD a false

theorem val_input (gs : List Gate) (n : ℕ) (i : Fin n) : val gs n i = fun x => x i := by
  funext x
  unfold val
  rw [getD_wiresFrom _ _ _ (by simp)]
  simp

theorem split_at {α : Type} (gs : List α) (p : ℕ) (g : α) (hp : gs[p]? = some g) :
    ∃ pre post, gs = pre ++ g :: post ∧ pre.length = p := by
  have hlt : p < gs.length := (List.getElem?_eq_some_iff.1 hp).1
  have hget : gs[p] = g := (List.getElem?_eq_some_iff.1 hp).2
  refine ⟨gs.take p, gs.drop (p + 1), ?_, by simp; omega⟩
  have h1 : gs = gs.take p ++ gs.drop p := (List.take_append_drop p gs).symm
  have h2 : gs.drop p = gs[p] :: gs.drop (p + 1) := List.drop_eq_getElem_cons hlt
  exact h1.trans (by rw [h2, hget])

theorem val_gate (n : ℕ) (gs : List Gate) (p : ℕ) (g : Gate) (hp : gs[p]? = some g)
    (hlt : ∀ a ∈ g.inputs, a < n + p) (x : Fin n → Bool) :
    val gs n (n + p) x = g.op.eval (g.inputs.map fun a => val gs n a x) := by
  obtain ⟨pre, post, rfl, hlen⟩ := split_at gs p g hp
  unfold val
  have h1 : wiresFrom (pre ++ g :: post) (List.ofFn x) = wiresFrom post
      (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) := by
    rw [wiresFrom_append]; rfl
  have hl : (wiresFrom pre (List.ofFn x)).length = n + p := by
    rw [length_wiresFrom]; simp [hlen]
  rw [h1, getD_wiresFrom _ _ _ (by simp [hl]), getD_snoc_len _ _ _ _ hl]
  congr 1
  apply List.map_congr_left
  intro a ha
  have hal := hlt a ha
  have e1 := getD_wiresFrom post (wiresFrom pre (List.ofFn x) ++
        [g.op.eval (g.inputs.map fun i => (wiresFrom pre (List.ofFn x)).getD i false)]) a
        (by simp [hl]; omega)
  rw [e1, List.getD_append _ _ _ _ (by omega)]

def initId (n : ℕ) : List Stat := List.ofFn fun i : Fin n => Sum.inr (i : ℕ)

theorem inv_initId (n : ℕ) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y) (initId n, []) := by
  refine ⟨by simp [initId], ?_⟩
  intro i
  by_cases hlt : i < n
  · simp [initId, hlt, statValid, statVal, wiresFrom]
  · rw [List.getD_eq_default _ _ (by simp [initId]; omega),
        List.getD_eq_default _ _ (by simp; omega)]
    exact ⟨trivial, rfl⟩

theorem exists_clean (n : ℕ) (f : BFn n) (s : ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (h : HasCircuitSize n f s) :
    ∃ gs o, CleanL n gs ∧ gs.length ≤ s ∧ o < n + gs.length ∧ ∀ x, val gs n o x = f x := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s := hsz
  set acc := elim n C.gates (initId n, []) with hacc
  have hinv : ∀ y : Fin n → Bool, Inv n (List.ofFn y) (wiresFrom C.gates (List.ofFn y)) acc :=
    fun y => inv_elim n _ (by simp) C.gates _ _ ok (inv_initId n y)
  have hcl : CleanL n acc.2 := by
    apply elim_clean n C.gates (initId n, []) ok
    · intro i
      by_cases hlt : i < n
      · simp [initId, hlt, statValid]
      · rw [List.getD_eq_default _ _ (by simp [initId]; omega)]; trivial
    · intro p g hp; simp at hp
  have hlen : acc.2.length ≤ s := by
    have := elim_len n C.gates (initId n, [])
    rw [← hacc] at this
    simp only [List.length_nil, zero_add] at this
    omega
  cases hst : acc.1.getD C.output (Sum.inl false) with
  | inl c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    have e1 := ((hinv y).2 C.output).2
    have e2 := ((hinv y').2 C.output).2
    rw [hst] at e1 e2
    have h1 : (wiresFrom C.gates (List.ofFn y)).getD C.output false = f y := hev y
    have h2 : (wiresFrom C.gates (List.ofFn y')).getD C.output false = f y' := hev y'
    rw [← h1, ← h2, ← e1, ← e2]; rfl
  | inr j =>
    have hj : j < n + acc.2.length := by
      obtain ⟨y, _, _⟩ := hnc
      have := ((hinv y).2 C.output).1
      rw [hst] at this
      exact this
    refine ⟨acc.2, j, hcl, hlen, hj, ?_⟩
    intro x
    have e1 := ((hinv x).2 C.output).2
    rw [hst] at e1
    exact e1.trans (hev x)

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def Run {α : Type} (inv : α → α) (meet join : α → α → α) (y : α) (t : ℕ) (ws : List α) : Prop :=
  ∀ P : ℕ → List α → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (neg save : Bool), P s ((if neg then inv a else a) :: kept save a r) →
      P (s+1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      P s ((if c then meet a b else join a b) :: kept ka a (kept kb b r)) →
      P (s+1) (a :: b :: r)) → P t ws

theorem Run.done {α inv meet join y} : @Run α inv meet join y 0 [y] := fun _ d _ _ _ => d

theorem Run.perm {α inv meet join y s xs zs} (p : List.Perm xs zs)
    (h : @Run α inv meet join y s xs) : Run inv meet join y s zs :=
  fun P d q u b => q p (h P d q u b)

theorem Run.one {α inv meet join y s a r} (neg save : Bool)
    (h : @Run α inv meet join y s ((if neg then inv a else a) :: kept save a r)) :
    Run inv meet join y (s+1) (a :: r) := fun P d q u b => u neg save (h P d q u b)

theorem Run.two {α inv meet join y s a b r} (c ka kb : Bool)
    (h : @Run α inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))) :
    Run inv meet join y (s+1) (a :: b :: r) := fun P d q u v => v c ka kb (h P d q u v)

theorem Run.fold {α inv meet join y} {P : ∀ t ws, @Run α inv meet join y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : Run inv meet join y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (neg save : Bool)
      (h : Run inv meet join y s ((if neg then inv a else a) :: kept save a r)),
      P _ _ h → P _ _ (Run.one neg save h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h : Run inv meet join y s ((if c then meet a b else join a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h))
    {t ws} (h : Run inv meet join y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : Run inv meet join y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun n k ⟨h', ih⟩ => ⟨Run.one n k h', one n k h' ih⟩)
    (fun c a b ⟨h', ih⟩ => ⟨Run.two c a b h', two c a b h' ih⟩)
  exact hex.elim fun _ hp => hp

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem Run.map {α β : Type} (e : α → β) {inv : α → α} {meet join : α → α → α}
    {inv' : β → β} {meet' join' : β → β → β}
    (hi : ∀ a, e (inv a) = inv' (e a)) (hm : ∀ a b, e (meet a b) = meet' (e a) (e b))
    (hj : ∀ a b, e (join a b) = join' (e a) (e b))
    {y : α} {s : ℕ} {ws : List α} (h : Run inv meet join y s ws) :
    Run inv' meet' join' (e y) s (ws.map e) := by
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map e) ih
  | @one s a rest neg save _ ih =>
    have e1 : ((if neg then inv a else a) :: kept save a rest).map e
        = (if neg then inv' (e a) else e a) :: kept save (e a) (rest.map e) := by
      cases neg <;> simp [kept_map, hi]
    rw [e1] at ih
    exact Run.one neg save ih
  | @two s a b rest conj ka kb _ ih =>
    have e1 : ((if conj then meet a b else join a b) :: kept ka a (kept kb b rest)).map e
        = (if conj then meet' (e a) (e b) else join' (e a) (e b))
            :: kept ka (e a) (kept kb (e b) (rest.map e)) := by
      cases conj <;> simp [kept_map, hm, hj]
    rw [e1] at ih
    exact Run.two conj ka kb ih

def Reach (n : ℕ) (gs : List Gate) (o a : ℕ) : Prop :=
  ∀ P : ℕ → Prop, P o →
    (∀ q g, gs[q]? = some g → P (n + q) → ∀ u ∈ g.inputs, P u) → P a

theorem reach_self (n : ℕ) (gs : List Gate) (o : ℕ) : Reach n gs o o :=
  fun _ ho _ => ho

theorem reach_step {n : ℕ} {gs : List Gate} {o q u : ℕ} {g : Gate}
    (hq : gs[q]? = some g) (hr : Reach n gs o (n + q)) (hu : u ∈ g.inputs) :
    Reach n gs o u :=
  fun P ho hs => hs q g hq (hr P ho hs) u hu

theorem reach_cases {n : ℕ} {gs : List Gate} {o a : ℕ} (h : Reach n gs o a) :
    a = o ∨ ∃ q g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q) := by
  apply h (fun x => x = o ∨ ∃ q g, gs[q]? = some g ∧ x ∈ g.inputs ∧ Reach n gs o (n + q))
  · exact Or.inl rfl
  · intro q g hq hP u hu
    refine Or.inr ⟨q, g, hq, hu, ?_⟩
    rcases hP with rfl | ⟨q', g', hq', hin', hr'⟩
    · exact reach_self n gs (n + q)
    · exact reach_step hq' hr' hin'

def Live (n : ℕ) (gs : List Gate) (o p a : ℕ) : Prop :=
  a = o ∨ ∃ q, p ≤ q ∧ ∃ g, gs[q]? = some g ∧ a ∈ g.inputs ∧ Reach n gs o (n + q)

open Classical in
noncomputable def liveList (gs : List Gate) (n o p : ℕ) : List ℕ :=
  (List.range (n + p)).filter (fun a => decide (Live n gs o p a))

theorem mem_liveList (gs : List Gate) (n o p a : ℕ) :
    a ∈ liveList gs n o p ↔ a < n + p ∧ Live n gs o p a := by
  simp [liveList]

theorem nodup_liveList (gs : List Gate) (n o p : ℕ) : (liveList gs n o p).Nodup :=
  List.Nodup.filter _ List.nodup_range

abbrev invF {n : ℕ} : BFn n → BFn n := fun a x => !a x
abbrev meetF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x && b x
abbrev joinF {n : ℕ} : BFn n → BFn n → BFn n := fun a b x => a x || b x

theorem live_succ_reach (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs)
    (p : ℕ) (g : Gate) (hg : gs[p]? = some g) (hr : Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔
      a = n + p ∨ (a ∈ liveList gs n o p ∧ (a ∈ g.inputs → Live n gs o (p + 1) a)) := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    by_cases ha : a = n + p
    · exact Or.inl ha
    · refine Or.inr ⟨⟨by omega, ?_⟩, fun _ => hl⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro (rfl | ⟨⟨hlt, hl⟩, himp⟩)
    · refine ⟨by omega, ?_⟩
      rcases reach_cases hr with h | ⟨q, g', hg', hin, hrq⟩
      · exact Or.inl h
      · refine Or.inr ⟨q, ?_, g', hg', hin, hrq⟩
        have := cleanG_lt (hcl q g' hg') _ hin
        omega
    · refine ⟨by omega, ?_⟩
      rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
      · exact Or.inl h
      · by_cases hqp : q = p
        · subst hqp
          rw [hg] at hg'
          cases hg'
          exact himp hin
        · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

theorem live_succ_dead (n : ℕ) (gs : List Gate) (o : ℕ)
    (p : ℕ) (hnr : ¬ Reach n gs o (n + p)) (a : ℕ) :
    a ∈ liveList gs n o (p + 1) ↔ a ∈ liveList gs n o p := by
  rw [mem_liveList, mem_liveList]
  constructor
  · rintro ⟨hlt, hl⟩
    have hne : a ≠ n + p := by
      rintro rfl
      rcases hl with rfl | ⟨q, _, g', hg', hin, hrq⟩
      · exact hnr (reach_self n gs _)
      · exact hnr (reach_step hg' hrq hin)
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩
  · rintro ⟨hlt, hl⟩
    refine ⟨by omega, ?_⟩
    rcases hl with h | ⟨q, hq, g', hg', hin, hrq⟩
    · exact Or.inl h
    · by_cases hqp : q = p
      · subst hqp; exact absurd hrq hnr
      · exact Or.inr ⟨q, by omega, g', hg', hin, hrq⟩

open Classical in
theorem run_live (n : ℕ) (gs : List Gate) (o : ℕ) (hcl : CleanL n gs) (ho : o < n + gs.length) :
    ∀ d p, p + d = gs.length →
      ∃ d', d' ≤ d ∧
        Run (invF (n := n)) meetF joinF (val gs n o) d' ((liveList gs n o p).map (val gs n)) := by
  intro d
  induction d with
  | zero =>
    intro p hp
    have hperm : [o].Perm (liveList gs n o p) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_singleton o) (nodup_liveList _ _ _ _)).2 ?_
      intro a
      rw [mem_liveList, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨by omega, Or.inl rfl⟩
      · rintro ⟨_, h | ⟨q, hq, g', hg', _, _⟩⟩
        · exact h
        · have := (List.getElem?_eq_some_iff.1 hg').1; omega
    exact ⟨0, le_rfl, Run.perm (hperm.map (val gs n)) Run.done⟩
  | succ d ih =>
    intro p hp
    have hplt : p < gs.length := by omega
    obtain ⟨g, hg⟩ : ∃ g, gs[p]? = some g := ⟨gs[p], List.getElem?_eq_getElem hplt⟩
    obtain ⟨d', hd', IH⟩ := ih (p + 1) (by omega)
    by_cases hr : Reach n gs o (n + p)
    · have hstep := live_succ_reach n gs o hcl p g hg hr
      have hin : ∀ a ∈ g.inputs, a ∈ liveList gs n o p := fun a ha =>
        (mem_liveList _ _ _ _ _).2 ⟨cleanG_lt (hcl p g hg) a ha, Or.inr ⟨p, le_rfl, g, hg, ha, hr⟩⟩
      have hnew : ∀ a ∈ liveList gs n o p, a ≠ n + p := fun a ha =>
        Nat.ne_of_lt ((mem_liveList _ _ _ _ _).1 ha).1
      have hvg := val_gate n gs p g hg (cleanG_lt (hcl p g hg))
      have hnd0 := nodup_liveList gs n o p
      have single : ∀ (j : ℕ) (neg : Bool), (∀ a, a ∈ g.inputs ↔ a = j) →
          val gs n (n + p) = (if neg then invF (val gs n j) else val gs n j) →
          Run (invF (n := n)) meetF joinF (val gs n o) (d' + 1)
            ((liveList gs n o p).map (val gs n)) := by
        intro j neg hmem hval
        have hj := hin j ((hmem j).2 rfl)
        have hp1 : (liveList gs n o p).Perm (j :: (liveList gs n o p).erase j) :=
          List.perm_cons_erase hj
        have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
        have hp2 : (liveList gs n o (p + 1)).Perm
            ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j ((liveList gs n o p).erase j)) := by
          refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
          · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ hnr (by simp [hnd0.mem_erase_iff])⟩
            rw [mem_kept]
            rintro (⟨_, h⟩ | h)
            · exact hnew j hj h.symm
            · exact hnew _ (List.mem_of_mem_erase h) rfl
          · intro a
            rw [hstep a, List.mem_cons, mem_kept, hnd0.mem_erase_iff, hmem a]
            simp only [decide_eq_true_eq]
            constructor
            · rintro (h | ⟨h1, h2⟩)
              · exact Or.inl h
              · by_cases haj : a = j
                · exact Or.inr (Or.inl ⟨haj ▸ h2 haj, haj⟩)
                · exact Or.inr (Or.inr ⟨haj, h1⟩)
            · rintro (h | ⟨h1, rfl⟩ | ⟨h1, h2⟩)
              · exact Or.inl h
              · exact Or.inr ⟨hj, fun _ => h1⟩
              · exact Or.inr ⟨h2, fun h => absurd h h1⟩
        have IH' := Run.perm (hp2.map (val gs n)) IH
        rw [List.map_cons, kept_map, hval] at IH'
        exact Run.perm (hp1.map (val gs n)).symm (Run.one neg _ IH')
      refine ⟨d' + 1, by omega, ?_⟩
      rcases hcl p g hg with ⟨hop, j, hj, hinp⟩ | ⟨hop, j, k, hj, hk, hinp⟩
      · apply single j true
        · intro a; simp [hinp]
        · funext x; rw [hvg x, hop, hinp]; simp [GateOp.eval]
      · by_cases hjk : j = k
        · subst hjk
          apply single j false
          · intro a; simp [hinp]
          · funext x; rw [hvg x, hinp]; rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
        · have hjm := hin j (by simp [hinp])
          have hkm := hin k (by simp [hinp])
          have hke : k ∈ (liveList gs n o p).erase j :=
            (hnd0.mem_erase_iff).2 ⟨fun e => hjk e.symm, hkm⟩
          have hnr : ((liveList gs n o p).erase j).Nodup := hnd0.erase j
          have hnr2 : (((liveList gs n o p).erase j).erase k).Nodup := hnr.erase k
          have hp1 : (liveList gs n o p).Perm
              (j :: k :: ((liveList gs n o p).erase j).erase k) :=
            (List.perm_cons_erase hjm).trans ((List.perm_cons_erase hke).cons j)
          have hmr : ∀ a, a ∈ ((liveList gs n o p).erase j).erase k ↔
              a ≠ k ∧ a ≠ j ∧ a ∈ liveList gs n o p := by
            intro a; rw [hnr.mem_erase_iff, hnd0.mem_erase_iff]
          have hp2 : (liveList gs n o (p + 1)).Perm
              ((n + p) :: kept (decide (Live n gs o (p + 1) j)) j
                (kept (decide (Live n gs o (p + 1) k)) k
                  (((liveList gs n o p).erase j).erase k))) := by
            refine (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) ?_).2 ?_
            · refine List.nodup_cons.2 ⟨?_, nodup_kept _ _ _ (nodup_kept _ _ _ hnr2 ?_) ?_⟩
              · rw [mem_kept, mem_kept]
                rintro (⟨_, h⟩ | ⟨_, h⟩ | h)
                · exact hnew j hjm h.symm
                · exact hnew k hkm h.symm
                · exact hnew _ ((hmr _).1 h).2.2 rfl
              · rw [hmr]; simp
              · rw [mem_kept, hmr]
                rintro (⟨_, h⟩ | h)
                · exact hjk h
                · exact h.2.1 rfl
            · intro a
              rw [hstep a, List.mem_cons, mem_kept, mem_kept, hmr a]
              simp only [decide_eq_true_eq, hinp, List.mem_cons, List.not_mem_nil, or_false]
              constructor
              · rintro (h | ⟨h1, h2⟩)
                · exact Or.inl h
                · by_cases haj : a = j
                  · exact Or.inr (Or.inl ⟨haj ▸ h2 (Or.inl haj), haj⟩)
                  · by_cases hak : a = k
                    · exact Or.inr (Or.inr (Or.inl ⟨hak ▸ h2 (Or.inr hak), hak⟩))
                    · exact Or.inr (Or.inr (Or.inr ⟨hak, haj, h1⟩))
              · rintro (h | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, h2, h3⟩)
                · exact Or.inl h
                · exact Or.inr ⟨hjm, fun _ => h1⟩
                · exact Or.inr ⟨hkm, fun _ => h1⟩
                · exact Or.inr ⟨h3, fun h => by rcases h with h | h <;> contradiction⟩
          have IH' := Run.perm (hp2.map (val gs n)) IH
          have hval : val gs n (n + p) = (if decide (g.op = GateOp.and)
              then meetF (val gs n j) (val gs n k) else joinF (val gs n j) (val gs n k)) := by
            funext x; rw [hvg x, hinp]
            rcases hop with hop | hop <;> rw [hop] <;> simp [GateOp.eval]
          rw [List.map_cons, kept_map, kept_map, hval] at IH'
          exact Run.perm (hp1.map (val gs n)).symm (Run.two _ _ _ IH')
    · have hp : (liveList gs n o (p + 1)).Perm (liveList gs n o p) :=
        (List.perm_ext_iff_of_nodup (nodup_liveList _ _ _ _) (nodup_liveList _ _ _ _)).2
          (live_succ_dead n gs o p hr)
      exact ⟨d', by omega, Run.perm (hp.map (val gs n)) IH⟩

theorem exists_run {n : ℕ} (f : BFn n) (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y') (s : ℕ)
    (h : HasCircuitSize n f s) :
    ∃ s', s' ≤ s ∧ ∃ ws : List (BFn n),
      ws.Sublist (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)) ∧
      Run (invF (n := n)) meetF joinF f s' ws := by
  obtain ⟨gs, o, hcl, hlen, ho, hev⟩ := exists_clean n f s hnc h
  obtain ⟨d', hd', hrun⟩ := run_live n gs o hcl ho gs.length 0 (by omega)
  refine ⟨d', by omega, (liveList gs n o 0).map (val gs n), ?_, ?_⟩
  · have e : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i))
        = (List.range n).map (val gs n) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
        exact (val_input gs n ⟨i, by simpa using h1⟩).symm
    rw [e]
    exact (List.filter_sublist).map _
  · have hf : val gs n o = f := funext hev
    rw [← hf]
    exact hrun

theorem run_len {α inv meet join y s xs} (h : @Run α inv meet join y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one neg save h ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb h ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

abbrev NatRun (m : Nat) := Run (· ^^^ m) (· &&& ·) (· ||| ·)

theorem run_bits {m y s xs} (h : NatRun m y s xs) (i j : Nat)
    (hm : m.testBit i = m.testBit j)
    (hw : ∀ w ∈ xs, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one neg save h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    intro w hmem
    cases neg <;> cases save <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      kept, List.mem_cons] at hmem <;>
      first | (rcases hmem with rfl | hr; exact ha; exact hw _ (by simp [hr]))
            | (rcases hmem with rfl | hr; simp [ha, hm]; exact hw _ (by simp [hr]))
  | two conj ka kb h ih =>
    apply ih
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hmem
    cases conj <;> cases ka <;> cases kb <;> simp only [Bool.false_eq_true,
      ite_false, ite_true, kept, List.mem_cons] at hmem <;>
      rcases hmem with rfl | hr <;> first | simp [ha, hb] | exact hw _ (by simp only [List.mem_cons]; tauto)

def diff (k w : Nat) : Nat := w ^^^ (w >>> k)

def cov (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diff k a ||| cov k t

theorem cov_bit (k i : Nat) (ws : List Nat) : (cov k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i ≠ a.testBit (k+i) := by
  induction ws with
  | nil => simp [cov]
  | cons a t ih =>
    simp only [cov, Nat.testBit_or, Bool.or_eq_true, ih, diff, Nat.testBit_xor,
      Nat.testBit_shiftRight, List.mem_cons]
    cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all

def lo (k : Nat) := 2^k - 1
def mask (k : Nat) := lo (k+k)
def goal (k : Nat) := lo k <<< k

theorem required {k s ws} (h : NatRun (mask k) (goal k) s ws) :
    (cov k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hm : (mask k).testBit i = (mask k).testBit (k+i) := by
      simp [mask, lo, Nat.testBit_two_pow_sub_one, show i < k+k by omega, show k+i < k+k by omega]
    have hy : (goal k).testBit i ≠ (goal k).testBit (k+i) := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (cov k ws).testBit i = true := by
      apply (cov_bit k i ws).2
      by_contra! hh
      exact hy (run_bits h i (k+i) hm hh)
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

def tagU (ws : List Nat) (a : Nat) (neg ka : Bool) :=
  4 * ws.idxOf a + 2 * neg.toNat + ka.toNat

def tagB (ws : List Nat) (a b : Nat) (conj ka kb : Bool) :=
  let j := ws.idxOf b
  48 + 8 * (j*(j+1)/2 + ws.idxOf a) + 4 * conj.toNat + 2 * ka.toNat + kb.toNat

def next (m : Nat) (slack : Nat) (ws : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 && ([false,true].any fun neg =>
      let w := if neg then a ^^^ m else a
      f (tagU ws a neg false) (w :: ra) || (slack ≥ 2 && f (tagU ws a neg true) (w :: a :: ra)))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false,true].any fun conj =>
          let w := if conj then a &&& b else a ||| b
          f (tagB ws a b conj false false) (w :: r) || (slack ≥ 1 && (f (tagB ws a b conj true false) (w :: a :: r) || f (tagB ws a b conj false true) (w :: b :: r))) ||
            (slack ≥ 2 && f (tagB ws a b conj true true) (w :: a :: b :: r)))

theorem next_one {k a rest} {neg save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s ((if neg then a ^^^ mask k else a) :: kept save a rest))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s+2-ws.length := by cases save <;> simp [kept] at hh <;> omega
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  apply List.any_eq_true.2 ⟨neg, by cases neg <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true =>
    simp [kept] at ht hh
    have hsl2 : 2 ≤ s+2-ws.length := by omega
    simp [ht, hsl2]

theorem next_two_sorted {k a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h
  have hl := p.length_eq
  simp only [List.length_cons] at hl hh
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right
  apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  have ht (t : Nat) := hf t _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true, Bool.true_and] <;>
    first | (simp [show 2 ≤ s+2-ws.length by omega]) | (simp [show 1 ≤ s+2-ws.length by omega])

theorem next_two {k a b rest} {conj ka kb : Bool} {s ws}
    (p : (a :: b :: rest).Perm ws)
    (h : NatRun (mask k) (goal k) s
      ((if conj then a &&& b else a ||| b) :: kept ka a (kept kb b rest)))
    (f : Nat → List Nat → Bool)
    (hf : ∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) :
    next (mask k) (s+2-ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact next_two_sorted hab p h f hf
  · apply next_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p) _ f hf
    have he : (if conj then a &&& b else a ||| b) = (if conj then b &&& a else b ||| a) := by
      cases conj <;> simp [Nat.and_comm, Nat.or_comm]
    rw [he] at h
    apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]
    exact List.Perm.swap _ _ _

theorem zero_done {α inv meet join y t ws} (h : @Run α inv meet join y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

theorem next_complete {k t ws} (h : NatRun (mask k) (goal k) t ws) :
    ∀ s, t = s+1 → ∀ zs, ws.Perm zs → ∀ f : Nat → List Nat → Bool,
      (∀ (t : Nat) ys, NatRun (mask k) (goal k) s ys → f t ys = true) →
      next (mask k) (s+2-zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one neg save h ih => intro s he zs p f hf; cases he; exact next_one p h f hf
  | two conj ka kb h ih => intro s he zs p f hf; cases he; exact next_two p h f hf

def pt (n : ℕ) (v : ℕ) : Fin n → Bool := fun i => v.testBit i

def encL {n : ℕ} (a : BFn n) : List ℕ → ℕ
  | [] => 0
  | v :: t => Nat.bit (a (pt n v)) (encL a t)

theorem encL_testBit {n : ℕ} (a : BFn n) : ∀ (l : List ℕ) (j : ℕ),
    (encL a l).testBit j = (l.map fun v => a (pt n v)).getD j false
  | [], j => by simp [encL]
  | v :: t, 0 => by simp [encL, Nat.testBit_bit_zero]
  | v :: t, j + 1 => by simp [encL, Nat.testBit_bit_succ, encL_testBit a t j]

theorem encL_inv {n : ℕ} (a : BFn n) (l : List ℕ) :
    encL (invF a) l = encL a l ^^^ (2 ^ l.length - 1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
    simp [h]

theorem encL_and {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (meetF a b) l = encL a l &&& encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_and, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem encL_or {n : ℕ} (a b : BFn n) (l : List ℕ) :
    encL (joinF a b) l = encL a l ||| encL b l := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_or, encL_testBit, encL_testBit, encL_testBit]
  by_cases h : j < l.length
  · simp [h]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega),
      List.getD_eq_default _ _ (by simp; omega)]
    rfl

theorem bits_le {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1) (i j : Nat)
    (hw : ∀ a ∈ ws, a.testBit i ≤ a.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih =>
    exact ih (hp.length_eq.trans hl) (fun a ha => hw a (hp.mem_iff.1 ha))
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self
    have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro a had
    simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at had
    rcases had with rfl | ht
    · cases conj <;> simp only [ite_true, Bool.false_eq_true, ite_false, Nat.testBit_or, Nat.testBit_and] <;>
        first | exact Bool.or_le_or ha hb | exact Bool.and_le_and ha hb | grind
    · exact hw _ (by simp [ht])

def diffUp (k w : Nat) : Nat := (w >>> k) &&& (w ^^^ lo k)

def covUp (k : Nat) : List Nat → Nat
  | [] => 0
  | a :: t => diffUp k a ||| covUp k t

theorem covUp_bit (k i : Nat) (hi : i < k) (ws : List Nat) : (covUp k ws).testBit i = true ↔
    ∃ a ∈ ws, a.testBit i = false ∧ a.testBit (k+i) = true := by
  induction ws with
  | nil => simp [covUp]
  | cons a t ih => simp [covUp, diffUp, lo, hi, ih, and_comm]

theorem required_up {k s ws} (h : NatRun (mask k) (goal k) s ws) (hl : ws.length = s+1) :
    (covUp k ws &&& lo k) = lo k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hi : i < k
  · have hy : ¬ (goal k).testBit (k+i) ≤ (goal k).testBit i := by
      simp [goal, lo, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, hi, show ¬ k ≤ i by omega]
    have hc : (covUp k ws).testBit i = true := by
      apply (covUp_bit k i hi ws).2
      by_contra! hh
      apply hy
      apply bits_le h hl
      intro a ha
      specialize hh a ha
      cases hx : a.testBit i <;> cases hy : a.testBit (k+i) <;> simp_all
    simp [hc]
  · simp [lo, Nat.testBit_two_pow_sub_one, hi]

def covers (k s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s+1 then covUp k ws &&& lo k == lo k else cov k ws &&& lo k == lo k

theorem covers_ok {k s ws} (h : NatRun (mask k) (goal k) s ws) : covers k s ws = true := by
  by_cases he : ws.length = s+1
  · simp [covers, he, required_up h he]
  · simp [covers, he, required h]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat+c.toNat
  let y := (!e).toNat+(!f).toNat
  if a then (if d then y else max x (max y (x+y-1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (v : Nat → Nat) (hand : ∀ a b, v (a &&& b) ≤ v a + v b)
    (hor : ∀ a b, v (a ||| b) ≤ v a + v b) :
    v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p h ih =>
    rw [← (p.map v).sum_eq]
    exact ih (p.length_eq.trans hl)
  | one neg save h ih =>
    have hh := run_len h
    cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | (grw [← Nat.add_assoc, ← hand]; exact ih')
            | (grw [← Nat.add_assoc, ← hor]; exact ih')

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {m y s ws} (h : NatRun m y s ws) (hl : ws.length = s+1)
    (a b c d e f : Nat) : eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, Nat.testBit_and] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, Nat.testBit_or] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def scoreCheck (k s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  if code = 0 then false else
    let a := code &&& 1023
    let b := (code >>> 10) &&& 1023
    let c := (code >>> 20) &&& 1023
    let d := (code >>> 30) &&& 1023
    let e := (code >>> 40) &&& 1023
    let f := (code >>> 50) &&& 1023
    ws.length == s+1 && (ws.map (eval6 a b c d e f)).sum < eval6 a b c d e f (goal k)

theorem scoreCheck_no {k s ws} (h : NatRun (mask k) (goal k) s ws) (code : Nat) :
    scoreCheck k s ws code = false := by
  unfold scoreCheck
  split
  · rfl
  · dsimp only
    by_cases hl : ws.length = s+1
    · simp [hl, Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _)]
    · simp [hl]

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n+1, i => f i && span f n (i+1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o+n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h
    intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem span_join {f a o b} (ha : span f a o = true) (hb : span f b (o+a) = true) :
    span f (a+b) o = true := by
  induction a generalizing o with
  | zero => simpa using hb
  | succ a ih =>
    simp only [span, Bool.and_eq_true] at ha
    rw [Nat.succ_add, span, Bool.and_eq_true]
    exact ⟨ha.1, ih ha.2 (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb)⟩

theorem extend_run {α inv meet join y s t a r} (h : @Run α inv meet join y s (a::r))
    (hle : s ≤ t) : Run inv meet join y t (a::r) := by
  induction t, hle using Nat.le_induction with
  | base => exact h
  | succ t hle ih => exact Run.one false false ih

def fld (T w i : Nat) : Nat := (T >>> (w * i)) &&& (2 ^ w - 1)

def bsr (T w h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if fld T w ((lo + hi) / 2) ≤ h then bsr T w h f ((lo + hi) / 2) hi
       else bsr T w h f lo ((lo + hi) / 2))
    else lo

def hw (w : Nat) : Nat := (w % 11400714819323198549 + 317) ^ 3 % 11400714819323198549 + 1

def hz : List Nat → Nat
  | [] => 0
  | w :: t => hw w + hz t

def hk (zs : List Nat) : Nat := hz zs % 4294967291

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def scr (k s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck k s zs)

theorem scr_no {k s : Nat} (pool : List Nat) {zs : List Nat}
    (h : NatRun (mask k) (goal k) s zs) : scr k s pool zs = false := by
  unfold scr
  rw [Bool.and_eq_false_iff]
  right
  rw [List.any_eq_false]
  intro x _
  rw [scoreCheck_no h x]
  simp

def bar (k : Nat) (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (ori : List Nat → List Nat) (pool : List Nat) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [goal k])
  | s + 1, i =>
    let ws := S (s + 1) i
    !(next (mask k) (s + 2 - ws.length) ws fun _ zs =>
        covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs)))

theorem bar_sound {k S N idx ori pool} {s i : Nat} (hb : bar k S N idx ori pool s i = true)
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (h : NatRun (mask k) (goal k) s (S s i)) :
    ∃ q < s, ∃ j < N q, NatRun (mask k) (goal k) q (S q j) := by
  cases s with
  | zero => simp [bar, zero_done h rfl] at hb
  | succ s =>
    by_contra! hn
    let F (_ : Nat) (zs : List Nat) :=
      covers k s zs && !(scr k s pool zs) && !(found S N idx s (ori zs))
    have hF (tag : Nat) (zs) (hz : NatRun (mask k) (goal k) s zs) : F tag zs = true := by
      simp only [F, covers_ok hz, scr_no pool hz, Bool.not_false, Bool.true_and, found]
      simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq]
      intro hj
      by_contra! hp
      have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
      exact hn s (by omega) _ hj (Run.perm p (hr hz))
    have hN := next_complete h s rfl _ (List.Perm.refl _) F hF
    change !(next _ _ _ F) = true at hb
    rw [hN] at hb
    contradiction

theorem bar_all {k S N idx ori pool} {cap : Nat}
    (hr : ∀ {u ys}, NatRun (mask k) (goal k) u ys → NatRun (mask k) (goal k) u (ori ys))
    (hc : ∀ s ≤ cap, ∀ i < N s, bar k S N idx ori pool s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ NatRun (mask k) (goal k) s (S s i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    obtain ⟨q, hq, j, hj, h⟩ := bar_sound (hc s hs i hi) hr hh
    exact ih q hq (by omega) j hj h

def mv (m c : Nat) (ws : List Nat) : List Nat :=
  let a := ws.getD (c % 16) 0
  let b := ws.getD (c / 16 % 16) 0
  let op := c / 256 % 4
  let r := if op < 2 then ws.erase a else (ws.erase a).erase b
  (if op = 0 then a else if op = 1 then a ^^^ m else if op = 2 then a &&& b else a ||| b) ::
    kept (decide (c / 1024 % 2 = 1)) a (kept (decide (2 ≤ op ∧ c / 2048 % 2 = 1)) b r)

def StGen (k : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => xs
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGen k xs PT d (s + 1) (e / 4096))

def Sgen (k cap : Nat) (xs : List Nat) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGen k xs PT (cap - s) s j

def idxGen (NB HB : Nat → Nat) (HT : Nat → Nat → Nat) (s : Nat) (zs : List Nat) : Nat :=
  let h := hk zs
  let b := bsr (HB s) 32 h 16 0 (NB s)
  b * 64 + bsr (HT s b) 32 h 8 0 64

theorem prove_base (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ)
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hprop : ∀ zs ∈ xs.sublists, zs ≠ xs → (cov k zs &&& lo k) ≠ lo k)
    (hNcap : 0 < NN cap)
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (Sgen k cap xs PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  by_cases he : (ws.map fun a => encL a rows) = xs
  · rw [he] at hr
    cases hxs_nil : xs with
    | nil =>
      rw [hxs_nil] at hr
      have hc := required hr
      have hne : cov k [] = 0 := rfl
      rw [hne] at hc
      have hlo : lo k ≠ 0 := by
        cases k with
        | zero =>
          simp [goal, lo] at hgoal
          obtain ⟨y, y', hne'⟩ := hnc
          have h0 : rows.length = 0 := hlen
          have hnil : rows = [] := List.eq_nil_of_length_eq_zero h0
          rw [hnil] at hxs
          have hxs0 : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun _ => 0) = [] := by
            simpa [encL, hxs_nil] using hxs
          have hn0 : n = 0 := by simpa using congrArg List.length hxs0
          subst hn0
          exact absurd (Subsingleton.elim y y') (fun e => hne' (e ▸ rfl))
        | succ k' =>
          simp only [lo]
          have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow
          rw [pow_succ]; omega
      simp at hc
      exact hlo hc.symm
    | cons a r =>
      rw [hxs_nil] at hr
      have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
      rw [← hxs_nil] at hcap
      have hS0 : Sgen k cap xs PT cap 0 = xs := by simp [Sgen, StGen]
      rw [← hS0] at hcap
      exact bar_all (fun h => h) hchk cap le_rfl 0 hNcap hcap
  · exact hprop _ (List.mem_sublists.2 hsub') he (required hr)
def fw (c : List Nat) : Nat := List.foldl (fun a x => Nat.lor (Nat.shiftLeft a 64) x) 0 c

def StGenR (k : Nat) (roots : List (List Nat)) (PT : Nat → Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, j => roots.getD j []
  | d + 1, s, j =>
    let e := fld (PT s (j / 64)) 28 (j % 64)
    mv (mask k) (e % 4096) (StGenR k roots PT d (s + 1) (e / 4096))

def SgenR (k cap : Nat) (roots : List (List Nat)) (PT : Nat → Nat → Nat) (s j : Nat) : List Nat :=
  StGenR k roots PT (cap - s) s j

def rootsOk (k : ℕ) (xs : List ℕ) (roots : List (List ℕ)) (N : ℕ) : Bool :=
  xs.sublists.all fun zs =>
    !((cov k zs &&& lo k) == lo k) || (List.range N).any fun j => zs.isPerm (roots.getD j [])

theorem rootsOk_spec {k : ℕ} {xs : List ℕ} {roots : List (List ℕ)} {N : ℕ}
    (h : rootsOk k xs roots N = true) :
    ∀ zs ∈ xs.sublists, (cov k zs &&& lo k) = lo k → ∃ j < N, zs.Perm (roots.getD j []) := by
  intro zs hz hc
  unfold rootsOk at h
  rw [List.all_eq_true] at h
  have h1 := h zs hz
  simp only [hc, beq_self_eq_true, Bool.not_true, Bool.false_or, List.any_eq_true,
    List.mem_range] at h1
  obtain ⟨j, hj, hp⟩ := h1
  exact ⟨j, hj, List.isPerm_iff.1 hp⟩

theorem prove_base_roots (n k cap : ℕ) (f : BFn n) (rows xs pool : List ℕ) (roots : List (List ℕ))
    (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hk : 0 < k)
    (hnc : ∃ y y' : Fin n → Bool, f y ≠ f y')
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin n) => (fun x : Fin n → Bool => x i)).map (fun a => encL a rows) = xs)
    (hgoal : encL f rows = goal k)
    (hroots : ∀ zs ∈ xs.sublists, (cov k zs &&& lo k) = lo k → ∃ j < NN cap, zs.Perm (roots.getD j []))
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (SgenR k cap roots PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ s : ℕ, HasCircuitSize n f s → cap + 1 ≤ s := by
  intro s h
  by_contra hlt
  obtain ⟨s', hs', ws, hsub, hrun⟩ := exists_run f hnc s h
  have hmask : mask k = 2 ^ rows.length - 1 := by rw [hlen]; rfl
  have hr : NatRun (mask k) (encL f rows) s' (ws.map fun a => encL a rows) :=
    Run.map (fun a : BFn n => encL a rows)
      (fun a => by rw [hmask]; exact encL_inv a rows)
      (fun a b => encL_and a b rows) (fun a b => encL_or a b rows) hrun
  rw [hgoal] at hr
  have hsub' : (ws.map fun a => encL a rows).Sublist xs := by
    rw [← hxs]; exact hsub.map _
  have hc := required hr
  obtain ⟨j, hj, hp⟩ := hroots _ (List.mem_sublists.2 hsub') hc
  have hlo : lo k ≠ 0 := by
    have : 1 < 2 ^ k := Nat.one_lt_two_pow (by omega)
    simp only [lo]; omega
  cases hws : ws.map (fun a => encL a rows) with
  | nil =>
    rw [hws] at hc
    have hne : cov k [] = 0 := rfl
    rw [hne] at hc
    simp at hc
    exact hlo hc.symm
  | cons a r =>
    rw [hws] at hr hp
    have hcap : NatRun (mask k) (goal k) cap (a :: r) := extend_run hr (by omega)
    have hcap' := Run.perm hp hcap
    have hS0 : SgenR k cap roots PT cap j = roots.getD j [] := by simp [SgenR, StGenR]
    rw [← hS0] at hcap'
    exact bar_all (fun h => h) hchk cap le_rfl j hj hcap'

theorem encL_congr {n : ℕ} (a b : BFn n) :
    ∀ l : List ℕ, (∀ v ∈ l, a (pt n v) = b (pt n v)) → encL a l = encL b l
  | [], _ => rfl
  | v :: t, h => by
    simp only [encL]
    rw [h v (by simp), encL_congr a b t (fun w hw => h w (by simp [hw]))]

theorem nonconst_of_goal {n k : ℕ} (f : BFn n) (rows : List ℕ) (hlen : rows.length = k + k)
    (hk : 0 < k) (hg : encL f rows = goal k) : ∃ y y' : Fin n → Bool, f y ≠ f y' := by
  have h0 : (goal k).testBit 0 = false := by
    simp [goal, show k ≠ 0 by omega]
  have h1 : (goal k).testBit k = true := by
    simp only [goal, Nat.testBit_shiftLeft, Nat.sub_self, lo, Nat.testBit_two_pow_sub_one]
    simp [hk]
  refine ⟨pt n (rows.getD 0 0), pt n (rows.getD k 0), ?_⟩
  have e0 : f (pt n (rows.getD 0 0)) = false := by
    have := encL_testBit f rows 0
    rw [hg, h0, List.getD_eq_getElem _ _ (by simp; omega)] at this
    simpa [List.getElem?_eq_getElem (show 0 < rows.length by omega)] using this.symm
  have e1 : f (pt n (rows.getD k 0)) = true := by
    have := encL_testBit f rows k
    rw [hg, h1, List.getD_eq_getElem _ _ (by simp; omega)] at this
    simpa [List.getElem?_eq_getElem (show k < rows.length by omega)] using this.symm
  rw [e0, e1]; simp

theorem testBit_two_pow_add_aux (a b i : ℕ) (hab : a < b) :
    (2 ^ a + 2 ^ b).testBit i = (decide (i = a) || decide (i = b)) := by
  have hlt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
  have hor : 2 ^ a + 2 ^ b = 2 ^ a ||| 2 ^ b := by
    have := @Nat.two_pow_add_eq_or_of_lt b (2 ^ a) hlt 1
    rw [Nat.mul_one] at this
    rw [Nat.add_comm, this, Nat.or_comm]
  rw [hor, Nat.testBit_or, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp [eq_comm]

theorem testBit_two_pow_add_two_pow (a b i : ℕ) (hab : a ≠ b) :
    (2 ^ a + 2 ^ b).testBit i = (decide (i = a) || decide (i = b)) := by
  rcases Nat.lt_or_gt_of_ne hab with h | h
  · exact testBit_two_pow_add_aux a b i h
  · rw [Nat.add_comm, testBit_two_pow_add_aux b a i h, Bool.or_comm]

def fA {NL NR : ℕ} (A : Fin NL → Fin NR → Bool) : BFn (NL + NR) := fun x =>
  (List.finRange NL).any fun u => (List.finRange NR).any fun v =>
    (x (Fin.castAdd NR u) && x (Fin.natAdd NL v)) && A u v

theorem promise_left {NL NR : ℕ} (u u' : Fin NL) (v : Fin NR) :
    pt (NL + NR) (2 ^ u.val + 2 ^ (NL + v.val)) (Fin.castAdd NR u') = decide (u' = u) := by
  have hne : u.val ≠ NL + v.val := by have := u.isLt; omega
  have := testBit_two_pow_add_two_pow u.val (NL + v.val) u'.val hne
  have h2 : ¬ (u'.val = NL + v.val) := by have := u'.isLt; omega
  simp [pt, this, h2, Fin.ext_iff]

theorem promise_right {NL NR : ℕ} (u : Fin NL) (v v' : Fin NR) :
    pt (NL + NR) (2 ^ u.val + 2 ^ (NL + v.val)) (Fin.natAdd NL v') = decide (v' = v) := by
  have hne : u.val ≠ NL + v.val := by have := u.isLt; omega
  have := testBit_two_pow_add_two_pow u.val (NL + v.val) (NL + v'.val) hne
  have h2 : ¬ (NL + v'.val = u.val) := by have := u.isLt; omega
  simp [pt, this, h2, Fin.ext_iff]

theorem fA_promise {NL NR : ℕ} (A : Fin NL → Fin NR → Bool) (u : Fin NL) (v : Fin NR) :
    fA A (pt (NL + NR) (2 ^ u.val + 2 ^ (NL + v.val))) = A u v := by
  simp only [fA, promise_left, promise_right]
  by_cases h : A u v = true
  · simp [h]
  · simp only [Bool.not_eq_true] at h
    simp [h]

theorem ofFn_promise {NL NR : ℕ} (u : Fin NL) (v : Fin NR) :
    List.ofFn (pt (NL + NR) (2 ^ u.val + 2 ^ (NL + v.val))) = PEqualNP.Represents.oneEach u v := by
  rw [List.ofFn_add]
  unfold PEqualNP.Represents.oneEach
  congr 1
  · apply congrArg List.ofFn; funext i; exact promise_left u i v
  · apply congrArg List.ofFn; funext j; exact promise_right u v j

theorem prove_rep (NL NR k cap : ℕ) (A : Fin NL → Fin NR → Bool) (rows xs pool : List ℕ)
    (roots : List (List ℕ)) (NN NB HB : ℕ → ℕ) (HT PT : ℕ → ℕ → ℕ)
    (hk : 0 < k)
    (hlen : rows.length = k + k)
    (hxs : (List.ofFn fun (i : Fin (NL + NR)) => (fun x : Fin (NL + NR) → Bool => x i)).map
      (fun a => encL a rows) = xs)
    (hrows : ∀ r ∈ rows, ∃ u : Fin NL, ∃ v : Fin NR, r = 2 ^ u.val + 2 ^ (NL + v.val))
    (hgoal : encL (fA A) rows = goal k)
    (hroots : ∀ zs ∈ xs.sublists, (cov k zs &&& lo k) = lo k →
      ∃ j < NN cap, zs.Perm (roots.getD j []))
    (hchk : ∀ s ≤ cap, ∀ i < NN s,
      bar k (SgenR k cap roots PT) NN (idxGen NB HB HT) id pool s i = true) :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
      PEqualNP.Represents.Represents A C → cap + 1 ≤ C.size := by
  intro C hC hR
  let g : BFn (NL + NR) := fun x => C.eval (List.ofFn x)
  have hgg : encL g rows = encL (fA A) rows := by
    apply encL_congr
    intro r hr
    obtain ⟨u, v, rfl⟩ := hrows r hr
    show C.eval (List.ofFn (pt (NL + NR) _)) = _
    rw [ofFn_promise, hR u v, fA_promise]
  have hg : encL g rows = goal k := hgg.trans hgoal
  have hnc := nonconst_of_goal g rows hlen hk hg
  exact prove_base_roots (NL + NR) k cap g rows xs pool roots NN NB HB HT PT hk hnc hlen hxs hg
    hroots hchk C.size ⟨C, hC, le_rfl, fun x => rfl⟩

def rowsT : List ℕ := [129, 258, 272, 260, 257, 258, 272, 129, 520, 516, 129, 129, 66, 129, 130, 260, 132, 513, 66, 514, 66, 65, 272, 514, 260, 257, 65, 257, 514, 272, 260, 258, 260, 129, 516, 129, 132, 514, 513, 132, 258, 130, 520, 132, 513, 129, 260, 513, 516, 66, 257, 513, 130, 66, 65, 65, 258, 132, 66, 513, 65, 520, 272, 520, 65, 130, 132, 129, 258, 260, 514, 66, 514, 516, 513, 520, 257, 272, 132, 258, 129, 520, 260, 513, 129, 130, 130, 513, 272, 260, 66, 130, 520, 257, 257, 520, 520, 65, 272, 513, 514, 257, 513, 130, 258, 65, 516, 514, 132, 132, 272, 66, 272, 514, 65, 65, 516, 260, 272, 65, 257, 272, 260, 66, 130, 130, 516, 66, 258, 260, 514, 520, 516, 514, 129, 257, 258, 513, 520, 130, 257, 520, 258, 257, 516, 66, 514, 516, 258, 132, 516, 516, 130, 65, 132, 132, 40, 528, 136, 40, 72, 68, 34, 36, 80, 34, 80, 264, 136, 33, 528, 264, 48, 68, 36, 528, 144, 68, 528, 36, 34, 48, 136, 68, 40, 33, 72, 36, 528, 48, 264, 144, 72, 144, 528, 68, 40, 48, 34, 144, 144, 72, 144, 80, 528, 528, 144, 48, 33, 72, 36, 80, 34, 34, 33, 264, 72, 264, 40, 33, 40, 264, 33, 528, 80, 33, 68, 34, 72, 136, 33, 136, 36, 36, 136, 144, 68, 72, 48, 36, 34, 36, 72, 40, 80, 136, 80, 80, 36, 136, 40, 144, 48, 48, 68, 72, 80, 264, 136, 68, 136, 33, 48, 34, 40, 80, 264, 68, 144, 48, 528, 34, 72, 80, 72, 264, 80, 48, 36, 48, 34, 144, 68, 40, 48, 68, 136, 68, 33, 33, 136, 34, 264, 34, 40, 40, 33, 528, 33, 528, 80, 264, 264, 36, 72, 264, 40, 144, 136, 144, 528, 36]
def poolT : List ℕ := []
def xsT : List ℕ := [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]]
def rootsT : List (List ℕ) := [[fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]], [fw [0x50300000020, 0x4248410000, 0x2000200020092c0, 0x18c026a60991409, 0x18ccb04a0e222c91], fw [0x2801008080, 0x1000800300040, 0x10002401164925, 0xb80289900c6081d2, 0x5320320909c5022], fw [0x808000a4400808, 0x4102930400040008, 0x88a600a0ce90012, 0x4430340002044224, 0x201489541018208], fw [0x1760d4480d0516, 0x862c24b037820211, 0x45400981d0002408, 0x190020800, 0xa000040000000100], fw [0x681a0012b27241, 0x38d048018008fda6, 0xb025945020000000, 0x241400401002000, 0x4000000020400044], fw [0x8485eb19e0a1e0, 0x350bc34a5c758070, 0x2b38522c90000000, 0x0, 0x0], fw [0x11000a4170a09, 0xc0d43015010a0a09, 0x482205302020000, 0x888c820204000081, 0x14e2000004341000], fw [0x38000442001014, 0xa200ca000004582, 0x804101004d200840, 0x300030800871400e, 0x2102a9a00016c81], fw [0x2601000080402, 0x22800000, 0x400008800010d183, 0x76141246304b030, 0x41044101eb40807e], fw [0x400a0000004000, 0x80003004, 0x1004840020cd263c, 0x40120c59908a0f40, 0xa8099464108a0300]]]
def NN : ℕ → ℕ
  | 1 => 68
  | 2 => 469
  | 3 => 1347
  | 4 => 1565
  | 5 => 840
  | 6 => 220
  | 7 => 42
  | _ => 0
set_option maxRecDepth 1000000 in
def HTl1 : List ℕ := [fw [0xf555cd86ec676152, 0xeb960704e7aefbb7, 0xe2e1a12cdaa3e829, 0xd233eb5fd19b479a, 0xd0623bcdc8df62ba, 0xbeb49839b2d7b08f, 0xb1fb516faf55005c, 0xad13edf5a9cf1000, 0x9ef42ecb97f85ec4, 0x951ce9e9937bb204, 0x84f1f0598354a379, 0x80c129e98078f0d0, 0x7a306a1279f14fa6, 0x743ca78f69267b94, 0x66fb845364f79ba6, 0x610f77865d25b8bf, 0x5368a5b753405efe, 0x51cbc8e54f8e3fa3, 0x4785152845c91727, 0x459b60d644233acf, 0x42eda24c3ff7a3a6, 0x3e96a8f43ded955f, 0x3dc54ea639de4359, 0x3475e66a2a6a4994, 0x27c2080924633301, 0x210a29451e915a8f, 0x1d220525187711bc, 0x1588ba0014cc3cb6, 0x144fae3312834f39, 0xf7b3356085231c9, 0x506f83102a20a9f, 0x1adee7501111761], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xff9c8143fc0a3140, 0xfbfe579dfa0022f9]]
set_option maxRecDepth 1000000 in
def HTl2 : List ℕ := [fw [0x22c514d32215f13d, 0x21f3ba85219c9459, 0x215c359b210a2945, 0x1f2d07371f039336, 0x1ec1488b1e915a8f, 0x1e8f240c1e0caf38, 0x1cdc54391c7e7380, 0x1a23e5541a14ccb8, 0x198c96b11988d0f4, 0x18b59682187711bc, 0x16e6cc451588ba00, 0x14cc3cb6144fae33, 0x130eac9d12907db8, 0x12293b5911d50767, 0x113755a810e97ac8, 0x109c1dc5107b508b, 0x105d03591048783b, 0xffbe73c0f7b3356, 0xed574330e32a0bd, 0xd4a2e9d0ccbe44c, 0xc0e21630bfe0618, 0xb733db20aa85b42, 0xa36bac1089fcec3, 0x8919ee00877880a, 0x85231c907fb0257, 0x703632805fd14c6, 0x57930d80506f831, 0x4caff67043a0c3d, 0x437516c037dda20, 0x2e5e1d20220271c, 0x1c25b4100aa03fa, 0x8dda68008ad94a], fw [0x3dc54ea63d71bca0, 0x3cf999673b4c8acb, 0x3b49aad23a3c4ef8, 0x3a18b2e43a090b5a, 0x39de4359396155dd, 0x39493a623930e498, 0x37f3810f37a705ee, 0x376ecadd3624f2ef, 0x35fa34c434ebe722, 0x3475e66a34488c75, 0x34002da833d8b4f8, 0x32d7e80632babf35, 0x324a52d331b3436b, 0x31adbdb730fb99a6, 0x30f08f7930a4a042, 0x309402f52fa9d50a, 0x2ee46a862edbcdb4, 0x2ecffdee2e6a6bae, 0x2e6412772ddac655, 0x2dc734ca2da769fa, 0x2d749d522d4896ba, 0x2d0a980b2cae5939, 0x2c8152ee2bb59480, 0x2bb381072b8b8e46, 0x2b889d9c2ae03915, 0x29f53f4a29e9c6eb, 0x29c40cc9290c3b54, 0x27c20809278b423d, 0x2789625c26b29089, 0x26648b20264944a7, 0x25c75d5f24b50b0e, 0x24633301233e438e], fw [0x663799c564f79ba6, 0x63f777ab62aa9828, 0x6225e1956212218d, 0x61fd3b956093dc95, 0x601d732f5fc2f281, 0x5f4998c55e89ce4e, 0x5e1fbb855e119386, 0x5dad6ca25b7d9ef0, 0x5a4df4aa58c7d140, 0x56fc1efe569c3588, 0x55388a5254d6ed29, 0x54d2d7005368a5b7, 0x51b5d8ed5178557e, 0x5134649c5105b87b, 0x50c79b234f8e3fa3, 0x4f60b0134f5779d7, 0x4f1f7a314e2c38be, 0x4e06dcdd4d9394f9, 0x4c7e5b4a4c7417d8, 0x4c2fe9c34c13b71d, 0x4b7aa6194b2b2a34, 0x4b29f0324b22f8bd, 0x4b0e59734af9a7a2, 0x4af6ddf648f9e7fb, 0x4811822a46ac620f, 0x460d997d45c91727, 0x45c0b40f44233acf, 0x438562dd43468119, 0x40620e153ff1476c, 0x3fd3a7053f2d937e, 0x3f26d6b53eb83b9f, 0x3eab5fd33ded955f], fw [0x81abb07580ff458b, 0x8078f0d0800a0df2, 0x7f871eb57f835bef, 0x7f28a3677e15b5e3, 0x7e0625457de4dc1d, 0x7dd133237c429099, 0x7c26caa37be0f370, 0x7b9d39a47a9c3bd8, 0x7a3e23fb7a306a12, 0x79f14fa679ba89da, 0x794b55c878bd4441, 0x77f6a4fc77ebe9f3, 0x77c62759775c569f, 0x769ed36975f87058, 0x7591434e749c9572, 0x7494c5227480ad7d, 0x7459b3ca74597756, 0x744a61787404dea6, 0x7397eafa72c6c2fa, 0x724c3871720034b5, 0x70eda708703a77ae, 0x7003ee426ef2dc82, 0x6dedaa726da26306, 0x6d27a0736c8d909c, 0x6bf416816baa6733, 0x6b519a776a603112, 0x6a51fd8169405bce, 0x69267b9468e6d87a, 0x68667e83685622cb, 0x684fc57d67d21c9c, 0x678e546366fb8453, 0x6677976d663c6314], fw [0xa8c955b5a8c244b7, 0xa6be0f12a5581843, 0xa31363baa1221fa0, 0xa05b805ba00afb1c, 0x9ef8b3c79ef5f03a, 0x9d9fb23e9ce624c3, 0x9cb543a19c4ce517, 0x9b9ecb699b72abdf, 0x9b1475319af51235, 0x9a89a7e99880623d, 0x97f85ec497b6a749, 0x97334ec896e2bb8b, 0x95beb8af95b4aa7a, 0x9512a728949adafe, 0x938c889e93836c3b, 0x937bb2049344ec38, 0x926a0b5091fb8ed1, 0x91f530839181075a, 0x9130ff8390daa770, 0x9032b61d8f602912, 0x8ea6c1f58e19177f, 0x8de2c9228d66fa4b, 0x8d39aeab8ca05a22, 0x8bf264328b7804f2, 0x8ae8b27d8a0fd57a, 0x89f56dd888fd0c71, 0x8897230188302caf, 0x881be1258593d495, 0x8538c9c68354a379, 0x832ae14383158df1, 0x828998be821a2c44, 0x81c89a2881b83e70], fw [0xd049f707cf438536, 0xcdb026e4ca22e1c7, 0xc9a35cbcc6b7de90, 0xc6aff51ac6079ea5, 0xc4ed6932c4b25c5d, 0xc405d337c389be74, 0xc27cb226c0ab32f2, 0xc04c99d7bef9a6af, 0xbde43f70bdbaa4e5, 0xbda2d7d0bd4d010e, 0xbcd8f4f6bc1c186f, 0xbae0754ebacee6af, 0xba95c620b9fa130c, 0xb9ec1175b9e5e2b9, 0xb9bd9c00b895c7c4, 0xb6484068b626907b, 0xb5ad6c31b5ab5274, 0xb45690f9b417eaf3, 0xb400e0b7b3dd9043, 0xb349e936b343162a, 0xb2d7b08fb2149934, 0xb1fb516fb1bc48a1, 0xb0eb20a1af3f0cd8, 0xaee2c56aae20bf0d, 0xade267b1ad13edf5, 0xac7d3c47ac42a2f5, 0xac20d6b1abc6c0ad, 0xab303100ab29b755, 0xaaee741daa6509ce, 0xa9cf1000a95f8799, 0xa90eac95a902fb15, 0xa8fcbfa9a8ef02e7], fw [0xf3851e5cf347f026, 0xf14cf76cf0eafbe2, 0xef24390eef156c60, 0xecb328bfebbc62a4, 0xeb960704eb51998a, 0xeb4274feeaafa9da, 0xe9ac12ace97b9ba9, 0xe935640be91d4329, 0xe8a96fcee88d8fe0, 0xe8377c93e7aefbb7, 0xe6d70911e6486ec5, 0xe51ec8eee4f6abda, 0xe3e63e3fe3bb1db8, 0xe1d8ecf6e1d57797, 0xe03a5778e02cc37c, 0xe01210bfe01090d6, 0xdf957a41df7e7615, 0xdf63a904df02e957, 0xdf01e792deab5b34, 0xde9e87c4ddf0c8d6, 0xdd867d41dc63dedb, 0xdbeb4e8edb1620d0, 0xdaa3e829da99809e, 0xd9fbd312d9564ddc, 0xd9228907d90fd9b3, 0xd90ef806d77c7b61, 0xd5025ca2d4310254, 0xd420287ed419fd05, 0xd3f7e1c5d3d542de, 0xd33704cfd3052d8a, 0xd233eb5fd21efa11, 0xd19b479ad0623bcd], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffff86927d, 0xff590eb3ff281fc9, 0xfe985381fe638f10, 0xfe438ee4fd673801, 0xfc783003fbfe579d, 0xfbe6349ffb3b089b, 0xfa393ccdfa0022f9, 0xf9d2f1cbf8c194cb, 0xf86fcc8df7da0347, 0xf76d7040f5e23a88, 0xf4457a4af39205cf]]
set_option maxRecDepth 1000000 in
def HTl3 : List ℕ := [fw [0xa85e0690a77b086, 0xa651bf90a36bac1, 0x9cad7b709b2fdbc, 0x99125c4096a7503, 0x913e8a508e974ce, 0x8b7ec24089fcec3, 0x8919ee00877880a, 0x848d5250841ab82, 0x7fb025707d757a7, 0x7af166f079e888e, 0x781f72007595abb, 0x757a1c80748b2f4, 0x7256ab9071cd687, 0x703632806e0ffdc, 0x677362406608364, 0x63c544d05fec42f, 0x5fd14c605dd3169, 0x5cc447305ab7b80, 0x5a3981a057930d8, 0x569ec6405020e0f, 0x4adc5e404595e25, 0x437516c040e16b9, 0x3e31dfc03de99be, 0x3ce3bc103bedb4d, 0x340a68e031e60b1, 0x30a315102e5e1d2, 0x2a5ba730277b782, 0x263867301c25b41, 0x1902187017fc03b, 0x179895a012fe2c5, 0xd6906c008dda68, 0x8373a1006afb70], fw [0x16e18740169380be, 0x1675c1a5164f1a03, 0x16268c1e1624de5f, 0x15dc299615c258be, 0x15ba26fb15a9175a, 0x1594571a14c84b0d, 0x149d230c1477232a, 0x1456e90714508fd0, 0x13d3e83713bda577, 0x1311fd3f130eac9d, 0x12927e5611e9fe02, 0x11d50767118e615b, 0x10e97ac810c1531f, 0x10b0fc3610a9d7ae, 0x109df8ca109c1dc5, 0x1093285d105d0359, 0x1048783b102c96c4, 0x10263d8d101e9a70, 0xffbe73c0fc8c70a, 0xfc73c160fb7097b, 0xf2b92e70ef9a925, 0xe6258af0e32a0bd, 0xe23ab290e1e7d17, 0xe0782a30defed22, 0xde51ac80d1c754b, 0xd0ebb440ca996de, 0xc69cacd0c136563, 0xc0e21630bf4760e, 0xbd2b95d0b78d815, 0xb3cdbb30ac75846, 0xac52b090ab6152b, 0xaa2e4e90aa18867], fw [0x2559b9992523d58c, 0x251275a824d6452c, 0x24b50b0e243b7f3c, 0x2405008e23350dad, 0x2299a1942271ba90, 0x2224392b2215f13d, 0x21f3ba8521d393fa, 0x21a0287f219c9459, 0x2188716d2139871d, 0x2120128b20df8f13, 0x2021c4861f89268d, 0x1f7af6aa1f16090c, 0x1f0393361f02d6b4, 0x1e8f240c1e0caf38, 0x1dedabcd1dc9ae9c, 0x1dc19d3a1d6cffe1, 0x1d3c97b61d1fc891, 0x1d0a0ad81cedf754, 0x1ce66c901cdc5439, 0x1c7e73801c35a984, 0x1c1a66531c04ad2e, 0x1b3573a41b047e18, 0x1acec70b1a38ac11, 0x1a23e5541a14ccb8, 0x1a09b33b19ecab01, 0x199694f6198c96b1, 0x19878c88198141a4, 0x18de722218a6586e, 0x17ead19417859445, 0x17773232176cad4e, 0x176af93e171e399b, 0x171bb63016e6cc45], fw [0x30bd040330a4a042, 0x309402f53065a232, 0x305f242b2fc1f26b, 0x2fa9d50a2f423695, 0x2ee46a862ea9b10f, 0x2ea299a92e979d21, 0x2e6412772dc734ca, 0x2dc343542da7b0c5, 0x2da769fa2d9a2eed, 0x2d6bde2c2d4e6f3e, 0x2cd34f8f2cbbd2b8, 0x2cae875e2cae5939, 0x2c73f2ab2c3fee09, 0x2c205e2d2c175c9f, 0x2c13f0292bb59480, 0x2ba035702b8b8e46, 0x2b757eed2b5f723d, 0x2b3c4ebd2b37e0ff, 0x2b068eb12af366b6, 0x2acfac932a81b838, 0x2a5e41332a1317db, 0x29f53f4a29ef1fee, 0x29e86f4c293c07b2, 0x290c3b542898a22f, 0x2860e436278b423d, 0x2789625c27591df9, 0x274d0ad927465b23, 0x27087f1f26e565ca, 0x26e0bd7426cabfd1, 0x26b29089268c661d, 0x264e8b6e264944a7, 0x25e6c2da2588d2e7], fw [0x3c91c8c53bcabe2b, 0x3b9fe3143b98cf66, 0x3b4c8acb3b49aad2, 0x3b4929f23b335d06, 0x3ae13c003acace04, 0x3a6474a83a430b05, 0x3a3c4ef839d5b358, 0x39a515e6397f176d, 0x397926d4396155dd, 0x3930e49838c87057, 0x386d187138489c3a, 0x381dfc23380e3cec, 0x37f3810f37e4a0dc, 0x37dc65a737d1c12f, 0x37c38b1d37a705ee, 0x379acb14373fca00, 0x373471b836c7340e, 0x3676aecf36546b7f, 0x3624f2ef35f2606b, 0x35b14c8f35645197, 0x3531170434f7be90, 0x34f6070234ebe722, 0x34a0907e348e1523, 0x33d8b4f83367cb4a, 0x332d5a1233087548, 0x33085c2f32d7e806, 0x32babf35329988a2, 0x325ce4dd324a52d3, 0x32408dc731fe8ef3, 0x31cfc89a31adbdb7, 0x3160c5e831277131, 0x30f08f7930e624fb], fw [0x4a39581949ceb19c, 0x49c7bdd749aec9dd, 0x49a87443499594a3, 0x496c20a2495ad39b, 0x4910e44748f9e7fb, 0x4897158148804ce7, 0x482a297547d2af85, 0x46d9040746ac620f, 0x46932cd4467a484a, 0x45cdc2504592e92d, 0x458550a2456f821e, 0x4536161e4533d5b5, 0x448c72c0446cc33e, 0x4468bfc1442d8d3b, 0x43f5241d43f15e60, 0x4375bfe143454bf6, 0x432172d7431e23ee, 0x42e8effa429e2357, 0x428c8a64426322a8, 0x4246e14842327460, 0x42312a73413de00f, 0x410bc3db40fe338c, 0x40aaa9bc408c29cd, 0x408685c74001870d, 0x3ff1476c3fd3a705, 0x3f9fcc253f909ad5, 0x3f46fe863f2d937e, 0x3ef362263ed19dc9, 0x3eb83b9f3e345245, 0x3dd9ec683d71bca0, 0x3d4352103cf99967, 0x3cb26e193ca4eea4], fw [0x566f465e563b43e2, 0x55c56ae455aac2f9, 0x5579205d55655a62, 0x55388a5254d6ed29, 0x54cf63325492be5a, 0x548fd0db54525457, 0x53b8b4c15374c8c0, 0x5363b85e52d2de2e, 0x52b137405233029c, 0x52196e4b521094f8, 0x5206242151b5d8ed, 0x5137063c5136f30a, 0x5134649c5105b87b, 0x510179d350bbfc7b, 0x50afd9bb50a10af0, 0x504aada750460df9, 0x502fa8ea50294fb3, 0x4fbe953f4fa7dad4, 0x4fa742ec4f5779d7, 0x4f017b774ee5cdd6, 0x4ea9eb014ea9af8f, 0x4e810e464e733a85, 0x4e69e1f14e2c38be, 0x4e2108e44d863587, 0x4ccd7eea4c92442e, 0x4c7e60704c7e5b4a, 0x4c7417d84c6a77d4, 0x4c2fe9c34c13b71d, 0x4bdfa0084bbcef08, 0x4b29f0324b0e5973, 0x4af6ddf64aa7c55a, 0x4a4943f64a48844a], fw [0x635d6fa26303bf27, 0x62fcc3e862cf8ee2, 0x6287d44b62274b51, 0x6225e195621347fc, 0x6212218d61fd3b95, 0x61e1f04c61df59c7, 0x61705727614c936a, 0x612a9f50606fdff4, 0x60373875601d732f, 0x600551335ffb1002, 0x5fb36b175f763f61, 0x5f0f6b3a5e89ce4e, 0x5e1fbb855e119386, 0x5df7259c5de8f5b9, 0x5de252e15d95b9d9, 0x5d55f9605d1ba8cd, 0x5d198a875cb2e03f, 0x5c8dda965c2510db, 0x5c19902d5be338e7, 0x5b7d9ef05b591ce5, 0x5b16639e5b0d2dae, 0x5afc90615a96d523, 0x5a19887b5a126276, 0x59f3602c5991d71b, 0x598d76bc597ecaa0, 0x594cf7f258770bad, 0x583047e6582fc236, 0x57dd2abe578f0ee0, 0x577009c55716e6a5, 0x570e6e2f56fc1efe, 0x56e9e05a56adbdeb, 0x56a1b47d56843a81], fw [0x6ef2dc826e7addc4, 0x6e6285386e2eee8d, 0x6dcec5076daf0e85, 0x6da263066d82e67d, 0x6d81c91c6d6c88bf, 0x6d27a0736ccb8f89, 0x6cbee4de6c8d909c, 0x6c71ec1c6c5c44a4, 0x6beb65f06bda9b40, 0x6bd459046baa6733, 0x6b4cbda86b133f73, 0x6b0db9bf6ad2e505, 0x6aaa5f306a639578, 0x6a3c347169aaed2b, 0x69a8299e698f6421, 0x6970e13d693e4a48, 0x6915dc9168e6d87a, 0x687b20ae68667e83, 0x685622cb68095264, 0x67d90f4667d21c9c, 0x67a2ecf5678e5463, 0x67594d22674e5b14, 0x673ac25d670b77d0, 0x66a9d26c6686074b, 0x665104cd663c6314, 0x65cb116a65b2383e, 0x654f5e14652db16a, 0x651590886482dc59, 0x647a45ee643879d1, 0x6400864b63f777ab, 0x63ee886b63e2ba08, 0x63b1c7ce63ad308e], fw [0x77c62759779ef8f5, 0x779857ed77322cd8, 0x77156918770f26d5, 0x76ea7e8776e6e8b6, 0x76bb32e37698772f, 0x767dc472767c4489, 0x767ad6c8762d2981, 0x760b81be75f87058, 0x75a0ad817591434e, 0x75732618756e9d0a, 0x755f6b62750a3b77, 0x7509134f749c9572, 0x7494c52274828b8f, 0x7480ad7d74789235, 0x745d298974597756, 0x7404dea673f230f4, 0x73ef5a2e73b0b5cc, 0x73a1aed07397eafa, 0x73747e1b72e5c69d, 0x72dbc31d72c6c2fa, 0x72bf8561728cd77b, 0x727a5c66724c3871, 0x72406bdb720034b5, 0x71cbfc59712cced0, 0x7114ef7b710701f6, 0x71014ed77101236d, 0x70fec7f770f8521c, 0x70d2256a707626e9, 0x703a77ae70337a00, 0x70269d3d6ffce902, 0x6faf67546f88e100, 0x6f7361bb6f2186f3], fw [0x84d58ed084981c1d, 0x8489ec3a846fd564, 0x846e557b844b01b8, 0x83c03d6c833d6810, 0x832347da82c68314, 0x8293befd82770fb4, 0x82381d7781b83e70, 0x81aeed2481717e32, 0x8164ac6a8155ab98, 0x811b5d8d810ed601, 0x80d8c9df80b0a3a2, 0x7ff1a1a87fa117be, 0x7f871eb57f6b98ff, 0x7f4fd64d7f3f7a95, 0x7f28a3677f1712c8, 0x7ef943937eaa7df6, 0x7e15b5e37de4dc1d, 0x7dd133237d3b88d9, 0x7cd1cd547cb4c940, 0x7c26caa37be0f370, 0x7b9cf2087b6e45e7, 0x7b625f8d7af87bfc, 0x7ada78257a9c3bd8, 0x7a60b2f57a5dbd18, 0x7a3e23fb7a21c2f5, 0x79f3136479edb0dc, 0x79eb839f79e31659, 0x79d16c2e79c93d7f, 0x79ba89da79622a2d, 0x791f9b8d78ea4fa3, 0x7854daa178412b4a, 0x77ebe9f377e2fc09], fw [0x9185bbbd9130ff83, 0x9101050490aba826, 0x90a4f0809059c6c5, 0x9054c7829032b61d, 0x8f6029128f1d6c6e, 0x8f06f9f78efc7d67, 0x8edb80408eb80c9b, 0x8e6e70268e600517, 0x8e19177f8da34ec1, 0x8d86aa048ce1c822, 0x8ca9c87c8c9bf7bd, 0x8c7a9b188c65c901, 0x8c18e3c08c0471f4, 0x8bc122518b9033c9, 0x8b7e1cec8b6a0547, 0x8b50bf038b42cf20, 0x8b270acd8aee3670, 0x8ae8b27d8ab12dfd, 0x8a770b208a31e389, 0x8a0fd57a89db483d, 0x89702623890520ea, 0x8904f46488ffe113, 0x88fd0c7188d88c9d, 0x88b69f8488972301, 0x881be12587f7b4e5, 0x87dbb6a787b8ab1f, 0x873899e686fad9c2, 0x86ce51d386c968ac, 0x8647ca278632ecb8, 0x860e11338607dfd6, 0x85e62c5c8593d495, 0x85812013854ce4b4], fw [0x9d35f6479cecb9d0, 0x9ce624c39cd13375, 0x9c9236c29c7d2c5f, 0x9c624a6d9c4ce517, 0x9c4924109be4e486, 0x9b9ecb699b794084, 0x9b72abdf9b645641, 0x9b491a059afc373b, 0x9afbe0909af51235, 0x9ac813889ab7c73d, 0x9ab18e079aa5e321, 0x9aa3051a9a5c6c6b, 0x9a39f56c9a3821e4, 0x99aad7079966c61d, 0x995dc96299433124, 0x9939eb6198ce543a, 0x989e15f4986b6a32, 0x98626048982e0eef, 0x97b723d69794bd28, 0x97902ddf96f98e16, 0x96e2bb8b965ca3ed, 0x9612f49f957eef8c, 0x9512a7289505e28f, 0x94cf42c394ba8aed, 0x94af4297949adafe, 0x949854149480122f, 0x9463f81a9458d64b, 0x9412982b93913ee0, 0x938c889e9369b059, 0x9344ec38926a0b50, 0x923231b9921fced2, 0x91a186ad91881605], fw [0xa8fcbfa9a8c244b7, 0xa86eb2b1a8388501, 0xa82e18f9a8285929, 0xa7d00f6ca7840832, 0xa750c95ba71c0de7, 0xa6be0f12a6ab1e05, 0xa69d87f2a690933b, 0xa64980dca605c710, 0xa5ed8ca4a5da13c8, 0xa5981854a4cb9699, 0xa44bc27ca446468e, 0xa42b59cba4088740, 0xa3df8be9a3d532ee, 0xa3d4c26ba3c6b15f, 0xa3c1316aa35f5ce7, 0xa306a972a28aca97, 0xa25c2305a22eb4c5, 0xa1d6946fa1c4818c, 0xa14d3dfda1221fa0, 0xa10760d5a0f92d44, 0xa0a26e6fa05b805b, 0xa00afb1ca004afa7, 0x9ff9d0ba9fb02fe0, 0x9fa4cbf99fa2c4ba, 0x9f97a41e9f935677, 0x9f79251d9f09bb0f, 0x9efd528e9ef8b3c7, 0x9ef5f03a9ee33bb8, 0x9ecc36699ec431ff, 0x9ea25e349e1a6ade, 0x9dec07df9db58f44, 0x9dafd7759d6f16d6], fw [0xb6f3fd4bb6c56f82, 0xb67ae920b6484068, 0xb626907bb5fb7a48, 0xb5513fe9b53660d6, 0xb52cfc39b4ad5508, 0xb47862e6b45a2e4b, 0xb45690f9b417eaf3, 0xb3e12527b3dd9043, 0xb3cf7c8db36599dd, 0xb349e936b3363ce1, 0xb2ea272eb2e8be20, 0xb2cbcb52b2882333, 0xb2846e91b21d4049, 0xb2149934b1e40215, 0xb1c81170b1b34ecc, 0xb1a0d784b1894275, 0xb1223945b106e491, 0xb07a2c6ab06be603, 0xb0511145afd10252, 0xafa332f1af78e623, 0xaf751044af596833, 0xaee2c56aaecba0c4, 0xae6d571cae65975e, 0xae20bf0dae1f6078, 0xae0d3d4fad527ff3, 0xac963b82ac8b265a, 0xac69db57abd2897c, 0xab8fd459ab7690f3, 0xab2cb151aaee741d, 0xaade60f9aa47b3a5, 0xaa2365d7aa18c24b, 0xa9bf8224a9246353], fw [0xc21fa9a4c21f34b5, 0xc1e14f9dc1d7cbe7, 0xc168b7e5c1381358, 0xc0ff3016c0ab32f2, 0xc027d269becbee75, 0xbeb45d82be5703d5, 0xbdf5160abde466d2, 0xbde43f70bdcbe46a, 0xbdad79a4bd517c90, 0xbd3a194cbd1e4437, 0xbcb4f855bcb2f1b2, 0xbc641c3dbc34bba2, 0xbc1c186fbbe994c6, 0xbbd2231bbbc8d8fa, 0xbb5664cfbb25e0d8, 0xbb20bebcbaf9bd13, 0xbacee6afbac8c28f, 0xba95c620ba7660c7, 0xba6c4bb3ba30a93f, 0xb9fa130cb9f9dc92, 0xb9ec1175b9e5e2b9, 0xb9bd9c00b97f3a08, 0xb96f9c8cb96a09fa, 0xb95bec5fb9569352, 0xb952c62fb930c881, 0xb895c7c4b881a4eb, 0xb88186b2b85f6e33, 0xb8526b3bb8268a23, 0xb8264da4b80b776a, 0xb8089573b7c7e949, 0xb7aa961cb7a8d6c0, 0xb7a23c17b744d825], fw [0xcdda7e8bcdd28d11, 0xcdb026e4cdae2647, 0xcd7ee0e4cd4fda01, 0xcd1fd394cd06ce31, 0xccfe05d5cc92cdcd, 0xcc65e872cc420163, 0xcc153802cb0142bd, 0xcaf041ddcac6e80d, 0xcac3fcf6cab44023, 0xca67df95ca52c64a, 0xca22e1c7c9ec1bfb, 0xc9d2bb98c9ae2648, 0xc9439bb4c91be55a, 0xc8c1e95bc876a8a4, 0xc828371dc81ef719, 0xc8197165c816cff5, 0xc7d4e391c779e5b3, 0xc779dd43c71dd10d, 0xc6f00666c6b7de90, 0xc6aff51ac6986e03, 0xc60758d5c5ed41ff, 0xc5b777d2c5a86955, 0xc571b953c5478162, 0xc4fa84c5c4f70959, 0xc4f23555c4ed6932, 0xc4d8a0f6c4d61f5c, 0xc4b25c5dc4407c9e, 0xc405d337c3fcfdbc, 0xc389be74c373ce2f, 0xc3733007c2eeeacd, 0xc2eb680ec2c31811, 0xc29d992ac24baa69], fw [0xda5f5776da2abd32, 0xda287f31da09e0e0, 0xda064ecad9e7cfc9, 0xd9a79a44d96c5bd7, 0xd9564ddcd930af6e, 0xd9228907d914120f, 0xd90ef806d8e4da1c, 0xd889158ad84af51d, 0xd7fcd93fd7e79715, 0xd7ddc182d7c8ff70, 0xd77c7b61d6cdc1c3, 0xd6ab3061d52e7b4d, 0xd4cd973ad4310254, 0xd420287ed419fd05, 0xd3dd704ed3dc3588, 0xd3d542ded3c81505, 0xd3855bbed3773a01, 0xd36b8881d3654d15, 0xd35c7364d343d83f, 0xd2f46c58d2b8aef7, 0xd29cf573d28855c1, 0xd21efa11d1b83e79, 0xd1b59c87d1856c75, 0xd17f1dead130d7ac, 0xd1269c7ed0cf3a83, 0xd0a802a6d096e0a1, 0xd049f707d005ddde, 0xcfdb45c7cfcd098b, 0xcfc0a5afcf9d026f, 0xcf4711cfcefe1a53, 0xcede15b9ce9b8d56, 0xce44c3b4ce12b99c], fw [0xe51ec8eee4f6abda, 0xe4c70617e4acb374, 0xe48cb047e462a078, 0xe4549ee1e44e7025, 0xe3bb1db8e35b03eb, 0xe32e7ee1e309844d, 0xe2dfcb86e27de7ff, 0xe1efb382e1d8ecf6, 0xe1d57797e1bc2567, 0xe19905a4e19869af, 0xe195a3e0e17a0d21, 0xe1655b50e10c3991, 0xe04828c7e03a5778, 0xe02cc37ce013dfe0, 0xe01090d6df957a41, 0xdf8b8cf9df7e7615, 0xdf69747adf2ae6c8, 0xdeed9bdcdee407c6, 0xdec744c1debf1e65, 0xde9e87c4de7d35d8, 0xde696e23ddf588ef, 0xddeb1caaddcb8b55, 0xdd994ce4dd867d41, 0xdd0a2838dd047519, 0xdc945228dc8a257c, 0xdc8740c6dc63dedb, 0xdc36a042dc090e67, 0xdbeb4e8edb9bb427, 0xdb3c5f82db2b5a34, 0xdb2a0089db1620d0, 0xdafab19adafaa267, 0xda99809eda821ba8], fw [0xf2bf24a1f292cb13, 0xf277db94f23d7b9c, 0xf1ea836cf1206bfc, 0xf0fb7e06f0eafbe2, 0xf08d127cf0753d56, 0xf0717bbdf0702c11, 0xf01669e6efc171ec, 0xef4696ecef24390e, 0xef156c60eef6c358, 0xeed574eaee756eec, 0xee6e60a3ee4485cb, 0xee3c8f66edf24be0, 0xeddbcfb9edc03129, 0xed58d1daed337b6d, 0xed13feb8eca5f3e4, 0xec76bb19ec5c1520, 0xebbc62a4eb6cb5fc, 0xeb4274feeb1a390a, 0xeb098048eae95486, 0xea92cfa7ea6c2017, 0xe9a79cb2e96bb530, 0xe9510ef8e9415d6b, 0xe935640be91fedcd, 0xe91d4329e8d3a8fd, 0xe88caa94e87be7fb, 0xe8218c9be81960fa, 0xe7e4092ce78e8d98, 0xe7334ed1e6e9d5e4, 0xe6d70911e6c23d90, 0xe6a3d794e670e462, 0xe653a400e6486ec5, 0xe5e63c9be54902ba], fw [0xfe88b5eafe638f10, 0xfe3dd04afe0d88fe, 0xfdb08bcafda4acef, 0xfd673801fd31c68f, 0xfcfac039fcaece68, 0xfc83f4fafc7729ae, 0xfc6a423bfc37bc13, 0xfbf78533fbe6349f, 0xfb85704cfb3b089b, 0xfb2d261bfaffa3a9, 0xfae77695fad74f59, 0xfa9f62e9fa9277a9, 0xfa55fff7fa393ccd, 0xf9de3da4f9a666ba, 0xf94a3ce1f93a386f, 0xf9164bd6f8c244c0, 0xf8c194cbf87fb612, 0xf8771fa7f859a359, 0xf7e9913bf76d7040, 0xf753e545f723af42, 0xf6f99da1f6cc689b, 0xf684a964f667cddf, 0xf66176edf65194a4, 0xf5e178b3f5b54c73, 0xf5496d23f4bc616d, 0xf4a778a9f48b6f33, 0xf47d4734f474f8ed, 0xf40bea28f3e4374d, 0xf3be74b3f3b0dec6, 0xf39205cff38c8049, 0xf3851e5cf374ad66, 0xf337ba7cf30c44f3], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffac0f7c, 0xff9e2081ff499761]]
set_option maxRecDepth 1000000 in
def HTl4 : List ℕ := [fw [0x8b7ec2408877ad1, 0x85e1660084e9133, 0x841ab8207f9fc91, 0x7a6c1e407766a4b, 0x772b5a9076d028a, 0x757280807457326, 0x73dd91d0736113b, 0x71f582c069f2db3, 0x677362406719bd8, 0x660836405fec42f, 0x5df156e05beb648, 0x5a4ecf30569ec64, 0x56873820531ca7c, 0x5282ac205043403, 0x5020e0f04f05014, 0x4d0d9fc04934aa3, 0x46edc3b04505d3a, 0x44229a9040e16b9, 0x3de99be03d83c72, 0x3d4040603bedb4d, 0x386e2eb036c0420, 0x332b7a5032a9891, 0x2f1a2fb02a17d17, 0x28157a90277b782, 0x26566b0025719a3, 0x2464ef302401786, 0x22f60c5020d2e64, 0x1f1f8e201d08bde, 0x1902187017ef326, 0x179895a01796d72, 0x1774f2c015577e6, 0xd6906c006afb70], fw [0x13887b3e1386ac46, 0x13790042136f4197, 0x12e4756c12927e56, 0x1245686c11e9fe02, 0x11e7ad2711d883e8, 0x1152635511462bd8, 0x113748711126cf61, 0x110a082710b0fc36, 0x10a9d7ae10a0dfe2, 0x1090a1731059c837, 0x104eca0c103d1fe1, 0x10263d8d1012a411, 0xf99a2c10f5c5a03, 0xf5603560f436853, 0xf112d8e0ef9a925, 0xec08e540e4eafbc, 0xe23ab290e0aaca8, 0xe0782a30d970c52, 0xd811ccb0ca996de, 0xc98dd340c8f2321, 0xc78e3760c46779f, 0xc25dba60bf4760e, 0xba5b93c0b9135c7, 0xb78d8150b74c702, 0xb5cdb610aff42b1, 0xad3e8d70ac75846, 0xac52b090aa2e4e9, 0xaa188670a97eeb4, 0xa77b0860a651bf9, 0xa1d1c1d09f41a6a, 0x9b2fdbc099b9c20, 0x92fd23208e974ce], fw [0x1d1fc8911d056246, 0x1ce069051c79c4e6, 0x1c53bea01b8ff17d, 0x1b756afa1b6f4a09, 0x1b6e35df1b414283, 0x1b3573a41b047e18, 0x1af59fed1adb8917, 0x1ada092e1acec70b, 0x1ac5055719a824d4, 0x198efb8d194fb1c0, 0x193e025b1919d76b, 0x18de722218a3be19, 0x188093db186a0c26, 0x185a888017f6516d, 0x17dd351b17dd31e5, 0x17c6be7217c15f4b, 0x17bfe836177a89b4, 0x176cad4e17447d92, 0x16e18740169e3080, 0x166f286c165d555b, 0x16514fbf16268c1e, 0x15dc299615d5436d, 0x159e82911594571a, 0x1587278f1582c67b, 0x15720db91571e565, 0x155f137c155616c1, 0x15534dc01551e1f7, 0x14ef852814d98fe3, 0x148b5641148461e2, 0x14841a7a1477232a, 0x145aada714508fd0, 0x13bda57713a73c8c], fw [0x2930738128b0d177, 0x289b2f1d2898a22f, 0x2873a2d6280d3a60, 0x279b2cb5279a5400, 0x2795cc1227897903, 0x276d2a7627634daa, 0x275ce72627175bd9, 0x270cf36527087f1f, 0x26d2cfac26cabfd1, 0x26c07b3525e300ef, 0x258920212588d2e7, 0x2568311a2559b999, 0x250f9da324fb051a, 0x24da23d924633301, 0x23f25db7233aeb8d, 0x232fcf6923294511, 0x22fe50d0222d46c5, 0x21fbe77c21bc72b6, 0x21b0b01021ae82d3, 0x21a62d7621a0287f, 0x2192be80218c3cb3, 0x21873301217739b3, 0x210e8e4620ed36d5, 0x20cff2842011ecc7, 0x1fefa6c81fd2c63f, 0x1f89268d1f7af6aa, 0x1f6b94c61f22b7ff, 0x1f10b7141f057d26, 0x1f02d6b41eb0a833, 0x1ea455241e9a0a03, 0x1e2702241dedabcd, 0x1d6cffe11d470f7a], fw [0x32c87d0c32b16291, 0x32aa38ee32863bbd, 0x325526593245fdc9, 0x3227121e31b4cdb8, 0x316a05ea3165a444, 0x3160c5e831498d48, 0x31237af03116ce99, 0x30fefbb630cb56f8, 0x30c8201e30a3d597, 0x3065a232305f242b, 0x2fd279d02fc7c9ec, 0x2faee4d72fa59f14, 0x2f8dc26b2f0fdea8, 0x2efd61a02ee10b7f, 0x2eb2bfaf2eada4ba, 0x2e22d7892dcadf0a, 0x2da933fa2da7b0c5, 0x2d6bde2c2d62e58f, 0x2d5b90932d4e6f3e, 0x2d0fe3e82d027b59, 0x2cc581602cae875e, 0x2c8111a82c5fc33a, 0x2c4221662bfc2c6c, 0x2bf8aef32bc6ddb6, 0x2b757eed2b713382, 0x2b607af42b5f723d, 0x2b4a7f792b27b9c6, 0x2b2219582b068eb1, 0x2ad30f5d2ac489fe, 0x2aa6fd412a65a47b, 0x2a286fd729fcf293, 0x293c07b2293869c6], fw [0x3f1ace543ec30c0e, 0x3eba31103e95e689, 0x3e83690e3e3c75a3, 0x3e0dc1ec3ded955f, 0x3ca4eea43c431163, 0x3b98cf663acace04, 0x3a970d7e3a6474a8, 0x3a40e6a13a3e16b0, 0x39fe81f039ea84aa, 0x39dcb43139c20a63, 0x394cbb7038f67e4a, 0x38ba992b386d1871, 0x384da83438373d58, 0x3829b139381cc5f9, 0x381a826937f50287, 0x37e04e4737c38b1d, 0x37b8f1b037975e35, 0x37688bf4375f8dde, 0x3712244a36d25839, 0x36c7340e36a56fc9, 0x368cd4a4367bf2cf, 0x3676aecf366f8e57, 0x3664991236626048, 0x35ede3a235e16581, 0x3594582d35756ec2, 0x35654c7f352fe5b2, 0x34f7be9034ee6dd5, 0x3479d4113457bb92, 0x341b8b2833f317a3, 0x33ebc53d33dbe2f4, 0x33a1a9fa336bc703, 0x3308754833085c2f], fw [0x497e9678496c20a2, 0x495d07a8495ad39b, 0x49377f05492f3900, 0x49032660489cc4c7, 0x48804ce74851a359, 0x4832f79348323c08, 0x481f027f47ef6a44, 0x47d950c347a52522, 0x47729844474ff6d5, 0x474ef9fc471b740f, 0x47072d8d46fffdb2, 0x46e88f3c469e36f0, 0x467a484a4592e92d, 0x458550a2456f821e, 0x4561a5f245375477, 0x4533d5b5450c456b, 0x44afb90444a724d2, 0x448c72c04468bfc1, 0x445535f6442bd08c, 0x4401846f43f5241d, 0x4375bfe143677fb4, 0x432ad3bf429e2357, 0x423e3d2f4208129c, 0x4206407441ee21b1, 0x41d53aba41986504, 0x416d6c47414a14ac, 0x412d102c40b7a76f, 0x40aaa9bc40a8aefc, 0x408f198a40551e73, 0x4025e3a840255f7c, 0x4011a4c63fedd4be, 0x3f9fcc253f46fe86], fw [0x516570c6514df336, 0x5137063c5136f30a, 0x51334d3d510179d3, 0x50f90ec750bbfc7b, 0x50afd9bb5096dc89, 0x50659045505cda5d, 0x50460df950294fb3, 0x500d2d3d4fd5bdad, 0x4fc247054fbe953f, 0x4fbe79e24f744c4d, 0x4f5f6c294f56703b, 0x4f3c259e4f017b77, 0x4eecdfe44ee5cdd6, 0x4ece61de4e920157, 0x4e810e464e69e1f1, 0x4e679e074e287f87, 0x4e2847154db6e50f, 0x4db08bd84d863587, 0x4d3123354cf09917, 0x4ce69cd34cda47fc, 0x4ca12dfd4c92442e, 0x4c7e60704c6c8a46, 0x4c6a77d44c575835, 0x4bf0fed94bc5521a, 0x4bbcef084baf5e46, 0x4ba5f31d4ba21489, 0x4b481c7f4aec492d, 0x4ac7bfe94a99098f, 0x4a92be0b4a4943f6, 0x4a3d4bc449f1b3f9, 0x49dcb0f949ceb19c, 0x49a87443497ec459], fw [0x5ce392ae5cbb52d6, 0x5cb2e03f5c5aba01, 0x5c1d2d7f5c19902d, 0x5be5e45f5bdd6d06, 0x5b591ce55b4454a9, 0x5b25916f5b233427, 0x5b16639e5b0d2dae, 0x5afc90615aac3051, 0x5a12627659a4b49e, 0x594cf7f259123e7b, 0x59094cdd58770bad, 0x582fc236582eeda1, 0x5806829857f01172, 0x57e9caa957e6afb6, 0x57d46b9857b77059, 0x57940186577009c5, 0x576632255716e6a5, 0x5712a6ee56dc8017, 0x56932548566f465e, 0x563056505608c2dc, 0x55fe9c2955aac2f9, 0x55a4dc2955a06e6b, 0x55946645557ab154, 0x5564a93654f2974e, 0x54c2b78854a543fa, 0x5492be5a5437981d, 0x541dcf0953af2caa, 0x5374c8c05363b85e, 0x536193cd534ca709, 0x531ea56552c4c249, 0x52a06f55526576e9, 0x5259026a52348cad], fw [0x67ead19d67a2ecf5, 0x678481eb6772bd97, 0x67712605672f65c3, 0x672dc51e67029454, 0x66dce41666719191, 0x665104cd664296d3, 0x66334b9766015cd2, 0x65cf25a065b2383e, 0x65b1b75e659fea11, 0x654f5e146549c96c, 0x6515908864b07767, 0x6492cd6a643e40c4, 0x6419d9fa6411ae59, 0x6400864b63fb877d, 0x63e1b44063bb8db4, 0x6366782263132132, 0x62fe818062fcc3e8, 0x6286898f625041f5, 0x621b173d621347fc, 0x61cb91d261bc30e5, 0x6197ddf1615bf590, 0x61329bc060bf5bf8, 0x60be79fd606fdff4, 0x605aedd760442b65, 0x603738756023efdf, 0x6019d9fb5ffb1002, 0x5ff7cacd5fb36b17, 0x5fae87765f69d0ec, 0x5f65b63e5f5de245, 0x5f091dea5f088f4c, 0x5e8283a85de8f5b9, 0x5d1ba8cd5d02160e], fw [0x71dca58971970de7, 0x716d18107114ef7b, 0x710701f670fec7f7, 0x70fbba4070ceff6c, 0x709fc60870759493, 0x70364fbc70337a00, 0x701e60e2700cefdb, 0x6fe8dfa86fda1a62, 0x6fd80f8a6f9c6321, 0x6f88e1006f7fc5c2, 0x6f6a7b606e7addc4, 0x6e5d24da6e59618f, 0x6e2eee8d6e1054a6, 0x6df51f246dccb853, 0x6dc2dbf96dc0ace6, 0x6dadd9626d6c88bf, 0x6d589e286d42c923, 0x6c99b7df6c4b9c01, 0x6c093cc26bf40e9f, 0x6bda9b406bd45904, 0x6ba66d7b6b66c0f8, 0x6b4cbda86b32e707, 0x6b0db9bf6ad62183, 0x6a9b768e6a462103, 0x6a3c347169f92841, 0x69ef640a69edd74d, 0x69af8bf2699e3e74, 0x699469af6974f36c, 0x692462aa6915dc91, 0x68c22f4a689e4143, 0x684279d46821503a, 0x68205e0667f12028], fw [0x7c5bec147c38b5de, 0x7c09e7627ba30ffa, 0x7b9cf2087b6e45e7, 0x7b625f8d7b5f8045, 0x7b1867277afc1677, 0x7ac3c91f7a0fd058, 0x79ec25d579d16c2e, 0x794e5b427912786d, 0x78f213ba78e99bb2, 0x78551c4f78412b4a, 0x781b8a0a7804b957, 0x77eec2f3779857ed, 0x776001a37758a853, 0x7754071077156918, 0x770f26d576e6e8b6, 0x76e467cc76bb32e3, 0x76b3dc7a7698772f, 0x7684c2e0767c4489, 0x767ad6c8764144db, 0x75e72c7175a0ad81, 0x75988b3775969a7b, 0x75732618755f6b62, 0x754fbb79751052c6, 0x750a3b7774828b8f, 0x74373f0874050097, 0x73f230f473ef5a2e, 0x73deb9ca73d12faa, 0x73a4aaa0731b02a4, 0x730005db72f5d92f, 0x72dbc31d72c76ecd, 0x72bb654f727a5c66, 0x722adec97216f298], fw [0x8489ec3a848215e7, 0x846e557b846d8c0c, 0x845bed988455e089, 0x844b5ba58447836c, 0x83fa648783ead925, 0x83a79a67839f2f20, 0x831be9998311a797, 0x82bdb0ce8298d552, 0x828b522881ff6f56, 0x81f79c4c81f71189, 0x81d23ddd81b7db86, 0x81a1c3548165bddd, 0x8164ac6a816239be, 0x81588f4c8155ab98, 0x8135975e80fe835a, 0x80f19e6b80eb6915, 0x80d7d3ca809c53ce, 0x808e7c8380379dab, 0x8013532480135065, 0x7fe1adc97fc1f47f, 0x7fbcc2ab7fb11f55, 0x7fa117be7f3f7a95, 0x7f37f09e7f2668ba, 0x7f16d9827ef85e47, 0x7eaa7df67e961226, 0x7e935e8b7e8881d7, 0x7e884db67e8514ad, 0x7e6d0fb27dfad769, 0x7d8bd5587d71d6b4, 0x7d3b6b9a7d3a5c97, 0x7d0b451b7ca77561, 0x7c9b90087c7a4ad4], fw [0x90dcd8c490b99239, 0x90a4f080905d2c79, 0x8fe9f9318fa3bc96, 0x8f88ea698f6cbbaa, 0x8f039a858f017712, 0x8eeb69c58ee2d35a, 0x8e6e70268e600517, 0x8e447f618e306d07, 0x8e23ddf48dfec0e2, 0x8da34ec18d655154, 0x8d381c4e8d2b0f5d, 0x8ce1c8228c8a054b, 0x8c6f9c6c8c65c901, 0x8bd8e4938bb520d6, 0x8bab572f8b7e1cec, 0x8b6be3598b270acd, 0x8b08a3688ad8b1f8, 0x8a405dea8a1c9279, 0x8a1bf88389c51ae7, 0x89b0642e8977f8a6, 0x897026238969ee53, 0x88fe7ec688d88c9d, 0x885fb308884ae04d, 0x87fe474587f7b4e5, 0x87dbb6a787b33d85, 0x876731b9873e132a, 0x873899e686821d99, 0x867238ca8647ca27, 0x85eb73cf85e62c5c, 0x85ab4b1685812013, 0x857ef10a855af3d9, 0x84b0397e84981c1d], fw [0x9bbc07a89b90e8ad, 0x9b8173e79b734404, 0x9b64b7809b197992, 0x9aef79d99aa5e321, 0x9aa3051a9a39ef6f, 0x9a1828e199f16e6c, 0x99aad707998a145f, 0x9966c61d99654d3b, 0x995dc96298e36b30, 0x989e15f498977bf9, 0x98626048984d8361, 0x983f0362982e0eef, 0x97eb73e997e53d08, 0x979b967397902ddf, 0x9768ddd997341cf5, 0x96fccb7296f98e16, 0x96ef274f96eeeee6, 0x96d6af1e967ad24a, 0x9619c3d49612f49f, 0x95b54b149593d5c0, 0x957750869516459a, 0x94cf42c3949e555f, 0x949854149463f81a, 0x940e88cc93a6d7b4, 0x93913ee093805d0b, 0x9364faa89323e81a, 0x92efa8ad92b076e7, 0x928c67c49271dfd0, 0x926338e692611642, 0x922c16a791f123ff, 0x91ef86709143030c, 0x90ee94b790ee06a9], fw [0xa4563e48a3c6b15f, 0xa3b861c3a38828f9, 0xa2cdba34a2c80290, 0xa28ffae6a28c9b79, 0xa26029bca22eb4c5, 0xa1f109e4a18ad496, 0xa178d6b6a15884de, 0xa13cdc88a1377ed9, 0xa10d3c15a0e36434, 0xa0a26e6fa085fbe7, 0xa07d6cd5a0122296, 0x9ff9d0ba9fe659eb, 0x9fb02fe09f97a41e, 0x9f8e0f809f75e619, 0x9f69a8129f55287c, 0x9f2c10519f0c7cd8, 0x9efd528e9ee33bb8, 0x9ec5b6f59ec431ff, 0x9e9710c79e774d38, 0x9e57e79a9e2a3860, 0x9e1aca1d9e1a6ade, 0x9e0a3c3c9dec07df, 0x9db466a29dafd775, 0x9d9875d99d6f16d6, 0x9d68ca869d4e5409, 0x9d4450899d35f647, 0x9ce2e9d29cbeeca1, 0x9ca8f9479ca807fb, 0x9ca0a0c29c7d2c5f, 0x9c6a77dd9c624a6d, 0x9c48e5179c37f821, 0x9c0a3a219be4e486], fw [0xae891642ae6d571c, 0xae3fda56ae0b38de, 0xade2e5e0adbbbdb1, 0xada5f57cad669749, 0xad527ff3ad39b59f, 0xad2f1080ad0718ef, 0xad05db34acfc4c69, 0xacabd53eac90920d, 0xac8b265aac4d76c8, 0xac47dd44ac14f160, 0xabf720c5abecd383, 0xabd2897cabac8f0d, 0xab33febbab2cb151, 0xab220a72ab19310e, 0xab0c1767aade60f9, 0xaac29cb5aa295925, 0xaa2365d7aa220067, 0xaa1baddea9c3e507, 0xa9537f38a9502541, 0xa8ee482fa8285929, 0xa7fbbfffa7fa1509, 0xa7710f55a757bf97, 0xa73a5ac0a71ede8c, 0xa71d56aca709ac78, 0xa6fedc0ba6984a72, 0xa690933ba64ff88f, 0xa64980dca5ee98e6, 0xa5edaaeca5ed8ca4, 0xa5981854a58f1af4, 0xa534550ca4d7a525, 0xa4bdbf6da4b19f19, 0xa480bf0ba45ba0d0], fw [0xb7048529b6f0a663, 0xb6ec7878b6e32884, 0xb6d9dee1b6a66c2e, 0xb699f7fbb695e44d, 0xb6900919b68d7834, 0xb6835dfab6657829, 0xb65cee94b63b303e, 0xb629afbdb5ef929e, 0xb5e6aa58b5ad89c9, 0xb5a3072fb5513fe9, 0xb503c2a8b4b15ddc, 0xb47d090cb47862e6, 0xb474ccd2b461591a, 0xb431410db41f4e11, 0xb3e12527b3e063fa, 0xb3d8b38fb3cf7c8d, 0xb36599ddb3538a11, 0xb3411a09b31f2cf0, 0xb2ea272eb2e8be20, 0xb2ccc516b2c7f023, 0xb2882333b2846e91, 0xb27060dcb2590bb7, 0xb21a04beb1c81170, 0xb1a12752b17031c6, 0xb1223945b0b05793, 0xb0706d42b06be603, 0xb0511145b049d3ac, 0xb03f43a3b006eeca, 0xb004aab1afb57220, 0xaf78e623af00a989, 0xaee2318aaecba0c4, 0xaec1df10aeb71d1b], fw [0xc167cf78c14a8bb7, 0xc10cbda1c0397d0b, 0xbfe77cf8bf6e6ffb, 0xbf6e0d3bbf6db90b, 0xbf20541dbf1f8179, 0xbf11b0f3bf0455dd, 0xbeef434fbee89f9b, 0xbee4d278be9c5252, 0xbe9670b1be7b2597, 0xbe63182abdf5160a, 0xbde466d2bdad79a4, 0xbd79eb05bd60a93d, 0xbd3e7dc0bd3a194c, 0xbd2a14f8bd1e4437, 0xbd0e5741bcba3f1c, 0xbcb4f855bcb2f1b2, 0xbc81701ebc34bba2, 0xbbd2231bbb98197f, 0xbb8f893abb699270, 0xbb3f4be0bb20bebc, 0xbb1af8a6baff289d, 0xbad878fabac25431, 0xba6c4bb3b987ae4e, 0xb9569352b952c62f, 0xb9209a07b8f3bf59, 0xb88fecd9b882ca47, 0xb881a4ebb88186b2, 0xb85f6e33b8268a23, 0xb80bdc2db80b776a, 0xb7fd49b5b7eb0140, 0xb7c33693b7ba033f, 0xb78bc639b744d825], fw [0xce12b99ccddfa8a4, 0xcda8dc3ecd9f2906, 0xccaebae9cc425ae6, 0xcbf8be71cbb6e299, 0xcb9437eecb61bab0, 0xcb1d34cfcaf9c8d1, 0xcaf041ddcaa24982, 0xca6d3d13ca622f4b, 0xca0d5965ca0b5226, 0xc9ec1bfbc9d37ef8, 0xc94b709cc9439bb4, 0xc91a8214c91288a6, 0xc8c1e95bc8bbe48d, 0xc88468a6c876adca, 0xc862c52ec83b7c48, 0xc81e1cb0c8197165, 0xc816cff5c7eff15c, 0xc7817631c779dd43, 0xc7659688c751d8a9, 0xc6fac42ec6cad7d9, 0xc6b7b347c640edcf, 0xc60758d5c5cce3ad, 0xc5c915e4c5646dfc, 0xc50f65dec50e708d, 0xc4fa84c5c458a01e, 0xc4136473c405e29b, 0xc3747e24c3733007, 0xc330c6d1c3278666, 0xc2c9ca70c2aba1b7, 0xc29d992ac25fdd1b, 0xc1e14f9dc1d7cbe7, 0xc1c7b8c3c168b7e5], fw [0xd8520fafd83bdc52, 0xd82c35aed7ddc182, 0xd7777789d6f7dd7b, 0xd6f23975d6e121a3, 0xd6d268c3d6aa8d5e, 0xd6a6af6dd6844ce5, 0xd60230a4d5f861c5, 0xd5f5b87dd5df1e5f, 0xd5840961d5600a44, 0xd529e9e5d51f0b73, 0xd5175558d4814fb7, 0xd4280f90d3dd704e, 0xd3af05bed39bae2d, 0xd374dabdd3654d15, 0xd343d83fd30826b4, 0xd29cf573d290e695, 0xd2389cd8d233eb5f, 0xd1f7ac85d1ee4665, 0xd1b83e79d1a31053, 0xd19f10b4d174fb72, 0xd1269c7ed112bcc3, 0xd0f920a7d0cf8f85, 0xd0cf3a83d0a802a6, 0xd08b0bb4d03feb1c, 0xd03c1df9cfcd098b, 0xcfbc8004cfaa1d1d, 0xcfa041decf4711cf, 0xcf342405cf126450, 0xcf100a08cef8a409, 0xceb44fe8ce90d31d, 0xce7114acce481955, 0xce2f3ecbce1e3d7f], fw [0xe195a3e0e17a0d21, 0xe1041881e06bb857, 0xe06407b4e01fdd55, 0xdffdc5a0dfe67150, 0xdfcfb414dfc68749, 0xdfab4125df9121a6, 0xdf6fc703df69747a, 0xdf60e2badf4ecfd7, 0xdf2ae6c8df15e274, 0xdf02c92fdf0027bf, 0xdefc0688def4e9dd, 0xdec2bbb7debf1e65, 0xde723a28ddcb8b55, 0xdd9fea94dd87a6bc, 0xdd44b7b5dd36ad3c, 0xdd2c12b9dd0a2838, 0xdcf0b09fdce5fbf8, 0xdc9c3761dc36a042, 0xdc2f85cfdc0964f0, 0xdbbf19cedba1c9cc, 0xdb9bb427db3c5f82, 0xdae2b9d6dad876ec, 0xdad4736fda821ba8, 0xda5c87d1da0bc05d, 0xda064ecad9e1738f, 0xd9ce85a7d9c3d328, 0xd98d2685d96c5bd7, 0xd930af6ed92bacac, 0xd90096e6d8f05047, 0xd8d5e488d8b9bc02, 0xd8aba1fad889158a, 0xd887ede4d87a380d], fw [0xeca5f3e4ec919c7c, 0xec6a5582ec5c1520, 0xec2bc75aec180386, 0xebc51ac1eba0a0c4, 0xeb8d71b4eb67bd82, 0xeb630bdeeb51c6d6, 0xeb0f80a7eab9baa3, 0xea7e371fea6c2017, 0xea5b3c4cea2d3009, 0xea2089cde9f429a2, 0xe9a79cb2e950dc36, 0xe91ceaeee900df3e, 0xe8dd4ecfe8d3a8fd, 0xe8d388d1e84cf43e, 0xe833884de8218c9b, 0xe81960fae7d201f0, 0xe7a31096e7a2a6b8, 0xe70cbe9ee6bffaba, 0xe6b66155e6aeb19e, 0xe69b5c98e666fc87, 0xe63ab087e6138e82, 0xe5ef4c17e5c2d34c, 0xe5b86744e4deee33, 0xe4db17a6e4d4d91f, 0xe4acb374e48cb047, 0xe462a078e4549ee1, 0xe44e7025e4328fb3, 0xe3fa0657e35bce95, 0xe31041ede309844d, 0xe2ea141ee2dfcb86, 0xe2de00dde27de7ff, 0xe253a1d0e1d094d9], fw [0xf84da3faf817910c, 0xf806d3c6f805b924, 0xf7886100f7669341, 0xf6f99da1f6f3b889, 0xf68b2276f67104e1, 0xf65f4e1df5dcb986, 0xf5d96b5bf594b7aa, 0xf592e3bef52c8a62, 0xf4d06d01f4bc616d, 0xf4a778a9f48b6f33, 0xf47d4734f454a967, 0xf42d3cfaf3f4a486, 0xf3e4374df3b0dec6, 0xf390a547f348a8e5, 0xf307742ff2df3610, 0xf290c489f277db94, 0xf264d77bf25c1ddd, 0xf213f3eff1e26aaf, 0xf1b8ccdcf191d7ae, 0xf16b7372f15893d2, 0xf14a3191f1206bfc, 0xf10288d1f08d127c, 0xf0717bbdf01a0738, 0xf01669e6f00a00f0, 0xeff92a6aefea7e4e, 0xefe561d7ef726d54, 0xeed574eaee6e60a3, 0xee4226c6edf24be0, 0xeddbbd73edc431f5, 0xed71d426ed58d1da, 0xece3b67eecc4030c, 0xecbeea24ecb437d5], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffa9f7ef, 0xff8fd73fff499761, 0xfe88b5eafe60d7f8, 0xfe44c2f4fe3dd04a, 0xfdede92afdc500d0, 0xfdb08bcafd7ab66b, 0xfd5cf9c4fd38751c, 0xfc36c518fc0579e3, 0xfb996518fb37c7ef, 0xfaa42d7ffa89a060, 0xfa058fdbfa0022f9, 0xf9c92350f9a666ba, 0xf95fde19f94a3ce1, 0xf8c244c0f892feff, 0xf87efbaaf85310da]]
set_option maxRecDepth 1000000 in
def HTl5 : List ℕ := [fw [0x1376f8ce136f4197, 0x13696caf12a1a3a8, 0x129c15be12759b15, 0x120b9e0711b65381, 0x1167ca2a11096603, 0x109275041057d988, 0x103d1fe10f8d0541, 0xeff49c20e9b1d24, 0xe275d5e0dc45c06, 0xd82496b0d811ccb, 0xd64aa430cf07693, 0xcacf88e0be24690, 0xb2977560ad445c8, 0xa6653110986b657, 0x97ef7630957f728, 0x8919ee00882a64b, 0x808780507d8cbc3, 0x79f3aad07766a4b, 0x772b5a907036328, 0x69f2db3060eb6f6, 0x5beb64805a4ecf3, 0x4c51542049d258c, 0x47f8664046edc3b, 0x42c609903d83c72, 0x37af44b03536434, 0x2f1a2fb02778c39, 0x2464ef3020d2e64, 0x1796d7201350444, 0xecda5600e1723e, 0xb1d4b60072d349, 0x6abe15005f0b67, 0x550cff0043a904], fw [0x27a1028d26f0fe09, 0x26dda5f526b29089, 0x266e0754265dd721, 0x25f49e1c25d86f5d, 0x25bdd69d2599821f, 0x2510b52824da23d9, 0x246a749523c86b8a, 0x23b276452396c310, 0x2192be8020684f2d, 0x2000d49f1f96c8ad, 0x1f79c6441e95ca6b, 0x1e8e66d11e728923, 0x1daa2ba51d5a0264, 0x1ce069051ccd64ec, 0x1c7f382d1c2b9149, 0x1c0200471bb39ddd, 0x1b51c9d81af59fed, 0x1ada092e1ac1943c, 0x1a2685b119f95f71, 0x19dafac5193e025b, 0x18f6862e188093db, 0x1862c53c17c15f4b, 0x17a14b11175d04df, 0x1758d3f717277795, 0x1708078116d2e2f3, 0x167a9e97162da832, 0x15d11f9815921c6d, 0x154ea0551501c5d9, 0x14d8c365146b6ff3, 0x145cb7131430fdbd, 0x140e9b3513dd8a67, 0x13b969a7138c7ef4], fw [0x3cbbac423c6e5688, 0x3b8f5ccd3a241576, 0x39abf5bf3988f1c7, 0x3979bafa3872e64a, 0x37c552d537a8903b, 0x3712244a36f7b08d, 0x36ea2c69366f8e57, 0x36520d9e35f9c333, 0x35e165813578308b, 0x352fe5b234ec0cb8, 0x3457bb92341b8b28, 0x3404298c33e99c6d, 0x33e7e6ca33a1a9fa, 0x32aa38ee328e31ac, 0x3275edd43227bb5b, 0x31def7b7319e9ea7, 0x3165a44430fca79b, 0x30a3cde82feb1e83, 0x2fd279d02fd100ee, 0x2f9e423f2f8dc26b, 0x2f69eba52f396768, 0x2f1c25fe2eed78f7, 0x2eaab7152ea6cdf4, 0x2dd4918c2d687f25, 0x2d5b90932d5aa299, 0x2d3518602ca8a4f2, 0x2c5fc33a2bfc2c6c, 0x2bf8aef32be30439, 0x2a5899612a4e515c, 0x2a49387429fcf293, 0x29f4a3d228b0d177, 0x27f2bdcd27e343dc], fw [0x4cf099174cef11ad, 0x4ce6a84e4ccdb69e, 0x4c9aa4594c193d7c, 0x4c0ebae24b387ff0, 0x4ae8bcbf4a9cf4c0, 0x4a92be0b4a8b01c4, 0x49f1b3f949dcb0f9, 0x497ec459495b094e, 0x491b841249032660, 0x4902976f48c4bf6a, 0x4885b871484efc0e, 0x4807c6b047ef6a44, 0x476defb2471023ba, 0x46aaf756468d4bca, 0x4672a27d45d8df7e, 0x45a673a745844adc, 0x45375477452d92c3, 0x4401846f4372cca2, 0x43718ee7436a417d, 0x433e1be242d01007, 0x42c315ec42b2790d, 0x42b270df4280a513, 0x425eded9423e3d2f, 0x422ff19c41d53aba, 0x41b36bfe41986504, 0x414a14ac41113136, 0x4106bdec408f198a, 0x408db41a4075e56f, 0x40255f7c3fefb4fb, 0x3fbbd8f43ea5bdc4, 0x3e2affdb3ddcc308, 0x3dd7cf033dd64802], fw [0x5f7bf6755f11814c, 0x5ee2617d5e89ce4e, 0x5e8283a85e5ba50f, 0x5df144925ded29e4, 0x5de5dc7a5d408469, 0x5d310a785ceec929, 0x5cae8b355c8fcb71, 0x5c24584e59163226, 0x59094cdd58cb90ce, 0x58336c7657d46b98, 0x57915ab157787154, 0x5739eaa8572a89bb, 0x56c850a656aaaed2, 0x56a530be56305650, 0x55f45a7155d9c0ee, 0x558b352c55678366, 0x5508060554cecbdd, 0x54ce31e75490fd43, 0x541a616d537f7200, 0x537a0af4533ff62f, 0x531ea56553195ee3, 0x52dc304252a06f55, 0x5279d3735268fd83, 0x5263de2e5203ba21, 0x516adc5051334d3d, 0x50ecea8f4feef049, 0x4fcfb6b74fc24705, 0x4fbe79e24f744c4d, 0x4f71fb724f3c259e, 0x4e513ffc4e24aaf4, 0x4de416824db08bd8, 0x4dade9e64d23f10c], fw [0x74373f0873fe0683, 0x7397c66c736bb3cc, 0x722acd8171b88441, 0x71688b1e70bdd3e3, 0x6fd80f8a6f9c6321, 0x6f97605f6ef45435, 0x6ed6b8636ebdc362, 0x6e7ab27b6e72995c, 0x6e55a5436e1054a6, 0x6dc0ace66d126320, 0x6ce498806c9a2cf3, 0x6c3d0dfa6c37f305, 0x6b959d986a8cc9a4, 0x6a6d89e26a50f366, 0x6a0761e069af8bf2, 0x699469af68b20811, 0x685d5da8685622cb, 0x66c2b81166bac1cc, 0x66ab9ecf66a7d1ac, 0x66257d68660bf591, 0x66015cd265b538c4, 0x656457bc6564028f, 0x649741b06492cd6a, 0x64670f5c6445419d, 0x63ff74a163cb7db0, 0x63b548dc63132132, 0x6299ebee62855365, 0x6264722461ffeba1, 0x6197ddf16188e882, 0x615bf590610dfd35, 0x60cd267e60c539d8, 0x5fbe998f5f8635c7], fw [0x8723e0428685baeb, 0x86821d998675b4a3, 0x864e71cb863ab12b, 0x862e6017857ef10a, 0x84f9ac7084e924df, 0x84e7ae1884c97cfc, 0x84a56cc9844b5ba5, 0x8311a79782ff079e, 0x82977b0d8283b739, 0x82151f6481cebf91, 0x81b703a281b61ed7, 0x817b345a80d7d3ca, 0x80ccd5c6809c53ce, 0x8098e3bc80672995, 0x801350657ffcf3b1, 0x7fb11f557ef2aa2e, 0x7eb7323f7ea8cfea, 0x7e8514ad7cc18fd6, 0x7c4d5a597c2216aa, 0x7b1867277a75baa9, 0x7a2a83a079af07e5, 0x797bf5a0794e5b42, 0x7949b490792525f6, 0x78e99bb278bf5583, 0x78551c4f77eec2f3, 0x7758a853760e8089, 0x75fcd55975db7ab6, 0x75d20e6075c8f150, 0x75c18ba375a4d0b4, 0x75969a7b757f50d2, 0x756bdb7274e9dc29, 0x74ddeddb7494c522], fw [0x9a42a7ce99f16e6c, 0x99e5084c99cce153, 0x9919444c990d30c5, 0x98e36b3098c5b246, 0x98977bf99878e212, 0x985dac9097e53d08, 0x97c12b9497b1bdb4, 0x9785ab9896d6af1e, 0x96b4296d95b54b14, 0x95a7f63695a28f10, 0x957a5fbd95775086, 0x9570fe019541bea4, 0x9457f176932abcb6, 0x9304ff9f9239f421, 0x91d9b3719113db6a, 0x90ee06a990b99239, 0x90ab243f9037b30c, 0x900e7dc08fefc534, 0x8fe9f9318f2b5681, 0x8e716cd78e6414e9, 0x8e0fa1de8e07ab99, 0x8dcf058e8daea0db, 0x8d6551548cf6d629, 0x8c3c75e88c341f3e, 0x8c24be518c006b5d, 0x8be42b7d8a605839, 0x8a1c92798a1bf883, 0x89f6d8918939ac91, 0x88c7d19088964334, 0x888dbccb882eb78b, 0x881223a587c79a0f, 0x87b6c41f872959e1], fw [0xacf4c9abac47dd44, 0xabcac72aab57069e, 0xab4d2a44aaf709ef, 0xaacd176eaa295925, 0xa9f25ff4a9938b0d, 0xa97f66eea97e5cea, 0xa8f10f43a8bd3552, 0xa86364d5a85360d5, 0xa83cea2ca7f479c6, 0xa7a2ea03a775bbd5, 0xa6ff41b7a6ba2ca7, 0xa614ae4ba60b9d66, 0xa5c80db1a534550c, 0xa52c568ba4fb7450, 0xa4b81369a4b19f19, 0xa4760c8ca47001ce, 0xa3ef2bfca3c87917, 0xa35aa126a2bb9426, 0xa2b22b4da26029bc, 0xa1c88f0fa191cf79, 0xa18ad496a10d3c15, 0xa0e36434a088cfcb, 0x9fda90409f634915, 0x9f55287c9e9710c7, 0x9e57e79a9e0d380c, 0x9d8b0bda9d68ca86, 0x9d4450899cf41f37, 0x9ce2e9d29c936c35, 0x9c6a77dd9bee44c5, 0x9bdc0ff79b90e8ad, 0x9b7344049b64b780, 0x9b5c03c29a757d47], fw [0xbe7becb6bdf52cb1, 0xbdcd8814bda38471, 0xbd78a713bd25ab82, 0xbcf4f530bcb84d20, 0xbc94a413bc1dacd6, 0xbc129c01bb9af6e3, 0xbb3f4be0baf1df0a, 0xbaedd7c2bacee6af, 0xbac5b9e5ba959366, 0xb9ec1175b9a69f3b, 0xb99b8317b99435ad, 0xb96a047eb8f3bf59, 0xb8e9ce90b898fa73, 0xb88664c2b80bdc2d, 0xb6b0b2bab695e44d, 0xb67da075b5e6aa58, 0xb5806891b57b731e, 0xb57130d4b5413f64, 0xb51008d2b4522250, 0xb42da853b404f8db, 0xb3d8b38fb3b4dadb, 0xb3411a09b267dbb1, 0xb1dafdb7b1a999e9, 0xb1a6a096b1a12752, 0xb17031c6b16581db, 0xb0dac636b0b05793, 0xb054013bb051bd18, 0xb013d882b004aab1, 0xafc38145afa140e3, 0xaf86e2ceaf5f623e, 0xaf00a989aeb3e911, 0xae891642adc0de84], fw [0xd71462aad6a3c269, 0xd670b024d5d7d1ac, 0xd5a5a136d525e4be, 0xd5019a37d4a1fc46, 0xd489a44ad479759a, 0xd4052095d290e695, 0xd2644d6bd228a3aa, 0xd1ee4665d0f920a7, 0xd0a9ca5ed0572652, 0xd0563858cf403291, 0xcf264cd9ce2f3ecb, 0xce12b404ccf88852, 0xcc599750cc000bdb, 0xcbf8be71cbe73da3, 0xcbc1124ac99a012d, 0xc8e8e671c892f1b3, 0xc892c5ccc81535cb, 0xc7d5b998c7d157f2, 0xc7ac53cdc7277a0d, 0xc6cad7d9c68b0b65, 0xc5f97619c5ea0153, 0xc5d4fe53c55c445c, 0xc53d8bd0c50e708d, 0xc4c87900c4c86175, 0xc4136473c331350e, 0xc30219c4c2fc6777, 0xc1752770c131f219, 0xc131e8b2c112b0ef, 0xc0e35fb6c01d87af, 0xbf89bda1bf2c119f, 0xbf182a05bf06e2cb, 0xbf0455ddbee2dd97], fw [0xe89ef451e87cae52, 0xe84cf43ee7e27871, 0xe7d33051e7c936a9, 0xe7a2a6b8e792a264, 0xe764c275e6ddcd83, 0xe6b439a6e666fc87, 0xe665d73ce63ab087, 0xe5cb1fd7e5a7d94c, 0xe4d4d91fe4a92cd7, 0xe493fac3e45cefc3, 0xe42298bde4019fbe, 0xe3f03bbae35c4cc5, 0xe35bce95e2ea141e, 0xe227eecae20b0d56, 0xe1337397e0fe71b9, 0xe0a3bdaae0977e12, 0xe08358f7e058087f, 0xdfea7807dfc68749, 0xdec9e686de9eab41, 0xddcf15c7dd5442ea, 0xdd185dcbdcf0b09f, 0xdce5fbf8dc3f7435, 0xdc3b7dd4dc019b83, 0xdb6274e7dadff5a4, 0xdad4736fda6d381d, 0xda493aecd9e1738f, 0xd9d33362d9c3d328, 0xd9564ddcd94655f3, 0xd90096e6d8d5e488, 0xd8a867c2d873c64a, 0xd7b4cfdad79e3518, 0xd77a24e5d747a8d0], fw [0xfb381cf1fb37c7ef, 0xfb11a248faf0e9e8, 0xfaeaf788fa7d6207, 0xf886caebf87efbaa, 0xf807b672f805b924, 0xf7fc4e5af7e751bf, 0xf711fc99f6afdf13, 0xf6aae852f61a3b24, 0xf5ca1c82f594b7aa, 0xf5879800f57442fa, 0xf47af4aef4642d2c, 0xf454a967f4244646, 0xf41a5764f3efc674, 0xf3b893a9f3b3fe08, 0xf39ede82f2c66daf, 0xf2b57761f1e26aaf, 0xf18ee7d5f16b7372, 0xf14c3a63f12040b3, 0xf11f5d66f0ec4b21, 0xf0a97b3bf0523e6e, 0xf0194b54efe9eeb0, 0xefe35a02efdcfee3, 0xef022de0eede1dad, 0xee4226c6ee0a1cb0, 0xeddbbd73ed913d15, 0xecfed8f6ec919c7c, 0xec6448c5ebd05ce4, 0xeb8e346aeab9baa3, 0xea7e371fea2d3009, 0xea1ae058e99f3fab, 0xe988e189e97a3e5f, 0xe96bb530e8e895b9], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffe0a71aff9d21aa, 0xff09f4f1fd505451, 0xfd1ad279fc0b9dbf, 0xfbcb19d2fb7c87db]]
set_option maxRecDepth 1000000 in
def HTl6 : List ℕ := [fw [0x460cf4964039ad04, 0x3fd58dfd3fb72dc1, 0x3e7728a13dfd2194, 0x3df50c603dd7cf03, 0x3d6af56a3c1ee0ed, 0x3beda4eb3adbb581, 0x3aa520c939f592ad, 0x359204c23571a00f, 0x33e7e6ca31def7b7, 0x3050bbff2f24388a, 0x2df15f4b2da7b0c5, 0x2da399a42d674d33, 0x2c8c7c302c686bfd, 0x2be304392b946b00, 0x2b757eed2aac3670, 0x26cabfd1267a3173, 0x2672e409255384f9, 0x23f25db722a8299b, 0x224fdf30217a8a0a, 0x1e8848451e7dd758, 0x1d950d941d1e04d2, 0x1b87ead71b54d892, 0x196abb511880d317, 0x17080781151b9888, 0x122c4a961213f29a, 0xf90d9a90e6a2d2f, 0xdc45c060aebe668, 0xa69ba3608a224ab, 0x56007e804b1c85d, 0x42c609903bedb4d, 0x206c289010c4fda, 0xd93d95001a8c45], fw [0x915c9d9b9109c04b, 0x8e7738da8e716cd7, 0x8e68020d8e54fea5, 0x8c006b5d868ce5ba, 0x864f0db5859214fb, 0x849a720583fcf0c8, 0x81f9e81d80c86a2d, 0x8098e3bc800af35e, 0x7f54496c7f3dba49, 0x7f0aa8047cd18aef, 0x7c300c0f7bb54e26, 0x7736440a770331c5, 0x7384117e736bb3cc, 0x6fb209a66e86f5e6, 0x6db11a3b6c77c742, 0x6bda9b406abf66ab, 0x6821503a67f050a4, 0x647b4c546467f440, 0x626472246252f156, 0x6152b9d5613cc490, 0x6019d9fb5f549a24, 0x5f4b52605e80e97e, 0x5cf6bf185bfcd76e, 0x5bc7f80f5b794a88, 0x596dcd77579da5cc, 0x56c850a65583ddb8, 0x54c126cd54b1c5e0, 0x545d313e53195ee3, 0x51598b7551014719, 0x502664094fffe960, 0x4ef218754d762c6e, 0x4a69620b46e24573], fw [0xe4199d94e35c4cc5, 0xe3530501e3525bfc, 0xe0fe71b9e045e271, 0xdfea7807debaafbc, 0xdcbcdecbdc122755, 0xda6d381dd9d5f52b, 0xd7ddc182d53c0bff, 0xd32cdd5bcf6401bc, 0xcede99f8ce7114ac, 0xce310683cb99f029, 0xcb91f9e4ca9e32a5, 0xc96e79c8c7d157f2, 0xc656d231c5f97619, 0xc59c71f0c3c4ff76, 0xc08955e9be572411, 0xbd1e4437bb7c68d6, 0xb9ac64f5b97952b0, 0xb8172e47b6d402db, 0xb3b4dadbb29744f7, 0xb28521feb21f518b, 0xafe03424af6239dc, 0xaf320a68aeb3e911, 0xabfce7a7aab4f659, 0xaa9cb16ba95b379a, 0xa68aa416a493110c, 0xa33f870f9feaab11, 0x9efd528e9d6f16d6, 0x9b7b92dd99aad707, 0x98e33fe79878e212, 0x97a0b7f2974d25ec, 0x96a0807194b980d2, 0x93913ee09271dfd0], fw [0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xffffffffffffffff, 0xfef231b6febc4064, 0xfe6dae01fc913116, 0xfc488468fb02f55e, 0xf878260df730ed86, 0xf5e7aa23f4519028, 0xf4028e99f2fb7f1f, 0xef30eee1ed64f4e3, 0xece9b089ec6448c5, 0xec5c1520ea86151b, 0xe9313476e8d3a8fd, 0xe78e38eee720da8c, 0xe68db63ce65aa3f7, 0xe5ddaf20e5a7d94c, 0xe55a6c76e4549ee1]]
def NB : ℕ → ℕ
  | 1 => 2
  | 2 => 8
  | 3 => 22
  | 4 => 25
  | 5 => 14
  | 6 => 4
  | _ => 0
def HB : ℕ → ℕ
  | 1 => 0xfa0022f901111761
  | 2 => fw [0xf39205cfd0623bcd, 0xa8ef02e781b83e70, 0x663c63143ded955f, 0x233e438e008ad94a]
  | 3 => fw [0xff499761f30c44f3, 0xe54902bada821ba8, 0xce12b99cc24baa69, 0xb744d825a9246353, 0x9d6f16d691881605, 0x854ce4b477e2fc09, 0x6f2186f363ad308e, 0x56843a814a48844a, 0x3ca4eea430e624fb, 0x2588d2e716e6cc45, 0xaa18867006afb70]
  | 4 => fw [0xf85310da, 0xecb437d5e1d094d9, 0xd87a380dce1e3d7f, 0xc168b7e5b744d825, 0xaeb71d1ba45ba0d0, 0x9be4e48690ee06a9, 0x84981c1d7c7a4ad4, 0x7216f29867f12028, 0x5d02160e52348cad, 0x497ec4593f46fe86, 0x33085c2f293869c6, 0x1d470f7a13a73c8c, 0x8e974ce006afb70]
  | 5 => fw [0xfb7c87dbe8e895b9, 0xd747a8d0bee2dd97, 0xadc0de849a757d47, 0x872959e17494c522, 0x5f8635c74d23f10c, 0x3dd6480227e343dc, 0x138c7ef40043a904]
  | 6 => fw [0xe4549ee19271dfd0, 0x46e24573001a8c45]
  | _ => 0
def HT (s b : ℕ) : ℕ :=
  match s with
  | 1 => HTl1.getD b 0
  | 2 => HTl2.getD b 0
  | 3 => HTl3.getD b 0
  | 4 => HTl4.getD b 0
  | 5 => HTl5.getD b 0
  | 6 => HTl6.getD b 0
  | _ => 0
set_option maxRecDepth 1000000 in
def PTl1 : List ℕ := [fw [0x51310003f31000, 0x3d31000f5330002e, 0x330019434000c632, 0x19433000913100, 0x1d43300075310015, 0x934001bf34001223, 0x3001a63300159330, 0x2e31000f333000, 0xeb330016f33201d4, 0x310001a32000cf33, 0xd431000423200, 0x1f332003733001a, 0x6310009533001313, 0x30012a3300122310, 0xf5332007134000, 0x6f330001f3300051, 0x33000f331000f434, 0xd432000eb3100, 0xe5330003f34000c, 0x6321003d330017f3, 0x32001a31000cf340, 0x16f330016832101, 0x313100090332012a, 0x3100042340008633, 0x2009531000913300, 0x37340017f33001b, 0xf320013033200753, 0x4000f43100071310], fw [0x6f31000e53, 0x10011f3320168320]]
set_option maxRecDepth 1000000 in
def PTl2 : List ℕ := [fw [0x2c523501a832002, 0x49224052331000ee, 0x35004b033002aa34, 0x17933203312340, 0x1b933001cc32003b, 0x5343038e32402ae3, 0x2501a334001a4340, 0x1d7350029b22401, 0xb732000bb340038e, 0x3320189330038633, 0x18333004883310, 0x4f635001b7330018, 0x6320053332002e33, 0x1003e13100171310, 0x50c32001a435000, 0x4635002d93100131, 0x320018e225016233, 0x3135003ed3500, 0x44131002c431003b, 0x7320027b324010d3, 0x21034b3320348332, 0x503320004631002, 0x2e31502593240336, 0x33204d3330003131, 0x13733000233200, 0x1623400093320029, 0xa310028934005273, 0x50236325045f340], fw [0x466332046333204, 0xbc35000a9330037a, 0x325016e35003b631, 0x1c230300a43300, 0x178314033b235020, 0x533003a831000403, 0x30032c235014d340, 0x322224026b34000, 0x5431001513500073, 0x3300488341028935, 0xa3310004c3400, 0x173400421332021, 0x5310025535000463, 0x4003032001d2332, 0xed325019c31502, 0xa3100331334006b, 0x3200206310032a32, 0x401cc33000313040, 0x302325020134001a, 0x3330035135001f83, 0x1002f422400c9350, 0x5832004f632000, 0x5332000dd3140396, 0x30501eb34001e731, 0x1e431003943500, 0x3083140358310003, 0xe33001dc31003f02, 0x403df3210201350], fw [0x37435002f733204, 0xed320017133000c9, 0x340031f340003a31, 0x4035934000123100, 0x1623200441340034, 0xb330050c34304313, 0x25047f302004c350, 0x2fc310045b31002, 0xaf332045031002a8, 0x34202e3330031635, 0x2d933003413150, 0x3f432401d732003f, 0x23250115340042b3, 0x1002c4340042a310, 0x44230502bd31004, 0x72320042331002c7, 0x31403cf324027634, 0x203ed34005273400, 0x13131004a7214041, 0xf30203e835004413, 0x30004a2040179350, 0xe6340016832402, 0x9a340029931000d4, 0x320023f320028a31, 0x28c340019c3140, 0x1793400273330014, 0xd35002aa350026b3, 0x300269310021b321], fw [0x3fe340020a34002, 0x3f3100206340003d, 0x320020133002f130, 0x402ce32003b63400, 0x1f834003b533004a, 0x1235014320403a83, 0x4004ce33400c9301, 0x4032000bb32001, 0xe733001e4330048f, 0x22403ce35001dc34, 0x3ca340035e3320, 0x351310047a22404f, 0x7310025f314031f3, 0x30034b3310041330, 0xb8340047632500, 0x1733003b5340030b, 0x30502f1310049e32, 0x4018631004523200, 0x2553200374340038, 0xe225045235002f13, 0x5047b32401a4330, 0x4ce234047132404, 0xc131003593300358, 0x3400452330006733, 0x10523320053f3300, 0x34b3200442330039, 0x4340034331005393, 0x3204a83100255340], fw [0x377335049f34000, 0x3033003673240441, 0x35004ab34002bd33, 0x1a835000123200, 0x49f35000b8305010, 0xd320045b33001e03, 0x3000ff2140336350, 0x76310028932004, 0x5034004433100299, 0x330052c224043f34, 0x39432004353300, 0x28a330030b340000, 0x5324009335005162, 0x24042b330042a330, 0x336340045f35005, 0x163250423340026b, 0x320026934001a533, 0x417330052f3240, 0x3ed320040a310043, 0xf35002e533500c43, 0x50043534003fe330, 0x2d732403b534200, 0xc4320004c32003e8, 0x32004f633001d733, 0x41734002b93240, 0x54320021533000e, 0xe32003ce34005363, 0x1003c731003ca330], fw [0x3b5320005834000, 0x53340050c342045f, 0x330003035001e033, 0x2053633000233500, 0x2c132004ed330013, 0xc340037433004bc3, 0x3001373100001350, 0x50c330047f30304, 0x4230400b53350359, 0x320018e324053335, 0x34b31001a53320, 0x3cb32500c631404f, 0x7330034334000a03, 0x2503af351018e332, 0x396304035133001, 0x3c350050c34000ac, 0x32401c731503af23, 0x100ab32504d33100, 0x16e3200503340007, 0xe335007832504c13, 0x3003e135004bc340, 0x38b334046b33202, 0xfc33003513400151, 0x3300063335041f30, 0x3031632004ab3300, 0x4a834004a531004d, 0xa35001b735002aa3, 0x3001a335003b7350], fw [0x2ea20400d433004, 0xcf315031f350030b, 0x31002c132101d032, 0x5038c33004d13410, 0x1cb32403af331044, 0x3330043f33000d43, 0x4002a834300a9310, 0x4da330028431404, 0x3532000a43100186, 0x330040531401eb31, 0x16e33000c43300, 0x10a224041732003e, 0x8340004133202763, 0x43040a34001a8340, 0x3d330026f33004, 0x9533401513400076, 0x33004da340016132, 0x503fe32004013140, 0xa3350006b330048, 0x823101b9310013c3, 0x2001c2302046d314, 0x205320005833000, 0x12330005333003ce, 0x33003ca320053f33, 0x2003e31003c73400, 0x933400128335012, 0x5325021b320006b3, 0x4001893100183310], fw [0x1f, 0xc224028c31004723, 0x1001153100040350, 0x133004ab32005, 0x2c32504a53300273, 0x310049f330002334, 0x3df32001b53140, 0x1cc3100017350051, 0x3324020531000e63, 0x10000134002ce310]]
set_option maxRecDepth 1000000 in
def PTl3 : List ℕ := [fw [0x18b33002a222405, 0xdd20502e43240057, 0x330014733100a633, 0x40183330008a3500, 0x2a232602d6315014, 0x32103df33205bf3, 0x3002ef23503f2205, 0x5131003aa32303, 0xd734305e8324056a, 0x3600280310002b31, 0x6007e36002ab3300, 0x29a3260299315002, 0x733503e5204039d3, 0x3502c832503c5332, 0x2c5324028836000, 0x1232001b63400026, 0x33005ab330012b34, 0x2027231003232450, 0x280360002f32000e, 0x5306012333001932, 0x3603b6354000d305, 0x11f353006635002, 0xb1325011a3310304, 0x310019936003aa30, 0x303a834301143400, 0x3a735403a6332028, 0x8330018c34002a03, 0x250303234039d343], fw [0x18c342015c31506, 0xb330018a3420187, 0x34202f6336042d34, 0x305f533003303150, 0x2ef22400e5305014, 0xf316059633002f13, 0x1603233450601330, 0x32350031e32500, 0x8a320036d3100527, 0x20503f733501cf32, 0x309325051b3300, 0x2d734605c730503e, 0xf310013731504983, 0x10030633505ec320, 0x1f8350030333405, 0xea32002043400051, 0x3500302326006031, 0x602c721502353060, 0x5b31605e133001d, 0x6225024021501e43, 0x5001b23200400343, 0x2f5325006632001, 0xd430405e9203015a, 0x34302ef325015534, 0x203f734302ab3600, 0x4a820502eb316014, 0xc34202ae31603ba3, 0x20018c33003fd205], fw [0x1ef342049b34303, 0x84315026c34003f1, 0x2240310305023034, 0x57723605183400, 0x2643600137314048, 0xb332048934302943, 0x1004873430604310, 0xbe36001cc35303, 0x6e33501cb3420476, 0x34301c433202a821, 0x4025834002163300, 0x203310022a320032, 0x4224047f205043d3, 0x3403303160461343, 0x3234001b234001, 0xaf35300b9345035a, 0x3350437324032432, 0x500fb35003213360, 0x45535405f2340045, 0x343031d20302303, 0x50019d33101f8340, 0x394310060a34006, 0x14320023335000be, 0x31004cc310044433, 0x32032001e43400, 0x417323033a336033, 0x9325060d33001213, 0x1603373160437332], fw [0x235342005130400, 0x3b32003cd31502e6, 0x35003c7326027533, 0x26e310011d3250, 0x492320026c330026, 0xa340007a32003b83, 0x2405d031004cd332, 0x22a330041e22502, 0x2334201a23100204, 0x3100448330051c31, 0x21e331021c3530, 0x379235006b320038, 0x131600a6324025a3, 0x1000a433500f0350, 0x102306003034102, 0x1533100c434003a6, 0x3150615330050431, 0xb31004ef3400, 0x33316051b341036, 0xb21502a3330028b3, 0x30024a3400397325, 0x36b316024231004, 0xac34303523060026, 0x3600050330054620, 0x501fe34300e93160, 0x1fb331038f314013, 0x8226014f31500473, 0x30047332300e5340], fw [0x313330025832000, 0xef31003f2203051b, 0x3320418325026f34, 0x200f633503d82240, 0x1503030150360009, 0x34101a735002f83, 0x6002ea226026a360, 0x7232001bc31402, 0x65330050935403cd, 0x3160505343015832, 0x504e533404573100, 0x59c340050234303c, 0x9326019935000493, 0x30013e30300b7330, 0x13e36000b332005, 0x9e360022233402de, 0x340014933603f931, 0x4014533500d53230, 0x3f431003a923502d, 0x434000c433003b03, 0x36043e31003a9336, 0x138326028935002, 0x8b32004ea34300c2, 0x310024034203a231, 0x6023d34202843100, 0x2073240179350009, 0x5330006a31001293, 0x1602c23500465340], fw [0x52b320025732004, 0x7a3260476316035b, 0x350042433001c424, 0x1057633204703250, 0x3153300117340055, 0xe3100522320046a3, 0x16041e22401a1324, 0x304340057420501, 0x9b336028934001b9, 0x31002af342046535, 0x2ae34202f73500, 0xfd33005f2360016, 0x3310034336004132, 0x15054e3430347340, 0x1eb360031331000, 0xf232001843610539, 0x320041331600cf32, 0x41032600be3050, 0x466360044834005c, 0x13600004330007e3, 0x3004a32450294350, 0x2de33002db33001, 0x842410347320028b, 0x331031534001e731, 0x6010a32402d43300, 0x161306028335300d, 0x8330041e32505243, 0x32009931003f4330], fw [0x31f342020f31601, 0x52340031a34200fb, 0x340039f360048a22, 0x40314332024b2250, 0x12b3410310331021, 0x5305048d326035b3, 0x4000e533005c1350, 0x5a934304b533604, 0x7e32604b332604b1, 0x32603d231501ed31, 0x6016920302333200, 0x4ab325014c320007, 0x6206005220202bd3, 0x160250315037e340, 0x4a3345014833004, 0x4e306059634302f4, 0x34304ed310046131, 0x602f134202b23340, 0x1db3260447320059, 0x2343045d316058b3, 0x30016333001b9360, 0xfa34103f732005, 0x8534303483140490, 0x32401c4361044522, 0x402dc34205183060, 0x35c236057f343057, 0xe343043d22401ba3, 0x2505c73060065306], fw [0x50f33501b632005, 0x88320036b3420325, 0x31502bd31500f034, 0xe120503ad3400, 0x433140567320056, 0xa330024b32503643, 0x53059c30603ee340, 0x4d0316001b31005, 0xf6354024331600d1, 0x205012e306035834, 0x203df33004c02240, 0x4f3325039433000c, 0x82040352342023b3, 0x350238326018c320, 0x5d7310015b35000, 0x3c36004b92350588, 0x3600183320034634, 0x203cb36005e92050, 0x150305013d31004b, 0x93360264320037e3, 0x30033b3420337342, 0x5cf343017c31502, 0x23316039d2360330, 0x33204d0315013e30, 0x502ef33505c73320, 0x2f7340051a310036, 0xd33004ef36004002, 0x4102ea3250485303], fw [0x437225044736000, 0x3c35001b9305013e, 0x34003ff340037331, 0x503a735302793050, 0x1a343054f32403a, 0x234205d034001f83, 0x30045932002b0310, 0xe343000d33204, 0x2d34005423240588, 0x3400179340000433, 0x2050c336026a3300, 0x1e433003ee330050, 0x4320041d35004243, 0x6005023160213323, 0x269360060432002, 0x7832503dc31003df, 0x32003f9325061734, 0x3061634303f43200, 0x3d431004f222405c, 0x330603d131002073, 0x1304113500381342, 0x37e34202c234004, 0xf232605203160187, 0x34104e423503bc31, 0x37535303743530, 0x4dd23503f723605c, 0xb32002c432303ff3, 0x5004d922604e5326], fw [0x43e330005e34301, 0x84341055a326005b, 0x34302d631603aa32, 0x4044e30503f43400, 0x31a3500230330059, 0xe350054c22405673, 0x4005553260159330, 0x42d33002cc31404, 0x6f34005393300156, 0x205054e316053f23, 0x503ad33003df3310, 0x1ef341042231002c, 0x731602b036005493, 0x250468340022b305, 0x3d9331054131602, 0x4b3240392315041d, 0x34003ce35303cd34, 0x20208330056a3400, 0x573600052204056, 0xf32403c934301cf3, 0x10000b3200294330, 0x2ae315019933000, 0x3635400263200150, 0x34002ac326003334, 0x3041134002c23200, 0x303430459340044, 0xd350030b33402a63, 0x25002b34302f8350], fw [0x448350044433200, 0xae214028434005f2, 0x35001b6330034c31, 0x347330007e3200, 0x43535305cc335032, 0x231604c635003143, 0x510618302026e340, 0x1c434100a034302, 0x6c32005d0350009c, 0x3320610245009835, 0x4031a36000463200, 0x57320046e310046, 0xf330037331400903, 0x43006530503d9306, 0x350320025a34004, 0x6833000803430413, 0x3420579235057322, 0x4045734003433100, 0x5a4316055e320057, 0x7326056736000f03, 0x102a33400227320, 0x49320022736004, 0x34205622350569, 0x3260561224057420, 0x3044d34002423300, 0x22630302f8320006, 0x5332056132602033, 0x5002d53510060343], fw [0x2ab35002d432002, 0x6433005e822403cb, 0x350061034500ed34, 0x3004c31004d53300, 0x5e8326004231000e, 0x934303ba36004923, 0x30058321500ab310, 0x48b331048734200, 0xe333200383100055, 0x30602ef324035e31, 0x5014730504663100, 0x4c6340034c360028, 0x8350055121404c13, 0x1000dc34305d2336, 0x5fc32504f635003, 0x57324039f3500355, 0x326042e34005c422, 0x402a331004613420, 0x5d73300161350046, 0x5360045f331045d3, 0x42034c33500c7332, 0x23333000d320602, 0x2b30603103060257, 0x340037f320009c32, 0x405b8326044e3310, 0x4ef33000bc35405a, 0xa235015b36004d53, 0x40028b3100446353], fw [0xa326002634001, 0x40320056334004d9, 0x353055f350058835, 0x9b31004253230, 0x3c524104d5342014, 0xd360031532005c13, 0x20041e334031b306, 0x51a340013533200, 0x393260133354010a, 0x33404d033203cb31, 0x12340056a3200, 0x12e34304cd331012, 0xb34303a631601293, 0x430128343014d310, 0x473203016334001, 0x84351006a3500121, 0x3430474315001f31, 0x5001a316011a3320, 0x7b225001331504b, 0xb35300ea33402b03, 0x503ef36004f6340, 0x39f320000532402, 0xaf34104b235305a5, 0x2150106343003236, 0x10233204ac3420, 0x38431604ed33002d, 0xe320030b32405f53, 0x400fa34305f5326], fw [0x524331057234005, 0x6e34005223300412, 0x3030520342051f34, 0x2047331303fb3600, 0xdb310003b330004, 0x42260563330007c3, 0x25055f340007b325, 0x35b330005534003, 0x1f34105093530505, 0x34203fb335007132, 0x503f931505023420, 0x123300123320044, 0x7350050433000cf3, 0x100320360016a354, 0x56a31001c435100, 0xd530404c8324015f, 0x354057f340001e21, 0x5001d235005b3150, 0x159332015534304f, 0x134203d930502693, 0x5002ef23403d8325, 0x1f31603d732600, 0x1e31600123600592, 0x210001b320057235, 0x3c5361052d3100, 0x14c343056e350001, 0x3316024420502583, 0x300147332000d306], fw [0x3c32001db35401, 0xd934305bf31001d6, 0x3320258360046131, 0x501cc35401382250, 0xa423501cc220056, 0x9353056834205ec3, 0x4005ea3400220315, 0x1c4330015b31005, 0xab310012031000a0, 0x316045031601bb35, 0x402c920503433200, 0x5e135001a7320025, 0x4350019333502883, 0x20055a3530099330, 0x51c30601af35405, 0x55353025736004f9, 0x3100104310007233, 0x54e34200bb3260, 0x29a2360498350008, 0x7203054534201b63, 0x60019d3320541342, 0x7b32603f731002, 0xc4303037e320034c, 0x3040193343053234, 0x200c436004f93060, 0x57f330018c343052, 0xb330018734305c13, 0x30009a3350485323], fw [0x12331000e921502, 0x8936006013400223, 0x34305b8353046635, 0x21e33203ff3300, 0x42531305a9342020, 0xf33201a236005a43, 0x4205ec330041e324, 0x5ea330061434004, 0x3203010230503ee, 0x32004f9305061536, 0x3fd20301d63240, 0x5e134000fe325020, 0x3540320310060d3, 0x50020c20501eb320, 0x3df310041232303, 0xdc3300592342048e, 0x325060b350048a32, 0x5040c32300ee3140, 0x58b33203d434005e, 0x4306024031603d13, 0x40048231601ef343, 0x1ed33200bc22600, 0xc1325059e3100585, 0x3420033215027934, 0x26930100b82350, 0x601350047732504c, 0xc36000cf33002ab3, 0x20047132603bc340], fw [0x133226006636002, 0xd534100ae3160459, 0x3100139326016f32, 0x505c0316016d3360, 0x1373360129215044, 0xd330021530600503, 0x50025634302a8316, 0x4eb346053936004, 0x663400548323011d, 0x224035f204005734, 0x157314006a3600, 0x4003410576306000, 0xc315010e23503ba3, 0x30042d3200243343, 0x90241022632301, 0x14330061433000fb, 0x330003b350042233, 0x18b31002352050, 0x41d3300204320003, 0xc330023835405963, 0x603163100163360, 0x60d340002f35005, 0xd036001383250344, 0x32000f623505cb33, 0x60b34005c83420, 0xe031005c7331041, 0x1330020732304be3, 0x35022b33205c0342], fw [0xfa241034736001, 0xab32601a9336001f, 0x342001e342006b33, 0x2af343053c3140, 0x2ae343026532002a, 0xc343001b330009c2, 0x2600133320537325, 0x53433500d530300, 0xd33105183050314, 0x341059630504ef35, 0x42e36000503400, 0x51b351004c330004, 0x731003c534106173, 0x420616342008a360, 0x1f1245031336004, 0x2432002f73600158, 0x224028b332004234, 0x287354051c3500, 0x15c336007a340046, 0xf320015731605e82, 0x26046e3400149235, 0x13d320003834005, 0x5e36005733340468, 0x3200276354006b34, 0x57630505023150, 0x72360031633002d, 0xf3060139224017e2, 0x1041e23403ef320], fw [0x24a31001a733000, 0xb734003e52020316, 0x320058531601fb30, 0x500b3330005f3420, 0x1b432501f134501b, 0x233001ed31501993, 0x2001e531604d5320, 0x2ec343061830302, 0xea332027930602df, 0x2050203360026a32, 0x19b23502df3430, 0x9b330019722404e, 0xf32002dc34300463, 0x3000443530095310, 0x3ec20602d634300, 0x32310056733001cd, 0x3250272360019732, 0x504c633001cb3150, 0x34531503fb34005f, 0x232004c134004c53, 0x1404473300036353, 0x2c7343017933000, 0x9932000c23500030, 0x342002e353007a33, 0x3c5330054c3250, 0x4dd3350254306021, 0x631000b735001b13, 0x16002333100b3340], fw [0x14d330035535401, 0x1432000fd3100465, 0x310013d360052d33, 0x3ad35003452140, 0x7b226025735000f, 0x233002e636002273, 0x40020b3460208304, 0x344321006c33405, 0x34205020633600ab, 0x320023433505c232, 0x5027235001eb3300, 0x44831000a0342033, 0x4343059c30503323, 0x4301fe32601fb306, 0x27531005ac34500, 0xd8310009034200db, 0x340027b234032234, 0x3031f343031a3430, 0xe332601df34600e, 0x32001d522402173, 0x35031433004cd330, 0x31033202ef33401, 0x4730601da326020f, 0x31502ea32404f633, 0xfb36001cf3300, 0x59634000f234001c, 0xb316059134604ca3, 0x1401ba22400ef360], fw [0x14c330004935001, 0xa2350042e3050148, 0x34000fa342057f32, 0x55131505aa3350, 0x24b2240179360037, 0xf31002ef22502943, 0x40038735402db310, 0x384343057233000, 0x5530500e9342056e, 0x330024934602a336, 0x27b334047e2360, 0x2f34000b6335035, 0xc335038620602273, 0x300563320055f330, 0x22a310037535403, 0x7435400e033005f6, 0x326026531000dc34, 0x2012034002e63200, 0x36b34300d2353011, 0x731003fb30100c43, 0x10009c325026a350, 0x364354014c34003, 0xc535103642200256, 0x31605d7320061532, 0x14835001043400, 0x35c343035031005d, 0xd33502b222400793, 0x1505c33050358343], fw [0x2803, 0x20018334002e6340]]
set_option maxRecDepth 1000000 in
def PTl4 : List ℕ := [fw [0x185315001e35002, 0x49306003f22601b4, 0x23500d4325031d34, 0x2a020502ce3200, 0x266370016933002c, 0x5336001537102df2, 0x45017e33602e2350, 0x1b0224030236101, 0xf033503063300024, 0x36002e2341001131, 0x6009b342009a3530, 0x7f23700ed33001e, 0xb33401d335002013, 0x540096353024b370, 0x242350014436000, 0x93353007430600d2, 0x236004f37002b930, 0x7000b30503143240, 0x9134200e234001b, 0xc33000c133000752, 0x37018637000dd360, 0x7326013a37000, 0x11310008c342019f, 0x22701f634301f535, 0x40340306008b3400, 0x2b633001f433202f, 0x32001ed31001f33, 0x5400cd34001f0343], fw [0x1a432601dd23602, 0x1f33400c1342021d, 0x335018a215021c33, 0x4021a33502303320, 0x19f3270115370018, 0x1370018c31701d42, 0x36022c343030f305, 0x216310006b32403, 0xa35200e3340017d, 0x215018b202032932, 0x182347009e3340, 0x1cd2250024310019, 0xa32500b9353002c3, 0x16017d317022c360, 0x26035100dc32000, 0xe83200198336004f, 0x35000b5342018133, 0xb435300532370, 0x192325019b201021, 0xa34300fa35003343, 0x24019a2350172226, 0xfd370002431702, 0xfe310016e2240176, 0x31600cd33001c023, 0x502fe370016d2240, 0xec2350174347002, 0x537000aa331016b2, 0x35018c316016d326], fw [0xe834001d424601, 0x2731000793700059, 0x37101a432702de35, 0x253354019f2260, 0xe33600250343024, 0xf343024920503453, 0x3001ce36000df342, 0xde342024934302, 0x3731001b93270007, 0x2060053337010631, 0x5f320004f3170, 0x31437000d734200d, 0x3353023032403423, 0x3001b333601f6360, 0x12d35001bc36001, 0xb2325016c3200197, 0x22400cb343011e23, 0x700dc37000473170, 0xca3420192224004, 0x5336019833700743, 0x5004334600f9360, 0xfa340013e30402, 0x3d35400423270031, 0x30601e3225003f32, 0x6007132300063350, 0x12834000f6350019, 0x4316011d35003383, 0x3001a63250332351], fw [0x1d6326011634201, 0xcd22401ea3250224, 0x24500f9350008533, 0x1530600c93270, 0x27e3540079327004, 0x132601d032701cc2, 0x1501cd32701f2235, 0x21d216010e33100, 0xb6352007332701cc, 0x3170074340029f37, 0x10a34200e33350, 0x1e33250193206002, 0x132002a837101c33, 0x2601dd3360146237, 0x269332026635403, 0x47360001535101b7, 0x23501be32700f934, 0x201b622401d93160, 0x12d340021c33001b, 0xb327002b32603023, 0x7101d433601b6326, 0xd322702a930601, 0x24330026034300f6, 0x3700223307024533, 0x401cd32501143100, 0xb6326025b354033, 0x4234011d34002002, 0x1502573430339341], fw [0x135353021d23602, 0xa3206028c3450169, 0x3200133353029f34, 0x300c9325029d3430, 0x29c34301d3360009, 0xa326009337100993, 0x46010b31601ec326, 0x1fa330015832002, 0xb315029934302e2, 0x3700159310014437, 0xc936202973430, 0x43360205336009, 0x327016c237008d3, 0x25033236101e2235, 0x1f360028f33201, 0x2c34201ed3300088, 0x31701d3340012a35, 0x301e332701dd2350, 0x1e13050103345004, 0x3206027833400a73, 0x1001273300086336, 0x84306012235301, 0xde3270019341030e, 0x310021c350016734, 0x1f431501f23250, 0xdc31001f133601d, 0x4235011c35300883, 0x10016233001d7327], fw [0x2db350019333702, 0x2b34002b9343021d, 0x31700a0360026e24, 0x5018032002173300, 0x15b353015734200a, 0xf303022c31600af3, 0x6001fa32002af354, 0x15134202ad35401, 0x503530232350014d, 0x3530158370007533, 0x5020b31602253160, 0xe6324023b370022, 0x4345003723500223, 0x37032b24700dd350, 0x5c361022132501, 0x2e346029d335006a, 0x2020059351005e32, 0x14434202a83320, 0x21d31602f936000a, 0x732000ac336001e3, 0x4002a735402fa206, 0x2a635401fa37000, 0xc921702a72200217, 0x3100167330013d35, 0x3032c20602e83100, 0x13a34202de301013, 0x131001f6317011e3, 0x3601613500162320], fw [0x1cf34001a333002, 0x3f37002dc3320070, 0x360017d342033b20, 0x6025e32702d53100, 0x119237022b33002c, 0x5335034731000992, 0x6031d31000a0330, 0x266360017a35302, 0x593260123345031d, 0x360017934202d835, 0x40115360028d2350, 0x16134000ee310017, 0x734202bc334023a2, 0x201763420063370, 0x23f340023433701, 0x9935002cf3430172, 0x35302b833402d720, 0x501b836002cc3430, 0x22b37000e233001b, 0x134002dd31002c43, 0x5400c931702b3324, 0x242316014930701, 0x6934002c42200221, 0x224014d310027331, 0xfd360029c3700, 0x225317014633601a, 0x5340021d21502bc3, 0x401a33400162331], fw [0x2f1310005936101, 0x931602f93430116, 0x31000ad32002f734, 0x3025822601993310, 0xf634000bf31401b, 0xc35001e034000ab3, 0x3002df34500a9330, 0x29c350024c30600, 0x4f32002dd34602a4, 0x236025932702f034, 0x3025731603323710, 0x1943420225370025, 0x3226024832002553, 0x1600fe336023f330, 0x174316026e34500, 0xa133000ee3600158, 0x36002e834300dc33, 0x1d837003403500, 0x21a32002e634300e, 0x333001b133000e73, 0x400e737002d3334, 0x1cb236016c33601, 0x8c3420093361018c, 0x350024733602e335, 0x401c930502e23430, 0x30f30600ec32501a, 0x53300242317017f3, 0x3101ca35002dd354], fw [0x18a32602a232500, 0xb5350028a32601be, 0x35301bd34201bb35, 0x3007336102093600, 0x1bc3700025320031, 0xf35402c223500af3, 0x500a5310027e226, 0x1e0330027f34701, 0x2c31602e931001d9, 0x31001f0236029231, 0x501af35301982370, 0x2b83020291316019, 0x333601f6370021c3, 0x402b2310030f332, 0x267320019934001, 0xa9342001f370030d, 0x34301a834201a534, 0x200d332601a43530, 0x268224018c31000e, 0xd35001a2332007d3, 0x36030a3540119337, 0x24320010530600, 0x9b34100c93150182, 0x316026534701ca34, 0x74330021c3010, 0xa83400149306013, 0x822700bc20200723, 0x37019c342005c371], fw [0xfa330021732001, 0x58327023b3400334, 0x334022d350007223, 0x7018a32501553270, 0xdc36002a2224008, 0x532001cf31002a32, 0x201de35302b4316, 0x14d32002a123500, 0xca341029f2150203, 0x31000c9225004d20, 0x6022737002493070, 0x2a1337021a23602d, 0xf23600bd310029f3, 0x1701b43450149350, 0x29d32701d333101, 0x44316029a3260339, 0x343029423501d035, 0x3016b23600ef2030, 0x1d93700015307006, 0x6247017531402153, 0x40013d3270332343, 0x292316003135002, 0xa8305013b31601cc, 0x342028c235017431, 0x5013932601383270, 0x23231000ed32002a, 0x4336004f360028a2, 0x2400cd3200015361], fw [0x128310013832600, 0x1e354017631500dd, 0x33000af340022d34, 0xf9341011d3300, 0x2d83270172327001, 0x934301e435002003, 0x42000233502df246, 0x2e236001f635001, 0x6e325015833001e3, 0x2270248360016b33, 0x6001534300ee3050, 0x1f634201f5353023, 0x32600e623400113, 0x43024b3400010343, 0x1f335300c433600, 0xe730601d43460156, 0x30501d7340000b33, 0x2023e34002db3700, 0x5037001ee34200e, 0x6224010633002c33, 0x3602c1336030e340, 0x215330024b31002, 0x2133600de3410339, 0x2100123335034620, 0x401cd227015b3710, 0x152360013135002a, 0x4235014d36002a83, 0x7015a32701cc217], fw [0x160335012a35203, 0x325019732501b8, 0x31002fd31602d532, 0x33422500b02010, 0x373430225342014, 0xd34000fd33000333, 0x4300c13600200335, 0x21d34202ce31001, 0x7c3040114350022c, 0x370016c310017c37, 0x26434002673700, 0x2d7202018a316002, 0xc3430185316024c3, 0x501833270217340, 0x7932002cc21500, 0x2a34302f935002ca, 0x2240029354034030, 0x7023e33000183450, 0x1d9350026034002c, 0x52150181320017d3, 0x1602cc316010a341, 0x1ce310012d33001, 0x2f305020f33101e8, 0x34502c531602df33, 0x6002434300793100, 0x2b6320020b342031, 0x4320013e33403132, 0x2401313400020343], fw [0x5e34301d831000, 0x5d343031d327001f, 0x310005c354024234, 0x202f1320018c3700, 0x21c3060314340015, 0xa351013a34101a53, 0x71028e350018c330, 0xe7350031232502, 0x1d336015934000e2, 0x320018631002b830, 0x4005f37002643300, 0x23d353021c335005, 0x434301dd34501583, 0x100037335021d217, 0x29c360004f34301, 0x6b33502fe330025e, 0x32001a5251011533, 0x4c35402ed3370, 0x33924002e6215026, 0x33001cc216004a3, 0x540032334029f310, 0x20f306030e35002, 0x8234000853700314, 0x35002e8317004734, 0x3016433402323600, 0x42343005036002d, 0xf23501cd33400733, 0x710302327002a335], fw [0x2b227008022002, 0x9350008536001d9, 0x317032b337007935, 0x40078343006b3340, 0x269331012a36101f, 0x5360007434300583, 0x10005f3100266353, 0x245335007335403, 0x1a224002e310029f, 0x3600070354001c31, 0x28e34001bc3400, 0xaa30501cc316017, 0x2361018634002603, 0x42015b3520336325, 0x334325025c34201, 0xc733602dd33000f8, 0x206025935302fe32, 0x26631002573420, 0x3130701be371025, 0x5342028233001bb3, 0x2001be3260013226, 0x12f306013033601, 0x6732003342350250, 0x342002e37001b733, 0x6024c33101e22360, 0xb53600249342016, 0x2310006a206004b3, 0x45031f3260273330], fw [0x1c3323029734202, 0xb2340013220500a7, 0x330005323602db34, 0x29233202093100, 0x1f337100e237001f, 0x6316028f33102273, 0x60009b343009a354, 0x1f431602ce37001, 0x1a201017c30602c6, 0x340021c320009335, 0x401ee36101f53700, 0x1d93200347320001, 0x2315009134302253, 0x6000903540010316, 0x3f225008e35402, 0xdd320007e32301ed, 0x320000d315002e35, 0x25c30700883430, 0x21f3240216360033, 0x4224017734100743, 0x35032d30401a2314, 0x84332000231600, 0x336012832002b6, 0x37001de37101e233, 0x602a832601833610, 0x19f3260333330002, 0x435000a035003303, 0x37018c3600149340], fw [0x1d226024835001, 0xdd3350227310003f, 0x235001d32702a833, 0x1024e33400372700, 0x2c633002a735302d, 0xd247024a33401d43, 0x3500b63430018337, 0xbc206001121500, 0x2c315002b3270063, 0x3300280316020f30, 0x501d133401523500, 0x1231601cd324010, 0x5350006334000113, 0x1701ff30400ae354, 0x9121001b132001, 0xff370000a2240256, 0x320009433400c131, 0x29f342015a3610, 0xd31601cc315000, 0x8235023737000aa3, 0x320006235000b306, 0x29c342014d37000, 0xc1350000a32600b0, 0x205008d33401bb34, 0x24316025e3600, 0x2d635001a5320029, 0x9342034737001fa3, 0x10000633701a3320], fw [0x17c350003822402, 0xc534202c4353005c, 0x327003c330024b32, 0x23f320021a3100, 0x27534501de36100d, 0xc35400db35400593, 0x2602673600037327, 0x1e032000c922700, 0xdb220027132302a9, 0x35000e236000d234, 0x3003533002a63070, 0x2a53160314310007, 0xf2360223306002f2, 0x240053336004f316, 0xca34300c934300, 0x2b226003031600ed, 0x340002f326022c31, 0x702b434202b33310, 0x47316022b32001a, 0xf352002531003143, 0x300025226029d306, 0x42326003f32500, 0x3e32500bf33202d6, 0x340022132602ad35, 0x301ca33001a83410, 0x2532702f0340003, 0x832501e233502563, 0x30002232700f9370], fw [0x21d31501d736001, 0xeb304025c3060156, 0x340025937100e633, 0x402e234202513030, 0x243700294345021, 0xc32402b830102c23, 0x4502513700291325, 0x15205005723500, 0xf934302573150059, 0x327025e31000f735, 0x4005421502bc3350, 0x1d424501dd245005, 0x7337032934002913, 0x6202e83500306310, 0xb5310025332702, 0x4236002513260054, 0x316024f316027e22, 0x700d9323004b2350, 0x1b83200070370028, 0xa33400eb35400d23, 0x3501ce35001d9360, 0x2b1316024231000, 0x4122602cf34201e1, 0x3400063350028333, 0x401cd23400ef2050, 0x12a37102cc34202f, 0x330004132700df3, 0x4300de3430232340], fw [0x30a353029031001, 0x2a354007533701bb, 0x37001ff306012235, 0x4027e32702df3460, 0x1213430302353008, 0x8316025e330015b3, 0x61015a371011f354, 0x34535000a037001, 0x1e34301bd35102fd, 0x3420329330008733, 0x6033433601283700, 0x2f93420333320008, 0x430502a434502a63, 0x6021532002a5315, 0x1f3352011434300, 0x823250342350022c, 0x35001d832002f034, 0x200b621501e43700, 0x10f35402d3335007, 0xf336026832503342, 0x36010a3430109332, 0x2e932002e834202, 0x9d305006633702f9, 0x31002e6342026036, 0x1015230101a53510, 0x33835002b8303023, 0xb35001ed370025c3, 0x7100733260203340], fw [0x21632001c631001, 0x83371031333402a6, 0x3500333340006e21, 0x6008c30700b83250, 0x932260146343009, 0xa327014534301443, 0x4302253500096327, 0x21d235029f31600, 0x8d22400933270290, 0x3700299361022b36, 0x20033602dc3060, 0x105307029d340013, 0xd354034534002b63, 0x6001cf320023e320, 0x13b343013a34301, 0x38354008b330023b, 0x31000f6330017237, 0x1002e360031c3530, 0x2903460135220005, 0x31002b832403423, 0x40024e3240242330, 0x1a1310011e33502, 0x9731000c9216022d, 0x330030f331024532, 0x400e3320007f3370, 0x79226012f332030, 0xe360016136003383, 0x400075235012c343], fw [0x172354016034501, 0xc6330000b33100e3, 0x3500237320011923, 0x6003733602513050, 0x35320016c343033, 0x433502b7325013a3, 0x60018635000ed370, 0x2ec33401ff35000, 0xb82240326316003f, 0x236005033000cb32, 0x6026432000c93160, 0xb83270063320019, 0x9360016233200372, 0x36014c34500c1370, 0x25c351002131002, 0x1d337007a2160260, 0x32000ac235027e32, 0x601d723700a53200, 0x14633500c1316027, 0xa334001c34002d53, 0x60023d352015b354, 0x15a34302dc30502, 0x7533500a83050158, 0x35401a133001f336, 0x100a8337023f3600, 0x1553540144350002, 0xa23702a8306029f3, 0x5002ce3600339342], fw [0x190220011436003, 0x14334002635301cf, 0x3700156306002535, 0x3006331001d73050, 0x4f310033230702a, 0x4335018a34300d52, 0x26013e3050005335, 0x18534300d322602, 0x8e33001833540002, 0x336003724301be36, 0x101bd36100062370, 0x17f332001f35300d, 0x332700c9215001d3, 0x53017d3430248330, 0x20e206018b20601, 0x6c335001934200cb, 0x32701bb360029e33, 0x400f636001243100, 0x2ca3250025360028, 0x232001ce370005e3, 0x40001534200bd320, 0x1234202e836000, 0xc4326001134202f1, 0x3700177343017634, 0x3017533200c13170, 0x3f33601a5361003, 0xc320005f340000d3, 0x3201bb310025e370], fw [0x10c224029c34100, 0x7e325010e30601af, 0x354033c334004c35, 0x30259361002a3360, 0x2db36000fd320007, 0x833701a934302973, 0x41030b31001a8343, 0x12932701a534302, 0x4a304029030500ff, 0x224004135301f532, 0x13137002f73160, 0x28f3300193335024, 0x237002b732300aa3, 0x600ff326003c340, 0x8534002ab20200, 0x1e307021d2370332, 0x306032d334011933, 0x6025631001163160, 0xc92620267330003, 0x534002ee30401f53, 0x1002de37002e8316, 0x19933201a132002, 0xe6316010e305005e, 0x330003034201e430, 0x600ef202010c3250, 0xe833002e8370010, 0x9315019334300dd3, 0x20019035402de346], fw [0x181310013433602, 0xec32401d93430151, 0x316015032701d333, 0x202a937001d23430, 0x79360029d330022, 0x3350031d37002d72, 0x303273360324337, 0x2db33000ad34002, 0xc6320012c2150145, 0x316025d20502df33, 0x501cc34300ab3500, 0x1cb34300a9350031, 0xd320031f327008c3, 0x60122226008b320, 0x31a325000834500, 0x3f335012732002a8, 0x330031732500a135, 0x11532000412270, 0xa53600122327005, 0xe342005d34201be3, 0x5401bd34302a4245, 0x7031002b930602, 0xd33240059343008d, 0x2350058320011631, 0x701ee35101f63100, 0xa034001c6320005, 0x4342023424702513, 0x400334226025c361], fw [0x1693100151, 0x31701ee34300ad33, 0xf9241013a3500, 0x2993510198236014, 0x421500ab34000803, 0x5300a934001d4345, 0x144317007b35301, 0x3d22600a13400138, 0x22602a634000bd37, 0x180310015a3260, 0x1cb3350334326018, 0x922602d6330001e3, 0x6026b20602ee334]]
set_option maxRecDepth 1000000 in
def PTl5 : List ℕ := [fw [0x1b325003834200, 0x78380004624700db, 0x314006f316004a34, 0x36342001b3620, 0xd317004324700b, 0xc320000b37100323, 0x4200ac248003c301, 0x8e343006720100, 0x203380011350000a, 0x3810091310001736, 0x3000932800273450, 0x9a361000a271001, 0xb280008c343001b3, 0x2700612130013352, 0xa261005a27300, 0x96371006023500b5, 0x320006131500bb35, 0x735000bb3410, 0x53160096320001, 0x7337000337100943, 0x5000962100011370, 0xb8352000f33500, 0x3833000873540005, 0x310008634300c232, 0x85354001b3360, 0x843540074330001, 0x332600db316005e3, 0x100343370022353], fw [0x9d346004733100, 0x3d326008131400ad, 0x361009c346002027, 0x100af382000e3340, 0x134100a0354006, 0xf262002b360001b3, 0x1700db3310020261, 0x7c316009c35400, 0x193260016371000f, 0x302000a326002834, 0x5003d335008d3070, 0xac306004d310001, 0x43160043254009a3, 0x5400ce3470098354, 0x20228009822000, 0x79360002b3800091, 0x3460012327004b34, 0x4e23600963540, 0x1131700d8330008, 0x6360002033600973, 0x40006b337001b217, 0x5a201004732600, 0x4634700b8361003e, 0x3530020373003c35, 0x3007436000093100, 0x4334700cf306009, 0x1354003034600093, 0x3000a0371000e336], fw [0x1c301003237100, 0x9d2270020326008f, 0x316000a348000336, 0x100af34300ad3540, 0x17301003225100b, 0x83710030337002f3, 0x20001c325001b315, 0x8f236001236100, 0x8621500563530085, 0x22600be310008422, 0x6000734000002010, 0x863170095226005, 0x3353008432800183, 0x1400d0206000a246, 0xa8343003d32400, 0x334700a734300bb, 0x3700056360004634, 0x600a6343002b3280, 0x223700029336003, 0xd3520096370002c3, 0x100ad3010009370, 0x2531700d336100, 0x4e34200223200060, 0x246002f310004d33, 0x2b210004b3530, 0xcf3500030237002, 0x5310005d33600483, 0x420020328000a361], fw [0xbe343005133600, 0xa9236009f336009e, 0x3250096226001b25, 0x9d327002b3610, 0x2023600bb343009, 0x6328007133000943, 0x1700b9354005a338, 0x30335009f24600, 0x1b235004e325004f, 0x36300b8354001333, 0x70077246009d2470, 0x1b341004c325005, 0xe347001b22500462, 0x3700993250070336, 0xb351005331000, 0xa323500872810020, 0x36100b4354001833, 0x1005133700ca3610, 0x78340003e371004, 0x7314000a37100b93, 0x10003c3710094316, 0x8f317005b30700, 0x8e21500283350022, 0x34000a8370002030, 0x1004f33700713400, 0x3b337008e317004, 0xe326001334100373, 0x10009d2010092327], fw [0xd335400ba34000, 0x56380008b3300011, 0x36000b8310006f33, 0x6002037100d23540, 0x51327003e36100c, 0xe346003c36100a93, 0x360030245004e316, 0x7c310007437000, 0xa022600863700073, 0x34200b8380004b38, 0x1005a228003b2070, 0xc633500a0328009, 0xe224002838000563, 0x7000d330100c3335, 0x17361009133000, 0x9d226001636100ca, 0x343003d314005a33, 0x6009d328005b3060, 0x4b21000b0236004, 0xc2510046337006c3, 0x530058334004a320, 0x5a373004831000, 0x1b33800c434300ba, 0x34500a8350001132, 0xb934600c33430, 0x99224000a24800d, 0x33710074350002e3, 0x3000993270064345], fw [0x79310000935400, 0x56310001e2070054, 0x325004b361003236, 0x1001237100bb3600, 0x86350004c301000, 0x7354003e34700963, 0x800087353003d337, 0xb1337008634200, 0x5343001b2820084, 0x353003a347009124, 0x8006033600af2150, 0xb03380001343008, 0x234300af31800732, 0x10003d24000ba360, 0xb2336008b32000, 0xac33800ab33700b8, 0x360002b33000a923, 0x500a0281000b3610, 0x1b238002b371008, 0xc33700a933800b22, 0x4600223100022380, 0x7b353005a32800, 0x87271005b3500074, 0x34600b0336009c20, 0x700af31600793420, 0x91320007c370009, 0x6310005632700a53, 0x3700973100037370], fw [0xd1316009636000, 0xb370005a23600a0, 0x271004e337002b38, 0x1000322600963530, 0x14343005e361009, 0x5353001034600943, 0x4200c42150013343, 0x53360007f32500, 0x1235400bc3100053, 0x352000f345009a30, 0x100a8360006f3170, 0x113430087220002, 0x236000be21500c73, 0x10013240009e336, 0x20381008533700, 0xbe3170016301009c, 0x348008f342004724, 0xa346008e3420, 0xc532700c4316003, 0x8360001b382000d3, 0x4300b53100051361, 0x66304006637000, 0xb343001b270005a, 0x3260051301001737, 0x100aa30100753350, 0x43246007c350004, 0x348002b37000073, 0x46008422800b3213], fw [0xa247008631600, 0xda33700923730085, 0x32700a022800b537, 0x8432700663060, 0x842010087261007, 0xc32000b8370008f3, 0x25002b35400b9320, 0x9d347000b35000, 0x9d228008f362000f, 0x3030025343009c34, 0x700ba30500af3370, 0x78360005c347002, 0x238001b33500a03, 0x53005b34000d1215, 0x4a310004b37000, 0x203540059348007c, 0x31700d1317002020, 0x1000a227001b2270, 0x183240095346009, 0xd353000b310004c3, 0x61001c343004b371, 0x84227006720200, 0x1b34300a030100b9, 0x33000ce226007434, 0x9134700853360, 0x1b24000ce327009, 0xa353001833200773, 0x3600983530017354], fw [0xb0238000d21500, 0x5338000c33370075, 0x2450084326006b34, 0x7001131600202270, 0x8d306003233500a, 0xc350004a38000752, 0x3500823250047371, 0x10327009732000, 0xa226002b31000a9, 0x2380073341000a32, 0x8008e316001b2160, 0xc2340004b310003, 0x3450059248009b3, 0x3000af3420034343, 0xf30100ad35300, 0xa301001b242000d, 0x316004e27200bc38, 0x6c35200b92470, 0x172260005215000, 0x73380006337005e3, 0x710005317009b320, 0x38310000a32700, 0x932700a83420038, 0x3500089337001321, 0x5007833000713200, 0xa7342009233600a, 0x634200da235002f3, 0x3000873810003301], fw [0x4334600a038100, 0x223270087352001b, 0x31800c734300a032, 0x700c6342001a3200, 0xd8350002836000a, 0xa3400019224009e3, 0x260047332008b310, 0x4a37000a934500, 0x2131400183170020, 0x327001f33600ca30, 0x100be34200302360, 0xa02610043354001, 0x4215001532700bb3, 0x42001431700ad220, 0xaa330000a28100, 0x1b316004b320009a, 0x37100b8353004b36, 0x5137100be3500, 0x552010094360009, 0x7330009638100193, 0x25001b2360079350, 0x7c360002832000, 0x96327009431000a0, 0x2270028330005632, 0x27235003e3460, 0x3f35400ba302003, 0xd33400c2330000a2, 0x10066350004c371], fw [0xbc370000235300, 0x134200ba33000c5, 0x3730037330000932, 0x1b24100db3320, 0x46236005d334003, 0x8370003230100302, 0x35005b3460038316, 0xad37100af31700, 0x87361003631600a0, 0x32600b5360005a23, 0x800af31000963610, 0x20273005b354005, 0xa354009d32600d13, 0x4200563540030336, 0x1b260005434300, 0x1b262006c2010092, 0x361004e335000b36, 0x5335400b82100, 0xd83400022328005, 0x1354008334700943, 0x3000923010030246, 0xa6310002022600, 0x4f35400ce35300ba, 0x307004e343002835, 0x2b32700473240, 0xca3420026336000, 0xf305004c343001b2, 0x15002531600ba346], fw [0x42327000a22800, 0x94370004b32700c4, 0x317001b33700ca25, 0x1001a31000123010, 0x78350009d348009, 0xb310006c35400483, 0x16005a227006c220, 0xbe316002834000, 0x730700283100046, 0x3360019336001b23, 0x700a0201000b3420, 0xbe3700092371004, 0x33800b838100872, 0x100033460042325, 0xa353004624600, 0x432800011310009d, 0x2460037320009534, 0x7000938000a93350, 0x3e226004f22600b, 0x730100ba30100623, 0x45003e327003c327, 0x79370006720600, 0x6034500be3600037, 0x380000534200b331, 0x400a533400383170, 0x36215003e30100a, 0x36100c533600033, 0x53005e3460036317], fw [0xc7325002e34000, 0x5e327007f3430030, 0x3470056328008730, 0x1005122600133350, 0x7c343007b354001, 0xb3420030247002b3, 0x20001a3300007306, 0xd2327007934300, 0xf304005a32700ac, 0x370008d350004e21, 0x5007534500cf3040, 0xba335001034700c, 0xf38000af341004e3, 0x170016353004d320, 0x9360002e35000, 0x2028100873710015, 0x353001434200cf33, 0x7007233400db3240, 0x4b32800da345001, 0xb2430013342006f3, 0x35004831700db352, 0x8631000a924500, 0xca37100a834100aa, 0x2010053370007334, 0x300a634100cc3100, 0x42224004333800d, 0x5334000a347004b3, 0x80001d326006f343], fw [0x1b2180, 0x301005a22600a, 0xa320001832500562, 0x2600d7301009d248]]
set_option maxRecDepth 1000000 in
def PTl6 : List ℕ := [fw [0x1b363001437000, 0x22301000d3700029, 0x347001b337002332, 0x7002727000292290, 0x283700023341002, 0x8382002433600253, 0x70001b3460029353, 0x28240001422600, 0x1432800253400029, 0x2900018332002333, 0x50029254001b3530, 0x63460006201002, 0x3363000330600292, 0x81000a3310029390, 0x6354002934800, 0x2637100243800029, 0x3010029248002734, 0x20024301001b3800, 0xd360000d371002, 0x8360001b30100063, 0x7000272800006381, 0x29252002334300, 0x2738000273370025, 0x2500029380002929, 0x1002834100292730, 0x143460014201001, 0x1305001b370000d3, 0x6100283500029350], fw [0x25381002232500, 0x293490028280001b, 0x3610025341002525, 0x1002924600143360, 0x1b3480029352002, 0x9236002735000243, 0x4200282150025325, 0x6301000d32800, 0x2831800293610014, 0x337001b352000d32, 0x7002831600293260, 0xd2470024325002, 0x2335002734100223, 0x6300113320014353, 0x26307000638000, 0x2534200223370006, 0x2730029391002932, 0x8002334200263050, 0x292710029351002, 0x4381002926100223, 0x4600143800024341, 0x1b381001430100, 0x1424700253800029, 0x2800029228002533, 0x7000d20100253010, 0x293360023325000, 0x6327002937300283, 0x4300273170029338], fw [0x27318002826000, 0x2834000292270028, 0x2500029253001428, 0x3002926000233400, 0x27316001b226000, 0x63610011331000d3, 0x36000d3730029346, 0x29201002630600, 0x1436000292380024, 0x3350029250002935, 0x4002725000253610, 0x1b2010024343001, 0x4348001b35400063, 0x2800033050029370, 0xd353002834200, 0x2938100293930027, 0x240001b360002734, 0x3001436100292510, 0x29270001b371002, 0x82700022348000d3, 0x8000292930028337, 0xd301002736000, 0x2924900273820011, 0x2040011306000634, 0x7001833100293600, 0x272600014381002, 0x9371001432700233, 0x7100033320026326], fw [0x23, 0x3010014354002533, 0x5002922600243400, 0x293290025343002, 0x4328000636000063, 0x7100273700029327, 0x29247001437100, 0x223450022201000a, 0x3060025360002734, 0x1833000233700, 0x25371000d381002, 0x8380002538200272, 0x150028317000a305]]
def PT (s b : ℕ) : ℕ :=
  match s with
  | 1 => PTl1.getD b 0
  | 2 => PTl2.getD b 0
  | 3 => PTl3.getD b 0
  | 4 => PTl4.getD b 0
  | 5 => PTl5.getD b 0
  | 6 => PTl6.getD b 0
  | _ => 0
def Z (s : ℕ) := bar 156 (SgenR 156 7 rootsT PT) NN (idxGen NB HB HT) id poolT s
theorem z_0 : span (Z 0) 0 0 = true := rfl
set_option maxRecDepth 1000000 in
theorem h_1_0_12 : span (Z 1) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_1_12_12 : span (Z 1) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_1_24_12 : span (Z 1) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_1_36_12 : span (Z 1) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_1_48_12 : span (Z 1) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_1_60_8 : span (Z 1) 8 60 = true := by decide +kernel
theorem j_1_0_24 : span (Z 1) 24 0 = true := @span_join (Z 1) 12 0 12 h_1_0_12 h_1_12_12
theorem j_1_24_24 : span (Z 1) 24 24 = true := @span_join (Z 1) 12 24 12 h_1_24_12 h_1_36_12
theorem j_1_48_20 : span (Z 1) 20 48 = true := @span_join (Z 1) 12 48 8 h_1_48_12 h_1_60_8
theorem j_1_0_48 : span (Z 1) 48 0 = true := @span_join (Z 1) 24 0 24 j_1_0_24 j_1_24_24
theorem j_1_0_68 : span (Z 1) 68 0 = true := @span_join (Z 1) 48 0 20 j_1_0_48 j_1_48_20
theorem z_1 : span (Z 1) 68 0 = true := j_1_0_68
set_option maxRecDepth 1000000 in
theorem h_2_0_12 : span (Z 2) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_12_12 : span (Z 2) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_24_12 : span (Z 2) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_36_12 : span (Z 2) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_48_12 : span (Z 2) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_60_12 : span (Z 2) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_72_12 : span (Z 2) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_84_12 : span (Z 2) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_96_12 : span (Z 2) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_108_12 : span (Z 2) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_120_12 : span (Z 2) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_132_12 : span (Z 2) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_144_12 : span (Z 2) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_156_12 : span (Z 2) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_168_12 : span (Z 2) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_180_12 : span (Z 2) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_192_12 : span (Z 2) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_204_12 : span (Z 2) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_216_12 : span (Z 2) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_228_12 : span (Z 2) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_240_12 : span (Z 2) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_252_12 : span (Z 2) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_264_12 : span (Z 2) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_276_12 : span (Z 2) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_288_12 : span (Z 2) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_300_12 : span (Z 2) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_312_12 : span (Z 2) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_324_12 : span (Z 2) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_336_12 : span (Z 2) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_348_12 : span (Z 2) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_360_12 : span (Z 2) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_372_12 : span (Z 2) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_384_12 : span (Z 2) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_396_12 : span (Z 2) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_408_12 : span (Z 2) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_420_12 : span (Z 2) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_432_12 : span (Z 2) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_444_12 : span (Z 2) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_456_12 : span (Z 2) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_2_468_1 : span (Z 2) 1 468 = true := by decide +kernel
theorem j_2_0_24 : span (Z 2) 24 0 = true := @span_join (Z 2) 12 0 12 h_2_0_12 h_2_12_12
theorem j_2_24_24 : span (Z 2) 24 24 = true := @span_join (Z 2) 12 24 12 h_2_24_12 h_2_36_12
theorem j_2_48_24 : span (Z 2) 24 48 = true := @span_join (Z 2) 12 48 12 h_2_48_12 h_2_60_12
theorem j_2_72_24 : span (Z 2) 24 72 = true := @span_join (Z 2) 12 72 12 h_2_72_12 h_2_84_12
theorem j_2_96_24 : span (Z 2) 24 96 = true := @span_join (Z 2) 12 96 12 h_2_96_12 h_2_108_12
theorem j_2_120_24 : span (Z 2) 24 120 = true := @span_join (Z 2) 12 120 12 h_2_120_12 h_2_132_12
theorem j_2_144_24 : span (Z 2) 24 144 = true := @span_join (Z 2) 12 144 12 h_2_144_12 h_2_156_12
theorem j_2_168_24 : span (Z 2) 24 168 = true := @span_join (Z 2) 12 168 12 h_2_168_12 h_2_180_12
theorem j_2_192_24 : span (Z 2) 24 192 = true := @span_join (Z 2) 12 192 12 h_2_192_12 h_2_204_12
theorem j_2_216_24 : span (Z 2) 24 216 = true := @span_join (Z 2) 12 216 12 h_2_216_12 h_2_228_12
theorem j_2_240_24 : span (Z 2) 24 240 = true := @span_join (Z 2) 12 240 12 h_2_240_12 h_2_252_12
theorem j_2_264_24 : span (Z 2) 24 264 = true := @span_join (Z 2) 12 264 12 h_2_264_12 h_2_276_12
theorem j_2_288_24 : span (Z 2) 24 288 = true := @span_join (Z 2) 12 288 12 h_2_288_12 h_2_300_12
theorem j_2_312_24 : span (Z 2) 24 312 = true := @span_join (Z 2) 12 312 12 h_2_312_12 h_2_324_12
theorem j_2_336_24 : span (Z 2) 24 336 = true := @span_join (Z 2) 12 336 12 h_2_336_12 h_2_348_12
theorem j_2_360_24 : span (Z 2) 24 360 = true := @span_join (Z 2) 12 360 12 h_2_360_12 h_2_372_12
theorem j_2_384_24 : span (Z 2) 24 384 = true := @span_join (Z 2) 12 384 12 h_2_384_12 h_2_396_12
theorem j_2_408_24 : span (Z 2) 24 408 = true := @span_join (Z 2) 12 408 12 h_2_408_12 h_2_420_12
theorem j_2_432_24 : span (Z 2) 24 432 = true := @span_join (Z 2) 12 432 12 h_2_432_12 h_2_444_12
theorem j_2_456_13 : span (Z 2) 13 456 = true := @span_join (Z 2) 12 456 1 h_2_456_12 h_2_468_1
theorem j_2_0_48 : span (Z 2) 48 0 = true := @span_join (Z 2) 24 0 24 j_2_0_24 j_2_24_24
theorem j_2_48_48 : span (Z 2) 48 48 = true := @span_join (Z 2) 24 48 24 j_2_48_24 j_2_72_24
theorem j_2_96_48 : span (Z 2) 48 96 = true := @span_join (Z 2) 24 96 24 j_2_96_24 j_2_120_24
theorem j_2_144_48 : span (Z 2) 48 144 = true := @span_join (Z 2) 24 144 24 j_2_144_24 j_2_168_24
theorem j_2_192_48 : span (Z 2) 48 192 = true := @span_join (Z 2) 24 192 24 j_2_192_24 j_2_216_24
theorem j_2_240_48 : span (Z 2) 48 240 = true := @span_join (Z 2) 24 240 24 j_2_240_24 j_2_264_24
theorem j_2_288_48 : span (Z 2) 48 288 = true := @span_join (Z 2) 24 288 24 j_2_288_24 j_2_312_24
theorem j_2_336_48 : span (Z 2) 48 336 = true := @span_join (Z 2) 24 336 24 j_2_336_24 j_2_360_24
theorem j_2_384_48 : span (Z 2) 48 384 = true := @span_join (Z 2) 24 384 24 j_2_384_24 j_2_408_24
theorem j_2_432_37 : span (Z 2) 37 432 = true := @span_join (Z 2) 24 432 13 j_2_432_24 j_2_456_13
theorem j_2_0_96 : span (Z 2) 96 0 = true := @span_join (Z 2) 48 0 48 j_2_0_48 j_2_48_48
theorem j_2_96_96 : span (Z 2) 96 96 = true := @span_join (Z 2) 48 96 48 j_2_96_48 j_2_144_48
theorem j_2_192_96 : span (Z 2) 96 192 = true := @span_join (Z 2) 48 192 48 j_2_192_48 j_2_240_48
theorem j_2_288_96 : span (Z 2) 96 288 = true := @span_join (Z 2) 48 288 48 j_2_288_48 j_2_336_48
theorem j_2_384_85 : span (Z 2) 85 384 = true := @span_join (Z 2) 48 384 37 j_2_384_48 j_2_432_37
theorem j_2_0_192 : span (Z 2) 192 0 = true := @span_join (Z 2) 96 0 96 j_2_0_96 j_2_96_96
theorem j_2_192_192 : span (Z 2) 192 192 = true := @span_join (Z 2) 96 192 96 j_2_192_96 j_2_288_96
theorem j_2_0_384 : span (Z 2) 384 0 = true := @span_join (Z 2) 192 0 192 j_2_0_192 j_2_192_192
theorem j_2_0_469 : span (Z 2) 469 0 = true := @span_join (Z 2) 384 0 85 j_2_0_384 j_2_384_85
theorem z_2 : span (Z 2) 469 0 = true := j_2_0_469
set_option maxRecDepth 1000000 in
theorem h_3_0_12 : span (Z 3) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_12_12 : span (Z 3) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_24_12 : span (Z 3) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_36_12 : span (Z 3) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_48_12 : span (Z 3) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_60_12 : span (Z 3) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_72_12 : span (Z 3) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_84_12 : span (Z 3) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_96_12 : span (Z 3) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_108_12 : span (Z 3) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_120_12 : span (Z 3) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_132_12 : span (Z 3) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_144_12 : span (Z 3) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_156_12 : span (Z 3) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_168_12 : span (Z 3) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_180_12 : span (Z 3) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_192_12 : span (Z 3) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_204_12 : span (Z 3) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_216_12 : span (Z 3) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_228_12 : span (Z 3) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_240_12 : span (Z 3) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_252_12 : span (Z 3) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_264_12 : span (Z 3) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_276_12 : span (Z 3) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_288_12 : span (Z 3) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_300_12 : span (Z 3) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_312_12 : span (Z 3) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_324_12 : span (Z 3) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_336_12 : span (Z 3) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_348_12 : span (Z 3) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_360_12 : span (Z 3) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_372_12 : span (Z 3) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_384_12 : span (Z 3) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_396_12 : span (Z 3) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_408_12 : span (Z 3) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_420_12 : span (Z 3) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_432_12 : span (Z 3) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_444_12 : span (Z 3) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_456_12 : span (Z 3) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_468_12 : span (Z 3) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_480_12 : span (Z 3) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_492_12 : span (Z 3) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_504_12 : span (Z 3) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_516_12 : span (Z 3) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_528_12 : span (Z 3) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_540_12 : span (Z 3) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_552_12 : span (Z 3) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_564_12 : span (Z 3) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_576_12 : span (Z 3) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_588_12 : span (Z 3) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_600_12 : span (Z 3) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_612_12 : span (Z 3) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_624_12 : span (Z 3) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_636_12 : span (Z 3) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_648_12 : span (Z 3) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_660_12 : span (Z 3) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_672_12 : span (Z 3) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_684_12 : span (Z 3) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_696_12 : span (Z 3) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_708_12 : span (Z 3) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_720_12 : span (Z 3) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_732_12 : span (Z 3) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_744_12 : span (Z 3) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_756_12 : span (Z 3) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_768_12 : span (Z 3) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_780_12 : span (Z 3) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_792_12 : span (Z 3) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_804_12 : span (Z 3) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_816_12 : span (Z 3) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_828_12 : span (Z 3) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_840_12 : span (Z 3) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_852_12 : span (Z 3) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_864_12 : span (Z 3) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_876_12 : span (Z 3) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_888_12 : span (Z 3) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_900_12 : span (Z 3) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_912_12 : span (Z 3) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_924_12 : span (Z 3) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_936_12 : span (Z 3) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_948_12 : span (Z 3) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_960_12 : span (Z 3) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_972_12 : span (Z 3) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_984_12 : span (Z 3) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_996_12 : span (Z 3) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1008_12 : span (Z 3) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1020_12 : span (Z 3) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1032_12 : span (Z 3) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1044_12 : span (Z 3) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1056_12 : span (Z 3) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1068_12 : span (Z 3) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1080_12 : span (Z 3) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1092_12 : span (Z 3) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1104_12 : span (Z 3) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1116_12 : span (Z 3) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1128_12 : span (Z 3) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1140_12 : span (Z 3) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1152_12 : span (Z 3) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1164_12 : span (Z 3) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1176_12 : span (Z 3) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1188_12 : span (Z 3) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1200_12 : span (Z 3) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1212_12 : span (Z 3) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1224_12 : span (Z 3) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1236_12 : span (Z 3) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1248_12 : span (Z 3) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1260_12 : span (Z 3) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1272_12 : span (Z 3) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1284_12 : span (Z 3) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1296_12 : span (Z 3) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1308_12 : span (Z 3) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1320_12 : span (Z 3) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1332_12 : span (Z 3) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_3_1344_3 : span (Z 3) 3 1344 = true := by decide +kernel
theorem j_3_0_24 : span (Z 3) 24 0 = true := @span_join (Z 3) 12 0 12 h_3_0_12 h_3_12_12
theorem j_3_24_24 : span (Z 3) 24 24 = true := @span_join (Z 3) 12 24 12 h_3_24_12 h_3_36_12
theorem j_3_48_24 : span (Z 3) 24 48 = true := @span_join (Z 3) 12 48 12 h_3_48_12 h_3_60_12
theorem j_3_72_24 : span (Z 3) 24 72 = true := @span_join (Z 3) 12 72 12 h_3_72_12 h_3_84_12
theorem j_3_96_24 : span (Z 3) 24 96 = true := @span_join (Z 3) 12 96 12 h_3_96_12 h_3_108_12
theorem j_3_120_24 : span (Z 3) 24 120 = true := @span_join (Z 3) 12 120 12 h_3_120_12 h_3_132_12
theorem j_3_144_24 : span (Z 3) 24 144 = true := @span_join (Z 3) 12 144 12 h_3_144_12 h_3_156_12
theorem j_3_168_24 : span (Z 3) 24 168 = true := @span_join (Z 3) 12 168 12 h_3_168_12 h_3_180_12
theorem j_3_192_24 : span (Z 3) 24 192 = true := @span_join (Z 3) 12 192 12 h_3_192_12 h_3_204_12
theorem j_3_216_24 : span (Z 3) 24 216 = true := @span_join (Z 3) 12 216 12 h_3_216_12 h_3_228_12
theorem j_3_240_24 : span (Z 3) 24 240 = true := @span_join (Z 3) 12 240 12 h_3_240_12 h_3_252_12
theorem j_3_264_24 : span (Z 3) 24 264 = true := @span_join (Z 3) 12 264 12 h_3_264_12 h_3_276_12
theorem j_3_288_24 : span (Z 3) 24 288 = true := @span_join (Z 3) 12 288 12 h_3_288_12 h_3_300_12
theorem j_3_312_24 : span (Z 3) 24 312 = true := @span_join (Z 3) 12 312 12 h_3_312_12 h_3_324_12
theorem j_3_336_24 : span (Z 3) 24 336 = true := @span_join (Z 3) 12 336 12 h_3_336_12 h_3_348_12
theorem j_3_360_24 : span (Z 3) 24 360 = true := @span_join (Z 3) 12 360 12 h_3_360_12 h_3_372_12
theorem j_3_384_24 : span (Z 3) 24 384 = true := @span_join (Z 3) 12 384 12 h_3_384_12 h_3_396_12
theorem j_3_408_24 : span (Z 3) 24 408 = true := @span_join (Z 3) 12 408 12 h_3_408_12 h_3_420_12
theorem j_3_432_24 : span (Z 3) 24 432 = true := @span_join (Z 3) 12 432 12 h_3_432_12 h_3_444_12
theorem j_3_456_24 : span (Z 3) 24 456 = true := @span_join (Z 3) 12 456 12 h_3_456_12 h_3_468_12
theorem j_3_480_24 : span (Z 3) 24 480 = true := @span_join (Z 3) 12 480 12 h_3_480_12 h_3_492_12
theorem j_3_504_24 : span (Z 3) 24 504 = true := @span_join (Z 3) 12 504 12 h_3_504_12 h_3_516_12
theorem j_3_528_24 : span (Z 3) 24 528 = true := @span_join (Z 3) 12 528 12 h_3_528_12 h_3_540_12
theorem j_3_552_24 : span (Z 3) 24 552 = true := @span_join (Z 3) 12 552 12 h_3_552_12 h_3_564_12
theorem j_3_576_24 : span (Z 3) 24 576 = true := @span_join (Z 3) 12 576 12 h_3_576_12 h_3_588_12
theorem j_3_600_24 : span (Z 3) 24 600 = true := @span_join (Z 3) 12 600 12 h_3_600_12 h_3_612_12
theorem j_3_624_24 : span (Z 3) 24 624 = true := @span_join (Z 3) 12 624 12 h_3_624_12 h_3_636_12
theorem j_3_648_24 : span (Z 3) 24 648 = true := @span_join (Z 3) 12 648 12 h_3_648_12 h_3_660_12
theorem j_3_672_24 : span (Z 3) 24 672 = true := @span_join (Z 3) 12 672 12 h_3_672_12 h_3_684_12
theorem j_3_696_24 : span (Z 3) 24 696 = true := @span_join (Z 3) 12 696 12 h_3_696_12 h_3_708_12
theorem j_3_720_24 : span (Z 3) 24 720 = true := @span_join (Z 3) 12 720 12 h_3_720_12 h_3_732_12
theorem j_3_744_24 : span (Z 3) 24 744 = true := @span_join (Z 3) 12 744 12 h_3_744_12 h_3_756_12
theorem j_3_768_24 : span (Z 3) 24 768 = true := @span_join (Z 3) 12 768 12 h_3_768_12 h_3_780_12
theorem j_3_792_24 : span (Z 3) 24 792 = true := @span_join (Z 3) 12 792 12 h_3_792_12 h_3_804_12
theorem j_3_816_24 : span (Z 3) 24 816 = true := @span_join (Z 3) 12 816 12 h_3_816_12 h_3_828_12
theorem j_3_840_24 : span (Z 3) 24 840 = true := @span_join (Z 3) 12 840 12 h_3_840_12 h_3_852_12
theorem j_3_864_24 : span (Z 3) 24 864 = true := @span_join (Z 3) 12 864 12 h_3_864_12 h_3_876_12
theorem j_3_888_24 : span (Z 3) 24 888 = true := @span_join (Z 3) 12 888 12 h_3_888_12 h_3_900_12
theorem j_3_912_24 : span (Z 3) 24 912 = true := @span_join (Z 3) 12 912 12 h_3_912_12 h_3_924_12
theorem j_3_936_24 : span (Z 3) 24 936 = true := @span_join (Z 3) 12 936 12 h_3_936_12 h_3_948_12
theorem j_3_960_24 : span (Z 3) 24 960 = true := @span_join (Z 3) 12 960 12 h_3_960_12 h_3_972_12
theorem j_3_984_24 : span (Z 3) 24 984 = true := @span_join (Z 3) 12 984 12 h_3_984_12 h_3_996_12
theorem j_3_1008_24 : span (Z 3) 24 1008 = true := @span_join (Z 3) 12 1008 12 h_3_1008_12 h_3_1020_12
theorem j_3_1032_24 : span (Z 3) 24 1032 = true := @span_join (Z 3) 12 1032 12 h_3_1032_12 h_3_1044_12
theorem j_3_1056_24 : span (Z 3) 24 1056 = true := @span_join (Z 3) 12 1056 12 h_3_1056_12 h_3_1068_12
theorem j_3_1080_24 : span (Z 3) 24 1080 = true := @span_join (Z 3) 12 1080 12 h_3_1080_12 h_3_1092_12
theorem j_3_1104_24 : span (Z 3) 24 1104 = true := @span_join (Z 3) 12 1104 12 h_3_1104_12 h_3_1116_12
theorem j_3_1128_24 : span (Z 3) 24 1128 = true := @span_join (Z 3) 12 1128 12 h_3_1128_12 h_3_1140_12
theorem j_3_1152_24 : span (Z 3) 24 1152 = true := @span_join (Z 3) 12 1152 12 h_3_1152_12 h_3_1164_12
theorem j_3_1176_24 : span (Z 3) 24 1176 = true := @span_join (Z 3) 12 1176 12 h_3_1176_12 h_3_1188_12
theorem j_3_1200_24 : span (Z 3) 24 1200 = true := @span_join (Z 3) 12 1200 12 h_3_1200_12 h_3_1212_12
theorem j_3_1224_24 : span (Z 3) 24 1224 = true := @span_join (Z 3) 12 1224 12 h_3_1224_12 h_3_1236_12
theorem j_3_1248_24 : span (Z 3) 24 1248 = true := @span_join (Z 3) 12 1248 12 h_3_1248_12 h_3_1260_12
theorem j_3_1272_24 : span (Z 3) 24 1272 = true := @span_join (Z 3) 12 1272 12 h_3_1272_12 h_3_1284_12
theorem j_3_1296_24 : span (Z 3) 24 1296 = true := @span_join (Z 3) 12 1296 12 h_3_1296_12 h_3_1308_12
theorem j_3_1320_24 : span (Z 3) 24 1320 = true := @span_join (Z 3) 12 1320 12 h_3_1320_12 h_3_1332_12
theorem j_3_0_48 : span (Z 3) 48 0 = true := @span_join (Z 3) 24 0 24 j_3_0_24 j_3_24_24
theorem j_3_48_48 : span (Z 3) 48 48 = true := @span_join (Z 3) 24 48 24 j_3_48_24 j_3_72_24
theorem j_3_96_48 : span (Z 3) 48 96 = true := @span_join (Z 3) 24 96 24 j_3_96_24 j_3_120_24
theorem j_3_144_48 : span (Z 3) 48 144 = true := @span_join (Z 3) 24 144 24 j_3_144_24 j_3_168_24
theorem j_3_192_48 : span (Z 3) 48 192 = true := @span_join (Z 3) 24 192 24 j_3_192_24 j_3_216_24
theorem j_3_240_48 : span (Z 3) 48 240 = true := @span_join (Z 3) 24 240 24 j_3_240_24 j_3_264_24
theorem j_3_288_48 : span (Z 3) 48 288 = true := @span_join (Z 3) 24 288 24 j_3_288_24 j_3_312_24
theorem j_3_336_48 : span (Z 3) 48 336 = true := @span_join (Z 3) 24 336 24 j_3_336_24 j_3_360_24
theorem j_3_384_48 : span (Z 3) 48 384 = true := @span_join (Z 3) 24 384 24 j_3_384_24 j_3_408_24
theorem j_3_432_48 : span (Z 3) 48 432 = true := @span_join (Z 3) 24 432 24 j_3_432_24 j_3_456_24
theorem j_3_480_48 : span (Z 3) 48 480 = true := @span_join (Z 3) 24 480 24 j_3_480_24 j_3_504_24
theorem j_3_528_48 : span (Z 3) 48 528 = true := @span_join (Z 3) 24 528 24 j_3_528_24 j_3_552_24
theorem j_3_576_48 : span (Z 3) 48 576 = true := @span_join (Z 3) 24 576 24 j_3_576_24 j_3_600_24
theorem j_3_624_48 : span (Z 3) 48 624 = true := @span_join (Z 3) 24 624 24 j_3_624_24 j_3_648_24
theorem j_3_672_48 : span (Z 3) 48 672 = true := @span_join (Z 3) 24 672 24 j_3_672_24 j_3_696_24
theorem j_3_720_48 : span (Z 3) 48 720 = true := @span_join (Z 3) 24 720 24 j_3_720_24 j_3_744_24
theorem j_3_768_48 : span (Z 3) 48 768 = true := @span_join (Z 3) 24 768 24 j_3_768_24 j_3_792_24
theorem j_3_816_48 : span (Z 3) 48 816 = true := @span_join (Z 3) 24 816 24 j_3_816_24 j_3_840_24
theorem j_3_864_48 : span (Z 3) 48 864 = true := @span_join (Z 3) 24 864 24 j_3_864_24 j_3_888_24
theorem j_3_912_48 : span (Z 3) 48 912 = true := @span_join (Z 3) 24 912 24 j_3_912_24 j_3_936_24
theorem j_3_960_48 : span (Z 3) 48 960 = true := @span_join (Z 3) 24 960 24 j_3_960_24 j_3_984_24
theorem j_3_1008_48 : span (Z 3) 48 1008 = true := @span_join (Z 3) 24 1008 24 j_3_1008_24 j_3_1032_24
theorem j_3_1056_48 : span (Z 3) 48 1056 = true := @span_join (Z 3) 24 1056 24 j_3_1056_24 j_3_1080_24
theorem j_3_1104_48 : span (Z 3) 48 1104 = true := @span_join (Z 3) 24 1104 24 j_3_1104_24 j_3_1128_24
theorem j_3_1152_48 : span (Z 3) 48 1152 = true := @span_join (Z 3) 24 1152 24 j_3_1152_24 j_3_1176_24
theorem j_3_1200_48 : span (Z 3) 48 1200 = true := @span_join (Z 3) 24 1200 24 j_3_1200_24 j_3_1224_24
theorem j_3_1248_48 : span (Z 3) 48 1248 = true := @span_join (Z 3) 24 1248 24 j_3_1248_24 j_3_1272_24
theorem j_3_1296_48 : span (Z 3) 48 1296 = true := @span_join (Z 3) 24 1296 24 j_3_1296_24 j_3_1320_24
theorem j_3_0_96 : span (Z 3) 96 0 = true := @span_join (Z 3) 48 0 48 j_3_0_48 j_3_48_48
theorem j_3_96_96 : span (Z 3) 96 96 = true := @span_join (Z 3) 48 96 48 j_3_96_48 j_3_144_48
theorem j_3_192_96 : span (Z 3) 96 192 = true := @span_join (Z 3) 48 192 48 j_3_192_48 j_3_240_48
theorem j_3_288_96 : span (Z 3) 96 288 = true := @span_join (Z 3) 48 288 48 j_3_288_48 j_3_336_48
theorem j_3_384_96 : span (Z 3) 96 384 = true := @span_join (Z 3) 48 384 48 j_3_384_48 j_3_432_48
theorem j_3_480_96 : span (Z 3) 96 480 = true := @span_join (Z 3) 48 480 48 j_3_480_48 j_3_528_48
theorem j_3_576_96 : span (Z 3) 96 576 = true := @span_join (Z 3) 48 576 48 j_3_576_48 j_3_624_48
theorem j_3_672_96 : span (Z 3) 96 672 = true := @span_join (Z 3) 48 672 48 j_3_672_48 j_3_720_48
theorem j_3_768_96 : span (Z 3) 96 768 = true := @span_join (Z 3) 48 768 48 j_3_768_48 j_3_816_48
theorem j_3_864_96 : span (Z 3) 96 864 = true := @span_join (Z 3) 48 864 48 j_3_864_48 j_3_912_48
theorem j_3_960_96 : span (Z 3) 96 960 = true := @span_join (Z 3) 48 960 48 j_3_960_48 j_3_1008_48
theorem j_3_1056_96 : span (Z 3) 96 1056 = true := @span_join (Z 3) 48 1056 48 j_3_1056_48 j_3_1104_48
theorem j_3_1152_96 : span (Z 3) 96 1152 = true := @span_join (Z 3) 48 1152 48 j_3_1152_48 j_3_1200_48
theorem j_3_1248_96 : span (Z 3) 96 1248 = true := @span_join (Z 3) 48 1248 48 j_3_1248_48 j_3_1296_48
theorem j_3_0_192 : span (Z 3) 192 0 = true := @span_join (Z 3) 96 0 96 j_3_0_96 j_3_96_96
theorem j_3_192_192 : span (Z 3) 192 192 = true := @span_join (Z 3) 96 192 96 j_3_192_96 j_3_288_96
theorem j_3_384_192 : span (Z 3) 192 384 = true := @span_join (Z 3) 96 384 96 j_3_384_96 j_3_480_96
theorem j_3_576_192 : span (Z 3) 192 576 = true := @span_join (Z 3) 96 576 96 j_3_576_96 j_3_672_96
theorem j_3_768_192 : span (Z 3) 192 768 = true := @span_join (Z 3) 96 768 96 j_3_768_96 j_3_864_96
theorem j_3_960_192 : span (Z 3) 192 960 = true := @span_join (Z 3) 96 960 96 j_3_960_96 j_3_1056_96
theorem j_3_1152_192 : span (Z 3) 192 1152 = true := @span_join (Z 3) 96 1152 96 j_3_1152_96 j_3_1248_96
theorem j_3_0_384 : span (Z 3) 384 0 = true := @span_join (Z 3) 192 0 192 j_3_0_192 j_3_192_192
theorem j_3_384_384 : span (Z 3) 384 384 = true := @span_join (Z 3) 192 384 192 j_3_384_192 j_3_576_192
theorem j_3_768_384 : span (Z 3) 384 768 = true := @span_join (Z 3) 192 768 192 j_3_768_192 j_3_960_192
theorem j_3_1152_195 : span (Z 3) 195 1152 = true := @span_join (Z 3) 192 1152 3 j_3_1152_192 h_3_1344_3
theorem j_3_0_768 : span (Z 3) 768 0 = true := @span_join (Z 3) 384 0 384 j_3_0_384 j_3_384_384
theorem j_3_768_579 : span (Z 3) 579 768 = true := @span_join (Z 3) 384 768 195 j_3_768_384 j_3_1152_195
theorem j_3_0_1347 : span (Z 3) 1347 0 = true := @span_join (Z 3) 768 0 579 j_3_0_768 j_3_768_579
theorem z_3 : span (Z 3) 1347 0 = true := j_3_0_1347
set_option maxRecDepth 1000000 in
theorem h_4_0_12 : span (Z 4) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_12_12 : span (Z 4) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_24_12 : span (Z 4) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_36_12 : span (Z 4) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_48_12 : span (Z 4) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_60_12 : span (Z 4) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_72_12 : span (Z 4) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_84_12 : span (Z 4) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_96_12 : span (Z 4) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_108_12 : span (Z 4) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_120_12 : span (Z 4) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_132_12 : span (Z 4) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_144_12 : span (Z 4) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_156_12 : span (Z 4) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_168_12 : span (Z 4) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_180_12 : span (Z 4) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_192_12 : span (Z 4) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_204_12 : span (Z 4) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_216_12 : span (Z 4) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_228_12 : span (Z 4) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_240_12 : span (Z 4) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_252_12 : span (Z 4) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_264_12 : span (Z 4) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_276_12 : span (Z 4) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_288_12 : span (Z 4) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_300_12 : span (Z 4) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_312_12 : span (Z 4) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_324_12 : span (Z 4) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_336_12 : span (Z 4) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_348_12 : span (Z 4) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_360_12 : span (Z 4) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_372_12 : span (Z 4) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_384_12 : span (Z 4) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_396_12 : span (Z 4) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_408_12 : span (Z 4) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_420_12 : span (Z 4) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_432_12 : span (Z 4) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_444_12 : span (Z 4) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_456_12 : span (Z 4) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_468_12 : span (Z 4) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_480_12 : span (Z 4) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_492_12 : span (Z 4) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_504_12 : span (Z 4) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_516_12 : span (Z 4) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_528_12 : span (Z 4) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_540_12 : span (Z 4) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_552_12 : span (Z 4) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_564_12 : span (Z 4) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_576_12 : span (Z 4) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_588_12 : span (Z 4) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_600_12 : span (Z 4) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_612_12 : span (Z 4) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_624_12 : span (Z 4) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_636_12 : span (Z 4) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_648_12 : span (Z 4) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_660_12 : span (Z 4) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_672_12 : span (Z 4) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_684_12 : span (Z 4) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_696_12 : span (Z 4) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_708_12 : span (Z 4) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_720_12 : span (Z 4) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_732_12 : span (Z 4) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_744_12 : span (Z 4) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_756_12 : span (Z 4) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_768_12 : span (Z 4) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_780_12 : span (Z 4) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_792_12 : span (Z 4) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_804_12 : span (Z 4) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_816_12 : span (Z 4) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_828_12 : span (Z 4) 12 828 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_840_12 : span (Z 4) 12 840 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_852_12 : span (Z 4) 12 852 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_864_12 : span (Z 4) 12 864 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_876_12 : span (Z 4) 12 876 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_888_12 : span (Z 4) 12 888 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_900_12 : span (Z 4) 12 900 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_912_12 : span (Z 4) 12 912 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_924_12 : span (Z 4) 12 924 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_936_12 : span (Z 4) 12 936 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_948_12 : span (Z 4) 12 948 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_960_12 : span (Z 4) 12 960 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_972_12 : span (Z 4) 12 972 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_984_12 : span (Z 4) 12 984 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_996_12 : span (Z 4) 12 996 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1008_12 : span (Z 4) 12 1008 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1020_12 : span (Z 4) 12 1020 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1032_12 : span (Z 4) 12 1032 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1044_12 : span (Z 4) 12 1044 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1056_12 : span (Z 4) 12 1056 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1068_12 : span (Z 4) 12 1068 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1080_12 : span (Z 4) 12 1080 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1092_12 : span (Z 4) 12 1092 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1104_12 : span (Z 4) 12 1104 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1116_12 : span (Z 4) 12 1116 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1128_12 : span (Z 4) 12 1128 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1140_12 : span (Z 4) 12 1140 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1152_12 : span (Z 4) 12 1152 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1164_12 : span (Z 4) 12 1164 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1176_12 : span (Z 4) 12 1176 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1188_12 : span (Z 4) 12 1188 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1200_12 : span (Z 4) 12 1200 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1212_12 : span (Z 4) 12 1212 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1224_12 : span (Z 4) 12 1224 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1236_12 : span (Z 4) 12 1236 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1248_12 : span (Z 4) 12 1248 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1260_12 : span (Z 4) 12 1260 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1272_12 : span (Z 4) 12 1272 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1284_12 : span (Z 4) 12 1284 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1296_12 : span (Z 4) 12 1296 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1308_12 : span (Z 4) 12 1308 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1320_12 : span (Z 4) 12 1320 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1332_12 : span (Z 4) 12 1332 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1344_12 : span (Z 4) 12 1344 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1356_12 : span (Z 4) 12 1356 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1368_12 : span (Z 4) 12 1368 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1380_12 : span (Z 4) 12 1380 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1392_12 : span (Z 4) 12 1392 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1404_12 : span (Z 4) 12 1404 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1416_12 : span (Z 4) 12 1416 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1428_12 : span (Z 4) 12 1428 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1440_12 : span (Z 4) 12 1440 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1452_12 : span (Z 4) 12 1452 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1464_12 : span (Z 4) 12 1464 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1476_12 : span (Z 4) 12 1476 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1488_12 : span (Z 4) 12 1488 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1500_12 : span (Z 4) 12 1500 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1512_12 : span (Z 4) 12 1512 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1524_12 : span (Z 4) 12 1524 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1536_12 : span (Z 4) 12 1536 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1548_12 : span (Z 4) 12 1548 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_4_1560_5 : span (Z 4) 5 1560 = true := by decide +kernel
theorem j_4_0_24 : span (Z 4) 24 0 = true := @span_join (Z 4) 12 0 12 h_4_0_12 h_4_12_12
theorem j_4_24_24 : span (Z 4) 24 24 = true := @span_join (Z 4) 12 24 12 h_4_24_12 h_4_36_12
theorem j_4_48_24 : span (Z 4) 24 48 = true := @span_join (Z 4) 12 48 12 h_4_48_12 h_4_60_12
theorem j_4_72_24 : span (Z 4) 24 72 = true := @span_join (Z 4) 12 72 12 h_4_72_12 h_4_84_12
theorem j_4_96_24 : span (Z 4) 24 96 = true := @span_join (Z 4) 12 96 12 h_4_96_12 h_4_108_12
theorem j_4_120_24 : span (Z 4) 24 120 = true := @span_join (Z 4) 12 120 12 h_4_120_12 h_4_132_12
theorem j_4_144_24 : span (Z 4) 24 144 = true := @span_join (Z 4) 12 144 12 h_4_144_12 h_4_156_12
theorem j_4_168_24 : span (Z 4) 24 168 = true := @span_join (Z 4) 12 168 12 h_4_168_12 h_4_180_12
theorem j_4_192_24 : span (Z 4) 24 192 = true := @span_join (Z 4) 12 192 12 h_4_192_12 h_4_204_12
theorem j_4_216_24 : span (Z 4) 24 216 = true := @span_join (Z 4) 12 216 12 h_4_216_12 h_4_228_12
theorem j_4_240_24 : span (Z 4) 24 240 = true := @span_join (Z 4) 12 240 12 h_4_240_12 h_4_252_12
theorem j_4_264_24 : span (Z 4) 24 264 = true := @span_join (Z 4) 12 264 12 h_4_264_12 h_4_276_12
theorem j_4_288_24 : span (Z 4) 24 288 = true := @span_join (Z 4) 12 288 12 h_4_288_12 h_4_300_12
theorem j_4_312_24 : span (Z 4) 24 312 = true := @span_join (Z 4) 12 312 12 h_4_312_12 h_4_324_12
theorem j_4_336_24 : span (Z 4) 24 336 = true := @span_join (Z 4) 12 336 12 h_4_336_12 h_4_348_12
theorem j_4_360_24 : span (Z 4) 24 360 = true := @span_join (Z 4) 12 360 12 h_4_360_12 h_4_372_12
theorem j_4_384_24 : span (Z 4) 24 384 = true := @span_join (Z 4) 12 384 12 h_4_384_12 h_4_396_12
theorem j_4_408_24 : span (Z 4) 24 408 = true := @span_join (Z 4) 12 408 12 h_4_408_12 h_4_420_12
theorem j_4_432_24 : span (Z 4) 24 432 = true := @span_join (Z 4) 12 432 12 h_4_432_12 h_4_444_12
theorem j_4_456_24 : span (Z 4) 24 456 = true := @span_join (Z 4) 12 456 12 h_4_456_12 h_4_468_12
theorem j_4_480_24 : span (Z 4) 24 480 = true := @span_join (Z 4) 12 480 12 h_4_480_12 h_4_492_12
theorem j_4_504_24 : span (Z 4) 24 504 = true := @span_join (Z 4) 12 504 12 h_4_504_12 h_4_516_12
theorem j_4_528_24 : span (Z 4) 24 528 = true := @span_join (Z 4) 12 528 12 h_4_528_12 h_4_540_12
theorem j_4_552_24 : span (Z 4) 24 552 = true := @span_join (Z 4) 12 552 12 h_4_552_12 h_4_564_12
theorem j_4_576_24 : span (Z 4) 24 576 = true := @span_join (Z 4) 12 576 12 h_4_576_12 h_4_588_12
theorem j_4_600_24 : span (Z 4) 24 600 = true := @span_join (Z 4) 12 600 12 h_4_600_12 h_4_612_12
theorem j_4_624_24 : span (Z 4) 24 624 = true := @span_join (Z 4) 12 624 12 h_4_624_12 h_4_636_12
theorem j_4_648_24 : span (Z 4) 24 648 = true := @span_join (Z 4) 12 648 12 h_4_648_12 h_4_660_12
theorem j_4_672_24 : span (Z 4) 24 672 = true := @span_join (Z 4) 12 672 12 h_4_672_12 h_4_684_12
theorem j_4_696_24 : span (Z 4) 24 696 = true := @span_join (Z 4) 12 696 12 h_4_696_12 h_4_708_12
theorem j_4_720_24 : span (Z 4) 24 720 = true := @span_join (Z 4) 12 720 12 h_4_720_12 h_4_732_12
theorem j_4_744_24 : span (Z 4) 24 744 = true := @span_join (Z 4) 12 744 12 h_4_744_12 h_4_756_12
theorem j_4_768_24 : span (Z 4) 24 768 = true := @span_join (Z 4) 12 768 12 h_4_768_12 h_4_780_12
theorem j_4_792_24 : span (Z 4) 24 792 = true := @span_join (Z 4) 12 792 12 h_4_792_12 h_4_804_12
theorem j_4_816_24 : span (Z 4) 24 816 = true := @span_join (Z 4) 12 816 12 h_4_816_12 h_4_828_12
theorem j_4_840_24 : span (Z 4) 24 840 = true := @span_join (Z 4) 12 840 12 h_4_840_12 h_4_852_12
theorem j_4_864_24 : span (Z 4) 24 864 = true := @span_join (Z 4) 12 864 12 h_4_864_12 h_4_876_12
theorem j_4_888_24 : span (Z 4) 24 888 = true := @span_join (Z 4) 12 888 12 h_4_888_12 h_4_900_12
theorem j_4_912_24 : span (Z 4) 24 912 = true := @span_join (Z 4) 12 912 12 h_4_912_12 h_4_924_12
theorem j_4_936_24 : span (Z 4) 24 936 = true := @span_join (Z 4) 12 936 12 h_4_936_12 h_4_948_12
theorem j_4_960_24 : span (Z 4) 24 960 = true := @span_join (Z 4) 12 960 12 h_4_960_12 h_4_972_12
theorem j_4_984_24 : span (Z 4) 24 984 = true := @span_join (Z 4) 12 984 12 h_4_984_12 h_4_996_12
theorem j_4_1008_24 : span (Z 4) 24 1008 = true := @span_join (Z 4) 12 1008 12 h_4_1008_12 h_4_1020_12
theorem j_4_1032_24 : span (Z 4) 24 1032 = true := @span_join (Z 4) 12 1032 12 h_4_1032_12 h_4_1044_12
theorem j_4_1056_24 : span (Z 4) 24 1056 = true := @span_join (Z 4) 12 1056 12 h_4_1056_12 h_4_1068_12
theorem j_4_1080_24 : span (Z 4) 24 1080 = true := @span_join (Z 4) 12 1080 12 h_4_1080_12 h_4_1092_12
theorem j_4_1104_24 : span (Z 4) 24 1104 = true := @span_join (Z 4) 12 1104 12 h_4_1104_12 h_4_1116_12
theorem j_4_1128_24 : span (Z 4) 24 1128 = true := @span_join (Z 4) 12 1128 12 h_4_1128_12 h_4_1140_12
theorem j_4_1152_24 : span (Z 4) 24 1152 = true := @span_join (Z 4) 12 1152 12 h_4_1152_12 h_4_1164_12
theorem j_4_1176_24 : span (Z 4) 24 1176 = true := @span_join (Z 4) 12 1176 12 h_4_1176_12 h_4_1188_12
theorem j_4_1200_24 : span (Z 4) 24 1200 = true := @span_join (Z 4) 12 1200 12 h_4_1200_12 h_4_1212_12
theorem j_4_1224_24 : span (Z 4) 24 1224 = true := @span_join (Z 4) 12 1224 12 h_4_1224_12 h_4_1236_12
theorem j_4_1248_24 : span (Z 4) 24 1248 = true := @span_join (Z 4) 12 1248 12 h_4_1248_12 h_4_1260_12
theorem j_4_1272_24 : span (Z 4) 24 1272 = true := @span_join (Z 4) 12 1272 12 h_4_1272_12 h_4_1284_12
theorem j_4_1296_24 : span (Z 4) 24 1296 = true := @span_join (Z 4) 12 1296 12 h_4_1296_12 h_4_1308_12
theorem j_4_1320_24 : span (Z 4) 24 1320 = true := @span_join (Z 4) 12 1320 12 h_4_1320_12 h_4_1332_12
theorem j_4_1344_24 : span (Z 4) 24 1344 = true := @span_join (Z 4) 12 1344 12 h_4_1344_12 h_4_1356_12
theorem j_4_1368_24 : span (Z 4) 24 1368 = true := @span_join (Z 4) 12 1368 12 h_4_1368_12 h_4_1380_12
theorem j_4_1392_24 : span (Z 4) 24 1392 = true := @span_join (Z 4) 12 1392 12 h_4_1392_12 h_4_1404_12
theorem j_4_1416_24 : span (Z 4) 24 1416 = true := @span_join (Z 4) 12 1416 12 h_4_1416_12 h_4_1428_12
theorem j_4_1440_24 : span (Z 4) 24 1440 = true := @span_join (Z 4) 12 1440 12 h_4_1440_12 h_4_1452_12
theorem j_4_1464_24 : span (Z 4) 24 1464 = true := @span_join (Z 4) 12 1464 12 h_4_1464_12 h_4_1476_12
theorem j_4_1488_24 : span (Z 4) 24 1488 = true := @span_join (Z 4) 12 1488 12 h_4_1488_12 h_4_1500_12
theorem j_4_1512_24 : span (Z 4) 24 1512 = true := @span_join (Z 4) 12 1512 12 h_4_1512_12 h_4_1524_12
theorem j_4_1536_24 : span (Z 4) 24 1536 = true := @span_join (Z 4) 12 1536 12 h_4_1536_12 h_4_1548_12
theorem j_4_0_48 : span (Z 4) 48 0 = true := @span_join (Z 4) 24 0 24 j_4_0_24 j_4_24_24
theorem j_4_48_48 : span (Z 4) 48 48 = true := @span_join (Z 4) 24 48 24 j_4_48_24 j_4_72_24
theorem j_4_96_48 : span (Z 4) 48 96 = true := @span_join (Z 4) 24 96 24 j_4_96_24 j_4_120_24
theorem j_4_144_48 : span (Z 4) 48 144 = true := @span_join (Z 4) 24 144 24 j_4_144_24 j_4_168_24
theorem j_4_192_48 : span (Z 4) 48 192 = true := @span_join (Z 4) 24 192 24 j_4_192_24 j_4_216_24
theorem j_4_240_48 : span (Z 4) 48 240 = true := @span_join (Z 4) 24 240 24 j_4_240_24 j_4_264_24
theorem j_4_288_48 : span (Z 4) 48 288 = true := @span_join (Z 4) 24 288 24 j_4_288_24 j_4_312_24
theorem j_4_336_48 : span (Z 4) 48 336 = true := @span_join (Z 4) 24 336 24 j_4_336_24 j_4_360_24
theorem j_4_384_48 : span (Z 4) 48 384 = true := @span_join (Z 4) 24 384 24 j_4_384_24 j_4_408_24
theorem j_4_432_48 : span (Z 4) 48 432 = true := @span_join (Z 4) 24 432 24 j_4_432_24 j_4_456_24
theorem j_4_480_48 : span (Z 4) 48 480 = true := @span_join (Z 4) 24 480 24 j_4_480_24 j_4_504_24
theorem j_4_528_48 : span (Z 4) 48 528 = true := @span_join (Z 4) 24 528 24 j_4_528_24 j_4_552_24
theorem j_4_576_48 : span (Z 4) 48 576 = true := @span_join (Z 4) 24 576 24 j_4_576_24 j_4_600_24
theorem j_4_624_48 : span (Z 4) 48 624 = true := @span_join (Z 4) 24 624 24 j_4_624_24 j_4_648_24
theorem j_4_672_48 : span (Z 4) 48 672 = true := @span_join (Z 4) 24 672 24 j_4_672_24 j_4_696_24
theorem j_4_720_48 : span (Z 4) 48 720 = true := @span_join (Z 4) 24 720 24 j_4_720_24 j_4_744_24
theorem j_4_768_48 : span (Z 4) 48 768 = true := @span_join (Z 4) 24 768 24 j_4_768_24 j_4_792_24
theorem j_4_816_48 : span (Z 4) 48 816 = true := @span_join (Z 4) 24 816 24 j_4_816_24 j_4_840_24
theorem j_4_864_48 : span (Z 4) 48 864 = true := @span_join (Z 4) 24 864 24 j_4_864_24 j_4_888_24
theorem j_4_912_48 : span (Z 4) 48 912 = true := @span_join (Z 4) 24 912 24 j_4_912_24 j_4_936_24
theorem j_4_960_48 : span (Z 4) 48 960 = true := @span_join (Z 4) 24 960 24 j_4_960_24 j_4_984_24
theorem j_4_1008_48 : span (Z 4) 48 1008 = true := @span_join (Z 4) 24 1008 24 j_4_1008_24 j_4_1032_24
theorem j_4_1056_48 : span (Z 4) 48 1056 = true := @span_join (Z 4) 24 1056 24 j_4_1056_24 j_4_1080_24
theorem j_4_1104_48 : span (Z 4) 48 1104 = true := @span_join (Z 4) 24 1104 24 j_4_1104_24 j_4_1128_24
theorem j_4_1152_48 : span (Z 4) 48 1152 = true := @span_join (Z 4) 24 1152 24 j_4_1152_24 j_4_1176_24
theorem j_4_1200_48 : span (Z 4) 48 1200 = true := @span_join (Z 4) 24 1200 24 j_4_1200_24 j_4_1224_24
theorem j_4_1248_48 : span (Z 4) 48 1248 = true := @span_join (Z 4) 24 1248 24 j_4_1248_24 j_4_1272_24
theorem j_4_1296_48 : span (Z 4) 48 1296 = true := @span_join (Z 4) 24 1296 24 j_4_1296_24 j_4_1320_24
theorem j_4_1344_48 : span (Z 4) 48 1344 = true := @span_join (Z 4) 24 1344 24 j_4_1344_24 j_4_1368_24
theorem j_4_1392_48 : span (Z 4) 48 1392 = true := @span_join (Z 4) 24 1392 24 j_4_1392_24 j_4_1416_24
theorem j_4_1440_48 : span (Z 4) 48 1440 = true := @span_join (Z 4) 24 1440 24 j_4_1440_24 j_4_1464_24
theorem j_4_1488_48 : span (Z 4) 48 1488 = true := @span_join (Z 4) 24 1488 24 j_4_1488_24 j_4_1512_24
theorem j_4_1536_29 : span (Z 4) 29 1536 = true := @span_join (Z 4) 24 1536 5 j_4_1536_24 h_4_1560_5
theorem j_4_0_96 : span (Z 4) 96 0 = true := @span_join (Z 4) 48 0 48 j_4_0_48 j_4_48_48
theorem j_4_96_96 : span (Z 4) 96 96 = true := @span_join (Z 4) 48 96 48 j_4_96_48 j_4_144_48
theorem j_4_192_96 : span (Z 4) 96 192 = true := @span_join (Z 4) 48 192 48 j_4_192_48 j_4_240_48
theorem j_4_288_96 : span (Z 4) 96 288 = true := @span_join (Z 4) 48 288 48 j_4_288_48 j_4_336_48
theorem j_4_384_96 : span (Z 4) 96 384 = true := @span_join (Z 4) 48 384 48 j_4_384_48 j_4_432_48
theorem j_4_480_96 : span (Z 4) 96 480 = true := @span_join (Z 4) 48 480 48 j_4_480_48 j_4_528_48
theorem j_4_576_96 : span (Z 4) 96 576 = true := @span_join (Z 4) 48 576 48 j_4_576_48 j_4_624_48
theorem j_4_672_96 : span (Z 4) 96 672 = true := @span_join (Z 4) 48 672 48 j_4_672_48 j_4_720_48
theorem j_4_768_96 : span (Z 4) 96 768 = true := @span_join (Z 4) 48 768 48 j_4_768_48 j_4_816_48
theorem j_4_864_96 : span (Z 4) 96 864 = true := @span_join (Z 4) 48 864 48 j_4_864_48 j_4_912_48
theorem j_4_960_96 : span (Z 4) 96 960 = true := @span_join (Z 4) 48 960 48 j_4_960_48 j_4_1008_48
theorem j_4_1056_96 : span (Z 4) 96 1056 = true := @span_join (Z 4) 48 1056 48 j_4_1056_48 j_4_1104_48
theorem j_4_1152_96 : span (Z 4) 96 1152 = true := @span_join (Z 4) 48 1152 48 j_4_1152_48 j_4_1200_48
theorem j_4_1248_96 : span (Z 4) 96 1248 = true := @span_join (Z 4) 48 1248 48 j_4_1248_48 j_4_1296_48
theorem j_4_1344_96 : span (Z 4) 96 1344 = true := @span_join (Z 4) 48 1344 48 j_4_1344_48 j_4_1392_48
theorem j_4_1440_96 : span (Z 4) 96 1440 = true := @span_join (Z 4) 48 1440 48 j_4_1440_48 j_4_1488_48
theorem j_4_0_192 : span (Z 4) 192 0 = true := @span_join (Z 4) 96 0 96 j_4_0_96 j_4_96_96
theorem j_4_192_192 : span (Z 4) 192 192 = true := @span_join (Z 4) 96 192 96 j_4_192_96 j_4_288_96
theorem j_4_384_192 : span (Z 4) 192 384 = true := @span_join (Z 4) 96 384 96 j_4_384_96 j_4_480_96
theorem j_4_576_192 : span (Z 4) 192 576 = true := @span_join (Z 4) 96 576 96 j_4_576_96 j_4_672_96
theorem j_4_768_192 : span (Z 4) 192 768 = true := @span_join (Z 4) 96 768 96 j_4_768_96 j_4_864_96
theorem j_4_960_192 : span (Z 4) 192 960 = true := @span_join (Z 4) 96 960 96 j_4_960_96 j_4_1056_96
theorem j_4_1152_192 : span (Z 4) 192 1152 = true := @span_join (Z 4) 96 1152 96 j_4_1152_96 j_4_1248_96
theorem j_4_1344_192 : span (Z 4) 192 1344 = true := @span_join (Z 4) 96 1344 96 j_4_1344_96 j_4_1440_96
theorem j_4_0_384 : span (Z 4) 384 0 = true := @span_join (Z 4) 192 0 192 j_4_0_192 j_4_192_192
theorem j_4_384_384 : span (Z 4) 384 384 = true := @span_join (Z 4) 192 384 192 j_4_384_192 j_4_576_192
theorem j_4_768_384 : span (Z 4) 384 768 = true := @span_join (Z 4) 192 768 192 j_4_768_192 j_4_960_192
theorem j_4_1152_384 : span (Z 4) 384 1152 = true := @span_join (Z 4) 192 1152 192 j_4_1152_192 j_4_1344_192
theorem j_4_0_768 : span (Z 4) 768 0 = true := @span_join (Z 4) 384 0 384 j_4_0_384 j_4_384_384
theorem j_4_768_768 : span (Z 4) 768 768 = true := @span_join (Z 4) 384 768 384 j_4_768_384 j_4_1152_384
theorem j_4_0_1536 : span (Z 4) 1536 0 = true := @span_join (Z 4) 768 0 768 j_4_0_768 j_4_768_768
theorem j_4_0_1565 : span (Z 4) 1565 0 = true := @span_join (Z 4) 1536 0 29 j_4_0_1536 j_4_1536_29
theorem z_4 : span (Z 4) 1565 0 = true := j_4_0_1565
set_option maxRecDepth 1000000 in
theorem h_5_0_12 : span (Z 5) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_12_12 : span (Z 5) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_24_12 : span (Z 5) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_36_12 : span (Z 5) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_48_12 : span (Z 5) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_60_12 : span (Z 5) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_72_12 : span (Z 5) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_84_12 : span (Z 5) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_96_12 : span (Z 5) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_108_12 : span (Z 5) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_120_12 : span (Z 5) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_132_12 : span (Z 5) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_144_12 : span (Z 5) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_156_12 : span (Z 5) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_168_12 : span (Z 5) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_180_12 : span (Z 5) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_192_12 : span (Z 5) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_204_12 : span (Z 5) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_216_12 : span (Z 5) 12 216 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_228_12 : span (Z 5) 12 228 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_240_12 : span (Z 5) 12 240 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_252_12 : span (Z 5) 12 252 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_264_12 : span (Z 5) 12 264 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_276_12 : span (Z 5) 12 276 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_288_12 : span (Z 5) 12 288 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_300_12 : span (Z 5) 12 300 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_312_12 : span (Z 5) 12 312 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_324_12 : span (Z 5) 12 324 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_336_12 : span (Z 5) 12 336 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_348_12 : span (Z 5) 12 348 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_360_12 : span (Z 5) 12 360 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_372_12 : span (Z 5) 12 372 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_384_12 : span (Z 5) 12 384 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_396_12 : span (Z 5) 12 396 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_408_12 : span (Z 5) 12 408 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_420_12 : span (Z 5) 12 420 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_432_12 : span (Z 5) 12 432 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_444_12 : span (Z 5) 12 444 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_456_12 : span (Z 5) 12 456 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_468_12 : span (Z 5) 12 468 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_480_12 : span (Z 5) 12 480 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_492_12 : span (Z 5) 12 492 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_504_12 : span (Z 5) 12 504 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_516_12 : span (Z 5) 12 516 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_528_12 : span (Z 5) 12 528 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_540_12 : span (Z 5) 12 540 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_552_12 : span (Z 5) 12 552 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_564_12 : span (Z 5) 12 564 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_576_12 : span (Z 5) 12 576 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_588_12 : span (Z 5) 12 588 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_600_12 : span (Z 5) 12 600 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_612_12 : span (Z 5) 12 612 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_624_12 : span (Z 5) 12 624 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_636_12 : span (Z 5) 12 636 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_648_12 : span (Z 5) 12 648 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_660_12 : span (Z 5) 12 660 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_672_12 : span (Z 5) 12 672 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_684_12 : span (Z 5) 12 684 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_696_12 : span (Z 5) 12 696 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_708_12 : span (Z 5) 12 708 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_720_12 : span (Z 5) 12 720 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_732_12 : span (Z 5) 12 732 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_744_12 : span (Z 5) 12 744 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_756_12 : span (Z 5) 12 756 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_768_12 : span (Z 5) 12 768 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_780_12 : span (Z 5) 12 780 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_792_12 : span (Z 5) 12 792 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_804_12 : span (Z 5) 12 804 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_816_12 : span (Z 5) 12 816 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_5_828_12 : span (Z 5) 12 828 = true := by decide +kernel
theorem j_5_0_24 : span (Z 5) 24 0 = true := @span_join (Z 5) 12 0 12 h_5_0_12 h_5_12_12
theorem j_5_24_24 : span (Z 5) 24 24 = true := @span_join (Z 5) 12 24 12 h_5_24_12 h_5_36_12
theorem j_5_48_24 : span (Z 5) 24 48 = true := @span_join (Z 5) 12 48 12 h_5_48_12 h_5_60_12
theorem j_5_72_24 : span (Z 5) 24 72 = true := @span_join (Z 5) 12 72 12 h_5_72_12 h_5_84_12
theorem j_5_96_24 : span (Z 5) 24 96 = true := @span_join (Z 5) 12 96 12 h_5_96_12 h_5_108_12
theorem j_5_120_24 : span (Z 5) 24 120 = true := @span_join (Z 5) 12 120 12 h_5_120_12 h_5_132_12
theorem j_5_144_24 : span (Z 5) 24 144 = true := @span_join (Z 5) 12 144 12 h_5_144_12 h_5_156_12
theorem j_5_168_24 : span (Z 5) 24 168 = true := @span_join (Z 5) 12 168 12 h_5_168_12 h_5_180_12
theorem j_5_192_24 : span (Z 5) 24 192 = true := @span_join (Z 5) 12 192 12 h_5_192_12 h_5_204_12
theorem j_5_216_24 : span (Z 5) 24 216 = true := @span_join (Z 5) 12 216 12 h_5_216_12 h_5_228_12
theorem j_5_240_24 : span (Z 5) 24 240 = true := @span_join (Z 5) 12 240 12 h_5_240_12 h_5_252_12
theorem j_5_264_24 : span (Z 5) 24 264 = true := @span_join (Z 5) 12 264 12 h_5_264_12 h_5_276_12
theorem j_5_288_24 : span (Z 5) 24 288 = true := @span_join (Z 5) 12 288 12 h_5_288_12 h_5_300_12
theorem j_5_312_24 : span (Z 5) 24 312 = true := @span_join (Z 5) 12 312 12 h_5_312_12 h_5_324_12
theorem j_5_336_24 : span (Z 5) 24 336 = true := @span_join (Z 5) 12 336 12 h_5_336_12 h_5_348_12
theorem j_5_360_24 : span (Z 5) 24 360 = true := @span_join (Z 5) 12 360 12 h_5_360_12 h_5_372_12
theorem j_5_384_24 : span (Z 5) 24 384 = true := @span_join (Z 5) 12 384 12 h_5_384_12 h_5_396_12
theorem j_5_408_24 : span (Z 5) 24 408 = true := @span_join (Z 5) 12 408 12 h_5_408_12 h_5_420_12
theorem j_5_432_24 : span (Z 5) 24 432 = true := @span_join (Z 5) 12 432 12 h_5_432_12 h_5_444_12
theorem j_5_456_24 : span (Z 5) 24 456 = true := @span_join (Z 5) 12 456 12 h_5_456_12 h_5_468_12
theorem j_5_480_24 : span (Z 5) 24 480 = true := @span_join (Z 5) 12 480 12 h_5_480_12 h_5_492_12
theorem j_5_504_24 : span (Z 5) 24 504 = true := @span_join (Z 5) 12 504 12 h_5_504_12 h_5_516_12
theorem j_5_528_24 : span (Z 5) 24 528 = true := @span_join (Z 5) 12 528 12 h_5_528_12 h_5_540_12
theorem j_5_552_24 : span (Z 5) 24 552 = true := @span_join (Z 5) 12 552 12 h_5_552_12 h_5_564_12
theorem j_5_576_24 : span (Z 5) 24 576 = true := @span_join (Z 5) 12 576 12 h_5_576_12 h_5_588_12
theorem j_5_600_24 : span (Z 5) 24 600 = true := @span_join (Z 5) 12 600 12 h_5_600_12 h_5_612_12
theorem j_5_624_24 : span (Z 5) 24 624 = true := @span_join (Z 5) 12 624 12 h_5_624_12 h_5_636_12
theorem j_5_648_24 : span (Z 5) 24 648 = true := @span_join (Z 5) 12 648 12 h_5_648_12 h_5_660_12
theorem j_5_672_24 : span (Z 5) 24 672 = true := @span_join (Z 5) 12 672 12 h_5_672_12 h_5_684_12
theorem j_5_696_24 : span (Z 5) 24 696 = true := @span_join (Z 5) 12 696 12 h_5_696_12 h_5_708_12
theorem j_5_720_24 : span (Z 5) 24 720 = true := @span_join (Z 5) 12 720 12 h_5_720_12 h_5_732_12
theorem j_5_744_24 : span (Z 5) 24 744 = true := @span_join (Z 5) 12 744 12 h_5_744_12 h_5_756_12
theorem j_5_768_24 : span (Z 5) 24 768 = true := @span_join (Z 5) 12 768 12 h_5_768_12 h_5_780_12
theorem j_5_792_24 : span (Z 5) 24 792 = true := @span_join (Z 5) 12 792 12 h_5_792_12 h_5_804_12
theorem j_5_816_24 : span (Z 5) 24 816 = true := @span_join (Z 5) 12 816 12 h_5_816_12 h_5_828_12
theorem j_5_0_48 : span (Z 5) 48 0 = true := @span_join (Z 5) 24 0 24 j_5_0_24 j_5_24_24
theorem j_5_48_48 : span (Z 5) 48 48 = true := @span_join (Z 5) 24 48 24 j_5_48_24 j_5_72_24
theorem j_5_96_48 : span (Z 5) 48 96 = true := @span_join (Z 5) 24 96 24 j_5_96_24 j_5_120_24
theorem j_5_144_48 : span (Z 5) 48 144 = true := @span_join (Z 5) 24 144 24 j_5_144_24 j_5_168_24
theorem j_5_192_48 : span (Z 5) 48 192 = true := @span_join (Z 5) 24 192 24 j_5_192_24 j_5_216_24
theorem j_5_240_48 : span (Z 5) 48 240 = true := @span_join (Z 5) 24 240 24 j_5_240_24 j_5_264_24
theorem j_5_288_48 : span (Z 5) 48 288 = true := @span_join (Z 5) 24 288 24 j_5_288_24 j_5_312_24
theorem j_5_336_48 : span (Z 5) 48 336 = true := @span_join (Z 5) 24 336 24 j_5_336_24 j_5_360_24
theorem j_5_384_48 : span (Z 5) 48 384 = true := @span_join (Z 5) 24 384 24 j_5_384_24 j_5_408_24
theorem j_5_432_48 : span (Z 5) 48 432 = true := @span_join (Z 5) 24 432 24 j_5_432_24 j_5_456_24
theorem j_5_480_48 : span (Z 5) 48 480 = true := @span_join (Z 5) 24 480 24 j_5_480_24 j_5_504_24
theorem j_5_528_48 : span (Z 5) 48 528 = true := @span_join (Z 5) 24 528 24 j_5_528_24 j_5_552_24
theorem j_5_576_48 : span (Z 5) 48 576 = true := @span_join (Z 5) 24 576 24 j_5_576_24 j_5_600_24
theorem j_5_624_48 : span (Z 5) 48 624 = true := @span_join (Z 5) 24 624 24 j_5_624_24 j_5_648_24
theorem j_5_672_48 : span (Z 5) 48 672 = true := @span_join (Z 5) 24 672 24 j_5_672_24 j_5_696_24
theorem j_5_720_48 : span (Z 5) 48 720 = true := @span_join (Z 5) 24 720 24 j_5_720_24 j_5_744_24
theorem j_5_768_48 : span (Z 5) 48 768 = true := @span_join (Z 5) 24 768 24 j_5_768_24 j_5_792_24
theorem j_5_0_96 : span (Z 5) 96 0 = true := @span_join (Z 5) 48 0 48 j_5_0_48 j_5_48_48
theorem j_5_96_96 : span (Z 5) 96 96 = true := @span_join (Z 5) 48 96 48 j_5_96_48 j_5_144_48
theorem j_5_192_96 : span (Z 5) 96 192 = true := @span_join (Z 5) 48 192 48 j_5_192_48 j_5_240_48
theorem j_5_288_96 : span (Z 5) 96 288 = true := @span_join (Z 5) 48 288 48 j_5_288_48 j_5_336_48
theorem j_5_384_96 : span (Z 5) 96 384 = true := @span_join (Z 5) 48 384 48 j_5_384_48 j_5_432_48
theorem j_5_480_96 : span (Z 5) 96 480 = true := @span_join (Z 5) 48 480 48 j_5_480_48 j_5_528_48
theorem j_5_576_96 : span (Z 5) 96 576 = true := @span_join (Z 5) 48 576 48 j_5_576_48 j_5_624_48
theorem j_5_672_96 : span (Z 5) 96 672 = true := @span_join (Z 5) 48 672 48 j_5_672_48 j_5_720_48
theorem j_5_768_72 : span (Z 5) 72 768 = true := @span_join (Z 5) 48 768 24 j_5_768_48 j_5_816_24
theorem j_5_0_192 : span (Z 5) 192 0 = true := @span_join (Z 5) 96 0 96 j_5_0_96 j_5_96_96
theorem j_5_192_192 : span (Z 5) 192 192 = true := @span_join (Z 5) 96 192 96 j_5_192_96 j_5_288_96
theorem j_5_384_192 : span (Z 5) 192 384 = true := @span_join (Z 5) 96 384 96 j_5_384_96 j_5_480_96
theorem j_5_576_192 : span (Z 5) 192 576 = true := @span_join (Z 5) 96 576 96 j_5_576_96 j_5_672_96
theorem j_5_0_384 : span (Z 5) 384 0 = true := @span_join (Z 5) 192 0 192 j_5_0_192 j_5_192_192
theorem j_5_384_384 : span (Z 5) 384 384 = true := @span_join (Z 5) 192 384 192 j_5_384_192 j_5_576_192
theorem j_5_0_768 : span (Z 5) 768 0 = true := @span_join (Z 5) 384 0 384 j_5_0_384 j_5_384_384
theorem j_5_0_840 : span (Z 5) 840 0 = true := @span_join (Z 5) 768 0 72 j_5_0_768 j_5_768_72
theorem z_5 : span (Z 5) 840 0 = true := j_5_0_840
set_option maxRecDepth 1000000 in
theorem h_6_0_12 : span (Z 6) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_12_12 : span (Z 6) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_24_12 : span (Z 6) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_36_12 : span (Z 6) 12 36 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_48_12 : span (Z 6) 12 48 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_60_12 : span (Z 6) 12 60 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_72_12 : span (Z 6) 12 72 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_84_12 : span (Z 6) 12 84 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_96_12 : span (Z 6) 12 96 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_108_12 : span (Z 6) 12 108 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_120_12 : span (Z 6) 12 120 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_132_12 : span (Z 6) 12 132 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_144_12 : span (Z 6) 12 144 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_156_12 : span (Z 6) 12 156 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_168_12 : span (Z 6) 12 168 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_180_12 : span (Z 6) 12 180 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_192_12 : span (Z 6) 12 192 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_204_12 : span (Z 6) 12 204 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_6_216_4 : span (Z 6) 4 216 = true := by decide +kernel
theorem j_6_0_24 : span (Z 6) 24 0 = true := @span_join (Z 6) 12 0 12 h_6_0_12 h_6_12_12
theorem j_6_24_24 : span (Z 6) 24 24 = true := @span_join (Z 6) 12 24 12 h_6_24_12 h_6_36_12
theorem j_6_48_24 : span (Z 6) 24 48 = true := @span_join (Z 6) 12 48 12 h_6_48_12 h_6_60_12
theorem j_6_72_24 : span (Z 6) 24 72 = true := @span_join (Z 6) 12 72 12 h_6_72_12 h_6_84_12
theorem j_6_96_24 : span (Z 6) 24 96 = true := @span_join (Z 6) 12 96 12 h_6_96_12 h_6_108_12
theorem j_6_120_24 : span (Z 6) 24 120 = true := @span_join (Z 6) 12 120 12 h_6_120_12 h_6_132_12
theorem j_6_144_24 : span (Z 6) 24 144 = true := @span_join (Z 6) 12 144 12 h_6_144_12 h_6_156_12
theorem j_6_168_24 : span (Z 6) 24 168 = true := @span_join (Z 6) 12 168 12 h_6_168_12 h_6_180_12
theorem j_6_192_24 : span (Z 6) 24 192 = true := @span_join (Z 6) 12 192 12 h_6_192_12 h_6_204_12
theorem j_6_0_48 : span (Z 6) 48 0 = true := @span_join (Z 6) 24 0 24 j_6_0_24 j_6_24_24
theorem j_6_48_48 : span (Z 6) 48 48 = true := @span_join (Z 6) 24 48 24 j_6_48_24 j_6_72_24
theorem j_6_96_48 : span (Z 6) 48 96 = true := @span_join (Z 6) 24 96 24 j_6_96_24 j_6_120_24
theorem j_6_144_48 : span (Z 6) 48 144 = true := @span_join (Z 6) 24 144 24 j_6_144_24 j_6_168_24
theorem j_6_192_28 : span (Z 6) 28 192 = true := @span_join (Z 6) 24 192 4 j_6_192_24 h_6_216_4
theorem j_6_0_96 : span (Z 6) 96 0 = true := @span_join (Z 6) 48 0 48 j_6_0_48 j_6_48_48
theorem j_6_96_96 : span (Z 6) 96 96 = true := @span_join (Z 6) 48 96 48 j_6_96_48 j_6_144_48
theorem j_6_0_192 : span (Z 6) 192 0 = true := @span_join (Z 6) 96 0 96 j_6_0_96 j_6_96_96
theorem j_6_0_220 : span (Z 6) 220 0 = true := @span_join (Z 6) 192 0 28 j_6_0_192 j_6_192_28
theorem z_6 : span (Z 6) 220 0 = true := j_6_0_220
set_option maxRecDepth 1000000 in
theorem h_7_0_12 : span (Z 7) 12 0 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_12_12 : span (Z 7) 12 12 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_24_12 : span (Z 7) 12 24 = true := by decide +kernel
set_option maxRecDepth 1000000 in
theorem h_7_36_6 : span (Z 7) 6 36 = true := by decide +kernel
theorem j_7_0_24 : span (Z 7) 24 0 = true := @span_join (Z 7) 12 0 12 h_7_0_12 h_7_12_12
theorem j_7_24_18 : span (Z 7) 18 24 = true := @span_join (Z 7) 12 24 6 h_7_24_12 h_7_36_6
theorem j_7_0_42 : span (Z 7) 42 0 = true := @span_join (Z 7) 24 0 18 j_7_0_24 j_7_24_18
theorem z_7 : span (Z 7) 42 0 = true := j_7_0_42

def AT : Fin 5 → Fin 5 → Bool := fun i j => Nat.testBit 24611873 (5 * i.val + j.val)

theorem lower_rep : ∀ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C →
    PEqualNP.Represents.Represents AT C → 7 + 1 ≤ C.size :=
  prove_rep 5 5 156 7 AT rowsT xsT poolT rootsT NN NB HB HT PT (by norm_num)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (rootsOk_spec (k := 156) (by decide +kernel)) (fun s hs => by
      interval_cases s
      · exact fun i hi => span_ok z_0 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_1 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_2 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_3 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_4 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_5 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_6 i (Nat.zero_le i) hi
      · exact fun i hi => span_ok z_7 i (Nat.zero_le i) hi
    )

def wC : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [6, 2]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [11, 10]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [8]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.not, [9]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 15]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [14, 16]⟩], 17⟩

theorem wC_fan : PEqualNP.MetaComplexity.FanInTwo wC := by
  intro g hg
  simp only [wC, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem wC_reads : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 wC := by decide +kernel

theorem wC_size : wC.size ≤ 8 := by decide +kernel

set_option maxRecDepth 1000000 in
theorem wC_rep : PEqualNP.Represents.Represents AT wC := by decide +kernel

end PEqualNP.Outside.V_meta_124006__k8

set_option maxRecDepth 1000000 in
theorem PEqualNP.Outside.V_meta_124006__k8 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 8 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24611873 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24611873 (5 * i.val + j.val)) C →
  8 ≤ C.size)) :=
  ⟨⟨PEqualNP.Outside.V_meta_124006__k8.wC, PEqualNP.Outside.V_meta_124006__k8.wC_fan, PEqualNP.Outside.V_meta_124006__k8.wC_reads,
    PEqualNP.Outside.V_meta_124006__k8.wC_size, PEqualNP.Outside.V_meta_124006__k8.wC_rep⟩,
   fun C hC _ hR => by
    have h := PEqualNP.Outside.V_meta_124006__k8.lower_rep C hC hR
    omega⟩
