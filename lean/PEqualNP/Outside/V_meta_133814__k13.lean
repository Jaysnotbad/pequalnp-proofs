import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_133814__k13
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma extract {u target} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ∀ g ∈ gs, isNot g = false)
    (hp : proper target) (hout : target ∈ (execute gs w).map (nrm u)) :
    ∃ k S, k ≤ gs.countP (fun g => !isNot g) ∧ Live u target k S ∧ ∀ a ∈ S, a ∈ w.map (nrm u) := by
  induction gs generalizing w with
  | nil => exact ⟨0, {target}, Nat.zero_le _, Live.stop hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨k, S, hk, ht, hs⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha))
      (fun hu a ha => mono hu a (List.mem_cons_of_mem _ ha)) hout
    have rep := gate_rep u w g (legal g (List.mem_cons_self ..)) (fun hu => mono hu g (List.mem_cons_self ..))
    rw [List.map_append] at hs
    have rep' : represented (w.map (nrm u)) (nrm u (gv w g)) ∨
        ((if isNot g then 0 else 1) = 1 ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) :=
      rep.imp id (fun h => ⟨by simp only [h.1, Bool.false_eq_true, ite_false], h.2⟩)
    obtain ⟨l, T, hl, hu, hT⟩ := pull_gate ht rep' hs
    refine ⟨l, T, ?_, hu, hT⟩
    rw [List.countP_cons]
    cases hn : isNot g <;> simp only [hn, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;> omega
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem lowCount {u T R E K} (hB : baseOK T R E = true) (h : K + 2 ≤ R.length) : LowN u R T (K + 1) := by
  apply lowOf hB
  intro k hk run
  have b := baseOK_ok hB
  have := live_size run
  rw [List.toFinset_card_of_nodup b.2.2.1, rootsW, List.length_map] at this
  omega
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
theorem LevelN_append {u T k D1 D2} (h1 : LevelN u T k D1) (h2 : LevelN u T k D2) : LevelN u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def rename (f : Row → Row) (a : Sig) := table fun r => bit (f r) a
theorem bit_rename (f : Row → Row) (a : Sig) (r : Row) : bit r (rename f a) = bit (f r) a := bit_table _ _
theorem rename_bin (f : Row → Row) (d : Nat) (a b : Sig) : rename f (bin d a b) = bin d (rename f a) (rename f b) := by
  apply bit_ext; intro r; simp only [bit_rename, bit_bin]
theorem rename_inj (f : Row → Row) (onto : Function.Surjective f) : Function.Injective (rename f) := by
  intro a b h
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  obtain ⟨r, hr⟩ := onto ⟨j, hj⟩
  have he := congrArg (bit r) h
  change bit ⟨j, hj⟩ a = bit ⟨j, hj⟩ b
  rw [bit_rename, bit_rename, hr] at he
  exact he
theorem rename_constants (f : Row → Row) : rename f zero = zero ∧ rename f one = one := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro j hj
  · exact (bit_rename f zero ⟨j, hj⟩).trans ((bit_zero _).trans (bit_zero ⟨j, hj⟩).symm)
  · exact (bit_rename f one ⟨j, hj⟩).trans ((bit_one _).trans (bit_one ⟨j, hj⟩).symm)
theorem live_rename {u T k S} (h : Live u T k S) (f : Row → Row) (onto : Function.Surjective f) :
    Live u (rename f T) k (S.image (rename f)) := by
  have inj := rename_inj f onto
  obtain ⟨fz, fo⟩ := rename_constants f
  have pp (v) (p : proper v) : proper (rename f v) :=
    ⟨fun e => p.1 (inj (e.trans fz.symm)), fun e => p.2 (inj (e.trans fo.symm))⟩
  induction h using Live.ind with
  | stop hp => simp only [Finset.image_singleton]; exact Live.stop (pp _ hp)
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have fresh : rename f (bin d a b) ∉ (insert a (insert b U)).image (rename f) := by
      intro hm; obtain ⟨v, hv, eq⟩ := Finset.mem_image.mp hm; exact hf (inj eq ▸ hv)
    simp only [Finset.image_insert, rename_bin] at fresh ih ⊢
    exact Live.binary hd (pp _ ha) (pp _ hb) (fun hh => hab (inj hh)) fresh ih
def hiM : Nat → Nat
  | 0 => 2459565876494606882 | 1 => 868082074056920076 | 2 => 67555025218437360
  | 3 => 280375465148160 | _ => 4294901760
def loM : Nat → Nat
  | 0 => 4919131752989213764 | 1 => 3472328296227680304 | 2 => 1080880403494997760
  | 3 => 71776119077928960 | _ => 281470681743360
def keM : Nat → Nat
  | 0 => 11068046444225730969 | 1 => 14106333703424951235 | 2 => 17298308644996116495
  | 3 => 18374687579166474495 | _ => 18446462598732906495
def shM : Nat → Nat | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | _ => 16
def swapN (i v : Nat) : Nat :=
  Nat.lor (Nat.lor (Nat.land v (keM i)) (Nat.land v (hiM i) <<< shM i)) (Nat.land v (loM i) >>> shM i)
def sig (i : Nat) (r : Row) : Row :=
  if (hiM i).testBit r.val then Fin.ofNat 64 (r.val + shM i) else
    if (loM i).testBit r.val then Fin.ofNat 64 (r.val - shM i) else r
def swapFacts (i : Nat) (r : Row) : Prop :=
  ((keM i).testBit r.val = true ∧ (sig i r).val = r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ shM i ≤ r.val ∧ (sig i r).val = r.val - shM i ∧ (hiM i).testBit (r.val - shM i) = true ∧ (loM i).testBit (shM i + r.val) = false) ∨
  ((keM i).testBit r.val = false ∧ (sig i r).val = shM i + r.val ∧ (decide (shM i ≤ r.val) && (hiM i).testBit (r.val - shM i)) = false ∧ (loM i).testBit (shM i + r.val) = true)
theorem swap_facts : ∀ (i : Fin 5) (r : Row), swapFacts i.val r ∧ sig i.val (sig i.val r) = r := by
  unfold swapFacts; decide +kernel
theorem swap_ok (i : Nat) (hi : i < 5) (v : Nat) : W (swapN i v) = rename (sig i) (W v) := by
  apply bit_ext; intro r; rw [bit_W, bit_rename, bit_W]
  have e : (swapN i v).testBit r.val = (((v.testBit r.val && (keM i).testBit r.val) ||
      (decide (shM i ≤ r.val) && (v.testBit (r.val - shM i) && (hiM i).testBit (r.val - shM i)))) ||
      (v.testBit (shM i + r.val) && (loM i).testBit (shM i + r.val))) := by
    have s1 : ((Nat.land v (hiM i) <<< shM i).testBit r.val) =
        (decide (shM i ≤ r.val) && (Nat.land v (hiM i)).testBit (r.val - shM i)) := by
      simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (hiM i))
    have s2 : ((Nat.land v (loM i) >>> shM i).testBit r.val) =
        (Nat.land v (loM i)).testBit (shM i + r.val) :=
      Nat.testBit_shiftRight (Nat.land v (loM i))
    unfold swapN; rw [tb_lor, tb_lor, s1, s2, tb_land, tb_land, tb_land]
  rw [e]
  rcases (swap_facts ⟨i, hi⟩ r).1 with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩
  · change (sig i r).val = r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_true, Bool.and_false, Bool.or_false]
    · rw [h3]; simp only [Bool.and_false, Bool.or_false, Bool.and_true]
  · change (sig i r).val = r.val - shM i at h3; rw [h3]; simp only [] at h1 h2 h4 h5; rw [h1, h4, h5, decide_eq_true h2]
    simp only [Bool.and_false, Bool.and_true, Bool.true_and, Bool.false_or, Bool.or_false]
  · change (sig i r).val = shM i + r.val at h2; rw [h2]; simp only [] at h1 h3 h4; rw [h1, h4]
    cases hd : decide (shM i ≤ r.val) <;> simp only [hd, Bool.false_and, Bool.true_and] at h3 ⊢
    · simp only [Bool.and_false, Bool.false_or, Bool.and_true]
    · rw [h3]; simp only [Bool.and_false, Bool.false_or, Bool.and_true]
def permN (l : List Nat) (v : Nat) : Nat := l.foldl (fun v i => swapN i v) v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b
  | [], _, _, _, h => h
  | i :: l, hl, a, b, h => by
    have hi : i < 5 := hl i (List.mem_cons_self ..)
    have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
    have e : W (swapN i a) = W (swapN i b) := permN_inj l hl' h
    rw [swap_ok i hi a, swap_ok i hi b] at e
    apply bit_ext; intro r
    have e' := congrArg (bit (sig i r)) e
    rw [bit_rename, bit_rename, (swap_facts ⟨i, hi⟩ r).2] at e'
    exact e'
def symOK (T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && Nat.beq (permN l T) T
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hT
  have hp : ∀ (l : List Nat) (hl : ∀ i ∈ l, i < 5) (T : Nat) (s : List Nat)
      (h : Impossible u (W (permN l T)) k ((s.map (permN l)).map W).toFinset),
      Impossible u (W T) k (s.map W).toFinset := by
    intro l
    induction l with
    | nil => intro _ _ s hs; rw [show (s.map (permN [])) = s from List.map_id s] at hs; exact hs
    | cons i l ih =>
      intro hl T s h
      have hi : i < 5 := hl i (List.mem_cons_self ..)
      have hl' : ∀ j ∈ l, j < 5 := fun j hj => hl j (List.mem_cons_of_mem _ hj)
      have hs' : Impossible u (W (swapN i T)) k ((s.map (swapN i)).map W).toFinset := by
        apply ih hl' (swapN i T) (s.map (swapN i))
        have e1 : (s.map (swapN i)).map (permN l) = s.map (permN (i :: l)) := by rw [List.map_map]; rfl
        have e2 : permN l (swapN i T) = permN (i :: l) T := rfl
        rw [e1, e2]; exact h
      intro k' hk run
      have onto : Function.Surjective (sig i) := fun r => ⟨sig i r, (swap_facts ⟨i, hi⟩ r).2⟩
      have r2 := live_rename run (sig i) onto
      rw [← swap_ok i hi T] at r2
      apply hs' k' hk
      have e : ((s.map (swapN i)).map W).toFinset = (s.map W).toFinset.image (rename (sig i)) := by
        ext v; simp only [List.mem_toFinset, List.mem_map, Finset.mem_image, exists_exists_and_eq_and, swap_ok i hi]
      rw [e]; exact r2
  apply hp l hT.1 T s
  rw [Nat.eq_of_beq_eq_true hT.2]; exact h
def KWOwn (S : Finset Sig) (T : Sig) (owns : Sig → Row → Row → Prop) : Prop :=
  (∀ p n, bit p T = true → bit n T = false → ∃ v, owns v p n) ∧
  (∀ v p n, owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false) ∧
  (∀ v w p n, owns v p n → owns w p n → v = w) ∧
  (∀ v p n p' n', owns v p n → owns v p' n' → owns v p n')
abbrev KWRooms (S : Finset Sig) (T : Sig) := {o : Sig → Row → Row → Prop // KWOwn S T o}
def KWRooms.owns {S T} (H : KWRooms S T) : Sig → Row → Row → Prop := H.1
theorem KWRooms.total {S T} (H : KWRooms S T) : ∀ p n, bit p T = true → bit n T = false → ∃ v, H.owns v p n := H.2.1
theorem KWRooms.valid {S T} (H : KWRooms S T) {v p n} : H.owns v p n → v ∈ S ∧ bit p v = true ∧ bit n v = false := H.2.2.1 v p n
theorem KWRooms.unique {S T} (H : KWRooms S T) {v w p n} : H.owns v p n → H.owns w p n → v = w := H.2.2.2.1 v w p n
theorem KWRooms.rect {S T} (H : KWRooms S T) {v p n p' n'} : H.owns v p n → H.owns v p' n' → H.owns v p n' := H.2.2.2.2 v p n p' n'
theorem kwLeaf (T : Sig) : Nonempty (KWRooms {T} T) := by
  refine ⟨⟨fun v p n => v = T ∧ bit p T = true ∧ bit n T = false, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn; exact ⟨T, rfl, hp, hn⟩
  · rintro v p n ⟨rfl, hp, hn⟩; exact ⟨Finset.mem_singleton_self _, hp, hn⟩
  · rintro v w p n ⟨rfl, _⟩ ⟨rfl, _⟩; rfl
  · rintro v p n p' n' ⟨rfl, hp, _⟩ ⟨_, _, hn⟩; exact ⟨rfl, hp, hn⟩
theorem kwFork {T : Sig} {U : Finset Sig} {a b : Sig} {d : Nat} (d01 : d = 0 ∨ d = 1) (_hab : a ≠ b) (ha : a ∉ U) (hb : b ∉ U)
    (hz : bin d a b ∉ U) (H : KWRooms (insert (bin d a b) U) T) : Nonempty (KWRooms (insert a (insert b U)) T) := by
  classical
  let z := bin d a b
  let own : Sig → Row → Row → Prop := fun v p n => (v ∈ U ∧ H.owns v p n) ∨
    (H.owns z p n ∧ v = (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)))
  have pickU : ∀ (p n : Row), (if d = 0 then (if bit n a = false then a else b) else (if bit p a = true then a else b)) ∉ U := by
    intro p n; split <;> split <;> assumption
  refine ⟨⟨own, ?_, ?_, ?_, ?_⟩⟩
  · intro p n hp hn
    obtain ⟨v, hv⟩ := H.total p n hp hn
    rcases Finset.mem_insert.mp (H.valid hv).1 with e | hm
    · refine ⟨_, Or.inr ⟨?_, rfl⟩⟩; rw [show v = z from e] at hv; exact hv
    · exact ⟨v, Or.inl ⟨hm, hv⟩⟩
  · intro v p n h
    rcases h with ⟨hm, hv⟩ | ⟨hv, rfl⟩
    · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm), (H.valid hv).2⟩
    · obtain ⟨_, hp, hn⟩ := H.valid hv
      change bit p (bin d a b) = true at hp
      change bit n (bin d a b) = false at hn
      rw [bit_bin] at hp hn
      rcases d01 with rfl | rfl
      · simp only [ite_true, Bool.and_eq_true] at hp hn ⊢
        cases hna : bit n a
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hp.1, hna⟩
        · rw [hna] at hn; simp only [Bool.true_and, Bool.true_eq_false, ite_false] at hn ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn ⊢
        cases hpa : bit p a
        · rw [hpa] at hp; simp only [Bool.false_eq_true, ite_false] at hp ⊢; exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.elim False.elim id, hn.2⟩
        · simp only [ite_true]; exact ⟨Finset.mem_insert_self .., hpa, hn.1⟩
  · intro v w p n h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, rfl⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, rfl⟩
    · exact H.unique hv hw
    · exact absurd (show z ∈ U by rw [← H.unique hv hw]; exact vU) hz
    · exact absurd (show z ∈ U by rw [← H.unique hw hv]; exact wU) hz
    · rfl
  · intro v p n p' n' h1 h2
    rcases h1 with ⟨vU, hv⟩ | ⟨hv, e1⟩ <;> rcases h2 with ⟨wU, hw⟩ | ⟨hw, e2⟩
    · exact Or.inl ⟨vU, H.rect hv hw⟩
    · exact absurd (e2 ▸ vU) (pickU p' n')
    · exact absurd (e1 ▸ wU) (pickU p n)
    · refine Or.inr ⟨H.rect hv hw, ?_⟩
      by_cases h : d = 0
      · simp only [h, ite_true] at e2 ⊢; exact e2
      · simp only [h, ite_false] at e1 ⊢; exact e1
theorem kwTight {T : Sig} {k : Nat} {S : Finset Sig} (run : Live false T k S) (tight : S.card = k + 1) :
    Nonempty (KWRooms S T) := by
  induction k generalizing S with
  | zero => obtain ⟨rfl, _⟩ := run; exact kwLeaf T
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, _, _, hab, hfresh, tail⟩ := run
    have fresh : bin d a b ∉ U := fun h => hfresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have li := live_size tail
    rw [Finset.card_insert_of_notMem fresh] at li
    have le1 := Finset.card_insert_le a (insert b U)
    have le2 := Finset.card_insert_le b U
    have ha : a ∉ U := by intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h : a ∈ insert b U)] at tight; omega
    have hb : b ∉ U := by intro h; rw [Finset.insert_eq_of_mem h] at tight le1; omega
    have eq : (insert (bin d a b) U).card = k + 1 := by rw [Finset.card_insert_of_notMem fresh]; omega
    obtain ⟨H⟩ := ih tail eq
    have d01 : d = 0 ∨ d = 1 := by
      rcases hd with h | ⟨h, _⟩
      · omega
      · exact Bool.noConfusion h
    exact kwFork d01 hab ha hb fresh H
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Nat × Nat × Nat × Nat × Nat × Nat
abbrev KwM := Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool
def mkKwM (q : KwD) : KwM :=
  let ep0 := Nat.pow 2 q.1
  let en0 := Nat.pow 2 q.2.1
  (Nat.lor ep0 (Nat.pow 2 q.2.2.1), ep0,
   Nat.lor (Nat.pow 2 q.2.2.2.1) en0, Nat.pow 2 q.2.2.2.1,
   Nat.lor ep0 (Nat.pow 2 q.2.2.2.2.1),
   Nat.lor (Nat.pow 2 q.2.2.2.2.2) en0, Nat.pow 2 q.2.2.2.2.2,
   Nat.lor ep0 en0,
   Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
def kwScan (m1 e1 m2 e2 : Nat) : Nat → List Nat → Bool × Nat
  | a, [] => (true, a)
  | a, w :: ws =>
    if Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2 then
      if Nat.beq a 0 then kwScan m1 e1 m2 e2 w ws
      else if Nat.beq a w then kwScan m1 e1 m2 e2 a ws
      else (false, 0)
    else kwScan m1 e1 m2 e2 a ws
def kwOK (T : Nat) (q : KwD) : Bool :=
  Nat.blt q.1 64 && Nat.blt q.2.1 64 && Nat.blt q.2.2.1 64 &&
  Nat.blt q.2.2.2.1 64 && Nat.blt q.2.2.2.2.1 64 && Nat.blt q.2.2.2.2.2 64 &&
  tbF T q.1 && tbF T q.2.2.2.1 && tbF T q.2.2.2.2.2 &&
  !(tbF T q.2.1) && !(tbF T q.2.2.1) && !(tbF T q.2.2.2.2.1)
def kwFast (l : List Nat) (q : KwM) : Bool :=
  let r1 := kwScan q.1 q.2.1 q.2.2.1 q.2.2.2.1 0 l
  r1.1 && (bif q.2.2.2.2.2.2.2.2 then !(Nat.beq (Nat.land r1.2 q.2.2.2.2.2.2.2.1) q.2.1)
    else let r2 := kwScan q.2.2.2.2.1 q.2.1 q.2.2.2.2.2.1 q.2.2.2.2.2.2.1 0 l
      r2.1 && !(Nat.beq r1.2 r2.2))
theorem only_own {l : List Nat} {T p n a : Nat} (H : KWRooms ((l.map W).toFinset) (W T))
    (h : only l p n a = true) (tp : T.testBit p = true) (tn : T.testBit n = false) :
    ∃ (hp : p < 64) (hn : n < 64), H.owns (W a) ⟨p, hp⟩ ⟨n, hn⟩ := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨hp, hn⟩, hl⟩ := h
  refine ⟨hp, hn, ?_⟩
  obtain ⟨v, hv⟩ := H.total ⟨p, hp⟩ ⟨n, hn⟩ (by rw [bit_W]; exact tp) (by rw [bit_W]; exact tn)
  obtain ⟨hm, h1, h2⟩ := H.valid hv
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  rw [bit_W] at h1 h2
  rcases hl x hx with (h | h) | h
  · rw [h] at h1; exact Bool.noConfusion h1
  · rw [h] at h2; exact Bool.noConfusion h2
  · rw [Nat.eq_of_beq_eq_true h] at hv; exact hv
theorem shl1_tb_self (p : Nat) : (Nat.pow 2 p).testBit p = true := by
  change (2 ^ p).testBit p = true; rw [Nat.testBit_two_pow]; simp only [decide_true]
theorem shl1_tb_ne {p i : Nat} (h : i ≠ p) : (Nat.pow 2 p).testBit i = false := by
  change (2 ^ p).testBit i = false; rw [Nat.testBit_two_pow]; simp only [decide_eq_false_iff_not, Ne.symm h, not_false_eq_true]
theorem shl1_ne_zero (p : Nat) : Nat.pow 2 p ≠ 0 :=
  Nat.ne_of_gt (Nat.two_pow_pos p)
theorem bitPair_eq {p q : Nat} (hpq : p ≠ q) (w : Nat) :
    Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q))) (Nat.pow 2 p) = (w.testBit p && !(w.testBit q)) := by
  cases hwp : w.testBit p <;> cases hwq : w.testBit q
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.false_and]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit p) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, hwp, Bool.false_and, shl1_tb_self] at e; exact Bool.noConfusion e
  · simp only [Bool.true_and, Bool.not_false]
    have heq : Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 q)) = Nat.pow 2 p := by
      apply Nat.eq_of_testBit_eq; intro i
      rw [tb_land, tb_lor]
      by_cases hip : i = p
      · subst hip; rw [hwp, shl1_tb_self]; rfl
      · by_cases hiq : i = q
        · subst hiq; rw [hwq, shl1_tb_ne hip]; rfl
        · rw [shl1_tb_ne hip, shl1_tb_ne hiq, Bool.or_false, Bool.and_false]
    rw [heq, Nat.beq_refl]
  · simp only [Bool.true_and, Bool.not_true]
    by_contra h; simp only [Bool.not_eq_false] at h
    have e := congrArg (fun x => x.testBit q) (Nat.eq_of_beq_eq_true h)
    rw [tb_land, tb_lor, hwq, shl1_tb_self, Bool.or_true, Bool.true_and, shl1_tb_ne hpq.symm] at e
    exact Bool.noConfusion e
theorem kwScan_ok {m1 e1 m2 e2 : Nat} (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    ∀ (ws : List Nat) (a : Nat),
    (kwScan m1 e1 m2 e2 a ws).1 = true →
    (a ≠ 0 → (kwScan m1 e1 m2 e2 a ws).2 = a) ∧
    (∀ w ∈ ws, (Nat.beq (Nat.land w m1) e1 = true ∨ Nat.beq (Nat.land w m2) e2 = true) → w = (kwScan m1 e1 m2 e2 a ws).2) ∧
    ((kwScan m1 e1 m2 e2 a ws).2 = 0 ∨ (kwScan m1 e1 m2 e2 a ws).2 = a ∨ (kwScan m1 e1 m2 e2 a ws).2 ∈ ws) := by
  intro ws
  induction ws with
  | nil =>
    intro a _
    exact ⟨fun _ => rfl, fun _ hw => False.elim (by cases hw), Or.inr (Or.inl rfl)⟩
  | cons w ws ih =>
    intro a h
    unfold kwScan at h ⊢
    cases hc : (Nat.beq (Nat.land w m1) e1 || Nat.beq (Nat.land w m2) e2)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
      have hc' : Nat.beq (Nat.land w m1) e1 = false ∧ Nat.beq (Nat.land w m2) e2 = false := Bool.or_eq_false_iff.mp hc
      obtain ⟨ih1, ih2, ih3⟩ := ih a h
      refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · rcases hcx with hcx | hcx <;> [rw [hc'.1] at hcx; rw [hc'.2] at hcx] <;> exact Bool.noConfusion hcx
        · exact ih2 x hx hcx
      · rcases ih3 with h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inl h3)
        · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
    · simp only [hc, ↓reduceIte] at h ⊢
      have hw0 : w ≠ 0 := by
        intro hw
        rcases Bool.or_eq_true _ _ |>.mp hc with h1 | h2
        · have e := Nat.eq_of_beq_eq_true h1; rw [hw] at e; change (0 &&& m1) = e1 at e; rw [Nat.zero_and] at e; exact he1 e.symm
        · have e := Nat.eq_of_beq_eq_true h2; rw [hw] at e; change (0 &&& m2) = e2 at e; rw [Nat.zero_and] at e; exact he2 e.symm
      cases ha0 : Nat.beq a 0
      · simp only [ha0, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases haw : Nat.beq a w
        · simp only [haw, Bool.false_eq_true, ↓reduceIte] at h
        · simp only [haw, ↓reduceIte] at h ⊢
          have eaw : a = w := Nat.eq_of_beq_eq_true haw
          obtain ⟨ih1, ih2, ih3⟩ := ih a h
          refine ⟨ih1, fun x hx hcx => ?_, ?_⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact eaw.symm.trans (ih1 (fun h0 => by rw [h0, Nat.beq_refl] at ha0; exact Bool.noConfusion ha0)).symm
            · exact ih2 x hx hcx
          · rcases ih3 with h3 | h3 | h3
            · exact Or.inl h3
            · exact Or.inr (Or.inl h3)
            · exact Or.inr (Or.inr (List.mem_cons_of_mem _ h3))
      · simp only [ha0, ↓reduceIte] at h ⊢
        have ea0 : a = 0 := Nat.eq_of_beq_eq_true ha0
        obtain ⟨ih1, ih2, _⟩ := ih w h
        have hrw : (kwScan m1 e1 m2 e2 w ws).2 = w := ih1 hw0
        refine ⟨fun ha => absurd ea0 ha, fun x hx hcx => ?_, Or.inr (Or.inr (by rw [hrw]; exact List.mem_cons_self ..))⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hrw.symm
        · exact ih2 x hx hcx
theorem only_of_cov {p n a : Nat} (hp : p < 64) (hn : n < 64) (hpn : p ≠ n) (l : List Nat)
    (h : ∀ w ∈ l, Nat.beq (Nat.land w (Nat.lor (Nat.pow 2 p) (Nat.pow 2 n))) (Nat.pow 2 p) = true → w = a) :
    only l p n a = true := by
  simp only [only, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  refine ⟨⟨hp, hn⟩, fun w hw => ?_⟩
  cases hwp : w.testBit p
  · left; left; rfl
  · cases hwn : w.testBit n
    · right; rw [h w hw (by rw [bitPair_eq hpn, hwp, hwn]; rfl), Nat.beq_refl]
    · left; right; rfl
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  intro k' hk run
  have lb := live_size run
  rw [List.toFinset_card_of_nodup nd, List.length_map] at lb
  obtain ⟨H⟩ := kwTight run (by rw [List.toFinset_card_of_nodup nd, List.length_map]; omega)
  simp only [kwOK, tbF_eq, Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hn⟩, hq1⟩, hp1⟩, hq2⟩, hp2⟩, t1⟩, t2⟩, t3⟩, t4⟩, t5⟩, t6⟩ := hT
  have ne_T : ∀ x y, T.testBit x = true → T.testBit y = false → x ≠ y := fun x y hx hy e => by
    subst e; rw [hx] at hy; exact Bool.noConfusion hy
  have pq1 : q.1 ≠ q.2.2.1 := ne_T _ _ t1 t5
  have p1n : q.2.2.2.1 ≠ q.2.1 := ne_T _ _ t2 t4
  have pq2 : q.1 ≠ q.2.2.2.2.1 := ne_T _ _ t1 t6
  have p2n : q.2.2.2.2.2 ≠ q.2.1 := ne_T _ _ t3 t4
  have pn : q.1 ≠ q.2.1 := ne_T _ _ t1 t4
  unfold kwFast mkKwM at h
  dsimp only at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hr1, hrest⟩ := h
  obtain ⟨_, cov1, mem1_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.1) l 0 hr1
  have ho1 := only_of_cov hp hq1 pq1 l (fun w hw hc => cov1 w hw (Or.inl hc))
  have ho2 := only_of_cov hp1 hn p1n l (fun w hw hc => cov1 w hw (Or.inr hc))
  obtain ⟨_, _, o1⟩ := only_own H ho1 t1 t5
  obtain ⟨_, _, o2⟩ := only_own H ho2 t2 t4
  have own := H.rect o1 o2
  have r1_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.1)) (Nat.pow 2 q.1)
      (Nat.lor (Nat.pow 2 q.2.2.2.1) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.1) 0 l).2 < 2 ^ 64 := by
    rcases mem1_r with h0 | h0 | hm
    · rw [h0]; exact Nat.two_pow_pos 64
    · rw [h0]; exact Nat.two_pow_pos 64
    · exact lt _ hm
  cases hc : (Nat.beq q.1 q.2.2.2.2.2 && Nat.beq q.2.1 q.2.2.2.2.1)
  · rw [hc, Bool.cond_false, Bool.and_eq_true, Bool.not_eq_true'] at hrest
    obtain ⟨hr2, hneq⟩ := hrest
    obtain ⟨_, cov2, mem2_r⟩ := kwScan_ok (shl1_ne_zero q.1) (shl1_ne_zero q.2.2.2.2.2) l 0 hr2
    have ho3 := only_of_cov hp hq2 pq2 l (fun w hw hc => cov2 w hw (Or.inl hc))
    have ho4 := only_of_cov hp2 hn p2n l (fun w hw hc => cov2 w hw (Or.inr hc))
    obtain ⟨_, _, o3⟩ := only_own H ho3 t1 t6
    obtain ⟨_, _, o4⟩ := only_own H ho4 t3 t4
    have ee := H.unique own (H.rect o3 o4)
    have r2_lt : (kwScan (Nat.lor (Nat.pow 2 q.1) (Nat.pow 2 q.2.2.2.2.1)) (Nat.pow 2 q.1)
        (Nat.lor (Nat.pow 2 q.2.2.2.2.2) (Nat.pow 2 q.2.1)) (Nat.pow 2 q.2.2.2.2.2) 0 l).2 < 2 ^ 64 := by
      rcases mem2_r with h0 | h0 | hm
      · rw [h0]; exact Nat.two_pow_pos 64
      · rw [h0]; exact Nat.two_pow_pos 64
      · exact lt _ hm
    have := W_inj r1_lt r2_lt ee
    rw [this, Nat.beq_refl] at hneq
    exact Bool.noConfusion hneq
  · rw [hc, Bool.cond_true, Bool.not_eq_true', bitPair_eq pn] at hrest
    have v := (H.valid own).2
    rw [bit_W, bit_W] at v
    rw [v.1, v.2] at hrest
    exact Bool.noConfusion hrest
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def plainOf (T : Nat) : Nat := if T.testBit 0 then T ^^^ full else T
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem physical {T_raw : Nat} {E} (hB : baseOK (if T_raw.testBit 0 then T_raw ^^^ full else T_raw) [0, 1, 2, 3, 4, 5] E = true)
    (u : Bool) (C : Circuit) (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (mono : u = false → ∀ g ∈ C.gates, isNot g = false)
    (h0 : T_raw.testBit 0 = false ∨ u = true)
    (computes : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T_raw x) :
    ∃ k, k ≤ C.gates.countP (fun g => !isNot g) ∧ Live u (W (if T_raw.testBit 0 then T_raw ^^^ full else T_raw)) k theInputs.toFinset := by
  let Tp := if T_raw.testBit 0 then T_raw ^^^ full else T_raw
  have b := baseOK_ok hB
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T_raw := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((computes (sample r)).trans (theTable T_raw r).symm)
  have hnorm : nrm u (W T_raw) = W Tp := by
    cases hb0 : T_raw.testBit 0
    · have ht : Tp = T_raw := by simp only [Tp, hb0, Bool.false_eq_true, ite_false]
      have hbw : bit 0 (W T_raw) = false := (bit_W 0 T_raw).trans hb0
      rw [ht, nrm_id hbw]
    · have hu : u = true := h0.resolve_left (by rw [hb0]; exact (fun hh => Bool.noConfusion hh))
      subst hu
      have ht : Tp = T_raw ^^^ full := by simp only [Tp, hb0, ite_true]
      have hbw : bit 0 (W T_raw) = true := (bit_W 0 T_raw).trans hb0
      rw [ht]; unfold nrm; simp only [hbw, Bool.true_and, ite_true]
      apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W]
      have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
      rw [Nat.testBit_xor, hfr]; cases T_raw.testBit r.val <;> rfl
  have out := get_rep (u := u) (execute C.gates theInputs) C.output
  unfold Repr at out
  rw [goalEq, hnorm] at out
  obtain ⟨k, S, hk, run, sub⟩ := extract (u := u) C.gates theInputs legal mono b.2.2.2.2.2 (out.resolve_right (fun h => h b.2.2.2.2.2))
  unfold theInputs at sub
  rw [nrm_map b.2.2.2.1] at sub
  have eq : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha; obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha); exact raw_required run theInputs a sub r s hd iso
  exact ⟨k, hk, eq ▸ run⟩
theorem excludes {u : Bool} {T L : Nat} {E} (hB : baseOK T [0, 1, 2, 3, 4, 5] E = true) (low : LowN u [0, 1, 2, 3, 4, 5] T L) :
    ∀ k, k < L → ¬Live u (W T) k theInputs.toFinset := by
  intro k small run
  have nd : theInputs.Nodup := (baseOK_ok hB).2.2.1
  have steps := list_run run theInputs nd rfl
  obtain ⟨q, bank, built, hit, _⟩ := contraction (observe_proper (baseOK_ok hB).2.2.2.2.2) steps (theInputs.map observe) Reach.start (fun _ h => Or.inl h)
  have bound := low q bank built hit
  omega
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3 : Nat} {E} (hTp : Nat.beq (plainOf T) Tp = true)
    (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true)
    (hf : LowN true [0, 1, 2, 3, 4, 5] Tp (V - 2))
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  have hTpEq : (if T.testBit 0 then T ^^^ full else T) = Tp := Nat.eq_of_beq_eq_true hTp
  have hB' : baseOK (if T.testBit 0 then T ^^^ full else T) [0, 1, 2, 3, 4, 5] E = true := hTpEq.symm ▸ hB
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  have hsum := countP_split C.gates
  have lt : C.gates.countP (fun q => !isNot q) < V - 2 := by omega
  obtain ⟨k, hk, run⟩ := physical hB' true C legal (fun h => Bool.noConfusion h) (Or.inr rfl) correct
  exact excludes hB hf k (by omega) (hTpEq ▸ run)
def hintWord (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, w => Nat.mod w base :: hintWord base n (Nat.div w base)
def hintWords (base width : Nat) (words : List Nat) : List Nat :=
  words.flatMap (hintWord base width)
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
abbrev BitStream := Nat × Nat × List Nat
def bsRefill (s : BitStream) : BitStream :=
  if 28 ≤ s.2.1 then s else
    match s.2.2 with
    | [] => s
    | w :: ws => (s.1 + (w <<< s.2.1), s.2.1 + 63, ws)
def bsAdv (s : BitStream) (n : Nat) : BitStream := (s.1 >>> n, s.2.1 - n, s.2.2)
def rdSt1 (words : List (List Nat)) (width : Nat) : Nat → BitStream → List Nat → List Nat × BitStream
  | 0, st, acc => (acc.reverse, st)
  | n + 1, st, acc =>
    let s := bsRefill st
    let word := get16D words (s.1 &&& ((1 <<< width) - 1))
    rdSt1 words width n (bsAdv s width) (word :: acc)
def maskWords : List Nat → Nat → List Nat
  | [], _ => []
  | a :: as, mask => if mask % 2 = 1 then a :: maskWords as (mask >>> 1) else maskWords as (mask >>> 1)
def insertWord (v : Nat) : List Nat → List Nat
  | [] => [v]
  | w :: ws => if Nat.ble v w then v :: w :: ws else w :: insertWord v ws
def mergeWords : List Nat → List Nat → List Nat
  | [], tail => tail
  | v :: vs, tail => insertWord v (mergeWords vs tail)
def rdSts (roots : List Nat) (words : List (List Nat)) (width nw : Nat) : Nat → BitStream → List (List Nat)
  | 0, _ => []
  | n + 1, st =>
    let s := bsRefill st
    let used := maskWords roots s.1
    let p := rdSt1 words width ((s.1 >>> nw) &&& 15) (bsAdv s (nw + 4)) []
    mergeWords used p.1 :: rdSts roots words width nw n p.2
def decStates (roots : List Nat) (words : List (List Nat)) (width n : Nat) (data : List Nat) : List (List Nat) :=
  rdSts roots words width roots.length n (0, 0, data)

def wBank : List (List Nat) := [[0xaaaa,0xf0f0,0xff00,0xaa00aa00,0xaaaaaaaa,0xff00ff00,0xff00fff0,0xffffaa00,0xffffff00,0xaa0000aaaa,0xf0000000f0,0xf00000a0f0,0xf00000f000,0xf00000f0f0,0xf0f0f0f0f0,0xff00000000],[0xff0000ff00,0x50f0000050f0,0x50f00000f0f0,0x50f0f0f0f0f0,0x55000000ff00,0x55ff00000000,0xa0000000a000,0xa0a00000a0a0,0xaa0000000000,0xaa000000aa00,0xaa00ff00ff00,0xaaaa00000000,0xaaaa000000aa,0xaaaa0000aaaa,0xaaaaff00ff00,0xcccc0000cccc],[0xf00000000000,0xf0000000f000,0xf0f000000000,0xf0f0000000f0,0xf0f00000a000,0xf0f00000f000,0xf0f00000f0f0,0xff0000000000,0xff0000005500,0xff000000ff00,0xff5500000000,0xfff00000f5f0,0xffff00000000,0xffff000000aa,0xffff0000aa00,0xffff0000ff00],[0xc000c000c000c,0x30303000303030,0xaa00aa00aa00aa,0xaa00aaaaaaaaaa,0xaaaaaa00aa00aa,0xaaffff00aa00aa,0xcc000000cc0000,0xcc00cc00cc00cc,0xcccccc00cccccc,0xf0000000f00000,0xf000f000f000f0,0xf000f000f0f0f0,0xf000f0a0f0a0f0,0xf000f0f000f000,0xf000f0f0f0f0f0,0xf0a0f000f0a0f0],[0xf0f0f000f0f0f0,0xff000000ff0000,0xff0000aaff0000,0xff00ff00000000,0xff00ff00ff0000,0xff00ffff00ff00,0xffaaff00000000,0xfff0ff00000000,0x20a020a020a020a,0x20a0a0a020a0a0a,0x20aaaaa020aaaaa,0x300330003003300,0x30c030c030c030c,0x30f0000030f0000,0xa0a0a0a0a0a0a0a,0xaaa0aaa0aaa0aaa],[0xccc0ccc0ccc0ccc,0xf000f000f000f00,0xf00ff000f00ff00,0xf0c0f0c0f0c0f0c,0xf0cffcc0f0cffcc,0xfff00000fff0000,0x22220000aa22aa00,0x2222222222222222,0x22330000aa33aa00,0x2288228822882288,0x22aa222222aa2222,0x22aa22aa22aa22aa,0x22aaaaaa22aaaaaa,0x2a0a2a0a2a0a2a0a,0x2a2a2a2a2a2a2a2a,0x2aaa2aaa2aaa2aaa],[0x3000300030003000,0x3030000030300000,0x3030300030303000,0x3030303030303030,0x30f000f0f0f0f0f0,0x30f030f030f030f0,0x3300000033000000,0x3300330033003300,0x3300ff003300ff00,0x3330330033303300,0x3333000033330000,0x33330000bb33aa00,0x33330000ff33ff00,0x3333220033330000,0x3333220033332200,0x3333330033331100],[0x3333330033333300,0x3333333300000000,0x33cc33cc33cc33cc,0x33ccff0033ccff00,0x33f300f0b3f3a0f0,0x33ff000033ff0000,0x3c3c0c0c3c3c0c0c,0x3f003f003f003f00,0x4444444444444444,0x4444ff444444ff44,0x4454444444544444,0x4454445444544454,0x4455444444554444,0x44f4444444f44444,0x44f444f444f444f4,0x44f4f4f444f4f4f4],[0x5050505050505050,0x505050f05050f0f0,0x50f050f050f050f0,0x50f050f0f0f0f0f0,0x5444544454445444,0x5454444454544444,0x5500550000000000,0x5500550055005500,0x550055005500f500,0x550055005500ff00,0x55005500ff00ff00,0x550055f00000f0f0,0x550055f0550055f0,0x550055f05500f5f0,0x5500f50055005500,0x5500ff0055005500],[0x5511550055115500,0x5544554455445544,0x5555550055550000,0x55555500ffffff00,0x5555555500000000,0x555555f500000000,0x555555ff00000000,0x5555f5f500000000,0x5555ff5500000000,0x55ff55ff00000000,0x55ff55ff55ff0000,0x55ff55ffaa00aa00,0x73f350f0f3f3f0f0,0x77335500ff33ff00,0x7744774477447744,0x8888888888888888],[0x8888aaaa008800aa,0xa000f0f0a000a000,0xa0a0a0a0a0a0a0a0,0xa0aaa0aaa0aaa0aa,0xa0f0a0f0a0f0a0f0,0xa888a888a888a888,0xaa000000aa00aa00,0xaa0055ffaa00aa00,0xaa00aa0000000000,0xaa00aa00aa00aa00,0xaa00aa00aa00aaaa,0xaa00aa00aaaaaaaa,0xaa00aaa0aa00aaa0,0xaa00aaaaaa00aa00,0xaa00ffffaa00aa00,0xaa0aaa0a0a0a0a0a],[0xaa88aa00aa88aa00,0xaa88aa88aa88aa88,0xaaaa0000aaaaaa00,0xaaaa0000aaaaaaaa,0xaaaa00aaaaaa00aa,0xaaaa0a0aaaaa0a0a,0xaaaa0a0aaaaaaaaa,0xaaaaaa00aaaa0000,0xaaaaaa00aaaaaa00,0xaaaaaa00aaaaaaaa,0xaaaaaa0aaaaaaa0a,0xaaaaaaaa00000000,0xaaaaaaaa0000a0a0,0xaaaaaaaa0000aa00,0xaaaaaaaa00aa00aa,0xaaaaaaaaaa00aa00],[0xaaaaaaaaaaaa0000,0xaaaaaaaaaaaa0a0a,0xaaaaaaaaffaaffaa,0xaafaaafaaafaaafa,0xaaffaa0000ff0000,0xaaffaaff00000000,0xafaaafaaafaaafaa,0xbabababababababa,0xbb00bb00bb00bb00,0xbbaabbaabbaabbaa,0xbbbbaaaabbbbaaaa,0xbbbbaaaaffbbffaa,0xc000c000c000c000,0xc0c0c0c0c0c0c0c0,0xc0c0f0f000c000f0,0xc0f0c0f0c0f0c0f0],[0xcc000000cc000000,0xcc00cc00cc00cc00,0xcc00cccccc00cccc,0xcc00ff0000000000,0xcc00ff00cc00ff00,0xcccc0000cccc0000,0xcccc0000ccccff00,0xcccc0000eeccaa00,0xcccc50f0ccccf0f0,0xccccccccffccffcc,0xccccffccccccffcc,0xccfcccccccfccccc,0xccfcccfcccfcccfc,0xccfcfcfcccfcfcfc,0xccff0000ccff0000,0xccffccccccffcccc],[0xcf00cf00cf00cf00,0xcf00ff00cf00ff00,0xcfcccfcccfcccfcc,0xcfccffcccfccffcc,0xdd550000dd550000,0xddcc5500ffccff00,0xddccddccffccffcc,0xecececececececec,0xeecceecceecceecc,0xf0000000f0000000,0xf00000f0f000f000,0xf000f000f000f000,0xf000f0f0f000f000,0xf000f0f0f000f0f0,0xf0c0f0c0f0c0f0c0,0xf0f00000f0f00000],[0xf0f000f0f0f0f0f0,0xf0f050f0f0f050f0,0xf0f050f0f0f0f0f0,0xf0f0c0c0f0f0c0c0,0xf0f0f000f0f0f000,0xf0f0f0f00000a000,0xf0f0f0f00000a0a0,0xf0f0f0f00000f000,0xf0f0f0f0a000a000,0xf0f0f0f0a0a0a000,0xf0f0f0f0f000f000,0xf0f0f0f0f0f0a000,0xf2faf2f2f2faf2f2,0xf3f03300f3f03300,0xfaf0faf0faf0faf0,0xfc00cc00fc00cc00],[0xfcccccccfccccccc,0xfcccfcccfcccfccc,0xfcccfcfcfcccfcfc,0xfcf00000fcf00000,0xfcf0f0f0fcf0f0f0,0xfcf0fcf0fcf0fcf0,0xfcfcccccfcfccccc,0xfcfcfcfcfcfcfcfc,0xff000000ff000000,0xff000000ff00aa00,0xff000000ff00ff00,0xff0000ffff00ff00,0xff000f00ff000f00,0xff000f00ff00ff00,0xff005500ff005500,0xff005500ff00ff00],[0xff005ff0ff005ff0,0xff00aa00ff000000,0xff00ff0000000000,0xff00ff000000aa00,0xff00ff0055005500,0xff00ff00ff000000,0xff00ff00ff000f00,0xff00ff00ff005500,0xff00ff00ff00aa00,0xff00ff00ffaaffaa,0xff00fff000000000,0xff00fff00000f0f0,0xff00fff05500f5f0,0xff00fff0ff000f00,0xff00fff0ff00fff0,0xff00ffffff00ff00],[0xff0f0000ff0f0000,0xff0fff0f00000000,0xff330000ff330000,0xff33ff00ff33ff00,0xff44ff44ff44ff44,0xff55ff5500000000,0xff55ff55ff550000,0xffaaffaaaaaaaaaa,0xffaaffaaff00ff00,0xffcc0000ffcc0000,0xffccccccffcccccc,0xffccff00ffccff00,0xffccffccffccffcc,0xfff0ff00fff0ff00,0xfff0fff0f5f0f5f0,0xfff0fff0fff0fff0],[0xffff000000000000,0xffff0000ffffaa00,0xffff0000ffffaaaa,0xffff0000ffffff00,0xffff00aaffff00aa,0xffff00aaffffaaaa,0xffff00f0ffffa0f0,0xffff00f0fffff000,0xffff00f0fffff0f0,0xffff00ff00000000,0xffff00ffffff0000,0xffff0f0f00000000,0xffff0f0f0000f0f0,0xffff0f0faa000a00,0xffff0f0fff000f00,0xffff50f0ffff50f0],[0xffff50f0fffff0f0,0xffff5500ffff0000,0xffff5500ffffff00,0xffff555500000000,0xffff55ff00000000,0xffff55ffffff0000,0xffff5fff00000000,0xffffaa0000000000,0xffffaa00ffff0000,0xffffaa00ffffaa00,0xffffaa00ffffaaaa,0xffffaa0affff0a0a,0xffffaaaaffff0000,0xffffaaaaffff00aa,0xffffaaaaffffaa00,0xffffaf0f00000000],[0xffffccccffffcccc,0xfffff0f0ffffa000,0xfffffaf0fffff0f0,0xffffff0000000000,0xffffff0055555500,0xffffff0055ff5500,0xffffff00ffff0000,0xffffff00ffff5500,0xffffff00ffffff00,0xffffff0f00000000,0xffffff55ffff0000,0xffffffaaffffaaaa,0xfffffff0fffff5f0,0xffffffff000000f0,0xffffffff000050f0,0xffffffff0000a000],[0xffffffff0000aa00,0xffffffff0000aaaa,0xffffffff0000f0f0,0xffffffff0000ff00,0xffffffff00aa00aa,0xffffffff55005500,0xffffffffaa00aa00,0xffffffffaaaa0a0a,0xffffffffaaaaaa00,0xffffffffaaaaaa0a,0xffffffffaaaaaaaa,0xffffffffff000f00,0xffffffffff00ff00,0xffffffffffff0000,0xffffffffffffaa00]]
def xRoots6 : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def n0_T : Nat := 0x8a808a808a808a8
def n0_R : List Nat := [0,1,2,3]
def n0_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem n0_B : baseOK n0_T n0_R n0_E = true := by decide +kernel
def n0_Z : List SliceD := []
theorem n0_Z_ok : ∀ s ∈ n0_Z, SliceProp true n0_R n0_T s := by simp [n0_Z]
def n0_C : List (Nat × List (Nat × Nat × Nat)) := []
def n0_t : Tabs := (n0_C.map (mkCut true n0_Z),[],[[]],[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_tp : TabsP true n0_R n0_T n0_t := mkTabsP (cutsGood n0_Z_ok (by decide +kernel)) (by decide +kernel)
def n0_PM : List Nat := [8,0x20,0x80,0x800]
def n0_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n0_C16 := toC16 n0_t.cuts
def n0_K16 := toC16 (n0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_cfg : DagCfg true n0_R n0_T n0_E n0_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff n0_PM n0_QM n0_C16 n0_K16 := mkDagCfg n0_B n0_tp (by decide +kernel)
def n0_P : List (List Nat) := [[0]]
def n0_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n0_d3_0 := decStates n0_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n0_l3_0 : LevelN true n0_T 3 n0_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n0_P 0 []) n0_cfg (LevelN_nil true n0_T 2) rfl rfl (by decide +kernel)
def n0_d3 : List (List Nat) := n0_d3_0
theorem n0_l3 : LevelN true n0_T 3 n0_d3 := n0_l3_0
set_option maxHeartbeats 0 in
theorem n0_L : LowN true n0_R n0_T 4 := lowSearch n0_B n0_l3 (by decide +kernel)

def n1_T : Nat := 0xacacacacacacacac
def n1_R : List Nat := [0,1,2]
def n1_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n1_B : baseOK n1_T n1_R n1_E = true := by decide +kernel
def n1_Z : List SliceD := []
theorem n1_Z_ok : ∀ s ∈ n1_Z, SliceProp true n1_R n1_T s := by simp [n1_Z]
def n1_C : List (Nat × List (Nat × Nat × Nat)) := []
def n1_t : Tabs := (n1_C.map (mkCut true n1_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_tp : TabsP true n1_R n1_T n1_t := mkTabsP (cutsGood n1_Z_ok (by decide +kernel)) (by decide +kernel)
def n1_PM : List Nat := [4,8,0x20,0x80]
def n1_QM : List Nat := [1,2,0x10,0x40]
def n1_C16 := toC16 n1_t.cuts
def n1_K16 := toC16 (n1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_cfg : DagCfg true n1_R n1_T n1_E n1_t 0 0 0xf 4 4 0x10 0x1111 0xffff n1_PM n1_QM n1_C16 n1_K16 := mkDagCfg n1_B n1_tp (by decide +kernel)
def n1_P : List (List Nat) := [[0]]
def n1_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n1_d2_0 := decStates n1_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n1_l2_0 : LevelN true n1_T 2 n1_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n1_P 0 []) n1_cfg (LevelN_nil true n1_T 1) rfl rfl (by decide +kernel)
def n1_d2 : List (List Nat) := n1_d2_0
theorem n1_l2 : LevelN true n1_T 2 n1_d2 := n1_l2_0
set_option maxHeartbeats 0 in
theorem n1_L : LowN true n1_R n1_T 3 := lowSearch n1_B n1_l2 (by decide +kernel)

def n2_T : Nat := 0x2e2e2e2e2e2e2e2e
def n2_R : List Nat := [0,1,2]
def n2_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
theorem n2_B : baseOK n2_T n2_R n2_E = true := by decide +kernel
def n2_Z : List SliceD := []
theorem n2_Z_ok : ∀ s ∈ n2_Z, SliceProp true n2_R n2_T s := by simp [n2_Z]
def n2_C : List (Nat × List (Nat × Nat × Nat)) := []
def n2_t : Tabs := (n2_C.map (mkCut true n2_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_tp : TabsP true n2_R n2_T n2_t := mkTabsP (cutsGood n2_Z_ok (by decide +kernel)) (by decide +kernel)
def n2_PM : List Nat := [2,4,8,0x20]
def n2_QM : List Nat := [1,0x10,0x40,0x80]
def n2_C16 := toC16 n2_t.cuts
def n2_K16 := toC16 (n2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_cfg : DagCfg true n2_R n2_T n2_E n2_t 0 0 0xf 4 4 0x10 0x1111 0xffff n2_PM n2_QM n2_C16 n2_K16 := mkDagCfg n2_B n2_tp (by decide +kernel)
def n2_P : List (List Nat) := [[0]]
def n2_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n2_d2_0 := decStates n2_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n2_l2_0 : LevelN true n2_T 2 n2_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n2_P 0 []) n2_cfg (LevelN_nil true n2_T 1) rfl rfl (by decide +kernel)
def n2_d2 : List (List Nat) := n2_d2_0
theorem n2_l2 : LevelN true n2_T 2 n2_d2 := n2_l2_0
set_option maxHeartbeats 0 in
theorem n2_L : LowN true n2_R n2_T 3 := lowSearch n2_B n2_l2 (by decide +kernel)

def n3_T : Nat := 0x8b808b808b808b8
def n3_R : List Nat := [0,1,2,3]
def n3_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n3_B : baseOK n3_T n3_R n3_E = true := by decide +kernel
def n3_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false),(0xff00ff00ff00ff,3,[0,2,1],false)]
set_option maxHeartbeats 0 in
theorem n3_Z_ok : ∀ s ∈ n3_Z, SliceProp true n3_R n3_T s := by
  simp only [n3_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n3_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 0) n3_B n1_B n1_L (by decide +kernel)
def n3_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n3_t : Tabs := (n3_C.map (mkCut true n3_Z),[],[[]],[3,4,5,7,11],[0,1,2,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_tp : TabsP true n3_R n3_T n3_t := mkTabsP (cutsGood n3_Z_ok (by decide +kernel)) (by decide +kernel)
def n3_PM : List Nat := [8,0x10,0x20,0x80,0x800]
def n3_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def n3_C16 := toC16 n3_t.cuts
def n3_K16 := toC16 (n3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_cfg : DagCfg true n3_R n3_T n3_E n3_t 2 2 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff n3_PM n3_QM n3_C16 n3_K16 := mkDagCfg n3_B n3_tp (by decide +kernel)
def n3_P : List (List Nat) := [[0,1,2,3]]
def n3_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n3_d3_0 := decStates n3_I wBank 9 2 [0x742e9f1e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l3_0 : LevelN true n3_T 3 n3_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n3_P 0 []) n3_cfg (LevelN_nil true n3_T 2) rfl rfl (by decide +kernel)
def n3_d3 : List (List Nat) := n3_d3_0
theorem n3_l3 : LevelN true n3_T 3 n3_d3 := n3_l3_0
def n3_x3 := toC16 n3_d3
set_option maxHeartbeats 0 in
theorem n3_len3 : 2 = n3_d3.length := by decide +kernel
def n3_d4_0 := decStates n3_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n3_l4_0 : LevelN true n3_T 4 n3_d4_0 := levelStep_fast (nl := 2) (nx := n3_x3) (decHints n3_P 4 [0x3102]) n3_cfg n3_l3 n3_len3 rfl (by decide +kernel)
def n3_d4 : List (List Nat) := n3_d4_0
theorem n3_l4 : LevelN true n3_T 4 n3_d4 := n3_l4_0
set_option maxHeartbeats 0 in
theorem n3_L : LowN true n3_R n3_T 5 := lowSearch n3_B n3_l4 (by decide +kernel)

def n4_T : Nat := 0xeac8eac8eac8eac8
def n4_R : List Nat := [0,1,2,3]
def n4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n4_B : baseOK n4_T n4_R n4_E = true := by decide +kernel
def n4_Z : List SliceD := []
theorem n4_Z_ok : ∀ s ∈ n4_Z, SliceProp true n4_R n4_T s := by simp [n4_Z]
def n4_C : List (Nat × List (Nat × Nat × Nat)) := []
def n4_t : Tabs := (n4_C.map (mkCut true n4_Z),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_tp : TabsP true n4_R n4_T n4_t := mkTabsP (cutsGood n4_Z_ok (by decide +kernel)) (by decide +kernel)
def n4_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def n4_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000]
def n4_C16 := toC16 n4_t.cuts
def n4_K16 := toC16 (n4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_cfg : DagCfg true n4_R n4_T n4_E n4_t 0 0 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff n4_PM n4_QM n4_C16 n4_K16 := mkDagCfg n4_B n4_tp (by decide +kernel)
def n4_P : List (List Nat) := [[0]]
def n4_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n4_d3_0 := decStates n4_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n4_l3_0 : LevelN true n4_T 3 n4_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n4_P 0 []) n4_cfg (LevelN_nil true n4_T 2) rfl rfl (by decide +kernel)
def n4_d3 : List (List Nat) := n4_d3_0
theorem n4_l3 : LevelN true n4_T 3 n4_d3 := n4_l3_0
set_option maxHeartbeats 0 in
theorem n4_L : LowN true n4_R n4_T 4 := lowSearch n4_B n4_l3 (by decide +kernel)

def n5_T : Nat := 0x6666666666666666
def n5_R : List Nat := [0,1]
def n5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
theorem n5_B : baseOK n5_T n5_R n5_E = true := by decide +kernel
def n5_Z : List SliceD := []
theorem n5_Z_ok : ∀ s ∈ n5_Z, SliceProp true n5_R n5_T s := by simp [n5_Z]
def n5_C : List (Nat × List (Nat × Nat × Nat)) := []
def n5_t : Tabs := (n5_C.map (mkCut true n5_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_tp : TabsP true n5_R n5_T n5_t := mkTabsP (cutsGood n5_Z_ok (by decide +kernel)) (by decide +kernel)
def n5_PM : List Nat := [2,4]
def n5_QM : List Nat := [1,8]
def n5_C16 := toC16 n5_t.cuts
def n5_K16 := toC16 (n5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_cfg : DagCfg true n5_R n5_T n5_E n5_t 0 0 3 2 2 4 5 0xf n5_PM n5_QM n5_C16 n5_K16 := mkDagCfg n5_B n5_tp (by decide +kernel)
def n5_P : List (List Nat) := [[0]]
def n5_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def n5_d2_0 := decStates n5_I wBank 9 1 [0x3]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n5_l2_0 : LevelN true n5_T 2 n5_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n5_P 0 []) n5_cfg (LevelN_nil true n5_T 1) rfl rfl (by decide +kernel)
def n5_d2 : List (List Nat) := n5_d2_0
theorem n5_l2 : LevelN true n5_T 2 n5_d2 := n5_l2_0
set_option maxHeartbeats 0 in
theorem n5_L : LowN true n5_R n5_T 3 := lowSearch n5_B n5_l2 (by decide +kernel)

def n6_T : Nat := 0x6a6a6a6a6a6a6a6a
def n6_R : List Nat := [0,1,2]
def n6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
theorem n6_B : baseOK n6_T n6_R n6_E = true := by decide +kernel
def n6_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n6_Z_ok : ∀ s ∈ n6_Z, SliceProp true n6_R n6_T s := by
  simp only [n6_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n6_B n5_B n5_L (by decide +kernel)
def n6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n6_t : Tabs := (n6_C.map (mkCut true n6_Z),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_tp : TabsP true n6_R n6_T n6_t := mkTabsP (cutsGood n6_Z_ok (by decide +kernel)) (by decide +kernel)
def n6_PM : List Nat := [2,8,0x20,0x40]
def n6_QM : List Nat := [1,4,0x10,0x80]
def n6_C16 := toC16 n6_t.cuts
def n6_K16 := toC16 (n6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_cfg : DagCfg true n6_R n6_T n6_E n6_t 1 1 0xf 4 4 0x10 0x1111 0xffff n6_PM n6_QM n6_C16 n6_K16 := mkDagCfg n6_B n6_tp (by decide +kernel)
def n6_P : List (List Nat) := [[0]]
def n6_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n6_d3_0 := decStates n6_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n6_l3_0 : LevelN true n6_T 3 n6_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n6_P 2 [0x2e0]) n6_cfg (LevelN_nil true n6_T 2) rfl rfl (by decide +kernel)
def n6_d3 : List (List Nat) := n6_d3_0
theorem n6_l3 : LevelN true n6_T 3 n6_d3 := n6_l3_0
set_option maxHeartbeats 0 in
theorem n6_L : LowN true n6_R n6_T 4 := lowSearch n6_B n6_l3 (by decide +kernel)

def n7_T : Nat := 0x2828282828282828
def n7_R : List Nat := [0,1,2]
def n7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
theorem n7_B : baseOK n7_T n7_R n7_E = true := by decide +kernel
def n7_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n7_Z_ok : ∀ s ∈ n7_Z, SliceProp true n7_R n7_T s := by
  simp only [n7_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n7_B n5_B n5_L (by decide +kernel)
def n7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n7_t : Tabs := (n7_C.map (mkCut true n7_Z),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_tp : TabsP true n7_R n7_T n7_t := mkTabsP (cutsGood n7_Z_ok (by decide +kernel)) (by decide +kernel)
def n7_PM : List Nat := [8,0x20]
def n7_QM : List Nat := [1,2,4,0x10,0x40,0x80]
def n7_C16 := toC16 n7_t.cuts
def n7_K16 := toC16 (n7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_cfg : DagCfg true n7_R n7_T n7_E n7_t 1 1 0x3f 2 6 0x40 0x41 0xfff n7_PM n7_QM n7_C16 n7_K16 := mkDagCfg n7_B n7_tp (by decide +kernel)
def n7_P : List (List Nat) := [[0]]
def n7_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n7_d3_0 := decStates n7_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n7_l3_0 : LevelN true n7_T 3 n7_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n7_P 2 [0x1e0]) n7_cfg (LevelN_nil true n7_T 2) rfl rfl (by decide +kernel)
def n7_d3 : List (List Nat) := n7_d3_0
theorem n7_l3 : LevelN true n7_T 3 n7_d3 := n7_l3_0
set_option maxHeartbeats 0 in
theorem n7_L : LowN true n7_R n7_T 4 := lowSearch n7_B n7_l3 (by decide +kernel)

def n8_T : Nat := 0x2c2c2c2c2c2c2c2c
def n8_R : List Nat := [0,1,2]
def n8_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
theorem n8_B : baseOK n8_T n8_R n8_E = true := by decide +kernel
def n8_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n8_Z_ok : ∀ s ∈ n8_Z, SliceProp true n8_R n8_T s := by
  simp only [n8_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n8_B n5_B n5_L (by decide +kernel)
def n8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n8_t : Tabs := (n8_C.map (mkCut true n8_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_tp : TabsP true n8_R n8_T n8_t := mkTabsP (cutsGood n8_Z_ok (by decide +kernel)) (by decide +kernel)
def n8_PM : List Nat := [4,8,0x20]
def n8_QM : List Nat := [1,2,0x10,0x40,0x80]
def n8_C16 := toC16 n8_t.cuts
def n8_K16 := toC16 (n8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_cfg : DagCfg true n8_R n8_T n8_E n8_t 1 1 0x1f 3 5 0x20 0x421 0x7fff n8_PM n8_QM n8_C16 n8_K16 := mkDagCfg n8_B n8_tp (by decide +kernel)
def n8_P : List (List Nat) := [[0]]
def n8_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n8_d3_0 := decStates n8_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n8_l3_0 : LevelN true n8_T 3 n8_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n8_P 2 [0x1e0]) n8_cfg (LevelN_nil true n8_T 2) rfl rfl (by decide +kernel)
def n8_d3 : List (List Nat) := n8_d3_0
theorem n8_l3 : LevelN true n8_T 3 n8_d3 := n8_l3_0
set_option maxHeartbeats 0 in
theorem n8_L : LowN true n8_R n8_T 4 := lowSearch n8_B n8_l3 (by decide +kernel)

def n9_T : Nat := 0x28c828c828c828c8
def n9_R : List Nat := [0,1,2,3]
def n9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem n9_B : baseOK n9_T n9_R n9_E = true := by decide +kernel
def n9_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,3,[0,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaa00aa00aa00aa00,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n9_Z_ok : ∀ s ∈ n9_Z, SliceProp true n9_R n9_T s := by
  simp only [n9_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n9_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 5) n9_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 8) n9_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 2) n9_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n9_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 9) n9_B n5_B n5_L (by decide +kernel)
def n9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(0,[(2,1,2)]),(4,[]),(5,[])]
def n9_t : Tabs := (n9_C.map (mkCut true n9_Z),[],[[]],[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_tp : TabsP true n9_R n9_T n9_t := mkTabsP (cutsGood n9_Z_ok (by decide +kernel)) (by decide +kernel)
def n9_PM : List Nat := [8,0x40,0x80,0x800,0x2000]
def n9_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def n9_C16 := toC16 n9_t.cuts
def n9_K16 := toC16 (n9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_cfg : DagCfg true n9_R n9_T n9_E n9_t 7 7 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff n9_PM n9_QM n9_C16 n9_K16 := mkDagCfg n9_B n9_tp (by decide +kernel)
def n9_P : List (List Nat) := [[1,3,2,6,7,9,11,13,10,12,14,15,17,8,16,18],[19,20,21,22]]
def n9_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n9_d2_0 := decStates n9_I wBank 9 1 [0x3ad9aa530]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l2_0 : LevelN true n9_T 2 n9_d2_0 := levelStep_fast (nl := 0) (nx := []) (decHints n9_P 0 []) n9_cfg (LevelN_nil true n9_T 1) rfl rfl (by decide +kernel)
def n9_d2 : List (List Nat) := n9_d2_0
theorem n9_l2 : LevelN true n9_T 2 n9_d2 := n9_l2_0
def n9_x2 := toC16 n9_d2
set_option maxHeartbeats 0 in
theorem n9_len2 : 1 = n9_d2.length := by decide +kernel
def n9_d3_0 := decStates n9_I wBank 9 11 [0x5312f8f3ad9a5e32,0x1bad9a503180bad9,0x6b679197479d6652,0x499d65f263394095,0x180a04aeb52]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l3_0 : LevelN true n9_T 3 n9_d3_0 := levelStep_fast (nl := 1) (nx := n9_x2) (decHints n9_P 4 [0x4040]) n9_cfg n9_l2 n9_len2 rfl (by decide +kernel)
def n9_d3 : List (List Nat) := n9_d3_0
theorem n9_l3 : LevelN true n9_T 3 n9_d3 := n9_l3_0
def n9_x3 := toC16 n9_d3
set_option maxHeartbeats 0 in
theorem n9_len3 : 11 = n9_d3.length := by decide +kernel
def n9_d4_0 := decStates n9_I wBank 9 16 [0x7660f978799a5e2e,0x56cd2375b34acee3,0x3ada24e651f700fb,0x7280fbacce4ecf1f,0x204f017593bad984,0x1d66027759]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l4_0 : LevelN true n9_T 4 n9_d4_0 := levelStep_fast (nl := 11) (nx := n9_x3) (decHints n9_P 45 [0x40e010e32b0e040,0x7090606085222e,0x202503b60b0a0a7,0x1b781b]) n9_cfg n9_l3 n9_len3 rfl (by decide +kernel)
def n9_d4 : List (List Nat) := n9_d4_0
theorem n9_l4 : LevelN true n9_T 4 n9_d4 := n9_l4_0
def n9_x4 := toC16 n9_d4
set_option maxHeartbeats 0 in
theorem n9_len4 : 16 = n9_d4.length := by decide +kernel
def n9_d5_0 := decStates n9_I wBank 9 9 [0x18fb347cae3e9f1f,0x17758f99c7da23e6,0xe85dd6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l5_0 : LevelN true n9_T 5 n9_d5_0 := levelStep_fast (nl := 16) (nx := n9_x4) (decHints n9_P 118 [0x330e013e33e011,0x3e0111e34e010033,0x225114e02b44e033,0x221015e096010e08,0xa0055e30e00e1007,0xb0013e320b1220e1,0xb157e021b20e1213,0x22e0221b220b0614,0xe0908b7b6b5bce02,0xce0be22]) n9_cfg n9_l4 n9_len4 rfl (by decide +kernel)
def n9_d5 : List (List Nat) := n9_d5_0
theorem n9_l5 : LevelN true n9_T 5 n9_d5 := n9_l5_0
def n9_x5 := toC16 n9_d5
set_option maxHeartbeats 0 in
theorem n9_len5 : 9 = n9_d5.length := by decide +kernel
def n9_d6_0 := decStates n9_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n9_l6_0 : LevelN true n9_T 6 n9_d6_0 := levelStep_fast (nl := 9) (nx := n9_x5) (decHints n9_P 21 [0x2680051e32e02b04,0xb22a792]) n9_cfg n9_l5 n9_len5 rfl (by decide +kernel)
def n9_d6 : List (List Nat) := n9_d6_0
theorem n9_l6 : LevelN true n9_T 6 n9_d6 := n9_l6_0
set_option maxHeartbeats 0 in
theorem n9_L : LowN true n9_R n9_T 7 := lowSearch n9_B n9_l6 (by decide +kernel)

def n10_T : Nat := 0x1a1a1a1a1a1a1a1a
def n10_R : List Nat := [0,1,2]
def n10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
theorem n10_B : baseOK n10_T n10_R n10_E = true := by decide +kernel
def n10_Z : List SliceD := [(0x3333333333333333,3,[0,2],false)]
set_option maxHeartbeats 0 in
theorem n10_Z_ok : ∀ s ∈ n10_Z, SliceProp true n10_R n10_T s := by
  simp only [n10_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n10_B n5_B n5_L (by decide +kernel)
def n10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n10_t : Tabs := (n10_C.map (mkCut true n10_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_tp : TabsP true n10_R n10_T n10_t := mkTabsP (cutsGood n10_Z_ok (by decide +kernel)) (by decide +kernel)
def n10_PM : List Nat := [2,8,0x10]
def n10_QM : List Nat := [1,4,0x20,0x40,0x80]
def n10_C16 := toC16 n10_t.cuts
def n10_K16 := toC16 (n10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_cfg : DagCfg true n10_R n10_T n10_E n10_t 1 1 0x1f 3 5 0x20 0x421 0x7fff n10_PM n10_QM n10_C16 n10_K16 := mkDagCfg n10_B n10_tp (by decide +kernel)
def n10_P : List (List Nat) := [[0]]
def n10_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n10_d3_0 := decStates n10_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n10_l3_0 : LevelN true n10_T 3 n10_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n10_P 2 [0x1e0]) n10_cfg (LevelN_nil true n10_T 2) rfl rfl (by decide +kernel)
def n10_d3 : List (List Nat) := n10_d3_0
theorem n10_l3 : LevelN true n10_T 3 n10_d3 := n10_l3_0
set_option maxHeartbeats 0 in
theorem n10_L : LowN true n10_R n10_T 4 := lowSearch n10_B n10_l3 (by decide +kernel)

def n11_T : Nat := 0x3e3e3e3e3e3e3e3e
def n11_R : List Nat := [0,1,2]
def n11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n11_B : baseOK n11_T n11_R n11_E = true := by decide +kernel
def n11_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n11_Z_ok : ∀ s ∈ n11_Z, SliceProp true n11_R n11_T s := by
  simp only [n11_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n11_B n5_B n5_L (by decide +kernel)
def n11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n11_t : Tabs := (n11_C.map (mkCut true n11_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_tp : TabsP true n11_R n11_T n11_t := mkTabsP (cutsGood n11_Z_ok (by decide +kernel)) (by decide +kernel)
def n11_PM : List Nat := [2,4,8,0x10,0x20]
def n11_QM : List Nat := [1,0x40,0x80]
def n11_C16 := toC16 n11_t.cuts
def n11_K16 := toC16 (n11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_cfg : DagCfg true n11_R n11_T n11_E n11_t 1 1 7 5 3 8 0x1249 0x7fff n11_PM n11_QM n11_C16 n11_K16 := mkDagCfg n11_B n11_tp (by decide +kernel)
def n11_P : List (List Nat) := [[0]]
def n11_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n11_d3_0 := decStates n11_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n11_l3_0 : LevelN true n11_T 3 n11_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n11_P 2 [0x1e0]) n11_cfg (LevelN_nil true n11_T 2) rfl rfl (by decide +kernel)
def n11_d3 : List (List Nat) := n11_d3_0
theorem n11_l3 : LevelN true n11_T 3 n11_d3 := n11_l3_0
set_option maxHeartbeats 0 in
theorem n11_L : LowN true n11_R n11_T 4 := lowSearch n11_B n11_l3 (by decide +kernel)

def n12_T : Nat := 0x1ab81ab81ab81ab8
def n12_R : List Nat := [0,1,2,3]
def n12_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem n12_B : baseOK n12_T n12_R n12_E = true := by decide +kernel
def n12_Z : List SliceD := [(0x2222222222222222,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xff00ff00ff00ff,3,[0,2,1],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x3300330033003300,3,[0,2],false),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem n12_Z_ok : ∀ s ∈ n12_Z, SliceProp true n12_R n12_T s := by
  simp only [n12_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n12_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 8) n12_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n12_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n12_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 8) n12_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 4) n12_B n1_B n1_L (by decide +kernel)
def n12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(2,[])]
def n12_t : Tabs := (n12_C.map (mkCut true n12_Z),[],[[]],[3,4,5,7,9,11,12],[0,1,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_tp : TabsP true n12_R n12_T n12_t := mkTabsP (cutsGood n12_Z_ok (by decide +kernel)) (by decide +kernel)
def n12_PM : List Nat := [8,0x10,0x20,0x80,0x200,0x800,0x1000]
def n12_QM : List Nat := [1,2,4,0x40,0x100,0x400,0x2000,0x4000,0x8000]
def n12_C16 := toC16 n12_t.cuts
def n12_K16 := toC16 (n12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_cfg : DagCfg true n12_R n12_T n12_E n12_t 8 8 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff n12_PM n12_QM n12_C16 n12_K16 := mkDagCfg n12_B n12_tp (by decide +kernel)
def n12_P : List (List Nat) := [[0,5,3,6,8,9,10,11,12,13,14,15,16,17]]
def n12_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n12_d3_0 := decStates n12_I wBank 9 2 [0xe858aa4d1d08225]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l3_0 : LevelN true n12_T 3 n12_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n12_P 1 [0x0]) n12_cfg (LevelN_nil true n12_T 2) rfl rfl (by decide +kernel)
def n12_d3 : List (List Nat) := n12_d3_0
theorem n12_l3 : LevelN true n12_T 3 n12_d3 := n12_l3_0
def n12_x3 := toC16 n12_d3
set_option maxHeartbeats 0 in
theorem n12_len3 : 2 = n12_d3.length := by decide +kernel
def n12_d4_0 := decStates n12_I wBank 9 10 [0x7740eb9c75cea22d,0x7ca927742a495043,0x28c7c9e3ea94113b,0xe21d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l4_0 : LevelN true n12_T 4 n12_d4_0 := levelStep_fast (nl := 2) (nx := n12_x3) (decHints n12_P 25 [0x421e10121e0110e0,0x331220204205]) n12_cfg n12_l3 n12_len3 rfl (by decide +kernel)
def n12_d4 : List (List Nat) := n12_d4_0
theorem n12_l4 : LevelN true n12_T 4 n12_d4 := n12_l4_0
def n12_x4 := toC16 n12_d4
set_option maxHeartbeats 0 in
theorem n12_len4 : 10 = n12_d4.length := by decide +kernel
def n12_d5_0 := decStates n12_I wBank 9 9 [0x48baa47c9c3ea21f,0x1f318fc1c7c642ea,0x1447dd6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l5_0 : LevelN true n12_T 5 n12_d5_0 := levelStep_fast (nl := 10) (nx := n12_x4) (decHints n12_P 112 [0x30021123e0504033,0x3e03321124e032e0,0x4e073321e06020e1,0xe0801e121122e011,0x5e12e01ce0a2920,0x31e03e10e30303fe,0x20b023e133e04e13,0x221b001e20e38e12,0x20e30e10e23e12b1]) n12_cfg n12_l4 n12_len4 rfl (by decide +kernel)
def n12_d5 : List (List Nat) := n12_d5_0
theorem n12_l5 : LevelN true n12_T 5 n12_d5 := n12_l5_0
def n12_x5 := toC16 n12_d5
set_option maxHeartbeats 0 in
theorem n12_len5 : 9 = n12_d5.length := by decide +kernel
def n12_d6_0 := decStates n12_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n12_l6_0 : LevelN true n12_T 6 n12_d6_0 := levelStep_fast (nl := 9) (nx := n12_x5) (decHints n12_P 22 [0x9008117605041e0,0x1b110b1e1a]) n12_cfg n12_l5 n12_len5 rfl (by decide +kernel)
def n12_d6 : List (List Nat) := n12_d6_0
theorem n12_l6 : LevelN true n12_T 6 n12_d6 := n12_l6_0
set_option maxHeartbeats 0 in
theorem n12_L : LowN true n12_R n12_T 7 := lowSearch n12_B n12_l6 (by decide +kernel)

def n13_T : Nat := 0x2c802c802c802c8
def n13_R : List Nat := [0,1,2,3]
def n13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n13_B : baseOK n13_T n13_R n13_E = true := by decide +kernel
def n13_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
set_option maxHeartbeats 0 in
theorem n13_Z_ok : ∀ s ∈ n13_Z, SliceProp true n13_R n13_T s := by
  simp only [n13_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 1) n13_B n10_B n10_L (by decide +kernel)
  · exact mkSlice (w := 0) n13_B n7_B n7_L (by decide +kernel)
def n13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n13_t : Tabs := (n13_C.map (mkCut true n13_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_tp : TabsP true n13_R n13_T n13_t := mkTabsP (cutsGood n13_Z_ok (by decide +kernel)) (by decide +kernel)
def n13_PM : List Nat := [8,0x40,0x80,0x200]
def n13_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n13_C16 := toC16 n13_t.cuts
def n13_K16 := toC16 (n13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_cfg : DagCfg true n13_R n13_T n13_E n13_t 2 2 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff n13_PM n13_QM n13_C16 n13_K16 := mkDagCfg n13_B n13_tp (by decide +kernel)
def n13_P : List (List Nat) := [[1,0,2,3,4,5,6]]
def n13_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n13_d3_0 := decStates n13_I wBank 9 5 [0x18dac47a0a365b1e,0x19c6e4a5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l3_0 : LevelN true n13_T 3 n13_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n13_P 0 []) n13_cfg (LevelN_nil true n13_T 2) rfl rfl (by decide +kernel)
def n13_d3 : List (List Nat) := n13_d3_0
theorem n13_l3 : LevelN true n13_T 3 n13_d3 := n13_l3_0
def n13_x3 := toC16 n13_d3
set_option maxHeartbeats 0 in
theorem n13_len3 : 5 = n13_d3.length := by decide +kernel
def n13_d4_0 := decStates n13_I wBank 9 4 [0x38f8dc7e583ed11f,0x6]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l4_0 : LevelN true n13_T 4 n13_d4_0 := levelStep_fast (nl := 5) (nx := n13_x3) (decHints n13_P 10 [0x6650140321]) n13_cfg n13_l3 n13_len3 rfl (by decide +kernel)
def n13_d4 : List (List Nat) := n13_d4_0
theorem n13_l4 : LevelN true n13_T 4 n13_d4 := n13_l4_0
def n13_x4 := toC16 n13_d4
set_option maxHeartbeats 0 in
theorem n13_len4 : 4 = n13_d4.length := by decide +kernel
def n13_d5_0 := decStates n13_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n13_l5_0 : LevelN true n13_T 5 n13_d5_0 := levelStep_fast (nl := 4) (nx := n13_x4) (decHints n13_P 14 [0x54321e01e1005e1,0x1e]) n13_cfg n13_l4 n13_len4 rfl (by decide +kernel)
def n13_d5 : List (List Nat) := n13_d5_0
theorem n13_l5 : LevelN true n13_T 5 n13_d5 := n13_l5_0
set_option maxHeartbeats 0 in
theorem n13_L : LowN true n13_R n13_T 6 := lowSearch n13_B n13_l5 (by decide +kernel)

def n14_T : Nat := 0xefa0efa0efa0efa
def n14_R : List Nat := [0,1,2,3]
def n14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n14_B : baseOK n14_T n14_R n14_E = true := by decide +kernel
def n14_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n14_Z_ok : ∀ s ∈ n14_Z, SliceProp true n14_R n14_T s := by
  simp only [n14_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n14_B n8_B n8_L (by decide +kernel)
def n14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n14_t : Tabs := (n14_C.map (mkCut true n14_Z),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_tp : TabsP true n14_R n14_T n14_t := mkTabsP (cutsGood n14_Z_ok (by decide +kernel)) (by decide +kernel)
def n14_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800]
def n14_QM : List Nat := [1,4,0x100,0x1000,0x2000,0x4000,0x8000]
def n14_C16 := toC16 n14_t.cuts
def n14_K16 := toC16 (n14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_cfg : DagCfg true n14_R n14_T n14_E n14_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff n14_PM n14_QM n14_C16 n14_K16 := mkDagCfg n14_B n14_tp (by decide +kernel)
def n14_P : List (List Nat) := [[0]]
def n14_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n14_d4_0 := decStates n14_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n14_l4_0 : LevelN true n14_T 4 n14_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n14_P 2 [0x5e0]) n14_cfg (LevelN_nil true n14_T 3) rfl rfl (by decide +kernel)
def n14_d4 : List (List Nat) := n14_d4_0
theorem n14_l4 : LevelN true n14_T 4 n14_d4 := n14_l4_0
set_option maxHeartbeats 0 in
theorem n14_L : LowN true n14_R n14_T 5 := lowSearch n14_B n14_l4 (by decide +kernel)

def n15_T : Nat := 0x2ce02ce02ce02ce
def n15_R : List Nat := [0,1,2,3]
def n15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
theorem n15_B : baseOK n15_T n15_R n15_E = true := by decide +kernel
def n15_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true)]
set_option maxHeartbeats 0 in
theorem n15_Z_ok : ∀ s ∈ n15_Z, SliceProp true n15_R n15_T s := by
  simp only [n15_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 1) n15_B n1_B n1_L (by decide +kernel)
def n15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n15_t : Tabs := (n15_C.map (mkCut true n15_Z),[],[[]],[1,2,3,6,7,9],[0,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_tp : TabsP true n15_R n15_T n15_t := mkTabsP (cutsGood n15_Z_ok (by decide +kernel)) (by decide +kernel)
def n15_PM : List Nat := [2,4,8,0x40,0x80,0x200]
def n15_QM : List Nat := [1,0x10,0x20,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def n15_C16 := toC16 n15_t.cuts
def n15_K16 := toC16 (n15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_cfg : DagCfg true n15_R n15_T n15_E n15_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff n15_PM n15_QM n15_C16 n15_K16 := mkDagCfg n15_B n15_tp (by decide +kernel)
def n15_P : List (List Nat) := [[0]]
def n15_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n15_d3_0 := decStates n15_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n15_l3_0 : LevelN true n15_T 3 n15_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n15_P 1 [0x0]) n15_cfg (LevelN_nil true n15_T 2) rfl rfl (by decide +kernel)
def n15_d3 : List (List Nat) := n15_d3_0
theorem n15_l3 : LevelN true n15_T 3 n15_d3 := n15_l3_0
set_option maxHeartbeats 0 in
theorem n15_L : LowN true n15_R n15_T 4 := lowSearch n15_B n15_l3 (by decide +kernel)

def n16_T : Nat := 0x2c8cec002c8cec0
def n16_R : List Nat := [0,1,2,3,4]
def n16_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9),(4,3,19)]
theorem n16_B : baseOK n16_T n16_R n16_E = true := by decide +kernel
def n16_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,7,[0,3,1,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xcccccccccccccccc,5,[2,0,3,4],false),(0xaaaa0000aaaa,3,[1,3,2],false),(0x8888888888888888,4,[2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0xaa00aa00aa00aa00,3,[4,2,1],true),(0xff00ff00ff00ff00,4,[0,1,2,4],false)]
set_option maxHeartbeats 0 in
theorem n16_Z_ok : ∀ s ∈ n16_Z, SliceProp true n16_R n16_T s := by
  simp only [n16_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n16_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 1) n16_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 0) n16_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 16) n16_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 2) n16_B n14_B n14_L (by decide +kernel)
  · exact mkSlice (w := 1) n16_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 3) n16_B n11_B n11_L (by decide +kernel)
  · exact mkSlice (w := 2) n16_B n8_B n8_L (by decide +kernel)
  · exact mkSlice (w := 2) n16_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 9) n16_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 8) n16_B n15_B n15_L (by decide +kernel)
def n16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3),(0,1,2),(2,0,5)]),(1,[(2,0,3)]),(2,[]),(1,[(0,0,2),(1,4,1)]),(0,[(0,1,2),(2,0,4)]),(1,[(0,0,2),(2,4,3)]),(1,[(0,0,3)]),(0,[(2,2,3),(0,1,2),(2,0,5)]),(3,[(0,1,3),(2,0,4)]),(4,[(2,1,2)]),(0,[(0,1,2),(1,0,4)]),(0,[(0,1,2),(2,4,3)]),(1,[(0,0,3),(0,0,2),(1,5,1)]),(1,[(2,0,3),(0,0,2),(1,5,1)]),(0,[(0,1,2),(1,1,2)]),(3,[(0,1,3),(1,4,2)]),(0,[(0,2,3),(0,1,2)]),(4,[(1,0,2)]),(1,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(2,1,3),(3,1,3)]),(3,[(1,1,3),(0,4,0)]),(9,[]),(3,[(0,1,3)]),(0,[(0,2,3),(0,1,3),(2,2,5)]),(0,[(0,2,3),(3,1,3),(2,2,5)]),(0,[(0,2,3),(1,1,4),(0,5,0)]),(1,[(0,0,2)]),(4,[]),(1,[(2,0,2)]),(0,[(3,1,2)]),(1,[(2,0,2),(0,0,2)]),(0,[(3,1,2),(0,1,2)]),(0,[(0,1,2)]),(1,[(0,0,2),(0,4,3)]),(0,[(0,1,2),(0,4,3)]),(1,[(0,2,3),(2,0,4)]),(1,[(0,0,3),(2,2,4)]),(0,[(0,1,2),(2,3,4)]),(1,[(1,0,2),(0,0,2)]),(3,[]),(0,[(0,1,3)]),(3,[(3,1,3)]),(0,[(3,1,3)]),(10,[]),(3,[(1,1,3),(2,4,2)]),(3,[(2,1,3)]),(3,[(1,1,3)]),(0,[(3,1,2),(0,4,3)]),(0,[(3,1,2),(2,3,4)]),(1,[(0,0,3),(1,4,2)]),(0,[(0,2,3),(1,4,1)]),(0,[(0,2,3),(2,1,4)]),(0,[(0,2,3),(0,1,3)]),(0,[(0,2,3),(3,1,3)]),(0,[(0,2,3),(0,1,4)]),(0,[(0,2,3),(3,1,4)]),(0,[(0,1,3),(2,2,4)]),(0,[(0,1,3),(3,1,3)]),(1,[(3,2,3),(2,0,4)]),(0,[(3,1,3),(2,2,4)]),(0,[]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[(0,2,3)]),(1,[(3,2,3)])]
def n16_t : Tabs := (n16_C.map (mkCut true n16_Z),[],[[]],[6,7,9,10,11,14,15,19,22,23,25],[0,1,2,3,4,5,8,12,13,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_tp : TabsP true n16_R n16_T n16_t := mkTabsP (cutsGood n16_Z_ok (by decide +kernel)) (by decide +kernel)
def n16_PM : List Nat := [0x40,0x80,0x200,0x400,0x800,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000]
def n16_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x1000,0x2000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def n16_C16 := toC16 n16_t.cuts
def n16_K16 := toC16 (n16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_cfg : DagCfg true n16_R n16_T n16_E n16_t 69 69 0x1fffff 11 21 0x200000 0x40000200001000008000040000200001000008000040000200001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n16_PM n16_QM n16_C16 n16_K16 := mkDagCfg n16_B n16_tp (by decide +kernel)
def n16_P : List (List Nat) := [[19,21,26,20,47,43,49,9,45,4,22,50,69,3,15,36],[71,72,8,70,75,76,6,40,77,85,86,87,90,92,93,30],[55,65,73,74,79,80,81,84,91,117,32,38,44,46,53,58],[78,82,83,89,94,106,41,54,60,95,96,97,101,104,133,0],[23,24,33,35,39,51,56,57,59,61,63,64,68,88,98,100],[102,107,110,111,112,113,114,115,116,118,119,120,124,125,126,127],[135,137,1,7,12,13,18,27,28,34,52,62,66,67,99,103],[105,108,109,123,130,134,5,10,11,16,25,29,48,121,122,128],[129,131,132,136,138,139,140,141]]
def n16_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n16_d3_0 := decStates n16_I wBank 9 1 [0x168704c]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l3_0 : LevelN true n16_T 3 n16_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n16_P 0 []) n16_cfg (LevelN_nil true n16_T 2) rfl rfl (by decide +kernel)
def n16_d3 : List (List Nat) := n16_d3_0
theorem n16_l3 : LevelN true n16_T 3 n16_d3 := n16_l3_0
def n16_x3 := toC16 n16_d3
set_option maxHeartbeats 0 in
theorem n16_len3 : 1 = n16_d3.length := by decide +kernel
def n16_d4_0 := decStates n16_I wBank 9 27 [0x354b66a2d8dc3e6c,0xe0b9052d87cd505,0x1c8b65c8216cb45b,0x414b85a828dc3e69,0x16a0a722cc147059,0x1aa0ad5241a89030,0x16a0a4a2d414901f,0x164b90424968ca5c,0x348b46c39130b272,0x2c09d046a924d4d5,0x1356068271cc5ed0,0x1689d082d139a438,0x3f07cd0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l4_0 : LevelN true n16_T 4 n16_d4_0 := levelStep_fast (nl := 1) (nx := n16_x3) (decHints n16_P 5 [0x1b31b1b40f]) n16_cfg n16_l3 n16_len3 rfl (by decide +kernel)
def n16_d4 : List (List Nat) := n16_d4_0
theorem n16_l4 : LevelN true n16_T 4 n16_d4 := n16_l4_0
def n16_x4 := toC16 n16_d4
set_option maxHeartbeats 0 in
theorem n16_len4 : 27 = n16_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n16_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 27) (nx := n16_x4) hs n16_cfg n16_l4 n16_len4 rfl
def n16_d5_0 := decStates n16_I wBank 9 48 [0x16c6e5e6896c6e7c,0x414b65a82b44b67a,0x1f0ea5b2f340b65e,0x355a25b374b1a25b,0x390b65e6896c3e6e,0x139aa5b27354b65e,0x104bd082d978b61f,0x3446e6d828dcb65b,0xdcf2d11b87cdad5,0x16e0ad1241ea0ad1,0x344f3053a96e0ad0,0x1ae0ad5689ae5905,0x16e0a482d415a21f,0x35497056a96e0a30,0x416065b8287c9705,0x16e11052dc149a5b,0xe0bad12e17a0a41,0x344d05782344b6d1,0x344e45d820ecb83e,0x344cf2b6895ce43d,0x179aad13419e56d5,0xdcaf082996e10b1,0x68]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_0 : LevelN true n16_T 5 n16_d5_0 := n16_g5 (decHints n16_P 115 [0x3f5b8b2b2b92b1b7,0xb340f8b08c97c6bb,0x7b40f40f7b82f5b1,0xb6b71b782f82f72e,0x2b99c3f179b1b209,0xf18b92f5dd3fdbab,0xac9c92b2b19b5ba2,0x3bac92f3b9c199bc,0xb3b10e3be3fe3f3b,0xdb16d2b9b1bca2f3,0xe17c0db6b07dab33,0x5d8c33b0cc00ea00,0x50f0ea11fb13eb1]) (by decide +kernel)
def n16_d5_1 := decStates n16_I wBank 9 25 [0x1a06e6795b546e67,0x19c705d6f1a09ed5,0x1049eb01f355605e,0x354704d6a8e09e68,0x139aad226b55a44f,0x3409f046a92daa5c,0x2c09d2b6aac0dd2b,0x1a06c4f959a09ed5,0x13c703627904704f,0x168bc5a2097a10d2,0x1a4d0279687cd2]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l5_1 : LevelN true n16_T 5 n16_d5_1 := n16_g5 (decHints n16_P 73 [0x42eaf3f60f050faa,0x2f000ec2f0e01e24,0xed2f0c0aa0c2fc,0xf07b7ba0d2fd2f0e,0x4fdc01c8d3b3b21,0xeadc8d60f60f04f,0xc2c23c2c22c21cdc,0xb3c2eaed0c7b9d03,0x2c29d7]) (by decide +kernel)
def n16_d5 : List (List Nat) := (n16_d5_0 ++ n16_d5_1)
theorem n16_l5 : LevelN true n16_T 5 n16_d5 := (LevelN_append n16_l5_0 n16_l5_1)
def n16_x5 := toC16 n16_d5
set_option maxHeartbeats 0 in
theorem n16_len5 : 73 = n16_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n16_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 73) (nx := n16_x5) hs n16_cfg n16_l5 n16_len5 rfl
def n16_d6_0 := decStates n16_I wBank 9 48 [0xdcbe5b1f344b65e,0x415a25b688dcbad1,0x3407ed16817e0a3b,0x344ba751fb44ea5f,0x355a24f6ab44bf2c,0x17e10d12fb443e4f,0x17ca63b588f9a241,0xfe522f948fe5908,0x176443f910dcbe36,0xdc9ed51b97cce37,0x4206e5f1b87c9ed5,0x420ce5f6f0bdbc3f,0xfe56d52f99c825f,0x13cd03f6a9a0bf2b,0x3409ed52093e10d5,0x3546c4f95b549ed5,0x3507f231fb54d04f,0xfe10382fcaa105f,0x38]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l6_0 : LevelN true n16_T 6 n16_d6_0 := n16_g6 (decHints n16_P 756 [0xb95b98b1baa990e3,0xb78c7b7b7c771e96,0x2e92ea99dbab71b9,0x2e95d7b7ba4c4c33,0x97bc7b7bac9c78b7,0xcc8b337d7b7b6d5e,0xf1be2f2e1fbeb1e1,0x80f0ce2fe2f80f80,0x6b5b2e2b80f80f11,0x1cc0c2b2b21f2b2b,0x10cdc11c3b3b8d2e,0xe2b9d5e2b14b3c2c,0xd1cc14b4bed4b4b6,0xe4b131f3b3b00ff,0x3b10f41f3b3b33f1,0x20f27c043f351f3b,0x31e020d8dad153f,0xd0060e00d0061f0,0xe0d20e0801e0d63f,0x2e020bd1c8c02021,0xbd0e020e81ebd0e2,0xdc1e19b320bdbd20,0x9c03e471f173f0e1,0xad81f02201fd00e2,0x55033133acab2e32,0x223e100f12c11eb0,0xe20e1eb1e1a1f91f,0x33133bcdb2e32214,0x1fb5e131f13c11fb,0x880e21d10f6d00e,0x1202d51f7d0820f1,0x60fb1f5e106fe37e,0x1f02fe304fe1460f,0x1f1d0b1f414f14fc,0xe0b5e1de311206c,0x4fe37e10e00b0b00,0xea0f23e00b405e10,0xfa0f60a0f000e41,0x64e0f2ff2f44244a,0x13e40e65ef2f600e,0x50f50f1e140e171f,0x1e36d1f4022000e6,0xfec66336e1eb0550,0x1e36614e62e1ebe1,0x1fb10e310e34e1fb,0x1e19e312e0440b3e,0x119e308803e180e2,0xe1f1f0801e100fe3,0x24f02202f701e22,0xacdcd0220e00b80e,0xe0b481f2e3d34f4,0xe0b0e41ecd0b3d7,0x80e02202e0b114,0xe01e5c880b0b1ecb,0xbcb5c5c11f1f0e80,0x3f885c88cbd1fadc,0xfb0f22e0b0f1e08,0x2f0700441e010e0b,0xe0222eb0f0022f01,0xf42f32f0771e0114,0xe022c0fc0f221ec0,0x30e0c0fc0f83f0,0x2f12f0e04d1e044f,0x2cb01e4d54f4d002,0xd4d4d0093f04d4d2,0xb2e3d74f64facdc,0xf30fcb30f093f00b,0x6e00ecd11275ec91,0xf3d01ed0f42f32f,0xfd0fa3f0e066d0fd,0xc57723d30f1ecbd0,0xc5c885c0ecb001e5,0x1e1fa1fa3f030f05,0xe312e33e65e1be31,0x2062e03e11e23e13,0x1e90f52f0e0207,0x3e684f660b0b1edd,0xddd90f90fdd0e90f,0x6622f012f02f20fd,0x52f61edd]) (by decide +kernel)
def n16_d6_1 := decStates n16_I wBank 9 4 [0x17dbe412fc20824f,0x690fda441]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l6_1 : LevelN true n16_T 6 n16_d6_1 := n16_g6 (decHints n16_P 58 [0xe0f222ee0f62f0e0,0x22e0fe0f52f0e0f,0x94f062f00720020,0x3fb4fa4f2e03f02,0xe21ef0f00f0f03f,0x42f032f443e2c4f7,0x262ff0ff0f22]) (by decide +kernel)
def n16_d6 : List (List Nat) := (n16_d6_0 ++ n16_d6_1)
theorem n16_l6 : LevelN true n16_T 6 n16_d6 := (LevelN_append n16_l6_0 n16_l6_1)
def n16_x6 := toC16 n16_d6
set_option maxHeartbeats 0 in
theorem n16_len6 : 52 = n16_d6.length := by decide +kernel
def n16_d7_0 := decStates n16_I wBank 9 10 [0xfc6e3f960fda23f,0x7c5ed517b547e67,0x823f840fcd43f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l7_0 : LevelN true n16_T 7 n16_d7_0 := levelStep_fast (nl := 52) (nx := n16_x6) (decHints n16_P 318 [0x4b4b7e4c8b1b5e4c,0x7c0e4bfc6b5b7e4c,0x2ab9b0e13e4b8c4b,0x16b5b9c3e15ddb1e,0xd6e4b116d22bcac1,0x4e3eb4e37e1cc227,0xe14b02fe19c7e3bb,0x40b0b0c1fc2e1fb4,0xfc11551e18d21f11,0xe15e70f4c6b5b5e,0xf5efc2cdc1e61c4,0x16b5b1e17efc70f7,0xf11fd66ed9d3c1e,0xc4e1be346600f6e7,0x133f31f1e1551e14,0x841fbe13c00fe37e,0x9ebb6c6cdebb10f8,0x43f51fab05e6c0e2,0xd1ac4e153f20f1c0,0xad08e6c113e50e19,0xbb6c6c9ebb61f2e5,0xf73f63f1e6c0e51e,0xc11ed1bc1e181f71,0x5e72f5e5bb5e50e6,0x6d1e11e72f13f13f,0x5e1be30e13f11fd1,0x1bbbb11a1f0e191f,0x3f1e55e1204fe37e,0x1d00fe23f1d1d5e2,0xd1fc1f1b1fab01e,0xe5ad041f00f0c7d1,0xc4e5ec1e502fe1d1,0xf101e1f1c05e11fe,0xf5ec1e55e2d02ff1,0xe2d5e11f2d2d5e11,0xd1e561f010f44cc1,0x2e5ec07e2]) n16_cfg n16_l6 n16_len6 rfl (by decide +kernel)
def n16_d7 : List (List Nat) := n16_d7_0
theorem n16_l7 : LevelN true n16_T 7 n16_d7 := n16_l7_0
def n16_x7 := toC16 n16_d7
set_option maxHeartbeats 0 in
theorem n16_len7 : 10 = n16_d7.length := by decide +kernel
def n16_d8_0 := decStates n16_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n16_l8_0 : LevelN true n16_T 8 n16_d8_0 := levelStep_fast (nl := 10) (nx := n16_x7) (decHints n16_P 24 [0x5eb2f01f01f5eb2f,0xc7c6b5b8b1b1e01f,0x55db5e01fab9b558,0x5d]) n16_cfg n16_l7 n16_len7 rfl (by decide +kernel)
def n16_d8 : List (List Nat) := n16_d8_0
theorem n16_l8 : LevelN true n16_T 8 n16_d8 := n16_l8_0
set_option maxHeartbeats 0 in
theorem n16_L : LowN true n16_R n16_T 9 := lowSearch n16_B n16_l8 (by decide +kernel)

def n17_T : Nat := 0x8afa8afa8afa8afa
def n17_R : List Nat := [0,1,2,3]
def n17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
theorem n17_B : baseOK n17_T n17_R n17_E = true := by decide +kernel
def n17_Z : List SliceD := []
theorem n17_Z_ok : ∀ s ∈ n17_Z, SliceProp true n17_R n17_T s := by simp [n17_Z]
def n17_C : List (Nat × List (Nat × Nat × Nat)) := []
def n17_t : Tabs := (n17_C.map (mkCut true n17_Z),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_tp : TabsP true n17_R n17_T n17_t := mkTabsP (cutsGood n17_Z_ok (by decide +kernel)) (by decide +kernel)
def n17_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x800,0x8000]
def n17_QM : List Nat := [1,4,0x100,0x400,0x1000,0x2000,0x4000]
def n17_C16 := toC16 n17_t.cuts
def n17_K16 := toC16 (n17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_cfg : DagCfg true n17_R n17_T n17_E n17_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff n17_PM n17_QM n17_C16 n17_K16 := mkDagCfg n17_B n17_tp (by decide +kernel)
def n17_P : List (List Nat) := [[0]]
def n17_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n17_d3_0 := decStates n17_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n17_l3_0 : LevelN true n17_T 3 n17_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n17_P 0 []) n17_cfg (LevelN_nil true n17_T 2) rfl rfl (by decide +kernel)
def n17_d3 : List (List Nat) := n17_d3_0
theorem n17_l3 : LevelN true n17_T 3 n17_d3 := n17_l3_0
set_option maxHeartbeats 0 in
theorem n17_L : LowN true n17_R n17_T 4 := lowSearch n17_B n17_l3 (by decide +kernel)

def n18_T : Nat := 0x88a8f8a888a8f8a8
def n18_R : List Nat := [0,1,2,3,4]
def n18_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,4,12),(4,12,28)]
theorem n18_B : baseOK n18_T n18_R n18_E = true := by decide +kernel
def n18_Z : List SliceD := [(0x3333333333333333,4,[2,0,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0xffff0000ffff,4,[0,2,3,1],false)]
set_option maxHeartbeats 0 in
theorem n18_Z_ok : ∀ s ∈ n18_Z, SliceProp true n18_R n18_T s := by
  simp only [n18_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl
  · exact mkSlice (w := 0) n18_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n18_B n17_B n17_L (by decide +kernel)
  · exact mkSlice (w := 0) n18_B n4_B n4_L (by decide +kernel)
def n18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
def n18_t : Tabs := (n18_C.map (mkCut true n18_Z),[],[[]],[3,5,7,11,12,13,14,15,19,21,23,27,31],[0,1,2,4,6,8,9,10,16,17,18,20,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_tp : TabsP true n18_R n18_T n18_t := mkTabsP (cutsGood n18_Z_ok (by decide +kernel)) (by decide +kernel)
def n18_PM : List Nat := [8,0x20,0x80,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x80000000]
def n18_QM : List Nat := [1,2,4,0x10,0x40,0x100,0x200,0x400,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n18_C16 := toC16 n18_t.cuts
def n18_K16 := toC16 (n18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_cfg : DagCfg true n18_R n18_T n18_E n18_t 3 3 0x7ffff 13 19 0x80000 0x1000020000400008000100002000040000800010000200004000080001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n18_PM n18_QM n18_C16 n18_K16 := mkDagCfg n18_B n18_tp (by decide +kernel)
def n18_P : List (List Nat) := [[0,1,2,3,4]]
def n18_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n18_d4_0 := decStates n18_I wBank 9 2 [0x148bcae3d]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l4_0 : LevelN true n18_T 4 n18_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n18_P 0 []) n18_cfg (LevelN_nil true n18_T 3) rfl rfl (by decide +kernel)
def n18_d4 : List (List Nat) := n18_d4_0
theorem n18_l4 : LevelN true n18_T 4 n18_d4 := n18_l4_0
def n18_x4 := toC16 n18_d4
set_option maxHeartbeats 0 in
theorem n18_len4 : 2 = n18_d4.length := by decide +kernel
def n18_d5_0 := decStates n18_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n18_l5_0 : LevelN true n18_T 5 n18_d5_0 := levelStep_fast (nl := 2) (nx := n18_x4) (decHints n18_P 6 [0x421e130]) n18_cfg n18_l4 n18_len4 rfl (by decide +kernel)
def n18_d5 : List (List Nat) := n18_d5_0
theorem n18_l5 : LevelN true n18_T 5 n18_d5 := n18_l5_0
set_option maxHeartbeats 0 in
theorem n18_L : LowN true n18_R n18_T 6 := lowSearch n18_B n18_l5 (by decide +kernel)

def n19_T : Nat := 0xaac0aac0aac0aac0
def n19_R : List Nat := [0,1,2,3]
def n19_E : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
theorem n19_B : baseOK n19_T n19_R n19_E = true := by decide +kernel
def n19_Z : List SliceD := [(0xcccccccccccccccc,3,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n19_Z_ok : ∀ s ∈ n19_Z, SliceProp true n19_R n19_T s := by
  simp only [n19_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 2) n19_B n1_B n1_L (by decide +kernel)
def n19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n19_t : Tabs := (n19_C.map (mkCut true n19_Z),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_tp : TabsP true n19_R n19_T n19_t := mkTabsP (cutsGood n19_Z_ok (by decide +kernel)) (by decide +kernel)
def n19_PM : List Nat := [0x40,0x80,0x200,0x800,0x2000,0x8000]
def n19_QM : List Nat := [1,2,4,8,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n19_C16 := toC16 n19_t.cuts
def n19_K16 := toC16 (n19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_cfg : DagCfg true n19_R n19_T n19_E n19_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff n19_PM n19_QM n19_C16 n19_K16 := mkDagCfg n19_B n19_tp (by decide +kernel)
def n19_P : List (List Nat) := [[0]]
def n19_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n19_d3_0 := decStates n19_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n19_l3_0 : LevelN true n19_T 3 n19_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n19_P 1 [0x0]) n19_cfg (LevelN_nil true n19_T 2) rfl rfl (by decide +kernel)
def n19_d3 : List (List Nat) := n19_d3_0
theorem n19_l3 : LevelN true n19_T 3 n19_d3 := n19_l3_0
set_option maxHeartbeats 0 in
theorem n19_L : LowN true n19_R n19_T 4 := lowSearch n19_B n19_l3 (by decide +kernel)

def n20_T : Nat := 0xaeeafaeaaeeafaea
def n20_R : List Nat := [0,1,2,3,4]
def n20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,4,12),(4,10,26)]
theorem n20_B : baseOK n20_T n20_R n20_E = true := by decide +kernel
def n20_Z : List SliceD := [(0x5555555555555555,7,[1,2,3,4],false)]
set_option maxHeartbeats 0 in
theorem n20_Z_ok : ∀ s ∈ n20_Z, SliceProp true n20_R n20_T s := by
  simp only [n20_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n20_B n9_B n9_L (by decide +kernel)
def n20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n20_t : Tabs := (n20_C.map (mkCut true n20_Z),[],[[]],[1,3,5,6,7,9,11,12,13,14,15,17,19,21,22,23,25,26,27,29,31],[0,2,4,8,10,16,18,20,24,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_tp : TabsP true n20_R n20_T n20_t := mkTabsP (cutsGood n20_Z_ok (by decide +kernel)) (by decide +kernel)
def n20_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x80000000]
def n20_QM : List Nat := [1,4,0x10,0x100,0x400,0x10000,0x40000,0x100000,0x1000000,0x10000000,0x40000000]
def n20_C16 := toC16 n20_t.cuts
def n20_K16 := toC16 (n20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_cfg : DagCfg true n20_R n20_T n20_E n20_t 1 1 0x7ff 21 11 0x800 0x10020040080100200400801002004008010020040080100200400801 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffff n20_PM n20_QM n20_C16 n20_K16 := mkDagCfg n20_B n20_tp (by decide +kernel)
def n20_P : List (List Nat) := [[0]]
def n20_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n20_d7_0 := decStates n20_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n20_l7_0 : LevelN true n20_T 7 n20_d7_0 := levelStep_fast (nl := 0) (nx := []) (decHints n20_P 2 [0x20fe0]) n20_cfg (LevelN_nil true n20_T 6) rfl rfl (by decide +kernel)
def n20_d7 : List (List Nat) := n20_d7_0
theorem n20_l7 : LevelN true n20_T 7 n20_d7 := n20_l7_0
set_option maxHeartbeats 0 in
theorem n20_L : LowN true n20_R n20_T 8 := lowSearch n20_B n20_l7 (by decide +kernel)

def n21_T : Nat := 0x88fa88fa88fa88fa
def n21_R : List Nat := [0,1,2,3]
def n21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
theorem n21_B : baseOK n21_T n21_R n21_E = true := by decide +kernel
def n21_Z : List SliceD := []
theorem n21_Z_ok : ∀ s ∈ n21_Z, SliceProp true n21_R n21_T s := by simp [n21_Z]
def n21_C : List (Nat × List (Nat × Nat × Nat)) := []
def n21_t : Tabs := (n21_C.map (mkCut true n21_Z),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_tp : TabsP true n21_R n21_T n21_t := mkTabsP (cutsGood n21_Z_ok (by decide +kernel)) (by decide +kernel)
def n21_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x800,0x8000]
def n21_QM : List Nat := [1,4,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n21_C16 := toC16 n21_t.cuts
def n21_K16 := toC16 (n21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_cfg : DagCfg true n21_R n21_T n21_E n21_t 0 0 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff n21_PM n21_QM n21_C16 n21_K16 := mkDagCfg n21_B n21_tp (by decide +kernel)
def n21_P : List (List Nat) := [[0]]
def n21_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n21_d3_0 := decStates n21_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n21_l3_0 : LevelN true n21_T 3 n21_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n21_P 0 []) n21_cfg (LevelN_nil true n21_T 2) rfl rfl (by decide +kernel)
def n21_d3 : List (List Nat) := n21_d3_0
theorem n21_l3 : LevelN true n21_T 3 n21_d3 := n21_l3_0
set_option maxHeartbeats 0 in
theorem n21_L : LowN true n21_R n21_T 4 := lowSearch n21_B n21_l3 (by decide +kernel)

def n22_T : Nat := 0xbebebebebebebebe
def n22_R : List Nat := [0,1,2]
def n22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
theorem n22_B : baseOK n22_T n22_R n22_E = true := by decide +kernel
def n22_Z : List SliceD := [(0x5555555555555555,3,[1,2],false)]
set_option maxHeartbeats 0 in
theorem n22_Z_ok : ∀ s ∈ n22_Z, SliceProp true n22_R n22_T s := by
  simp only [n22_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n22_B n5_B n5_L (by decide +kernel)
def n22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n22_t : Tabs := (n22_C.map (mkCut true n22_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_tp : TabsP true n22_R n22_T n22_t := mkTabsP (cutsGood n22_Z_ok (by decide +kernel)) (by decide +kernel)
def n22_PM : List Nat := [2,4,8,0x10,0x20,0x80]
def n22_QM : List Nat := [1,0x40]
def n22_C16 := toC16 n22_t.cuts
def n22_K16 := toC16 (n22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_cfg : DagCfg true n22_R n22_T n22_E n22_t 1 1 3 6 2 4 0x555 0xfff n22_PM n22_QM n22_C16 n22_K16 := mkDagCfg n22_B n22_tp (by decide +kernel)
def n22_P : List (List Nat) := [[0]]
def n22_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def n22_d3_0 := decStates n22_I wBank 9 1 [0x7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n22_l3_0 : LevelN true n22_T 3 n22_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n22_P 2 [0x1e0]) n22_cfg (LevelN_nil true n22_T 2) rfl rfl (by decide +kernel)
def n22_d3 : List (List Nat) := n22_d3_0
theorem n22_l3 : LevelN true n22_T 3 n22_d3 := n22_l3_0
set_option maxHeartbeats 0 in
theorem n22_L : LowN true n22_R n22_T 4 := lowSearch n22_B n22_l3 (by decide +kernel)

def n23_T : Nat := 0x8bf88bf88bf88bf8
def n23_R : List Nat := [0,1,2,3]
def n23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem n23_B : baseOK n23_T n23_R n23_E = true := by decide +kernel
def n23_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0x1111111111111111,3,[2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xff00ff00ff00ff00,3,[2,1,0],true)]
set_option maxHeartbeats 0 in
theorem n23_Z_ok : ∀ s ∈ n23_Z, SliceProp true n23_R n23_T s := by
  simp only [n23_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n23_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n23_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n23_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 8) n23_B n2_B n2_L (by decide +kernel)
def n23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
def n23_t : Tabs := (n23_C.map (mkCut true n23_Z),[],[[]],[3,4,5,6,7,8,9,11,15],[0,1,2,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_tp : TabsP true n23_R n23_T n23_t := mkTabsP (cutsGood n23_Z_ok (by decide +kernel)) (by decide +kernel)
def n23_PM : List Nat := [8,0x10,0x20,0x40,0x80,0x100,0x200,0x800,0x8000]
def n23_QM : List Nat := [1,2,4,0x400,0x1000,0x2000,0x4000]
def n23_C16 := toC16 n23_t.cuts
def n23_K16 := toC16 (n23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_cfg : DagCfg true n23_R n23_T n23_E n23_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff n23_PM n23_QM n23_C16 n23_K16 := mkDagCfg n23_B n23_tp (by decide +kernel)
def n23_P : List (List Nat) := [[0,1,3,4]]
def n23_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n23_d4_0 := decStates n23_I wBank 9 1 [0x511f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l4_0 : LevelN true n23_T 4 n23_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n23_P 1 [0x0]) n23_cfg (LevelN_nil true n23_T 3) rfl rfl (by decide +kernel)
def n23_d4 : List (List Nat) := n23_d4_0
theorem n23_l4 : LevelN true n23_T 4 n23_d4 := n23_l4_0
def n23_x4 := toC16 n23_d4
set_option maxHeartbeats 0 in
theorem n23_len4 : 1 = n23_d4.length := by decide +kernel
def n23_d5_0 := decStates n23_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n23_l5_0 : LevelN true n23_T 5 n23_d5_0 := levelStep_fast (nl := 1) (nx := n23_x4) (decHints n23_P 6 [0x322004fe1]) n23_cfg n23_l4 n23_len4 rfl (by decide +kernel)
def n23_d5 : List (List Nat) := n23_d5_0
theorem n23_l5 : LevelN true n23_T 5 n23_d5 := n23_l5_0
set_option maxHeartbeats 0 in
theorem n23_L : LowN true n23_R n23_T 6 := lowSearch n23_B n23_l5 (by decide +kernel)

def n24_T : Nat := 0xaeeaaeeaaeeaaeea
def n24_R : List Nat := [0,1,2,3]
def n24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem n24_B : baseOK n24_T n24_R n24_E = true := by decide +kernel
def n24_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n24_Z_ok : ∀ s ∈ n24_Z, SliceProp true n24_R n24_T s := by
  simp only [n24_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n24_B n7_B n7_L (by decide +kernel)
def n24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n24_t : Tabs := (n24_C.map (mkCut true n24_Z),[],[[]],[1,3,5,6,7,9,10,11,13,15],[0,2,4,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_tp : TabsP true n24_R n24_T n24_t := mkTabsP (cutsGood n24_Z_ok (by decide +kernel)) (by decide +kernel)
def n24_PM : List Nat := [2,8,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n24_QM : List Nat := [1,4,0x10,0x100,0x1000,0x4000]
def n24_C16 := toC16 n24_t.cuts
def n24_K16 := toC16 (n24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_cfg : DagCfg true n24_R n24_T n24_E n24_t 1 1 0x3f 10 6 0x40 0x41041041041041 0xfffffffffffffff n24_PM n24_QM n24_C16 n24_K16 := mkDagCfg n24_B n24_tp (by decide +kernel)
def n24_P : List (List Nat) := [[0]]
def n24_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n24_d4_0 := decStates n24_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n24_l4_0 : LevelN true n24_T 4 n24_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n24_P 2 [0x7e0]) n24_cfg (LevelN_nil true n24_T 3) rfl rfl (by decide +kernel)
def n24_d4 : List (List Nat) := n24_d4_0
theorem n24_l4 : LevelN true n24_T 4 n24_d4 := n24_l4_0
set_option maxHeartbeats 0 in
theorem n24_L : LowN true n24_R n24_T 5 := lowSearch n24_B n24_l4 (by decide +kernel)

def n25_T : Nat := 0x88b888b888b888b8
def n25_R : List Nat := [0,1,2,3]
def n25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem n25_B : baseOK n25_T n25_R n25_E = true := by decide +kernel
def n25_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
set_option maxHeartbeats 0 in
theorem n25_Z_ok : ∀ s ∈ n25_Z, SliceProp true n25_R n25_T s := by
  simp only [n25_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n25_B n2_B n2_L (by decide +kernel)
def n25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n25_t : Tabs := (n25_C.map (mkCut true n25_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_tp : TabsP true n25_R n25_T n25_t := mkTabsP (cutsGood n25_Z_ok (by decide +kernel)) (by decide +kernel)
def n25_PM : List Nat := [8,0x10,0x20,0x80,0x800,0x8000]
def n25_QM : List Nat := [1,2,4,0x40,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def n25_C16 := toC16 n25_t.cuts
def n25_K16 := toC16 (n25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_cfg : DagCfg true n25_R n25_T n25_E n25_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff n25_PM n25_QM n25_C16 n25_K16 := mkDagCfg n25_B n25_tp (by decide +kernel)
def n25_P : List (List Nat) := [[0]]
def n25_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n25_d3_0 := decStates n25_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n25_l3_0 : LevelN true n25_T 3 n25_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n25_P 1 [0x0]) n25_cfg (LevelN_nil true n25_T 2) rfl rfl (by decide +kernel)
def n25_d3 : List (List Nat) := n25_d3_0
theorem n25_l3 : LevelN true n25_T 3 n25_d3 := n25_l3_0
set_option maxHeartbeats 0 in
theorem n25_L : LowN true n25_R n25_T 4 := lowSearch n25_B n25_l3 (by decide +kernel)

def n26_T : Nat := 0x88b8fc8888b8fc88
def n26_R : List Nat := [0,1,2,3,4]
def n26_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,2,10),(4,4,20)]
theorem n26_B : baseOK n26_T n26_R n26_E = true := by decide +kernel
def n26_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false),(0x1010101010101010,3,[3,4],false),(0x2222222222222222,4,[2,3,4],false),(0x1111111111111111,4,[2,3,4],false),(0xff00ff00ff00ff00,4,[1,0,2,4],false),(0x5555555555555555,6,[2,3,1,4],false),(0xf000f000f000f0,3,[0,4,1],false),(0xffff0000ffff,4,[1,3,2,0],false),(0xf0f00000f0f00000,3,[3,1,0],true),(0xff000000ff0000,3,[0,2,1],false),(0xff00ff00ff00ff,4,[0,2,4,1],false),(0xffff0000ffff0000,4,[0,1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n26_Z_ok : ∀ s ∈ n26_Z, SliceProp true n26_R n26_T s := by
  simp only [n26_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 4) n26_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n24_B n24_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n26_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n7_B n7_L (by decide +kernel)
  · exact mkSlice (w := 8) n26_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n13_B n13_L (by decide +kernel)
  · exact mkSlice (w := 4) n26_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 20) n26_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n26_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 16) n26_B n25_B n25_L (by decide +kernel)
def n26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,1)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[(0,1,3),(1,4,2)]),(7,[]),(6,[(0,1,3),(2,0,4)]),(8,[]),(6,[(1,1,3),(2,4,2)]),(9,[]),(6,[(1,1,3),(0,4,0)]),(6,[]),(10,[]),(6,[(2,1,3),(3,1,3)]),(11,[]),(12,[]),(6,[(0,1,3)]),(0,[(0,2,3)]),(6,[(1,1,3)]),(0,[(1,2,3)]),(6,[(2,1,3)]),(6,[(3,1,3)]),(0,[(3,2,3)]),(0,[])]
def n26_t : Tabs := (n26_C.map (mkCut true n26_Z),[],[[]],[3,7,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,4,5,6,8,9,16,17,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_tp : TabsP true n26_R n26_T n26_t := mkTabsP (cutsGood n26_Z_ok (by decide +kernel)) (by decide +kernel)
def n26_PM : List Nat := [8,0x80,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n26_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x200,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n26_C16 := toC16 n26_t.cuts
def n26_K16 := toC16 (n26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_cfg : DagCfg true n26_R n26_T n26_E n26_t 26 26 0x3ffff 14 18 0x40000 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n26_PM n26_QM n26_C16 n26_K16 := mkDagCfg n26_B n26_tp (by decide +kernel)
def n26_P : List (List Nat) := [[3,14,2,5,7,30,31,26,27,29,32,9,28,33,34,35],[11,13,18,20,21,22,23,24,25,41,6,8,10,12,15,19],[36,37,38,39,40]]
def n26_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n26_d4_0 := decStates n26_I wBank 9 7 [0xf9e8782d1e0805a,0xc47678208a4cc79,0xc6411498cc43b]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l4_0 : LevelN true n26_T 4 n26_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n26_P 0 []) n26_cfg (LevelN_nil true n26_T 3) rfl rfl (by decide +kernel)
def n26_d4 : List (List Nat) := n26_d4_0
theorem n26_l4 : LevelN true n26_T 4 n26_d4 := n26_l4_0
def n26_x4 := toC16 n26_d4
set_option maxHeartbeats 0 in
theorem n26_len4 : 7 = n26_d4.length := by decide +kernel
def n26_d5_0 := decStates n26_I wBank 9 16 [0x17ab0782f420f05e,0x18cb67820978f029,0x18c525bac18cb708,0x13e58292b98c825b,0xfc803b950fcd429,0xa48eda1fbd07670,0x41]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l5_0 : LevelN true n26_T 5 n26_d5_0 := levelStep_fast (nl := 7) (nx := n26_x4) (decHints n26_P 55 [0xa2026529901b2872,0xc54520fbfb3030a,0x365b82c1c2620117,0xa493c1331e144023]) n26_cfg n26_l4 n26_len4 rfl (by decide +kernel)
def n26_d5 : List (List Nat) := n26_d5_0
theorem n26_l5 : LevelN true n26_T 5 n26_d5 := n26_l5_0
def n26_x5 := toC16 n26_d5
set_option maxHeartbeats 0 in
theorem n26_len5 : 16 = n26_d5.length := by decide +kernel
def n26_d6_0 := decStates n26_I wBank 9 10 [0xfe583f318ecf03e,0x4207e6a1fd407e67,0x823f148feb03f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l6_0 : LevelN true n26_T 6 n26_d6_0 := levelStep_fast (nl := 16) (nx := n26_x5) (decHints n26_P 152 [0x515fe291b8715fe2,0x3e20e14e07e22ba6,0x330e22e03110b3b3,0xe2110034e00e14e4,0xe05e11e20e0b4e07,0x6e013311e2110e22,0x541e7b77b4b0b001,0xc11e4c0b0b1105c0,0x9b1e8b88b2e13e46,0x9b8c1e5b7c330136,0x19c00eab0e07e12e,0xb113ba41bab34e40,0xb03131ebbeb14e44,0x1e12bcb9bb1e11ec,0xeb]) n26_cfg n26_l5 n26_len5 rfl (by decide +kernel)
def n26_d6 : List (List Nat) := n26_d6_0
theorem n26_l6 : LevelN true n26_T 6 n26_d6 := n26_l6_0
def n26_x6 := toC16 n26_d6
set_option maxHeartbeats 0 in
theorem n26_len6 : 10 = n26_d6.length := by decide +kernel
def n26_d7_0 := decStates n26_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n26_l7_0 : LevelN true n26_T 7 n26_d7_0 := levelStep_fast (nl := 10) (nx := n26_x6) (decHints n26_P 22 [0xb082edb9e6b72e6b,0x3b2ba5edb6050901,0x4b]) n26_cfg n26_l6 n26_len6 rfl (by decide +kernel)
def n26_d7 : List (List Nat) := n26_d7_0
theorem n26_l7 : LevelN true n26_T 7 n26_d7 := n26_l7_0
set_option maxHeartbeats 0 in
theorem n26_L : LowN true n26_R n26_T 8 := lowSearch n26_B n26_l7 (by decide +kernel)

def n27_T : Nat := 0xeefaeefaeefaeefa
def n27_R : List Nat := [0,1,2,3]
def n27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n27_B : baseOK n27_T n27_R n27_E = true := by decide +kernel
def n27_Z : List SliceD := []
theorem n27_Z_ok : ∀ s ∈ n27_Z, SliceProp true n27_R n27_T s := by simp [n27_Z]
def n27_C : List (Nat × List (Nat × Nat × Nat)) := []
def n27_t : Tabs := (n27_C.map (mkCut true n27_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_tp : TabsP true n27_R n27_T n27_t := mkTabsP (cutsGood n27_Z_ok (by decide +kernel)) (by decide +kernel)
def n27_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n27_QM : List Nat := [1,4,0x100,0x1000]
def n27_C16 := toC16 n27_t.cuts
def n27_K16 := toC16 (n27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_cfg : DagCfg true n27_R n27_T n27_E n27_t 0 0 0xf 12 4 0x10 0x111111111111 0xffffffffffff n27_PM n27_QM n27_C16 n27_K16 := mkDagCfg n27_B n27_tp (by decide +kernel)
def n27_P : List (List Nat) := [[0]]
def n27_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n27_d3_0 := decStates n27_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n27_l3_0 : LevelN true n27_T 3 n27_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n27_P 0 []) n27_cfg (LevelN_nil true n27_T 2) rfl rfl (by decide +kernel)
def n27_d3 : List (List Nat) := n27_d3_0
theorem n27_l3 : LevelN true n27_T 3 n27_d3 := n27_l3_0
set_option maxHeartbeats 0 in
theorem n27_L : LowN true n27_R n27_T 4 := lowSearch n27_B n27_l3 (by decide +kernel)

def n28_T : Nat := 0xaac8aac8aac8aac8
def n28_R : List Nat := [0,1,2,3]
def n28_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem n28_B : baseOK n28_T n28_R n28_E = true := by decide +kernel
def n28_Z : List SliceD := []
theorem n28_Z_ok : ∀ s ∈ n28_Z, SliceProp true n28_R n28_T s := by simp [n28_Z]
def n28_C : List (Nat × List (Nat × Nat × Nat)) := []
def n28_t : Tabs := (n28_C.map (mkCut true n28_Z),[],[[]],[3,6,7,9,11,13,15],[0,1,2,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_tp : TabsP true n28_R n28_T n28_t := mkTabsP (cutsGood n28_Z_ok (by decide +kernel)) (by decide +kernel)
def n28_PM : List Nat := [8,0x40,0x80,0x200,0x800,0x2000,0x8000]
def n28_QM : List Nat := [1,2,4,0x10,0x20,0x100,0x400,0x1000,0x4000]
def n28_C16 := toC16 n28_t.cuts
def n28_K16 := toC16 (n28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_cfg : DagCfg true n28_R n28_T n28_E n28_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff n28_PM n28_QM n28_C16 n28_K16 := mkDagCfg n28_B n28_tp (by decide +kernel)
def n28_P : List (List Nat) := [[0]]
def n28_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n28_d3_0 := decStates n28_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n28_l3_0 : LevelN true n28_T 3 n28_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n28_P 0 []) n28_cfg (LevelN_nil true n28_T 2) rfl rfl (by decide +kernel)
def n28_d3 : List (List Nat) := n28_d3_0
theorem n28_l3 : LevelN true n28_T 3 n28_d3 := n28_l3_0
set_option maxHeartbeats 0 in
theorem n28_L : LowN true n28_R n28_T 4 := lowSearch n28_B n28_l3 (by decide +kernel)

def n29_T : Nat := 0xeee2eee2eee2eee2
def n29_R : List Nat := [0,1,2,3]
def n29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem n29_B : baseOK n29_T n29_R n29_E = true := by decide +kernel
def n29_Z : List SliceD := [(0xf0f0f0f0f0f0f0f,3,[3,0,1],false)]
set_option maxHeartbeats 0 in
theorem n29_Z_ok : ∀ s ∈ n29_Z, SliceProp true n29_R n29_T s := by
  simp only [n29_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n29_B n1_B n1_L (by decide +kernel)
def n29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n29_t : Tabs := (n29_C.map (mkCut true n29_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_tp : TabsP true n29_R n29_T n29_t := mkTabsP (cutsGood n29_Z_ok (by decide +kernel)) (by decide +kernel)
def n29_PM : List Nat := [2,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def n29_QM : List Nat := [1,4,8,0x10,0x100,0x1000]
def n29_C16 := toC16 n29_t.cuts
def n29_K16 := toC16 (n29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_cfg : DagCfg true n29_R n29_T n29_E n29_t 1 1 0x3f 10 6 0x40 0x41041041041041 0xfffffffffffffff n29_PM n29_QM n29_C16 n29_K16 := mkDagCfg n29_B n29_tp (by decide +kernel)
def n29_P : List (List Nat) := [[0]]
def n29_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n29_d3_0 := decStates n29_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n29_l3_0 : LevelN true n29_T 3 n29_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n29_P 1 [0x0]) n29_cfg (LevelN_nil true n29_T 2) rfl rfl (by decide +kernel)
def n29_d3 : List (List Nat) := n29_d3_0
theorem n29_l3 : LevelN true n29_T 3 n29_d3 := n29_l3_0
set_option maxHeartbeats 0 in
theorem n29_L : LowN true n29_R n29_T 4 := lowSearch n29_B n29_l3 (by decide +kernel)

def n30_T : Nat := 0xeee2ece0eee2ece0
def n30_R : List Nat := [0,1,2,3,4]
def n30_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,1,5),(3,2,10),(4,1,17)]
theorem n30_B : baseOK n30_T n30_R n30_E = true := by decide +kernel
def n30_Z : List SliceD := [(0xaaaaaaaaaaaaaaaa,4,[2,3,4,1],false),(0xf0f0f0f0f0f0f0f,4,[3,0,4,1],false),(0xff00ff00ff00ff,4,[2,0,4,1],false),(0xffff0000ffff0000,4,[0,1,2,3],false),(0xffff0000ffff,4,[1,2,0,3],false)]
set_option maxHeartbeats 0 in
theorem n30_Z_ok : ∀ s ∈ n30_Z, SliceProp true n30_R n30_T s := by
  simp only [n30_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n30_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n28_B n28_L (by decide +kernel)
  · exact mkSlice (w := 16) n30_B n29_B n29_L (by decide +kernel)
  · exact mkSlice (w := 0) n30_B n4_B n4_L (by decide +kernel)
def n30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def n30_t : Tabs := (n30_C.map (mkCut true n30_Z),[],[[]],[5,6,7,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,1,2,3,4,8,9,12,16,18,19,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_tp : TabsP true n30_R n30_T n30_t := mkTabsP (cutsGood n30_Z_ok (by decide +kernel)) (by decide +kernel)
def n30_PM : List Nat := [0x20,0x40,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n30_QM : List Nat := [1,2,4,8,0x10,0x100,0x200,0x1000,0x10000,0x40000,0x80000,0x100000,0x1000000,0x10000000]
def n30_C16 := toC16 n30_t.cuts
def n30_K16 := toC16 (n30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_cfg : DagCfg true n30_R n30_T n30_E n30_t 5 5 0x3fff 18 14 0x4000 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n30_PM n30_QM n30_C16 n30_K16 := mkDagCfg n30_B n30_tp (by decide +kernel)
def n30_P : List (List Nat) := [[0,1,2,3,4,5,6]]
def n30_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n30_d4_0 := decStates n30_I wBank 9 2 [0x1b8dcae3e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l4_0 : LevelN true n30_T 4 n30_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n30_P 0 []) n30_cfg (LevelN_nil true n30_T 3) rfl rfl (by decide +kernel)
def n30_d4 : List (List Nat) := n30_d4_0
theorem n30_l4 : LevelN true n30_T 4 n30_d4 := n30_l4_0
def n30_x4 := toC16 n30_d4
set_option maxHeartbeats 0 in
theorem n30_len4 : 2 = n30_d4.length := by decide +kernel
def n30_d5_0 := decStates n30_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n30_l5_0 : LevelN true n30_T 5 n30_d5_0 := levelStep_fast (nl := 2) (nx := n30_x4) (decHints n30_P 10 [0x1e143620050]) n30_cfg n30_l4 n30_len4 rfl (by decide +kernel)
def n30_d5 : List (List Nat) := n30_d5_0
theorem n30_l5 : LevelN true n30_T 5 n30_d5 := n30_l5_0
set_option maxHeartbeats 0 in
theorem n30_L : LowN true n30_R n30_T 6 := lowSearch n30_B n30_l5 (by decide +kernel)

def n31_T : Nat := 0xbeeebeeebeeebeee
def n31_R : List Nat := [0,1,2,3]
def n31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem n31_B : baseOK n31_T n31_R n31_E = true := by decide +kernel
def n31_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n31_Z_ok : ∀ s ∈ n31_Z, SliceProp true n31_R n31_T s := by
  simp only [n31_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n31_B n6_B n6_L (by decide +kernel)
def n31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,1,2)]),(0,[(0,1,2)]),(0,[(2,1,2)])]
def n31_t : Tabs := (n31_C.map (mkCut true n31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13,15],[0,4,8,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_tp : TabsP true n31_R n31_T n31_t := mkTabsP (cutsGood n31_Z_ok (by decide +kernel)) (by decide +kernel)
def n31_PM : List Nat := [2,4,8,0x20,0x40,0x80,0x200,0x400,0x800,0x1000,0x2000,0x8000]
def n31_QM : List Nat := [1,0x10,0x100,0x4000]
def n31_C16 := toC16 n31_t.cuts
def n31_K16 := toC16 (n31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_cfg : DagCfg true n31_R n31_T n31_E n31_t 3 3 0xf 12 4 0x10 0x111111111111 0xffffffffffff n31_PM n31_QM n31_C16 n31_K16 := mkDagCfg n31_B n31_tp (by decide +kernel)
def n31_P : List (List Nat) := [[0,1,2]]
def n31_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n31_d4_0 := decStates n31_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n31_l4_0 : LevelN true n31_T 4 n31_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n31_P 4 [0x26e1]) n31_cfg (LevelN_nil true n31_T 3) rfl rfl (by decide +kernel)
def n31_d4 : List (List Nat) := n31_d4_0
theorem n31_l4 : LevelN true n31_T 4 n31_d4 := n31_l4_0
set_option maxHeartbeats 0 in
theorem n31_L : LowN true n31_R n31_T 5 := lowSearch n31_B n31_l4 (by decide +kernel)

def n32_T : Nat := 0xaefeaefeaefeaefe
def n32_R : List Nat := [0,1,2,3]
def n32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem n32_B : baseOK n32_T n32_R n32_E = true := by decide +kernel
def n32_Z : List SliceD := []
theorem n32_Z_ok : ∀ s ∈ n32_Z, SliceProp true n32_R n32_T s := by simp [n32_Z]
def n32_C : List (Nat × List (Nat × Nat × Nat)) := []
def n32_t : Tabs := (n32_C.map (mkCut true n32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_tp : TabsP true n32_R n32_T n32_t := mkTabsP (cutsGood n32_Z_ok (by decide +kernel)) (by decide +kernel)
def n32_PM : List Nat := [2,4,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n32_QM : List Nat := [1,0x100,0x1000,0x4000]
def n32_C16 := toC16 n32_t.cuts
def n32_K16 := toC16 (n32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_cfg : DagCfg true n32_R n32_T n32_E n32_t 0 0 0xf 12 4 0x10 0x111111111111 0xffffffffffff n32_PM n32_QM n32_C16 n32_K16 := mkDagCfg n32_B n32_tp (by decide +kernel)
def n32_P : List (List Nat) := [[0]]
def n32_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n32_d3_0 := decStates n32_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n32_l3_0 : LevelN true n32_T 3 n32_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n32_P 0 []) n32_cfg (LevelN_nil true n32_T 2) rfl rfl (by decide +kernel)
def n32_d3 : List (List Nat) := n32_d3_0
theorem n32_l3 : LevelN true n32_T 3 n32_d3 := n32_l3_0
set_option maxHeartbeats 0 in
theorem n32_L : LowN true n32_R n32_T 4 := lowSearch n32_B n32_l3 (by decide +kernel)

def n33_T : Nat := 0x88b8ffb888b8ffb8
def n33_R : List Nat := [0,1,2,3,4]
def n33_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
theorem n33_B : baseOK n33_T n33_R n33_E = true := by decide +kernel
def n33_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,5,[4,3,1,0],true)]
set_option maxHeartbeats 0 in
theorem n33_Z_ok : ∀ s ∈ n33_Z, SliceProp true n33_R n33_T s := by
  simp only [n33_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n33_B n3_B n3_L (by decide +kernel)
def n33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n33_t : Tabs := (n33_C.map (mkCut true n33_Z),[],[[]],[3,4,5,7,8,9,10,11,12,13,14,15,19,20,21,23,27,31],[0,1,2,6,16,17,18,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_tp : TabsP true n33_R n33_T n33_t := mkTabsP (cutsGood n33_Z_ok (by decide +kernel)) (by decide +kernel)
def n33_PM : List Nat := [8,0x10,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x800000,0x8000000,0x80000000]
def n33_QM : List Nat := [1,2,4,0x40,0x10000,0x20000,0x40000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n33_C16 := toC16 n33_t.cuts
def n33_K16 := toC16 (n33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_cfg : DagCfg true n33_R n33_T n33_E n33_t 1 1 0x3fff 18 14 0x4000 0x400100040010004001000400100040010004001000400100040010004001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n33_PM n33_QM n33_C16 n33_K16 := mkDagCfg n33_B n33_tp (by decide +kernel)
def n33_P : List (List Nat) := [[0]]
def n33_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n33_d5_0 := decStates n33_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n33_l5_0 : LevelN true n33_T 5 n33_d5_0 := levelStep_fast (nl := 0) (nx := []) (decHints n33_P 2 [0x5e0]) n33_cfg (LevelN_nil true n33_T 4) rfl rfl (by decide +kernel)
def n33_d5 : List (List Nat) := n33_d5_0
theorem n33_l5 : LevelN true n33_T 5 n33_d5 := n33_l5_0
set_option maxHeartbeats 0 in
theorem n33_L : LowN true n33_R n33_T 6 := lowSearch n33_B n33_l5 (by decide +kernel)

def n34_T : Nat := 0x8ffa8ffa8ffa8ffa
def n34_R : List Nat := [0,1,2,3]
def n34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
theorem n34_B : baseOK n34_T n34_R n34_E = true := by decide +kernel
def n34_Z : List SliceD := [(0x1111111111111111,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
set_option maxHeartbeats 0 in
theorem n34_Z_ok : ∀ s ∈ n34_Z, SliceProp true n34_R n34_T s := by
  simp only [n34_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl
  · exact mkSlice (w := 0) n34_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 2) n34_B n22_B n22_L (by decide +kernel)
def n34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def n34_t : Tabs := (n34_C.map (mkCut true n34_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,15],[0,2,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_tp : TabsP true n34_R n34_T n34_t := mkTabsP (cutsGood n34_Z_ok (by decide +kernel)) (by decide +kernel)
def n34_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x8000]
def n34_QM : List Nat := [1,4,0x1000,0x2000,0x4000]
def n34_C16 := toC16 n34_t.cuts
def n34_K16 := toC16 (n34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_cfg : DagCfg true n34_R n34_T n34_E n34_t 2 2 0x1f 11 5 0x20 0x4210842108421 0x7fffffffffffff n34_PM n34_QM n34_C16 n34_K16 := mkDagCfg n34_B n34_tp (by decide +kernel)
def n34_P : List (List Nat) := [[0,1,2,3,4,5]]
def n34_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n34_d3_0 := decStates n34_I wBank 9 3 [0x630f30c7a5eeb23]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l3_0 : LevelN true n34_T 3 n34_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n34_P 0 []) n34_cfg (LevelN_nil true n34_T 2) rfl rfl (by decide +kernel)
def n34_d3 : List (List Nat) := n34_d3_0
theorem n34_l3 : LevelN true n34_T 3 n34_d3 := n34_l3_0
def n34_x3 := toC16 n34_d3
set_option maxHeartbeats 0 in
theorem n34_len3 : 3 = n34_d3.length := by decide +kernel
def n34_d4_0 := decStates n34_I wBank 9 4 [0x8f8e87e5e3eeb1f,0x5]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l4_0 : LevelN true n34_T 4 n34_d4_0 := levelStep_fast (nl := 3) (nx := n34_x3) (decHints n34_P 14 [0x1040103210210]) n34_cfg n34_l3 n34_len3 rfl (by decide +kernel)
def n34_d4 : List (List Nat) := n34_d4_0
theorem n34_l4 : LevelN true n34_T 4 n34_d4 := n34_l4_0
def n34_x4 := toC16 n34_d4
set_option maxHeartbeats 0 in
theorem n34_len4 : 4 = n34_d4.length := by decide +kernel
def n34_d5_0 := decStates n34_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n34_l5_0 : LevelN true n34_T 5 n34_d5_0 := levelStep_fast (nl := 4) (nx := n34_x4) (decHints n34_P 11 [0x543211e01101fe0]) n34_cfg n34_l4 n34_len4 rfl (by decide +kernel)
def n34_d5 : List (List Nat) := n34_d5_0
theorem n34_l5 : LevelN true n34_T 5 n34_d5 := n34_l5_0
set_option maxHeartbeats 0 in
theorem n34_L : LowN true n34_R n34_T 6 := lowSearch n34_B n34_l5 (by decide +kernel)

def n35_T : Nat := 0x8bf8fbc88bf8fbc8
def n35_R : List Nat := [0,1,2,3,4]
def n35_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,4,20)]
theorem n35_B : baseOK n35_T n35_R n35_E = true := by decide +kernel
def n35_Z : List SliceD := [(0x2222222222222222,4,[3,2,4],false),(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0x555500005555,3,[2,3,1],false),(0x1111111111111111,4,[3,2,4],false),(0x5555555555555555,7,[2,1,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[1,0,3,4],false),(0xff00ff00ff00ff00,5,[4,2,1,0],true),(0x1010101010101010,3,[3,4],false),(0xaaaaaaaaaaaaaaaa,5,[1,3,2,4],false),(0xf0f00000f0f,3,[0,3,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xaaaa0000aaaa0000,4,[1,2,3],false),(0xff000000ff000000,3,[2,1,0],true),(0x1111000011110000,3,[2,3],false),(0xff00ff00ff00ff,4,[1,2,4,0],false),(0xf0f00000f0f0000,3,[0,3,1],false)]
set_option maxHeartbeats 0 in
theorem n35_Z_ok : ∀ s ∈ n35_Z, SliceProp true n35_R n35_T s := by
  simp only [n35_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 1) n35_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 5) n35_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n12_B n12_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n34_B n34_L (by decide +kernel)
  · exact mkSlice (w := 8) n35_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 4) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 1) n35_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n23_B n23_L (by decide +kernel)
  · exact mkSlice (w := 17) n35_B n22_B n22_L (by decide +kernel)
  · exact mkSlice (w := 24) n35_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n35_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 16) n35_B n1_B n1_L (by decide +kernel)
def n35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[(2,0,1)]),(6,[(2,2,3)]),(7,[]),(8,[]),(9,[]),(10,[(3,2,3)]),(11,[]),(6,[(0,0,1)]),(12,[]),(4,[(0,0,3),(2,2,4),(1,1,4)]),(4,[(0,0,3),(1,1,4),(0,0,5)]),(5,[(0,2,3),(1,2,3)]),(13,[]),(5,[(3,2,3),(1,4,0)]),(5,[(2,2,3),(1,4,0)]),(4,[(1,1,2)]),(4,[(3,1,2)]),(10,[]),(14,[]),(6,[]),(0,[]),(4,[(0,0,2),(1,1,4)]),(4,[(0,0,2),(0,4,3)]),(10,[(0,2,3)]),(15,[]),(4,[(0,0,3),(1,4,1)]),(4,[(0,0,3),(2,2,4)]),(5,[(0,2,3)]),(4,[(0,0,3),(1,2,4)]),(5,[(1,2,3)]),(5,[(3,2,3)]),(5,[(2,2,3)]),(4,[(0,2,3),(2,0,4)]),(4,[(3,2,3),(1,4,1)]),(4,[(3,2,3),(2,0,4)]),(4,[(0,0,2)]),(5,[]),(4,[(2,0,2)]),(4,[(0,0,3)]),(4,[(2,0,3)]),(4,[(0,2,3)]),(4,[(3,2,3)])]
def n35_t : Tabs := (n35_C.map (mkCut true n35_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,19,20,21,22,23,24,25,27,31],[0,1,2,4,5,10,16,17,18,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_tp : TabsP true n35_R n35_T n35_t := mkTabsP (cutsGood n35_Z_ok (by decide +kernel)) (by decide +kernel)
def n35_PM : List Nat := [8,0x40,0x80,0x100,0x200,0x800,0x1000,0x2000,0x4000,0x8000,0x80000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x8000000,0x80000000]
def n35_QM : List Nat := [1,2,4,0x10,0x20,0x400,0x10000,0x20000,0x40000,0x4000000,0x10000000,0x20000000,0x40000000]
def n35_C16 := toC16 n35_t.cuts
def n35_K16 := toC16 (n35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_cfg : DagCfg true n35_R n35_T n35_E n35_t 47 47 0x1fff 19 13 0x2000 0x40020010008004002001000800400200100080040020010008004002001 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n35_PM n35_QM n35_C16 n35_K16 := mkDagCfg n35_B n35_tp (by decide +kernel)
def n35_P : List (List Nat) := [[7,9,17,24,23,1,2,12,13,6,22,41,0,48,49,59],[62,47,53,56,60,61,64,21,31,32,52,54,57,58,10,25],[35,36,50,51,55,63,4,68,76,83,84,92,102,11,28,29],[43,65,66,69,79,80,82,86,88,89,100,18,20,34,42,46],[67,71,72,73,74,75,77,78,81,85,87,90,91,97,99,101],[103,104,105,109,111,26,30,33,37,39,40,44,45,70,93,94],[95,96,98,106,107,108,110,112,113,14,15,16,19,38,114,115],[116,117,118]]
def n35_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n35_d3_0 := decStates n35_I wBank 9 1 [0x8319c8061]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l3_0 : LevelN true n35_T 3 n35_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n35_P 1 [0x1b]) n35_cfg (LevelN_nil true n35_T 2) rfl rfl (by decide +kernel)
def n35_d3 : List (List Nat) := n35_d3_0
theorem n35_l3 : LevelN true n35_T 3 n35_d3 := n35_l3_0
def n35_x3 := toC16 n35_d3
set_option maxHeartbeats 0 in
theorem n35_len3 : 1 = n35_d3.length := by decide +kernel
def n35_d4_0 := decStates n35_I wBank 9 19 [0x3bcf0403538cf05c,0x3a4f06677bb4f06a,0x36cf06c779f49d2d,0x1fc7cef719e0d8ef,0x33d926a833bcec69,0x418ce65843f48eef,0x19cc6ef33900c708,0x19ccafd7491ddeed,0x1a48f062012e0ce9,0xef6d9e8d8e9]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l4_0 : LevelN true n35_T 4 n35_d4_0 := levelStep_fast (nl := 1) (nx := n35_x3) (decHints n35_P 8 [0x6b61b6b6b1b6b0]) n35_cfg n35_l3 n35_len3 rfl (by decide +kernel)
def n35_d4 : List (List Nat) := n35_d4_0
theorem n35_l4 : LevelN true n35_T 4 n35_d4 := n35_l4_0
def n35_x4 := toC16 n35_d4
set_option maxHeartbeats 0 in
theorem n35_len4 : 19 = n35_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n35_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 19) (nx := n35_x4) hs n35_cfg n35_l4 n35_len4 rfl
def n35_d5_0 := decStates n35_I wBank 9 48 [0x179d2782f278ce5e,0x480f05e3f0f8f055,0x421de78371e0a45e,0x3a4f06e779e0826e,0xe4dd2d779e0dcef,0x179de78291b9de78,0x334d2ed3c178f040,0x1ae5aef669ae0cef,0x15e58e92bbbd9a52,0x1507eef7712e5855,0x3bdd26796421de67,0x33d925e779509f2c,0x324ce3a3b379925e,0x19c4c6e77b24ce6e,0x19cd6c933904ecc9,0x154aeef6792ddecf,0x175fa3f9019cae67,0x19e10ef3399e0c67,0x13dfaef27bbcce41,0x19e0cef339b5de4b,0x3bcce3933bbdd267,0x13dda672b99c8057,0x4007f0142178d452]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_0 : LevelN true n35_T 5 n35_d5_0 := n35_g5 (decHints n35_P 93 [0x2b3b02b90e06b3e0,0xc07b3b0fb08c7c7c,0x9c1b1b03b02b000,0x17881e7113e03c10,0x5e08b08b0e08b0e7,0x2c01c2c661c001e1,0x1101005220ab9b4b,0xb9b1b1b4b5bab05b,0x566009b4b1]) (by decide +kernel)
def n35_d5_1 := decStates n35_I wBank 9 24 [0x13e0c852f370f65e,0x4a9de4f718fe1106,0x12ddedf27bbc804b,0x13e0cef429b9deed,0x3bcd7062913e0ce9,0x3849eff7793e0cf3,0x401de4f309489eef,0x13dde6927cb5d247,0x38c9eef6d935dedb,0xfdbe7c2f3747eef,0x102]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l5_1 : LevelN true n35_T 5 n35_d5_1 := n35_g5 (decHints n35_P 113 [0x6b3ac12c61b1b0e0,0x60e0110e51015050,0x601566114b81ac2b,0x1b001e19b71e1b3b,0x73ce2f771ac5b60e,0x115661e1bf2ff2f,0x70e1bb703f1667c6,0x100f150fb6bb1005,0x7b70e100f1666d60,0x550e25500113f50]) (by decide +kernel)
def n35_d5 : List (List Nat) := (n35_d5_0 ++ n35_d5_1)
theorem n35_l5 : LevelN true n35_T 5 n35_d5 := (LevelN_append n35_l5_0 n35_l5_1)
def n35_x5 := toC16 n35_d5
set_option maxHeartbeats 0 in
theorem n35_len5 : 72 = n35_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n35_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 72) (nx := n35_x5) hs n35_cfg n35_l5 n35_len5 rfl
def n35_d6_0 := decStates n35_I wBank 9 48 [0x17990782f490f05e,0x1e0bc783397a5878,0x3bcf05e3c0e8bceb,0x178f026273bcf04e,0x1dc7e782097a1078,0x1807ec71f3bd9a4b,0x4b1d657488f8c23f,0x3bc9f2c7797ddc3f,0x4b21057960989f2c,0x324ce5e910be523f,0x33c7ecf3397d923e,0x3787ede3397ccc3f,0x17cce3a2bbacce57,0x989eef3393dde67,0x19c82578419cae67,0x3bcd44f650f8d03f,0xfe02eb2fc20d44f,0x30c7c551fba47f01]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_0 : LevelN true n35_T 6 n35_d6_0 := n35_g6 (decHints n35_P 641 [0x2e094e2de09092e0,0xcb94e21e03e29e09,0x6b3e27e0229092e0,0x96e23e09910f10f,0xb222b0099be0223e,0x95e07c091e09003,0x8fe0993e08c2290e,0xb0222e0fb992b220,0x8b9c220efe00c227,0x5fe207e23e02c1c,0x7b04b02b00fe21e0,0x94e299220e90e2,0xe20e920c4e20e99b,0xfe00e11e07e23e06,0xc15b14e0ab6e0a06,0xe5111e2d16fe0a,0x62e00e1440e1010e,0xe043310e210e0556,0x2d7e50afe4c0e21b,0xbb000e30e032e01e,0xd11331e13e3de06d,0x150f3313bb50e07,0x2e0579e012217cc2,0xe022f77178d22707,0x58de202e24e07d70,0xe232e25e08080e0,0xe19e26e8cc8bb288,0x4994e218fe04e34,0x2e4c70f220e460f0,0x4a0f90f80f44c4c9,0xf1e2d7e50cfe4cdc,0x17e0b0f400e40060,0xf1144001e10e00e,0x2e1880e255660e0c,0x20e42270f110e244,0xe422e10e22e19e24,0x9d4330042e046e00,0xad3440e00e4c31e0,0x4d0f6653e033080f,0xcec2340bd1221101,0xf1770e00e590f0f,0xc0f0b0f1e011cde,0xddd220071e0f0f5e,0xe5a0f0e204e200e,0x20e41e088e0880e0,0xec01f41e242e246e,0x2dc4411f32e20e32,0x9e23e06e2fc221e8,0x4e27e50cfe2111e0,0x10e28e00e4d0e055,0x11e20d13e215e277,0xe211e20e60e2331e,0xe45a1fa1f20e11,0x1532f4e0a1fa1f2e,0xb612216e00e1441e,0xe13d4bb1042f2e62,0xd14d1e6111e4d441,0xd6d3b60e40e3c2e4,0xe37e50efe4c40e19,0x1]) (by decide +kernel)
def n35_d6_1 := decStates n35_I wBank 9 19 [0x419de5f900fdb83f,0x148bf2d7797e0c3f,0x13e10ef279487eef,0x1849f067793dde41,0x4b5de4f77ba49eef,0xfdde5227bbc724f,0x3b47edf1f9007f2a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l6_1 : LevelN true n35_T 6 n35_d6_1 := n35_g6 (decHints n35_P 403 [0x5e01e81e1552f5e0,0xad31e68c6001221,0x2e15664e35e18188,0xf6e0b1fb1f3e01e2,0x4008e2bd014e0562,0xe18411221f4e0433,0xc116c6c0e20f0220,0x6c22472f01edb113,0xcfbdb0e6c221e40e,0xe67b610e41e6c0d3,0xccc1031f221121f3,0xe10e30e15c5c2e1e,0xc0141f1e62211fd3,0xd2d0c6221d5e12e5,0x1eb1f72e1fc7222,0xe0ab0010e0551f8e,0x71f61f1e2f0f010,0xe6cd7792f2e0a82f,0x7710e20e010e0550,0x81f0e11e014e0a2f,0x1161f10b2f4e69c6,0xe1db1fd1e1dd8deb,0xec1f8bc1f1191f70,0x7188c2f77020f5b3,0x1e13e20f7db7791f,0x1133fd2f100660e5,0xc1661c6771d1e100,0x43f01edb72e1ed75,0xb2cdb111e6c770cd,0xc3c6cac81f71fdbd,0x11e4585e21171713,0xf0e517e231f0880e,0x5e80e10153f00ed1,0x1f81eb4bd1febeb,0x23f1e8fd1ebeb118,0xf00f11563f4e21e,0x241f5e21000e1330,0x73f01ee1f9be1f33,0xe5c2e13e311f310,0x30e11d0e1]) (by decide +kernel)
def n35_d6 : List (List Nat) := (n35_d6_0 ++ n35_d6_1)
theorem n35_l6 : LevelN true n35_T 6 n35_d6 := (LevelN_append n35_l6_0 n35_l6_1)
def n35_x6 := toC16 n35_d6
set_option maxHeartbeats 0 in
theorem n35_len6 : 67 = n35_d6.length := by decide +kernel
def n35_d7_0 := decStates n35_I wBank 9 16 [0xfcc63f668fcf03e,0x19c7e371fcb07ed1,0xfdd63f350fdaa3f,0x985eef17bbc7e3a,0x208fe103f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l7_0 : LevelN true n35_T 7 n35_d7_0 := levelStep_fast (nl := 67) (nx := n35_x6) (decHints n35_P 492 [0x2e22b06b2e00ebc,0xfb08c1e27c03b1e,0x1c228b09c220c7b,0xfe07e22c0e0311fe,0x2e09b0e08e24b201,0x5b0e030e0ab4e0bc,0x5fe012211dfe01e2,0xf2e2de00e3be2cb1,0xac302fe10f3b1e10,0x31e23cb3e32e02e2,0x50f7d02e36d2e3bb,0x22f2e38d31e0cc22,0xaa2e300fe02e31e2,0x2be030afe060f2e2,0x33ecb80f570fcb3e,0xe0a0f90f1e0ab40e,0xecbc0fb0f1e2dc40,0x2300e33e0becb7c2,0x2bdd0f0ad339d41e,0xfe0e0f322fc40ec2,0x7e000fe2cd0e0316,0x5b1e2bc2e2f0f6e2,0x6fe230e2dc0e21e0,0x1e2ed2e2dd101011,0x2fef1f8c2ef1f,0xb32e0ab10011f01f,0xe033113d3d09d40b,0x1e0b32f11e3d0d10,0x50e3113d3d15e0b3,0xe352f0e33e30f42f,0xf0e320e31e0b3300,0xe09e30ffb2e30f62,0xb1e311880ad1e32,0x8fe5d7b2e5d1e35e,0x225b10072f21f000,0x2ea00d0f07d01e0b,0xfd31331f0d10e2dd,0xea1d100ea9e0b41f,0xf0be5d0c2e5d51f2,0xf01e0b4b071f061,0xa2f92f82f0eabd05,0xf1ea0b9ea1e0b81f,0xcc2e05e02f9c2e02,0x2f8b2e12f1e0bec0,0x2f8011ebeb102fe1,0xeafc428d32dc122b,0xeb91f1ebeb0d1ed2,0xa1e35ea1d14331eb,0xc2f0e32e40f1e31e,0x3d2f10e5c0e300e3,0x19e40f1c2e40fa2e,0xe31e2e0f2e315c5c,0x22e32ea51f11]) n35_cfg n35_l6 n35_len6 rfl (by decide +kernel)
def n35_d7 : List (List Nat) := n35_d7_0
theorem n35_l7 : LevelN true n35_T 7 n35_d7 := n35_l7_0
def n35_x7 := toC16 n35_d7
set_option maxHeartbeats 0 in
theorem n35_len7 : 16 = n35_d7.length := by decide +kernel
def n35_d8_0 := decStates n35_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n35_l8_0 : LevelN true n35_T 8 n35_d8_0 := levelStep_fast (nl := 16) (nx := n35_x7) (decHints n35_P 31 [0xb0b2b9ebc6b2ebc,0x9caa0c7bfb8c7c3b,0x9baa4b2c0b1c0b8b,0x5baaab0b]) n35_cfg n35_l7 n35_len7 rfl (by decide +kernel)
def n35_d8 : List (List Nat) := n35_d8_0
theorem n35_l8 : LevelN true n35_T 8 n35_d8 := n35_l8_0
set_option maxHeartbeats 0 in
theorem n35_L : LowN true n35_R n35_T 9 := lowSearch n35_B n35_l8 (by decide +kernel)

def n36_T : Nat := 0x88faffaa88faffaa
def n36_R : List Nat := [0,1,2,3,4]
def n36_E : List (Nat × Nat × Nat) := [(0,0,1),(1,25,27),(2,16,20),(3,0,8),(4,4,20)]
theorem n36_B : baseOK n36_T n36_R n36_E = true := by decide +kernel
def n36_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,6,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n36_Z_ok : ∀ s ∈ n36_Z, SliceProp true n36_R n36_T s := by
  simp only [n36_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n36_B n34_B n34_L (by decide +kernel)
def n36_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n36_t : Tabs := (n36_C.map (mkCut true n36_Z),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,20,21,22,23,27,31],[0,2,4,6,16,18,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_tp : TabsP true n36_R n36_T n36_t := mkTabsP (cutsGood n36_Z_ok (by decide +kernel)) (by decide +kernel)
def n36_PM : List Nat := [2,8,0x20,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x8000000,0x80000000]
def n36_QM : List Nat := [1,4,0x10,0x40,0x10000,0x40000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def n36_C16 := toC16 n36_t.cuts
def n36_K16 := toC16 (n36_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_cfg : DagCfg true n36_R n36_T n36_E n36_t 1 1 0xfff 20 12 0x1000 0x1001001001001001001001001001001001001001001001001001001001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n36_PM n36_QM n36_C16 n36_K16 := mkDagCfg n36_B n36_tp (by decide +kernel)
def n36_P : List (List Nat) := [[0]]
def n36_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n36_d6_0 := decStates n36_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n36_l6_0 : LevelN true n36_T 6 n36_d6_0 := levelStep_fast (nl := 0) (nx := []) (decHints n36_P 2 [0x22fe0]) n36_cfg (LevelN_nil true n36_T 5) rfl rfl (by decide +kernel)
def n36_d6 : List (List Nat) := n36_d6_0
theorem n36_l6 : LevelN true n36_T 6 n36_d6 := n36_l6_0
set_option maxHeartbeats 0 in
theorem n36_L : LowN true n36_R n36_T 7 := lowSearch n36_B n36_l6 (by decide +kernel)

def n37_T : Nat := 0xeaaac888eaaac888
def n37_R : List Nat := [0,1,2,3,4]
def n37_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,10,14),(3,6,14),(4,1,17)]
theorem n37_B : baseOK n37_T n37_R n37_E = true := by decide +kernel
def n37_Z : List SliceD := [(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false)]
set_option maxHeartbeats 0 in
theorem n37_Z_ok : ∀ s ∈ n37_Z, SliceProp true n37_R n37_T s := by
  simp only [n37_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 4) n37_B n4_B n4_L (by decide +kernel)
def n37_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n37_t : Tabs := (n37_C.map (mkCut true n37_Z),[],[[]],[3,7,11,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,4,5,6,8,9,10,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_tp : TabsP true n37_R n37_T n37_t := mkTabsP (cutsGood n37_Z_ok (by decide +kernel)) (by decide +kernel)
def n37_PM : List Nat := [8,0x80,0x800,0x4000,0x8000,0x20000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def n37_QM : List Nat := [1,2,4,0x10,0x20,0x40,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x40000,0x100000,0x400000,0x1000000,0x4000000,0x10000000]
def n37_C16 := toC16 n37_t.cuts
def n37_K16 := toC16 (n37_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_cfg : DagCfg true n37_R n37_T n37_E n37_t 1 1 0x3ffff 14 18 0x40000 0x40001000040001000040001000040001000040001000040001000040001 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n37_PM n37_QM n37_C16 n37_K16 := mkDagCfg n37_B n37_tp (by decide +kernel)
def n37_P : List (List Nat) := [[0]]
def n37_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def n37_d4_0 := decStates n37_I wBank 9 1 [0x1f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n37_l4_0 : LevelN true n37_T 4 n37_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n37_P 1 [0x0]) n37_cfg (LevelN_nil true n37_T 3) rfl rfl (by decide +kernel)
def n37_d4 : List (List Nat) := n37_d4_0
theorem n37_l4 : LevelN true n37_T 4 n37_d4 := n37_l4_0
set_option maxHeartbeats 0 in
theorem n37_L : LowN true n37_R n37_T 5 := lowSearch n37_B n37_l4 (by decide +kernel)

def n38_T : Nat := 0xaefaaefaaefaaefa
def n38_R : List Nat := [0,1,2,3]
def n38_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem n38_B : baseOK n38_T n38_R n38_E = true := by decide +kernel
def n38_Z : List SliceD := [(0x5555555555555555,4,[1,2,3],false)]
set_option maxHeartbeats 0 in
theorem n38_Z_ok : ∀ s ∈ n38_Z, SliceProp true n38_R n38_T s := by
  simp only [n38_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  subst h; exact mkSlice (w := 0) n38_B n8_B n8_L (by decide +kernel)
def n38_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def n38_t : Tabs := (n38_C.map (mkCut true n38_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_tp : TabsP true n38_R n38_T n38_t := mkTabsP (cutsGood n38_Z_ok (by decide +kernel)) (by decide +kernel)
def n38_PM : List Nat := [2,8,0x10,0x20,0x40,0x80,0x200,0x400,0x800,0x2000,0x8000]
def n38_QM : List Nat := [1,4,0x100,0x1000,0x4000]
def n38_C16 := toC16 n38_t.cuts
def n38_K16 := toC16 (n38_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_cfg : DagCfg true n38_R n38_T n38_E n38_t 1 1 0x1f 11 5 0x20 0x4210842108421 0x7fffffffffffff n38_PM n38_QM n38_C16 n38_K16 := mkDagCfg n38_B n38_tp (by decide +kernel)
def n38_P : List (List Nat) := [[0]]
def n38_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def n38_d4_0 := decStates n38_I wBank 9 1 [0xf]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n38_l4_0 : LevelN true n38_T 4 n38_d4_0 := levelStep_fast (nl := 0) (nx := []) (decHints n38_P 2 [0x7e0]) n38_cfg (LevelN_nil true n38_T 3) rfl rfl (by decide +kernel)
def n38_d4 : List (List Nat) := n38_d4_0
theorem n38_l4 : LevelN true n38_T 4 n38_d4 := n38_l4_0
set_option maxHeartbeats 0 in
theorem n38_L : LowN true n38_R n38_T 5 := lowSearch n38_B n38_l4 (by decide +kernel)

def n39_T : Nat := 0xddcc55f0ffcca000
def n39_R : List Nat := [0,1,2,3,4,5]
def n39_E : List (Nat × Nat × Nat) := [(0,12,13),(1,16,18),(2,9,13),(3,5,13),(4,2,18),(5,4,36)]
theorem n39_B : baseOK n39_T n39_R n39_E = true := by decide +kernel
def n39_Z : List SliceD := [(0x303030303030303,4,[3,4,5,0],false),(0x1010101010101010,3,[3,5,4],false),(0xf0f0f0f000000000,5,[0,3,4,1],true),(0x505050505050505,4,[3,4,1,5],false),(0x202000002020,3,[3,5],false),(0xa0a0a0a000000000,3,[3,4,1],true),(0x50005000500050,3,[1,5,4],false),(0xaaaaaaaa,4,[3,4,1,2],false),(0x3333333333333333,9,[2,3,4,5,0],false),(0xf0f0f0f0f0f0f0f,6,[4,1,3,5,0],false),(0x55005500550055,4,[1,2,5,4],false),(0xcccccccccccccccc,8,[4,2,5,3,0],false),(0xcccc0000cccc,7,[2,5,3,0],false),(0xaa00aa00aa00aa00,4,[4,1,2,5],false),(0xaaaaaaaaaaaaaaaa,8,[1,4,2,3,5],false),(0x5555555555555555,6,[5,4,3,1,2],false),(0x333300003333,7,[2,5,3,0],false),(0xc0c0c0c0c0c0c0c0,5,[4,5,0,3],false),(0xcccccccc00000000,4,[4,2,3,0],false),(0x300030003000300,3,[4,5,0],false),(0xffffffff00000000,6,[1,4,2,3,0],false),(0xf0f0f0f0f0f0f0f0,9,[1,4,3,5,0],false),(0x55005500000000,3,[1,2,4],false),(0x5555555500000000,4,[3,1,2,4],false),(0xff00ff00ff00ff00,7,[4,1,2,5,0],false),(0x300000003000,3,[0,5],false),(0xffffffff,5,[4,3,0,2,1],false),(0x303000003030,4,[5,0,3],false),(0xa000a000a000a0,3,[1,5,4],false),(0x333300000000,3,[2,3,0],false),(0xf0f0f0f0,4,[3,4,1,0],false),(0xaa00aa00000000,3,[1,2,4],false),(0xcc00cc00cc00cc00,5,[4,2,5,0],false),(0xf000f000f000f000,6,[4,1,0,5],false)]
set_option maxHeartbeats 0 in
theorem n39_Z_ok : ∀ s ∈ n39_Z, SliceProp true n39_R n39_T s := by
  simp only [n39_Z, List.mem_cons, List.not_mem_nil, or_false]; intro s h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact mkSlice (w := 0) n39_B n0_B n0_L (by decide +kernel)
  · exact mkSlice (w := 4) n39_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 36) n39_B n3_B n3_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 5) n39_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 37) n39_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n39_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 1) n39_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n16_B n16_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n18_B n18_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n19_B n19_L (by decide +kernel)
  · exact mkSlice (w := 2) n39_B n20_B n20_L (by decide +kernel)
  · exact mkSlice (w := 2) n39_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 9) n39_B n21_B n21_L (by decide +kernel)
  · exact mkSlice (w := 1) n39_B n26_B n26_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n30_B n30_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n9_B n9_L (by decide +kernel)
  · exact mkSlice (w := 6) n39_B n31_B n31_L (by decide +kernel)
  · exact mkSlice (w := 34) n39_B n32_B n32_L (by decide +kernel)
  · exact mkSlice (w := 8) n39_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n33_B n33_L (by decide +kernel)
  · exact mkSlice (w := 4) n39_B n35_B n35_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n27_B n27_L (by decide +kernel)
  · exact mkSlice (w := 8) n39_B n36_B n36_L (by decide +kernel)
  · exact mkSlice (w := 12) n39_B n5_B n5_L (by decide +kernel)
  · exact mkSlice (w := 0) n39_B n37_B n37_L (by decide +kernel)
  · exact mkSlice (w := 4) n39_B n6_B n6_L (by decide +kernel)
  · exact mkSlice (w := 5) n39_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 32) n39_B n2_B n2_L (by decide +kernel)
  · exact mkSlice (w := 4) n39_B n4_B n4_L (by decide +kernel)
  · exact mkSlice (w := 33) n39_B n1_B n1_L (by decide +kernel)
  · exact mkSlice (w := 10) n39_B n38_B n38_L (by decide +kernel)
  · exact mkSlice (w := 12) n39_B n34_B n34_L (by decide +kernel)
def n39_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(0,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[(0,3,4),(2,1,5),(3,3,4),(2,1,7)]),(9,[(2,0,1)]),(10,[]),(11,[(0,3,4),(1,5,0)]),(12,[(0,2,3),(0,1,3),(2,2,5)]),(8,[(0,1,4),(1,5,2),(0,3,4),(2,1,7)]),(13,[]),(8,[(0,1,3),(2,0,5)]),(11,[(0,2,3),(2,1,5)]),(14,[(0,0,1),(0,3,4),(2,2,6)]),(15,[(2,1,3)]),(14,[(3,0,1),(0,3,4),(2,2,6)]),(16,[(0,1,2),(0,4,3)]),(14,[(0,0,1),(0,3,4),(1,6,1)]),(17,[]),(14,[(3,0,1),(1,3,4),(0,6,2)]),(2,[(2,2,3)]),(18,[]),(8,[(0,1,4),(1,3,5),(0,6,0)]),(9,[(0,2,3)]),(19,[]),(2,[]),(16,[(0,2,3),(3,1,4)]),(20,[(3,0,1)]),(14,[(3,0,1),(0,3,4)]),(14,[(3,1,2),(0,3,4)]),(8,[(0,1,4)]),(14,[(2,3,4),(3,0,1),(3,3,4)]),(21,[(1,1,4),(0,2,4),(2,3,6)]),(21,[]),(14,[(2,3,4),(3,1,2),(3,3,4)]),(22,[]),(23,[]),(15,[]),(24,[]),(11,[(0,3,4)]),(16,[(0,2,3)]),(14,[(3,1,2),(2,3,4)]),(21,[(3,0,1),(0,2,4),(0,3,4),(2,2,7)]),(8,[(2,0,2),(0,1,4),(0,3,4),(2,1,7)]),(21,[(3,1,3),(0,2,4),(0,3,4),(2,2,7)]),(15,[(2,0,1)]),(8,[(0,1,4),(3,2,3),(0,3,4),(2,1,7)]),(21,[(3,0,1),(0,2,4)]),(21,[(0,2,4)]),(16,[(0,2,3),(3,1,3),(2,2,5)]),(21,[(3,0,1),(0,2,4),(3,3,4),(2,2,7)]),(8,[(0,1,4),(3,3,4),(2,1,6),(2,0,7)]),(11,[(0,3,4),(3,2,4),(2,3,6)]),(16,[(3,1,3),(0,2,3),(2,1,5)]),(8,[(0,1,4),(2,3,5),(1,2,5),(2,7,3)]),(21,[(0,2,4),(2,3,5),(1,1,5),(2,7,3)]),(11,[(0,3,4),(0,2,3),(2,1,6)]),(12,[(0,2,3),(0,1,4),(2,0,5)]),(16,[(0,2,3),(1,1,4),(0,5,0)]),(8,[(0,1,4),(0,3,5),(1,6,2),(2,0,7)]),(16,[(0,2,3),(0,1,4)]),(8,[(0,1,4),(2,3,5),(1,3,5),(0,7,0)]),(11,[(0,3,4),(1,2,5),(0,6,1)]),(12,[(0,2,3),(1,1,4),(0,5,0)]),(21,[(0,2,4),(2,3,5),(1,1,5)]),(14,[(3,1,2),(3,3,4)]),(25,[]),(12,[(0,2,3),(1,0,2),(2,5,4)]),(11,[(3,0,1),(0,3,4),(0,2,3)]),(8,[(0,1,4),(0,1,3),(2,0,6),(1,2,6)]),(11,[(3,0,2),(0,3,4),(0,2,3)]),(12,[(0,2,3),(0,1,2),(2,0,5)]),(8,[(0,1,4),(0,1,3),(1,6,2),(2,0,7)]),(12,[(2,2,3),(0,1,2),(2,0,5)]),(8,[(2,1,3),(2,1,4),(0,1,3),(2,0,7)]),(8,[(2,1,4),(0,1,3),(2,0,6),(1,2,6)]),(8,[(2,1,3),(2,1,4),(0,1,3),(1,7,2)]),(8,[(2,1,4),(0,1,3),(1,6,2),(2,0,7)]),(14,[(0,3,4),(2,2,5)]),(14,[]),(16,[]),(16,[(0,1,3),(2,2,4)]),(8,[(0,1,3),(2,0,5),(0,3,4),(2,1,7)]),(26,[]),(8,[(0,1,3),(1,5,2),(0,3,4),(2,1,7)]),(27,[]),(28,[]),(29,[]),(8,[(0,1,3),(1,5,2),(0,4,5),(2,0,7)]),(8,[(0,1,3),(2,0,5),(0,4,5),(1,7,2)]),(16,[(0,1,2),(2,0,4)]),(12,[(0,1,2),(2,0,4)]),(30,[]),(8,[(0,1,3),(2,0,5),(1,1,3),(2,7,5)]),(12,[(0,1,2),(0,4,3)]),(8,[(0,1,3),(1,5,2),(1,1,3),(2,7,5)]),(8,[(0,1,3),(1,5,2),(0,4,6),(2,0,7)]),(14,[(1,1,3),(0,5,4)]),(16,[(0,1,3),(0,2,3)]),(12,[(0,1,3),(0,2,3)]),(8,[(0,3,4),(0,1,4),(1,6,2)]),(8,[(0,1,3)]),(11,[(0,2,3)]),(21,[(0,2,4),(1,5,1)]),(14,[(2,3,4),(1,1,3)]),(8,[(0,1,4),(1,2,5)]),(8,[(2,1,3)]),(11,[(3,2,3)]),(9,[]),(12,[(3,1,2),(0,4,3)]),(16,[(0,2,3),(2,1,4)]),(14,[(3,1,3),(2,4,5)]),(24,[(0,3,4),(2,2,5)]),(14,[(0,3,4),(1,5,1)]),(14,[(3,0,1),(2,3,4)]),(14,[(0,3,4),(1,1,4)]),(14,[(1,1,4),(2,3,4)]),(14,[(3,1,4),(0,3,4)]),(14,[(3,1,4),(2,3,4)]),(14,[(3,0,1),(1,3,4)]),(14,[(3,1,2),(1,3,4)]),(14,[(1,3,4),(0,5,2)]),(14,[(1,3,4),(2,5,1)]),(16,[(0,2,3),(1,4,1)]),(21,[(3,0,1),(0,2,4),(1,6,3)]),(8,[(0,1,4),(1,3,5)]),(8,[(1,1,3),(0,5,4)]),(14,[(3,0,1),(3,3,4)]),(20,[(3,1,2)]),(12,[(0,2,3),(1,4,1)]),(21,[(0,2,4),(1,3,5)]),(8,[(2,0,2),(1,1,3),(0,6,4)]),(8,[(0,1,3),(0,1,4),(1,6,3)]),(14,[(2,3,4),(1,5,1)]),(20,[]),(8,[(3,1,3),(2,4,5),(2,3,6)]),(21,[(3,2,3),(2,4,5),(2,3,6)]),(21,[(3,1,4),(0,2,4),(2,3,6)]),(8,[(3,3,4),(0,1,4),(2,3,6)]),(21,[(3,3,4),(0,2,4),(2,3,6)]),(14,[(0,3,4)]),(21,[(3,0,1),(0,2,4),(2,3,6)]),(8,[(3,1,3),(2,4,5)]),(12,[(0,2,3),(2,1,4)]),(21,[(0,2,4),(2,3,5)]),(8,[(2,0,2),(3,1,3),(2,4,6)]),(8,[(0,1,3),(0,1,4),(2,3,6)]),(8,[(2,1,3),(0,1,4),(2,3,6)]),(14,[(2,3,4),(3,3,4)]),(8,[(0,1,4),(0,3,4),(2,1,6)]),(24,[(0,3,4)]),(21,[(0,2,4),(0,3,4),(2,2,6)]),(14,[(2,3,4)]),(31,[]),(21,[(3,0,1),(0,3,4),(0,2,4)]),(24,[(2,0,1)]),(21,[(0,3,4),(1,1,3),(0,2,4)]),(21,[(3,1,3),(0,3,4),(0,2,4)]),(8,[(0,1,4),(3,3,4),(2,1,6)]),(24,[(3,3,4)]),(21,[(0,2,4),(3,3,4),(2,2,6)]),(16,[(0,2,3),(3,1,3)]),(12,[(0,2,3),(3,1,3)]),(21,[(3,0,1),(0,2,4),(3,3,4)]),(21,[(0,2,4),(1,1,4)]),(8,[(0,1,4),(0,1,3),(2,0,6)]),(8,[(0,1,4),(0,1,3),(1,6,2)]),(16,[(0,1,2),(0,2,3)]),(12,[(0,2,3),(0,1,4)]),(11,[(0,3,4),(0,2,3)]),(11,[(3,2,3),(0,3,4)]),(21,[(0,2,4),(1,1,5),(0,6,3)]),(12,[(0,2,3),(3,1,4)]),(8,[(0,1,4),(0,3,5),(2,0,6)]),(21,[(0,2,4),(0,3,5),(1,6,1)]),(8,[(0,1,4),(0,3,5),(1,6,2)]),(21,[(3,0,1),(0,2,4),(0,3,6)]),(21,[(1,1,3),(0,2,4),(0,3,6)]),(21,[(3,1,3),(0,2,4),(0,3,6)]),(8,[(0,1,4),(2,3,5),(1,3,5)]),(14,[(3,0,1)]),(14,[(3,1,2)]),(8,[(2,1,3),(0,1,4),(1,3,6)]),(11,[(0,3,4),(1,5,2)]),(21,[(0,2,4),(1,3,5),(2,6,1)]),(21,[(0,2,4),(3,3,5),(1,6,1)]),(21,[(3,0,1),(0,2,4),(3,3,6)]),(14,[(0,1,3)]),(21,[(0,2,4),(3,1,5)]),(21,[(1,1,3),(0,2,4)]),(21,[(3,1,3),(0,2,4)]),(12,[(0,2,3),(3,1,2)]),(24,[(2,2,3)]),(8,[(2,1,3),(0,1,4),(0,1,3)]),(12,[(0,2,3),(0,1,2)]),(21,[(0,2,4),(1,1,3),(0,6,2)]),(32,[]),(12,[(0,2,3)]),(21,[(2,2,4),(1,1,3)]),(12,[(2,2,3)]),(21,[(2,2,4),(3,1,3)]),(12,[(2,2,3),(3,1,2)]),(8,[(2,1,4),(0,1,3),(2,0,6)]),(8,[(2,1,3),(2,1,4),(0,1,3)]),(8,[(2,1,4),(0,1,3),(1,2,6)]),(12,[(2,2,3),(0,1,2)]),(16,[(3,1,3),(2,2,4)]),(12,[(0,1,2)]),(16,[(0,1,2)]),(8,[(0,3,4),(3,3,4),(2,1,6)]),(8,[(3,3,4),(0,3,4),(2,1,6)]),(12,[(0,1,3),(2,2,4)]),(21,[(3,0,1),(0,3,4),(2,2,6)]),(21,[(1,1,2),(0,3,4),(2,2,6)]),(8,[(0,1,3),(0,3,4),(2,1,6)]),(8,[(3,1,3),(0,3,4),(2,1,6)]),(21,[(3,1,3),(0,3,4),(2,2,6)]),(21,[(0,3,4),(1,1,4)]),(8,[(0,3,4),(0,1,3),(2,0,6)]),(8,[(0,3,4),(0,1,3),(1,6,2)]),(8,[(0,3,4),(1,1,3),(0,6,0)]),(8,[(0,3,4),(1,1,3),(2,6,2)]),(8,[(3,3,4),(2,1,5),(2,0,6)]),(21,[(3,0,1),(3,3,4),(2,2,6)]),(12,[(3,1,3),(2,2,4)]),(8,[(3,3,4),(0,1,3),(2,0,6)]),(8,[(3,3,4),(0,1,3),(1,6,2)]),(21,[(3,0,1),(0,2,3),(2,4,6)]),(16,[(0,1,2),(2,3,4)]),(21,[(3,0,1),(0,2,3)]),(16,[(3,1,2)]),(11,[(3,2,3),(2,4,5)]),(16,[(3,1,2),(2,3,4)]),(11,[(3,0,1),(0,4,5)]),(12,[(1,0,2),(2,4,1)]),(21,[(0,2,3),(1,1,3)]),(11,[(3,0,1),(0,2,5)]),(12,[(0,0,1),(3,1,2)]),(21,[(0,2,3),(3,1,3)]),(21,[(2,2,3),(3,1,3)]),(21,[(0,2,3),(1,1,5)]),(12,[(3,1,2),(0,1,2)]),(12,[(3,1,2),(2,0,4)]),(12,[(3,1,2),(2,3,4)]),(12,[(3,1,2)]),(8,[(0,1,3),(0,4,5),(2,0,6)]),(8,[(0,1,3),(0,4,5),(1,6,2)]),(8,[(0,1,3),(2,0,5),(0,4,5)]),(8,[(0,1,3),(0,5,4),(1,2,5)]),(8,[(0,1,3),(2,4,5),(2,0,5)]),(8,[(0,1,3),(2,4,5),(1,2,5)]),(11,[(0,2,3),(2,4,5)]),(8,[(2,1,3),(0,1,3),(2,0,6)]),(8,[(0,1,3),(2,0,5),(1,2,5)]),(8,[(0,1,3),(2,0,5),(1,1,3)]),(8,[(0,1,3),(2,0,5),(2,4,6)]),(21,[(0,2,3),(0,5,4)]),(21,[(3,1,2),(0,5,3)]),(8,[(2,1,3),(0,1,3),(1,6,2)]),(8,[(0,1,3),(1,2,5),(2,0,6)]),(8,[(0,1,3),(1,2,5),(1,1,3)]),(8,[(0,1,3),(1,5,2),(0,4,6)]),(12,[(0,1,2),(2,3,4)]),(8,[(0,1,3),(1,5,2),(2,4,6)]),(8,[(0,1,3),(1,1,3),(2,6,5)]),(14,[(1,3,4)]),(14,[(1,1,3)]),(14,[(3,1,3)]),(24,[(3,0,4)]),(8,[(0,1,3),(0,5,4)]),(14,[(3,3,4)]),(8,[(2,1,3),(0,5,4)]),(8,[(0,1,4),(2,3,5)]),(21,[(0,2,4),(3,1,4)]),(8,[(0,1,4),(0,3,4)]),(21,[(0,3,4),(0,2,4)]),(8,[(3,3,4),(0,1,4)]),(21,[(0,2,4),(3,3,4)]),(8,[(0,1,4),(0,1,3)]),(8,[(2,1,3),(0,1,4)]),(14,[(1,1,4)]),(14,[(3,1,4)]),(8,[(0,1,4),(0,3,5)]),(21,[(0,2,4),(0,3,5)]),(8,[(0,1,4),(3,3,5)]),(21,[(0,2,4),(3,3,5)]),(21,[(0,2,4),(0,2,3)]),(21,[(0,2,4),(2,2,3)]),(8,[(3,1,4),(1,5,3)]),(8,[(3,1,4),(2,3,5)]),(21,[(3,2,4),(2,3,5)]),(12,[(3,2,3)]),(16,[(2,2,3)]),(21,[(3,0,1),(2,2,4)]),(8,[(2,1,4)]),(11,[(2,3,4)]),(8,[(2,1,4),(0,1,3)]),(21,[(2,2,4),(0,2,3)]),(8,[(2,1,4),(2,1,3)]),(21,[(2,2,4),(2,2,3)]),(16,[(0,1,3)]),(16,[(3,1,3)]),(8,[(1,2,3),(2,4,5)]),(21,[(0,3,4),(3,1,4)]),(8,[(3,3,4),(0,3,4)]),(8,[(0,3,4),(1,1,5)]),(8,[(0,3,4),(2,1,5)]),(11,[(0,2,4)]),(21,[(0,3,4),(2,2,5)]),(12,[(0,1,3)]),(21,[(0,3,4),(1,5,1)]),(21,[(3,0,1),(0,3,4)]),(21,[(0,3,4),(1,1,2)]),(8,[(0,3,4),(0,1,3)]),(8,[(0,3,4),(1,1,3)]),(8,[(2,1,3),(0,3,4)]),(8,[(3,1,3),(0,3,4)]),(21,[(3,2,3),(0,3,4)]),(21,[(0,3,4),(1,1,3)]),(21,[(3,1,3),(0,3,4)]),(8,[(3,3,4),(1,1,5)]),(8,[(3,3,4),(2,1,5)]),(21,[(3,3,4),(2,2,5)]),(11,[(3,2,4)]),(12,[(3,1,3)]),(21,[(3,3,4),(1,5,1)]),(21,[(3,0,1),(3,3,4)]),(8,[(3,3,4),(0,1,3)]),(8,[(3,3,4),(3,1,3)]),(21,[(3,3,4),(3,1,3)]),(21,[(3,0,1),(2,2,3)]),(21,[(1,1,4)]),(21,[(1,1,2)]),(21,[(3,1,2)]),(16,[(0,0,1)]),(21,[(1,1,3)]),(16,[(2,0,1)]),(21,[(3,1,3)]),(21,[(1,1,2),(0,5,4)]),(21,[(1,1,2),(0,5,3)]),(8,[(0,1,3),(2,4,5)]),(21,[(0,2,3),(2,4,5)]),(21,[(0,2,3)]),(8,[(2,1,3),(0,1,3)]),(8,[(0,1,3),(1,2,5)]),(8,[(0,1,3),(1,1,3)]),(21,[(1,2,3),(0,5,4)]),(33,[]),(8,[(1,1,3),(0,5,0)]),(8,[(1,1,3),(2,5,2)]),(8,[(2,1,3),(2,4,5)]),(21,[(2,2,3),(2,4,5)]),(14,[(2,3,4),(1,5,0)]),(21,[(2,2,3),(1,5,1)]),(8,[(2,1,3),(3,1,3)]),(21,[(1,1,3),(0,5,2)]),(12,[]),(21,[(3,1,3),(2,2,5)]),(8,[(3,1,4)]),(21,[(3,2,4)]),(21,[(2,2,4)]),(21,[(3,1,4)]),(8,[(0,3,4)]),(21,[(0,3,4)]),(8,[(3,3,4)]),(21,[(3,3,4)]),(21,[(3,0,1)]),(8,[(1,1,3)]),(21,[(1,2,3)]),(21,[(2,2,3)]),(8,[(3,1,3)]),(8,[])]
def n39_t : Tabs := (n39_C.map (mkCut true n39_Z),[],[[]],[13,15,18,19,22,23,24,25,26,27,28,29,30,31,36,37,38,39,40,42,44,46,50,51,54,55,56,58,59,60,62,63],[0,1,2,3,4,5,6,7,8,9,10,11,12,14,16,17,20,21,32,33,34,35,41,43,45,47,48,49,52,53,57,61])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_tp : TabsP true n39_R n39_T n39_t := mkTabsP (cutsGood n39_Z_ok (by decide +kernel)) (by decide +kernel)
def n39_PM : List Nat := [0x2000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x100000000000,0x400000000000,0x4000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x100000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x4000000000000000,0x8000000000000000]
def n39_QM : List Nat := [1,2,4,8,0x10,0x20,0x40,0x80,0x100,0x200,0x400,0x800,0x1000,0x4000,0x10000,0x20000,0x100000,0x200000,0x100000000,0x200000000,0x400000000,0x800000000,0x20000000000,0x80000000000,0x200000000000,0x800000000000,0x1000000000000,0x2000000000000,0x10000000000000,0x20000000000000,0x200000000000000,0x2000000000000000]
def n39_C16 := toC16 n39_t.cuts
def n39_K16 := toC16 (n39_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_cfg : DagCfg true n39_R n39_T n39_E n39_t 376 376 0xffffffff 32 32 0x100000000 0x100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff n39_PM n39_QM n39_C16 n39_K16 := mkDagCfg n39_B n39_tp (by decide +kernel)
def n39_P : List (List Nat) := [[70,6,3,39,4,7,41,40,91,29,14,212,44,94,42,5],[18,28,304,234,112,103,64,114,49,157,83,84,85,305,200,30],[285,43,144,185,45,201,32,33,127,210,2,12,122,156,184,154],[118,284,117,274,82,163,203,269,171,196,1,248,270,19,69,129],[236,423,95,98,137,215,271,148,165,211,351,428,16,131,232,276],[379,388,391,417,425,52,61,62,123,124,134,194,247,403,415,427],[430,9,26,75,96,378,392,399,413,416,418,426,432,456,457,107],[242,377,390,402,404,409,414,420,438,442,513,519,15,53,205,244],[283,296,376,380,384,389,393,398,400,401,422,429,449,454,506,509],[534,535,37,51,153,195,323,346,360,382,385,386,396,397,405,410],[411,412,419,431,439,440,444,446,448,458,460,463,495,497,502,512],[522,539,555,591,631,635,659,34,106,110,113,130,146,169,193,233],[239,260,279,310,311,354,381,387,394,406,407,408,421,424,433,434],[443,447,450,452,453,459,462,466,467,492,494,496,501,505,508,511],[514,518,520,523,526,537,538,541,549,552,556,569,571,589,590,592],[605,638,639,658,24,125,126,133,172,282,313,383,395,435,436,441],[445,451,455,461,469,470,472,479,481,483,487]]
def n39_I : List Nat := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
def n39_d3_0 := decStates n39_I wBank 9 1 [0x728f0b0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l3_0 : LevelN true n39_T 3 n39_d3_0 := levelStep_fast (nl := 0) (nx := []) (decHints n39_P 0 []) n39_cfg (LevelN_nil true n39_T 2) rfl rfl (by decide +kernel)
def n39_d3 : List (List Nat) := n39_d3_0
theorem n39_l3 : LevelN true n39_T 3 n39_d3 := n39_l3_0
def n39_x3 := toC16 n39_d3
set_option maxHeartbeats 0 in
theorem n39_len3 : 1 = n39_d3.length := by decide +kernel
def n39_d4_0 := decStates n39_I wBank 9 5 [0x586ba689ca4360a9,0x28d43c3c18aa4361,0xd5450f0f04]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l4_0 : LevelN true n39_T 4 n39_d4_0 := levelStep_fast (nl := 1) (nx := n39_x3) (decHints n39_P 1 [0x74f]) n39_cfg n39_l3 n39_len3 rfl (by decide +kernel)
def n39_d4 : List (List Nat) := n39_d4_0
theorem n39_l4 : LevelN true n39_T 4 n39_d4 := n39_l4_0
def n39_x4 := toC16 n39_d4
set_option maxHeartbeats 0 in
theorem n39_len4 : 5 = n39_d4.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g5 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 5) (nx := n39_x4) hs n39_cfg n39_l4 n39_len4 rfl
def n39_d5_0 := decStates n39_I wBank 9 48 [0x39a01a8b93704cb9,0x6690d5091d29c351,0x4893e0d46c9b4245,0x1e8a94e978873597,0x549a8787c2a53a8a,0x5279451526a1e260,0x715287361e91c8a2,0x11301cda4c9a80e6,0x1366a2f1aa9b2f13,0x7c355507c26c4c5d,0x502c369f0a8351f0,0x51f0a8508b0da7c2,0x48c264485d3e1326,0x4d40546224f8549a,0x36acc8c131e4f854,0x3c6ba64bca8c4952,0x71aa9a019b899359,0x21300cda4d1a8066,0x44c7547932163c93,0x3cabc99131b53f4c,0x72882a4b2afc7952,0x7a3aa92ca9f0c549,0x4439a87c054c14e3,0x1f0872c1789d4397,0x32a1cd86e2910e6c,0x1a053c98a87361b9,0x438]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_0 : LevelN true n39_T 5 n39_d5_0 := n39_g5 (decHints n39_P 12 [0x2263ffcfc074f6b,0xa2fa2f3e]) (by decide +kernel)
def n39_d5_1 := decStates n39_I wBank 9 40 [0x74a0834ab46a1cba,0x49143c2ca288a351,0xaba28b68a2284c7,0x5763c3e1766a1e1f,0x7280cbc6ba28bc6a,0x79554516c8a35978,0x63c53a902f13a562,0xd5540f0f8451a87,0x1d0d45caa0d43c3e,0x39378f0b99b1a8b9,0x59735715957366a9,0x23e3c4d83e2e4de0,0x1726a228f4f13511,0x6c275486c2e4d864,0x6c8a0d2cd163db14,0xd2cc8a0c2cd1a3,0x358ad6a8340474c6,0x451e9e3372296756,0x28b36a9142072b54,0x10b7]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l5_1 : LevelN true n39_T 5 n39_d5_1 := n39_g5 (decHints n39_P 25 [0x5351f84f112151f2,0x2800df084f51f22,0x2062f6b51f084f]) (by decide +kernel)
def n39_d5 : List (List Nat) := (n39_d5_0 ++ n39_d5_1)
theorem n39_l5 : LevelN true n39_T 5 n39_d5 := (LevelN_append n39_l5_0 n39_l5_1)
def n39_x5 := toC16 n39_d5
set_option maxHeartbeats 0 in
theorem n39_len5 : 88 = n39_d5.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g6 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 88) (nx := n39_x5) hs n39_cfg n39_l5 n39_len5 rfl
def n39_d6_0 := decStates n39_I wBank 9 48 [0x3ba4a28b6a4a28be,0xf74909977491f1,0x75041976d5419734,0x2b5066a2e5066a2e,0x245dd4a905dd21aa,0x4976f8549a8f9a40,0x46a375f06a2e6a2a,0x1376689098dbb344,0x6b1f6242e27e24f8,0x644c7d2ad326a3f0,0x43e9326a021f8ab4,0x3124c9a8dd4c8980,0x982e7d264d40537,0x536e2499131b699,0x24ba548fcba4c898,0x2351f9425497cf65,0xde54a284c7d2a51,0x399528a3d1528a16,0xa351e94254a28f6,0x28d654a284c792a5,0x32a5142c3dadaa94,0xa9351f8a9450b0d,0x2a44c7d2a4785d45,0x29161bd575497d14,0x8a2a4d47a451]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_0 : LevelN true n39_T 6 n39_d6_0 := n39_g6 (decHints n39_P 221 [0xd00dfd00df0d11ab,0xd1e20e0dd00df0d,0xf6b6b111f011aa0d,0xefd221163ffd1174,0x6b15b6b6b5b5e6b0,0xf63f6b6b62fa2f6b,0x510df0ebb20f5b62,0xdfd51f0efd5b2ebb,0xf6b51f1122610dff,0xf72f1e84b710df84,0x6bb8f8b8f1e8710d,0x86b911b8f0e6b1e1,0xbc1e8e5f0e4c6b1e,0xdf420df320df0cc,0xe300335e4620df42,0xab0e00cf26c3e41,0x4b0d0d0efd11abab,0xdfd4e0d110d0d1e,0x20df5b5b7e0d94f3,0x4e21e0d5b5b0d0de,0xd0df20df0d00d0d,0x770d0d4e4b2e0d22,0xd0d70d0d0e4b0d0d,0xf0d77230df0daa7f,0xd030df030df230d,0xb0e3222e1f5f003e,0x4f2206c1e6b0f5f6,0xf06f630df0e5b4e2,0x1e24]) (by decide +kernel)
def n39_d6_1 := decStates n39_I wBank 9 48 [0x29131e514548f0f2,0x24d6abc51527b451,0x7451522c35adb145,0x2a9350f8f94d0109,0x43d522c3d9526c2f,0x49548f8fa4c81c9e,0x24267d52552133ea,0x354974a909975475,0x1e2992f9eaa92e9f,0x7c2a4245d501525d,0x5283161f4a9419a8,0x48b0eea42a4247d2,0x4d5541f89b1fa90a,0x98fab32a0d47e59,0x2c379f0a82eacca8,0x20be540b8beb32a0,0x23f15ca8161bcae5,0x5664c898fab3264d,0x4e1322e2f9f0992e,0x29351f1667c2a4d4,0x3966892a4d48e3e1,0x489932b32a4d4054,0x6862a44c9959a3ca,0x4485d59952243eac,0x13235669eaa4fa54,0x29130151ab344952,0x7c2a45c7d599]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_1 : LevelN true n39_T 6 n39_d6_1 := n39_g6 (decHints n39_P 187 [0x5306f730df2e20e1,0x24f24f0e20c8f0e2,0x721830df2e24f0e2,0x24f24f0e30e24f7,0xf550e24f0e5aa550,0xf1e930df3e324f24,0x30df1e3fd0d61f20,0xdf0173fb30dfa4fa,0xb1fb1f0b1f6b1c30,0x1ec1f1e3b1fb1f55,0xb1f3e11ec1f1e3aa,0x1f6b6b214e211b1f,0x116bb1f20f20f4eb,0xbbbb1ff30dff30df,0x1b4ffcb2f71f1e3b,0x4f21cfb2fd8f71f1,0x30e2fc1cfd8f3e3b,0xf026f27216f16f0e,0x4f140df1e30c2fc4,0xf0c4fc2faac2ffcc,0xcf710df710df1ec1,0xe4fd4fc1fc1fc4f1,0xf00283f02e4f0d4f,0xfc2f26b2c1f2e2c2,0x6b240df3e6bc1fc1,0xfcfc6b]) (by decide +kernel)
def n39_d6_2 := decStates n39_I wBank 9 48 [0x127c2a4daa8aa4ba,0x24587d3e1520536a,0x537a24a9171bcf85,0x4a917090fa548b80,0x35532033f262992f,0x71019bc993500cfc,0xcde4c898067d264,0x3279526b2f260990,0x11254a64d48e2680,0x58fa54a64d40547,0x192644c113e93226,0x32264ca3ca94c899,0x495299132350c54a,0x64e15299130151a8,0x26a1f1f112549a87,0x1f912549a80a9a2a,0x7d2a4d85e2a4d805,0xca9131f55f54898,0x4898fa8f2a42c795,0x27953d52263eabca,0x23ca9009e50c5484,0x54888f254a304c79,0x4c7943552263ca18,0x6a24a9069f516548,0x2548980a992a41a5,0x1523e3e9e0a92ea2,0x2ea24a91f0b11aab,0x16548f8587d4e152,0x449522c02a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_2 : LevelN true n39_T 6 n39_d6_2 := n39_g6 (decHints n39_P 192 [0xffc0ec1ffcfc4b4b,0xe6b1e1fcfc22fc22,0x16b22f6b6b11d4f0,0x6bfce4f6b4e1aa0e,0x6b6bfc16f6b240df,0xffcfc6b340dffcfc,0xb4fb2f36f93f71,0xe34c4c36f5be5f5b,0xdf009ffcf8fe8f5,0x6f30f0a3f440df32,0xf30f02a3f2056f4,0x20f20f4e0620df3,0xf05e266f0e061f2e,0xe0a3f202266f02d2,0x1d2f03e2b3f056f1,0x232f02e200b3f21,0x40df2006e25e020e,0x2e200283f2e00e7,0x5e6b0e022ae0232f,0xe0202e20e022020,0x1e0110840df840df,0xdf940df940df011,0xdf2210e01e101c3,0xa40df0c3]) (by decide +kernel)
def n39_d6_3 := decStates n39_I wBank 9 48 [0xd3eaad12548b10e,0x2d56548b0eeab2a4,0x48ecba89429522c4,0x22c3ea2aa91d9e4a,0xb0fa57060be792a,0x152f952a12e952a1,0x7938782a4587d298,0x39a87c7c4490e6a1,0x27e4490e6a02a688,0x1f48736178873601,0x1921c1a5d4490e0d,0x60872ea248713015,0x38f8fa438f80a793,0x6053da70872eaac8,0x1755643834faab21,0xd3ad763f2e90e3b,0x28fc8a228b6ab074,0x63e9763c2ea28bb3,0xbeabaecbe8a2ec4,0x3e9146a021f93245,0x5845010f64509808,0x6d3a5ea28580437a,0x54500cfc98a28be5,0x67d228d4033f1a,0x37ab08a019ec8a13,0x3da12c8be450b006,0x9d451]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_3 : LevelN true n39_T 6 n39_d6_3 := n39_g6 (decHints n39_P 208 [0xf82fc40dfc40df11,0xf82f2e0220e10082,0xf6bb1f82f82f1182,0x2226ffc6b340dfe2,0xc1fc1fa2aac1fc1f,0xf0081f0082fe2faa,0xf0020f20f0020f20,0x2f0e081f081f0020,0x9f061fc3f0e076ff,0xe6b29f60f0e0f4f1,0xe0220d40dfd40df1,0x12e03e1060f060f0,0x40df3e160f10e33e,0xdff40df0115381fe,0x2e1d40dfd40dff40,0x50df6b6b100e10e0,0xdf150df115560f0,0xfd40df0e1d40df15,0x3221e10e00e1d40d,0xdf1191f2b1e40e,0x5f01f142f1e103f8,0xe20e152f03f05330,0x25352f86f3342f11,0x3f0332005f01f0,0xdf13f030e15501f,0x1f003f049f39f80,0x94ff2f0552cf]) (by decide +kernel)
def n39_d6_4 := decStates n39_I wBank 9 48 [0x7589228d47aa747d,0x284c173e9146a219,0x3131e71245098f34,0x7c59b11145ba288,0x450b0deab228b745,0x547caecd43e3e566,0x61b6bb3617afa5d9,0x1762ec586dbe9762,0x1aaa83f0d43c021f,0x1e17514541a8fc8a,0x505f45150263e950,0x617314350f0f9aba,0x63c2ee280b2ecd43,0x2ee6c3d908785dd5,0x6e5f55e5c5dc7228,0x382cbbae55cbbaba,0x66a3e4d43e021f35,0x1f2a8350f8f98920,0x350f80a989a87c33,0x7c989a87c053e624,0x3cd43e3e6d912350,0x235114f5891b0bd5,0x5846c2f4d4452d62,0x5eb2cd85eaf8d85e,0x671b0bd501b0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_4 : LevelN true n39_T 6 n39_d6_4 := n39_g6 (decHints n39_P 144 [0xf2f0cf005b1df3cf,0xe204b205bd3f0e1c,0xdf0e31e4b220e1a2,0x52850df153d3f650,0x800df052f00d3f05,0x221022a6f03f096f,0x253a6f96f3342f1,0xf20fa6f02005f01f,0x62fe3f0e62f4cf06,0x20f52f20ff5f6b6b,0x59f6b6b221126b20,0x6fa50df0e1525121,0x2c8f0221e1e3fb,0xdf0020205cf610df,0x6f6b6b21125cf610,0xf81f069f0d3f400c,0x4e015fd6f069f0d6]) (by decide +kernel)
def n39_d6_5 := decStates n39_I wBank 9 48 [0x3d511b0bd699b0bd,0x617a873617a80361,0x71a009771d1ed286,0x3e92a262ee340126,0x3a4a898fab4ae84c,0x4a1a263cd1c262ed,0x289af0445d4f07b8,0x510262ee24261101,0x79c6c665dc6d505d,0x7727069771b89014,0x5c481a053cd0c0d2,0x76c89034f306814b,0x2eed40d2ed0e0d2e,0x4c79c48245da501a,0x2976451316712228,0x20d3adf2b82e9282,0x1775613834ebab0a,0x382ae903e2eeac83,0x300a6dccc7c5dd5a,0x31f176451f1663e1,0x580533ead332be9,0x2dead12160350bab,0x1a75d59025dd588a,0x1569c0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_5 : LevelN true n39_T 6 n39_d6_5 := n39_g6 (decHints n39_P 136 [0x89f86cf081c079f0,0xe6b44be032f0261f,0xab6b6b0023e06b02,0xe04b4b00225e0220,0x99f099f20ab004b7,0x60f082f0091f082f,0x1e022082f27cf25f,0xec1f1e34e023f25f,0xf0112b2b00e2b111,0xf011b1fc50dfc50d,0xb1e111fd50dfd50d,0x3582f11f03e170f2,0x1d6f160df25f92f3,0x60df0580f0011f00,0xf01125f03c360df3,0xb70fb1f460df460d,0x70f70f0e2]) (by decide +kernel)
def n39_d6_6 := decStates n39_I wBank 9 12 [0x3b49034bbad834bb,0x36ac2c069d60d011,0x7228f4b3ab354047,0x13f3378176450816,0x6dbc0580536c581e,0x858ef6d908ec]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l6_6 : LevelN true n39_T 6 n39_d6_6 := n39_g6 (decHints n39_P 34 [0x82f091f133f82f0,0xe6f0a9f2b2be6f,0xf03c15f8cf23ff6f,0xf0050e82f0b9f023,0xe007]) (by decide +kernel)
def n39_d6 : List (List Nat) := (((n39_d6_0 ++ n39_d6_1) ++ (n39_d6_2 ++ n39_d6_3)) ++ ((n39_d6_4 ++ n39_d6_5) ++ n39_d6_6))
theorem n39_l6 : LevelN true n39_T 6 n39_d6 := (LevelN_append (LevelN_append (LevelN_append n39_l6_0 n39_l6_1) (LevelN_append n39_l6_2 n39_l6_3)) (LevelN_append (LevelN_append n39_l6_4 n39_l6_5) n39_l6_6))
def n39_x6 := toC16 n39_d6
set_option maxHeartbeats 0 in
theorem n39_len6 : 300 = n39_d6.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g7 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 300) (nx := n39_x6) hs n39_cfg n39_l6 n39_len6 rfl
def n39_d7_0 := decStates n39_I wBank 9 48 [0x2fa4aecbea3aa4bf,0x297f498917f49149,0x7471fe93472fe920,0x220fe151fe92072f,0x20d45ed207f418f7,0x7b6aa09f54098bb5,0x6cca9351faa81613,0x7c2a4bbb32a44c7d,0x77663517aa91717e,0x68913ef81eecc262,0xcbd988fe2e1fec,0x2c0193e26019766a,0x644c7daa5326a3f4,0x6a28feab4c97ca94,0x17a990217c990e97,0x1927d32262ed326a,0x39525f2640a4fc49,0x6b0aa4be872a4b68,0x16ca94517d435497,0x6a3f298a92f9528a,0xbb54898fa5daa4]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_0 : LevelN true n39_T 7 n39_d7_0 := n39_g7 (decHints n39_P 955 [0x2bbbb5aa88bbbb,0xbb63f74f0e6abab2,0xb0e660df444c660e,0xa77aabab3e1220ea,0x2ea0e0335e06e10e,0x338441a2f03c0046,0xdfbb444c4cab6aa,0x80f1ebbaa3c00c6,0x25ebb2e5bbaa751f,0xa4ebb10119b52050,0x5eaf7f4c4c560e,0x2ea20020ecb0e6ca,0xb5e3aa1ecb1ea557,0x23ecb4e3557725ec,0x6e64e9b84f6e9b4e,0x6be5fb8f2e6b6e9d,0x6b16b1577594f0cf,0xbbbb4e7d657751e3,0x6f021e80f5ebbf5f,0xbbb101e19bc8f200,0x1e5b8ebb1ecb1e5b,0xb5d5b94f62f5b0e0,0xcbc5bbc5bcb5b1eb,0x200e21ebb5bbc5bb,0xc20ebb0e213e29b2,0xcc2cccc2cb21ebb9,0x702e3abab771ebb2,0xbb70ebb0e71eeb0e,0xbab5574e50ebb70e,0x5db5db00e51d0e5a,0x5bd1fcb5b5b2ebb5,0xfcb2202061f4040e,0xe72f0e24040e2e1,0xe72f2e7a2a332e2,0x2eeb2a2abf1ea2e2,0xaa0e12a4f61f72f,0xfdbdbaa0206c0440,0xd1fd1f6edcdbdbbb,0xdf881ed1f0800e8,0x71f2e080df73f808,0xb8cbf2e8000ed1f8,0x1fdc080889b824b4,0x81ee1f0800e8e1fe,0x3e8000ee1f8b2f3e,0x6e96eabf72f5eabf,0x33e9b9e973f6e72f,0xdf5e35e9b4f3a3a,0xf99b2f0e171f0e88,0x1ebbfd8f1ea4e3b4,0x2e99b9b80882ecbf,0x8bbfbbfcbf4e8001,0xe84e90f60e8d8f4e,0xe80e9f7ff7f1e4c3,0xc1cf9e8100e10e90,0x8bc862f000e5b1e4,0xeab4e24e85d5b9e,0xc4c0e23e8cc20e4c,0x880eabdbdb6e89c4,0x5b4402e81ddb3e85,0xe244085b5b21f0e,0xf0eb80df0ea2230f,0xea1e7a72ea1ec80d,0x80df16fb80df2e71,0x6c75ecb5e31126fc,0xe72e55e30772cbcb,0xe4abab3eebd80df7,0xdf7c77111ecb221,0xdf4e3533f80dff8,0xfe80dfe80dfc4fe8,0xf7ecb7511c2ff80d,0x1e190df0016f1e21,0x1ecb21f21fd1fd1f,0x1f21f0e190df5b5b,0xfcbcbc4f0e21fcb2,0xf30f83f0202e4fd4,0xe30fc0fc0fcb390d,0x1fe1f0ecb0e026f1,0xfcb221ecb30f30fe,0xbc2f0e30fcb30f30,0xe30ea93f22fcbc,0xf690df1a5e1a3e30,0xe18e30e122f0e1d4,0xdf890df3e1a0e31,0x93f1e4f790df189,0x36f1be00e302e15e,0x62e30e02e32e05e4,0x41e61e71efe405fe,0x22e42e301e4e8fae,0xe124e40e3ce43e32,0xe95f0e6c114d4d1,0xf0e11e3441f8f4e1,0x2e109f1e95f3e374,0x646f2e30d14d1a3f,0xe95f56f95f95f3e,0xf5e62e30d166f2e1,0xe95f6e663f66b90d,0x1eb90df1e95fd2f6,0x2f732f70d2e4bb3f,0xb5e660df3eeb81fe,0x220eeb11ebeb21ea,0xe5b00e5b9eab3eeb,0x885babab44e90df1,0x5b5b0ee90df5b5b,0xb441eabd2f09f5b0,0xb41e200e218e21ea,0x220eab22882aba,0xeab441eabb3fa3f2,0x1]) (by decide +kernel)
def n39_d7_1 := decStates n39_I wBank 9 48 [0x29161fd6d5daa4de,0x24be5daa4586f2ed,0x25497d145496d145,0x87d2a4d4043f26,0x3fadaa9021bca913,0x2916010de548b008,0x280a7ec49526a3f5,0x63ed52260b9f4a93,0x6a913014fb892a44,0x37eaca92fd523e2e,0x5f99aa4bf892a458,0x496e9a1fd522c029,0x22c0d9fcae1fe2aa,0x2a0be59aa4587f2a,0x29149dd494c97d49,0x14fea4c49527f525,0x75268ea93fa92a90,0x4feb72a4bea3aa4b,0x2f952072fa92a903,0x525f581525f2a42a,0x4a0cba4c864bea22,0x1665417d485497ca,0x2a04c7d2a5506a3f,0x2c3fadaa9541bca9,0xa9540b0de54aa0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_1 : LevelN true n39_T 7 n39_d7_1 := n39_g7 (decHints n39_P 945 [0xebabab440a0df2e7,0x660df1e432f2e32e,0xbab887ab770eab0e,0xeebe2f0e8fdab44a,0xdfab440eab0edb80,0x441a0df2edb77660,0xdb81f46f0edb1eab,0xdf4e302e12eab0e,0x76f1100e1f2f5e2a,0x300119f0e1c3f3e1,0xfe6f4f2e3ad1ad1e,0xa0df60fae2a0df06,0xdf29f1e4a0df1e2,0xf12e4a0df91f2e4a,0xf5742f72e524f103,0xdf5ed0f52e64401,0x41e7010112021e6a,0xe5b000e5b3ed0f4,0xf5b005b5b0e7a0df,0xed0f441ed0f60ff2,0x21ed0fc4f0e5b443,0x220ed0f0e2004e,0xe2441ed0f91fc3f2,0x71ed0fc2f0e24412,0x40e742f1e3abab1e,0xd0f05f3e30ed0f0e,0x547db77d0fd0f70e,0x1edb4475fd6a0df5,0x1ff4f0edbabab,0xf4477d0f6a0dfaa,0x4f71f5d5dbcbc1ed,0x6f52f0bcbc5b45bd,0x85b445b5b444c4c8,0xbab442e02e25de4f,0x42428a0df2e45e0a,0xf20e421e043e6b0e,0x2fb2f0e9c220e083,0x44220e9ccccc2422,0x1e26e19c93f80ab2,0x2e302a2f0e10e28f,0xeb2eb09d2e10e28f,0x7d4240e152f28f2e,0xaa0dfaa0df4240e1,0x24251edb0ea1206c,0xb1edb6c4424290f4,0x20ecb003e71daaa,0xe71ea0e76ecb2e30,0x1993e1aa1ecb05f2,0xd47e10edd0e7dddd,0xadd0e1dddd1e71ed,0xaa9b9b2e81ea0a,0x8a80ea1e803e82ea,0x84eb13f0ab00ea4e,0xfd6a0df45fdfdab8,0x4f0e6ababdbdb0e5,0xf0ebbaa4c60063f7,0x77abbbb3e1220edb,0x6600ea002eaababa,0xdf440dfcbcba0ecb,0x139f70ea663ea440,0x2ea0e0331ea1e08e,0x14caa149f03c0aa6,0xbbaa4c4cab60ea01,0xabbbbaa3c0ac60df,0xbb55aa72cf0dbfbb,0xa0df5ebbaa4c4cbb,0xb10115b1df3cf2ef,0x6c75edc2e72ea4eb,0xea07077d3f72dcdc,0xebb0e7dc01eafb1,0xe72e4caa0b0df4ca,0xe4c2e320020e4c0,0xe6c1ea3e4c39f5e3,0xbba72ea20020ecb0,0x71e65e3aa1ecb1ea,0x707796f70e25edc,0x5ecb5e3222edc4e3,0x7223ecb3e3220772,0x11ab0e7a0e3a6f2e,0x16e6b3e11ecb2200,0xd2efd7721e3f24cf,0x59f6e1b0df5e60e9,0x1e36b16b11e1b0df,0xf3e67d7db6f77b1f,0xf1edbf4ebb1e3b0d,0x1e1e3f5cf2e2b0d,0xa0ebbc6fbb2bbbb1,0x9ffc15fd6f69f5e3,0xf789f4e36cf1efc7,0xb0e01e5b9ebb2299,0x2f09f5b59f4b0df5,0xdf4b0dfcb5b1ebbd,0x15f5bbbbbbcbc4b0,0x3f2200e21ebb5b5b,0xa3f20ebb0e215e2e,0xbbcccccb21ebbb3f,0xab771ebb2279f2bb,0xdf0e70032f1e3ab,0x70ebb1e7bbbb335b,0x5f0ecb77db77bbbb,0x6fe2fb6f0bbdbf22,0xdbdb0ebb7db89f0c,0xdb77bbdbf0edb7cf,0x81f46f0edbababdb,0x56b0df6b0df00edb,0x3ebb5]) (by decide +kernel)
def n39_d7_2 := decStates n39_I wBank 9 48 [0x66549a8fcb3264be,0x61527d59952263ea,0x2549bcf854975667,0xfeb32a40a6f59a2,0x599522e3facca916,0x3e98aa4be548b8be,0x69526a019f899019,0x55480cde54898067,0x66f2a458033fad,0x351f9455497ca916,0x5e54a644c7d2a532,0x25320537a24a94c9,0x1351f8a94c8b0fe5,0xfa549a80a7e4495,0x2a44c113e952260b,0x29131e51e54898f2,0x4fa54898447d431,0x544952263e952260,0x4a91397ca913014f,0x449523e3e952022f,0x1254814f6548f8ba,0x59525f55a24a93fa,0x1161fd6d892a4dea,0x4fc892a4586f4495,0x4cd52053f9b2a902,0x6d54814de99aa4be,0x2a458053fa]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_2 : LevelN true n39_T 7 n39_d7_2 := n39_g7 (decHints n39_P 1006 [0x23f7b0df7b0df3e3,0xf4eae6ffcfc33ffc,0x5bd1fd1f5edc66a9,0xcdc23fcb23f5b15f,0x80df8cff6f080dfd,0xc00403d07fb9f2e0,0xd1dfdccbf5b5b0ed,0xc9f2f1ff1f1d1df0,0xfe1f04d1df020d9f,0xc33fcb33f279f2e1,0xc00408cacf9cf3ed,0x6f72fe6f5e3220ed,0xfcfcc9ffc1e72ff,0xe27d1df77c1f3ea,0x2a20eabf1e20e72f,0xae72fe6f0e76cf2a,0xcffc2e6b1e72f8cf,0xdf3a3a32efcd9f2b,0x77c1faad1df779d1,0xf0e880df5e3bd1df,0x39d1dfa19cf0e1b9,0xea09e3cd1df3ea4e,0xf71acf107fab0df1,0xb0dfdd1df4eaad1d,0xb0bd1df89f4c40fb,0xb0dfc9f40fbb0dfd,0x7cb0df7d1dfa9f0c,0xedc3ecbfaadbdb7,0x2ecb0dfd9f2ed1df,0xbf4c4cdcdc0e3001,0xa9fdb99fdbaabbfb,0x77dd1dfcd1df1edc,0x5e4cccf4e690f90f,0xedb0df0b0df0b0df,0xe11edb0df4c4c0,0x9f7707700e74c4c1,0xe1df4e3ccf32efc6,0x1ecffc2e1df7dcf0,0x1df4c5b5b74e1df1,0xeeb0df0e5b1e4c5e,0xf5b1e4c60ff2f5b0,0xcf0e5b5d5d3e4c40,0xe4c0eab5e21e4cd,0x2f1f21e4c91fc3f2,0xe4cecf0e29c9c12e,0xe742f0e30eab0e71,0xc6e1df3e300e7000,0xbdc7db774c4c70e4,0xcdb7db4c0b0df50a,0xf4fdbdb0eab0edbd,0x774c0b0dfaa0001f,0x75ecb7e31e4c1d1d,0xe341e30772cbcb6c,0x23f7ecb3e7aa3301,0xb3d0041e190df40f,0x90df190df5b5b1ec,0x23f5bcbcb21f21f1,0xe1dffcfcbcbdcf5b,0xfae1df9e1df02028,0xfe9fbe1dfcb390d,0x41ecbf1f33fc0fc,0xb30f30f221ecb8c0,0xfcbcbecf233f2cbc,0x3000e30eaf9fde1d,0xf0e690df1a5e1a3e,0xe3a0e1de1df0e1fc,0x890df1e1a0e31e19,0xf9f18e1df790df1a,0xb390df6abbbbcbcb,0xbc5b3d5b9e0db77c,0xaf17f2e0fcfb9f0e,0x1e027f8e027f2e00,0x5b1e03f1df02f1df,0xdae027f1e05b3d3d,0x7f1e08e1df07f5d5,0xe40e00eab3e22e02,0xf24f1df243f43f20,0x44021e037f04e21a,0xeab3e2009e1df2,0xdf0c0df28c6b6b5e,0x28f1df27f1df20c0,0x1df20220e02af06e,0x35f02fe037f0e0ae,0xd1df22e0bf1df3e0,0x2af0efe0be1df20,0xdf24e08c7e03afbe,0xb5e208fe0e9f21d1,0x8f245f6b6b5e00ea,0x1e03af04e20038f3,0x5e00eab5e22e00e2,0x2f02f2ef1df6b6b,0xe21e035f2e6b0e0,0x24e047f4af8e0440,0xde1df9cf0ecc28c,0xc24e0f3f8e0f3f5e,0xf0e01ea5fbbbb8c8,0xf9facf9c9cce0f3,0xe00e6c3e12e0f3f0,0xe0110e00e15af115,0x1dd114e00e6c3e15,0xf8e14af14e0110e0,0x1302df0e117f3e28,0x402df0e30eed10e0,0x7f2502df15e6b2e2,0xe9d0e28f1120e04,0xaf5e28f2e30249f0,0xf3301e31e01e28f0,0xc0df0eda0df0e16a,0x7f5c0df1e11e01e5,0xf04f770e1f3f0e12,0x2df03caa0dfaa0d,0x7af0110114af03,0xeaa0df42a0e17d7d,0xdf2e01e6c0df4e03,0xe6c0df3e047f902,0xe03e31e057f011e0,0x1e32e00e31e00e34,0x57f6af013e03c300,0xf8e06c0dfaa304f0,0x2df4e055dbdb338a,0x11e07af0004f0040,0xea5fda0df3e1002e,0x5f772e11ea5f3e31,0xf0773c00100a5fa,0x1ea5f5e042a290f9,0xeab0e71e00e78e0,0x1e070e01e33e03e3,0x704f03c0ab0701e3]) (by decide +kernel)
def n39_d7_3 := decStates n39_I wBank 9 48 [0x294d17ca916014de,0x362aa93da2aa92f9,0x554910f68aaa4b6b,0x307f5b5522c3bad,0x2f95ca9161fca916,0x7e548b02a7f2b952,0x2458273f952a6161,0x25497d0a548b0fe5,0x177643517a2a1fe1,0x2d1fec82c27ec826,0x7e4a262ee4a6a2f4,0x22c27edb2527eb43,0x1fe2a322de4c3fc9,0xa7e4490e6a3f06a,0x690e26111f487350,0x243898fa43898027,0x44e5f21c4c053ea2,0x14814f643808be43,0x7c5d4490e3e3e90e,0x39fd1243814f6438,0x66f5590e5f55a248,0x22487161bd6d8921,0x43814fe6ca1c0a7e,0xe0537a66872fa66,0xb6a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_3 : LevelN true n39_T 7 n39_d7_3 := n39_g7 (decHints n39_P 760 [0x4f01ea5fdbdb00,0x1d1d772e0a5faa0e,0xe30020ecb0ea1e0,0xea0e75ecbaa00ea4,0x1aa1ecb6e1df2e71,0xe14e0c02df1be04e,0x6c0df7edd9e38e00,0x31efcdddd336c0df,0xedd1e7dd0e7001e,0xd1e71edd411fb3e1,0x2df1e7c0df00fed,0xc0dfdddd2e7c0dfd,0x3e30edd004edd1e7,0x76e03c77e03e7dd,0x1b1b2e33e1bac0e7,0x6f13f9af00aba4e3,0xdfbbdbf2f02dfcbc,0x2df7cfdccbf2af02,0xa25fadc2eadb0001,0xaa112df2a1edca,0xa2edcdbdb5edc2ea,0xdf212dfabb70ab2a,0xb0df212df2acb390,0x2df00ab00edb54c0,0x5f1006c0df057f31,0xae04e18af0e0100a,0xe6c2e50e36e00e1,0xe5bde03eeb778e0,0x2fe03e9c10fe0488,0xbdb001e81e088220,0xe06c6c1e84427e0d,0x9e03e8dbdb003e88,0x210fe05b5b45b45b,0x5e03e704fe022424,0x71e03e35e78e06c7,0x775e00e50e7ae0,0xe04eeb0e0776e055,0x1e7001e1dddd06f,0xdb04fe01eeb0110e,0x3ebc8e0bcbc1e0db,0x2df412df2e0bcbc0,0xe055f6e055f2e051,0xe5d1e0812df065f1,0xe05d5d4e055f1e01,0x55f5e05d5d05d5d6,0xbd6b6b1e40e6b3e0,0xc0dfac0df6b4e0bd,0xe00e46b6b3e03e4a,0xbdbd6b6b1e40e6b2,0x4cc0dfcc0df6b4e0,0xc3e01e40e6b0e04e,0xecc2e0bafaaf4e0c,0xf6e067f3e0cccc04,0xe02e34f1e9c4e067,0xe9c5e09c5e067f0,0xe13e067f1e09c9c0,0x1c12df115e00e3c3,0x3c4e12e05e10e00e,0xe07e10e00e14e00e,0xe11e01e10ebd1e15,0x1e15e05e101e303,0xdf1eec0dfae1aaf1,0x1e12df0caf11412,0x16e6b2e9d551e31e,0xded0e0baf6bf12df,0xec0df5e9ded5e9de,0xed1eec0df512df6e,0x1e10e53300caf5e,0x1e155ffc0df5e10e,0xe3022df1167f1caf,0x3c0d0df0d0df5300,0x1022dfaaf0e12df0,0xdf5e7d02e7d00501,0x1e1d0df4e01e0d0,0x2df5e0baf122df2e,0xe32e09e30e02e502,0xe02e533e00e31e00,0x50053e04e50557,0xe34f4e1002e1055,0x34f1134f0e1007e3,0x1000e34f3c1e334f,0x2e90f03301013c00,0xe01e34f5e03e90f0,0xe30ebd0e31e00e38,0xe01e4b0e07e33e03,0x3001e32]) (by decide +kernel)
def n39_d7_4 := decStates n39_I wBank 9 48 [0x2c029bc8716014fe,0x1c58774550e5f21c,0x72fa1487161fd6d4,0x47e3dc39765f4290,0x7f7b0f70f1fc8c3f,0x52f8343fc5c7f898,0x3a578f83a5da283,0xa2ecbe7d074bbab,0x788a0217d325d97d,0x5898087d2ecd4043,0x437ab0bb021fcb,0x1f7285d9a8fd5d8b,0x142ec586fca17626,0x768a351fb425d97f,0x5a28f75da284c7da,0x65f2ed142c37eb0b,0x228bf73228bd4500,0x545e8507fa10ff42,0x4228b745098bb451,0x7124516e8a1496f5,0x2feda8a27d14432d,0x5867a28584fa2858,0x14c5d8]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_4 : LevelN true n39_T 7 n39_d7_4 := n39_g7 (decHints n39_P 811 [0xd1d0031e503c0bd0,0xf1d1d005501e34f1,0x2e1d331e050e034,0xdf17e02e1dd7e16e,0x4e517e00e12e0222,0xe50034f3e356e300,0x36e00e1ae0ae1500,0xdf6e40e100e10e43,0xffe4774422e4322,0x4fe4322df6e436f,0x41e34e40e56e41e3,0x111e605e11e4333e,0xe1c0e11c4e12e1c,0xe8f5e40e31c1c1e3,0x115e90efe46e96e4,0x40e82e303fe46e30,0x92eec1e31e603e14,0xeec0e1ec1e19b12e,0x40e6c5e7ecec1e30,0x1e140e74e45e3ae,0xe10eab12eeb663e1,0x30e1c0e11c1c0e41,0xe2b0e11f5e21c0e,0x10e2b0e10e3552e1,0x10b0b112e2b3302e,0xd2e10b0b337d7d2e,0xe2422df1e0f0b337,0x2e01e7aa8e00e3c1,0xf1e101e13e077022,0xe1622df5d0df33da,0x22df22eaf1722df1,0xe83e5a22df553e39,0x101e12e51e91e124,0xdf6e3a22dfdaf3e,0xd22dffaf0e177f6d,0x9bf440e8e22df1e3,0x477f5b7e8622df0e,0x21e8eaf200e22e84,0xf5201e844faf210e,0x1e4910df84b2d22d,0x2df51e80edb550e9,0xb5b5d5b5b1e855e2,0xdbdb1d04229c2245,0x3ab4424b2004b4b4,0xe5b77f4804f22df,0xfab00e2faf4ab420,0xdf4ab484b0e2d22d,0x3e10e9cdb4b55e22,0x132df6e3032dfdaf,0x2df332df0e1232df,0x13c2e1532df1e343,0x30ea0f4e195f95f1,0xe30e4b56f11e4b2e,0x30ea0f0e1a0fa0f0,0x11c1ca0f90fa0f0e,0x31c1a0f1c4b166f0,0xf632df90f90ff8f3,0x2021ea0f5e1c2e90,0xe140041e30ebb1e1,0xf90f4e10e1c0e6c3,0xdf732df3e1c2e390,0x3e5d232dfbe1c832,0xf1e1c5b5b1e8d0df,0xdf8d0df5d5dd1fd1,0xc0e5dd2f09f5b8d0,0xe1c0e8d0df77f5d1,0x2021c1ca32df0bf0,0xf11221ca0f9c1bf0,0xe1c2ea0f3e9c332d,0xe9ce1fe1f1e1c220,0xf9c1c0e9cb3fa3f0,0xd32dfc32df1e1cfa,0x1ea0f4d432df1c1c,0x9d0dfbbe32df0e1c,0xdf664d21c1c9d0df,0xe1cd22dfc60dfc60,0x551c1c11220ea0f0,0x2e31c4e161e10e1c,0x331c1c1101e10eab,0x57e4b3b3b3e13e1c,0xf1e10bfad0df0e35,0x42df11c32df1f32d,0xe532262e3551e30,0x32dfbd0df2e38e4b,0xeab2e353d32df4ba,0xb32f30e4b0e43e30,0x1c1e4b0e1c0e30e4,0xf10e1d0331d330e,0xde2f400ab0e595fa,0x2df1d00355e22df1,0x532df33551ca0f14,0xf00551c1ea0f0e1d,0x1f46fdbcd0dfcd0d,0xecd0df0e1c0e1d8,0xb1eebabab7e50e1c,0x3eeb4b4]) (by decide +kernel)
def n39_d7_5 := decStates n39_I wBank 9 48 [0x547ed305857c447f,0x76d8bb351fb125d9,0x33510cfd5d9a80a7,0x44c7daec4c173e97,0x3eed8bb131f7125d,0x3b21898fb5d8980a,0x597ebb1f176931fd,0x62c37df4bb2eeacb,0x2ecbf5d8bcbfb62e,0x2c33d762c029bf33,0x3ebb598b0deb6aec,0x52ec586fc7d762c3,0x4043ee326a021fb0,0x1771435010fd8c89,0x5fc504c043ec7804,0x28bd8a2a0beab810,0x31e0f7141e177143,0xff578a17f141317,0x1fb6c509f140ff57,0x5010fd848ff14161,0x7d9a886043f6246,0x48626021f7121301,0x42fc7c042eea83f,0x892a0d47ed58]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_5 : LevelN true n39_T 7 n39_d7_5 := n39_g7 (decHints n39_P 650 [0x19b1100e12ebb4e1,0x5bbbba3ebb0e1bb1,0xb2e4b554eeb1e46e,0x42df45b40bf04005,0x42df4342df45b5d2,0x5b45b44088d1f44,0xdf0e42e22e4a32df,0xf24212245e244dd0,0xc32df0400224e41b,0x4ab88e1f429c4224,0x2e4bd32df0242440,0x1ebb2e4b1e1c4d4d,0x4b1c0eeb3e4b0e1c,0xd0df1e24e13e1c4b,0x32df11eded0e10ee,0xd0df2e33eeb2eb0f,0xe1042df053242dfe,0xd0dffd0df2414000,0xe0e0df0e24521abf,0xeb2e4b24b1e32e20,0xb342df0e0df2e70e,0x4db1d0542df0e324,0xab4224b4b44542df,0x4b71e0df4b4b4424,0xb8847ab40e82a04b,0x3e31e4b3e50e4b4a,0x55850edb74e54eeb,0xd42e855142dfdbdb,0xbbc4e84642df4db1,0x622df422cc2245b5,0xe2742df45b40e5b0,0x2e11e2e0df722df3,0xe0df2e322111e525,0x24220eaf53742df2,0x42520055922df242,0xaf1101e121910df4,0x1e1942df842df33d,0x2df22b42df1a42df,0x42df5b7eec53e3c4,0xfbcbc60ff2f3ebc9,0x2bf2e3e0dfbc622d,0x8ec3e0df3e0df3bf,0xcec8800ebc0eec0e,0xa42df1187f101e1e,0x2e0df2e329f13e9d,0x52df14bf0e12bf1e,0x9b252dfde9b54e31,0x2df6e9d76f2e9d4e,0x3bf6e2e0df1e9d72,0x1e36b16b11e2e0df,0x2df02ec4e0df5335,0x2df21109b87f2035,0xcccc91fc3f3eccb4,0xeec0e83eeccceaf,0xc42dfecec8800ecc,0xdf4e0dfec5103f7d,0x19f01187f14bf452,0x2df2e7d552df7d7d,0x21e4e0df5eec7d92,0x19b752df20652df0,0xc3e10770e50e4c1e,0x9b11000e10eec0e6,0xf3e31eec5e37d0e1,0xecec0e32eec1e342,0xff4f2e536e5001e8,0xe8ecec551eec5501,0xe811881e13e85e32,0xcbc852df445b21f8,0xd2cccc422430f5bb,0x5025eec5503e5ada,0x52eec1e4c119b520,0x52e10e5e0df4e21e,0x5e0df2e322111e52,0xf4202a00e53852df,0x21910df6e0df6e0d,0xcd4f0bf4952df045,0xa52df4b0df5bb]) (by decide +kernel)
def n39_d7_6 := decStates n39_I wBank 9 48 [0x6a1997b12350ccfd,0x287c5cc48d43e3e4,0x2029eb1235014fd3,0xbdb6448d47ac48d,0x35172bf35178bf35,0x7a6c1f4d8052f5f4,0x2af8d45eaf8d4053,0xab3517a6a21814f,0x4484c173ed566a2f,0x3511176260b814fb,0x6d2e262eece262ed,0x45dab04c5d478025,0x18bb8d0989b8d09,0x3a13176260313626,0x6eba262ed74262e9,0x45dc30445dd644c5,0x98bb23898bbb589,0x62111770d13176b6,0x18446dc484c223ee,0x536c4c22029f7121,0xbb5e098ba130880,0x9771613176c113,0x26dc484c013ee76,0x112130]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_6 : LevelN true n39_T 7 n39_d7_6 := n39_g7 (decHints n39_P 663 [0xfb52df7e0dfbc5b4,0xbc862f000e5b1e31,0xe31f0ebc01e31f0e,0x2b1e31fbc5bbc5b3,0xe2b48f02b2b0e02b,0xfb52df20fa52df5,0xbfc52df412df17f2,0x2dfe52df0e01e2b5,0x20f20f62f5e2b0c5,0xe2b0e48f62ff52df,0x52fce2b48f48f003,0xe2b512df20f000af,0xf852df20f242df1,0xf0e2b005bf02e2b2,0x5bf055f27f00062d,0xf9bf3e81e00e80e0,0xe8009bf9bf88c52d,0x162df3e0e52df05,0xd1f07fe00e8262df,0xd1f885b9e048d1f,0x2bfe0d1f885b13fe,0xdfe0710df88342df,0x9bf462df8362df80,0xf2f1df7e8062df2e,0x2df1e801e9bf8865,0x762df008662df856,0xe84e8b862df0e8b,0xf86fa62df00962df,0x812dfb62df003f1d,0xc62df88442df1e8b,0xf1e01e9bf1e8b3e0,0x462df0e80088062d,0x5b8e50f0e84be0df,0x50f0e5d5b62f000e,0x5d5b5d5b405d5d1e,0x2df081e50f885b5d,0x320df3e80e01e826,0xb9e00e21f5b0afe0,0x5b13fe021f5b21f5,0x80f08fe016f5b21f,0x26b6b0a50df42420,0xf0de0df242024424,0x3e42003e26b4b0f7,0xe80e088be0880e0,0xe05e408fe0be42e0,0x2df3e6b441e03e4b,0xdfce035f01e46bd6,0xfe413fe0f62dfe62,0xe62df4e01e45e004,0xe0f62dfe62df5e0,0x6e09e401fe000fe4,0xde004fe4be0f62df,0xe405fe0abab882e4,0xe00eee0df3e49e07,0x429e0072df88240f,0x2172df213fe00e42,0xe0488214fe0272df,0x9b001e9b8e09b02f,0xf1e6b02fe0424200,0x3af03e40e6bd62d,0xb000e6b8e06b6b6e,0xe404fe07e40e02e6,0x20e40e27e4de05,0xe420e425e4372df,0xe045f0246b6b27e0,0x9b9b0472df7e0225,0x572df09b004b4b00,0xf229e0672df4400,0xf6b0209472df3e08,0x58f6b6b4e02e6b97,0xf2e02e6b2e06b58f,0xf7f00f0df880097,0xdf006b6b0097f0e9,0x6b995e6b97f01f0,0xe400fe0672df0dfe,0xe2421226e47e004f,0x25e4872df0020e40,0xe00e9b4e6b4421e4,0xf1df0246b6b206b2,0xe84887e00e85e0e,0xf2ae0572df00e80,0x2e6b86b6b053f008,0x6b2e053f53f6b0e0,0x882e02e]) (by decide +kernel)
def n39_d7_7 := decStates n39_I wBank 9 48 [0x26101f62602804db,0x6e363dc6e245dc48,0x389034bb890981a7,0x1f71254098fb068f,0x7d8cc4c5dc486626,0x2426029e71213014,0x58947bb64484c79c,0x44c5d2fc4c5dcf87,0x29f62611814fb5f,0xa79af84c5daf84c,0x3174ab1317643130,0x5685c17c961fd562,0x1eea60e2ed70962f,0x5ef014976981fc1c,0x1ede0272eeac292,0x2ac272be14272dde,0x331495ef71ed7a3f,0x7e24832ec7c292ee,0x5faa07c5dd22245,0xccbf1f0ccbbab2a,0x1fb68cc9f9a8ff56,0x33161]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_7 : LevelN true n39_T 7 n39_d7_7 := n39_g7 (decHints n39_P 653 [0xf0df3f0df6e6b2e0,0x80f2b8e01e80e03,0x72df20044f472df0,0xb0a7f7e04a72df49,0x409fe0a7f5e09b02,0x10070f04fe00cfe,0x70f6b6b0022b70f0,0x72df26b6b110e02b,0xe2baaf4afd72df2c,0xdf0e01e2b7bf6bf3,0xbde9b2b2b06bf082,0xf0047f21e2b1e9b2,0x82df21e2bbaf182d,0xbf001fe2b382df22,0x2df482df00e2b007,0xf2cc22fc32df4297,0xe214e2cc242a72d,0x1e31fcc0e9c0e31f,0x1e31fcc2cc20ecc0,0x67ff3f7bf0e080f,0x7f85f0df1e00e80e,0x88000e897f116bfa,0x582df7e0082df0e0,0x88211fe088682df0,0xcfe41cfe0782df,0xe09c9ce1fe1f1afe,0xf88213fe0e1f8829,0xf06f0df8809fe0e1,0x12f8840e6b106f0d,0xc21e50f0e96e250f,0xc2409c9c1e50f0e9,0x2df081e50f8829c9,0x620df884e01e868,0xf29e00e30f20afe,0xf230f213fe030f23,0xecb002e709fe026,0x1ea0e61ecb2e3002,0x5edc5e3111ecb2e7,0xc3ea07077882df72,0x30020ecb0ea221ed,0xb2e71ea0e61ecb2e,0xeed1e02b2b111ec,0x3e2b1eed5e2b1e5,0xe2b1e9b1e2bbe9b0,0xfe2b1e51e2b3eed1,0xfe02e51e2b0eed01,0xb0e70f3e11e02203,0x7e02e32b2b4e10e2,0xdf0e0f5e07e0b2e1,0xb0e70f3e11e0b982,0x2b1e32b0e10e00e2,0xc12df0e15af2e25e,0xe9b00fe2b1e31e2b,0xe32e2b1e9b1e2b3,0x11e8008103e11e2b,0xb111e02e10b0b2e,0xe900fe0a82df1e0f,0x8b1cfe05e92afe05,0x7e12e00f0e03e32e,0xe01e3002e2b0e11f,0x482df119b1100e19,0x1952df1e9f0df6e1,0xf54e3b1f1b82df0e,0x2b0df3caf0dfaf0d,0x400e1482df0c82df,0xdf1e20e1422a054,0x82df0f32df110ebf,0xfbf0df0e32eeb02c,0x42dfb82df053a52d,0xf0dfcf0df2514110,0xdf0df4e2752180fc,0xe322113e5252e10e,0x40e53b52dfdf0df0,0xfef0dfef0df52024,0xe31f7eeb7521ff0d,0xb1155231f31f6c55,0xb1e30eeb1e5220ee,0x570e31f70e31f4ee,0x5db005dbdb0e572e,0x1e31f]) (by decide +kernel)
def n39_d7_8 := decStates n39_I wBank 9 48 [0x121f034fb9c448bb,0x780a5dc487c053ce,0x61f17756890f8fb1,0x2243e3cc7c272eea,0x161b76d890f8dbb6,0x7c5dabc7c5dc487c,0x5db47c5dce07b9c0,0x4bf99c48bf1f0b0b,0x3de242c029bf5602,0x1216014d7ab4480a,0x5a247bd5a240d3ee,0x72fead121619f6ca,0x1a5dd58125fd596,0x2b0b0afab008bfab,0x6f128516f1278177,0x21619e451de24452,0xdf8fc48586bdb62,0x44a142c35e250a16,0x7e5f2fc585fd387f,0x50b0bb5f8b0bea72,0x7335f17ed95f17af,0x27e9a3faf8580537,0x584faf8585fdb57c,0x5f0]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_8 : LevelN true n39_T 7 n39_d7_8 := n39_g7 (decHints n39_P 794 [0x82df2b2e13e2b4e1,0xe92f1e2b0e02e2bd,0x112b2b12b0e92f01,0xe16b6b103002b11f,0x1df1e16bf11e99b1,0x1f7e150e3c52df00,0xe82df02e001df0e1,0xcaf3e17bf0e10e01,0xf82df2e35bf001df,0xf101df101df2b110,0xd82df2b103501111,0x302df1e2b0e00e2b,0x101df5250e1e12df,0xb10110e70f4e2b1e,0x1f3e11e0331e52b2,0x2b002b0e10e2b0e1,0x2df0e92f2b2b112b,0x3e52df201df3e308,0xb2b2b0011092df1e,0x2e01e32e2b1e36b6,0x55eded1e56b0e5,0x402df552b2b00355,0x100e5f82df51e2b5,0xe10e301df1e1226e,0xe39d3e302192df2,0xe2b1e1f52df301df,0x4e19b2e01e9b2e11,0x300221e111f15e2b,0xf0e1502df10e2b11,0xa50df2e11e2bf12d,0xfbe2ba50dfa50df1,0x2b0e9b0102e16e70,0x2b501df501df001e,0x58f58f0058f58f2b,0x2b3e311f37e2b5e3,0x1f2e52211e00e50e,0x1e2b0e3001e2b0e1,0x82df2e2b0e56af50,0xfe82df03c0e2b55f,0x8bf080f00e32e08b,0x1df601df022df2e0,0xf0e0b7f17bf03c60,0xff82df0504f2e080,0xdf601df601df00b7,0x50e80e0756bf1910,0x5588550e855881e,0xf70f701df701df11,0x2b492df0a82df70,0x2df03c801df801df,0xb57af7e5592df08,0x5492df0e92fe0f0e,0xd1411692df0e0b7f,0x180f901df901df27,0x1df7d2550a01df2,0x70f21a01dfb01dfb,0xe0d82df2b792df2b,0x2df2b122df902df0,0xdf992df2892df242,0xdf0e70f4e2b1e701,0x2b2ba92df2b2b982,0xe2bb92df2ba82df,0xc92df008bf080f0,0xb0e50e1a92df0f7f,0xe557f2e00e3550e0,0xb92df92f0ee0f0b0,0x3e2b4e11e0bb7f5,0x4e30e2b2e13e2b0e,0xe33b3b1e180e1885,0xc01dfae350e30e83,0x92df32e9162df1e,0xe03592df0582df99,0x92df91ec01df1e30,0xdf3e3e92df301e9d,0xf2e57501e4b0ec01,0xdf5e9262df6ec01d,0xe0b2e34e56e9682,0xe0555e80e02e54e3,0xe50558af1e055051,0x1e588550e8551e80,0x5e04b4b2e01ea3e0,0xa22aa22e4b8e06ca,0x3e4b3e01edb03c2a,0xaa22e4b8e03ca5e0,0xb001e88e03c3c1e8,0xc1e8aa20e86e0dbd,0x542df001e88e03c3,0xe10e12f3e80e04e8,0xeeb0e4b2e70e12f6,0xb12f0e71e12f0e70,0xffd8812f12f444b4,0xeb50f12f8dbdb712,0xf50f6c4b5e50f5e,0x34e4b221eeb1e4b5,0x50f0e70eeb2e4b1e,0xb77db7750f4b4b0e,0xe1dfdbe0df0e84b4,0xb1e950f12f1e8990,0x1ddb1ddb001d5aba,0x2e50f1d]) (by decide +kernel)
def n39_d7_9 := decStates n39_I wBank 9 26 [0x5f9989cbf99870bf,0x304e0537c581b029,0x65f529565f5287f1,0xb0af558b0beb6aa,0x3b448ff0a2196f3a,0x58f7151d9776d1d9,0x70f1617f6d5517c3,0x161768f1fe3e1b2f,0x5a2c2fe3e272dde0,0x73b0585dab4585f2,0xbf8503cb75c8b0b,0x3416]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l7_9 : LevelN true n39_T 7 n39_d7_9 := n39_g7 (decHints n39_P 379 [0xf12ffd884b4b012f,0xf0e08bff92df0012,0x4b0f7fab0a2df180,0x1a2df00f7f080f00,0x52e01ea2e0550b7f,0x2e03e58e06ca5e05,0x32e58e03ca5e03e5,0xe5ce03c77e05e,0x51e0778e00e3c3e5,0x4e02e30e50076e05,0x13e00e55e31e02e3,0xe10e1c0e6c0e102e,0x4b4b0e64e4b0e1c4,0xa2df02b2b1e1c0e3,0xe70f7e2b5e312002,0xe90e32b30e2b2e30,0xe1d02df3e12b111,0x2b2b03e2b0e12e2b,0xb1e9b1e2bae9b0e3,0x22df0e1c02df21e2,0xe300fe2b2e31e2b2,0xe03c77e05e31e2b0,0xaa1ca0f1eb0e707c,0xeb03c50413f55114,0xe6c0e102e144242,0xe19b11000e10eec,0xec0e355663e30eec,0xe2b0e70f3e5771e,0x12df000e30012100,0xb551a2df4e2b0e53,0xae053a2df02e52b2,0xa2edb03c2aa22aa2,0x1e88e03c3c1e8a,0x1e8aa20e86e0dbdb,0x42df001e88e03c3c,0xe3c3e50e80e04e86,0x76e0551e0778e00,0xb22e80e03a2df84e,0x40fd12f0e8ebe]) (by decide +kernel)
def n39_d7 : List (List Nat) := ((((n39_d7_0 ++ n39_d7_1) ++ n39_d7_2) ++ (n39_d7_3 ++ n39_d7_4)) ++ (((n39_d7_5 ++ n39_d7_6) ++ n39_d7_7) ++ (n39_d7_8 ++ n39_d7_9)))
theorem n39_l7 : LevelN true n39_T 7 n39_d7 := (LevelN_append (LevelN_append (LevelN_append (LevelN_append n39_l7_0 n39_l7_1) n39_l7_2) (LevelN_append n39_l7_3 n39_l7_4)) (LevelN_append (LevelN_append (LevelN_append n39_l7_5 n39_l7_6) n39_l7_7) (LevelN_append n39_l7_8 n39_l7_9)))
def n39_x7 := toC16 n39_d7
set_option maxHeartbeats 0 in
theorem n39_len7 : 458 = n39_d7.length := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def n39_g8 {W : List (List Nat)} (hs : List Nat) := levelStep_fast (Wpart := W) (nl := 458) (nx := n39_x7) hs n39_cfg n39_l7 n39_len7 rfl
def n39_d8_0 := decStates n39_I wBank 9 48 [0x323fd247fa4aa4bf,0x61fecca92fd503f8,0xfea94c97e031fec,0x3b5497ca90e97c99,0x6d526a2f552042f9,0x25faa4525faa44c5,0x2a4bf54814bf892a,0x495497ca91617f6d,0x7952a82f952192fa,0x25f2a4065f599525,0x98ba549a8bc54a6,0x125497ca91497ca9,0x7adaa92f952052fa,0x7641fe683faa4585,0x131766a1917b251f,0x642c2feda322fc64,0x721c4c5d21cd45e0,0x4be8921cbe438a4b,0x1617d6d4397c8702,0xd8ff0e1fd0e]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_0 : LevelN true n39_T 8 n39_d8_0 := n39_g8 (decHints n39_P 2272 [0x60ea1e43f0e1b0e0,0x43f1e1ba6a61e02e,0x60e1b10f10f2ea1e,0xe1ba6a63e04e1b0e,0xf223ea1e43f1eac5,0xf3e43f3e1ba7774,0x1e1b2e10f0e1b3e1,0xe1b1e10f63f3e10f,0x1b1b5e43f3eac06f,0x2e1ba2f1e1b9e43f,0x1b0e6084f051f1e4,0xfa90cf9ae5fb8f1e,0xe60e1b2eac4e694,0xe61b660e49b20e0,0xf6e63e1bf5f0e69,0x1bb0f2e62e1bb0fb,0xe07721e1b3e000fe,0x111df3e61e1b1e32,0xd6606f9b66e68f2e,0x68d6600e6c8f0e62,0x1e62e7c1e67c7c6e,0x61fae111df667c7c,0xfa4f5e68f1e111df,0xf751e3bb14d12e68,0xf0e40f0e671f5773,0xe72e6aa6a0e31ef1,0x2ea1ef1f1e40f8d0,0xe760e760eeb6a6cd,0xfcdcd0e60ecd660,0x2b4ff1f1e40fb2f4,0xf7703ea2ef1fd8f7,0x97ecd40f6ecd221c,0xfae40f4ecd3b964e,0x5e926f5e99e40f16,0xc2f3a3a35ef1fc4f,0x2e902e80a2ecd2e9,0xe311df6c6c7e6d4f,0xe6e4f0e67c7e93,0x1df6e93e2dae60e9,0xe4b22f9e983f6e31,0x697793f6e981ad12,0xf1e41f0e63e8d0e,0xe41f3e7a72ea1ec,0xe766aa6a0e31ec0f,0x2ea1ec0f0e41f660,0xf760e760eeb6a68d,0xe8d11e8fc0f36f41,0xc0f5e41f3b3bf8f5,0xcbcb1e8d078d8d5e,0xd1e6cbcb94fa09f7,0xda3f5e8d4ec0f1e8,0xf56fae41f746f4e8,0xec0f66f5ec0f1e41,0x55b3f77d2f3a3a32,0x1b2eac6e63e1b577,0x60e01e65e511df0e,0x1f0e60efbe2f32f6,0xe43e63e1bf2f0e68,0xfe1ba3f2e602e60,0x11df1b1b5e511df0,0x2e61e1b1e31e01e5,0x3f660efb78fbe63b,0xf2e611df4e693e66,0x76f660e4d1e65e78,0xefb00e619f0e6c3f,0x611dff4fae611df0,0x12e78f60f5e78f1e,0xf729f7ab1e3ab14d,0x1df5e63b2e603f91,0xad1e65e911df2e81,0x5f0e601f42f660e,0x8e6fb7e60efb00e6,0x1df52fae811df46f,0xdf86f5e911df1e81,0xf1e3ad1ad12e911,0xfe1b49f39f713f7d,0xe1b2e45e85f0e00f,0x3f5b16fb2f61f5b3,0x1e3d5e85f56f36f8,0x3df4f5b4e1b2e3d0,0x1b5e85f3d3d52f0e,0xcf02cf1e01e85f1b,0x49b2009b20e1b003,0xac0e02e8c5b1df0e,0x1fa1f44004001b0e,0x1b2e43e1b3e0202a,0x22f226fb4fa4f23e,0xc01e8c5e1b66fe8f,0xf0e8c60f24e1b2e8,0xd3f00fe1b8c8c86,0xe1b3e46e1b0096f,0xe1b6c6c3e03eb0f,0xa2f01e14e04e35e0,0xe00eb0f7e02e31e0,0xc3e10eebfae01e31,0x151f02e7c6111e7,0xeebfd2f0e3c2f0e3,0x12e7c611e7c63e11,0xeebf3eeb1eb07c0e,0x1a6f11a1f0e12cf3,0xb10e014cf2e1d3f1,0x6116e2de3f0e30e3,0xe6c116113e2d611,0xf3e0159f4e10e54f,0x90e70184f4e10e54,0x2d6e11e54fb3f779,0xf13cf54f2eeb1eb0,0xe1b0e0b6f772e196,0xf770e1b0e41e38f0,0x67797760e790e773,0xe31e38f1e1b5cf77,0xf0e729f771e1b6d2,0xe6d671e6d60e713,0x1e31e38f1eac7e1b,0x71b70e1b3b1e3c6f,0x894fa569fa86650e,0x6615f3e5c66d6f66,0x11e02f0e1b2eac,0x41e02f0e1b2e00e3,0x8db871f5db0e1b0e,0xc5c1e02f1e1b593f,0xf91fdb1e1b0e5c05,0x1b5c49f39f5c5c03,0x3f5e1b70b6fe3f3e,0x2e061e1b0e10f1e4,0x6fe1b6cfa6a79f6,0x43f1b1b5e43f3eac,0x10f2e1b89f1e1b9e,0xe6025f099f0010f,0x6f33fa23f7cf1e1b,0xe1b9eacf6faa9fe,0x6e2f32f665e0c0df,0xbb9f0e68cf0e61b6,0x2e603e6b0f3e63e1,0x5e0c0df00fe1b07f,0xe31e01e0c0df1b1b,0xf2ee11df3e61e1b1,0xd1dff11df66ef11d,0xd1df0e6c3f76f660,0x1df6e641f6600e61,0x9f2e679f660e7cf1,0xdfd9faee11df1e6c,0xd1df5ef11df1ee11,0xe3bb14d12ef11df4,0x7d1dfacf79cf7bb1,0xa60ecd1ef1f1e40f,0x1f7bcf766c9f66a6,0xf9d1dfae40fbcf4,0xf1fad1df5ef1f9e4,0xef1fcd1dfbd1df4e,0x1df77dd1df3a3a35,0xdc0acdcd07fbaaed,0xcdc33f7dcdcccf77,0x6c6c7e6dcf0e1dfd,0x665e121df3e021df,0xe62e1df0e601f42f,0xf7e62d7e640f6600,0xdf4e1dfae021dfec,0xe1df5e121df1e021,0xe34c1ad12e121df5,0x1dffcf76e1df74c1,0xf5e41f40fbcf78e,0xcbfb70a078d8d5ec,0xcbcbf6fa9e1df7cb,0xe8d3ec0f0e41f1e6,0xcf766a07f66cfa60,0xae1dfae41fecf66b,0xfbe1df5ec0f1e41f,0xdf77e9f3a3a32ec0,0x3fe1bf9f77cbade1,0x9f1e1b0e3d1e85f0,0xae1df4e1df9d1dfd,0xe01e85f1b1b5e85f,0x7f0e1b000af017f1,0x1b0eac0e02f1df02,0x1f4f1df003f1df00,0xe1b0037f01af0ea,0x1df4d1df1e1b0e8c,0xfe1bbe1df5e1dfad,0xb008f1df07f1df00,0xe1b8eacb0fb0f4e1,0x8e035f0e02afce00,0xe30e089f00b0fb0f,0x162e10eebf20fe01,0x330199f02e7c61fb,0x5feebfe9f33dd1df,0x5e221df1eebf17f0,0xf7e221df3afbf1df,0xb45f14e221df7f1d,0x2af14afef1df003,0xf30e045f5e3bdd3e,0x2dfb1615aff3f047,0x6c302df0e54f612d,0xf15e321df3e54f6c,0x502df402df003b45,0xd2e10e54f3e035f1,0xed1df770125f02d2,0xf0afae54fde1df77,0x8f1df5e321df1e54,0x3b45f2e3b4e321df,0x1b7af04f06af702e,0x71e1b0e6d1e38f1e,0x3f76776e1df779cf,0xc0cfe1b902df7673,0xe38f1b1b5e38faca,0xf336af7747f31e09,0x35f700c02df8af57,0x9af3e1b3bd02df00,0x6f02df0e09af1b1b,0xf212df112df012df,0xe1b6eac6312dff6,0x1e02af412df5e02f,0xe1b9af1b55f512df,0xcf1e1b0e5c1e02f5,0xe1dffcfccf7d1dfa,0xb5e02f02fe1bf9f8,0xaff3f1e01e02f1b1,0x9af1b0e07af04f05,0x6641e0600fe00e1b,0x6c4e01bee01eeb00,0x21df65f0e0924fe0,0xb64b03e3b1e4b1e4,0x21df42e962e964b4,0x99e421df812dfae4,0xe900fe3bce9aaf5e,0xf1e067f2e900baf2,0xe3b1e621df0e521d,0x6509d9d669d9d663,0x3fe521df7677655,0x21df1e521dfc12df,0xe3b4e621dfcafde6,0x65f5e12df70000f,0x22df50f12df73e,0x812df04fe06c6c7e,0xe040cfe0c12df0e0,0x1b1b29fe045b45b2,0xe0caf0e0aaf04fe0,0xb08fe0442422e046,0xf12df770e9ce00e1,0xe3122df71e0991e0,0x222df76e03c77e07,0x2df080e00e7075e0,0xdfd4420e065f0532,0xe0778e01e721dff,0xdf500baf8ce00e1b,0x76e0dbdb0400022,0xc5e3dee64f2e3d0e,0xf64f5e921df5e3d6,0x22df1e01e921df64,0x3e8c0e64f00daf04,0xf921df2e064f2ebd,0x4722df0622df921d,0xfebd5e8c1b3e8c0e,0xebd00922df0eaf00,0x21df006ebd1eb0f4,0x77f0e0a22dfce0a,0x5eb0f0e09eb0f1e,0x3fe7c3e0faf1bfe,0xf03fec21df7e7c3b,0xd21df1ec21df422d,0x21dfe22dfd22df5e,0xdf14ed21dfeaf7ed,0x32df032df003bf22,0xdf3b3b8e0a22df11,0xdf50232df30e0f22,0xdf0ee21df5e2d332,0x1dfb21dfb21df432,0x22df15ef21df3ee2,0x1632df532df003bf,0x7e2d3bae2d3e077f,0xee21dfdafaee21df,0x1df922df7ef21df1,0xf3b3bfaf1e3b4ef2,0x732df303e3bf22d,0x6d1bbe6d0bf832df,0xfbdbd0cfe64f02fe,0xeac0dfbdbd5eac0d,0x32df33232df31e09,0xe077f300a32df337,0x1bfbdbd1bf1ebd1,0xf0e64f6ebd5e5c0e,0xf1e0a22df55ecc0d,0xbd1bfbdd32dfc32d,0xfebd7e5c1b6e5c6e,0xdfbdbd5ecc0df02,0xdf0332df51e01ecc,0xbd1bfbd0e00bf832,0xf32f0efb0dfbe46e,0xf11fe4e32df9e4e2,0x602fe4f32df0e475,0x33e4042df0e498e4,0x3e7b6c6c4e61e41e,0xe600e69b20e40e6,0xc2e68e47b66142df,0x3e7b1e100fe7b6e5,0x1e7b1e30e7b11772]) (by decide +kernel)
def n39_d8_1 := decStates n39_I wBank 9 48 [0x7d431fc003fd847f,0x52fe241d2fd761d2,0x43a5f8740a5fdb03,0x142ecbf5d810be21,0x6cbf450febb4517f,0x35d9a8bda60ff4c5,0x17f585d97ebb1317,0x3b2fe24bb2fd7629,0x6c865faec0a5fdb1,0x7b6aec9fb6aecbf5,0x17ebb1613ebb1617,0x141fe28042fe3204,0x217b321fe64042fe,0x42fc4c042ecd40,0x448085f8a4085fd6,0x3fb68109f21810bf,0x517a2c0213e2c021,0x4052f6d86a2f6246,0x982e5d9a8865e9a,0x3b13084bb5a898bb,0x11e131]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_1 : LevelN true n39_T 8 n39_d8_1 := n39_g8 (decHints n39_P 2048 [0x1b444e97e481f6e4,0x75f4e4242df22fe4,0x402e4342df2e31e4,0x8e93e2c6c6c6e6ce,0x8e45c66442df0e60,0xe9be2c6e93e6d2e6,0x5e91e2c1e4b2c2c5,0x2df403dfe4f2f6e4,0x61b2e6de41e34454,0xbe32df2e6331dfce,0xe61e7b3e690e60ef,0xae7b6e44e6642df6,0x331df7b7b5e331df,0x1e13e7b1e31e7b1e,0x41163e10e0b0ed7f,0xb0e3552e1411611,0xe302e12e7c6110b,0x1742df1140e12e0b,0xe0b842df0b3e10b1,0x8e00e3c1e70b4e31,0xd2e04773e063e7aa,0xdf7e02ecd61e70ec,0x1e11e03e341e0942,0x1441166114114116,0xb4e10e8b0eac1161,0xe8b0ef60df3e70e8,0x2e18b8b1e74b6e10,0xe08b772e11e8b770,0xe3c33e06334330,0xce0633443e30e58e,0xdf774e0330aa2e01,0xf66a42df8e94e431,0x6c42dfae63e9b42d,0x92bf6e431df2e93e,0x98187f12e4b3bf9e,0x10e531df0e14bf6e,0x4b14b02d0e11e63e,0x4bfb11e60e10e63e,0x1152df1e531df3e3,0x4b1e30e4d252df4e,0x1e6011352df3e4b1,0xe88f0e98f0e1fb11,0xf2e3441452df4e10,0xe163e11e88fc42d,0x4b4b0e63e4b14b66,0xdf0e1552df88f2e3,0x852df1e3752df652,0xf0e88f6e2d952df1,0x1df3e88f6c6ca52d,0xb52df1c1c0e65e83,0xc9c1c1c5bf1c52df,0x2e831df6e2d4d4d9,0x42df6e2dc3f76f66,0xae88f3c42df2e2d6,0xe831df1e88fe52df,0x2df4d12e4bf52df7,0x262df11c162df106,0x462df31c362df0e3,0x7b0e6662df562df3,0x3e42e62eeb1e4b0e,0x67b7b1e62eeb4b4b,0xb98f4b5e7b0e4b2e,0x7b0e51eeb1e4b7b7,0x68e42e7b762df57b,0xf06fe7b04fe6d19f,0xf7b7b5ea31df3efb,0x62dfeb1e7b9ea31d,0x1eeb0eb5bf4b04b8,0x3e7b962df2e7b0e6,0x3d2bf5b0dfe7b1e4,0x52df61f5b5eb31df,0xbe52df552df05b01,0xf5b2eb31df1e45e7,0xbf1e3d7b7b5e3df4,0xdf7b7b5eb31df442,0xdfa62df1e7b1eb31,0xe7bd62dfc62dfb62,0x62df0e49b2449b23,0x42427b2efbf1e8ce,0xc3bf2424278f78f4,0x20252dfa4f25e7b8,0xc5e7bf52df652df0,0x8c7b7b5e8c60f5e8,0x62dfee7b0e43bf1e,0x272df172df072dff,0xdf1e7b10f87f3e7b,0x4d752df2e4d1ec31,0xe4d64d21e7b062df,0x31df44372df4d4b3,0xd27b7b4d4dc31dfc,0xd7e7b487f4e10f64,0xb1ec31df7b7b98f4,0x7757b7b111e4d7b7,0x10115bf110116115,0xb0e98f0e1fb0e161,0x10e7b4e37b4e10e7,0x31e7b162df11004e,0xb114e7b2e31eeb0e,0x3e10ed31df0e10e7,0x3b0e14110113b116,0xeeb1eb0262df113b,0x3e31eeb611fb2e10,0xf0e1a62df1ed31df,0xf62df11472df1178,0xe754e341572df2e1,0xb2e31e4b0ee31df0,0xeeb4b4b2d2e4b74,0xdfe31dffb1e764e7,0x72df4b1ee31dfb62,0x8f1e4b672df4b4b0,0x1872df77497f4e37,0x8f0e190e10e9cd1e,0x2df4e10ef31df0e9,0xe10ef31df2e74197,0xf2e70eeb2e4b14b6,0x1172df1c62dff31d,0xfb33033a72df772e,0x633fbfb336633033,0x771e141df1e041df,0x1df0e041df3e3534,0x362df33000e31e14,0x1df141df0eeb3eb0,0xdf041df2e30eeb14,0x2e3272df141dfd62,0xb2e31e4b0e7b0e75,0xe70eeb4b4b2e40e7,0x79e7b41e91e71e90,0x7b5e35e4b7b7b98f,0xe7b0e94455a7f71e,0x62df0e373f71e4b3,0x72e241df5e43e7b4,0x91e6d0e7b5e6d29f,0xe241dffbfbe7b4e4,0x1e31e7b1e4b7b7b5,0xc1e7b6e5ca7f7b7b,0xe7b0e98f556551e5,0xe50e34d4d11eb5f0,0x2df0051eb5f0e7b2,0x41e7b962df7b5556,0x5c7b5591fb5fb5f4,0x1eb5f5e7b44bf51e,0x7f77b55a72df97f5,0x72df4e5c1e44e7ba,0xdf51eb5f7b2efbfc,0xf57ba7f7b6bf5d72,0x1f51eb5f3e7b5c4b,0x62df852df5352df7,0x5f5e7b762df0e7b6,0xde7b5e5c03fdb3eb,0x41df0e13e7b5eb5f,0xe51507c0e17e90e4,0x2e3fb11e60e10e61,0x2df2e17bf1e441df,0xdf0e532e5152e308,0xe603e11e541dfa42,0xb11e62e515660e10,0xdf1e541df3e31e6f,0xdf11282df12e9182,0x4e341482df0e1382,0x2f7e7c582df7e7c5,0xe7ca42df7e7c01f4,0xf682df03fe541df1,0x2df5e641df1e541d,0xdf7e641df882df78,0xfa82dfecec5e9982,0x7cececc82df1b82d,0xe933ec1ad1adad3e,0xe82df53d82df3550,0x5651e92e8b42df66,0xdf1e88e563e42e65,0xe90e8741df1e8811,0xbe5c1e5992e85510,0x5cb42df01fe5c05f,0xf3e841df06fe2c1e,0xe941df2c2c5e941d,0xdf505f82df81e2c9,0xe9880e6588508c82,0xf5b5e2c3e5c0e2c0,0xf83f85ea41df3d2b,0xc682df182df0807b,0x2f2e3dee2c6e45e2,0x41df2e3d2bf6e3d5,0x2c1ea41df2c2c5ea,0x2c192df88092df1e,0xc3bf29b21e49b23e,0x20082df22f25e2c8,0x45e2c982df382df0,0x442422c0e841df6e,0x6e8c86f22e488299,0x8bf00fe2c2e8c3bf,0xc10f87f3e2cb7f88,0xe2c1ead6b006b1e2,0x92dfad53ead6ad21,0x2e10f6ad2adad444,0xdfad7e2c0e10f87f,0xd411adad22c2c741,0x61157752c2c111ea,0xe1c82df11011011,0xdf5e30e2c6e10e2c,0xe32c4e10e2c0e741,0xdf0e10e2c114e2c7,0x5152e18d3e10eb41,0xb41df4e3fb1e162e,0x592df12e9092df1e,0x341692df2e18bf11,0xec41df0e37c0e54e,0xfbfb3e5351e32e90,0x5343e91ec41df633,0x7f9192dfc41df6e3,0x6e93e2c6d9952e3b,0xfbe6d2e44e9d82df,0xe2c6d6d2e96e6d13,0x2c1e4b2c2c6e901f,0x2e85544992c2e91e,0x41df3e53e85001e9,0x5811e9811df880e7,0x80e54bf0e539f2e8,0xe42e9558851e95e,0x93f2e93e2c5c4bf5,0x3e5c3e2ce82df585,0x1ed41df2c2e841df,0x5c49f6e5c9988585,0xe2c5ed41dfbe2c5e,0x92df1e48f0dfe0b3,0x2df892dfbcbc61f7,0xbc0017f2cfbcbc99,0xbca62df1e0b422df,0x92df5e48fbc092df,0xf0b0b7e48fb92dfa,0x8bd92dfc92df3e48,0x92dfe92df6e05e0b,0xfe02e0b0e0d92dfc,0x2df0d1f88b62df19,0x3d042e00a2df0f9,0x3e085f4e01a2dfee,0x80e08b02fe0e92df,0x3e8b3a2df8b2a2df,0x2df4a2df1e5d83f8,0xdfc92df5ee41df5a,0xfe8b1e05e8b0bd92,0xaf3cf1ee41df04,0x8c62df1e8bdaf5d0,0xdf8b8b5ee41df5d8,0x2dfc92df1e03ee41,0xe03e8b6a2df1e0d9,0x2df7a2df1e03d3d9,0xdf11fe00b03fe08a,0xe021f192df21fd62,0xac8e41e06a2df06f,0xf2e40e00e9b1b2e4,0xe49b9b440e9bf41d,0x3e41e9b441e9b00f,0xfe4e62df6e45b1df,0x400aa2df09a2df04,0xfe4ba2df3e005fe,0xa2df0e0ca2dfde00,0x9b9b9e004fe4de0d,0x3e01b2e0ac4e00e4,0x9b9b000e9b051df,0x44242ce01e9b04fe,0xea2dfce0ae408fe0,0xa2df5e43f1df04e4,0x4fe00dfe48c4e4f,0x2df1e01b2df0b2df,0x3e03b2df2b]) (by decide +kernel)
def n39_d8_2 := decStates n39_I wBank 9 48 [0x3b86098bb13028bb,0x977621317626111,0x4262ee76262ec4c0,0x980a5ddb04c5dc4,0x703f2e07f21898bb,0x10c97e081fea63fa,0xfe291397eb41fc5,0x7f14808bfb18fe27,0x7c48525fce47f010,0x4bf892a0bf14814b,0x90f8bb198ff1219,0x14b789014bf1f0f7,0x7ab0ff568917f120,0x17f6c8916f121397,0x2c2fedb1227edb12,0x797e3fc48584fc48,0x76c1617efa1ed7e3,0x5f0febe0297e2f1f,0x1330297ed90297a]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_2 : LevelN true n39_T 8 n39_d8_2 := n39_g8 (decHints n39_P 1924 [0xf4b2df1e08c8c4e0,0xe01b2e0ac2e05b2d,0xe06b2df0e0151df3,0xb03fe02e9b7b2df0,0x1ffe044242be09b9,0x4f1df000fe48b2df,0xe09b2df9e013fe4,0x20e43e9bbe0ab2df,0x1dfacac1e9bbb2df,0x2df6b0e00e9b3e25,0x351df351df9b9bcb,0x8e9bba2df1e9b1e4,0xb2df000e02f8b2df,0xf4001af21e41e9bd,0x51df442421e4622d,0xdf0fb2dfeb2dfee2,0xe251df001c2df0c2,0x3fe0db2df03fe00,0xfe08c4e42c2df4e4,0xb3c2df20e45e9b23,0x9b3e451dfacac1e9,0x9b9b4c2df6b0e00e,0xe9b6e4551df551df,0xf3e9b92e9bea2df3,0xdf40037f21e45c2d,0x451df448821e4722,0xdf887c2df6c2dfee,0xdfee0ae40e8008c2,0x7fe014fe4ee05c2,0xf0e0cccc9a2df9b,0xdf009b9c2df0b0ee,0xf9bcc2dfbc2dfac2,0xf68f4e0ec2dfdc2d,0x2df0fb2dfeb2df68,0x2df0e0b007c2df6c,0xdf0d2dfcccca4ffc,0x7f1dfd3fcccc1d2,0xcf62df1e0beafcc0,0xd2df04fe0bcc8bfc,0xf6e05e0b8b3d2df2,0xe03d2df2d2df4d2d,0x5d2df06fe02e0b0,0x8072dfbe06d2df4e,0x8d2df07d2df0e1f8,0xd2df0afe08c042e0,0xf1e09b808b02fe04,0xdf1e9c22f89b9d2d,0xe8b6e00fbd2dfad2,0xe8b0b3d2df2d2df0,0xe09c9caa2df0e05,0xc2df992e08b0e00f,0xb008c2df881c2df0,0xf9c008f1df96f0e8,0xc88172df1e8b922d,0xd2df2d2df00fe8b9,0xfe03e8bcd2df1e03,0xdfdd2df1e08c8c0f,0x2dfbe00b03fe0ed2,0x6fe030fb7f30f27,0xe63e1b6e0cd2df,0xe65e1b5e3b9b20e,0xe65e1bfd2df0e69,0x5e1b4e3b0e10f0e0,0x1b10f6610f10f0e6,0xe07721e1b3e000fe,0xb1e651df5e1b1e32,0xdf60e2df61e1b3e3,0x5e651df00fe1b1e2,0xb5e3b1e651df1b1b,0x3b1e751df1e0b1e1,0xdf560df651e0b3e,0xe5560df560df6556,0xb5e751df08fe0b1,0xdf2e2df5e751df0b,0xfe3b5e751df3e2,0xb60e940e90e0be0b,0xe05e8b2e3b8e95e8,0xe8b3e3b1e4b0e8b1,0x98b8b5e9be8b5e91,0x1e10e43e8b7e3b3e,0x3a2f010e44e00eac,0xbacac3e0b0fb0f3e,0x332e02eeb5e00e1,0xdf0e090efe01e69e,0x1afe01e602fe04e2,0xf115e00eac3e1911,0x36e2df018b115e2d,0xe38e00e0b0ee0f5e,0xee0f61414161ae00,0xe2df6e501df0e0b6,0x8b9e2df18e2df9b7,0xe0b1e00bae2df0b,0xba22df0e12af2e1,0x501df00fe0b1e31e,0xe0b1e501df0b0b5e,0x2e700fe01e0b0e32,0xe0fb042e0be2df06,0xe075f4e0ce2df19f,0xeac3e10b11990ff,0xe3de2df010b114e0,0xe35e00e8b0e00f5,0x6c1e960e940e9de0,0x8b990b7e93e8b6c,0xf0e135f2e10e8b1e,0x5e9be8b5e91e8b77,0xe05e91e01e4b8b8b,0x40fe01e30060403f,0xe10e0b0ed7f3e10b,0xe33e08b8b111e0b3,0x2df19e04e100e300,0xe06e2df01e12e0ee,0x3e10b116e8b00e39,0xde2df01e14e00eac,0xe8b0ef60df3e13e0,0xaf112e0990e35e00,0x111df0e102e39e0f,0x7cfe2df112e68f0e,0x10f2df0262df110e,0xb617c7c1e1d2f330,0x2df1e111df1e31ee,0xf111f2df12e68f79,0x3bb12f2df2e1fc2d,0x43e11e851df0e54e,0x2e31e7c64e5152e1,0x51df892df1e851df,0xd2df113f2df12e9,0x54e331f14f2df2e1,0x951df2e851df2e65,0xf2df0e62e7c0e65e,0xc1e6be7c0e600e65,0xfae851df7c1e63e7,0x951df1e851df992d,0xd12e951df1d2df5e,0x576f2df751e3ad1a,0xc5f1e14f1e17f2df,0x2df8f2df12b1e11e,0xec5feded1dc2df9f,0x9d9d1f2df11e14f1,0xbf1df19d9d3f2df1,0x4f3e5151d22df0e1,0xdf11e14fa92dfde1,0xf2df2b2bbf2dfaf2,0x2b2bef2df1df2dfc,0xf2df0eed1ed10eed,0x3df35ededaf2df1f,0xf9d9d9b103df5300,0xec5f9b1e14f203d,0xdf9b403df303df9b,0xe14f0ec5f9b2bec2,0x2df9deded3afa6f1,0x2df2b742df9d2be2,0x6e14f9d592df9d47,0xdfed2b1e14fb92df,0xdbf2dfed14f2bee2,0x1603df2b503df2be,0xe10eb51df0ed7f3e,0x45f3e11e01703df2,0xf6eb51dff22df1e1,0x3e1bf2df12e9c92d,0xe01803df0e12d2df,0x9903df34e3b13b11,0x1eb51df4e93b3bde,0xfaeb51df2e5156e1,0xf2e9af2df5e9d92d,0xb81a03df14e93d2d,0x2f2dfb03df2e90e3,0xdfef1df7d4f2df7d,0x5ec51df5150e1032,0xf2e44fe0fe0f4e0b,0xb44f44fdf2dfcf2d,0xdc2dfc03df2e44f0,0xb803dfa03df0e44f,0xe13e0ae2df0b10e0,0xa03dfd03df00100,0xe0be03df50b0b0e5,0x4cf1e44f0e0b1e02,0x1e0b132df7d004af,0x7d7d6f03df0842df,0xd572df7d7d6013df,0xbdec51df7d692df7,0xb0b5e44f3ee0f8e0,0xec2df113df5e44f0,0xb6e2df1e0b3e44f,0x3df00e0b9213df2e,0x2e0bae2df0b0b080,0x7f3e1003e0b313df,0x68f68f0e10e0b0ed,0x13df110e0413df11,0xe12e0b4e10e00b15,0xb11ef2df11501df0,0x30e0bae2df0b3e10,0xe31e4b1ed51df54e,0xed51df6e93e4b752,0xe9ff2df9e9e92df6,0x3d03df08e94d2df2,0x713df3b613df31e0,0xe9d7f3ce0bce38e9,0xb7e90b99503df32,0x31e0b2e31e93e01e,0x8f0e0b0e055813df,0x336f2df3373f31e5,0x31e0b232df0e347f,0x1e58fe0f07fe0b1e,0x8f0b0b6e58f003df,0x334e03e0b0e93e5,0xf3e5813df0b0b033,0xe0b1e53f0e0b0ed7,0x13df150e3b553e03,0x6e0b3e5f3f3e5335,0x3f53f603df52e53f,0xdf0b50e81e53f0b5,0x903df50e01e0b313,0x813df30b00b03df5,0x3f0b1ee0f2e50b0b,0x13df051e02e0b3e5,0xbb13dfa13df0e09,0xf51e53f2e0b813df,0x5afe3f57f2df5571,0x3f06fe0b332df500,0xb0b6e53f103df1e5,0xe0b8bb03df903df0,0x8f3e65e0be03df0,0xe65e3b5ee51df2e,0xe61ecd00e6c13df,0x5ee51df4e08fcdcd,0xdcd66cdcd0e65e3b,0xfae08fcdcd0e966c,0x5ee51df1e08ff92d,0x7705e3b2e4b7d2df,0xee51df1e08fd13df,0x99606e13df03e3b1,0xe08f0a2dfae08fcd,0x2e98d2df5ee51df1,0x61dff13df9905e3b,0x42dfabf07ef0f1e0,0x61dfabf99672df09,0xf1e061df1a2dfae0,0x90cef0f5d2df5ef0,0x3c3c1e8aa7023df9,0xdf897f008b3e88e0,0x5c0400f13df0d13,0xe8002f1e0023df9e,0x1ebbf608b6e80e00,0xf0e03e161df6c4e0,0x91bbe075f2e05d2d,0xbf88872df02fe01e,0xe90ffe0de161dfb,0x8f0e90e10e90e9c0,0xdf4e11ea8f123dfa,0x10ea8f2e750f1223,0xe70eeb4e4b14b6e,0xe1ad2df14a2dfa8f,0x2ea8f3e6323df772,0xe62e2d0e65e361df,0xe61e2d00e6423df0,0xd2e62e361df3e2d0,0xfaea8f60e91e62e2,0x5e361df1ea8f5a2d,0x34d14d12e4bbd2df,0x23df7523df750f1e,0xe461df0e9723df6,0xd7f7e91e8b123df1,0x2e11e00f0e95e00f,0xf432df0e1302df,0xf5e9be00f5e91e,0x3c2e91e00f3e900f,0x3df90f90f800f3e9,0xdf2e90e8b2e00f22,0xdf402df3e03e9703,0xf1e8b2e814b1532,0x900e8100e13e91e0,0xe8b3b3b1e84e]) (by decide +kernel)
def n39_d8_3 := decStates n39_I wBank 9 24 [0xa4f90c0a5bccc7f,0x60149f16014bfb68,0x6743faac7e558fe2,0x5f90c585fdb4865f,0x362a5fb007fb6b00,0x57db4885fc547fb,0xb0bf1606cbfb68b,0x3f1609cbf598feb3,0x617e2c0797f1f161,0x10a1fe142]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l8_3 : LevelN true n39_T 8 n39_d8_3 := n39_g8 (decHints n39_P 1017 [0xdf59f1e561df1e8b,0xe8b632df90f00502,0xf6823df90f90f681,0xb90f88972df90f90,0xe561df3e00f06fe8,0x1e8b9e561df8b8b5,0xb923df2e8bde2df,0x9880e9088703df00,0xb998b8b1e90e8b0e,0x2fe3b03fe9713df3,0x7501e4b1e661df90,0x661df890df0e90e5,0x9cd2df5e96a2df6e,0xe9acac0e9523dfbe,0xe4b6e8b2e04e90b7,0xe8b732df0e36af71,0x98b8b6e9ce8b5e91,0x998b9903e91e03e,0xacac0e8623df4480,0xb12e80b0b2e90e8b,0xf60dff60df1e84b4,0x4f2e80011e90e8b,0xe81d88a72df832df,0xb03df5903df1e95,0x1d93f80e00e91e80,0xe00f723df323df1d,0xb03df903df1e98b5,0x81d1da23df3e8b0b,0x3e3f0df8b0e00f0e,0x1e8b99881e0b23df,0xd007afb6f1e3f0df,0xe3f0df00fe8b0bf1,0xf0f2e18f3e63e8b5,0xe600e6c23df0e6de,0x6def0f4e18f3e8d0,0x8d668d8d668d8d0e,0x7a2dfae18f8d668d,0xfdd2df5ef0f1e18f,0xf0f1e18f5770aef0,0x8f68d606d23df07e,0x1e18f8a2dfae18ff,0xaef0fed2df5ef0f,0x3fe0f23df0e23df,0x4e00bee01e300604,0x90e0033df24fe06c,0xdf336d6d0e30b0e0,0xe30b330b0bce0e23,0xe02e36e03c37e05,0xb0b00b0b552e00e5,0xf059e00e3c3e5000,0xf555c5c2e533133d,0xb0e0033dfae0f23d,0xe56e055000b550,0xb2e31e4b0e7b0e70,0xe70eeb4b4b1e47e7,0x4b1efbf7e7b44e92,0x61e77b70e7b3e31e,0x69b20e40e62e7b2e,0x4be7b233df0e600e,0x2e6d1e66d6d1e64e,0x1e1ae7b3e40e91e6,0xb1e31e7b1e4b3e7b,0xae0b6e38af3e31e7,0x9333df32e9e0fe0f,0xb1e08e0b3e90b1e,0xb1e30b0e3007e90e,0x6f141614162e10e0,0x222df00c02df57fc,0xe0b1e31e0ba32df1,0xf433df5e761df08f,0x90b0b9e761df533d,0x1e92e0b1e0be0b4e,0xf336d6d0e30e0b00,0x330b330e9de0633d,0x37e05e3d02df330b,0x30e0992e099ae03c,0xe90c1ed5f1e51e30,0xf71e4b7e0c885831,0xc9e9a7f71bf0e39a,0xe48e9813dfbe9ce0,0xe92f0e7b0eac1e50,0x962df7b5733df002,0xb2efbf6551e5c0e4,0xe35833df2e92f0e7,0xdf53e7b0e5d6f440,0xc6550e47b7b55a23,0x120e2c2e841df1e5,0x1e87b7b3e858121,0x5f2e5c4e2c500850,0x855e8c72df558551,0x20e40e62e2c3e62e,0x2c933df0e600e69b,0x4e62e5c1e6ce5c7e,0x23e2c1e100fe2c5c,0xe01e81e30e2c1177,0xe92f0e0b0eac3e50,0x3df92f92f02f02f0,0x50e0313df0b588a3,0x2e92f0e0b0ee0f3e,0x339e2df155b33df0,0xdf4e0b0e5412df00,0xaa833df0b0b55b23,0x33df054e03c3c1e8,0x3df001e88b881e0b,0xdf5c0400d33df0c3,0x1e0e33df006e8d72,0xb5e8913df54e002f,0x50b551e88b8b0e81,0xe0f33df555c5c0e,0x33df5e00b00acac,0x58e00e3c3e50b55,0x56e0552e05043df,0xb00f00f1e8ebeb10,0xf150e01e961df0e8,0x42e8043df0889e2d,0xc32df512df4143df,0xb881e961df7e86bf,0xdf1e8b0e83e8b0b0,0xe8b4e8b13df5a13,0xe155f141614162e1,0xe8b1e31e8bd32df0,0xdf8b8bde961df08f,0xe8b0b9e2df11e961,0xe3513df17e8b007,0x1e8133df]) (by decide +kernel)
def n39_d8 : List (List Nat) := ((n39_d8_0 ++ n39_d8_1) ++ (n39_d8_2 ++ n39_d8_3))
theorem n39_l8 : LevelN true n39_T 8 n39_d8 := (LevelN_append (LevelN_append n39_l8_0 n39_l8_1) (LevelN_append n39_l8_2 n39_l8_3))
def n39_x8 := toC16 n39_d8
set_option maxHeartbeats 0 in
theorem n39_len8 : 168 = n39_d8.length := by decide +kernel
def n39_d9_0 := decStates n39_I wBank 9 17 [0x7c321fd523f2a47f,0x3faec7f0e8fe871,0x2c0fe261ecd43e81,0x7ed83fc487f148ff,0x7fb68fe431fc0a3,0x16]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l9_0 : LevelN true n39_T 9 n39_d9_0 := levelStep_fast (nl := 168) (nx := n39_x8) (decHints n39_P 876 [0xfb5ea1f5ec7f0e3b,0xa2f663f74f1b1b0e,0xf6b8f84f51f61b1b,0xa1f5ec7f94f0cfe5,0xfb1b2efb3b1efb5e,0xefb06f0efbf5f0e,0xf61faec7ffbfbc8f,0xea1fa4f5ea1f1ec7,0xf3b71f3b73f3b1b2,0x7fd8f1bb4f1b3bb2,0xcf1b0efb1ea1f1ec,0xfc2fc4f26f1b16f1,0xf1ec7fe4faec7fd4,0x3b1b2ea1f83f5ea1,0xb3b36f3b93f3b22f,0xa1f3b3bf8f1be8f1,0xeb61df5ea61dfa1f,0x3b1b0e3b09f3e3b5,0x6efb46f0e3ba3f0e,0xfaea61df7efb1e3b,0x5eb61df1ea61df56,0xf05e3b2eb61df66f,0xefba1fbefbb3f0d2,0xa21df32faea21df5,0x61dfe2f5ec61df1e,0xf2f3b81f3b64f2ec,0x64fc3f64f3b76f3b,0x61df0e0c9ed5f19f,0x4f43b63b4a2f65ed,0x1f629f460f60efbf,0xf5f2efb3e0c03f49,0xb42f2efb0c0c2efb,0x5ed61df00fe0c1ef,0xf1e0c1ed61df0c0c,0x61e0c86f52f05f01,0x61df5ee61dffb13f,0xf3b63b39f51f65ef,0xb1df3cf7b7b2cf49,0x1df5efb7b7b60f65,0xb42f5efb06f62ef6,0xee61dffbfb13f2ef,0xf61df1ee61dfd3fa,0x6f7b2ef61df96f5e,0xfb6f59fe3f7b4cfa,0xfd6f7b69fc6f7b5c,0xf5e071dffb13f615,0x63b79fe5f65e171d,0xf99f2c2c89f6cf3b,0x8f9efb2c2c91f625,0x71df2efb13f6efbc,0x1df1e071df7cfae0,0xf33f2c2e923f5e17,0xf92cf6f99a9f2ce6,0xf03fe0c07fb9f98c,0x6f3de4f61f1e271d,0xf3dd3f1e0c32f3d5,0xf0c0c5e271df3d7c,0xf0d1df1e0c1e271d,0xdf1e0cd9fc9f1d1d,0xc2ed5f9cf8c8c4d1,0xd1dfbcf7d1dfacf0,0xbd1dfad1df0e75f9,0x4f1e0cdd1dfcd1df,0xce2f8c66f8c83fa,0xfe0c8c23f8c96f1e,0xf0e1dfccfed1df00,0xe3b1e051df5e0cdc,0xcf3b2e1df3b1e0c3,0xfa6ffb3bfb2e3be,0xd5f08fe0c10f33f1,0x1df0c0c5e051df3e,0x3b0c8e3b1e0c9e05,0xf0e3b4e1df3b1e0c,0xa2f6e1df3b3b5e1d,0xc6ed5ffcf01eb0f,0xb3b1e0c5e151df0e,0xe1df09e1df8e1df3,0xcde1df0e9fbe1dfa,0x22f73f1e151df1e0,0xf4cf1e0c81fb0f00,0xdf02fe0cb0fe6fb0,0x1e151df0c0c5e151,0x7f0f9f1b0e3b0e0c,0x5f1e960df0e0c001,0x27f7c7c51f0af1ec,0xb93f71f7c7c2f1df,0xb01f7c0bf2f7c3b3,0x960df7ca9f7ce3f0,0x1e960df0d1df03fe,0xf4f1df3f1df5ec5f,0xaf4ec5fed1df7ec5,0x7f1df0b0be7f37f1,0xb0b9e1df2af8f1df,0xe3bf9f3b0b0e3b0,0xf0b3b3b37f1af35f,0xf1df45f0b3afbf1d,0xb1e471df1e371dfe,0xd9959f005fcd03e3,0xb2e3b47f3b4af3bc,0xd1dfae371dffb3bf,0xf5e471df9e371df1,0xdff3f3b4e471dfcc,0x4e3b35f3e3b5e471,0x2df2e3b1b05af990,0xe2de5f93be7f3b30,0xee7f502df402df1,0xdf3ee7fd5fd5f6af,0x960df37f1af5e571,0x8be9f97af04f8b8b,0x571df1ee7f0e3b8b,0x6f2d3b3b36fb2f1e,0xd99b6f8b52f2d8b7,0xdf1ee7fc9faee7f2,0xe571df0e1df5e571,0x37f1af3b17f3b8b4,0x957f98b902df1e3b,0xfbfb1e3bc02df8af,0x71df9afd02df1e3b,0xe3bf02dfbef0f5e6,0x71df960df3b3b1b0,0xf086f8d07ef0f1e6,0xae671df8df6f8d5c,0xf5ef0f1e671dfd9f,0x2df0902dfcef0fdc,0x51df1e0c112df001,0x6dd2f6de8fb4f1e3,0xf9969fc6f1e0cc3f,0x6d312df212df6d8c,0xcfe0c6d6d91f96d,0xc0c5e351dfd5fd5f,0xf1df1e0c9e351df0,0xdf012df57f993afb,0xfe9f93b9512df412,0xf0c0c65f3e0c3b55,0x5c60f812df0e1b65,0xe0c6ed5fbafaaf1e,0x9e1df67f5e551df0,0x12df3bcaf3bc12df,0xf5e0c65f0cf12dfe,0x3f5cf8fd8f1e551d,0x15fd6f1e0c19f5cb,0x2fe0c5c07fb9f5c,0x551df0c0c5e551df,0xafef1df45f1e0c1e,0xc112dfc02df8af5,0xe0c65f0e]) n39_cfg n39_l8 n39_len8 rfl (by decide +kernel)
def n39_d9 : List (List Nat) := n39_d9_0
theorem n39_l9 : LevelN true n39_T 9 n39_d9 := n39_l9_0
def n39_x9 := toC16 n39_d9
set_option maxHeartbeats 0 in
theorem n39_len9 : 17 = n39_d9.length := by decide +kernel
def n39_d10_0 := decStates n39_I wBank 9 1 [0x3f]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem n39_l10_0 : LevelN true n39_T 10 n39_d10_0 := levelStep_fast (nl := 17) (nx := n39_x9) (decHints n39_P 40 [0xf74f1e75f1e771df,0xfb0c51ffba2ffb63,0xffbe5ffbb8ffb84f,0x1e771df0cfae771d,0xf0c2e75f94f5e75f,0xa4f61fc8f0c06ff5,0xb2f0c71f0c73f]) n39_cfg n39_l9 n39_len9 rfl (by decide +kernel)
def n39_d10 : List (List Nat) := n39_d10_0
theorem n39_l10 : LevelN true n39_T 10 n39_d10 := n39_l10_0
set_option maxHeartbeats 0 in
theorem n39_L : LowN true n39_R n39_T 11 := lowSearch n39_B n39_l10 (by decide +kernel)

def raw : Nat := 15982243671203160064
def wit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [0, 5]⟩, ⟨.not, [9]⟩, ⟨.and, [10, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.not, [8]⟩, ⟨.and, [2, 14]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [8, 5]⟩, ⟨.and, [16, 17]⟩], 18⟩
theorem legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) 13 :=
  ⟨wit, legal, by decide, witOK_sound legal (by decide +kernel)⟩
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf raw) t) : 13 ≤ t := by
  by_contra! hlt
  exact tooSmall_two_not (T := raw) (Tp := n39_T) (V := 13) (p0 := 36) (p1 := 52) (p2 := 60) (p3 := 61)
    (by decide +kernel) (by decide +kernel) n39_B n39_L h hlt

end PEqualNP.Outside.V_meta_133814__k13

theorem PEqualNP.Outside.V_meta_133814__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15982243671203160064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_133814__k13.upper, PEqualNP.Outside.V_meta_133814__k13.lower⟩
