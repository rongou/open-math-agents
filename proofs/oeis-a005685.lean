import OMAStatements.S_oeis_a005685

-- Problem: A005685: Number of Twopins positions.
-- Credit: @nishanth83 (Nishanth Ulhas Nair)
-- Proof of Plouffe's conjectured generating function, following R. K. Guy,
-- Anyone for Twopins?, The Mathematical Gardner (1981): a(n) = (t(n) + s(n)) / 2, where t counts
-- all admissible rows and s the symmetric ones; both satisfy linear recurrences whose
-- characteristic polynomials multiply to the denominator of the generating function.

namespace Tw

/-- forbidden factors: `*0*` and `*00*` -/
abbrev p1 : List Bool := [true, false, true]
abbrev p2 : List Bool := [true, false, false, true]

def Av (l : List Bool) : Prop := ¬ p1 <:+: l ∧ ¬ p2 <:+: l

instance : DecidablePred Av := fun l => by unfold Av; infer_instance

def En (l : List Bool) : Prop := l.getLast? = some true

instance : DecidablePred En := fun l => by unfold En; infer_instance

/-- all lists of length `n` -/
def W : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n + 1 => (W n).map ⟨List.cons true, List.cons_injective⟩ ∪
      (W n).map ⟨List.cons false, List.cons_injective⟩

lemma MW {n : ℕ} {l : List Bool} : l ∈ W n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [W]
  | succ n ih =>
    rcases l with _ | ⟨b, l⟩
    · simp [W]
    · cases b <;> simp [W, ih]

lemma Cs (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((W (n + 1)).filter P).card =
      ((W n).filter (fun l => P (true :: l))).card +
        ((W n).filter (fun l => P (false :: l))).card := by
  rw [W, Finset.filter_union, Finset.card_union_of_disjoint]
  · simp [Finset.filter_map, Finset.card_map]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_map, Function.Embedding.coeFn_mk] at hx hx'
    obtain ⟨⟨a, -, rfl⟩, -⟩ := hx
    obtain ⟨⟨b, -, h⟩, -⟩ := hx'
    simp at h

lemma Co {S : Finset (List Bool)} (A B : List Bool → Prop) [DecidablePred A]
    [DecidablePred B] (h : ∀ l ∈ S, ¬ (A l ∧ B l)) :
    (S.filter (fun l => A l ∨ B l)).card = (S.filter A).card + (S.filter B).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_filter] at hx hx'
  exact h x hx.1 ⟨hx.2, hx'.2⟩

/-! cons lemmas -/

lemma Af (l : List Bool) : Av (false :: l) ↔ Av l := by
  simp [Av, List.infix_cons_iff]

lemma At (l : List Bool) :
    Av (true :: l) ↔ Av l ∧ ¬ [false, true] <+: l ∧ ¬ [false, false, true] <+: l := by
  simp only [Av, List.infix_cons_iff, List.cons_prefix_cons, true_and]
  tauto

lemma Ec {b : Bool} {l : List Bool} (hl : l ≠ []) : En (b :: l) ↔ En l := by
  obtain ⟨a, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  simp [En]

lemma St (l : List Bool) (hl : En l) :
    [true] <+: l ∨ [false, true] <+: l ∨ [false, false, true] <+: l ∨
      [false, false, false] <+: l := by
  match l, hl with
  | [], h => simp [En] at h
  | true :: _, _ => simp
  | [false], h => simp [En] at h
  | false :: true :: _, _ => simp
  | [false, false], h => simp [En] at h
  | false :: false :: true :: _, _ => simp
  | false :: false :: false :: _, _ => simp

lemma Xl {p q l : List Bool} (hp : p <+: l) (hq : q <+: l) (hle : p.length ≤ q.length)
    (hpq : ¬ p <+: q) : False :=
  hpq (List.prefix_of_prefix_length_le hp hq hle)

/-! counts of all admissible lists, by how they start -/

def ct (n : ℕ) (s : List Bool) : ℕ :=
  ((W n).filter fun l => Av l ∧ En l ∧ s <+: l).card

lemma Nn {n : ℕ} {l : List Bool} (hn : 1 ≤ n) (h : l ∈ W n) : l ≠ [] := by
  rw [MW] at h; rintro rfl; simp at h; omega

lemma CT (n : ℕ) (hn : 1 ≤ n) :
    ct (n + 1) [true] = ct n [true] + ct n [false, false, false] := by
  unfold ct
  rw [Cs]
  have h0 : (W n).filter (fun l => Av (false :: l) ∧ En (false :: l) ∧
      [true] <+: false :: l) = ∅ := by
    ext l; simp
  have hd : ∀ l ∈ W n, ¬ ((Av l ∧ En l ∧ [true] <+: l) ∧
      (Av l ∧ En l ∧ [false, false, false] <+: l)) := by
    intro l _ ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩
    exact Xl h h' (by simp) (by decide)
  rw [h0, Finset.card_empty, add_zero, ← Co _ _ hd]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [At, Ec (Nn hn hl)]
  have := St l
  constructor
  · rintro ⟨⟨ha, h1, h2⟩, he, -⟩
    rcases this he with h | h | h | h
    · exact Or.inl ⟨ha, he, h⟩
    · exact absurd h h1
    · exact absurd h h2
    · exact Or.inr ⟨ha, he, h⟩
  · rintro (⟨ha, he, h⟩ | ⟨ha, he, h⟩)
    · exact ⟨⟨ha, fun h' => Xl h h' (by simp) (by decide),
        fun h' => Xl h h' (by simp) (by decide)⟩, he, by simp⟩
    · exact ⟨⟨ha, fun h' => Xl h' h (by simp) (by decide),
        fun h' => Xl h' h (by simp) (by decide)⟩, he, by simp⟩

lemma C1 (n : ℕ) (hn : 1 ≤ n) : ct (n + 1) [false, true] = ct n [true] := by
  unfold ct
  rw [Cs]
  have h0 : (W n).filter (fun l => Av (true :: l) ∧ En (true :: l) ∧
      [false, true] <+: true :: l) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [Af, Ec (Nn hn hl)]
  simp

lemma C2 (n : ℕ) (hn : 1 ≤ n) : ct (n + 1) [false, false, true] = ct n [false, true] := by
  unfold ct
  rw [Cs]
  have h0 : (W n).filter (fun l => Av (true :: l) ∧ En (true :: l) ∧
      [false, false, true] <+: true :: l) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [Af, Ec (Nn hn hl)]
  simp

lemma C3 (n : ℕ) (hn : 1 ≤ n) :
    ct (n + 1) [false, false, false] = ct n [false, false, true] + ct n [false, false, false] := by
  unfold ct
  rw [Cs]
  have h0 : (W n).filter (fun l => Av (true :: l) ∧ En (true :: l) ∧
      [false, false, false] <+: true :: l) = ∅ := by
    ext l; simp
  have hd : ∀ l ∈ W n, ¬ ((Av l ∧ En l ∧ [false, false, true] <+: l) ∧
      (Av l ∧ En l ∧ [false, false, false] <+: l)) := by
    intro l _ ⟨⟨_, _, h⟩, ⟨_, _, h'⟩⟩
    exact Xl h h' (by simp) (by decide)
  rw [h0, Finset.card_empty, zero_add, ← Co _ _ hd]
  congr 1
  apply Finset.filter_congr
  intro l hl
  rw [Af, Ec (Nn hn hl)]
  simp only [List.cons_prefix_cons, true_and]
  constructor
  · rintro ⟨ha, he, h⟩
    rcases St l he with h' | h' | h' | h'
    · exact absurd (Xl h' h (by simp) (by decide)) id
    · exact absurd (Xl h' h (by simp) (by decide)) id
    · exact Or.inl ⟨ha, he, h'⟩
    · exact Or.inr ⟨ha, he, h'⟩
  · rintro (⟨ha, he, h⟩ | ⟨ha, he, h⟩)
    · exact ⟨ha, he, List.IsPrefix.trans (by decide) h⟩
    · exact ⟨ha, he, List.IsPrefix.trans (by decide) h⟩

/-! palindromes, built by wrapping -/

lemma Wi (b : Bool) : Function.Injective (fun l : List Bool => b :: (l ++ [b])) := by
  intro x y h; simpa using h

def WE (b : Bool) : List Bool ↪ List Bool := ⟨_, Wi b⟩

lemma Cw (n : ℕ) (P : List Bool → Prop) [DecidablePred P] :
    ((W (n + 2)).filter (fun l => l.reverse = l ∧ P l)).card =
      ((W n).filter (fun l => l.reverse = l ∧ P (true :: (l ++ [true])))).card +
        ((W n).filter (fun l => l.reverse = l ∧ P (false :: (l ++ [false])))).card := by
  have hset : (W (n + 2)).filter (fun l => l.reverse = l ∧ P l) =
      ((W n).filter (fun l => l.reverse = l ∧ P (true :: (l ++ [true])))).map (WE true) ∪
        ((W n).filter (fun l => l.reverse = l ∧ P (false :: (l ++ [false])))).map (WE false) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_map, MW, WE,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hx, hr, hp⟩
      rcases List.Palindrome.of_reverse_eq hr with _ | _ | ⟨a, hl⟩
      · simp at hx
      · simp at hx
      · rename_i l
        have hlr := hl.reverse_eq
        have hlen : l.length = n := by simp at hx; omega
        cases a
        · exact Or.inr ⟨l, ⟨hlen, hlr, hp⟩, rfl⟩
        · exact Or.inl ⟨l, ⟨hlen, hlr, hp⟩, rfl⟩
    · rintro (⟨l, ⟨hlen, hlr, hp⟩, rfl⟩ | ⟨l, ⟨hlen, hlr, hp⟩, rfl⟩) <;>
        exact ⟨by simp [hlen], by simp [hlr], hp⟩
  rw [hset, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map]
  rw [Finset.disjoint_left]
  intro x hx hx'
  simp only [Finset.mem_map, WE, Function.Embedding.coeFn_mk] at hx hx'
  obtain ⟨a, -, rfl⟩ := hx
  obtain ⟨b, -, h⟩ := hx'
  simp at h

lemma Pa {q l r : List Bool} (h : q.length ≤ l.length) :
    q <+: l ++ r ↔ q <+: l :=
  ⟨fun hq => List.prefix_of_prefix_length_le hq (List.prefix_append l r) h,
    fun hq => hq.trans (List.prefix_append l r)⟩

lemma Iw {p l : List Bool} (b : Bool) (hp : p.reverse = p) (hl : l.reverse = l)
    (hlen : p.length ≤ l.length + 1) :
    p <:+: b :: (l ++ [b]) ↔ p <+: b :: l ∨ p <:+: l := by
  have e1 : p <+: b :: (l ++ [b]) ↔ p <+: b :: l := by
    rw [show b :: (l ++ [b]) = (b :: l) ++ [b] by simp]
    exact Pa (by simpa using hlen)
  have e2 : p <:+: l ++ [b] ↔ p <:+: b :: l := by
    rw [← List.reverse_infix, hp]
    simp [hl]
  rw [List.infix_cons_iff, e1, e2, List.infix_cons_iff]
  tauto

lemma Aw (b : Bool) {l : List Bool} (hl : l.reverse = l) (hlen : 3 ≤ l.length) :
    Av (b :: (l ++ [b])) ↔ Av l ∧ ¬ p1 <+: b :: l ∧ ¬ p2 <+: b :: l := by
  unfold Av
  rw [Iw b (by decide) hl (by simp; omega), Iw b (by decide) hl (by simp; omega)]
  tauto

lemma St' (l : List Bool) (hl : true ∈ l) :
    [true] <+: l ∨ [false, true] <+: l ∨ [false, false, true] <+: l ∨
      [false, false, false] <+: l := by
  match l, hl with
  | [], h => simp at h
  | true :: _, _ => simp
  | [false], h => simp at h
  | false :: true :: _, _ => simp
  | [false, false], h => simp at h
  | false :: false :: true :: _, _ => simp
  | false :: false :: false :: _, _ => simp

/-- palindromes avoiding the factors, containing a `*`, by how they start -/
def qc (n : ℕ) (s : List Bool) : ℕ :=
  ((W n).filter fun l => l.reverse = l ∧ Av l ∧ s <+: l ∧ true ∈ l).card

/-- palindromes with no `*` at all -/
def qZ (n : ℕ) : ℕ :=
  ((W n).filter fun l => l.reverse = l ∧ Av l ∧ true ∉ l).card

lemma Lm {n : ℕ} {l : List Bool} (h : l ∈ W n) : l.length = n := MW.1 h

lemma QT (n : ℕ) (hn : 3 ≤ n) : qc (n + 2) [true] = qc n [true] + qc n [false, false, false] + qZ n := by
  unfold qc qZ
  rw [Cw]
  have h0 : (W n).filter (fun l => l.reverse = l ∧ Av (false :: (l ++ [false])) ∧
      [true] <+: false :: (l ++ [false]) ∧ true ∈ false :: (l ++ [false])) = ∅ := by
    ext l; simp
  have hd1 : ∀ l ∈ W n, ¬ ((l.reverse = l ∧ Av l ∧ [true] <+: l ∧ true ∈ l) ∧
      (l.reverse = l ∧ Av l ∧ [false, false, false] <+: l ∧ true ∈ l)) := by
    intro l _ ⟨⟨_, _, h, _⟩, ⟨_, _, h', _⟩⟩
    exact Xl h h' (by simp) (by decide)
  have hd2 : ∀ l ∈ W n, ¬ (((l.reverse = l ∧ Av l ∧ [true] <+: l ∧ true ∈ l) ∨
      (l.reverse = l ∧ Av l ∧ [false, false, false] <+: l ∧ true ∈ l)) ∧
      (l.reverse = l ∧ Av l ∧ true ∉ l)) := by
    intro l _ ⟨h, ⟨_, _, h'⟩⟩
    rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;> exact h' h
  rw [h0, Finset.card_empty, add_zero, ← Co _ _ hd1, ← Co _ _ hd2]
  congr 1
  apply Finset.filter_congr
  intro l hl
  constructor
  · rintro ⟨hr, ha, -, -⟩
    rw [Aw true hr (by rw [Lm hl]; omega)] at ha
    obtain ⟨ha, h1, h2⟩ := ha
    simp only [List.cons_prefix_cons, true_and] at h1 h2
    by_cases ht : true ∈ l
    · rcases St' l ht with h | h | h | h
      · exact Or.inl (Or.inl ⟨hr, ha, h, ht⟩)
      · exact absurd h h1
      · exact absurd h h2
      · exact Or.inl (Or.inr ⟨hr, ha, h, ht⟩)
    · exact Or.inr ⟨hr, ha, ht⟩
  · intro h
    have hr : l.reverse = l := by rcases h with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ <;> exact h
    refine ⟨hr, ?_, by simp, by simp⟩
    rw [Aw true hr (by rw [Lm hl]; omega)]
    simp only [List.cons_prefix_cons, true_and]
    rcases h with (⟨-, ha, h, -⟩ | ⟨-, ha, h, -⟩) | ⟨-, ha, ht⟩
    · exact ⟨ha, fun h' => Xl h h' (by simp) (by decide),
        fun h' => Xl h h' (by simp) (by decide)⟩
    · exact ⟨ha, fun h' => Xl h' h (by simp) (by decide),
        fun h' => Xl h' h (by simp) (by decide)⟩
    · exact ⟨ha, fun h' => ht (h'.subset (by simp)), fun h' => ht (h'.subset (by simp))⟩

lemma Qs (n : ℕ) (hn : 3 ≤ n) (s : List Bool) (hs : s.length ≤ n) :
    qc (n + 2) (false :: s) = ((W n).filter fun l =>
      l.reverse = l ∧ Av l ∧ s <+: l ∧ true ∈ l).card := by
  unfold qc
  rw [Cw]
  have h0 : (W n).filter (fun l => l.reverse = l ∧ Av (true :: (l ++ [true])) ∧
      false :: s <+: true :: (l ++ [true]) ∧ true ∈ true :: (l ++ [true])) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  have hlen := Lm hl
  constructor
  · rintro ⟨hr, ha, hp, ht⟩
    rw [Aw false hr (by omega)] at ha
    simp only [List.cons_prefix_cons, true_and, Pa (show s.length ≤ l.length by omega)] at hp
    simp only [List.mem_cons, List.mem_append] at ht
    exact ⟨hr, ha.1, hp, by simpa using ht⟩
  · rintro ⟨hr, ha, hp, ht⟩
    refine ⟨hr, ?_, ?_, by simp [ht]⟩
    · rw [Aw false hr (by omega)]; simp [ha]
    · simp only [List.cons_prefix_cons, true_and, Pa (show s.length ≤ l.length by omega)]
      exact hp

lemma Q1 (n : ℕ) (hn : 3 ≤ n) : qc (n + 2) [false, true] = qc n [true] := by
  rw [Qs n hn _ (by simp; omega)]; rfl

lemma Q2 (n : ℕ) (hn : 3 ≤ n) : qc (n + 2) [false, false, true] = qc n [false, true] := by
  rw [Qs n hn _ (by simp; omega)]; rfl

lemma Q3 (n : ℕ) (hn : 3 ≤ n) :
    qc (n + 2) [false, false, false] = qc n [false, false, true] + qc n [false, false, false] := by
  rw [Qs n hn _ (by simp; omega)]
  have hd : ∀ l ∈ W n, ¬ ((l.reverse = l ∧ Av l ∧ [false, false, true] <+: l ∧ true ∈ l) ∧
      (l.reverse = l ∧ Av l ∧ [false, false, false] <+: l ∧ true ∈ l)) := by
    intro l _ ⟨⟨_, _, h, _⟩, ⟨_, _, h', _⟩⟩
    exact Xl h h' (by simp) (by decide)
  unfold qc
  rw [← Co _ _ hd]
  congr 1
  apply Finset.filter_congr
  intro l _
  constructor
  · rintro ⟨hr, ha, h, ht⟩
    rcases St' l ht with h' | h' | h' | h'
    · exact absurd (Xl h' h (by simp) (by decide)) id
    · exact absurd (Xl h' h (by simp) (by decide)) id
    · exact Or.inl ⟨hr, ha, h', ht⟩
    · exact Or.inr ⟨hr, ha, h', ht⟩
  · rintro (⟨hr, ha, h, ht⟩ | ⟨hr, ha, h, ht⟩)
    · exact ⟨hr, ha, List.IsPrefix.trans (by decide) h, ht⟩
    · exact ⟨hr, ha, List.IsPrefix.trans (by decide) h, ht⟩

lemma Zs (n : ℕ) (hn : 3 ≤ n) : qZ (n + 2) = qZ n := by
  unfold qZ
  rw [Cw]
  have h0 : (W n).filter (fun l => l.reverse = l ∧ Av (true :: (l ++ [true])) ∧
      true ∉ true :: (l ++ [true])) = ∅ := by
    ext l; simp
  rw [h0, Finset.card_empty, zero_add]
  congr 1
  apply Finset.filter_congr
  intro l hl
  constructor
  · rintro ⟨hr, ha, ht⟩
    rw [Aw false hr (by rw [Lm hl]; omega)] at ha
    exact ⟨hr, ha.1, by simpa using ht⟩
  · rintro ⟨hr, ha, ht⟩
    refine ⟨hr, ?_, by simp [ht]⟩
    rw [Aw false hr (by rw [Lm hl]; omega)]
    simp [ha]


/-! from functions to lists -/

lemma Or {n : ℕ} (w : Fin n → Bool) : List.ofFn (w ∘ Fin.rev) = (List.ofFn w).reverse := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_reverse, Fin.rev]
  congr 2
  simp at h1; omega

lemma Id {p l : List Bool} : p <:+: l ↔ ∃ i, p <+: l.drop i := by
  constructor
  · rintro ⟨s, t, rfl⟩
    exact ⟨s.length, by simp⟩
  · rintro ⟨i, h⟩
    exact h.isInfix.trans (List.drop_suffix i l).isInfix

lemma P3 {a b c : Bool} {m : List Bool} :
    [a, b, c] <+: m ↔ m[0]? = some a ∧ m[1]? = some b ∧ m[2]? = some c := by
  rcases m with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩ <;> simp [@eq_comm Bool a, @eq_comm Bool b, @eq_comm Bool c]

lemma P4 {a b c d : Bool} {m : List Bool} :
    [a, b, c, d] <+: m ↔ m[0]? = some a ∧ m[1]? = some b ∧ m[2]? = some c ∧ m[3]? = some d := by
  rcases m with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨u, r⟩⟩⟩⟩ <;>
    simp [@eq_comm Bool a, @eq_comm Bool b, @eq_comm Bool c, @eq_comm Bool d]

lemma Ge {n : ℕ} {w : Fin n → Bool} {i : ℕ} {b : Bool} :
    (List.ofFn w)[i]? = some b ↔ ∃ h : i < n, w ⟨i, h⟩ = b := by
  rw [List.getElem?_ofFn]
  split_ifs with h <;> simp [h]

lemma I1 {n : ℕ} (w : Fin n → Bool) : p1 <:+: List.ofFn w ↔
    ∃ i, ∃ h : i + 2 < n, w ⟨i, by omega⟩ = true ∧ w ⟨i + 1, by omega⟩ = false ∧
      w ⟨i + 2, h⟩ = true := by
  rw [Id]
  simp only [P3, List.getElem?_drop, Ge]
  constructor
  · rintro ⟨i, ⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩⟩
    exact ⟨i, h2, by simpa using e0, by simpa using e1, by simpa using e2⟩
  · rintro ⟨i, h, e0, e1, e2⟩
    exact ⟨i, ⟨by omega, by simpa using e0⟩, ⟨by omega, by simpa using e1⟩, ⟨h, by simpa using e2⟩⟩

lemma I2 {n : ℕ} (w : Fin n → Bool) : p2 <:+: List.ofFn w ↔
    ∃ i, ∃ h : i + 3 < n, w ⟨i, by omega⟩ = true ∧ w ⟨i + 1, by omega⟩ = false ∧
      w ⟨i + 2, by omega⟩ = false ∧ w ⟨i + 3, h⟩ = true := by
  rw [Id]
  simp only [P4, List.getElem?_drop, Ge]
  constructor
  · rintro ⟨i, ⟨h0, e0⟩, ⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩⟩
    exact ⟨i, h3, by simpa using e0, by simpa using e1, by simpa using e2, by simpa using e3⟩
  · rintro ⟨i, h, e0, e1, e2, e3⟩
    exact ⟨i, ⟨by omega, by simpa using e0⟩, ⟨by omega, by simpa using e1⟩,
      ⟨by omega, by simpa using e2⟩, ⟨h, by simpa using e3⟩⟩

open OMA.S_oeis_a005685

lemma Pf {b : Bool} {m : List Bool} : [b] <+: m ↔ m.head? = some b := by
  rcases m with _ | ⟨x, r⟩ <;> simp [@eq_comm Bool b]

lemma Ip {n : ℕ} (w : Fin n → Bool) :
    IsPosition w ↔ Av (List.ofFn w) ∧ En (List.ofFn w) ∧ [true] <+: List.ofFn w := by
  have hE : En (List.ofFn w) ↔ ∃ h : n - 1 < n, w ⟨n - 1, h⟩ = true := by
    rw [En, List.getLast?_eq_getElem?, List.length_ofFn, Ge]
  have hH : [true] <+: List.ofFn w ↔ ∃ h : 0 < n, w ⟨0, h⟩ = true := by
    rw [Pf, List.head?_eq_getElem?, Ge]
  rw [Av, I1, I2, hE, hH, IsPosition]
  constructor
  · rintro ⟨hn, he, hg⟩
    refine ⟨⟨?_, ?_⟩, ⟨by omega, he _ (Or.inr rfl)⟩, ⟨hn, he _ (Or.inl rfl)⟩⟩
    · rintro ⟨i, h, e0, e1, e2⟩
      have := hg ⟨i, by omega⟩ ⟨i + 2, h⟩ (by simp [Fin.lt_def]) e0 e2 (by
        intro k hk1 hk2
        have : k = ⟨i + 1, by omega⟩ := by
          ext; simp [Fin.lt_def] at hk1 hk2 ⊢; omega
        rw [this]; exact e1)
      simp at this
    · rintro ⟨i, h, e0, e1, e2, e3⟩
      have := hg ⟨i, by omega⟩ ⟨i + 3, h⟩ (by simp [Fin.lt_def]) e0 e3 (by
        intro k hk1 hk2
        simp [Fin.lt_def] at hk1 hk2
        rcases (show (k : ℕ) = i + 1 ∨ (k : ℕ) = i + 2 by omega) with e | e
        · have : k = ⟨i + 1, by omega⟩ := Fin.ext e
          rw [this]; exact e1
        · have : k = ⟨i + 2, by omega⟩ := Fin.ext e
          rw [this]; exact e2)
      simp at this
  · rintro ⟨⟨h3, h4⟩, ⟨_, hl⟩, ⟨hn, h0⟩⟩
    refine ⟨hn, ?_, ?_⟩
    · rintro i (e | e)
      · have : i = ⟨0, hn⟩ := Fin.ext e
        subst this; exact h0
      · have : i = ⟨n - 1, by omega⟩ := Fin.ext e
        subst this; exact hl
    · intro i j hij hi hj hk
      have hij' : (i : ℕ) < j := hij
      by_contra hc
      rcases (show (j : ℕ) = i + 2 ∨ (j : ℕ) = i + 3 by omega) with e | e
      · apply h3
        refine ⟨i, by omega, by simpa using hi, ?_, by simpa [← e] using hj⟩
        exact hk ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)
      · apply h4
        refine ⟨i, by omega, by simpa using hi, ?_, ?_, by simpa [← e] using hj⟩
        · exact hk ⟨i + 1, by omega⟩ (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)
        · exact hk ⟨i + 2, by omega⟩ (by simp [Fin.lt_def]) (by simp [Fin.lt_def]; omega)

/-- counting unordered pairs `{x, σ x}` for an involution `σ` -/
lemma Tp {α : Type*} [DecidableEq α] (S : Finset α) (σ : α → α)
    (hσ : ∀ x, σ (σ x) = x) (hS : ∀ x ∈ S, σ x ∈ S) :
    2 * (S.image fun x => ({x, σ x} : Finset α)).card =
      S.card + (S.filter fun x => σ x = x).card := by
  set f := fun x => ({x, σ x} : Finset α) with hf
  have key : ∀ a x, f a = f x ↔ a = x ∨ a = σ x := by
    intro a x
    simp only [hf]
    constructor
    · intro h
      have : a ∈ ({x, σ x} : Finset α) := h ▸ Finset.mem_insert_self _ _
      simpa using this
    · rintro (rfl | rfl)
      · rfl
      · rw [hσ, Finset.pair_comm]
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := S.image f) (fun x hx => Finset.mem_image_of_mem f hx),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := S.filter _) (t := S.image f)
      (fun x hx => Finset.mem_image_of_mem f (Finset.mem_filter.1 hx).1),
    ← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_congr rfl
  intro b hb
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hb
  simp only [Finset.filter_filter, key]
  have hsx := hS x hx
  by_cases h : σ x = x
  · have e1 : S.filter (fun a => a = x ∨ a = σ x) = {x} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton, h, or_self]
      constructor
      · exact fun h => h.2
      · rintro rfl; exact ⟨hx, rfl⟩
    have e2 : S.filter (fun a => σ a = a ∧ (a = x ∨ a = σ x)) = {x} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton, h, or_self]
      constructor
      · exact fun h => h.2.2
      · rintro rfl; exact ⟨hx, h, rfl⟩
    rw [e1, e2]; simp
  · have e1 : S.filter (fun a => a = x ∨ a = σ x) = {x, σ x} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hx, Or.inl rfl⟩
        · exact ⟨hsx, Or.inr rfl⟩
    have e2 : S.filter (fun a => σ a = a ∧ (a = x ∨ a = σ x)) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨-, ha, rfl | rfl⟩
      · exact h ha
      · exact h (by rw [hσ] at ha; exact ha.symm)
    rw [e1, e2, Finset.card_pair (Ne.symm h)]
    simp

def OE (n : ℕ) : (Fin n → Bool) ↪ List Bool := ⟨List.ofFn, List.ofFn_injective⟩

lemma Mp (n : ℕ) : (positions n).map (OE n) =
    (W n).filter (fun l => Av l ∧ En l ∧ [true] <+: l) := by
  ext l
  simp only [Finset.mem_map, positions, Finset.mem_filter, Finset.mem_univ, true_and, OE,
    Function.Embedding.coeFn_mk, MW]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨by simp, (Ip w).1 hw⟩
  · rintro ⟨hl, hv⟩
    subst hl
    exact ⟨l.get, (Ip _).2 (by rwa [List.ofFn_get]), List.ofFn_get l⟩

lemma Cp (n : ℕ) : (positions n).card = ct n [true] := by
  rw [← Finset.card_map (OE n), Mp]; rfl

lemma Mf (n : ℕ) : ((positions n).filter (fun w => w ∘ Fin.rev = w)).map (OE n) =
    (W n).filter (fun l => l.reverse = l ∧ Av l ∧ [true] <+: l ∧ true ∈ l) := by
  ext l
  simp only [Finset.mem_map, positions, Finset.mem_filter, Finset.mem_univ, true_and, OE,
    Function.Embedding.coeFn_mk, MW]
  constructor
  · rintro ⟨w, ⟨hw, hfix⟩, rfl⟩
    obtain ⟨ha, -, hh⟩ := (Ip w).1 hw
    exact ⟨by simp, by rw [← Or, hfix], ha, hh, hh.subset (by simp)⟩
  · rintro ⟨hl, hr, ha, hh, -⟩
    subst hl
    refine ⟨l.get, ⟨(Ip _).2 ?_, ?_⟩, List.ofFn_get l⟩
    · rw [List.ofFn_get]
      refine ⟨ha, ?_, hh⟩
      unfold En
      rw [← List.head?_reverse, hr]
      exact Pf.1 hh
    · apply List.ofFn_injective
      rw [Or, List.ofFn_get, hr]

lemma Cf (n : ℕ) :
    ((positions n).filter (fun w => w ∘ Fin.rev = w)).card = qc n [true] := by
  rw [← Finset.card_map (OE n), Mf]; rfl

lemma Vr {l : List Bool} (h : Av l ∧ En l ∧ [true] <+: l) :
    Av l.reverse ∧ En l.reverse ∧ [true] <+: l.reverse := by
  obtain ⟨⟨h1, h2⟩, he, hh⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show p1 = p1.reverse by decide, List.reverse_infix]; exact h1
  · rw [show p2 = p2.reverse by decide, List.reverse_infix]; exact h2
  · unfold En; rw [List.getLast?_reverse]; exact Pf.1 hh
  · rw [Pf, List.head?_reverse]; exact he

lemma Ta (n : ℕ) : 2 * a n = ct n [true] + qc n [true] := by
  unfold a
  rw [Tp (positions n) (fun w => w ∘ Fin.rev)
    (fun x => by funext i; simp [Fin.rev_rev]), Cp, Cf]
  intro w hw
  simp only [positions, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  rw [Ip, Or]
  exact Vr ((Ip w).1 hw)

/-! the two recurrences -/

lemma TR (m : ℕ) (hm : 1 ≤ m) :
    ct (m + 4) [true] + ct (m + 2) [true] = 2 * ct (m + 3) [true] + ct m [true] := by
  have e1 := CT (m + 3) (by omega)
  have e2 := C3 (m + 2) (by omega)
  have e3 := C2 (m + 1) (by omega)
  have e4 := C1 m hm
  have e5 := CT (m + 2) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

def Iv (n : ℕ) : Prop :=
  qc n [true] = qc n [false, false, true] + qc n [false, false, false] + qZ n ∧
  qc n [true] = qc n [false, true] + qc n [false, false, true] ∧
  qc n [false, false, false] + qZ n = qc n [false, true]

lemma Is (n : ℕ) (hn : 3 ≤ n) (h : Iv n) : Iv (n + 2) := by
  have e1 := QT n hn
  have e2 := Q1 n hn
  have e3 := Q2 n hn
  have e4 := Q3 n hn
  have e5 := Zs n hn
  unfold Iv at *
  omega

lemma Ia (n : ℕ) (hn : 3 ≤ n) : Iv n ∧ Iv (n + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨by unfold Iv; decide, by unfold Iv; decide⟩
  | succ n hn ih => exact ⟨ih.2, Is n hn ih.1⟩

lemma SR (m : ℕ) (hm : 3 ≤ m) :
    qc (m + 4) [true] = qc (m + 2) [true] + qc m [true] := by
  have e1 := QT (m + 2) (by omega)
  have e2 := Q3 m hm
  have e3 := Zs m hm
  have e4 := (Ia m hm).1
  unfold Iv at e4
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

lemma tv : ct 1 [true] = 1 ∧ ct 2 [true] = 1 ∧ ct 3 [true] = 1 ∧ ct 4 [true] = 1 := by decide

lemma sv : qc 3 [true] = 1 ∧ qc 3 [false, false, false] = 0 ∧ qZ 3 = 1 ∧ qc 4 [true] = 1 ∧ qc 4 [false, false, false] = 0 ∧ qZ 4 = 1 := by decide

lemma av : a 4 = 1 ∧ a 5 = 2 ∧ a 6 = 3 ∧ a 7 = 5 ∧ a 8 = 7 ∧ a 9 = 11 ∧ a 10 = 16 ∧ a 11 = 26 := by
  have := tv
  have := sv
  have := QT 3; have := QT 4
  have := TR 1; have := TR 2; have := TR 3; have := TR 4; have := TR 5; have := TR 6; have := TR 7
  have := SR 3; have := SR 4; have := SR 5; have := SR 6; have := SR 7
  have := Ta 4; have := Ta 5; have := Ta 6; have := Ta 7
  have := Ta 8; have := Ta 9; have := Ta 10; have := Ta 11
  norm_num at *
  omega

lemma ar (m : ℕ) : a (m + 12) + 2 * a (m + 9) + 2 * a (m + 7) + a (m + 4) = 2 * a (m + 11) + 3 * a (m + 8) := by
  have := Ta (m + 12); have := Ta (m + 11); have := Ta (m + 9)
  have := Ta (m + 8); have := Ta (m + 7); have := Ta (m + 4)
  have := TR (m + 8); have := TR (m + 6); have := TR (m + 4)
  have := SR (m + 8); have := SR (m + 7); have := SR (m + 6); have := SR (m + 4)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  omega

open PowerSeries in
lemma EL (B : ℚ⟦X⟧) : B * ((X ^ 4 + X ^ 2 - 1) * (X ^ 2 - X + 1) * (X ^ 2 + X - 1)) =
      B - C (2 : ℚ) * (B * X ^ 1) + C (2 : ℚ) * (B * X ^ 3) - C (3 : ℚ) * (B * X ^ 4) +
        C (2 : ℚ) * (B * X ^ 5) + B * X ^ 8 := by
  simp only [map_ofNat]; ring

open PowerSeries in
lemma ER : (-X ^ 4 * (X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 - X ^ 3 + X ^ 2 - 1) : ℚ⟦X⟧) =
      X ^ 4 - X ^ 6 + X ^ 7 - C (2 : ℚ) * X ^ 8 - X ^ 9 - X ^ 10 - X ^ 11 := by
  simp only [map_ofNat]; ring

open PowerSeries in
theorem Mn :
    PowerSeries.mk (fun n => if 4 ≤ n then (a n : ℚ) else 0) *
        ((X ^ 4 + X ^ 2 - 1) * (X ^ 2 - X + 1) * (X ^ 2 + X - 1)) =
      -X ^ 4 * (X ^ 7 + X ^ 6 + X ^ 5 + 2 * X ^ 4 - X ^ 3 + X ^ 2 - 1) := by
  rw [EL, ER]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_X_pow, coeff_mk, coeff_C]
  rcases lt_or_ge n 12 with h | h
  · obtain ⟨h4, h5, h6, h7, h8, h9, h10, h11⟩ := av
    interval_cases n <;> simp [h4, h5, h6, h7, h8, h9, h10, h11] <;> norm_num
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
    have := ar m
    qify at this
    simp (disch := omega) [if_pos, if_neg]
    linarith

end Tw

theorem OMA.solution : type_of% @OMA.S_oeis_a005685.main := Tw.Mn
