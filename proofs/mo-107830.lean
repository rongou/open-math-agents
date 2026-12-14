import OMAStatements.S_mo_107830

/-
Crux. There exist a finite-stack Turing machine M, equivalences from its
input alphabet to Option Bool ⊕ Bool and from its output alphabet to Bool,
and a polynomial p over Nat such that for every word : List (Option Bool)
and every mask : List Bool, M starts with the alphabet translation of
word.map Sum.inl ++ mask.map Sum.inr, and halts within
p.eval (word.length + mask.length) steps with the translated singleton whose
bit is CDUCertificate.verify (word, mask). The output configuration has
empty work stacks and the initial control state. The verifier checks the last
delimiter and the presence of a row. For every ordered pair of rows a, b it
checks that some row c has the prescribed mixture of a and b, that all three
widths match the mask, and that a meets both sides.
-/

namespace CDUCertificate

open OMA.S_mo_107830

def rowSet (row : List Bool) : Finset Nat :=
  ((List.range row.length).filter fun i => row[i]?.getD false).toFinset

theorem mem_rowSet {row : List Bool} {i : Nat} :
    i ∈ rowSet row ↔ i < row.length ∧ row[i]?.getD false = true := by
  simp [rowSet]

def side (mask : List Bool) (b : Bool) (s : Finset Nat) : Finset Nat :=
  s.filter fun i => mask[i]?.getD false = b

theorem side_union (mask : List Bool) (s : Finset Nat) :
    side mask true s ∪ side mask false s = s := by
  ext i
  cases h : mask[i]?.getD false <;> simp [side, h]

def Cut (C : Finset (Finset Nat)) (mask : List Bool) : Prop :=
  (∀ s ∈ C, (side mask true s).Nonempty ∧ (side mask false s).Nonempty) ∧
  ∀ s ∈ C, ∀ t ∈ C, side mask true s ∪ side mask false t ∈ C

theorem cdu_of_cut {C : Finset (Finset Nat)} (hn : C.Nonempty)
    {mask : List Bool} (h : Cut C mask) : CDU C := by
  let A := C.image (side mask true)
  let B := C.image (side mask false)
  refine ⟨A, B, hn.image _, hn.image _, ?_, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
    exact (h.1 s hs).1
  · intro b hb
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hb
    exact (h.1 s hs).2
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    obtain ⟨a, ha, hia⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨b, hb, hib⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hb
    have hl := (Finset.mem_filter.mp hia).2
    have hr := (Finset.mem_filter.mp hib).2
    rw [hl] at hr
    contradiction
  · ext u
    constructor
    · intro hu
      apply Finset.mem_image.mpr
      refine ⟨(side mask true u, side mask false u), ?_, side_union mask u⟩
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hu, Finset.mem_image_of_mem _ hu⟩
    · intro hu
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hb
      exact h.2 s hs t ht

theorem cut_of_cdu {C : Finset (Finset Nat)} {n : Nat}
    (h : CDU C) (hbound : ∀ s ∈ C, ∀ i ∈ s, i < n) :
    ∃ mask : List Bool, mask.length = n ∧ Cut C mask := by
  rcases h with ⟨A, B, hA, hB, hAn, hBn, hDj, rfl⟩
  let mask := List.ofFn fun i : Fin n => decide (i.val ∈ A.biUnion id)
  have mask_len : mask.length = n := by simp [mask]
  have mask_at {i : Nat} (hi : i < n) :
      mask[i]?.getD false = decide (i ∈ A.biUnion id) := by
    rw [getElem?_pos _ _ (mask_len ▸ hi)]
    simp [mask]
  have mem_product {a b : Finset Nat} (ha : a ∈ A) (hb : b ∈ B) :
      a ∪ b ∈ cartesianUnion A B :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  have recover {a b : Finset Nat} (ha : a ∈ A) (hb : b ∈ B) :
      side mask true (a ∪ b) = a ∧ side mask false (a ∪ b) = b := by
    have ain {i : Nat} (hi : i ∈ a) : i ∈ A.biUnion id := Finset.mem_biUnion.mpr ⟨a, ha, hi⟩
    have bout {i : Nat} (hi : i ∈ b) : i ∉ A.biUnion id := fun bad =>
      Finset.disjoint_left.mp hDj bad (Finset.mem_biUnion.mpr ⟨b, hb, hi⟩)
    have small {i : Nat} (hi : i ∈ a ∪ b) := hbound _ (mem_product ha hb) i hi
    constructor
    · ext i
      simp only [side, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_union.mp hi with hi | hi
        · exact hi
        · simp [mask_at (small (Finset.mem_union_right _ hi)), bout hi] at hm
      · intro hi
        have hu : i ∈ a ∪ b := Finset.mem_union_left _ hi
        exact ⟨hu, by simp [mask_at (small hu), ain hi]⟩
    · ext i
      simp only [side, Finset.mem_filter]
      constructor
      · rintro ⟨hi, hm⟩
        rcases Finset.mem_union.mp hi with hi | hi
        · simp [mask_at (small (Finset.mem_union_left _ hi)), ain hi] at hm
        · exact hi
      · intro hi
        have hu : i ∈ a ∪ b := Finset.mem_union_right _ hi
        exact ⟨hu, by simp [mask_at (small hu), bout hi]⟩
  refine ⟨mask, mask_len, ?_, ?_⟩
  · intro s hs
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hl, hr⟩ := recover ha hb
    change (side mask true (a ∪ b)).Nonempty ∧ (side mask false (a ∪ b)).Nonempty
    rw [hl, hr]
    exact ⟨hAn a ha, hBn b hb⟩
  · intro s hs t ht
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨⟨c, d⟩, hcd, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    obtain ⟨hc, hd⟩ := Finset.mem_product.mp hcd
    rw [(recover ha hb).1, (recover hc hd).2]
    exact mem_product ha hd

def encodeRows (rows : List (List Bool)) : List (Option Bool) :=
  rows.flatMap fun row => row.map some ++ [none]

theorem encodeRows_cons (row : List Bool) (rows : List (List Bool)) :
    encodeRows (row :: rows) = row.map some ++ none :: encodeRows rows := by
  simp [encodeRows, List.append_assoc]

theorem split_encodeRows (rows : List (List Bool)) :
    (encodeRows rows).splitOn none = (rows.map (List.map some)) ++ [[]] := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
      rw [encodeRows_cons, List.splitOn_append_cons_self_of_not_mem (by simp), ih]
      rfl

theorem rows_encodeRows (rows : List (List Bool)) : incidenceRows (encodeRows rows) = rows := by
  simp [incidenceRows, split_encodeRows, List.filterMap_map, Function.comp_def]

theorem encode_incidenceRows {word : List (Option Bool)}
    (hlast : word.getLast? = some none) : word = encodeRows (incidenceRows word) := by
  suffices ∃ rows, word = encodeRows rows by
    obtain ⟨rows, rfl⟩ := this
    rw [rows_encodeRows]
  induction word with
  | nil => simp at hlast
  | cons b w ih =>
      cases w with
      | nil =>
          have : b = none := by simpa using hlast
          subst b
          exact ⟨[[]], rfl⟩
      | cons d w =>
          have h : (d :: w).getLast? = some none := by simpa using hlast
          obtain ⟨rows, he⟩ := ih h
          cases rows with
          | nil => contradiction
          | cons row rows =>
              cases b with
              | none =>
                  refine ⟨[] :: row :: rows, ?_⟩
                  simpa [encodeRows_cons] using congrArg (none :: ·) he
              | some b =>
                  refine ⟨(b :: row) :: rows, ?_⟩
                  simpa [encodeRows_cons] using congrArg (some b :: ·) he

theorem row_length_bound {rows : List (List Bool)} {row : List Bool} (h : row ∈ rows) :
    row.length ≤ (encodeRows rows).length := by
  induction rows with
  | nil => simp at h
  | cons a rows ih =>
      simp only [List.mem_cons] at h
      rw [encodeRows_cons]
      simp only [List.length_append, List.length_map, List.length_cons]
      rcases h with rfl | h
      · omega
      · have := ih h
        omega

def matchRow (mask a b c : List Bool) : Bool :=
  decide (a.length = mask.length ∧ b.length = mask.length ∧ c.length = mask.length ∧
    (side mask true (rowSet a)).Nonempty ∧ (side mask false (rowSet a)).Nonempty ∧
    rowSet c = side mask true (rowSet a) ∪ side mask false (rowSet b))

def verify (input : List (Option Bool) × List Bool) : Bool := Id.run do
  let rows := incidenceRows input.1
  return (input.1.getLast? == some none) && !rows.isEmpty &&
    rows.all (fun a => rows.all (fun b => rows.any (matchRow input.2 a b)))

theorem verify_spec (word : List (Option Bool)) :
    cduLanguage word ↔
      ∃ cert : List Bool, cert.length ≤ word.length ∧ verify (word, cert) = true := by
  let rows := incidenceRows word
  let C := rows.toFinset.image rowSet
  have memC {s : Finset Nat} : s ∈ C ↔ ∃ a ∈ rows, rowSet a = s := by
    simp [C]
  have valid (mask : List Bool) :
      verify (word, mask) = true ↔ word.getLast? = some none ∧ rows ≠ [] ∧
        ∀ a ∈ rows, ∀ b ∈ rows, ∃ c ∈ rows,
          a.length = mask.length ∧ b.length = mask.length ∧ c.length = mask.length ∧
          (side mask true (rowSet a)).Nonempty ∧ (side mask false (rowSet a)).Nonempty ∧
          rowSet c = side mask true (rowSet a) ∪ side mask false (rowSet b) := by
    change (_ && !_ && rows.all _) = true ↔ _
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      List.all_eq_true, List.any_eq_true, matchRow, decide_eq_true_eq]
    tauto
  change (word.getLast? = some none ∧ (∀ a ∈ rows, a.length = (rows.headD []).length) ∧
    C.Nonempty ∧ CDU C) ↔ _
  constructor
  · rintro ⟨hlast, hw, hn, h⟩
    obtain ⟨a, ha⟩ := hn
    obtain ⟨r, hr, _⟩ := memC.mp ha
    have hrows := List.ne_nil_of_mem hr
    obtain ⟨mask, hm, hc⟩ := cut_of_cdu h (n := (rows.headD []).length) (by
      intro s hs i hi
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      rw [← hw a ha]
      exact (mem_rowSet.mp hi).1)
    refine ⟨mask, ?_, (valid mask).mpr ⟨hlast, hrows, ?_⟩⟩
    · rw [hm, ← hw r hr]
      have hlen := row_length_bound hr
      rwa [← show word = encodeRows rows from encode_incidenceRows hlast] at hlen
    · intro x hx y hy
      have hX := memC.mpr ⟨x, hx, rfl⟩
      have hY := memC.mpr ⟨y, hy, rfl⟩
      obtain ⟨z, hz, he⟩ := memC.mp (hc.2 _ hX _ hY)
      exact ⟨z, hz, (hw x hx).trans hm.symm, (hw y hy).trans hm.symm,
        (hw z hz).trans hm.symm, (hc.1 _ hX).1, (hc.1 _ hX).2, he⟩
  · rintro ⟨mask, _, hv⟩
    obtain ⟨hlast, hn, hv⟩ := (valid mask).mp hv
    have hwidth : ∀ r ∈ rows, r.length = mask.length := by
      intro r hr
      obtain ⟨_, _, h, _⟩ := hv r hr r hr
      exact h
    have hhead : rows.headD [] ∈ rows := by
      obtain ⟨a, as, he⟩ := List.exists_cons_of_ne_nil hn
      simp [he]
    have hC : C.Nonempty := ⟨_, memC.mpr ⟨_, hhead, rfl⟩⟩
    refine ⟨hlast, fun r hr => (hwidth r hr).trans (hwidth _ hhead).symm, hC,
      cdu_of_cut hC (mask := mask) ⟨?_, ?_⟩⟩
    · intro s hs
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      obtain ⟨_, _, _, _, _, hl, hr, _⟩ := hv a ha a ha
      exact ⟨hl, hr⟩
    · intro s hs t ht
      obtain ⟨a, ha, rfl⟩ := memC.mp hs
      obtain ⟨b, hb, rfl⟩ := memC.mp ht
      obtain ⟨c, hc, _, _, _, _, _, he⟩ := hv a ha b hb
      exact memC.mpr ⟨c, hc, he⟩

end CDUCertificate

namespace CDUCertificate

theorem mem_rowSet_bit {row : List Bool} {i : Nat} :
    i ∈ rowSet row ↔ row[i]?.getD false = true := by
  rw [mem_rowSet]
  constructor
  · exact And.right
  · intro h
    refine ⟨?_, h⟩
    by_contra! hi
    have hnone : row[i]? = none := getElem?_neg row i (Nat.not_lt.mpr hi)
    simp [hnone] at h

theorem side_nonempty_cons (b a m : Bool) (as mask : List Bool) :
    (side (m :: mask) b (rowSet (a :: as))).Nonempty ↔
      (a = true ∧ m = b) ∨ (side mask b (rowSet as)).Nonempty := by
  simp only [Finset.Nonempty, side, Finset.mem_filter, mem_rowSet_bit]
  constructor
  · rintro ⟨i, hi⟩
    cases i with
    | zero => exact Or.inl hi
    | succ i => exact Or.inr ⟨i, hi⟩
  · rintro (h | ⟨i, h⟩)
    · exact ⟨0, h⟩
    · exact ⟨i + 1, h⟩

theorem mix_cons (a b c m : Bool) (as bs cs mask : List Bool) :
    (rowSet (c :: cs) =
      side (m :: mask) true (rowSet (a :: as)) ∪ side (m :: mask) false (rowSet (b :: bs))) ↔
      c = (if m then a else b) ∧ rowSet cs = side mask true (rowSet as) ∪ side mask false (rowSet bs) := by
  simp only [Finset.ext_iff, Finset.mem_union, side, Finset.mem_filter, mem_rowSet_bit]
  have hzero :
      ((c :: cs)[0]?.getD false = true ↔
        ((a :: as)[0]?.getD false = true ∧ (m :: mask)[0]?.getD false = true) ∨
        ((b :: bs)[0]?.getD false = true ∧ (m :: mask)[0]?.getD false = false)) ↔
          c = (if m then a else b) := by
    cases m <;> cases c <;> cases a <;> cases b <;> simp
  constructor
  · intro h
    exact ⟨hzero.mp (h 0), fun i => h (i + 1)⟩
  · rintro ⟨h, ht⟩ i
    cases i with
    | zero => exact hzero.mpr h
    | succ i => exact ht i

def compareBits : List Bool → List Bool → List Bool → List Bool → Bool → Bool → Bool → Bool
  | [], [], [], [], ok, l, r => ok && l && r
  | a :: as, b :: bs, c :: cs, m :: ms, ok, l, r =>
      compareBits as bs cs ms (ok && (c == (if m then a else b)))
        (l || (a && m)) (r || (a && !m))
  | _, _, _, _, _, _, _ => false

theorem compareBits_spec (a b c mask : List Bool) (ok l r : Bool) :
    compareBits a b c mask ok l r = true ↔
      ok = true ∧ a.length = mask.length ∧ b.length = mask.length ∧ c.length = mask.length ∧
      (l = true ∨ (side mask true (rowSet a)).Nonempty) ∧
      (r = true ∨ (side mask false (rowSet a)).Nonempty) ∧
      rowSet c = side mask true (rowSet a) ∪ side mask false (rowSet b) := by
  induction mask generalizing a b c ok l r with
  | nil =>
      cases a <;> cases b <;> cases c <;>
        simp [compareBits, side, rowSet, and_assoc]
  | cons m ms ih =>
      cases a <;> cases b <;> cases c <;>
        simp [compareBits]
      rw [ih, side_nonempty_cons, side_nonempty_cons, mix_cons]
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq]
      tauto

theorem compareBits_matchRow (a b c mask : List Bool) :
    compareBits a b c mask true false false = matchRow mask a b c := by
  apply Bool.eq_iff_iff.mpr
  rw [compareBits_spec]
  simp [matchRow]

end CDUCertificate

namespace CDUMachine

open Turing Turing.TM2 StateTransition

section Stack

variable {K σ : Type} {Γ : K → Type} [DecidableEq K]

abbrev Store (Γ : K → Type) (σ : Type) := σ × ((k : K) → List (Γ k))

def jump {Λ : Type} : Option Λ → Stmt Γ Λ σ
  | none => .halt
  | some l => .goto fun _ => l

def next {Λ : Type} (l : Option Λ) (s : Store Γ σ) : Cfg Γ Λ σ :=
  ⟨l, s.1, s.2⟩

def graft {Λ : Type} (q : Stmt Γ Unit σ) (l : Option Λ) : Stmt Γ Λ σ :=
  match q with
  | .push k f r => .push k f (graft r l)
  | .peek k f r => .peek k f (graft r l)
  | .pop k f r => .pop k f (graft r l)
  | .load f r => .load f (graft r l)
  | .branch f r t => .branch f (graft r l) (graft t l)
  | .goto _ => jump l
  | .halt => jump l

def effect (q : Stmt Γ Unit σ) (s : Store Γ σ) : Store Γ σ :=
  let c := stepAux q s.1 s.2
  (c.var, c.stk)

theorem stepAux_jump {Λ : Type} (l : Option Λ) (s : Store Γ σ) :
    stepAux (jump l) s.1 s.2 = next l s := by
  cases l <;> rfl

theorem stepAux_graft {Λ : Type} (q : Stmt Γ Unit σ) (l : Option Λ) (s : Store Γ σ) :
    stepAux (graft q l) s.1 s.2 = next l (effect q s) := by
  induction q generalizing s with
  | push k f r ih => exact ih (s.1, Function.update s.2 k (f s.1 :: s.2 k))
  | peek k f r ih => exact ih (f s.1 (s.2 k).head?, s.2)
  | pop k f r ih => exact ih (f s.1 (s.2 k).head?, Function.update s.2 k (s.2 k).tail)
  | load f r ih => exact ih (f s.1, s.2)
  | branch f r t ihr iht =>
      cases h : f s.1
      · simpa [graft, effect, h] using iht s
      · simpa [graft, effect, h] using ihr s
  | goto => exact stepAux_jump l s
  | halt => exact stepAux_jump l s

/- Structured programs with a verified translation to Mathlib's TM2 labels.
Each atom, branch test, and loop test costs one machine step. -/
inductive Prog (Γ : K → Type) (σ : Type)
  | atom : Stmt Γ Unit σ → Prog Γ σ
  | seq : Prog Γ σ → Prog Γ σ → Prog Γ σ
  | branch : (σ → Bool) → Prog Γ σ → Prog Γ σ → Prog Γ σ
  | loop : (σ → Bool) → Prog Γ σ → Prog Γ σ

namespace Prog

def Label : Prog Γ σ → Type
  | .atom _ => Unit
  | .seq p q => p.Label ⊕ q.Label
  | .branch _ p q => Unit ⊕ (p.Label ⊕ q.Label)
  | .loop _ p => Unit ⊕ p.Label

noncomputable instance (p : Prog Γ σ) : Fintype p.Label := by
  induction p with
  | atom => exact inferInstanceAs (Fintype Unit)
  | seq p q hp hq => exact inferInstanceAs (Fintype (p.Label ⊕ q.Label))
  | branch _ p q hp hq => exact inferInstanceAs (Fintype (Unit ⊕ (p.Label ⊕ q.Label)))
  | loop _ p hp => exact inferInstanceAs (Fintype (Unit ⊕ p.Label))

def entry : (p : Prog Γ σ) → p.Label
  | .atom _ => ()
  | .seq p _ => .inl p.entry
  | .branch .. => .inl ()
  | .loop .. => .inl ()

def layout {Λ : Type} : (p : Prog Γ σ) → (p.Label → Λ) → Option Λ →
    p.Label → Stmt Γ Λ σ
  | .atom a, _, e, _ => graft a e
  | .seq p q, f, e, .inl l =>
      p.layout (f ∘ Sum.inl) (some (f (.inr q.entry))) l
  | .seq _ q, f, e, .inr l => q.layout (f ∘ Sum.inr) e l
  | .branch b p q, f, e, .inl _ =>
      .branch b (jump (some (f (.inr (.inl p.entry)))))
        (jump (some (f (.inr (.inr q.entry)))))
  | .branch _ p _, f, e, .inr (.inl l) => p.layout (f ∘ Sum.inr ∘ Sum.inl) e l
  | .branch _ _ q, f, e, .inr (.inr l) => q.layout (f ∘ Sum.inr ∘ Sum.inr) e l
  | .loop b p, f, e, .inl _ => .branch b (jump (some (f (.inr p.entry)))) (jump e)
  | .loop _ p, f, _, .inr l => p.layout (f ∘ Sum.inr) (some (f (.inl ()))) l

inductive Run : Prog Γ σ → Store Γ σ → Store Γ σ → Nat → Prop
  | atom (a) (s) : Run (.atom a) s (effect a s) 1
  | seq : Run p s t m → Run q t u n → Run (.seq p q) s u (m + n)
  | left : b s.1 = true → Run p s t n → Run (.branch b p q) s t (1 + n)
  | right : b s.1 = false → Run q s t n → Run (.branch b p q) s t (1 + n)
  | done : b s.1 = false → Run (.loop b p) s s 1
  | more : b s.1 = true → Run p s t m → Run (.loop b p) t u n →
      Run (.loop b p) s u (1 + m + n)

def Steps {α : Type} (step : α → Option α) (n : Nat) (a c : α) : Prop :=
  (fun x : Option α => x.bind step)^[n] (some a) = some c

theorem Steps.single {α : Type} {step : α → Option α} {a c : α}
    (h : step a = some c) : Steps step 1 a c := h

theorem Steps.append {α : Type} {step : α → Option α} {a b c : α} {m n : Nat}
    (h₁ : Steps step m a b) (h₂ : Steps step n b c) :
    Steps step (m + n) a c := by
  unfold Steps at *
  rw [Nat.add_comm, Function.iterate_add_apply, h₁, h₂]

theorem Run.realize {p : Prog Γ σ} {s t : Store Γ σ} {n : Nat} {Λ : Type}
    (h : Run p s t n) (M : Λ → Stmt Γ Λ σ)
    (f : p.Label → Λ) (e : Option Λ)
    (hM : ∀ l, M (f l) = p.layout f e l) :
    Steps (step M) n (next (some (f p.entry)) s) (next e t) := by
  induction h generalizing e with
  | atom a s =>
      apply Steps.single
      simp only [next, step, Option.some.injEq]
      rw [hM, layout, stepAux_graft]
      rfl
  | seq h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ (f ∘ Sum.inl) _ (fun l => hM (.inl l))).append
        (ih₂ (f ∘ Sum.inr) e (fun l => hM (.inr l)))
  | @left b s p t n q hb h ih =>
      refine Steps.append (Steps.single ?_) (ih (f ∘ Sum.inr ∘ Sum.inl) e
        (fun l => hM (.inr (.inl l))))
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, jump] <;> rfl
  | @right b s q t n p hb h ih =>
      refine Steps.append (Steps.single ?_) (ih (f ∘ Sum.inr ∘ Sum.inr) e
        (fun l => hM (.inr (.inr l))))
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, jump] <;> rfl
  | done hb =>
      apply Steps.single
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, stepAux_jump, next]
  | @more b s p t m u n hb h₁ h₂ ih₁ ih₂ =>
      refine Steps.append (Steps.append (Steps.single ?_)
        (ih₁ (f ∘ Sum.inr) (some (f (.inl ()))) (fun l => hM (.inr l))))
        (ih₂ f e hM)
      simp only [next, step, Option.some.injEq]
      rw [hM]
      simp [entry, layout, hb, jump] <;> rfl

noncomputable def machine [Fintype K] [Fintype σ] (p : Prog Γ σ) (ki ko : K)
    [Fintype (Γ ki)] (init : σ) : FinTM2 where
  K := K
  k₀ := ki
  k₁ := ko
  Γ := Γ
  Λ := p.Label
  main := p.entry
  σ := σ
  initialState := init
  m := p.layout id none

def input (ki : K) (init : σ) (w : List (Γ ki)) : Store Γ σ :=
  (init, fun k => if h : k = ki then (by rw [h]; exact w) else [])

noncomputable def realize [Fintype K] [Fintype σ] (p : Prog Γ σ) (ki ko : K)
    [Fintype (Γ ki)] (init : σ)
    (w : List (Γ ki)) (v : List (Γ ko)) (m : Nat)
    (h : ∃ n ≤ m, p.Run (input ki init w) (input ko init v) n) :
    TM2OutputsInTime (p.machine ki ko init) w (some v) m := by
  have aux : Nonempty (TM2OutputsInTime (p.machine ki ko init) w (some v) m) := by
    obtain ⟨n, hn, hr⟩ := h
    refine ⟨⟨⟨n, ?_⟩, hn⟩⟩
    exact hr.realize (p.layout id none) id none (fun _ => rfl)
  exact Classical.choice aux

def Bounded (p : Prog Γ σ) (s t : Store Γ σ) (cost : Nat) : Prop :=
  ∃ n ≤ cost, p.Run s t n

namespace Bounded

theorem atom (a : Stmt Γ Unit σ) (s : Store Γ σ) :
    Bounded (.atom a) s (effect a s) 1 :=
  ⟨1, le_rfl, .atom a s⟩

theorem atom_eq {a : Stmt Γ Unit σ} {s t : Store Γ σ} (h : effect a s = t) :
    Bounded (.atom a) s t 1 := h ▸ atom a s

theorem seq {p q : Prog Γ σ} {s t u : Store Γ σ} {m n : Nat}
    (h₁ : Bounded p s t m) (h₂ : Bounded q t u n) :
    Bounded (.seq p q) s u (m + n) := by
  obtain ⟨i, hi, hp⟩ := h₁
  obtain ⟨j, hj, hq⟩ := h₂
  exact ⟨i + j, Nat.add_le_add hi hj, .seq hp hq⟩

theorem left {b : σ → Bool} {p q : Prog Γ σ} {s t : Store Γ σ} {n : Nat}
    (hb : b s.1 = true) (h : Bounded p s t n) :
    Bounded (.branch b p q) s t (1 + n) := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨1 + i, by omega, .left hb h⟩

theorem right {b : σ → Bool} {p q : Prog Γ σ} {s t : Store Γ σ} {n : Nat}
    (hb : b s.1 = false) (h : Bounded q s t n) :
    Bounded (.branch b p q) s t (1 + n) := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨1 + i, by omega, .right hb h⟩

theorem done {b : σ → Bool} {p : Prog Γ σ} {s : Store Γ σ}
    (hb : b s.1 = false) : Bounded (.loop b p) s s 1 :=
  ⟨1, le_rfl, .done hb⟩

theorem more {b : σ → Bool} {p : Prog Γ σ} {s t u : Store Γ σ} {m n : Nat}
    (hb : b s.1 = true) (h₁ : Bounded p s t m) (h₂ : Bounded (.loop b p) t u n) :
    Bounded (.loop b p) s u (1 + m + n) := by
  obtain ⟨i, hi, hp⟩ := h₁
  obtain ⟨j, hj, hq⟩ := h₂
  exact ⟨1 + i + j, by omega, .more hb hp hq⟩

theorem weaken {p : Prog Γ σ} {s t : Store Γ σ} {m n : Nat}
    (h : Bounded p s t m) (hle : m ≤ n) : Bounded p s t n := by
  obtain ⟨i, hi, hr⟩ := h
  exact ⟨i, hi.trans hle, hr⟩

end Bounded

-- A loop whose body consumes one head supplies a linear bound in that list.
theorem foldLoop {α δ : Type} (b : σ → Bool) (p : Prog Γ σ) (cost : Nat)
    (cfg : List α → δ → Store Γ σ) (step : α → δ → δ) (stop xs : List α)
    (hnil : ∀ d, b (cfg stop d).1 = false)
    (hcons : ∀ x ∈ xs, ∀ ys d, b (cfg (x :: ys ++ stop) d).1 = true)
    (hbody : ∀ x ∈ xs, ∀ ys d, Bounded p (cfg (x :: ys ++ stop) d) (cfg (ys ++ stop) (step x d)) cost)
    (d : δ) :
    Bounded (.loop b p) (cfg (xs ++ stop) d) (cfg stop (xs.foldl (fun d x => step x d) d))
      ((1 + cost) * xs.length + 1) := by
  induction xs generalizing d with
  | nil => simpa using Bounded.done (p := p) (hnil d)
  | cons x xs ih =>
      refine (Bounded.more (hcons x (by simp) xs d) (hbody x (by simp) xs d)
        (ih (fun y hy => hcons y (List.mem_cons_of_mem _ hy))
          (fun y hy => hbody y (List.mem_cons_of_mem _ hy)) (step x d))).weaken ?_
      simp [Nat.mul_succ]
      omega

end Prog
end Stack
end CDUMachine

namespace CDUMachine

open Turing.TM2 Prog

abbrev Symbol := Option Bool ⊕ Bool
/- Register 0 initially holds the tagged input and then holds the mask.
Register 1 holds the word. The three nested scans use registers 2 through 4.
The comparator consumes copies in registers 5 through 8. Register 9 is
temporary storage for copying, and the output occupies the slot none. -/
abbrev Register := Fin 10
abbrev Slot := Option Register

abbrev alphabet : Slot → Type
  | none => Bool
  | some _ => Symbol

structure Control where
  head : Option Symbol
  a : Option Symbol
  b : Option Symbol
  c : Option Symbol
  d : Option Symbol
  good : Bool
  left : Bool
  right : Bool
  all : Bool
  found : Bool


instance : Fintype Control :=
  Fintype.ofEquiv
    (((Option Symbol × Option Symbol) × (Option Symbol × Option Symbol × Option Symbol)) ×
      ((Bool × Bool) × (Bool × Bool × Bool)))
    { toFun := fun (((h, a), (b, c, d)), ((g, l), (r, u, f))) => ⟨h, a, b, c, d, g, l, r, u, f⟩
      invFun := fun v => (((v.head, v.a), (v.b, v.c, v.d)), ((v.good, v.left), (v.right, v.all, v.found)))
      left_inv := by rintro ⟨⟨⟨h, a⟩, ⟨b, c, d⟩⟩, ⟨⟨g, l⟩, ⟨r, u, f⟩⟩⟩; rfl
      right_inv := by intro v; cases v; rfl }

def initial : Control := ⟨none, none, none, none, none, false, false, false, false, false⟩

abbrev Work := Register → List Symbol
abbrev State := Store alphabet Control
abbrev Code := Prog alphabet Control
abbrev Act := Stmt alphabet Unit Control

def pack (v : Control) (w : Work) (o : List Bool) : State :=
  (v, fun k => match k with | none => o | some j => w j)

theorem pack_work (v : Control) (w : Work) (o : List Bool) (i : Register) :
    (pack v w o).2 (some i) = w i := rfl

theorem pack_control (v : Control) (w : Work) (o : List Bool) :
    (pack v w o).1 = v := rfl

theorem update_pack (v : Control) (w : Work) (o : List Bool) (i : Register) (xs : List Symbol) :
    Function.update (pack v w o).2 (some i) xs = (pack v (Function.update w i xs) o).2 := by
  funext k
  cases k with
  | none => rw [Function.update_of_ne (by simp)] ; rfl
  | some j =>
      by_cases h : j = i
      · subst j
        simp [pack, Function.update_self]
      · rw [Function.update_of_ne (show (some j : Slot) ≠ some i from by simpa using h)]
        simp [pack, Function.update_of_ne h]

def probe (i : Register) (q : Act) : Act :=
  .peek (some i) (fun v h => { v with head := h }) q

def pop (i : Register) (q : Act) : Act :=
  .pop (some i) (fun v _ => v) q

def set (f : Control → Control) : Code := .atom (.load f .halt)

theorem set_run (f : Control → Control) (v : Control) (w : Work) (o : List Bool) :
    Bounded (set f) (pack v w o) (pack (f v) w o) 1 :=
  Bounded.atom_eq rfl

theorem probe_run (i : Register) (v : Control) (w : Work) (o : List Bool) :
    Bounded (.atom (probe i .halt)) (pack v w o)
      (pack { v with head := (w i).head? } w o) 1 :=
  Bounded.atom_eq rfl

theorem pop_run (i : Register) (v : Control) (w : Work) (o : List Bool) :
    Bounded (.atom (pop i .halt)) (pack v w o)
      (pack v (Function.update w i (w i).tail) o) 1 := by
  apply Bounded.atom_eq
  simp only [effect, pop, stepAux, update_pack]
  rfl

def pushed (dest : List Register) (x : Symbol) (w : Work) : Work :=
  fun j => if j ∈ dest then x :: w j else w j

def fan (dest : List Register) (q : Act) : Act :=
  dest.foldr (fun i q => .push (some i) (fun v => v.head.getD (.inl none)) q) q

theorem fan_aux (dest : List Register) (hn : dest.Nodup) (q : Act)
    (v : Control) (w : Work) (o : List Bool) :
    stepAux (fan dest q) v (pack v w o).2 =
      stepAux q v (pack v (pushed dest (v.head.getD (.inl none)) w) o).2 := by
  induction dest generalizing w with
  | nil => rfl
  | cons i dest ih =>
      have hi := List.nodup_cons.mp hn
      change stepAux (.push (some i) _ (fan dest q)) v (pack v w o).2 = _
      simp only [stepAux, update_pack, pack_work]
      rw [ih hi.2]
      apply congrArg (fun wt => stepAux q v (pack v wt o).2)
      funext j
      by_cases h : j = i
      · subst j
        simp [pushed, hi.1]
      · simp [pushed, h, Function.update_of_ne h]

def transfer (src : Register) (dest : List Register) (keep : Option Symbol → Bool) : Code :=
  .seq (.atom (probe src .halt))
    (.loop (fun v => keep v.head) (.atom (pop src (fan dest (probe src .halt)))))

def transferred (src : Register) (dest : List Register) (rest carried : List Symbol)
    (w : Work) : Work :=
  fun j => if j = src then rest else if j ∈ dest then carried ++ w j else w j

theorem transferred_src (src : Register) (dest : List Register)
    (rest carried : List Symbol) (w : Work) :
    transferred src dest rest carried w src = rest := by
  simp [transferred]

theorem transfer_atom (src : Register) (dest : List Register) (hn : dest.Nodup)
    (hs : src ∉ dest) (v : Control) (w : Work) (o : List Bool)
    (x : Symbol) (rest carried : List Symbol) :
    Bounded (.atom (pop src (fan dest (probe src .halt))))
      (pack { v with head := some x } (transferred src dest (x :: rest) carried w) o)
      (pack { v with head := rest.head? } (transferred src dest rest (x :: carried) w) o)
      1 := by
  apply Bounded.atom_eq
  simp only [effect, pop, stepAux, update_pack, pack_control, pack_work, transferred_src, List.tail_cons]
  rw [fan_aux dest hn]
  have hw : pushed dest x
      (Function.update (transferred src dest (x :: rest) carried w) src rest) =
      transferred src dest rest (x :: carried) w := by
    funext j
    by_cases hj : j = src
    · subst j
      simp [pushed, transferred, hs]
    · simp [pushed, transferred, hj, Function.update_of_ne hj]
      split <;> rfl
  change effect (probe src .halt)
    (pack { v with head := some x } (pushed dest x
      (Function.update (transferred src dest (x :: rest) carried w) src rest)) o) = _
  rw [hw]
  simp only [effect, probe, stepAux, pack_control, pack_work, transferred_src]
  rfl

theorem transfer_run (src : Register) (dest : List Register) (keep : Option Symbol → Bool)
    (hn : dest.Nodup) (hs : src ∉ dest)
    (v : Control) (w : Work) (o : List Bool) (taken rest : List Symbol)
    (hw : w src = taken ++ rest) (hp : ∀ x ∈ taken, keep (some x) = true)
    (hr : keep rest.head? = false) :
    Bounded (transfer src dest keep) (pack v w o)
      (pack { v with head := rest.head? } (transferred src dest rest taken.reverse w) o)
      (2 * taken.length + 2) := by
  let cfg := fun (xs ys : List Symbol) =>
    pack { v with head := xs.head? } (transferred src dest xs ys w) o
  have hl := foldLoop (fun (v : Control) => keep v.head) _
    1 cfg (fun x ys => x :: ys) rest taken (fun _ => hr)
    (fun x hx _ _ => hp x hx)
    (fun x _ xs ys => transfer_atom src dest hn hs v w o x (xs ++ rest) ys) []
  have hstart : transferred src dest (taken ++ rest) [] w = w := by
    funext j
    by_cases hi : j = src
    · subst j
      simp [transferred, hw]
    · simp [transferred, hi]
  have hrev : taken.foldl (fun ys x => x :: ys) [] = taken.reverse := by
    have aux (xs ys : List Symbol) :
        xs.foldl (fun acc x => x :: acc) ys = xs.reverse ++ ys := by
      induction xs generalizing ys with
      | nil => rfl
      | cons x xs ih => simp [ih, List.reverse_cons, List.append_assoc]
    simpa using aux taken []
  change Bounded _ (pack { v with head := (taken ++ rest).head? }
    (transferred src dest (taken ++ rest) [] w) o) (pack { v with head := rest.head? }
    (transferred src dest rest (taken.foldl (fun ys x => x :: ys) []) w) o) _ at hl
  rw [hstart, hrev, ← hw] at hl
  exact ((probe_run src v w o).seq hl).weaken (by omega)

def clear (i : Register) : Code := transfer i [] Option.isSome

theorem clear_run (i : Register) (v : Control) (w : Work) (o : List Bool) :
    Bounded (clear i) (pack v w o)
      (pack { v with head := none } (Function.update w i []) o) (2 * (w i).length + 2) := by
  have h := transfer_run i [] Option.isSome (by simp) (by simp) v w o (w i) []
    (by simp) (by simp) rfl
  have he : transferred i [] [] (w i).reverse w = Function.update w i [] := by
    funext j
    simp [transferred, Function.update_apply]
  simpa only [he, List.head?_nil, clear] using h

end CDUMachine

namespace CDUMachine

open Turing.TM2 Prog CDUCertificate

def copy (src dst : Register) : Code :=
  .seq (clear dst)
    (.seq (transfer src [9] Option.isSome) (transfer 9 [src, dst] Option.isSome))

theorem copy_run (src dst : Register) (hs : src ≠ 9) (hd : dst ≠ 9) (hne : src ≠ dst)
    (v : Control) (w : Work) (o : List Bool) (htmp : w 9 = []) :
    Bounded (copy src dst) (pack v w o)
      (pack { v with head := none } (Function.update w dst (w src)) o)
      (2 * (w dst).length + 4 * (w src).length + 6) := by
  let w₁ := Function.update w dst []
  let w₂ := transferred src [9] [] (w src).reverse w₁
  let u := { v with head := none }
  have h₁ := clear_run dst v w o
  have h₂ := transfer_run src [9] Option.isSome (by simp) (by simpa using hs) u w₁ o (w src) []
    (by simp [w₁, hne]) (by simp) rfl
  have h₂tmp : w₂ 9 = (w src).reverse := by simp [w₂, transferred, Ne.symm hs, w₁, Ne.symm hd, htmp]
  have h₃ := transfer_run 9 [src, dst] Option.isSome (by simpa using hne)
    (by simp [Ne.symm hs, Ne.symm hd]) u w₂ o (w src).reverse [] (by simpa using h₂tmp)
    (by simp) rfl
  have hout : transferred 9 [src, dst] [] (w src).reverse.reverse w₂ = Function.update w dst (w src) := by
    funext j
    by_cases h : j = 9
    · subst j
      simp [transferred, Function.update_of_ne (Ne.symm hd), htmp]
    by_cases h₁ : j = src
    · subst j
      simp [transferred, w₂, hs, Function.update_of_ne hne]
    by_cases h₂ : j = dst
    · subst j
      simp [transferred, w₂, w₁, hd, Ne.symm hne]
    simp [transferred, w₂, w₁, h, h₁, h₂, Function.update_of_ne h₂]
  simp only [hout, List.length_reverse, List.head?_nil] at h₃
  exact (h₁.seq (h₂.seq h₃)).weaken (by omega)

def wordData (rows : List (List Bool)) : List Symbol :=
  (encodeRows rows).map Sum.inl

def data (r : List Bool) : List Symbol := r.map fun x => .inl (some x)

theorem wordData_cons (r : List Bool) (rs : List (List Bool)) :
    wordData (r :: rs) = data r ++ Sum.inl none :: wordData rs := by
  simp [wordData, data, encodeRows_cons, List.map_map, Function.comp_def]

theorem wordData_cons_nonempty (r : List Bool) (rs : List (List Bool)) :
    (wordData (r :: rs)).head?.isSome = true := by
  rw [wordData_cons]
  cases r <;> rfl

def isBit : Option Symbol → Bool
  | some (.inl (some _)) => true
  | _ => false

def skipRow (i : Register) : Code :=
  .seq (transfer i [] isBit) (.atom (pop i .halt))

theorem skipRow_run (i : Register) (v : Control) (w : Work) (o : List Bool)
    (r : List Bool) (rs : List (List Bool)) (hw : w i = wordData (r :: rs)) :
    Bounded (skipRow i) (pack v w o)
      (pack { v with head := some (.inl none) } (Function.update w i (wordData rs)) o)
      (2 * r.length + 3) := by
  have ht := transfer_run i [] isBit (by simp) (by simp) v w o (data r)
    (Sum.inl none :: wordData rs) (hw.trans (wordData_cons r rs))
    (by intro x hx; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx; rfl) rfl
  have h₁ : transferred i [] (Sum.inl none :: wordData rs) (data r).reverse w =
      Function.update w i (Sum.inl none :: wordData rs) := by
    funext j
    simp [transferred, Function.update_apply]
  rw [h₁] at ht
  have hp := pop_run i { v with head := some (.inl none) }
    (Function.update w i (Sum.inl none :: wordData rs)) o
  have h₂ : Function.update (Function.update w i (Sum.inl none :: wordData rs))
      i (wordData rs) = Function.update w i (wordData rs) := by
    funext j
    by_cases h : j = i <;> simp [Function.update_apply, h]
  simp only [Function.update_self, List.tail_cons, h₂] at hp
  have hh := ht.seq hp
  exact hh.weaken (by simp [data])

def rowBody (cursor : Register) (body : Code) : Code :=
  .seq body (.seq (skipRow cursor) (.atom (probe cursor .halt)))

def eachRow (cursor : Register) (body : Code) : Code :=
  .seq (.atom (probe cursor .halt)) (.loop (fun v => v.head.isSome) (rowBody cursor body))

theorem eachRow_run (i : Register) (body : Code) (N cost : Nat) (o : List Bool)
    (I : List (List Bool) → Control → Work → Prop)
    (hhead : ∀ rs v w h, I rs v w → I rs {v with head := h} w)
    (hbody : ∀ r rs v w, w i = wordData (r :: rs) → I (r :: rs) v w →
      ∃ u w', w' i = w i ∧ Bounded body (pack v w o) (pack u w' o) cost ∧
        I rs u (Function.update w' i (wordData rs)))
    (rs : List (List Bool)) (v : Control) (w : Work)
    (hw : w i = wordData rs) (hI : I rs v w)
    (hlen : ∀ r ∈ rs, r.length ≤ N) :
    ∃ u w', w' i = [] ∧ I [] u w' ∧
      Bounded (eachRow i body) (pack v w o) (pack u w' o)
        ((cost + 2 * N + 5) * rs.length + 2) := by
  have go (rs : List (List Bool)) (v : Control) (w : Work)
      (hw : w i = wordData rs) (hI : I rs v w) (hv : v.head = (w i).head?)
      (hlen : ∀ r ∈ rs, r.length ≤ N) :
      ∃ u w', w' i = [] ∧ I [] u w' ∧
        Bounded (.loop (fun v => v.head.isSome) (rowBody i body))
          (pack v w o) (pack u w' o) ((cost + 2 * N + 5) * rs.length + 1) := by
    induction rs generalizing v w with
    | nil =>
        refine ⟨v, w, hw, hI, ?_⟩
        simpa using Bounded.done (p := rowBody i body)
          (s := pack v w o) (show v.head.isSome = false by rw [hv, hw]; rfl)
    | cons r rs ih =>
        obtain ⟨u, w', hsame, hstep, hnext⟩ := hbody r rs v w hw hI
        let w₂ := Function.update w' i (wordData rs)
        let u₂ := { u with head := some (.inl none) }
        let u₃ := { u with head := (wordData rs).head? }
        have hskip := skipRow_run i u w' o r rs (hsame.trans hw)
        have hprobe : Bounded (.atom (probe i .halt)) (pack u₂ w₂ o) (pack u₃ w₂ o) 1 := by
          simpa [u₂, w₂, u₃, Function.update_self] using probe_run i u₂ w₂ o
        have hw₂ : w₂ i = wordData rs := Function.update_self i _ _
        obtain ⟨t, wt, hwt, hfinal, hloop⟩ := ih u₃ w₂ hw₂
          (hhead rs u w₂ _ hnext) (by simp [u₃, hw₂])
          (fun a ha => hlen a (List.mem_cons_of_mem _ ha))
        have hguard : v.head.isSome = true := by
          rw [hv, hw]
          exact wordData_cons_nonempty r rs
        refine ⟨t, wt, hwt, hfinal,
          (Bounded.more (s := pack v w o) hguard (hstep.seq (hskip.seq hprobe)) hloop).weaken ?_⟩
        have hn := hlen r (by simp)
        simp only [List.length_cons, Nat.mul_succ]
        omega
  let v₁ := { v with head := (w i).head? }
  obtain ⟨t, wt, ht, hIt, hr⟩ := go rs v₁ w hw (hhead rs v w _ hI) rfl hlen
  refine ⟨t, wt, ht, hIt, ((probe_run i v w o).seq hr).weaken ?_⟩
  omega

end CDUMachine

namespace CDUMachine

open Turing.TM2 Prog CDUCertificate

def heads (v : Control) : Option (Bool × Bool × Bool × Bool) :=
  match v.a, v.b, v.c, v.d with
  | some (.inl (some a)), some (.inl (some b)), some (.inl (some c)), some (.inr m) =>
      some (a, b, c, m)
  | _, _, _, _ => none

def isDelimiter : Option Symbol → Bool
  | some (.inl none) => true
  | _ => false

def advanceFlags (v : Control) : Control :=
  match heads v with
  | none => v
  | some (a, b, c, m) =>
      { v with good := v.good && (c == (if m then a else b))
               left := v.left || (a && m)
               right := v.right || (a && !m) }

def refreshed (v : Control) (w : Work) : Control :=
  { v with a := (w 5).head?
           b := (w 6).head?
           c := (w 7).head?
           d := (w 8).head? }

def readFour (q : Act) : Act :=
  .peek (some 5) (fun v h => { v with a := h })
    (.peek (some 6) (fun v h => { v with b := h })
      (.peek (some 7) (fun v h => { v with c := h })
        (.peek (some 8) (fun v h => { v with d := h }) q)))

def cmpStep : Code :=
  .atom (.load advanceFlags (pop 5 (pop 6 (pop 7 (pop 8 (readFour .halt))))))

def finishFlags (v : Control) : Control :=
  { v with good := v.good && v.left && v.right &&
      isDelimiter v.a && isDelimiter v.b &&
      isDelimiter v.c && v.d.isNone }

def compareLoop : Code := .loop (fun v => (heads v).isSome) cmpStep

def compare : Code :=
  .seq (.atom (.load (fun v => { v with good := true, left := false, right := false })
      (readFour .halt)))
    (.seq compareLoop (set finishFlags))

def tailFour (w : Work) : Work :=
  fun j => if j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 then (w j).tail else w j

theorem cmpStep_run (v : Control) (w : Work) (o : List Bool) :
    Bounded cmpStep (pack v w o)
      (pack (refreshed (advanceFlags v) (tailFour w)) (tailFour w) o) 1 := by
  have h : Function.update (Function.update (Function.update (Function.update w 5 (w 5).tail)
      6 (w 6).tail) 7 (w 7).tail) 8 (w 8).tail = tailFour w := by
    funext j
    by_cases h5 : j = 5 <;> by_cases h6 : j = 6 <;>
      by_cases h7 : j = 7 <;> by_cases h8 : j = 8 <;>
      simp [Function.update_apply, tailFour, h5, h6, h7, h8] at *
  apply Bounded.atom_eq
  simp only [cmpStep, effect, stepAux, pop, update_pack, pack_control, pack_work]
  have h56 : (6 : Register) ≠ 5 := by decide
  have h75 : (7 : Register) ≠ 5 := by decide
  have h76 : (7 : Register) ≠ 6 := by decide
  have h85 : (8 : Register) ≠ 5 := by decide
  have h86 : (8 : Register) ≠ 6 := by decide
  have h87 : (8 : Register) ≠ 7 := by decide
  simp only [Function.update_of_ne h56, Function.update_of_ne h75, Function.update_of_ne h76,
    Function.update_of_ne h85, Function.update_of_ne h86, Function.update_of_ne h87, h]
  rfl

def preserved (w w' : Work) : Prop :=
  (∀ j, (w' j).length ≤ (w j).length) ∧
    ∀ j : Register, j.val < 5 ∨ j.val = 9 → w' j = w j

theorem preserved_tailFour (w : Work) : preserved w (tailFour w) := by
  constructor
  · intro j
    unfold tailFour
    split
    · cases w j <;> simp
    · exact le_rfl
  · intro j hj
    have hd : ¬(j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) := by
      rintro (rfl | rfl | rfl | rfl) <;> omega
    exact if_neg hd

theorem preserved.trans {x y z : Work} (h₁ : preserved x y) (h₂ : preserved y z) :
    preserved x z :=
  ⟨fun j => (h₂.1 j).trans (h₁.1 j), fun j hj => (h₂.2 j hj).trans (h₁.2 j hj)⟩

theorem compareLoop_run (a b c mask : List Bool) (xa xb xc : List Symbol)
    (v : Control) (w : Work) (o : List Bool)
    (ha : w 5 = data a ++ Sum.inl none :: xa)
    (hb : w 6 = data b ++ Sum.inl none :: xb)
    (hc : w 7 = data c ++ Sum.inl none :: xc)
    (hm : w 8 = mask.map Sum.inr) :
    ∃ u w', preserved w w' ∧ u.all = v.all ∧ u.found = v.found ∧
      (finishFlags u).good = compareBits a b c mask v.good v.left v.right ∧
      Bounded compareLoop (pack (refreshed v w) w o) (pack u w' o)
        (2 * mask.length + 1) := by
  induction mask generalizing a b c v w with
  | nil =>
      refine ⟨refreshed v w, w, ⟨fun _ => le_rfl, fun _ _ => rfl⟩, rfl, rfl, ?_, ?_⟩
      · cases a <;> cases b <;> cases c <;>
          simp [finishFlags, isDelimiter, refreshed, ha, hb, hc, hm, data, compareBits]
      · apply Bounded.done
        change (heads (refreshed v w)).isSome = false
        cases a <;> cases b <;> cases c <;> simp [heads, refreshed, ha, hb, hc, hm, data]
  | cons m ms ih =>
      have hstop
          (h : (heads (refreshed v w)).isSome = false)
          (h' : (finishFlags (refreshed v w)).good = compareBits a b c (m :: ms) v.good v.left v.right) :
          ∃ u w', preserved w w' ∧ u.all = v.all ∧ u.found = v.found ∧
            (finishFlags u).good = compareBits a b c (m :: ms) v.good v.left v.right ∧
            Bounded compareLoop (pack (refreshed v w) w o) (pack u w' o)
              (2 * (m :: ms).length + 1) := by
        refine ⟨refreshed v w, w, ⟨fun _ => le_rfl, fun _ _ => rfl⟩, rfl, rfl, h', ?_⟩
        exact (Bounded.done h).weaken (by omega)
      cases a <;> cases b <;> cases c
      all_goals first
      | apply hstop <;> (simp [heads, finishFlags, refreshed, ha, hb, hc, hm, data, compareBits] <;> done)
      | skip
      rename_i a as b bs c cs
      have hheads : heads (refreshed v w) = some (a, b, c, m) := by
        simp [heads, refreshed, ha, hb, hc, hm, data]
      let v₁ := advanceFlags (refreshed v w)
      let w₁ := tailFour w
      have h5 : w₁ 5 = data as ++ Sum.inl none :: xa := by simp [w₁, tailFour, ha, data]
      have h6 : w₁ 6 = data bs ++ Sum.inl none :: xb := by simp [w₁, tailFour, hb, data]
      have h7 : w₁ 7 = data cs ++ Sum.inl none :: xc := by simp [w₁, tailFour, hc, data]
      have h8 : w₁ 8 = ms.map Sum.inr := by simp [w₁, tailFour, hm]
      obtain ⟨u, w', hpres, hall, hfound, hres, hrun⟩ := ih as bs cs v₁ w₁ h5 h6 h7 h8
      have hv : v₁ = { refreshed v w with
          good := v.good && (c == (if m then a else b))
          left := v.left || (a && m)
          right := v.right || (a && !m) } := by
        unfold v₁ advanceFlags
        rw [hheads]
        rfl
      refine ⟨u, w', (preserved_tailFour w).trans hpres, ?_, ?_, ?_, ?_⟩
      · rw [hv] at hall
        exact hall
      · rw [hv] at hfound
        exact hfound
      · rw [hv] at hres
        exact hres
      · have hg : (heads (refreshed v w)).isSome = true := by rw [hheads]; rfl
        exact (Bounded.more (s := pack (refreshed v w) w o) hg
          (cmpStep_run (refreshed v w) w o) hrun).weaken (by simp; omega)

theorem compare_run (a b c mask : List Bool) (xa xb xc : List Symbol)
    (v : Control) (w : Work) (o : List Bool)
    (ha : w 5 = data a ++ Sum.inl none :: xa)
    (hb : w 6 = data b ++ Sum.inl none :: xb)
    (hc : w 7 = data c ++ Sum.inl none :: xc)
    (hm : w 8 = mask.map Sum.inr) :
    ∃ u w', preserved w w' ∧ u.all = v.all ∧ u.found = v.found ∧
      u.good = matchRow mask a b c ∧
      Bounded compare (pack v w o) (pack u w' o) (2 * mask.length + 3) := by
  let v₁ := { v with good := true, left := false, right := false }
  obtain ⟨u, w', hp, he, hf, hg, hr⟩ := compareLoop_run a b c mask xa xb xc v₁ w o ha hb hc hm
  refine ⟨finishFlags u, w', hp, he, hf, ?_, ?_⟩
  · exact hg.trans (compareBits_matchRow a b c mask)
  · have h₁ : Bounded (.atom (.load (fun v => { v with good := true, left := false, right := false })
        (readFour .halt))) (pack v w o) (pack (refreshed v₁ w) w o) 1 := Bounded.atom_eq rfl
    exact (h₁.seq (hr.seq (set_run finishFlags u w' o))).weaken (by omega)

end CDUMachine

namespace CDUMachine

open Turing.TM2 Prog CDUCertificate

def Work.Fits (N : Nat) (w : Work) : Prop :=
  w 9 = [] ∧ ∀ j, (w j).length ≤ N

theorem Work.Fits.put {N : Nat} {w : Work} (hw : Work.Fits N w) {i : Register}
    (hi : i ≠ 9) {xs : List Symbol} (hx : xs.length ≤ N) :
    Work.Fits N (Function.update w i xs) := by
  refine ⟨by simpa [Function.update_of_ne (Ne.symm hi)] using hw.1, ?_⟩
  intro j
  by_cases h : j = i
  · subst j
    simpa using hx
  · simpa [Function.update_of_ne h] using hw.2 j

theorem Work.Fits.of_preserved {N : Nat} {w w' : Work}
    (h : Work.Fits N w) (p : preserved w w') : Work.Fits N w' :=
  ⟨(p.2 9 (by decide)).trans h.1, fun j => (p.1 j).trans (h.2 j)⟩

def copyMany : List (Register × Register) → Code
  | [] => set (fun v => { v with head := none })
  | (src, dst) :: ps => .seq (copy src dst) (copyMany ps)

def assign (ps : List (Register × Register)) (w : Work) : Work :=
  ps.foldl (fun w p => Function.update w p.2 (w p.1)) w

theorem copyMany_run (pairs : List (Register × Register)) (N : Nat)
    (v : Control) (w : Work) (o : List Bool) (hw : Work.Fits N w)
    (hp : ∀ p ∈ pairs, p.1 ≠ 9 ∧ p.2 ≠ 9 ∧ p.1 ≠ p.2) :
    Work.Fits N (assign pairs w) ∧
    Bounded (copyMany pairs) (pack v w o) (pack { v with head := none } (assign pairs w) o)
      (6 * (N + 1) * pairs.length + 1) := by
  induction pairs generalizing v w with
  | nil => exact ⟨hw, set_run _ v w o⟩
  | cons p ps ih =>
      obtain ⟨hs, hd, hsd⟩ := hp p (by simp)
      have h := copy_run p.1 p.2 hs hd hsd v w o hw.1
      have hw₂ := hw.put hd (hw.2 p.1)
      obtain ⟨hl, hr⟩ := ih {v with head := none} _ hw₂
        (fun p h => hp p (List.mem_cons_of_mem _ h))
      refine ⟨hl, (h.seq hr).weaken ?_⟩
      have h₁ := hw.2 p.1
      have h₂ := hw.2 p.2
      simp only [List.length_cons, Nat.mul_succ]
      omega

def compareCopies : List (Register × Register) := [(2, 5), (3, 6), (4, 7), (0, 8)]

def candidate : Code :=
  .seq (copyMany compareCopies) (.seq compare (set fun v => { v with found := v.found || v.good }))

theorem candidate_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (mask a b c : List Bool) (as bs cs : List (List Bool))
    (hm : w 0 = mask.map Sum.inr)
    (ha : w 2 = wordData (a :: as)) (hb : w 3 = wordData (b :: bs)) (hc : w 4 = wordData (c :: cs)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 5 → wt j = w j) ∧
      u.all = v.all ∧ u.found = (v.found || matchRow mask a b c) ∧
      Bounded candidate (pack v w o) (pack u wt o) (30 * (N + 1)) := by
  let w₁ := assign compareCopies w
  let v₁ := { v with head := none }
  obtain ⟨hw₁, hcopy⟩ := copyMany_run compareCopies N v w o hw (by
    intro p hp
    simp [compareCopies] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide)
  have h5 : w₁ 5 = w 2 := by simp [w₁, assign, compareCopies, Function.update_apply]
  have h6 : w₁ 6 = w 3 := by simp [w₁, assign, compareCopies, Function.update_apply]
  have h7 : w₁ 7 = w 4 := by simp [w₁, assign, compareCopies, Function.update_apply]
  have h8 : w₁ 8 = w 0 := by simp [w₁, assign, compareCopies, Function.update_apply]
  rw [ha, wordData_cons] at h5
  rw [hb, wordData_cons] at h6
  rw [hc, wordData_cons] at h7
  obtain ⟨u, wt, hp, hu, hf, hg, hr⟩ := compare_run a b c mask _ _ _ v₁ w₁ o
    h5 h6 h7 (h8.trans hm)
  refine ⟨{u with found := u.found || u.good}, wt, hw₁.of_preserved hp, ?_, hu, ?_, ?_⟩
  · intro j hj
    rw [hp.2 j (Or.inl hj)]
    have h5 : j ≠ 5 := by intro he; subst j; omega
    have h6 : j ≠ 6 := by intro he; subst j; omega
    have h7 : j ≠ 7 := by intro he; subst j; omega
    have h8 : j ≠ 8 := by intro he; subst j; omega
    simp [w₁, assign, compareCopies, Function.update_of_ne h5, Function.update_of_ne h6,
      Function.update_of_ne h7, Function.update_of_ne h8]
  · simp [hf, hg, v₁]
  · have hmask : mask.length ≤ N := by simpa [hm] using hw.2 0
    refine (hcopy.seq (hr.seq (set_run _ u wt o))).weaken ?_
    simp [compareCopies]
    omega

theorem wordData_length (rows : List (List Bool)) :
    rows.length ≤ (wordData rows).length := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
      rw [wordData_cons]
      simp only [List.length_cons, List.length_append]
      omega

theorem row_mem_length (rows : List (List Bool)) (r : List Bool) (hr : r ∈ rows) :
    r.length ≤ (wordData rows).length := by
  induction rows with
  | nil => simp at hr
  | cons x xs ih =>
      rw [wordData_cons]
      simp only [List.length_append, List.length_cons, List.mem_cons] at *
      rcases hr with rfl | hr
      · simp [data]
      · have hh := ih hr
        omega

/- The current flag combined with the fold of the remaining rows is invariant
under a single iteration. This handles both existential and universal scans. -/
theorem eachRow_accumulate (i : Register) (hi : i ≠ 9) (body : Code)
    (N cost : Nat) (o : List Bool) (flag : Control → Bool)
    (hflag : ∀ v h, flag {v with head := h} = flag v)
    (combine : Bool → Bool → Bool) (unit : Bool)
    (hassoc : ∀ a b c, combine (combine a b) c = combine a (combine b c))
    (hunit : ∀ a, combine a unit = a)
    (test : List Bool → Bool) (P : Control → Work → Prop)
    (Phead : ∀ v w h, P v w → P {v with head := h} w)
    (Pskip : ∀ v w xs, P v w → P v (Function.update w i xs))
    (step : ∀ r rs v w, Work.Fits N w → P v w → w i = wordData (r :: rs) →
      ∃ u w', Work.Fits N w' ∧ P u w' ∧ w' i = w i ∧
        flag u = combine (flag v) (test r) ∧
        Bounded body (pack v w o) (pack u w' o) cost)
    (rs : List (List Bool)) (v : Control) (w : Work)
    (hfit : Work.Fits N w) (hp : P v w) (hw : w i = wordData rs) :
    ∃ u w', Work.Fits N w' ∧ P u w' ∧
      flag u = combine (flag v) (rs.foldr (fun r a => combine (test r) a) unit) ∧
      Bounded (eachRow i body) (pack v w o) (pack u w' o)
        ((cost + 2 * N + 5) * rs.length + 2) := by
  let fold := fun rows : List (List Bool) => rows.foldr (fun r a => combine (test r) a) unit
  let I := fun rows v' w' => Work.Fits N w' ∧ P v' w' ∧
    combine (flag v') (fold rows) = combine (flag v) (fold rs)
  obtain ⟨u, w', _, ⟨hf, hP, he⟩, hr⟩ := eachRow_run i body N cost o I
    (fun _ _ _ h hI => ⟨hI.1, Phead _ _ h hI.2.1, by rw [hflag]; exact hI.2.2⟩)
    (by
      intro r tail v' w' hc hI
      obtain ⟨u, z, hz, hP, hcur, htest, hrun⟩ := step r tail v' w' hI.1 hI.2.1 hc
      have hlen : (wordData tail).length ≤ N := by
        have h := hI.1.2 i
        rw [hc, wordData_cons] at h
        simp only [List.length_append, List.length_cons] at h
        omega
      exact ⟨u, z, hcur, hrun, hz.put hi hlen, Pskip _ _ _ hP,
        by rw [htest, hassoc]; exact hI.2.2⟩)
    rs v w hw ⟨hfit, hp, rfl⟩ (by
      intro r hr
      exact (row_mem_length rs r hr).trans (hw ▸ hfit.2 i))
  exact ⟨u, w', hf, hP, by simpa only [fold, List.foldr_nil, hunit] using he, hr⟩

theorem fold_or (rows : List (List Bool)) (f : List Bool → Bool) :
    rows.foldr (fun r a => f r || a) false = rows.any f := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [ih]

theorem fold_and (rows : List (List Bool)) (f : List Bool → Bool) :
    rows.foldr (fun r a => f r && a) true = rows.all f := by
  induction rows with
  | nil => rfl
  | cons r rs ih => simp [ih]

def search : Code :=
  .seq (set fun v => {v with found := false})
    (.seq (copy 1 4) (eachRow 4 candidate))

def innerAll : Code :=
  .seq search (set fun v => {v with all := v.all && v.found})

def outerBody : Code := .seq (copy 1 3) (eachRow 3 innerAll)

def checkRows : Code := .seq (copy 1 2) (eachRow 2 outerBody)

theorem search_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (mask a b : List Bool) (rows as bs : List (List Bool))
    (hm : w 0 = mask.map Sum.inr) (hrows : w 1 = wordData rows)
    (ha : w 2 = wordData (a :: as)) (hb : w 3 = wordData (b :: bs)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 4 → wt j = w j) ∧
      u.all = v.all ∧ u.found = rows.any (matchRow mask a b) ∧
      Bounded search (pack v w o) (pack u wt o) (50 * (N + 1)^2) := by
  let v₀ := { v with found := false }
  let v₁ := { v₀ with head := none }
  let w₁ := Function.update w 4 (w 1)
  have hcopy := copy_run 1 4 (by decide) (by decide) (by decide) v₀ w o hw.1
  have hw₁ := hw.put (i := 4) (by decide) (hw.2 1)
  let P := fun (u : Control) (wt : Work) => (∀ j : Register, j.val < 4 → wt j = w j) ∧ u.all = v.all
  have hpres : ∀ (xs : List Symbol) (wt : Work) (j : Register), j.val < 4 →
      Function.update wt 4 xs j = wt j := by
    intro xs wt j hj
    apply Function.update_of_ne
    intro he
    subst j
    omega
  have hp : P v₁ w₁ := ⟨fun j hj => hpres _ _ j hj, rfl⟩
  obtain ⟨u, wt, hfit, ⟨hframe, hall⟩, hf, hr⟩ := eachRow_accumulate 4 (by decide)
    candidate N (30 * (N + 1)) o Control.found (fun _ _ => rfl) Bool.or false Bool.or_assoc
    (by intro a; cases a <;> rfl) (matchRow mask a b) P
    (fun _ _ _ h => h) (fun _ _ _ h => ⟨fun j hj => (hpres _ _ j hj).trans (h.1 j hj), h.2⟩)
    (by
      intro r rs x z hz hp hc
      obtain ⟨u, wt, ht, hf, he, hg, hr⟩ := candidate_run N x z o hz mask a b r as bs rs
        ((hp.1 0 (by decide)).trans hm) ((hp.1 2 (by decide)).trans ha)
        ((hp.1 3 (by decide)).trans hb) hc
      exact ⟨u, wt, ht, ⟨fun j hj => (hf j (by omega)).trans (hp.1 j hj), he.trans hp.2⟩,
        hf 4 (by decide), hg, hr⟩)
    rows v₁ w₁ hw₁ hp (by simpa [w₁] using hrows)
  refine ⟨u, wt, hfit, hframe, hall, by simpa [v₁, v₀, fold_or] using hf, ?_⟩
  have h₁ := hw.2 1
  have h₄ := hw.2 4
  have hn : rows.length ≤ N := (wordData_length rows).trans (hrows ▸ h₁)
  refine ((set_run _ v w o).seq (hcopy.seq hr)).weaken ?_
  have hmul := Nat.mul_le_mul_left (30 * (N + 1) + 2 * N + 5) hn
  nlinarith

theorem innerAll_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (mask a b : List Bool) (rows as bs : List (List Bool))
    (hm : w 0 = mask.map Sum.inr) (hrows : w 1 = wordData rows)
    (ha : w 2 = wordData (a :: as)) (hb : w 3 = wordData (b :: bs)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 4 → wt j = w j) ∧
      u.all = (v.all && rows.any (matchRow mask a b)) ∧
      Bounded innerAll (pack v w o) (pack u wt o) (50 * (N + 1)^2 + 1) := by
  obtain ⟨u, wt, ht, hp, he, hf, hr⟩ := search_run N v w o hw mask a b rows as bs hm hrows ha hb
  exact ⟨{u with all := u.all && u.found}, wt, ht, hp, by simp [he, hf], hr.seq (set_run _ u wt o)⟩

def isWord : Option Symbol → Bool
  | some (.inl _) => true
  | _ => false

def preparation : Code :=
  .seq (transfer 0 [9] isWord)
    (.seq (.atom (probe 9 .halt))
      (.seq (set fun v => {v with all := isDelimiter v.head})
        (transfer 9 [1] Option.isSome)))

def clearAll : List Register → Code
  | [] => .atom (.push none (fun v => v.all) (.load (fun _ => initial) .halt))
  | i :: is => .seq (clear i) (clearAll is)

def verifier : Code :=
  .seq preparation
    (.seq (.branch Control.all checkRows (set id))
      (clearAll (List.ofFn (fun j : Register => j))))

end CDUMachine

namespace CDUMachine

open Turing.TM2 Prog CDUCertificate

def quantCost (N cost : Nat) : Nat := 6 * (N + 1) + ((cost + 2 * N + 5) * N + 2)

theorem forallRows_run (i : Register) (hi : i ≠ 9) (h1 : (1 : Register) ≠ i)
    (body : Code) (N cost : Nat) (o : List Bool)
    (rows : List (List Bool)) (test : List Bool → Bool) (v : Control) (w : Work)
    (hfit : Work.Fits N w) (hrows : w 1 = wordData rows)
    (step : ∀ r rs x z, Work.Fits N z →
      (∀ j : Register, j.val < i.val → z j = w j) → z i = wordData (r :: rs) →
      ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val ≤ i.val → wt j = z j) ∧
        u.all = (x.all && test r) ∧
        Bounded body (pack x z o) (pack u wt o) cost) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < i.val → wt j = w j) ∧
      u.all = (v.all && rows.all test) ∧
      Bounded (.seq (copy 1 i) (eachRow i body)) (pack v w o) (pack u wt o)
        (quantCost N cost) := by
  let P := fun (_ : Control) (z : Work) => ∀ j : Register, j.val < i.val → z j = w j
  have hp (x : Control) (z : Work) (xs : List Symbol) (h : P x z) :
      P x (Function.update z i xs) := by
    intro j hj
    rw [Function.update_of_ne (by intro he; subst j; omega)]
    exact h j hj
  let v₁ := {v with head := none}
  let w₁ := Function.update w i (w 1)
  have hcopy := copy_run 1 i (by decide) hi h1 v w o hfit.1
  have hfit₁ := hfit.put hi (hfit.2 1)
  have hw₁ : w₁ i = wordData rows := by simpa [w₁] using hrows
  obtain ⟨u, wt, hft, hP, he, hr⟩ := eachRow_accumulate i hi body N cost o
    Control.all (fun _ _ => rfl) Bool.and true Bool.and_assoc
    (by intro a; cases a <;> rfl) test P (fun _ _ _ h => h) hp
    (by
      intro r rs x z hz hP hc
      obtain ⟨u, wt, hf, hp, ha, hr⟩ := step r rs x z hz hP hc
      exact ⟨u, wt, hf, fun j hj => (hp j (by omega)).trans (hP j hj), hp i le_rfl, ha, hr⟩)
    rows v₁ w₁ hfit₁ (hp v₁ w (w 1) (fun _ _ => rfl)) hw₁
  refine ⟨u, wt, hft, hP, by simpa [v₁, fold_and] using he, (hcopy.seq hr).weaken ?_⟩
  have hN₁ := hfit.2 1
  have hNi := hfit.2 i
  have hlen : rows.length ≤ N := (wordData_length rows).trans (hrows ▸ hN₁)
  have hmul := Nat.mul_le_mul_left (cost + 2 * N + 5) hlen
  unfold quantCost
  omega

theorem outerBody_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (mask a : List Bool) (rows as : List (List Bool))
    (hm : w 0 = mask.map Sum.inr) (hrows : w 1 = wordData rows)
    (ha : w 2 = wordData (a :: as)) :
    ∃ u wt, Work.Fits N wt ∧ (∀ j : Register, j.val < 3 → wt j = w j) ∧
      u.all = (v.all && rows.all (fun b => rows.any (matchRow mask a b))) ∧
      Bounded outerBody (pack v w o) (pack u wt o) (quantCost N (50 * (N + 1)^2 + 1)) := by
  apply forallRows_run 3 (by decide) (by decide) innerAll N _ o rows _ v w hw hrows
  intro r rs x z hz hp hc
  obtain ⟨u, wt, hfit, hframe, he, hr⟩ := innerAll_run N x z o hz mask a r rows as rs
    ((hp 0 (by decide)).trans hm) ((hp 1 (by decide)).trans hrows)
    ((hp 2 (by decide)).trans ha) hc
  exact ⟨u, wt, hfit, fun j hj => hframe j (by omega), he, hr⟩

theorem checkRows_run (N : Nat) (v : Control) (w : Work) (o : List Bool)
    (hw : Work.Fits N w) (mask : List Bool) (rows : List (List Bool))
    (hm : w 0 = mask.map Sum.inr) (hrows : w 1 = wordData rows) :
    ∃ u wt, Work.Fits N wt ∧
      u.all = (v.all && rows.all (fun a => rows.all (fun b => rows.any (matchRow mask a b)))) ∧
      Bounded checkRows (pack v w o) (pack u wt o)
        (quantCost N (quantCost N (50 * (N + 1)^2 + 1))) := by
  obtain ⟨u, wt, hfit, _, he, hr⟩ :=
    forallRows_run 2 (by decide) (by decide) outerBody N _ o rows _ v w hw hrows (by
      intro r rs x z hz hp hc
      obtain ⟨u, wt, hfit, hframe, he, hr⟩ := outerBody_run N x z o hz mask r rows rs
        ((hp 0 (by decide)).trans hm) ((hp 1 (by decide)).trans hrows) hc
      exact ⟨u, wt, hfit, fun j hj => hframe j (by omega), he, hr⟩)
  exact ⟨u, wt, hfit, he, hr⟩

end CDUMachine

namespace CDUMachine

open Turing.TM2 Prog CDUCertificate OMA.S_mo_107830

def startWork (word : List (Option Bool)) (mask : List Bool) : Work :=
  fun j => if j = 0 then word.map Sum.inl ++ mask.map Sum.inr else []

def preparedWork (word : List (Option Bool)) (mask : List Bool) : Work :=
  fun j => if j = 0 then mask.map Sum.inr else if j = 1 then word.map Sum.inl else []

theorem prepared_fits (word : List (Option Bool)) (mask : List Bool) :
    Work.Fits (word.length + mask.length) (preparedWork word mask) := by
  refine ⟨rfl, ?_⟩
  intro j
  unfold preparedWork
  split
  · simp
  · split <;> simp

theorem delimiter_last (word : List (Option Bool)) :
    isDelimiter ((word.map (Sum.inl (β := Bool))).reverse.head?) = (word.getLast? == some none) := by
  rw [List.head?_reverse, List.getLast?_map]
  cases h : word.getLast? with
  | none => rfl
  | some b => cases b <;> rfl

theorem preparation_run (word : List (Option Bool)) (mask : List Bool) :
    Bounded preparation (pack initial (startWork word mask) [])
      (pack {initial with all := word.getLast? == some none} (preparedWork word mask) [])
      (4 * word.length + 6) := by
  let w := startWork word mask
  let front : List Symbol := word.map Sum.inl
  let back : List Symbol := mask.map Sum.inr
  let v₁ := {initial with head := back.head?}
  let w₁ := transferred 0 [9] back front.reverse w
  let v₂ := {v₁ with head := (w₁ 9).head?}
  let v₃ := {v₂ with all := isDelimiter v₂.head}
  have h₁ := transfer_run 0 [9] isWord (by decide) (by decide) initial w [] front back rfl
    (by intro x hx; obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx; rfl)
    (by cases mask <;> rfl)
  have h₂ := probe_run 9 v₁ w₁ []
  have h₃ := set_run (fun v => {v with all := isDelimiter v.head}) v₂ w₁ []
  have hscratch : w₁ 9 = front.reverse := by simp [w₁, transferred, w, startWork]
  have h₄ := transfer_run 9 [1] Option.isSome (by decide) (by decide) v₃ w₁ [] front.reverse []
    (by simpa using hscratch) (by simp) rfl
  have hout : transferred 9 [1] [] front.reverse.reverse w₁ = preparedWork word mask := by
    funext j
    rcases eq_or_ne j 9 with rfl | h9
    · rfl
    rcases eq_or_ne j 0 with rfl | h0
    · rfl
    rcases eq_or_ne j 1 with rfl | h1
    · simp [w₁, transferred, preparedWork, w, startWork, front]
    simp [transferred, preparedWork, h9, h0, h1, w₁, w, startWork]
  have hv : {v₃ with head := ([] : List Symbol).head?} =
      {initial with all := word.getLast? == some none} := by
    change {initial with all := isDelimiter (w₁ 9).head?} = _
    rw [hscratch, delimiter_last]
  rw [hout, hv] at h₄
  exact (h₁.seq (h₂.seq (h₃.seq h₄))).weaken (by simp [front]; omega)

def erase (is : List Register) (w : Work) : Work :=
  fun j => if j ∈ is then [] else w j

theorem clearAll_run (is : List Register) (N : Nat)
    (v : Control) (w : Work) (o : List Bool) (hw : ∀ j, (w j).length ≤ N) :
    Bounded (clearAll is) (pack v w o) (pack initial (erase is w) (v.all :: o))
      ((2 * N + 2) * is.length + 1) := by
  induction is generalizing v w with
  | nil =>
      have he : erase [] w = w := by funext j; simp [erase]
      rw [he]
      apply Bounded.atom_eq
      change (initial, Function.update (pack v w o).2 (none : Slot) (v.all :: o)) =
        pack initial w (v.all :: o)
      refine Prod.ext rfl ?_
      funext k
      cases k with
      | none => simp [pack]
      | some j =>
          change Function.update (pack v w o).2 (none : Slot) (v.all :: o) (some j) = w j
          simp only [Function.update_of_ne (show (some j : Slot) ≠ none by simp), pack_work]
  | cons i is ih =>
      let ws := Function.update w i []
      have hh : ∀ j, (ws j).length ≤ N := by
        intro j
        by_cases hj : j = i
        · subst j
          simp [ws]
        · simpa [ws, Function.update_of_ne hj] using hw j
      have he : erase is ws = erase (i :: is) w := by
        funext j
        by_cases h : j = i <;> by_cases hm : j ∈ is <;>
          simp [erase, ws, Function.update_apply, h, hm]
      have hr := ih {v with head := none} ws hh
      rw [he] at hr
      refine ((clear_run i v w o).seq hr).weaken ?_
      have hi := hw i
      simp only [List.length_cons, Nat.mul_succ]
      omega

def checkCost (N : Nat) : Nat := quantCost N (quantCost N (50 * (N + 1)^2 + 1))

def verifierCost (N : Nat) : Nat :=
  (4 * N + 6) + ((1 + (checkCost N + 1)) + ((2 * N + 2) * 10 + 1))

theorem verify_of_last (word : List (Option Bool)) (mask : List Bool)
    (hlast : word.getLast? = some none) :
    verify (word, mask) =
    (incidenceRows word).all (fun a => (incidenceRows word).all
      (fun b => (incidenceRows word).any (matchRow mask a b))) := by
  have hw := encode_incidenceRows hlast
  have hne : incidenceRows word ≠ [] := by
    intro he
    rw [he] at hw
    subst word
    contradiction
  cases h : incidenceRows word with
  | nil => contradiction
  | cons r rs => simp [verify, h, hlast]

theorem verifier_run (word : List (Option Bool)) (mask : List Bool) :
    Bounded verifier (pack initial (startWork word mask) [])
      (pack initial (fun _ => []) [verify (word, mask)])
      (verifierCost (word.length + mask.length)) := by
  let N := word.length + mask.length
  let w := preparedWork word mask
  let v := {initial with all := word.getLast? == some none}
  have hfit : Work.Fits N w := prepared_fits word mask
  have hclear (u : Control) (wt : Work) (ht : Work.Fits N wt) :
      Bounded (clearAll (List.ofFn (fun j : Register => j))) (pack u wt [])
        (pack initial (fun _ => []) [u.all]) ((2 * N + 2) * 10 + 1) := by
    have he : erase (List.ofFn (fun j : Register => j)) wt = fun _ => [] := by
      funext j
      have hmem : j ∈ List.ofFn (fun j : Register => j) := List.mem_ofFn.mpr ⟨j, rfl⟩
      exact if_pos hmem
    simpa only [he, List.length_ofFn] using
      clearAll_run (List.ofFn (fun j : Register => j)) N u wt [] ht.2
  have hmiddle : ∃ u wt, Work.Fits N wt ∧ u.all = verify (word, mask) ∧
      Bounded (.branch Control.all checkRows (set id)) (pack v w []) (pack u wt [])
        (1 + (checkCost N + 1)) := by
    by_cases hlast : word.getLast? = some none
    · have hvalid : v.all = true := by simp [v, hlast]
      have hw : w 1 = wordData (incidenceRows word) :=
        congrArg (List.map (Sum.inl (β := Bool))) (encode_incidenceRows hlast)
      obtain ⟨u, wt, ht, he, hr⟩ := checkRows_run N v w [] hfit mask (incidenceRows word) rfl hw
      exact ⟨u, wt, ht, by rw [he, hvalid, verify_of_last word mask hlast]; rfl,
        (Bounded.left (s := pack v w []) hvalid hr).weaken (by unfold checkCost; omega)⟩
    · have hb : (word.getLast? == some none) = false := by simpa using hlast
      have he : verify (word, mask) = false := by simp [verify, hb]
      exact ⟨v, w, hfit, hb.trans he.symm,
        (Bounded.right (s := pack v w []) hb (set_run id v w [])).weaken (by omega)⟩
  obtain ⟨u, wt, ht, he, hm⟩ := hmiddle
  have hc := hclear u wt ht
  rw [he] at hc
  refine ((preparation_run word mask).seq (hm.seq hc)).weaken ?_
  unfold verifierCost
  dsimp [N]
  omega

end CDUMachine

namespace CDUMachine

open Turing Turing.TM2 Prog CDUCertificate Polynomial

noncomputable def quantPoly (cost : Polynomial ℕ) : Polynomial ℕ :=
  6 * (X + 1) + ((cost + 2 * X + 5) * X + 2)

noncomputable def verifierPolynomial : Polynomial ℕ :=
  (4 * X + 6) + ((1 + (quantPoly (quantPoly (50 * (X + 1)^2 + 1)) + 1)) +
    ((2 * X + 2) * 10 + 1))

theorem verifierPolynomial_eval (n : ℕ) : verifierPolynomial.eval n = verifierCost n := by
  simp [verifierPolynomial, verifierCost, checkCost, quantPoly, quantCost]

theorem start_input (word : List (Option Bool)) (mask : List Bool) :
    Prog.input (Γ := alphabet) (some 0) initial (word.map Sum.inl ++ mask.map Sum.inr) =
      pack initial (startWork word mask) [] := by
  refine Prod.ext rfl ?_
  funext k
  cases k with
  | none => rfl
  | some j =>
      by_cases h : j = 0
      · subst j
        rfl
      · have he : (some j : Slot) ≠ some 0 := fun h' => h (Option.some.inj h')
        simp [Prog.input, pack, startWork, h, he]

theorem end_input (b : Bool) :
    Prog.input (Γ := alphabet) none initial [b] = pack initial (fun _ => []) [b] := by
  refine Prod.ext rfl ?_
  funext k
  cases k <;> rfl

end CDUMachine

namespace CDUCertificate

open CDUMachine Turing

theorem verifier_machine : Nonempty (TM2ComputableInPolyTime
    (Computability.encodingProd (Computability.encodingList (Option Bool))
      (Computability.encodingList Bool)).encode Computability.encodeBool verify) := by
  refine ⟨{ tm := verifier.machine (some 0) none initial
            inputAlphabet := Equiv.refl Symbol
            outputAlphabet := Equiv.refl Bool
            time := verifierPolynomial
            outputsFun := ?_ }⟩
  rintro ⟨word, mask⟩
  change TM2OutputsInTime (verifier.machine (some 0) none initial)
    (List.map id (word.map Sum.inl ++ mask.map Sum.inr)) (some [verify (word, mask)])
    (verifierPolynomial.eval ((word.map (Sum.inl (β := Bool)) ++ mask.map (Sum.inr (α := Option Bool))).length))
  simp only [List.map_id, List.length_append, List.length_map, verifierPolynomial_eval]
  refine CDUMachine.Prog.realize verifier (some 0) none initial
    (word.map Sum.inl ++ mask.map Sum.inr) [verify (word, mask)] _ ?_
  change Prog.Bounded verifier (Prog.input (Γ := alphabet) (some 0) initial (word.map Sum.inl ++ mask.map Sum.inr))
    (Prog.input (Γ := alphabet) none initial [verify (word, mask)]) (verifierCost (word.length + mask.length))
  rw [start_input, end_input]
  exact verifier_run word mask

end CDUCertificate

theorem OMA.solution : type_of% @OMA.S_mo_107830.main := by
  refine ⟨Polynomial.X, CDUCertificate.verify, CDUCertificate.verifier_machine, ?_⟩
  intro word
  simpa only [Polynomial.eval_X] using CDUCertificate.verify_spec word
