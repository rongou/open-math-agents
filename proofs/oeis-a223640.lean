import OMAStatements.S_oeis_a223640

/-!
Proof of Barker's two conjectures for OEIS A223640, by an exact transfer-matrix count.

Each line condition (unimodal, nondecreasing) is recognised by a small automaton reading the line
from its first to its last entry. Adding a bottom row to an array extends every column, the
diagonals and antidiagonals ending in that row, and finalises nothing else, so the states of
the lines meeting the bottom row form a finite summary that is updated row by row. The number of
ways to complete a summary to an array with t more rows satisfies a linear recursion over the
607 reachable summaries; the kernel checks the explicit successor table, the count tables up
to t = 14, and the order-9 recurrence for every summary at t = 5, which then propagates
to all t by linearity. The generating function follows from the recurrence and the initial terms.
-/

namespace OMA.S_oeis_a223640

open PowerSeries Finset

abbrev Q : ℕ := 2
abbrev K : ℕ := 4
abbrev κr : ℕ := 1
abbrev κc : ℕ := 1
abbrev κd : ℕ := 1
abbrev κa : ℕ := 1

/-! ## Line automata -/

abbrev LS := Option (Fin Q × Bool)

/-- Kinds: 1 unimodal, 2 nondecreasing, anything else no condition. -/
def δ (κ : ℕ) (s : LS) (b : Fin Q) : Option LS :=
  match κ, s with
  | 1, none => some (some (b, false))
  | 1, some (h, false) => some (some (b, decide (b < h)))
  | 1, some (h, true) => if b ≤ h then some (some (b, true)) else none
  | 2, none => some (some (b, false))
  | 2, some (h, _) => if h ≤ b then some (some (b, false)) else none
  | _, _ => some none

def lrun (κ : ℕ) (l : List (Fin Q)) : Option LS :=
  l.foldl (fun o b => o.bind fun s => δ κ s b) (some none)

def LP (κ : ℕ) (l : List (Fin Q)) : Prop :=
  match κ with
  | 1 => Unimodal l
  | 2 => l.IsChain (· ≤ ·)
  | _ => True

theorem lrun_append (κ : ℕ) (l : List (Fin Q)) (b : Fin Q) :
    lrun κ (l ++ [b]) = (lrun κ l).bind fun s => δ κ s b := by
  simp [lrun, List.foldl_append]

theorem nd_append (l : List (Fin Q)) (b : Fin Q) :
    (l ++ [b]).IsChain (· ≤ ·) ↔ l.IsChain (· ≤ ·) ∧ ∀ h ∈ l.getLast?, h ≤ b := by
  rw [List.isChain_append]
  simp

theorem ni_append (l : List (Fin Q)) (b : Fin Q) :
    (l ++ [b]).IsChain (· ≥ ·) ↔ l.IsChain (· ≥ ·) ∧ ∀ h ∈ l.getLast?, b ≤ h := by
  rw [List.isChain_append]
  simp

theorem unimodal_iff (l : List (Fin Q)) :
    Unimodal l ↔ ∃ m ≤ l.length, (l.take m).IsChain (· ≤ ·) ∧ (l.drop m).IsChain (· ≥ ·) := by
  constructor
  · rintro ⟨m, h⟩
    exact ⟨m, by omega, h⟩
  · rintro ⟨m, hm, h⟩
    exact ⟨⟨m, by omega⟩, h⟩

theorem getLast?_drop' (l : List (Fin Q)) (m : ℕ) (hm : m < l.length) :
    (l.drop m).getLast? = l.getLast? := by
  rw [List.getLast?_drop]
  simp [show ¬ l.length ≤ m by omega]

theorem unimodal_append (l : List (Fin Q)) (b : Fin Q) :
    Unimodal (l ++ [b]) ↔ Unimodal l ∧ (l.IsChain (· ≤ ·) ∨ ∀ h ∈ l.getLast?, b ≤ h) := by
  rw [unimodal_iff, unimodal_iff]
  constructor
  · rintro ⟨m, hm, h1, h2⟩
    simp only [List.length_append, List.length_singleton] at hm
    rcases Nat.lt_or_ge l.length m with hlt | hle
    · have hm' : m = l.length + 1 := by omega
      subst hm'
      rw [List.take_of_length_le (by simp)] at h1
      have hl := ((nd_append l b).1 h1).1
      refine ⟨⟨l.length, le_rfl, by rw [List.take_of_length_le le_rfl]; exact hl, by simp⟩, Or.inl hl⟩
    · rw [List.take_append_of_le_length hle] at h1
      rw [List.drop_append_of_le_length hle] at h2
      have h2' := (ni_append _ b).1 h2
      refine ⟨⟨m, hle, h1, h2'.1⟩, ?_⟩
      rcases Nat.lt_or_ge m l.length with hlt2 | hge
      · right
        rw [← getLast?_drop' l m hlt2]
        exact h2'.2
      · left
        rw [List.take_of_length_le hge] at h1
        exact h1
  · rintro ⟨⟨m, hm, h1, h2⟩, hor⟩
    rcases hor with hnd | hb
    · refine ⟨l.length, by simp, ?_, ?_⟩
      · rw [List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
        exact hnd
      · rw [List.drop_append_of_le_length le_rfl]
        simp
    · refine ⟨m, by simp; omega, ?_, ?_⟩
      · rw [List.take_append_of_le_length hm]
        exact h1
      · rw [List.drop_append_of_le_length hm]
        refine (ni_append _ b).2 ⟨h2, ?_⟩
        intro h hh
        rcases Nat.lt_or_ge m l.length with hlt2 | hge
        · rw [getLast?_drop' l m hlt2] at hh
          exact hb h hh
        · simp [List.drop_of_length_le hge] at hh

theorem gl (l : List (Fin Q)) (h : Fin Q) : (l ++ [h]).getLast? = some h := by simp

theorem lrun1 (l : List (Fin Q)) :
    lrun 1 l = if Unimodal l then some (l.getLast?.map fun h => (h, !decide (l.IsChain (· ≤ ·)))) else none := by
  induction l using List.reverseRecOn with
  | nil => simp [lrun, Unimodal]
  | append_singleton l b ih =>
    rw [lrun_append, ih]
    by_cases hu : Unimodal l
    · rw [if_pos hu]
      simp only [Option.bind_some]
      rcases List.eq_nil_or_concat' l with hl | ⟨l', h, rfl⟩
      · subst hl
        simp [δ, Unimodal]
      · simp only [gl, Option.map_some]
        by_cases hnd : (l' ++ [h]).IsChain (· ≤ ·)
        · have hu2 : Unimodal (l' ++ [h] ++ [b]) := (unimodal_append _ b).2 ⟨hu, Or.inl hnd⟩
          rw [if_pos hu2]
          simp only [decide_eq_true hnd, Bool.not_true, δ, gl, Option.map_some]
          congr 3
          have e : (l' ++ [h] ++ [b]).IsChain (· ≤ ·) ↔ h ≤ b := by rw [nd_append]; simp [hnd]
          by_cases hhb : h ≤ b
          · simp [e.2 hhb, not_lt.2 hhb, hnd, hhb]
          · simp [mt e.1 hhb, lt_of_not_ge hhb]
        · have hnd2 : ¬ (l' ++ [h] ++ [b]).IsChain (· ≤ ·) := fun h2 => hnd ((nd_append _ b).1 h2).1
          simp only [decide_eq_false hnd, Bool.not_false, δ, decide_eq_false hnd2, gl, Option.map_some, Bool.not_false]
          by_cases hb : b ≤ h
          · rw [if_pos hb, if_pos ((unimodal_append _ b).2 ⟨hu, Or.inr (by simpa using hb)⟩)]
          · rw [if_neg hb, if_neg]
            intro h2
            rcases ((unimodal_append _ b).1 h2).2 with h3 | h3
            · exact hnd h3
            · exact hb (by simpa using h3)
    · rw [if_neg hu, if_neg (fun h2 => hu ((unimodal_append l b).1 h2).1)]
      rfl

theorem lrun2 (l : List (Fin Q)) :
    lrun 2 l = if l.IsChain (· ≤ ·) then some (l.getLast?.map fun h => (h, false)) else none := by
  induction l using List.reverseRecOn with
  | nil => simp [lrun]
  | append_singleton l b ih =>
    rw [lrun_append, ih]
    by_cases hu : l.IsChain (· ≤ ·)
    · rw [if_pos hu]
      simp only [Option.bind_some]
      rcases List.eq_nil_or_concat' l with hl | ⟨l', h, rfl⟩
      · subst hl
        simp [δ]
      · simp only [gl, Option.map_some, δ]
        by_cases hb : h ≤ b
        · rw [if_pos hb, if_pos ((nd_append _ b).2 ⟨hu, by simpa using hb⟩)]
        · rw [if_neg hb, if_neg]
          intro h2
          exact hb (by simpa using ((nd_append _ b).1 h2).2)
    · rw [if_neg hu, if_neg (fun h2 => hu ((nd_append l b).1 h2).1)]
      rfl

theorem lrun0 (κ : ℕ) (hκ : κ ≠ 1 ∧ κ ≠ 2) (l : List (Fin Q)) : lrun κ l = some none := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l b ih =>
    rw [lrun_append, ih]
    simp only [Option.bind_some]
    rcases hκ with ⟨h1, h2⟩
    unfold δ
    split <;> simp_all

theorem alive_iff (κ : ℕ) (l : List (Fin Q)) : (lrun κ l).isSome ↔ LP κ l := by
  by_cases h1 : κ = 1
  · subst h1; rw [lrun1]; split_ifs with h <;> simp [LP, h]
  by_cases h2 : κ = 2
  · subst h2; rw [lrun2]; split_ifs with h <;> simp [LP, h]
  rw [lrun0 κ ⟨h1, h2⟩]
  unfold LP
  split <;> simp_all



/-! ## Arrays built row by row -/

abbrev Row := Fin K → Fin Q
abbrev St := (Fin K → LS) × (Fin K → LS) × (Fin K → LS)

def colE {t : ℕ} (y : Fin t → Row) (j : Fin K) : List (Fin Q) := List.ofFn fun i => y i j

def dgE {t : ℕ} (y : Fin t → Row) (c : ℤ) : List (Fin Q) :=
  (List.finRange t).filterMap fun i : Fin t =>
    if h : 0 ≤ (i : ℤ) - c ∧ (i : ℤ) - c < K then some (y i ⟨((i : ℤ) - c).toNat, by omega⟩) else none

def adE {t : ℕ} (y : Fin t → Row) (c : ℤ) : List (Fin Q) :=
  (List.finRange t).filterMap fun i : Fin t =>
    if h : 0 ≤ c - (i : ℤ) ∧ c - (i : ℤ) < K then some (y i ⟨(c - (i : ℤ)).toNat, by omega⟩) else none

def rowOK (r : Row) : Bool := (lrun κr (List.ofFn r)).isSome

def G {t : ℕ} (y : Fin t → Row) : Prop :=
  (∀ i, rowOK (y i) = true) ∧ (∀ j, (lrun κc (colE y j)).isSome = true) ∧
    (∀ c, (lrun κd (dgE y c)).isSome = true) ∧ (∀ c, (lrun κa (adE y c)).isSome = true)

noncomputable instance {t : ℕ} : DecidablePred (@G t) := fun _ => Classical.dec _

def Sm {t : ℕ} (y : Fin t → Row) : St :=
  (fun j => (lrun κc (colE y j)).getD none,
   fun p => (lrun κd (dgE y ((t : ℤ) - 1 - (p : ℕ)))).getD none,
   fun p => (lrun κa (adE y ((t : ℤ) - 1 + (p : ℕ)))).getD none)

def optPi (f : Fin K → Option LS) : Option (Fin K → LS) :=
  if ∀ j, (f j).isSome = true then some (fun j => (f j).getD none) else none

def prevD (s : Fin K → LS) (p : Fin K) : LS := if h : (p : ℕ) = 0 then none else s ⟨(p : ℕ) - 1, by omega⟩

def prevA (s : Fin K → LS) (p : Fin K) : LS := if h : (p : ℕ) + 1 < K then s ⟨(p : ℕ) + 1, h⟩ else none

def step (s : St) (r : Row) : Option St :=
  if rowOK r = true then
    match optPi (fun j => δ κc (s.1 j) (r j)), optPi (fun p => δ κd (prevD s.2.1 p) (r p)),
      optPi (fun p => δ κa (prevA s.2.2 p) (r p)) with
    | some u, some v, some w => some (u, v, w)
    | _, _, _ => none
  else none

def init : St := (fun _ => none, fun _ => none, fun _ => none)

def RunO (o : Option St) (l : List Row) : Option St := l.foldl (fun o r => o.bind fun s => step s r) o

theorem RunO_none (l : List Row) : RunO none l = none := by
  induction l with
  | nil => rfl
  | cons r l ih => exact ih

theorem lrun_gen (κ : ℕ) (l m : List (Fin Q)) :
    lrun κ (l ++ m) = m.foldl (fun o b => o.bind fun s => δ κ s b) (lrun κ l) := by
  simp [lrun, List.foldl_append]

theorem foldl_none (κ : ℕ) (m : List (Fin Q)) :
    m.foldl (fun o b => o.bind fun s => δ κ s b) (none : Option LS) = none := by
  induction m with
  | nil => rfl
  | cons r l ih => exact ih

theorem alive_prefix (κ : ℕ) (l m : List (Fin Q)) (h : (lrun κ (l ++ m)).isSome = true) :
    (lrun κ l).isSome = true := by
  rw [lrun_gen] at h
  cases hl : lrun κ l with
  | none => rw [hl, foldl_none] at h; exact absurd h (by simp)
  | some s => rfl

theorem colE_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (j : Fin K) :
    colE (Fin.snoc y r : Fin (t + 1) → Row) j = colE y j ++ [r j] := by
  unfold colE
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem dgE_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (c : ℤ) :
    dgE (Fin.snoc y r : Fin (t + 1) → Row) c = dgE y c ++
      (if h : 0 ≤ (t : ℤ) - c ∧ (t : ℤ) - c < K then [r ⟨((t : ℤ) - c).toNat, by omega⟩] else []) := by
  unfold dgE
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  congr 1
  · apply List.filterMap_congr
    intro i _
    simp only [Function.comp, Fin.coe_castSucc, Fin.snoc_castSucc]
  · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last, Fin.snoc_last]
    split_ifs <;> rfl

theorem adE_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (c : ℤ) :
    adE (Fin.snoc y r : Fin (t + 1) → Row) c = adE y c ++
      (if h : 0 ≤ c - (t : ℤ) ∧ c - (t : ℤ) < K then [r ⟨(c - (t : ℤ)).toNat, by omega⟩] else []) := by
  unfold adE
  rw [List.finRange_succ_last, List.filterMap_append, List.filterMap_map]
  congr 1
  · apply List.filterMap_congr
    intro i _
    simp only [Function.comp, Fin.coe_castSucc, Fin.snoc_castSucc]
  · simp only [List.filterMap_cons, List.filterMap_nil, Fin.val_last, Fin.snoc_last]
    split_ifs <;> rfl

theorem dgE_ge {t : ℕ} (y : Fin t → Row) (c : ℤ) (hc : (t : ℤ) ≤ c) : dgE y c = [] := by
  unfold dgE
  rw [List.filterMap_eq_nil_iff]
  intro i _
  rw [dif_neg]
  have := i.isLt
  omega

theorem adE_ge {t : ℕ} (y : Fin t → Row) (c : ℤ) (hc : (t : ℤ) - 1 + K ≤ c) : adE y c = [] := by
  unfold adE
  rw [List.filterMap_eq_nil_iff]
  intro i _
  rw [dif_neg]
  have := i.isLt
  omega

theorem dgE_at {t : ℕ} (y : Fin t → Row) (r : Row) (p : Fin K) :
    dgE (Fin.snoc y r : Fin (t + 1) → Row) ((t : ℤ) - (p : ℕ)) = dgE y ((t : ℤ) - (p : ℕ)) ++ [r p] := by
  rw [dgE_snoc, dif_pos (by have := p.isLt; omega)]
  congr 3
  ext
  simp

theorem adE_at {t : ℕ} (y : Fin t → Row) (r : Row) (p : Fin K) :
    adE (Fin.snoc y r : Fin (t + 1) → Row) ((t : ℤ) + (p : ℕ)) = adE y ((t : ℤ) + (p : ℕ)) ++ [r p] := by
  rw [adE_snoc, dif_pos (by have := p.isLt; omega)]
  congr 3
  ext
  simp

theorem getD_of_isSome {s : Option LS} (h : s.isSome = true) : s = some (s.getD none) := by
  cases s with
  | none => simp at h
  | some v => rfl

/-- Under G y, the previous diagonal state of position p of a new bottom row. -/
theorem hD {t : ℕ} (y : Fin t → Row) (hy : G y) (p : Fin K) :
    lrun κd (dgE y ((t : ℤ) - (p : ℕ))) = some (prevD (Sm y).2.1 p) := by
  unfold prevD
  split_ifs with h0
  · rw [dgE_ge y _ (by omega)]; rfl
  · have e : (t : ℤ) - (p : ℕ) = (t : ℤ) - 1 - ((⟨(p : ℕ) - 1, by omega⟩ : Fin K) : ℕ) := by
      simp only; omega
    rw [e]
    exact getD_of_isSome (hy.2.2.1 _)

theorem hA {t : ℕ} (y : Fin t → Row) (hy : G y) (p : Fin K) :
    lrun κa (adE y ((t : ℤ) + (p : ℕ))) = some (prevA (Sm y).2.2 p) := by
  unfold prevA
  split_ifs with h0
  · have e : (t : ℤ) + (p : ℕ) = (t : ℤ) - 1 + ((⟨(p : ℕ) + 1, h0⟩ : Fin K) : ℕ) := by
      simp only; omega
    rw [e]
    exact getD_of_isSome (hy.2.2.2 _)
  · rw [adE_ge y _ (by omega)]; rfl

theorem hC {t : ℕ} (y : Fin t → Row) (hy : G y) (j : Fin K) :
    lrun κc (colE y j) = some ((Sm y).1 j) := getD_of_isSome (hy.2.1 j)

theorem G_snoc_imp {t : ℕ} (y : Fin t → Row) (r : Row) (h : G (Fin.snoc y r : Fin (t + 1) → Row)) : G y := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun i => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩
  · have := h1 i.castSucc; rwa [Fin.snoc_castSucc] at this
  · have := h2 j; rw [colE_snoc] at this; exact alive_prefix _ _ _ this
  · have := h3 c; rw [dgE_snoc] at this; exact alive_prefix _ _ _ this
  · have := h4 c; rw [adE_snoc] at this; exact alive_prefix _ _ _ this

theorem optPi_eq (f : Fin K → Option LS) :
    optPi f = if ∀ j, (f j).isSome = true then some (fun j => (f j).getD none) else none := rfl

theorem G_snoc_iff {t : ℕ} (y : Fin t → Row) (r : Row) (hy : G y) :
    G (Fin.snoc y r : Fin (t + 1) → Row) ↔ rowOK r = true ∧
      (∀ j, (δ κc ((Sm y).1 j) (r j)).isSome = true) ∧
      (∀ p, (δ κd (prevD (Sm y).2.1 p) (r p)).isSome = true) ∧
      (∀ p, (δ κa (prevA (Sm y).2.2 p) (r p)).isSome = true) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, fun j => ?_, fun p => ?_, fun p => ?_⟩
    · have := h1 (Fin.last t); rwa [Fin.snoc_last] at this
    · have := h2 j; rwa [colE_snoc, lrun_append, hC y hy] at this
    · have := h3 ((t : ℤ) - (p : ℕ)); rwa [dgE_at, lrun_append, hD y hy] at this
    · have := h4 ((t : ℤ) + (p : ℕ)); rwa [adE_at, lrun_append, hA y hy] at this
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun i => ?_, fun j => ?_, fun c => ?_, fun c => ?_⟩
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact h1
      · rw [Fin.snoc_castSucc]; exact hy.1 i
    · rw [colE_snoc, lrun_append, hC y hy]; exact h2 j
    · by_cases hc : 0 ≤ (t : ℤ) - c ∧ (t : ℤ) - c < K
      · obtain ⟨p, rfl⟩ : ∃ p : Fin K, c = (t : ℤ) - (p : ℕ) := ⟨⟨((t : ℤ) - c).toNat, by omega⟩, by simp only; omega⟩
        rw [dgE_at, lrun_append, hD y hy]; exact h3 p
      · rw [dgE_snoc, dif_neg hc, List.append_nil]; exact hy.2.2.1 c
    · by_cases hc : 0 ≤ c - (t : ℤ) ∧ c - (t : ℤ) < K
      · obtain ⟨p, rfl⟩ : ∃ p : Fin K, c = (t : ℤ) + (p : ℕ) := ⟨⟨(c - (t : ℤ)).toNat, by omega⟩, by simp only; omega⟩
        rw [adE_at, lrun_append, hA y hy]; exact h4 p
      · rw [adE_snoc, dif_neg hc, List.append_nil]; exact hy.2.2.2 c

theorem Sm_snoc {t : ℕ} (y : Fin t → Row) (r : Row) (hy : G y) :
    Sm (Fin.snoc y r : Fin (t + 1) → Row) =
      (fun j => (δ κc ((Sm y).1 j) (r j)).getD none,
       fun p => (δ κd (prevD (Sm y).2.1 p) (r p)).getD none,
       fun p => (δ κa (prevA (Sm y).2.2 p) (r p)).getD none) := by
  have e1 : ∀ p : Fin K, ((t + 1 : ℕ) : ℤ) - 1 - (p : ℕ) = (t : ℤ) - (p : ℕ) := fun p => by push_cast; ring
  have e2 : ∀ p : Fin K, ((t + 1 : ℕ) : ℤ) - 1 + (p : ℕ) = (t : ℤ) + (p : ℕ) := fun p => by push_cast; ring
  unfold Sm
  simp only [e1, e2]
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun p => ?_) (funext fun p => ?_))
  · simp only; rw [colE_snoc, lrun_append, hC y hy]; rfl
  · simp only; rw [dgE_at, lrun_append, hD y hy]; rfl
  · simp only; rw [adE_at, lrun_append, hA y hy]; rfl

theorem step_spec {t : ℕ} (y : Fin t → Row) (r : Row) (hy : G y) :
    step (Sm y) r = if G (Fin.snoc y r : Fin (t + 1) → Row) then some (Sm (Fin.snoc y r : Fin (t + 1) → Row)) else none := by
  rw [Sm_snoc y r hy]
  by_cases hg : G (Fin.snoc y r : Fin (t + 1) → Row)
  · rw [if_pos hg]
    obtain ⟨h1, h2, h3, h4⟩ := (G_snoc_iff y r hy).1 hg
    unfold step
    rw [if_pos h1, optPi_eq, optPi_eq, optPi_eq, if_pos h2, if_pos h3, if_pos h4]
  · rw [if_neg hg]
    unfold step
    split_ifs with h1
    · rw [optPi_eq, optPi_eq, optPi_eq]
      split_ifs with h2 h3 h4 <;> first | rfl | exact absurd ((G_snoc_iff y r hy).2 ⟨h1, h2, h3, h4⟩) hg
    · rfl

theorem ofFn_snoc {t : ℕ} (y : Fin t → Row) (r : Row) :
    List.ofFn (Fin.snoc y r : Fin (t + 1) → Row) = List.ofFn y ++ [r] := by
  rw [List.ofFn_succ_last]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem INV : ∀ (t : ℕ) (y : Fin t → Row), RunO (some init) (List.ofFn y) = if G y then some (Sm y) else none := by
  intro t
  induction t with
  | zero =>
    intro y
    have hg : G y := ⟨fun i => i.elim0, fun j => by simp [colE, lrun], fun c => by simp [dgE, lrun],
      fun c => by simp [adE, lrun]⟩
    rw [if_pos hg]
    have : Sm y = init := by
      unfold Sm init
      simp [colE, dgE, adE, lrun]
    rw [this]
    rfl
  | succ t ih =>
    intro y
    obtain ⟨y', r, rfl⟩ : ∃ (y' : Fin t → Row) (r : Row), y = (Fin.snoc y' r : Fin (t + 1) → Row) :=
      ⟨Fin.init y, y (Fin.last t), (Fin.snoc_init_self y).symm⟩
    rw [ofFn_snoc]
    unfold RunO
    rw [List.foldl_append]
    change ((RunO (some init) (List.ofFn y')).bind fun s => step s r) = _
    rw [ih y']
    by_cases hy : G y'
    · rw [if_pos hy, Option.bind_some, step_spec y' r hy]
    · rw [if_neg hy, if_neg (fun h => hy (G_snoc_imp y' r h))]
      rfl

/-! ## Counting continuations -/

def E (t : ℕ) (s : St) : ℕ := (univ.filter fun z : Fin t → Row => (RunO (some s) (List.ofFn z)).isSome = true).card

theorem E_zero (s : St) : E 0 s = 1 := by
  unfold E
  rw [Finset.filter_true_of_mem (fun z _ => by simp [RunO])]
  simp

theorem E_succ (t : ℕ) (s : St) :
    E (t + 1) s = ∑ r : Row, (match step s r with | none => 0 | some s' => E t s') := by
  unfold E
  rw [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => Row).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  simp only [show ∀ y : Fin t → Row, (Fin.consEquiv (fun _ => Row)) (r, y) = Fin.cons r y from fun _ => rfl,
    List.ofFn_cons]
  have hR : ∀ l : List Row, RunO (some s) (r :: l) = RunO (step s r) l := fun l => by
    simp [RunO, List.foldl_cons]
  simp only [hR]
  cases step s r with
  | none => simp [RunO_none]
  | some s' => exact (Finset.card_filter _ _).symm

theorem a_eq_E (n : ℕ) : (univ.filter fun y : Fin n → Row => G y).card = E n init := by
  unfold E
  refine congrArg Finset.card (Finset.filter_congr (fun y _ => ?_))
  rw [INV]
  split_ifs with h <;> simp [h]


theorem dg_cells {n : ℕ} (x : Fin n → Row) (P : List (Fin Q) → Prop) (h0 : P []) :
    (∀ c, P (dgE x c)) ↔ ∀ (i : Fin n) (j : Fin K), P (dgE x ((i : ℤ) - (j : ℕ))) := by
  refine ⟨fun h i j => h _, fun h c => ?_⟩
  by_cases hc : ∃ (i : Fin n) (j : Fin K), c = (i : ℤ) - (j : ℕ)
  · obtain ⟨i, j, rfl⟩ := hc; exact h i j
  · convert h0
    unfold dgE
    rw [List.filterMap_eq_nil_iff]
    intro i _
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨i, ⟨((i : ℤ) - c).toNat, by omega⟩, by simp only; omega⟩

theorem ad_cells {n : ℕ} (x : Fin n → Row) (P : List (Fin Q) → Prop) (h0 : P []) :
    (∀ c, P (adE x c)) ↔ ∀ (i : Fin n) (j : Fin K), P (adE x ((i : ℤ) + (j : ℕ))) := by
  refine ⟨fun h i j => h _, fun h c => ?_⟩
  by_cases hc : ∃ (i : Fin n) (j : Fin K), c = (i : ℤ) + (j : ℕ)
  · obtain ⟨i, j, rfl⟩ := hc; exact h i j
  · convert h0
    unfold adE
    rw [List.filterMap_eq_nil_iff]
    intro i _
    rw [dif_neg]
    rintro ⟨h1, h2⟩
    exact hc ⟨i, ⟨(c - (i : ℤ)).toNat, by omega⟩, by simp only; omega⟩

theorem LP_nil (κ : ℕ) : LP κ [] := by
  unfold LP
  split
  · exact ⟨0, by simp, by simp⟩
  · simp
  · trivial

theorem LP1 (l : List (Fin Q)) : LP 1 l ↔ Unimodal l := Iff.rfl
theorem LP2 (l : List (Fin Q)) : LP 2 l ↔ l.IsChain (· ≤ ·) := Iff.rfl
theorem LP0 (l : List (Fin Q)) : LP 0 l ↔ True := Iff.rfl

theorem good_iff {n : ℕ} (x : Fin n → Row) : good x ↔ G x := by
  unfold good G rowOK
  simp only [alive_iff, κr, κc, κd, κa]
  rw [dg_cells _ _ (LP_nil _)]
  rw [ad_cells _ _ (LP_nil _)]
  simp only [LP0, LP1, LP2, colE]
  simp only [show ∀ c, dgE x c = diag x c from fun _ => rfl]
  simp only [show ∀ c, adE x c = antidiag x c from fun _ => rfl]
  all_goals simp

theorem card_bridge (n : ℕ) : a n = (univ.filter fun y : Fin n → Row => G y).card := by
  unfold a
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => good_iff x))

/-! ## The explicit automaton, checked by the kernel -/

def lsD (v : ℕ) : LS :=
  if v = 0 then none else some (⟨(v - 1) / 2 % Q, Nat.mod_lt _ (by decide)⟩, decide ((v - 1) % 2 = 1))

def decS (code : ℕ) : St :=
  (fun j => lsD (code / (2 * Q + 1) ^ (j : ℕ) % (2 * Q + 1)),
   fun p => lsD (code / (2 * Q + 1) ^ (K + (p : ℕ)) % (2 * Q + 1)),
   fun p => lsD (code / (2 * Q + 1) ^ (2 * K + (p : ℕ)) % (2 * Q + 1)))

abbrev M : ℕ := 607
abbrev NR : ℕ := Q ^ K

/-- Codes of the reachable states, 28 bits each. -/
instance decFK : DecidableEq (Fin K → LS) := inferInstance
instance decSt : DecidableEq St := instDecidableEqProd

def RS : ℕ := 0x3b0be3b3a4cd963b0be223a4cd7da3099e745c1956a3099e245c19513af8d0e3a39c693a39c553a4cd823af8cf53a39c503a4c161439c45a3b0bdbe3a4cd193a4c0e43c7165da3099e645c19553c722923c7165ca2aa4064562375456238945c196aa2aa40145623703a39c6e3af500a3a35f653af50053a35f604cddf823af4ff13a35f4c3b0be273ec652b3e66a663b0b1f23aab72d4cf10af3b0811e3a490793b074e93a484433af8cfa4cddf7d3af4fec3a35f473a9924a9781cfa3af8c913a39bec45754a2a2aa405462141a45623743df06693a3532b3a353173df06503a35312a0cd6b547409624385624456238ea0cd6ba4385629a0cd6a14cdd34d4385610a3099fba12cc96479ff4343e4c05ac6171f99b97024f2c73e3c8472197dc99d3a9488fa2aa41aa0cd69c50986864cdd3484740949438560b3a353303a484583a4845d3a390393af43d53a3532f3a4cd9b3a4c1663b081373a490923b075023a4845c3df43723a390343eaf70e3df06683af43d03a3532a3a4c14d3a484443c28ecb3a390203af43bc3a353163aa7a393e074863a4c1483e66a673e0377d3a4843f3e0749f3c28ec63df43593a3901b3eb33fe3e539393af80c53a986003eaf6f53df064f3af43b73a353113cd1d6f3c12cca9781cff3a39bf1977dff63af4f8d3a35ee845754b643987564753a8f43987513a483db3cd1d6a3c12cc5977dff13af4f883a35ee34d3c92e3a948f83a955463a992363a986014d3d5633a9552d4d3c92d3a948f74621433456238da0d13c34389332a0cd6b944446ce4385628a0d13aa4389319a0cd6a04cdd34c44446b5438560f3a949113c716713a9490c4f1968e3c716584d4fa5b3aa7a254f2c7bb3e62d774d3c9293a948f33c12095977d3c13a352b33c7537f3c12090977d3bc3df05ec3a352ae45c196f3c716764eba0b23c1207ca12cc9b43e4c0a97dc9a23a94894aa253de977d3a84cdd2d03a3529a3e037963c251bd4f196933c753664eba0ad3c12077ac0213e995a1214ecd15d3e037193c25140aa253d9977d3a34cdd2cb3a352953aa7a3e3a9861a3a949103a98615a3099e145c19504f1a2c33c7228d4f1968d3c716573aab7473b0be403aac37c3b0b20b3aab7463aa86733aa7a3d3e539533af8d133a9924f3eb34173e539523af80de3a986193e4fc4a3a955413e4fc493a9490b3aac3633aab72e4d506903aa865a4d4fa5a3aa7a243c884a73a992313e5393a3a985fc50f7c674d3d55e3e4fc313a9552850f7c664d3c9283e4fc303a948f23c251c23a483e03cd113a3c1209497810ca3a38fbc977d3c03af43583a352b2462142e45623883cd11353c1208f439c45f3a4cd1e3a4c0e944577fb43987553b080ba3a490153b074853a483dfa0d13be474466b438932d97e06ab3a9859d97810c53df42f53a38fb7a0cd6b447ffa07474096144446c94385623977d3bb3eaf6913df05eb3af43533a352ad3c251a945c196e3c722ab3c716753ce42673c251c14ebace73cd1d563c12cb14eba0b13cd11213c1207ba12cc9a43e4c0997dd5d73a954c997dc9a13a948939781ce63a39bd897810b13a38fa3aa26013977dfdd4cddf053af4f743a35ecfaa253dd977d3a74cdd2cf3af433f3a352993c847a345d4a973c8479e457549d3c884934ecd1da3c251a4a309a0045d4a9c43f7d3799b97073c847263aa79c147b307043f7d323e62cfa3aa79bca2aa41f4ecd1df45754bb4cf047a439873dac02143995a1264ecd1623c251454cf03fd3a483c7475777f439c4413b0bda53a4cd003e074093a4c0cb50ab7b34cf04754753a76439873850ab7364cf03f83e037003a483c23c884ac3c853d83c847a245c19693e62d763c8479d3cd5a783c75fb43cd4e433c7537e3c722a63c71670a2aa4004621415456236f3e66a803ce8ba53c890e13ec65443e66a7f3ce7f703c884ab3ec283b3e037953ce42623c251bc4f1a2c83cd5a5f3c75f9b4f196923cd4e2a3c753654ebace23cd1d513c12cac4eba0ac3cd111c3c1207643fba403aab6caa3099ff45d4a9b43f7d3699b97063c847253b0bdc33aac2ff3b0b18e3aab6c93aa85f63aa79c0a3099fa4f2c7ba47b306f45d4a96a12cc95479ff4243e4c04ac6171e99b97014f2c73d3e62cf93c8472097e12e03e538d63af8c963a991d297e06aa3eb339a3e538d53af80613a9859c97dd5d23e4fbcd3a954c497dc99c3e4fbcc3a9488ea2ae12845791c4439c446995de2f3c28e4e4d4f9de3aab6b13a4cd053a4c0d0a2aa41e4ecd1de463456045754ba4cf047944577e2439873cac02142995a1254ecd1613ce41ea3c251444d506133e669ea3b0bdaa3aac2e64d4f9dd3ec64ae3e669e93b0b1753aab6b04cf10323b080a13a48ffc4cf03fc3b0746c3a483c6a30d7094f2c7c045d87a5a2ae123475779845791bfa0d13a547446524389314ac6172499bd4104f2c7433c8842f995de2a3e074223c28e49aa849bf97e06924d3c8b13a985849781ce13af8c783a39bd397810ac3df42dc3a38f9ea30e33e510ad944f2d3f547b6d794638e9e45d93daa30d708510ad934f2c7bf481683d47b6d78463826945d87a4a2aa419516a85850ab7b24ecd1d94812b344753a8e463455b45754b5a0cd69b515772b50986854cdd34747ff9ee474094844446b0438560aac6235999be045510ad174f2d3783e66a033ce8b283c89064ac6172399bd40f510ad164f2c7423ec64c73e66a023ce7ef33c8842eac0213d995a120516a7db50ab7354ecd15c3ec27be3e037183ce41e53c2513fae3fcf8aa855f497e12c750f7bea4d3d4e63e538bd3af8c7d3a991b9ae3fcf7aa849be97e069150f7be94d3c8b03eb33813e538bc3af80483a98583ade0717aa2600e977dfd850986094cddf003df05d33af4f6f3a35ecaae9f7bcade0716aa253d8977d3a251576ae50986084cdd2ca3eaf6783df05d23af433a3a352940000000

/-- Successor table: entry i * NR + c is 0 (dead) or 1 + the index of the successor, 10 bits each. -/
def TRT : ℕ := 0x351e797e5e000000000000000000000000000000001e7002510000000000000000000000000000008e1ec9765c000000000000000000000000000000001ec001eb000000006b000000025b0000000193000000025a000000000000000000000000000193000000024c0000000211000000025900000001b100000002580000000000000000000000000001b100000001b0000000000000000000000000000000351e797e5e000000000000000000000000000000001e70025100000000000000000000000000000000000001f300000000000000000000000000000000000001f30000000000000000000000000000008e1ec9765c000000000000000000000000000000001ec001eb000000000000000000000000000000001950020400000000000000000000000000000000000001940000000000000000000000000000000c86693e4e000000000000000000000000000000000660024d0000000000000000000000000000000018c001d00000000000000000000000000001ca00000001c90000000036000000024b00000000c9000000024a0000000000000000000000000000c9000000024800000000000000000000000000000000000001c60000000000000000000000000001c300000001c2000000006b000000025b0000000193000000025a000000000000000000000000000193000000024c00000000000000000000000000000000000001b300000000000000000000000000000000000001b30000000211000000025900000001b100000002580000000000000000000000000001b100000001b000000000000000000000000000000000000001fe000000000000000000000000000000000005d24100000000000000000000000000000000000002020000000000000000000000000000005c9f995e56000000000000000000000000000000001f9001f800000000000000000000000000000000000001f1000000000000000000000000000000000008be5500000000000000000000000000000000000001f0000000000000000000000000000000000008e6540000000000000000000013059001688e1ea8e56a0000000000000000000013053001668e2378da35000000000000000000000000000234000008ce3200000000000000000000000000008b000008c63000000000000000000000000000000000000001f1000000000000000000000000000000000008be5500000000000000000000000000000000000001f000000000000000000000000000023c000008ee3a0000000000000000000000000001b7000007bdee000000000000000000000000000000000008e654000000000000000000000000000000001e7001e600000000000000000000000000000078de594e52000000000000000000000000000000001e5001e4000000000000000000000000000000001e70025100000000000000000000000000000000070002500000000000000000000000000000000c86693e4e000000000000000000000000000000000660024d000000000000000000000000000193000000024c0000000036000000024b00000000c9000000024a0000000000000000000000000000cc00000002490000000000000000000000000000c900000002480000000000000000000000000000000017500185000000000000000000000000000000002230022200000000000000000000000000021700000002210000000000000000000000160001ca00162001c6000000000000000000000020900208002200021f0000000000000000020b0000000000000000024500000000000000000000000000000000000001a600000000000000000000000000000000000001a500000000000000000000000000000000000001a0000000000000000000ff0000000000000000021b00000000000000000000000000000000000001a900000000fa0000000247000000019f00000002460000000000000000000000000000fe000000015800000000000000000000000000019f000000019e00000000000000000215000000000000000002440000000000000000020b0000000000000000024500000000000000000000000000000000000001a600000000000000000000000000000000000001a50002500211000000021500059001ad001030010f0000000000000000021400000000000021300212000250021100000002100003b0020f001010020e0000000000000000020d00000000000009d0020c0000000000000000021e00000000000021d0021c000000000000000001a40000000000001a3001a20000000000000000021500000000000000000244000000018f000000024300000001910000000242000000000000000000000005900073000d7000e600000000000000000000000ee0010b0019500194000000000000000000000000000193000000019200000000000000000000000000019100000001900000000000000000000000000000000000000205000000000000000000000000000000002230022200000000000000000000000000000000000002050000000000000000000000000000000000000203000000000000000000000000000000000009023f000000000000000000000000000000000008060000000000000000000000000000000000000001fe0000000000000000000000000000000000000203000000000000000000000000000000000005d2410000000000000000000000000000000000000202000000000000000000000000000000000009023f0000000000000000000000000000000000080600000000000000000000000000000000000d70017c00000000000000000000000000000000195002040000000000000000000000000000005c9755d1730000000000000000000000000000005c9715c16f0000000000000000000000000000007de238fa3d0000000000000000000000000000007ddf67d5f40000000000000000000000000000fc00000001f2000000000000000000000000000217000000022100000000000000000000000000000000000001860000000000000000000000000000fc00000001f200000000000000000000000000023c000008ee3a0000000000000000000000000001b7000007bdee00000000000000000000000000000000223002220000000000000000000000059001af001ea0016900000000000000000000000ee000ed001e9001e80000000000000000000000059001af001ea001690000000000000000000000160001ca00162001c6000000000000000000000020900208002200021f000000000000000000000000000000000d70017c000000000000000000000000000000001ac001ed0000000000000000000000059001af001ea0016900000000000000000000000ee000ed001e9001e80000000000000000000013059001688e1ea8e56a0000000000000000000013053001668e2378da35000000000000000000000000000234000008ce3200000000000000000000000000008b000008c6300000000000000000000011160001c578d628bdc7000000000000000000001115c001c378de2785e000000000000000000000112090022e77e208b62c00000000000000000000110430004277dde775dc00000000000000000000000000000000000001730000000000000000000000000000000000000185000000000000000000000000000000000000014b0000000000000000000000000000000000000149000000000000000001bf000000000000000001be000000000000000001d9000000000000000295d8000000000000000001540000000000000000015300000000000000000000000000000000000001b300000000000000000000000000000000000001a900000000000000000000000000000000000001a600000000000000000000000000000000000001a5000000000000000001a40000000000001a3001a2000000000000000000000000000000001750022b000000000000000000000000000000001750018300000000000000000142000000000000141001400000000000000000022a00000000002893c8a6280000000000000000013d00000000000013c0013b0000000000000000000000000000fe00000001580000000000000000000000000002170000000221000000000000000000000000000000000000020200000000000000000000000000000000000001f30000000000000000000000000000fc00000001f200000000000000000000000000000000000001f100000000000000000000000000000000000001f000000000000000000000000000008e000004b12b0000000000000000000000000001b7000007bdee000000000000000000000000000000000000012e000000000000000000000000000000000000012d00000000000000000000000000000000000000fd00000000000000000000000000000000000001580000000000000000008f000000000000000705c00000000000000000000000000000000000076dda00000000000000000000000000000000000559550000000000000000000000000000fe00000002270000000000000000000000000000fe0000000130000000008800000002260000000127000008962400000000000000000000000000008e000004b12b00000000000000000000000000012a000004a528000000000000000000000000000127000004992500000000000000000000000000000000000002050000000000000000000000000000000016e001b200000000000000000000000000000000223002220000000000000000000000059001ad001ac0010e0000000000000000000000160001ab0015e001aa0000000000000000000000000000fe000000015800000000000000000000000000021700000002210000000000000000000000059001ad001ac0010e000000000000000000000000000000001750018500000000000000000000000ee0010b0019500194000000000000000000000020900208002200021f00000000000000000000000000000000000001b40000000000000000021a00000000000000000219000000000000000001a8000000000000000001a700000000000000000000000000000000000001860000000000000000000000000000000016e001b20000000000000000021e00000000000021d0021c0000000000000000013f0000000000000a60013e000000000000000001a40000000000001a3001a200000000000000000000000000000000000001a000000000000000000000000000000000000001b400000000000000000000000000007300000001100000000000000000000000000001ca00000001c9000000000000000000ff0000000000000000021b00000000000000000000000000000000000001a90000000000000000021a00000000000000000219000000000000000001a8000000000000000001a700000000fa00000000ff00000000fe00000000fd000000019900000002180000000217000000021600000000fa00000000f900000000f800000000f7000000019900000001980000000197000000019600000000000000000000000000000000175001850000000000000000000000000000000016e001b200000000000000000000000000007300000001100000000000000000000000000001af00000001ae0000000000000000000000059001ad001ac0010e0000000000000000000000160001ab0015e001aa0002500211000000021500059001ad001030010f0000000000000000021400000000000021300212000250021100000002100003b0020f001010020e0000000000000000013f0000000000000a60013e0000000000000000020d00000000000009d0020c000140018f000000020b000ee0010b001d2001d4000140018a000000020a00209002080020700206000140018f000000018e000ea0018d0018c0018b000140018a000000018900011001880000f00187000000000000000000000000000000000000020500000000000000000000000000000000000002030000000000000000000000000000000000080600000000000000000000000000000000001950020400000000ac0000000182000000017e000000018100000000000000000000000000017e000000017d000000000000000000000000000000000d70016400000000000000000000000000000000162001610000000000000000000000053000b2000e2000e1000000000000000000000015c0015b0015a001590000000000000000000000000000000000000203000000000000000000000000000000000005edff00000000000000000000000000000000000001fe000000000000000000000000000000000007f5fc000000000000000000000000000000000007edfa00000000000000000000000000000000000002020000000000000000000000000000000000080600000000000000000000000000000000000d70017c000000000000000000000000000000000005edff00000000000000000000000000000000000001fe000000000000000000000000000000350d75ed7a000000000000000000000000000000350d35e578000000000000000000000000000000000007f5fc000000000000000000000000000000000007edfa0000000000000000000000000000000017500185000000000000000000000000000000001f9001f80000000000000000000000000000005c9715c16f0000000000000000000000000000007ddf67d5f400000000000000000000000000000000000001f30000000000000000000000000000fc00000001f200000000000000000000000000000000000001f100000000000000000000000000000000000001f000000000000000000000000000008e000004b12b0000000000000000000000000001b7000007bdee000000000000000000000000000000001ac001ed000000000000000000000000000000001ec001eb0000000000000000000000059001af001ea0016900000000000000000000000ee000ed001e9001e8000000000000000000000005900073000d7000e6000000000000000000000000000000001e7001e60000000000000000000000160001ca00162001c6000000000000000000000000000000001e5001e4000000000000000000001305300052350d3348d1000000000000000000001304b0004a340cf338cd000000000000000000001115c001c378de2785e000000000000000000000110430004277dde775dc00000000000000000000000000000000000001b4000000000000000001a8000000000000000001a700000000000000000000000000000000000001c8000000000000000000000000000000000000018400000000000000000000000000000000000001d30000000000000000000000000000000000000157000000000000000001bd0000000000000006f1bb000000000000000001d7000000000000000759d5000000000000000001520000000000000005455000000000000000000000000000000000000000dc00000000000000000000000000000000000000db0000000000000000000000000000000016e0016d0000000000000000000000000000000016c0016b0000000000000000000000000000000000000158000000000000000000000000000000000000014900000000000000000000000000000000000001570000000000000000000000000000000000076dda0000000000000000000000000000000000055955000000000000000001d9000000000000000295d80000000000000000015400000000000000000153000000000000000001d7000000000000000759d5000000000000000001520000000000000005455000000000000000000000000000000000000001d400000000000000000000000000000000000000e6000000000000000000000000000000000000019400000000000000000000000000000000000001d30000000000000000000000000000000000000157000000000000000000000000000000001d2001d100000000000000000000000000000000039000bf0000000000000000000000000000000018c001d00000000000000000004d00000000000000053d4e00000000000000000000000000000000000380df00000000000000000000000000000000000378dd0000000000000000000000000000000000073dce000000000000000000000000000000000005354c0000000000000000013a00000000004e5384dd36000000000000000000a70000000000288a6294a4000000000000000000a30000000000288a12809f000000000000000001cd00000000004d1a3731cb0000000000000000013500000000004d1334c9310000000000000000000000000001ca00000001c9000000000000000000000000000000000000012d0000000000000000000000000000000000000185000000000000000000000000000000000000018400000000000000000000000000000000000001c8000000000000000000000000000000000000018400000000000000000000000000000000000000e600000000000000000000000000000000000001c700000000000000000000000000000000000001c600000000000000000000000000005200000000e40000000000000000000000000001c500000001c40000000000000000000000000001c300000001c20000000000000000008f000000000000000705c00000000000000000000000000000000000055955000000000000000001bf000000000000000001be0000000000000000015400000000000000000153000000000000000001bd0000000000000006f1bb0000000000000000015200000000000000054550000000000000000000000000000000000000009600000000000000000000000000000000000000900000000000000000000000000000fc00000000fb0000000000000000000000000000f600000000f50000000000000000009800000000000000000097000000000000000001ba000000000000000001b900000000000000000095000000000000000000940000000000000000011e00000000000000007d1d0000000000000000011c0000000000000000011b0000000088000000008f000000008e000002348c000000011500000001b800000001b7000006d9b50000000088000000008700000000860000021484000000011a000000011900000001180000045d16000000011500000001140000000113000004491100000000000000000000000000000000000001b400000000000000000000000000000000000001b30000000000000000000000000000000016e001b20000000000000000000000000001b100000001b00000000000000000000000000001af00000001ae0000000000000000000000059001ad001ac0010e0000000000000000000000160001ab0015e001aa00000000000000000109000000000000000001a100000000000000000000000000000000000001a000000000000000000000000000000000000001a90000000000000000019d0000000000000000019c0000000000000000019b0000000000000000019a000000000000000001a8000000000000000001a700000000000000000000000000000000000001a600000000000000000000000000000000000001a50000000000000000013f0000000000000a60013e000000000000000001a40000000000001a3001a200000000000000000109000000000000000001a1000000000000000000000000000073000000011000000000000000000000000000000000000001a00000000000000000000000000000fe000000015800000000000000000000000000019f000000019e000000006b0000000109000000007300000001080000000000000000019d0000000000000000019c000000006b0000000106000000006900000001050000000000000000019b0000000000000000019a00000000fa00000000f900000000f800000000f70000000199000000019800000001970000000196000000000000000000000000000073000000010c00000000000000000000000000010b000000010a0000000000000000000000000000001f8f03c8f1000000000000000000000000000000000f0000ef000000000000000000000003b00093000820009200000000000000000000000ea000e9000e8000e7000000000000000000000005900073000d7000e600000000000000000000000ee0010b001950019400000000000000000000000000019300000001920000000000000000000000000001910000000190000250006b000000006a0003b000690003900068000140018f000000018e000ea0018d0018c0018b0002500064000000006300022000620002000061000140018a000000018900011001880000f0018700000000000000000000000000000000000001860000000000000000000000000000000000000185000000000000000000000000000000000000018400000000000000000000000000000000000000db0000000000000000000000000000005c9715c16f0000000000000000000000000000000016c0016b000000000000000000000000000000000000017a000000000000000000000000000000000000017c0000000000000000000000000000000000000177000000000000000000000000000000000000017600000000000000000000000000000000175001830000000000000000000000000000000016c0016b00000000ac0000000182000000017e0000000181000000000000000000000000000180000000017f00000000000000000000000000017e000000017d000000000000000000000000000000000d70017c000000000000000000000000000000000000017a000000000000000000000000000000000000017c000000000000000000000000000000350d75ed7a000000000000000000000000000000350d35e578000000000000000000000000000000000000017700000000000000000000000000000000000001760000000000000000000000000000005c9755d1730000000000000000000000000000005c9715c16f0000000000000000000000000000000016e0016d0000000000000000000000000000000016c0016b00000000000000000000000000000000000000e6000000000000000000000000000000000000016a000000000000000000000000000000000000016900000000000000000000000000005200000000e400000000000000000000000000016800000001670000000000000000000000000001660000000165000000000000000000000000000000000d700164000000000000000000000000000000001620016300000000000000000000000000000000162001610000000000000000000000053000b2000e2000e100000000000000000000001600015f0015e0015d000000000000000000000015c0015b0015a0015900000000000000000000000000000000000001580000000000000000000000000000000000000157000000000000000000be0000000000000000012f000000000000000000000000000000000000012d00000000000000000000000000000000000559550000000000000000012400000000000000000123000000000000000001200000000000000000011f000000000000000000000000000000000002e54a00000000000000000000000000000000000001490000000000000000000000000000000000051945000000000000000000000000000000000005114300000000000000000154000000000000000001530000000000000000015200000000000000054550000000000000000000b3000000000000000000e30000000000000000000000053000b2000e2000e100000000000000000000000000000000000378dd00000000000000000000000000000000000000db0000000000000000004d00000000000000053d4e00000000000000000000000000000000000378dd000000000000000000000000000000000005354c0001d000ac00000000b300053000b2000b1000b0000000000000000000af0000000000000ae000ad0001d000ac00000000ab00034000aa000a9000a8000000000000000000a30000000000288a12809f0000000000000000009b00000000000009a00099000000000000000000000000000000000000014b00000000000000000000000000000000039000bf000000000000000000000000000000000002e54a000000000000000000000000000000000000014900000000000000000000000000000000000521470000000000000000000000000000000c8392e4b80000000000000000000000000000000c8312dcb60000000000000000000000000000000000051945000000000000000000000000000000000005114300000000000000000142000000000000141001400000000000000000013f0000000000000a60013e0000000000000000013d00000000000013c0013b0000000000000000013a00000000004e5384dd36000000000000000000a30000000000288a12809f0000000000000000013500000000004d1334c931000000000000000000000000000000000000010800000000000000000000000000000000000001100000000000000000000000000000fe00000001300000000000000000000000000000000000000107000000000000000000000000000000000000010400000000fa00000000f900000000f800000000f70000000000000000000000000000f600000000f500000000000000000000000000000000000000900000000000000000000000000000f600000000f5000000000000000000be0000000000000000012f00000000000000000000000000005200000000e4000000000000000000000000000000000000012e000000000000000000000000000000000000012d00000000000000000000000000008e000004b12b00000000000000000000000000012a000004a5280000000000000000000000000001270000049925000000003600000000be000000005200000000bd0000000000000000012400000000000000000123000000003600000000bb000000003300000000ba0000000000000000012200000000000000000121000000000000000001200000000000000000011f0000000000000000009500000000000000000094000000000000000000000003b000930008200092000000000000000000000000000000000002049100000000000000000000000000000000000000900000000088000000008700000000860000021484000000000000000000000b03b000831f88220480000000000000000000000b0340007f1f87d1f07b00000000000000000000000000007a000001e478000000000000000000000000000077000001d87500000000000000000095000000000000000000940000000000000000011e00000000000000007d1d0000000000000000011c0000000000000000011b0000000088000000008700000000860000021484000000011a000000011900000001180000045d160000000115000000011400000001130000044911000000000000000000000000000000000000010800000000000000000000000000007300000001100000000000000000000000000000000000000110000000000000000000000000000000000000010f00000000000000000000000000000000000000e6000000000000000000000000000000000000010e00000000000000000000000000010b000000010d000000000000000000000000000073000000010c00000000000000000000000000010b000000010a000000006b0000000109000000007300000001080000000000000000000000000000000000000107000000006b0000000106000000006900000001050000000000000000000000000000000000000104000000000000000000000000000000001030010200000000000000000000000000000000039000bf000000000000000000000000000000001010010000000000fa00000000ff00000000fe00000000fd0000000000000000000000000000fc00000000fb00000000fa00000000f900000000f800000000f70000000000000000000000000000f600000000f5000000000000000000000000000000000f4000f30000000000000000000000000000001f8f03c8f1000000000000000000000000000000000f0000ef00000000000000000000000ee000ed000ec000eb000000000000000000000003b00093000820009200000000000000000000000ea000e9000e8000e70000000000000000000000000000000000000072000000000000000000000005900073000d7000e600000000000000000000000000000000000000e600000000000000000000000000000000000000e600000000000000000000000000000000000000d500000000000000000000000000000000000000e600000000000000000000000000000000000000bd000000000000000000001305300052350d3348d100000000000000000000000000005200000000e400000000000000000000000000000000000358d500000000000000000000000000000000000348d100000000000000000000000000000000000000e500000000000000000000000000000000000000e4000000000000000000b3000000000000000000e3000000000000000000001305900058350d7358d5000000000000000000001305300052350d3348d10000000000000000000000053000b2000e2000e100000000000000000000000000000000000380df00000000000000000000000000000000000378dd00000000000000000000000000000000000000dc00000000000000000000000000000000000000db000000002e00000000da00000000c300000364d8000000000000000000001305900058350d7358d5000000000000000000001305300052350d3348d1000000000000000000001304b0004a340cf338cd0000000000000000000000000000cc0000032cca0000000000000000000000000000c900000320c70000000000000000000000000000c600000314c40000000000000000000000000000c300000308c1000000000000000000740000000000000000007200000000000000000000000000000000000000c0000250006b000000006a0003b0006900039000680000000000000000006a0000000000000000006800000000000000000000000000000000039000bf00000000000000000000000000000000000000b800000000000000000000000000000000000000bf000000003600000000be000000005200000000bd00000000000000000000000000000000000000bc0301d0003600000000350b034000330c8310c02f000000003600000000bb000000003300000000ba0000000000000000000000000000000c8392e4b80000000000000000000000000000000c8312dcb600000000000000000000000000000000000000b500000000000000000000000000000000000000b40001d000ac00000000b300053000b2000b1000b0000000000000000000af0000000000000ae000ad030250003d000000003c0b03b0003a0c8390e0370301d0003600000000350b034000330c8310c02f0001d000ac00000000ab00034000aa000a9000a8000000000000000000a70000000000288a6294a4000000000000000000a30000000000288a12809f0000000000000000009e00000000000009d0009c0000000000000000009b00000000000009a00099000250006b00000000740005900073000570007200000000000000000098000000000000000000970000000000000000000000000000000000000096000250006b000000006a0003b0006900039000680000000000000000009500000000000000000094000000000000000000000003b000930008200092000000000000000000000000000000000002049100000000000000000000000000000000000000900301d00036000000005413053000521445013c4e0000000088000000008f000000008e000002348c00000000000000000000000000008b00000228890301d0003600000000350b034000330c8310c02f0000000088000000008700000000860000021484000000000000000000000b03b000831f88220480000000000000000000000b0340007f1f87d1f07b00000000000000000000000000007a000001e478000000000000000000000000000077000001d875000250006b000000007400059000730005700072000000000000000000710000000000000700006f0000000000000000006e00000000000006d0006c000250006b000000006a0003b000690003900068000000000000000000670000000000000660006500025000640000000063000220006200020000610000000000000000006000000000000605c17c5e0000000000000000005d00000000000005c0005b030250003d000000005a130590005814457158550301d00036000000005413053000521445013c4e0300b0002e000000004d1304b0004a1244811c460300b0000a00000000451104300042104400fc3e030250003d000000003c0b03b0003a0c8390e0370301d0003600000000350b034000330c8310c02f0300b0002e000000002d0b02b0002a0a42809c260302500024000000002302022000210602007c1e0301d0001c000000001b0201a0001906017058150301400013000000001202011000100140f0380d0300b0000a000000000902007000060140400c020300b0000a000000000902007000060140400c02

def dec (i : ℕ) : St := decS (RS / 2 ^ (28 * i) % 2 ^ 28)
def tr (i c : ℕ) : ℕ := TRT / 2 ^ (10 * (i * NR + c)) % 2 ^ 10
def rowOf (c : ℕ) : Row := fun j => ⟨c / Q ^ (j : ℕ) % Q, Nat.mod_lt _ (by decide)⟩

theorem chk0 : ∀ i < 200, ∀ c < NR, step (dec (0 + i)) (rowOf c) = (if tr (0 + i) c = 0 then none else some (dec (tr (0 + i) c - 1))) ∧
    tr (0 + i) c ≤ M := by
  decide +kernel

theorem chk1 : ∀ i < 200, ∀ c < NR, step (dec (200 + i)) (rowOf c) = (if tr (200 + i) c = 0 then none else some (dec (tr (200 + i) c - 1))) ∧
    tr (200 + i) c ≤ M := by
  decide +kernel

theorem chk2 : ∀ i < 200, ∀ c < NR, step (dec (400 + i)) (rowOf c) = (if tr (400 + i) c = 0 then none else some (dec (tr (400 + i) c - 1))) ∧
    tr (400 + i) c ≤ M := by
  decide +kernel

theorem chk3 : ∀ i < 7, ∀ c < NR, step (dec (600 + i)) (rowOf c) = (if tr (600 + i) c = 0 then none else some (dec (tr (600 + i) c - 1))) ∧
    tr (600 + i) c ≤ M := by
  decide +kernel

theorem chk : ∀ i < M, ∀ c < NR, step (dec i) (rowOf c) = (if tr i c = 0 then none else some (dec (tr i c - 1))) ∧
    tr i c ≤ M := by
  intro i hi
  have hi' : i < 607 := hi
  by_cases h0 : i < 200
  · have := chk0 (i - 0) (by omega); rwa [show 0 + (i - 0) = i by omega] at this
  by_cases h1 : i < 400
  · have := chk1 (i - 200) (by omega); rwa [show 200 + (i - 200) = i by omega] at this
  by_cases h2 : i < 600
  · have := chk2 (i - 400) (by omega); rwa [show 400 + (i - 400) = i by omega] at this
  have := chk3 (i - 600) (by omega); rwa [show 600 + (i - 600) = i by omega] at this

theorem dec0 : dec 0 = init := by decide +kernel

def sumN : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, g => sumN n g + g n

theorem sumN_eq (n : ℕ) (g : ℕ → ℕ) : sumN n g = ∑ c ∈ Finset.range n, g c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumN, ih, Finset.sum_range_succ]

def nxt (f : ℕ → ℕ) (i : ℕ) : ℕ := sumN NR fun c => if tr i c = 0 then 0 else f (tr i c - 1)

def E' : ℕ → ℕ → ℕ
  | 0, _ => 1
  | t + 1, i => nxt (E' t) i

theorem sum_row (g : Row → ℕ) : ∑ r : Row, g r = ∑ c ∈ Finset.range NR, g (rowOf c) := by
  rw [← Fin.sum_univ_eq_sum_range (fun c => g (rowOf c)) NR]
  rw [← (finFunctionFinEquiv (m := Q) (n := K)).symm.sum_comp g]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  congr 1
  all_goals funext j
  all_goals ext
  all_goals simp [rowOf, finFunctionFinEquiv_symm_apply_val]

theorem E_E' : ∀ t, ∀ i < M, E t (dec i) = E' t i := by
  intro t
  induction t with
  | zero => intro i _; rw [E_zero]; rfl
  | succ t ih =>
    intro i hi
    rw [E_succ, sum_row]
    show _ = sumN NR _
    rw [sumN_eq]
    refine Finset.sum_congr rfl (fun c hc => ?_)
    obtain ⟨h1, h2⟩ := chk i hi c (Finset.mem_range.1 hc)
    rw [h1]
    split_ifs with h0
    · rfl
    · exact ih _ (by omega)

theorem nxt_congr (f g : ℕ → ℕ) (h : ∀ j < M, f j = g j) : ∀ i < M, nxt f i = nxt g i := by
  intro i hi
  unfold nxt
  rw [sumN_eq, sumN_eq]
  refine Finset.sum_congr rfl (fun c hc => ?_)
  have := (chk i hi c (Finset.mem_range.1 hc)).2
  split_ifs with h0
  · rfl
  · exact h _ (by omega)

/-! ## Count tables -/


def TT : List ℕ := [0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x424242424211422142224212421142121421212773312133224222422422222442111214222211737333244422121122112122224444221233244444224477337777111123211113223532211211331111322225333122442242441221233311222122444422224473733777711224222441212212221442222441211332244424277771211113331122111223233111112223222255555211111111222322233112222232555551122244211222113322122424244224244442277771111421111224222114411442211122222244411212222122232421322737531221244223335551121142122211333424222421577332325551211112224141222424224244414111117222112774221157773333217221141b4441173bb7553372172421b53b5773373373753bbbbbbbbbbbb, 0x30211103021110302020444404043020608302020c3020204444010604604020c1033494209020c104120c211101010c0810602080c20418401810404181180c203060411a0894484120c889181040108040830804083020c203082460c20102010810484184060c200c20c2069284126929e62040810208202040408212102031c1818402082010410481020408404082041c10186021020c200c20c063080106100840810481020c203020c2091830803080c20c20682250824d1e4ac40810810888082089c020c0830804203060448c0610184184010402082090820610121060834792b1021008202083871208104100408204082020e2408104041020618202041020b143899908040820208081040c10608081020e241020820104041020a26385990208208083080302041840804104120c181061048318106100820888227048c0820d253cc4081040860802040820820884100c0811230082123020802041030418206104461c020818104143030214302120c8820410104441d78e1e04183021048c0a181840c2c71902042010430402100c181021018612146040c08883043912f0e3c1040838599020c0810208304102408c04081861210608084440c2270089020408102681820404083286888204081132868f030c18602026810302044827e3048c040d10762fd78a1c247940408d02220c1311425f8e44bc38f280c31a0c7898c4cc5bc762fe6b79b1fcf9, 0x1c01c3f0701c01c3f0701c01c040103f070070101c0240d01c1c024040341c01c040103f07001010010700700405010051247e0181100405010060440501c3f0700700c1c02407070030240401c07070310140101001010010700401c0501401010490187e04406044050fc10070070700101c010040401c01004040040401c0401c100701c0c40701c0101c0604407070310701c0c40401c1c0c4491f806044491f8603680100401008020140301001004040440701c040780b010070040401c01010060440100801004050080301c07078060100b0040701c1c0c40401c1c0101c0c401010070040701806044010040401c040040401c100701c0c40401c0401c1c0c4490187e01811124601f8da0040101c071302d01c1c0fc8e004040040401c0101c04010010401c01007010070703101007004040181101c1c07031040070701c124601f8da0040700404004040200805c040200707001008040080301403020170080101001010030140d01c0200c0803010044240944f01c020040400404004020100500c0d0140300803020170100801c1c0080800c0703011094240404f0040401c1c01c1c0c404004010100701c010100604404010010100704004070070703101c1c1302d0fc8e0401c01c1c1247e180da00401010080701c004010040401c1c1300c0b404004010401c004040401c01c1c004020100500c0d01c140703f0848e004040100200c0604004008060400305c050fc030200700c0c2140a394240c801014040080404020018100100602c100904f0040101c010101c070080700401401008060100b0400608004040030fc0502024214e50283200c07030240404f00404004020040405007070100041c010030140d040070701c0304c0b4210fc8e004100040100401004490140200c01008050b0490fc0200c04020500b0491800402c120e4020044900c0500402040023e02004020008092140a260f8394110900d0c82c00804124030fc05020980440d3e024214e5028320b0040484902c60140391809830d08260f853cc353d08b5ad6, 0x3700b0c004d03700b0c004d03700b0070070c004d00b00703a01201700b03a01200701703700b0070070c004d00100500103700b0010090070090ab15900a01d00100900700a01d00900b0c004d00b00503a01200b03a00501200500b00b03707900900100700100500103700500b0090090010070ab00a15901d00a01d0090c001903700b04d00100b00100100500b00100100500100500b00500b01903703707900b00b00100b00a01d00b03707903703707900500b0370790ab15900a01d0ab1591032d600100100100400200700500700100100701d00b00b00703d01500500b00100700b00100700a01d00100400100100700200500b00b03d00a00701500100b00b03707900500b03700503707900100500b00100b00a00a01d00100100500b00500100500b01903703707900500b00500b0370790ab00a15900a01d0ab1031592d600100100b00b13d0cd00b04d0c020100100500100500b00100b00500500101903700500b00500b03707900700b00100700a01d00b04d03707901900b03704d0ab1031592d600100b00100700100700a00a02700701c00b04d00100400700200500700500a02700400100700100700500901701100200500e02302001c04a0440b900b00400100700100700100400700900501700700500200500a02700701c00b04d00200e00501102301c04404a0200b900100700b04d00b03707900500100100500b00b00100700a01d00500500100500b01900503700b03707900b04d13d0cd0c020101903700b04d0ab1591032d600100100701c03704d00100100100700b04d13d0230cd00500100101903700100701903700b04d00100400700900501700b03804d0c004f20100100700600400500801f00600400801f00502700d0c000501c0110050231b501635a04a08300100900600400501b04600801f00700a01502004a0b900100100b00100703704d01c04d00600900100400a00701501b00804600501f0050c000d01c04a1b535a01608300501102304a0200b900100500100400100703800b04d01900103700700500901701900b03704d02313d0cd04f0c02010010190010010010010020ab00900200500100400d0530ab0c000200500701c1490530ab1030070150370ee0020010ab00500900200401b0032f504601b0460030171b501618b2f535a01c04a0150830530020070ab0050c000d01c18b01c0152f504a1b535a0160830530070370ab0151031490ee0d118b24733a18b2f547024747033ab92b92, 0x6000401ef02c006000401ef02c0060004000b002c1ef02c0010002c07000800270040070008000b009c060004000b002c1ef02c0001001800101800100004010002c010057c33300440310004010002c01100c401000401ef02c00100020070008001001c00080080006004001001801000040001002c0010018001018000600400100040001002c15f004433300c401100c401007bc024018001002c00010040001000400600400010004006000400600400060040024018006004000100040001004001100c40100180100018006004000060040060040015f0ccc01100c415f0ccc2661f780010004001001c002002c008002c001000400b00c4010004000c01d40250018010000400b0040001002c01100c4001001c001000400b0008008004001001d4011003002500040100040060040000600400600018060040000100180100004010004401100c400100040060040006000400600400240180060040000600400060040060040015f00443330044031057c2660ccc7de0004001004001011fc2c100400b007bc5dd000400600040060040001004000600180010090060001801000180100180100002c010000400b004403100400b00180100009001001800b0057c2660ccc7de0004010000400b000400b003800e00ec00b013401002c0001001c00b0008008002c008003803b001c001002c001002c008004002700c00020020016016004900bc08d01fc1830040007000400b000400b0004007002c0100020027002c0080008008003803b002c04d00400b000080160020030016002f01fc08d0124183000400b00400b000400600400006000400100180100040001002c01100c40060018001001801000900060180010018010000400b011fc2c107bc5dd009006000400b0057c33309987de0004001002c04d01800b00004001000400b00400b011fc0580b0400600040010090060000400b009006000400b00004007002c0100020027004008402c01ef02a05dd000400b0028007002000c00c400a001c00c00c400800ec02907bc00801340300020058136403929c808d048c001004000a001c00700b8088003003100300110094049023418300040010040001002c06002c004d02c000a0040001001c011003002500b800c022000700c400807bc029013408d1364a7200e41230020030016008d012418300040060004007000400b021001002c00240004060002c0080040027009001001800b0016047f0b040a807bc5dd000402400040010004001001015f00400020020001001c029023415f07bc002002000b01344a2023415f099800c00940900c40002000415f0020010001000700b80051eec08800b8088001402713640390e307bb29c802f0234026048c08d000800b057c00807bc029013438c00bc0261eec08d1364a7200e4123023400c024015f00942661288310066438c181892e0e307bb33fc60633fc92e9942650, 0x26800b045e02c0026800b045e02c0026800b0010002011780b000160020033801b8042002c033801b80100084026800b0010002011780b00001000e000404d00160002006c008001b05181b4400e00530002006c008001c00a6006c00b045e02c0005800600ce006e0058067000c006e001c00b00160134079000d80010020000400380010134001c00b001b00360004008028c00381b44029801c00a6006c22f0031013400580b00001002c00040008007002c000400080070002001c00b0007002c00c404d009a03c8005800b0001002c007002980160134079004d009a03c8001c00b009a03c80a30368801c00a60a30368851f26500004000800100160008009000c00200004000801000a6005800b001301ac00fc00380160002004000b00010020007002980010016000400080120004003000b001601ac0070009803f0002005800b009a03c8001c00b009a000e02680f20001000e005800080160038007002980010002001c00b00070002001c00b0031013402680f20007002c001c00b009a03c80a3000e06d10038014c146051f0da24ca00008001002c005870407cc002c058022f0ed60002001c0008007002c000400b0007000e0004018809a000e005800380160134079000800160002004000e0053002c058004d01e40062005804d01600518147c36893280002005800080100002004000a801500ae0040058001602c00004005801000040030009000c002a015c005800100200004008000c0036010804080020018008006000a800a003e80730307002c002c000801000020040000800b0020006c006004200240030001000c002a015c00800b0002c0580001002000180204060005001cc03e805403070002004000b0160002c02680f20007000200040038016002c0004008001c00a6001c0038001000e005801880070134005804d01e4002c058070407cc08bc3b58018809a002c058014606d10a3e4ca00008001002002c004d0160000200040008010002c058070400c00f98001c00080010062026800080100062026800b01600002002c008001b0018010800b011002c011780a20ed600020040008800b0018004c02480110016004c024800c00ae01d822f000c0160020400600c018620240e3d80fa04b2000400d80110016002802780f300260124009801c007e02a007d03070002000400b0001002002680b000b002c0004400d800100160070009803f009e004c079800a0092003022f0076016003e86189c7b012009640060081018003e805403070002001c000800b00020040088001602c000c4000809a0020003000d80420062005804d0160018038203e6014408bc3b580008031000200040008001000e0a3000d800200180004005807601bc0a3022f0002001800400580e6001bc0a3028f8013007e051043a000200020a30006001b000e002c0278008241203cc02780f3001000ec61880900eca4824e3d805001f4010812c80de00040040146000c08bc01d8058076500a0010890480fa186271ec048025901bc004c0a2028c007e147c730087405c01d9473217f00eca48250fa8e6443ea5fc37916f22, 0x3a0003a08e4013f003a0003a08e4013f003a0003a0016000b0239004fc001d000b005bc00ba006f000e805bc00ba00160037803a0003a0016000b0239004fc000100040000401d0001d0000800ac002c002b0230835480058008b0000800ac002c002c0045800ac003a08e4013f000740022016f002e8007402de0011002e80020003a001d007400d2400560001000b0000400100001007400020003a002b001580004002c04610016035480116002c0045800ac11c8004000740007404fc0001000e8000400020008000e8000400020008000080020003a0008000e8010001d000e801a480074003a0001000e800b00116001d007400d2401d000e801a480020003a00e801a4811841aa4002c0045811841aa40a0915168000400020001000800008003a0011000b0000400020016004580074003a001c00bd801a40010001d000080058003a0001000b000b0011600010008000040002001d000100044003a001d00bd800b000380069000080074003a00e801a480020003a00e80004003a0069200010004000740002001d0016000b001160001000080020003a0008000080020003a00400074003a006920008000e80020003a00e801a48118400580d5200160022c08c20a0906a90a8b400020001000e800744cc61334000e809f811c821a400008002000020008000e80004003a0008000400004008000e80004000740010001d007400d24002c001d0000800580058008b000e809f801d0034900200007401d0027e0230828241aa42a2d000080074000200160000800580040002000408005802c0001d013f0000400200016000100044003a001100100020400200001000b00004002c00110015801bc026c00020008800b002ec016f0043806a0032805df000e800400002001600008005800020010000b000ac0022006f000e8004400040011001000204002c0160000e809f80004002c0008804d802ec008700ca006a002de05df000080058003a027e000e803a0069200080000800040010001d000e80004002c002c004580020001000010004000740080000800740007401d00349000e809f84cc61334047208690008000e8000e809f808c20d5205048a8b400020001000b0058001d0027e00008000400020016000e809f84cc60176099a00020000200010020003a0000200160020003a0003a027e000080040002c002b0008801bc003a01fa013f02390048221a40000800580038001000088007800d8001c00080007800d8001100408049811c8001100b0004d8002201760dd9005348bfa01a80254800040056001c000800038010c019e000f001b00038002c0034805bc035005df000080004003a0001000b003a004fc0160013f00070005600010008000b000380069004300078033c000e00360004411c8012600b0006a0376445fd00a6812a40022013600bb006a002de05df0000800200002001000008005803f4001d013f00100000200e8000b000440056006f00200007401d0027e00bb0998c266802410472086900002004000008000400020001000581184005600020008800040020012600a50118411c8000200088005802c0272300a5011841412001c003480a1828f000020000811840022002b000580040010c000c134100678010c019e00060015c3764014d071d09a088bfa008700d4001b80952014a00010005808c2001104720049802c00e3a0043801b84d0401a80dd9117f4029a04a900a500070050c04610034828244e461478026b038e83f04399c071d09a08a1a81f82286a0e67246cf2367, 0x14d0009410ab010c4014d0009410ab010c4014d00094001d0007410ab010c4002500074027d0026800b700094027d00268001d002dc014d00094001d0007410ab010c4000100024000100534002500004004100074004101c5418410010800e30000400410007400420038c00410009410ab010c400250005c027d002680025009f400170026800090009400250053405590010400010007400010002400010053400090009400410010400010007407150010818410038c00420038c0041042ac0051005340025010c4000100094000100004000900094000100004000900004000900094000900094005100534014d0156400250009400010009400420038c002500534055900534014d01564000900094014d0156407150610400420038c0715061041252156740001000040001000580002000b4001700074000100004001d0038c002500094002700a3800ab00024002500004001d0009400010007400420038c000100058000100004002d00008001700094002500a3800420009c00ab00004002500094014d01564000900094014d00024014d0156400010002400250000400250010800420038c000100004000900094000900004000900094005100534014d01564000900094000900094014d0156407150010818410010800e301c54125206104559d000040001000940025178b42a88000940431042ac45e900004000900004000900094000100094000900024000100144014d00024002500024002500534055900074002500004001d0010800e300094043100534055900144002500534043101c54125206104559d00004002500004001d00004001d000c0003000304001d009f80025010c4000100058001d000080017000b40017000c000c10005800010007400010007400170010400b700a7000020005c003a00a6c02eb0037802bc00acc0b1100094001600004001d00004001d0000400160007400410005c00b7000b40017000080017000c000c100074027e00094043100008003a0005c029c00a6c00de00acc02bc00bac0b1100004001d00094043100094014d0156400090000400010002400250009400010007400420038c0009000240001000240025001440009005340025005340559000940431178b42a88042ac45e900144014d00094043101c54184104948559d00004000100074027e00534043100004000100004001d000940431178b4029b0aa20000900004000100144014d00004001d00144014d0009404310000400160007400410005c00b7000940366010c410ab00f0c45e900004001d000b000160005c002e00284002c00058002e002840017003040286042ac0017009f8029c0005c029b0e72002bd2782402bc023d8000100104002c0005800130037402ae000b800a10009c0042002ac02eb00af00b1100004000100094000100074014d010c4027e010c4002c0010400010005800420009c00ab00374002e00ab80013002840017042ac0286009f802bc0e7209e0900af408f60005c029c00a6c02bc00bac0b1100004000900004001600004001d00d980025010c4005100004014d0007400170010400b700144002500534043100a6c5e2d0aa2003c3042ac45e90000400510000400010000400010004007150010400020005c0001000580286007540715042ac00020005c001d009f85fa3007540715049480027002ac04950b32400020000407150005c00410004000160037400111320c02ae0037402ae0004400810e72002bd0666c4c832782400de00af000b1023d801d500008001d01c540017042ac0286009f8199b0037800b11320c02bc0e7209e0900af408f6007540027012540715002ac125217e8c2cc901ecc199b1000080ec0666c4c832c83840002c83880ecafc5ebf17, 0x730001701d3e00d4c00730001701d3e00d4c007300017000250004a074f803530002e0004a010d4007c001250005c010d4007c000250024a007300017000250004a074f8035300001000140000400e60002e000020017800128005e015ce0a69c002f80167000020017800128005f002ce00178001701d3e00d4c000b8000f00435001f0000b8021a8001e001f00002800170002e0039802110002f000010004a00004000500001003980002800170005e000bc00004001280ae7000be0a69c00b38005f002ce001780e9f0006400398000b80353000010005c0000400008000a0005c0000400008000a000020002800170000a0005c0019000e6001cc01088000b80017000010005c0017c00b38002e003980211000e6001cc01088000280017001cc0108802b9c14d38005f002ce02b9c14d381f8914502000040000800010003a0000800218001e0004a00004000080025002ce000b8001700034008980043c00050002e00002000940017000010004a0017c00b3800010003a00004000080043000040007800170002e008980017c001a0010f00002000b80017001cc01088000280017001cc000140073004220000100014000b800008002e000be0017c00b380001000020002800170000a0000200028001700064003980073004220000a0005c000280017001cc0108802b9c002f829a7000be0059c057381f890534e28a040000800010005c000b86994056940005c01a980e9f08745000020002800008000a0005c0000400170000a00014000040032001cc00014000b800050002e003980211000128002e0000200094002f801670005c01a9800e600844000c8000b800e6006a6015ce07e2414d38a28100002000b80000800250000200094002300046002420009402188002e00d4c00004000e80025000040007800218001e0008c00484000e800010004a0000400128001e000bc004940290800020003c00128022b0058a002c2011b40240014490005c00074000080025000020009400008001d0004a00178000f00125000860007800010001e0008c004840012804310005c01a9800010004a0003c01484022b0016100900011b402c50144900002000940017006a60005c0073004220000a000020000400050002e0005c0000400128005f002ce0002800050000100014000b800320000a00398000b800e6008440005c01a9869940569403a7c21d140032001cc0005c01a980573829a703f1228a040000800010004a010c400e6006a600002000040000800250005c01a986994004560ad2800028000080001000c800730000080025000c8007300017006a6000020007400128005e0003c0049400170057e00d4c074f802fa08745000020009400210001d0003c001100078800420003a0011000788001e00242014100e9f0001e0086201484000f004560e07c01538a62f0046d0217000004002f000420003a0006400b00045a00088003c4001a0005f0021e0162802368144900002000040017000010004a0073003530043100d4c00108002f000010003a0017c001a0010f002c000110022d00019001e2000780e9f0050400862011b4381f14c5e00a9c042e0000f00521008ac011b402c501449000020002800008001d000020009402bf0002e00d4c001900000801cc0004a00078002f00125000c8000b800e6006a6008ac34ca02b4a005f403a7c21d1400008006400002000040000800010002c02b9c002f000020003c00004000e805040050602b9c0e9f000020003c0009402188d5c30050602b9c0fc4800340021e01ef02d2b800020000202b9c000f0005e0002c0007400b00001711e4a0116800b00045a0002e00304381f0054e0572c23c94a62f00161008da00450085c00283000040009405738001e03a7c01410021882b96002c20045047928046d0e07c5317802a7010b800506000d003de00ae70021e07e246ae185a570176e0ae583cf290e5d0572c23c94b79d879e52de7643977163be2c77, 0x268000380309700a1000268000380309700a1000268000380002e0002e0309700a10000380002e006eb00183001c600038006eb001830002e001c600268000380002e0002e0309700a10000010000b00001002680003800001000830002e000830101e0441d000840022500001000830002e000840022500083000380309700a100003800026006eb0018300038006eb00026001830000b00038000380026800c4000083000010002e000010000b00001002680000b000380008300083000010002e0101e000840441d002250008400225000830309700079002680003800a10000010003800001000010000b0003800001000010000b000010000b000380000b0003800079002680026800c40000380003800001000380008400225000380026800c40002680026800c400000b000380026800c400101e0441d00084002250101e0441d033ac1238b000010000100001000250000200060000260002e00001000010002e0022500038000380004300709001a10000b00038000010002e00038000010002e0008400225000010002500001000010006000002000260003800038007090008400043001a10000100038000380026800c400000b00038002680000b0026800c40000010000b00038000010003800084000840022500001000010000b000380000b000010000b0003800079002680026800c400000b000380000b000380026800c400101e000840441d00084002250101e033ac0441d1238b000010000100038000381b7380a4830003800a10030970f698000010000b000010000b0003800001000380000b0000b0000100079002680000b000380000b000380026800c400002e00038000010002e00084002250003800a100026800c4000079000380026800a100101e033ac0441d1238b0000100038000010002e000010002e0006300063001ad0002e006a60003800a1000001000250002e0000200026000600002600063001ad00025000010002e000010002e0002600083001c60095a00002000260005c006d4009e10021e007080074f024210003800025000010002e000010002e00001000250002e0008300026001c60006000026000020002600063001ad0002e006a60003800a10000020005c000260095a006d40021e0074f00708009e102421000010002e0003800a10000380026800c400000b00001000010000b0003800038000010002e00084002250000b0000b000010000b00038000790000b00268000380026800c400003800a101b7380a483030970f69800079002680003800a100101e0441d033ac1238b00001000010002e006a60026800a100000100001000010002e0003800a101b738006d40a4830000b00001000010007900268000010002e00079002680003800a1000001000250002e0008300026001c6000380087200a1003097009040f698000010002e0005f000250002600061001670005f00025000610016700026001ad009350309700026006a60095a00026006d40cd4c00995291ca0070801e4000001000830005f00025000200021d006ef00061001670004300084001a1009e10070802421000010000100038000010002e0026800a10006a600a100005f0008300001000250008400043001a10021d00061006ef0002000167000260309700935006a6007080cd4c291ca0099501e40000260095a006d400708009e102421000010000b0000100025000010002e008720003800a100007900001002680002e0002600083001c600079000380026800a10006d41b7380a48300904030970f6980000100079000010000100001000010001d0101e000830000200026000010002500935003580101e0309700002000260002e006a61bb8e003580101e033ac00043001a100c520aa7700002000010101e00026000830001d000250021d0001e0fe6b006ef0021d006ef0001e001210cd4c00995046c90fe6b291ca0021e00708001a201e4000358000020002e0101e000260309700935006a6046c90021e001a20fe6b007080cd4c291ca0099501e40003580004300c520101e001a1033ac1bb8e0aa770112a046c90dbad2173e046c90fe6b2cb8c0dbad2cb8c2173ed0d79d0d79, 0xc900008604d2d00754000c900008604d2d00754000c9000086000380001c0134b401d50000430001c002c3800492002a900021802c38004920003800154800c9000086000380001c0134b401d5000001000060000040064800043000008002c400070000b100b8481ab78001640032d000008002c400070000b2001968002c40008604d2d0075400010c0005e00b0e0012480010c0161c0002f0012480003000086000430019200462400162000010001c00000400018000010019200003000086000b10005880000400070017090005901ab780065a000b2001968002c409a5a000900019200010c01d500000100021800004000020000c00021800004000020000c00000800030000860000c000218002400064800324008c480010c0008600001000218002c80065a00043001920046240064800324008c48000300008600324008c4805c240d5bc000b200196805c240d5bc051360f94a0000040000200001000170000080010a0002f0001c00000400002000380019680010c00086000540059a0009bc0001800043000008000e000086000010001c0002c80065a00001000170000040000200085000010000bc00086000430059a0002c8000a80026f0000080010c0008600324008c4800030000860032400006000c9002312000010000600010c0000200043000590002c80065a0000100000800030000860000c00000800030000860009000192000c90023120000c000218000300008600324008c4805c240016406ade00059000cb402e12051360356f07ca5000002000010002180010c6b33c1272f00021803aa009a5a1ab7200000800030000020000c00021800004000860000c0000600000400120003240000600010c0001800043001920046240007000043000008000e0001640032d00021803aa000648011890004800010c0064800ea800b848144d80d5bc1f2940000080010c0000200038000008000e00011000088001398000e00142000043007540000040005c00038000010000bc0010a0002f000440009cc0005c000010001c000004000700002f00058800aa40201200002000178001c001490010b200192802bd00171e03e77000218000b80000200038000008000e0000020002e0001c0002c40005e002a9000428000bc000040002f000440009cc0007000a1000021803aa00000400070000178040240149000325005c7802bd00216403e77000008000e00008600ea800021800c90023120000c0000080000400018000430002180000400070000b20019680003000018000010000600010c001200000c0019200010c006480118900021803aa06b33c1272f0269686adc8001200032400021803aa002e1206ade0289b07ca5000002000010001c0028400064800ea800000800004000020003800021803aa06b33c00a4809397800030000020000100048000c90000020003800048000c900008600ea8000008000b800070000b100017800aa40008600c78007540134b401a521ab72000008000e0001080002e00017800218004200008400017000218004200002f00139803f6c09a5a0002f005080040240005e00a480b2658041509a64e00af401a850000040016200084000170000a00064800ad400043000840000a8000b2001378042c8015e803e770000080000400086000010001c000c9001d5000a10007540002100016200001000170002c8000a80026f00192000218015a800028001080000bc09a5a00fdb00508002bd02c9964d3270082a00d4280005e0100900524002bd00216403e7700000800030000020002e000008000e0018f0000430075400024000002003240001c0000bc00162002a90004800010c0064800ea8005240d667824e5e00d290269686adc8000020009000000800004000020000100012805c240016200002000178000040005c00fdb0022c005c2409a5a00002000178000e001420360720022c005c240a26c0005400137804ae8260660000200000805c240005e000b1000128000b800648000260d84e002b500064800ad4000130006b42c996010540373a06c2709a64e003250057a0009a006a1400458000010000e002e120002f02696803f6c0142006e74001928009a03613800af40b265934c9c020a80350a0022c0001500257401709001378144d86c0e41303300c2e01b9d02f2fa3eefd0373a06c270a5db41797d2976d0fbbf744f1da278e, 0x40300013c076020052b40040300013c076020052b40040300013c0004300010c076020052b40004f00010c0112c000d68003df00013c0112c000d6800043000f7c0040300013c0004300010c076020052b4000010000340000100100c0004f000004000e900010c000e9007ffc0a1d90003a800491000004000e900010c000ea001244000e900013c076020052b40004f0000e40112c000d680004f0044b000039000d680000d00013c0004f00100c018610003a40000100010c000010000340000100100c0000d00013c000e90003a40000100010c01fff0003a80a1d9001244000ea001244000e901d808000a900100c0004f0052b40000100013c000010000040000d00013c000010000040000d0000040000d00013c0000d00013c000a900100c004030061840004f00013c0000100013c000ea0012440004f00100c0186100100c004030061840000d00013c0040300618401fff028764000ea00124401fff02876407b2d0cc92000001000004000010000e0000020002cc0003900010c00001000004000430012440004f00013c0006700456c003890000340004f0000040004300013c0000100010c000ea001244000010000e000001000004000b30000080003900013c0004f00456c000ea00019c003890000040004f00013c004030061840000d00013c0040300003400403006184000010000340004f0000040004f0003a8000ea001244000010000040000d00013c0000d0000040000d00013c000a900100c004030061840000d00013c0000d00013c0040300618401fff0003a80a1d90003a800491007ffc07b2d028764332480000040000100013c0004f18cb141f89f00013c014ad01d8082c5b10000040000d0000040000d00013c0000100013c0000d000034000010002a4004030000340004f0000340004f00100c0186100010c0004f000004000430003a80049100013c014ad00100c018610002a40004f00100c014ad007ffc07b2d028764332480000040004f00000400043000004000430002d8000b6000e0c00043003aa00004f0052b4000010000e000043000008000390002cc000390002d8003830000e00000100010c0000100010c000390003a4003df00688c000020000e400086003bac01af2001220010b6004738068d100013c0003800000400043000004000430000040003800010c000e90000e4003df0002cc00039000008000390002d80038300010c00ea800013c014ad000008000860000e401a23003bac00488004738010b6006bc8068d10000040004300013c014ad00013c004030061840000d000004000010000340004f00013c0000100010c000ea0012440000d000034000010000340004f0002a40000d00100c0004f00100c0186100013c014ad18cb141f89f01d8082c5b10002a40040300013c014ad007ffc0a1d901ecb4332480000040000100010c00ea800100c014ad000004000010000040004300013c014ad18cb1400eeb07e27c0000d000004000010002a400403000004000430002a40040300013c014ad0000040003800010c000e90000e4003df00013c011cc0052b407602004a7c2c5b1000004000430002c8000380000e4000b4000bec000b20000e0000b4000bec00039000e0c019eb01d80800039003aa001a230000e400eeb09463c01a80229d50010b6016874000010003a4000b20000e00003100121c0108e0002d0002fb00019c000ea000e2401af20042d8068d10000040000100013c0000100010c004030052b400ea80052b4000b20003a4000010000e0000ea00019c0038900121c000b400423800031000bec0003901d808019eb003aa0010b609463c8a754006a0005a1d0000e401a23003bac010b6006bc8068d10000040000d00000400038000004000430047300004f0052b4000a90000040040300010c000390003a4003df0002a40004f00100c014ad003bac632c507e27c0129f01d8082c5b1000004000a900000400001000004000010000b801fff0003a4000020000e4000010000e0019eb00161c01fff01d808000020000e400043003aa063d0d00161c01fff01ecb400067000e2401b630817200000200000401fff0000e4000e90000b80003800121c0002f0b0f240108e00121c0108e0000bc0027309463c01a80029a2c2c3c9229d50004880042d8003750168740058700000800043007ffc0003901d808019eb003aa00a68b001220003750b0f24010b609463c8a754006a0005a1d00161c00067006d8c01fff000e2407b2d18f434205c80086940a68b09b9f471306029a2c2c3c924cec426e7d24cec471306c7f05b1fc16, 0x14200002e00aeb10038c80014200002e00aeb10038c80014200002e00004f00009e02bac400e3200005c00009e0067d80026400057b0000b80067d80026400004f000af60014200002e00004f00009e02bac400e3200000100001c0000040028400005c0000020004b00002780012c0056be03b70c000968006650000020004b00002780012d000cca0004b00002e00aeb10038c8000170000220019f600099000017000cfb0000440009900000380002e00005c000a100084400009600000100009e00000400007000001000a100000380002e00012c00025800000400027802b5f00025a03b70c0033280012d000cca0004b0057588000c4000a1000017000e320000010000b80000040000080000e0000b80000040000080000e0000020000380002e00000e0000b8000310002840005080042200001700002e0000010000b80004b40033280005c000a10008440002840005080042200000380002e00050800422000ad7c076e180012d000cca00ad7c076e180b5300a2000000004000008000010000860000080007580004400009e0000040000080004f000cca0001700002e00007c00345e0014040000700005c00000200013c0002e00000100009e0004b400332800001000086000004000008000eb0000040001100002e00005c00345e0004b40003e0005010000020001700002e0005080042200000380002e00050800001c0014200108800000100001c0001700000080005c00025a0004b4003328000010000020000380002e00000e0000020000380002e0000c4000a100014200108800000e0000b80000380002e00050800422000ad7c0009680edc300025a001994015af80b53001db86144000000008000010000b80001705797a833bb30000b800719005758846f4d0000020000380000080000e0000b80000040002e00000e00001c0000040006200050800001c0001700000700005c000a100084400002780005c00000200013c000968006650000b80071900028400211000018800017000284001c640056be02d4c0076e18510000000020001700000080004f00000200013c000770000ee0009de00013c00a5680005c0038c80000040002180004f000004000110000758000440001dc0013bc0002180000100009e000004000278000440002580015ec0146b00000200008800027800a7e0029cf000cb60063d400d5e80aacf0000b800010c0000080004f00000200013c0000080004300009e0004b00002200057b0001d6000110000010000440001dc0013bc000278014ad0000b80071900000100009e00008800a35800a7e00065b00357a0063d4014e780aacf00000200013c0002e001c640000b80014200108800000e0000020000040000700005c0000b80000040002780012d000cca0000380000700000100001c0001700006200000e000a10000170002840021100000b80071905797a833bb3015d6211bd34000620005080000b8007190015af80edc3016a601440000000080000100009e0052b400284001c640000020000040000080004f0000b80071905797a8014fc067766000038000008000010001880014200000080004f0001880014200002e001c6400000200010c0002780012c0000880015ec0002e0018b00038c802bac400cd4046f4d00000200013c000750000430000880003b00021c8000ea0000860003b00021c8000440009de00a24c0575880004400295a00a358000220014fc076dce00a51c774450018f50128f2000004000960000ea0000860000ec0032d0018c40001d80010e40003e00012d000a0200a73c00c7a80aacf0000020000040002e00000100009e00142000e320014ad0038c80003a8000960000010000860004b40003e000501000cb40003b000c6200003b0008720001100575880289300295a0063d41db738ee88a00528e0251e4000220028d60029f80063d4014e780aacf0000020000380000080004300000200013c00c5800005c0038c80003100000080050800009e0001100009600057b00018800017000284001c640029f82bcbd419dd98019a8015d6211bd34000008000c40000020000040000080000100007000ad7c0009600000200008800000400021802893000dd200ad7c0575880000200008800013c00a568b01e0000dd200ad7c05a9800007c000a02009b201a72900000200000200ad7c0002200012c00007000010c0032d00003908befe0063100032d0018c4000072000e0c1db7380294701e790117dfc7744500065b0031ea00136804a3c8006e900000400013c015af800044015d6200a24c00a5680f3c8000cb600136822fbf8018f5076dce3ba228014a3809479000dd20001f001364002b5f000a0202d4c0580f0034e52005aca03cf201ef2c0c398801e790117dfc7dc5b83de581f716e30e622dcc815b9902, 0x63600006a00fb7c00261800063600006a00fb7c00261800063600006a00005c00005c00fb7c00261800006a00005c0026440006a700079200006a0026440006a700005c00079200063600006a00005c00005c00fb7c00261800000100000f00000100063600006a00000100017b00005c00017b00399001542900017c0008bf00000100017b00005c00017c0008bf00017b00006a00fb7c00261800006a0000500026440006a700006a0026440000500006a700000f00006a00006a000636002be400017b00000100005c00000100000f00000100063600000f00006a00017b00017b00000100005c00399000017c0154290008bf00017c0008bf00017b00fb7c0000e100063600006a00261800000100006a00000100000100000f00006a00000100000100000f00000100000f00006a00000f00006a0000e1000636000636002be400006a00006a00000100006a00017c0008bf00006a000636002be4000636000636002be400000f00006a000636002be400399001542900017c0008bf00399001542901038507c5ca00000100000100000100004f00000200012e00005000005c00000100000100005c0008bf00006a00006a0000930026880006eb00000f00006a00000100005c00006a00000100005c00017c0008bf00000100004f00000100000100012e00000200005000006a00006a00268800017c0000930006eb00000100006a00006a000636002be400000f00006a00063600000f000636002be400000100000f00006a00000100006a00017c00017c0008bf00000100000100000f00006a00000f00000100000f00006a0000e1000636000636002be400000f00006a00000f00006a000636002be400399000017c01542900017c0008bf00399001038501542907c5ca00000100000100006a00006a129440051dfe00006a00261800fb7c06de5200000100000f00000100000f00006a00000100006a00000f00000f0000010000e100063600000f00006a00000f00006a000636002be400005c00006a00000100005c00017c0008bf00006a002618000636002be40000e100006a00063600261800399001038501542907c5ca00000100006a00000100005c00000100005c0001310001310006cb00005c001c6400006a00261800000100004f00005c00000200005000012e0000500001310006cb00004f00000100005c00000100005c00005000017b000792003d8f0000020000500000b8001cc0003eb60008b400247e002734010eab00006a00004f00000100005c00000100005c00000100004f00005c00017b00005000079200012e0000500000020000500001310006cb00005c001c6400006a0026180000020000b8000050003d8f001cc00008b400273400247e003eb6010eab00000100005c00006a00261800006a000636002be400000f00000100000100000f00006a00006a00000100005c00017c0008bf00000f00000f00000100000f00006a0000e100000f00063600006a000636002be400006a002618129440051dfe00fb7c06de520000e100063600006a00261800399001542901038507c5ca00000100000100005c001c6400063600261800000100000100000100005c00006a002618129440001cc0051dfe00000f0000010000010000e100063600000100005c0000e100063600006a00261800000100004f00005c00017b00005000079200006a00216c00261800fb7c00228c06de5200000100005c00012d00004f00005000012f0005dd00012d00004f00012f0005dd0000500006cb003d4000fb7c000050001c64003d8f000050001cc005c243003e1618c96d00247e00ed9300000100017b00012d00004f0000460008b300244300012f0005dd00009300017c0006eb003eb600247e010eab00000100000100006a00000100005c000636002618001c6400261800012d00017b00000100004f00017c0000930006eb0008b300012f0024430000460005dd00005000fb7c003d40001c6400247e05c24318c96d003e1600ed93000050003d8f001cc000247e003eb6010eab00000100000f00000100004f00000100005c00216c00006a0026180000e100000100063600005c00005000017b0007920000e100006a000636002618001cc0129440051dfe00228c00fb7c06de520000010000e100000100000100000100000100004300399000017b00000200005000000100004f003d4000088200399000fb7c00000200005000005c001c6412a93c0008820039900103850000930006eb0035700537a600000200000100399000005000017b00004300004f0008b300004406b6a50024430008b30024430000440004ef05c243003e16015bbd06b6a518c96d0008b400247e0006aa00ed9300088200000200005c00399000005000fb7c003d40001c64015bbd0008b40006aa06b6a500247e05c24318c96d003e1600ed930008820000930035700039900006eb01038512a93c0537a6003c04015bbd05f6e2146374015bbd06b6a519f5cf05f6e219f5cf146374a1aea4a1aea4]

def wTT : List ℕ := [1, 4, 7, 10, 12, 14, 15, 17, 18, 19, 20, 21, 22, 23, 24]
def tb (t i : ℕ) : ℕ := TT.getD t 0 / 2 ^ (wTT.getD t 0 * i) % 2 ^ wTT.getD t 0

theorem tb0 : ∀ i < M, tb 0 i = 1 := by decide +kernel

theorem tbs0 : ∀ i < M, nxt (tb 0) i = tb 1 i := by decide +kernel
theorem tbs1 : ∀ i < M, nxt (tb 1) i = tb 2 i := by decide +kernel
theorem tbs2 : ∀ i < M, nxt (tb 2) i = tb 3 i := by decide +kernel
theorem tbs3 : ∀ i < M, nxt (tb 3) i = tb 4 i := by decide +kernel
theorem tbs4 : ∀ i < M, nxt (tb 4) i = tb 5 i := by decide +kernel
theorem tbs5 : ∀ i < M, nxt (tb 5) i = tb 6 i := by decide +kernel
theorem tbs6 : ∀ i < M, nxt (tb 6) i = tb 7 i := by decide +kernel
theorem tbs7 : ∀ i < M, nxt (tb 7) i = tb 8 i := by decide +kernel
theorem tbs8 : ∀ i < M, nxt (tb 8) i = tb 9 i := by decide +kernel
theorem tbs9 : ∀ i < M, nxt (tb 9) i = tb 10 i := by decide +kernel
theorem tbs10 : ∀ i < M, nxt (tb 10) i = tb 11 i := by decide +kernel
theorem tbs11 : ∀ i < M, nxt (tb 11) i = tb 12 i := by decide +kernel
theorem tbs12 : ∀ i < M, nxt (tb 12) i = tb 13 i := by decide +kernel
theorem tbs13 : ∀ i < M, nxt (tb 13) i = tb 14 i := by decide +kernel
theorem tbs : ∀ t < 14, ∀ i < M, nxt (tb t) i = tb (t + 1) i := by
  intro t ht
  interval_cases t
  · exact tbs0
  · exact tbs1
  · exact tbs2
  · exact tbs3
  · exact tbs4
  · exact tbs5
  · exact tbs6
  · exact tbs7
  · exact tbs8
  · exact tbs9
  · exact tbs10
  · exact tbs11
  · exact tbs12
  · exact tbs13

theorem E'_tb : ∀ t ≤ 14, ∀ i < M, E' t i = tb t i := by
  intro t
  induction t with
  | zero => intro _ i hi; rw [tb0 i hi]; rfl
  | succ t ih =>
    intro ht i hi
    show nxt (E' t) i = _
    rw [nxt_congr _ _ (ih (by omega)) i hi, tbs t (by omega) i hi]

/-! ## The linear recurrence, state by state -/


def cf (l : ℕ) : ℤ := match l with | 0 => -1 | 1 => 9 | 2 => -36 | 3 => 84 | 4 => -126 | 5 => 126 | 6 => -84 | 7 => 36 | 8 => -9 | 9 => 1 | _ => 0

def V (t i : ℕ) : ℤ := ∑ l ∈ Finset.range (9 + 1), cf l * (E' (t + l) i : ℤ)

def Vtb (t i : ℕ) : ℤ := ∑ l ∈ Finset.range (9 + 1), cf l * (tb (t + l) i : ℤ)

theorem Vbase : ∀ i < M, Vtb 5 i = 0 := by decide +kernel

theorem V_succ (t i : ℕ) :
    V (t + 1) i = ∑ c ∈ Finset.range NR, if tr i c = 0 then 0 else V t (tr i c - 1) := by
  unfold V
  have e : ∀ l, E' (t + 1 + l) i = nxt (E' (t + l)) i := fun l => by
    rw [show t + 1 + l = (t + l) + 1 by omega]; rfl
  simp only [e, nxt, sumN_eq, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  by_cases h0 : tr i c = 0 <;> simp [h0]

theorem V_zero : ∀ t, 5 ≤ t → ∀ i < M, V t i = 0 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro i hi
    rw [← Vbase i hi]
    unfold V Vtb
    refine Finset.sum_congr rfl (fun l hl => ?_)
    rw [E'_tb _ (by have := Finset.mem_range.1 hl; omega) i hi]
  | succ t _ ih =>
    intro i hi
    rw [V_succ]
    refine Finset.sum_eq_zero (fun c hc => ?_)
    have := (chk i hi c (Finset.mem_range.1 hc)).2
    split_ifs with h0
    · rfl
    · exact ih _ (by omega)

theorem a_E' (n : ℕ) : a n = E' n 0 := by
  rw [← E_E' n 0 (by decide), dec0, ← a_eq_E]
  exact card_bridge n

theorem a_rec (n : ℕ) (hn : 5 + 9 ≤ n) : ∑ l ∈ Finset.range (9 + 1), cf l * (a (n - 9 + l) : ℤ) = 0 := by
  have := V_zero (n - 9) (by omega) 0 (by decide)
  unfold V at this
  simpa only [a_E'] using this

theorem a_tb (n : ℕ) (hn : n ≤ 14) : a n = tb n 0 := by
  rw [a_E', E'_tb n hn 0 (by decide)]


theorem rec_small : ∀ n < 14, 13 < n → (tb n 0 : ℤ) = 9 * (tb (n - 1) 0 : ℤ) - 36 * (tb (n - 2) 0 : ℤ) + 84 * (tb (n - 3) 0 : ℤ) - 126 * (tb (n - 4) 0 : ℤ) + 126 * (tb (n - 5) 0 : ℤ) - 84 * (tb (n - 6) 0 : ℤ) + 36 * (tb (n - 7) 0 : ℤ) - 9 * (tb (n - 8) 0 : ℤ) + (tb (n - 9) 0 : ℤ) := by
  decide +kernel

theorem recurrence (n : ℕ) (hn : 13 < n) : (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) := by
  rcases Nat.lt_or_ge n 14 with h | h
  · have := rec_small n (by omega) hn
    rw [a_tb n (by omega), a_tb (n - 1) (by omega), a_tb (n - 2) (by omega), a_tb (n - 3) (by omega), a_tb (n - 4) (by omega), a_tb (n - 5) (by omega), a_tb (n - 6) (by omega), a_tb (n - 7) (by omega), a_tb (n - 8) (by omega), a_tb (n - 9) (by omega)]
    exact this
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
    have hr := a_rec (m + 9) (by omega)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cf, Nat.add_sub_cancel, add_zero] at hr
    simp only [show m + 9 - 1 = m + 8 by omega, show m + 9 - 2 = m + 7 by omega, show m + 9 - 3 = m + 6 by omega, show m + 9 - 4 = m + 5 by omega, show m + 9 - 5 = m + 4 by omega, show m + 9 - 6 = m + 3 by omega, show m + 9 - 7 = m + 2 by omega, show m + 9 - 8 = m + 1 by omega, show m + 9 - 9 = m by omega]
    linarith

theorem gf_of (f : ℕ → ℕ) (hr : ∀ n, 14 ≤ n → (f n : ℤ) = 9 * f (n - 1) - 36 * f (n - 2) + 84 * f (n - 3) - 126 * f (n - 4) + 126 * f (n - 5) - 84 * f (n - 6) + 36 * f (n - 7) - 9 * f (n - 8) + f (n - 9))
    (hv : ∀ n < 14, f n = tb n 0) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) * (1 - X) ^ 9 =
      X * (11 + 22 * X + 33 * X ^ 2 - 140 * X ^ 3 + 508 * X ^ 4 - 314 * X ^ 5 - 17 * X ^ 6 + 432 * X ^ 7 - 233 * X ^ 8 + 28 * X ^ 9 + 56 * X ^ 10 - 28 * X ^ 11 + 2 * X ^ 12) := by
  have v1 : (f 1 : ℚ) = 11 := by exact_mod_cast (hv 1 (by norm_num)).trans (by decide +kernel : tb 1 0 = 11)
  have v2 : (f 2 : ℚ) = 121 := by exact_mod_cast (hv 2 (by norm_num)).trans (by decide +kernel : tb 2 0 = 121)
  have v3 : (f 3 : ℚ) = 726 := by exact_mod_cast (hv 3 (by norm_num)).trans (by decide +kernel : tb 3 0 = 726)
  have v4 : (f 4 : ℚ) = 2962 := by exact_mod_cast (hv 4 (by norm_num)).trans (by decide +kernel : tb 4 0 = 2962)
  have v5 : (f 5 : ℚ) = 9808 := by exact_mod_cast (hv 5 (by norm_num)).trans (by decide +kernel : tb 5 0 = 9808)
  have v6 : (f 6 : ℚ) = 28450 := by exact_mod_cast (hv 6 (by norm_num)).trans (by decide +kernel : tb 6 0 = 28450)
  have v7 : (f 7 : ℚ) = 74599 := by exact_mod_cast (hv 7 (by norm_num)).trans (by decide +kernel : tb 7 0 = 74599)
  have v8 : (f 8 : ℚ) = 179991 := by exact_mod_cast (hv 8 (by norm_num)).trans (by decide +kernel : tb 8 0 = 179991)
  have v9 : (f 9 : ℚ) = 404599 := by exact_mod_cast (hv 9 (by norm_num)).trans (by decide +kernel : tb 9 0 = 404599)
  have v10 : (f 10 : ℚ) = 855417 := by exact_mod_cast (hv 10 (by norm_num)).trans (by decide +kernel : tb 10 0 = 855417)
  have v11 : (f 11 : ℚ) = 1714062 := by exact_mod_cast (hv 11 (by norm_num)).trans (by decide +kernel : tb 11 0 = 1714062)
  have v12 : (f 12 : ℚ) = 3275798 := by exact_mod_cast (hv 12 (by norm_num)).trans (by decide +kernel : tb 12 0 = 3275798)
  have v13 : (f 13 : ℚ) = 6002946 := by exact_mod_cast (hv 13 (by norm_num)).trans (by decide +kernel : tb 13 0 = 6002946)
  set A : ℚ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) with hA
  have e1 : A * (1 - X) ^ 9 = A - C 9 * (A * X ^ 1) + C 36 * (A * X ^ 2) - C 84 * (A * X ^ 3) + C 126 * (A * X ^ 4) - C 126 * (A * X ^ 5) + C 84 * (A * X ^ 6) - C 36 * (A * X ^ 7) + C 9 * (A * X ^ 8) - (A * X ^ 9) := by
    simp only [map_ofNat]; ring
  have e2 : (X * (11 + 22 * X + 33 * X ^ 2 - 140 * X ^ 3 + 508 * X ^ 4 - 314 * X ^ 5 - 17 * X ^ 6 + 432 * X ^ 7 - 233 * X ^ 8 + 28 * X ^ 9 + 56 * X ^ 10 - 28 * X ^ 11 + 2 * X ^ 12) : ℚ⟦X⟧) = X ^ 1 * C 11 + X ^ 2 * C 22 + X ^ 3 * C 33 - X ^ 4 * C 140 + X ^ 5 * C 508 - X ^ 6 * C 314 - X ^ 7 * C 17 + X ^ 8 * C 432 - X ^ 9 * C 233 + X ^ 10 * C 28 + X ^ 11 * C 56 - X ^ 12 * C 28 + X ^ 13 * C 2 := by
    simp only [map_ofNat]; ring
  rw [e1, e2]
  ext n
  have hc : ∀ k, coeff k A = if k = 0 then (0 : ℚ) else (f k : ℚ) := fun k => by rw [hA, coeff_mk]
  simp only [map_add, map_sub, coeff_C_mul, coeff_mul_C, coeff_X_pow, coeff_mul_X_pow', hc]
  rcases Nat.lt_or_ge n 14 with hn | hn
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    have h := hr (m + 14) (by omega)
    simp only [show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega, show m + 14 - 3 = m + 11 by omega, show m + 14 - 4 = m + 10 by omega, show m + 14 - 5 = m + 9 by omega, show m + 14 - 6 = m + 8 by omega, show m + 14 - 7 = m + 7 by omega, show m + 14 - 8 = m + 6 by omega, show m + 14 - 9 = m + 5 by omega] at h ⊢
    simp only [show ¬ (m + 14 = 0) by omega, show 1 ≤ m + 14 by omega, show ¬ (m + 13 = 0) by omega, show 2 ≤ m + 14 by omega, show ¬ (m + 12 = 0) by omega, show 3 ≤ m + 14 by omega, show ¬ (m + 11 = 0) by omega, show 4 ≤ m + 14 by omega, show ¬ (m + 10 = 0) by omega, show 5 ≤ m + 14 by omega, show ¬ (m + 9 = 0) by omega, show 6 ≤ m + 14 by omega, show ¬ (m + 8 = 0) by omega, show 7 ≤ m + 14 by omega, show ¬ (m + 7 = 0) by omega, show 8 ≤ m + 14 by omega, show ¬ (m + 6 = 0) by omega, show 9 ≤ m + 14 by omega, show ¬ (m + 5 = 0) by omega, show ¬ (m + 14 = 1) by omega, show ¬ (m + 14 = 2) by omega, show ¬ (m + 14 = 3) by omega, show ¬ (m + 14 = 4) by omega, show ¬ (m + 14 = 5) by omega, show ¬ (m + 14 = 6) by omega, show ¬ (m + 14 = 7) by omega, show ¬ (m + 14 = 8) by omega, show ¬ (m + 14 = 9) by omega, show ¬ (m + 14 = 10) by omega, show ¬ (m + 14 = 11) by omega, show ¬ (m + 14 = 12) by omega, show ¬ (m + 14 = 13) by omega, ↓reduceIte, zero_mul, mul_zero, add_zero, sub_zero]
    have h' : ((f (m + 14) : ℤ) : ℚ) = (((9 * (f (m + 13) : ℤ) - 36 * (f (m + 12) : ℤ) + 84 * (f (m + 11) : ℤ) - 126 * (f (m + 10) : ℤ) + 126 * (f (m + 9) : ℤ) - 84 * (f (m + 8) : ℤ) + 36 * (f (m + 7) : ℤ) - 9 * (f (m + 6) : ℤ) + (f (m + 5) : ℤ) : ℤ)) : ℚ) := congrArg _ h
    push_cast at h'
    linarith

theorem solution_main :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) * (1 - X) ^ 9 =
      X * (11 + 22 * X + 33 * X ^ 2 - 140 * X ^ 3 + 508 * X ^ 4 - 314 * X ^ 5 - 17 * X ^ 6 + 432 * X ^ 7 - 233 * X ^ 8 + 28 * X ^ 9 + 56 * X ^ 10 - 28 * X ^ 11 + 2 * X ^ 12) ∧
    ∀ n : ℕ, 13 < n → (a n : ℤ) = 9 * a (n - 1) - 36 * a (n - 2) + 84 * a (n - 3) - 126 * a (n - 4) + 126 * a (n - 5) - 84 * a (n - 6) + 36 * a (n - 7) - 9 * a (n - 8) + a (n - 9) :=
  ⟨gf_of a (fun n hn => recurrence n (by omega)) (fun n hn => a_tb n (by omega)), recurrence⟩

end OMA.S_oeis_a223640

theorem OMA.solution : type_of% @OMA.S_oeis_a223640.main :=
  OMA.S_oeis_a223640.solution_main
