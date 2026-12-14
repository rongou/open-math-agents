import OMAStatements.S_oeis_a187303

namespace OMA.S_oeis_a187303

open Finset




instance (n k : ℕ) : DecidablePred (IsTour n k) := fun p => by unfold IsTour; infer_instance


/-! ## Tours as a starting square and a displacement sequence -/

/-- Prefix sums of a displacement sequence. -/
def preN {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => 0
  | i + 1 => preN D i + (if h : i < m then D ⟨i, h⟩ else 0)

def pre {m : ℕ} (D : Fin m → ℤ × ℤ) (i : Fin (m + 1)) : ℤ × ℤ := preN D i.val

/-- The displacements of a walk. -/
def disp {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (j : Fin m) : ℤ × ℤ :=
  toZ (p j.succ) - toZ (p j.castSucc)

lemma q1 {n : ℕ} {q q' : Fin n × Fin n} (h : toZ q = toZ q') : q = q' := by
  unfold toZ at h
  simp only [Prod.mk.injEq, Nat.cast_inj] at h
  exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

lemma q2 {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    ∀ i : Fin (m + 1), toZ (p i) = toZ (p 0) + pre (disp p) i := by
  intro i
  induction i using Fin.induction with
  | zero => simp [pre, preN]
  | succ j ih =>
    have e : pre (disp p) j.succ = pre (disp p) j.castSucc + disp p j := by
      simp only [pre, Fin.val_succ, Fin.coe_castSucc, preN, dif_pos j.isLt]
    rw [e, ← add_assoc, ← ih]
    simp only [disp]
    abel

/-- `z` lies on the n X n board. -/
def InB (n : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n

instance (n : ℕ) (z : ℤ × ℤ) : Decidable (InB n z) := by unfold InB; infer_instance

lemma q3 {n : ℕ} (q : Fin n × Fin n) : InB n (toZ q) := by
  unfold InB toZ
  dsimp only
  exact ⟨by positivity, by exact_mod_cast q.1.isLt, by positivity, by exact_mod_cast q.2.isLt⟩

/-- The square with integer coordinates `z`, when `z` is on the board. -/
def sqOf {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : Fin n × Fin n :=
  (⟨z.1.toNat, by have := h.2.1; have := h.1; omega⟩, ⟨z.2.toNat, by have := h.2.2.2; have := h.2.2.1; omega⟩)

lemma q4 {n : ℕ} (z : ℤ × ℤ) (h : InB n z) : toZ (sqOf z h) = z := by
  unfold toZ sqOf
  ext
  · simp only; exact Int.toNat_of_nonneg h.1
  · simp only; exact Int.toNat_of_nonneg h.2.2.1

lemma q5 {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    IsTour n (m + 1) p ↔ Function.Injective p ∧ ∀ j : Fin m, disp p j ∈ moves := by
  unfold IsTour disp
  constructor
  · rintro ⟨hi, hs⟩
    exact ⟨hi, fun j => hs j.castSucc j.succ (by simp)⟩
  · rintro ⟨hi, hs⟩
    refine ⟨hi, fun i j hij => ?_⟩
    have hi' : i.val < m := by have := j.isLt; omega
    have e1 : i = (⟨i.val, hi'⟩ : Fin m).castSucc := Fin.ext rfl
    have e2 : j = (⟨i.val, hi'⟩ : Fin m).succ := Fin.ext (by simp [hij])
    rw [e1, e2]
    exact hs ⟨i.val, hi'⟩

/-- The starting squares of a walk with displacements `D` that stay on the board. -/
def q6 (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) : Finset (Fin n × Fin n) :=
  univ.filter (fun s => ∀ i : Fin (m + 1), InB n (toZ s + pre D i))

theorem q7 (n m : ℕ) :
    ((univ : Finset (Fin (m + 1) → Fin n × Fin n)).filter (IsTour n (m + 1))).card =
      ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        if Function.Injective (pre D) then (q6 n D).card else 0 := by
  rw [Finset.card_eq_sum_card_fiberwise (f := disp) (t := Fintype.piFinset
    (fun _ : Fin m => moves.toFinset))]
  · refine Finset.sum_congr rfl (fun D hD => ?_)
    rw [Fintype.mem_piFinset] at hD
    split_ifs with hSA
    · refine Finset.card_bij' (fun p _ => p 0)
        (fun s hs => fun i => sqOf (toZ s + pre D i) ((Finset.mem_filter.1 hs).2 i)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rw [q6, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun i => ?_⟩
        rw [← hp.2, ← q2]
        exact q3 _
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨(q5 _).2 ⟨?_, ?_⟩, ?_⟩
        · intro i i' h
          have h' := congrArg toZ h
          rw [q4, q4] at h'
          exact hSA (add_left_cancel h')
        · intro j
          simp only [disp, q4]
          have e : pre D j.succ = pre D j.castSucc + D j := by
            simp only [pre, Fin.val_succ, Fin.val_castSucc, preN, dif_pos j.isLt]
          rw [e]
          simpa [List.mem_toFinset] using hD j
        · funext j
          simp only [disp, q4]
          have e : pre D j.succ = pre D j.castSucc + D j := by
            simp only [pre, Fin.val_succ, Fin.val_castSucc, preN, dif_pos j.isLt]
          rw [e]
          abel
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        funext i
        apply q1
        rw [q4, ← hp.2, ← q2]
      · intro s hs
        apply q1
        rw [q4]
        have e : pre D 0 = 0 := rfl
        rw [e, add_zero]
    · rw [Finset.card_eq_zero]
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨hp, hd⟩
      apply hSA
      intro i i' h
      have hi := ((q5 p).1 hp).1
      apply hi
      apply q1
      rw [q2 p i, q2 p i', hd, h]
  · intro p hp
    have hp' : IsTour n (m + 1) p := (Finset.mem_filter.1 hp).2
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    simpa [List.mem_toFinset] using ((q5 p).1 hp').2 j

/-! ## Counting the starting squares -/

/-- The squares `x` of a line of length n with `0 ≤ x + c i < n` for every `i`. -/
def line (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) : Finset (Fin n) :=
  univ.filter (fun x => ∀ i, 0 ≤ (x : ℤ) + c i ∧ (x : ℤ) + c i < n)

lemma q8 (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    (q6 n D).card = (line n (fun i => (pre D i).1)).card * (line n (fun i => (pre D i).2)).card := by
  have e : q6 n D = line n (fun i => (pre D i).1) ×ˢ line n (fun i => (pre D i).2) := by
    ext s
    simp only [q6, line, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · intro h
      exact ⟨fun i => ⟨(h i).1, (h i).2.1⟩, fun i => ⟨(h i).2.2.1, (h i).2.2.2⟩⟩
    · rintro ⟨h1, h2⟩ i
      exact ⟨(h1 i).1, (h1 i).2, (h2 i).1, (h2 i).2⟩
  rw [e, Finset.card_product]

/-- The q9 of the offsets `c`: largest minus smallest. -/
def q9 {m : ℕ} (c : Fin (m + 1) → ℤ) : ℕ :=
  ((univ.sup' univ_nonempty c) - (univ.inf' univ_nonempty c)).toNat

lemma q10 (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) :
    (line n c).card = n - q9 c := by
  set S := univ.sup' univ_nonempty c with hS
  set I := univ.inf' univ_nonempty c with hI
  have hle : ∀ i, c i ≤ S := fun i => Finset.le_sup' c (Finset.mem_univ i)
  have hge : ∀ i, I ≤ c i := fun i => Finset.inf'_le c (Finset.mem_univ i)
  obtain ⟨iS, -, hiS⟩ := Finset.exists_mem_eq_sup' univ_nonempty c
  obtain ⟨iI, -, hiI⟩ := Finset.exists_mem_eq_inf' univ_nonempty c
  have hS0 : 0 ≤ S := h0 ▸ hle 0
  have hI0 : I ≤ 0 := h0 ▸ hge 0
  have e : line n c = (univ : Finset (Fin n)).filter
      (fun x => (-I).toNat ≤ x.val ∧ x.val + S.toNat < n) := by
    ext x
    simp only [line, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have h1 := (h iI).1
      have h2 := (h iS).2
      rw [← hiI] at h1
      rw [← hiS] at h2
      constructor <;> omega
    · rintro ⟨h1, h2⟩ i
      have := hle i
      have := hge i
      constructor <;> omega
  rw [e]
  have e2 : ((univ : Finset (Fin n)).filter
      (fun x => (-I).toNat ≤ x.val ∧ x.val + S.toNat < n)).map Fin.valEmbedding =
      Finset.Ico (-I).toNat (n - S.toNat) := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_Ico]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      constructor <;> omega
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, by omega⟩, ⟨h1, by simp; omega⟩, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e2, Nat.card_Ico]
  unfold q9
  rw [← hS, ← hI]
  omega

/-- The q9 and height of the walk with displacements `D`. -/
def wX {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := q9 (fun i => (pre D i).1)
def wY {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := q9 (fun i => (pre D i).2)

theorem q11 (n : ℕ) : a n = ∑ D ∈ Fintype.piFinset (fun _ : Fin 7 => moves.toFinset),
    if Function.Injective (pre D) then (n - wX D) * (n - wY D) else 0 := by
  unfold a
  rw [q7 n 7]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  split_ifs
  · rw [q8, q10 _ _ (by simp [pre, preN]), q10 _ _ (by simp [pre, preN])]
    rfl
  · rfl

/-! ## The entry's formulas -/

/-- The self-avoiding displacement sequences. -/
def SA : Finset (Fin 7 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 7 => moves.toFinset)).filter (fun D => Function.Injective (pre D))

theorem q12 (n : ℕ) : a n = ∑ D ∈ SA, (n - wX D) * (n - wY D) := by
  rw [q11, SA, Finset.sum_filter]

/-- A sum over the displacement sequences, one move at a time (so the kernel enumerates the
sequences as nested sums over the moves). -/
lemma q13 {β : Type*} [AddCommMonoid β] {m : ℕ} (S : Finset (ℤ × ℤ))
    (F : (Fin (m + 1) → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), F D =
      ∑ v ∈ S, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => S), F (Fin.cons v D) := by
  rw [← Finset.sum_product' (f := fun v D => F (Fin.cons v D))]
  refine Finset.sum_bij' (fun D _ => (D 0, Fin.tail D)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro D hD
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hD ⊢
    exact ⟨hD 0, fun i => hD i.succ⟩
  · intro p hp
    simp only [Finset.mem_product, Fintype.mem_piFinset] at hp ⊢
    intro i
    exact Fin.cases (by simpa using hp.1) (fun j => by simpa using hp.2 j) i
  · intro D _
    simp
  · intro p _
    simp
  · intro D _
    simp

lemma q14 {β : Type*} [AddCommMonoid β] (S : Finset (ℤ × ℤ)) (F : (Fin 0 → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin 0 => S), F D = F Fin.elim0 := by
  have e : Fintype.piFinset (fun _ : Fin 0 => S) = {Fin.elim0} := by
    ext D
    simp only [Fintype.mem_piFinset, Finset.mem_singleton]
    constructor
    · intro _; funext i; exact i.elim0
    · intro _ i; exact i.elim0
  rw [e, Finset.sum_singleton]

/-! ## Enumerating the move sequences as lists (cheap for the kernel) -/

/-- The squares visited from `p` along the moves `L`. -/
def q15 (p : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [p]
  | v :: L => p :: q15 (p + v) L

/-- Width of a list of integers together with 0: largest minus smallest. -/
def lw (l : List ℤ) : ℕ := (l.foldr max 0 - l.foldr min 0).toNat

/-- All lists of `m` moves. -/
def allL : ℕ → List (List (ℤ × ℤ))
  | 0 => [[]]
  | m + 1 => moves.flatMap (fun v => (allL m).map (v :: ·))

/-- The summand of a statistic `φ (w, h)` for the move list `L` (0 unless self-avoiding). -/
def term {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) : M :=
  if (q15 0 L).Nodup then
    φ (lw ((q15 0 L).map Prod.fst)) (lw ((q15 0 L).map Prod.snd)) else 0

lemma q16 (p : ℤ × ℤ) (L : List (ℤ × ℤ)) :
    q15 p L = (q15 0 L).map (p + ·) := by
  induction L generalizing p with
  | nil => simp [q15]
  | cons v L ih =>
    rw [q15, q15, ih (p + v), ih (0 + v)]
    simp [List.map_map, Function.comp_def, add_assoc]

lemma q17 {m : ℕ} (v : ℤ × ℤ) (D : Fin m → ℤ × ℤ) (i : ℕ) (hi : i ≤ m) :
    preN (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1) = v + preN D i := by
  induction i with
  | zero =>
    have e : preN (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (0 + 1) =
        preN (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) 0 +
          (if h : 0 < m + 1 then (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨0, h⟩ else 0) := rfl
    rw [e, dif_pos (by omega)]
    have e2 : (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨0, by omega⟩ = v :=
      Fin.cons_zero (α := fun _ => ℤ × ℤ) v D
    rw [e2]
    simp [preN]
  | succ i ih =>
    have e1 : preN (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1 + 1) =
        preN (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1) +
          (if h : i + 1 < m + 1 then (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨i + 1, h⟩ else 0) := rfl
    have e2 : preN D (i + 1) = preN D i + (if h : i < m then D ⟨i, h⟩ else 0) := rfl
    rw [e1, e2, ih (by omega), dif_pos (by omega), dif_pos (by omega)]
    have e3 : (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) ⟨i + 1, by omega⟩ = D ⟨i, by omega⟩ :=
      Fin.cons_succ (α := fun _ => ℤ × ℤ) v D ⟨i, by omega⟩
    rw [e3, add_assoc]

lemma q18 : ∀ {m : ℕ} (D : Fin m → ℤ × ℤ), List.ofFn (pre D) = q15 0 (List.ofFn D)
  | 0, D => by simp [pre, preN, q15]
  | m + 1, D => by
    have hD : D = Fin.cons (D 0) (Fin.tail D) := (Fin.cons_self_tail D).symm
    have key : ∀ i : Fin (m + 1), pre D i.succ = D 0 + pre (Fin.tail D) i := by
      intro i
      show preN D (i.val + 1) = D 0 + preN (Fin.tail D) i.val
      conv_lhs => rw [hD]
      exact q17 (D 0) (Fin.tail D) i.val (by omega)
    rw [List.ofFn_succ (f := pre D)]
    simp only [key]
    rw [show (List.ofFn fun i => D 0 + pre (Fin.tail D) i) =
        (List.ofFn (pre (Fin.tail D))).map (D 0 + ·) from List.map_ofFn.symm,
      q18 (Fin.tail D), ← q16, List.ofFn_succ (f := D), q15, zero_add]
    rfl

lemma q19 (l : List ℤ) (b : ℤ) : ∀ x ∈ l, x ≤ l.foldr max b := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons, le_max_iff]
    rcases List.mem_cons.1 hx with rfl | hx
    · left; exact le_rfl
    · right; exact ih x hx

lemma q20 (l : List ℤ) (b M : ℤ) (hb : b ≤ M) (h : ∀ x ∈ l, x ≤ M) :
    l.foldr max b ≤ M := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons, max_le_iff]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

lemma q21 (l : List ℤ) (b : ℤ) : ∀ x ∈ l, l.foldr min b ≤ x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro x hx
    simp only [List.foldr_cons, min_le_iff]
    rcases List.mem_cons.1 hx with rfl | hx
    · left; exact le_rfl
    · right; exact ih x hx

lemma q22 (l : List ℤ) (b M : ℤ) (hb : M ≤ b) (h : ∀ x ∈ l, M ≤ x) :
    M ≤ l.foldr min b := by
  induction l with
  | nil => simpa using hb
  | cons a l ih =>
    simp only [List.foldr_cons, le_min_iff]
    exact ⟨h a (by simp), ih (fun x hx => h x (by simp [hx]))⟩

lemma q23 {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) : q9 c = lw (List.ofFn c) := by
  unfold q9 lw
  have hmem : ∀ i, c i ∈ List.ofFn c := fun i => by rw [List.mem_ofFn]; exact ⟨i, rfl⟩
  have hmax : univ.sup' univ_nonempty c = (List.ofFn c).foldr max 0 := by
    apply le_antisymm
    · exact Finset.sup'_le _ _ (fun i _ => q19 _ _ (c i) (hmem i))
    · apply q20
      · rw [← h0]; exact Finset.le_sup' c (Finset.mem_univ 0)
      · intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Finset.le_sup' c (Finset.mem_univ i)
  have hmin : univ.inf' univ_nonempty c = (List.ofFn c).foldr min 0 := by
    apply le_antisymm
    · apply q22
      · rw [← h0]; exact Finset.inf'_le c (Finset.mem_univ 0)
      · intro x hx
        rw [List.mem_ofFn] at hx
        obtain ⟨i, rfl⟩ := hx
        exact Finset.inf'_le c (Finset.mem_univ i)
    · exact Finset.le_inf' _ _ (fun i _ => q21 _ _ (c i) (hmem i))
  rw [hmax, hmin]

lemma q24 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    term φ (List.ofFn D) = if Function.Injective (pre D) then φ (wX D) (wY D) else 0 := by
  unfold term wX wY
  rw [← q18, List.map_ofFn, List.map_ofFn,
    q23 (fun i => (pre D i).1) (by simp [pre, preN]),
    q23 (fun i => (pre D i).2) (by simp [pre, preN])]
  by_cases h : Function.Injective (pre D)
  · rw [if_pos (List.nodup_ofFn.2 h), if_pos h]
    rfl
  · rw [if_neg (mt List.nodup_ofFn.1 h), if_neg h]

lemma q25 : moves.Nodup := by decide

lemma q26 {M : Type*} [AddCommMonoid M] (l : List (ℤ × ℤ))
    (g : ℤ × ℤ → List (List (ℤ × ℤ))) (F : List (ℤ × ℤ) → M) :
    ((l.flatMap g).map F).sum = (l.map (fun v => ((g v).map F).sum)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, ih]

lemma q27 {M : Type*} [AddCommMonoid M] : ∀ (m : ℕ) (F : List (ℤ × ℤ) → M),
    ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset), F (List.ofFn D) =
      ((allL m).map F).sum
  | 0, F => by rw [q14]; simp [allL]
  | m + 1, F => by
    rw [q13]
    have e : ∀ v, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        F (List.ofFn (Fin.cons v D : Fin (m + 1) → ℤ × ℤ)) =
          ((allL m).map (fun L => F (v :: L))).sum := by
      intro v
      rw [← q27 m (fun L => F (v :: L))]
      refine Finset.sum_congr rfl (fun D _ => ?_)
      simp [List.ofFn_succ]
    simp only [e]
    rw [List.sum_toFinset _ q25, allL, q26]
    simp [List.map_map, Function.comp_def]

/-- A statistic summed over the self-avoiding sequences, as a list computation. -/
lemma q28 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∑ D ∈ SA, φ (wX D) (wY D) = ((allL 7).map (term φ)).sum := by
  rw [SA, Finset.sum_filter, ← q27]
  exact Finset.sum_congr rfl (fun D _ => (q24 φ D).symm)

/-! ## Depth-first enumeration: only the self-avoiding walks are visited -/

/-- The squares visited after following the moves `L` from the head of `vis`, most recent first. -/
def ext : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | vis, [] => vis
  | vis, v :: L => ext ((vis.headD 0 + v) :: vis) L

/-- The summand of `φ` for the continuation `L` of the visited squares `vis`. -/
def q29 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (vis L : List (ℤ × ℤ)) : M :=
  if (ext vis L).Nodup then
    φ (lw ((ext vis L).map Prod.fst)) (lw ((ext vis L).map Prod.snd)) else 0

/-- Depth-first sum of `φ (w, h)` over the self-avoiding continuations by `m` moves of the visited
squares `vis` (most recent first); a branch stops at its first repeated square. -/
def dfs {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) : ℕ → List (ℤ × ℤ) → M
  | 0, vis => φ (lw (vis.map Prod.fst)) (lw (vis.map Prod.snd))
  | m + 1, vis => (moves.map (fun v =>
      if vis.headD 0 + v ∈ vis then 0 else dfs φ m ((vis.headD 0 + v) :: vis))).sum

lemma q30 : ∀ (vis L : List (ℤ × ℤ)), ∃ l, ext vis L = l ++ vis
  | vis, [] => ⟨[], rfl⟩
  | vis, v :: L => by
    obtain ⟨l, hl⟩ := q30 ((vis.headD 0 + v) :: vis) L
    exact ⟨l ++ [vis.headD 0 + v], by rw [ext, hl, List.append_assoc, List.singleton_append]⟩

lemma q31 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∀ (m : ℕ) (vis : List (ℤ × ℤ)), vis.Nodup → dfs φ m vis = ((allL m).map (q29 φ vis)).sum
  | 0, vis, h => by simp [dfs, allL, q29, ext, h]
  | m + 1, vis, h => by
    rw [dfs, allL, q26]
    simp only [List.map_map, Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro v _
    have e : ∀ L, q29 φ vis (v :: L) = q29 φ ((vis.headD 0 + v) :: vis) L := fun L => rfl
    simp only [e]
    by_cases hm : vis.headD 0 + v ∈ vis
    · rw [if_pos hm]
      symm
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨L, _, rfl⟩ := List.mem_map.1 hx
      unfold q29
      rw [if_neg]
      obtain ⟨l, hl⟩ := q30 ((vis.headD 0 + v) :: vis) L
      rw [hl]
      intro hn
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hm
    · rw [if_neg hm]
      exact q31 φ m _ (List.nodup_cons.2 ⟨hm, h⟩)

lemma q32 : ∀ (p : ℤ × ℤ) (vis L : List (ℤ × ℤ)),
    ext (p :: vis) L = (q15 p L).reverse ++ vis
  | p, vis, [] => by simp [ext, q15]
  | p, vis, v :: L => by
    rw [ext, List.headD_cons, q32 (p + v) (p :: vis) L, q15, List.reverse_cons,
      List.append_assoc]
    rfl

lemma q33 (l : List ℤ) (b : ℤ) : b ≤ l.foldr max b := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans ih (le_max_right _ _)

lemma q34 (l : List ℤ) (b : ℤ) : l.foldr min b ≤ b := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact le_trans (min_le_right _ _) ih

lemma q35 (l : List ℤ) : lw l.reverse = lw l := by
  unfold lw
  have h1 : l.reverse.foldr max 0 = l.foldr max 0 := le_antisymm
    (q20 l.reverse 0 _ (q33 l 0)
      (fun x hx => q19 l 0 x (List.mem_reverse.1 hx)))
    (q20 l 0 _ (q33 l.reverse 0)
      (fun x hx => q19 l.reverse 0 x (List.mem_reverse.2 hx)))
  have h2 : l.reverse.foldr min 0 = l.foldr min 0 := le_antisymm
    (q22 l 0 _ (q34 l.reverse 0)
      (fun x hx => q21 l.reverse 0 x (List.mem_reverse.2 hx)))
    (q22 l.reverse 0 _ (q34 l 0)
      (fun x hx => q21 l 0 x (List.mem_reverse.1 hx)))
  rw [h1, h2]

lemma q36 (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) : lw (l.reverse.map f) = lw (l.map f) := by
  rw [show l.reverse.map f = (l.map f).reverse by simp, q35]

lemma q37 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) :
    term φ L = q29 φ [0] L := by
  unfold term q29
  rw [q32, List.append_nil, q36, q36]
  simp only [List.nodup_reverse]

/-- The least and greatest column and row of `vis` together with the origin. -/
def box (vis : List (ℤ × ℤ)) : ℤ × ℤ × ℤ × ℤ :=
  ((vis.map Prod.fst).foldr min 0, (vis.map Prod.fst).foldr max 0,
    (vis.map Prod.snd).foldr min 0, (vis.map Prod.snd).foldr max 0)

/-- `dfs` with the bounding box `b` of `vis` carried along instead of recomputed at the end. -/
def dfsB {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ℕ → List (ℤ × ℤ) → ℤ × ℤ × ℤ × ℤ → M
  | 0, _, b => φ (b.2.1 - b.1).toNat (b.2.2.2 - b.2.2.1).toNat
  | m + 1, vis, b => (moves.map (fun v =>
      if vis.headD 0 + v ∈ vis then 0 else
        dfsB φ m ((vis.headD 0 + v) :: vis)
          (min (vis.headD 0 + v).1 b.1, max (vis.headD 0 + v).1 b.2.1,
            min (vis.headD 0 + v).2 b.2.2.1, max (vis.headD 0 + v).2 b.2.2.2))).sum

lemma q38 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∀ (m : ℕ) (vis : List (ℤ × ℤ)), dfsB φ m vis (box vis) = dfs φ m vis
  | 0, vis => rfl
  | m + 1, vis => by
    rw [dfsB, dfs]
    congr 1
    apply List.map_congr_left
    intro v _
    split_ifs
    · rfl
    · exact q38 φ m _

/-! ## The same search on natural coordinates with the origin at `(B, B)` -/

/-- A move as the natural numbers to add and to subtract in each coordinate. -/
def q39 (v : ℤ × ℤ) : (ℕ × ℕ) × (ℕ × ℕ) :=
  ((v.1.toNat, v.2.toNat), ((-v.1).toNat, (-v.2).toNat))

def movesN : List ((ℕ × ℕ) × (ℕ × ℕ)) := moves.map q39

/-- One move from `p` in natural coordinates. -/
def q40 (p : ℕ × ℕ) (mv : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (p.1 + mv.1.1 - mv.2.1, p.2 + mv.1.2 - mv.2.2)

/-- `dfsB` in natural coordinates. -/
def dfsN {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B : ℕ) :
    ℕ → List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ → M
  | 0, _, b => φ (b.2.1 - b.1) (b.2.2.2 - b.2.2.1)
  | m + 1, vis, b => (movesN.map (fun mv =>
      if q40 (vis.headD (B, B)) mv ∈ vis then 0 else
        dfsN φ B m (q40 (vis.headD (B, B)) mv :: vis)
          (min (q40 (vis.headD (B, B)) mv).1 b.1, max (q40 (vis.headD (B, B)) mv).1 b.2.1,
            min (q40 (vis.headD (B, B)) mv).2 b.2.2.1,
            max (q40 (vis.headD (B, B)) mv).2 b.2.2.2))).sum

/-- Natural coordinates back to integer coordinates. -/
def q41 (B : ℕ) (p : ℕ × ℕ) : ℤ × ℤ := ((p.1 : ℤ) - B, (p.2 : ℤ) - B)

def q42 (B : ℕ) (b : ℕ × ℕ × ℕ × ℕ) : ℤ × ℤ × ℤ × ℤ :=
  ((b.1 : ℤ) - B, (b.2.1 : ℤ) - B, (b.2.2.1 : ℤ) - B, (b.2.2.2 : ℤ) - B)

lemma q43 (B : ℕ) : Function.Injective (q41 B) := by
  intro p q h
  simp only [q41, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

lemma q44 : ∀ mv ∈ movesN, mv.2.1 ≤ 2 ∧ mv.2.2 ≤ 2 := by decide

lemma q45 (B : ℕ) (p : ℕ × ℕ) (v : ℤ × ℤ) (h1 : (q39 v).2.1 ≤ p.1)
    (h2 : (q39 v).2.2 ≤ p.2) : q41 B (q40 p (q39 v)) = q41 B p + v := by
  obtain ⟨x, y⟩ := v
  obtain ⟨a, c⟩ := p
  simp only [q39, q40, q41] at h1 h2 ⊢
  have ex := Int.toNat_sub_toNat_neg x
  have ey := Int.toNat_sub_toNat_neg y
  refine Prod.ext ?_ ?_
  · show ((a + x.toNat - (-x).toNat : ℕ) : ℤ) - B = ((a : ℤ) - B) + x
    push_cast [Nat.cast_sub (show (-x).toNat ≤ a + x.toNat by omega)]
    linarith
  · show ((c + y.toNat - (-y).toNat : ℕ) : ℤ) - B = ((c : ℤ) - B) + y
    push_cast [Nat.cast_sub (show (-y).toNat ≤ c + y.toNat by omega)]
    linarith

lemma q46 (B : ℕ) (vis : List (ℕ × ℕ)) :
    (vis.map (q41 B)).headD 0 = q41 B (vis.headD (B, B)) := by
  cases vis with
  | nil => ext <;> simp [q41]
  | cons p vis => rfl

lemma q47 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B : ℕ) :
    ∀ (m : ℕ) (vis : List (ℕ × ℕ)) (b : ℕ × ℕ × ℕ × ℕ),
      2 * m ≤ (vis.headD (B, B)).1 → 2 * m ≤ (vis.headD (B, B)).2 → b.1 ≤ b.2.1 →
      b.2.2.1 ≤ b.2.2.2 → dfsN φ B m vis b = dfsB φ m (vis.map (q41 B)) (q42 B b)
  | 0, vis, b, _, _, h3, h4 => by
    have e1 : ((b.2.1 : ℤ) - B - ((b.1 : ℤ) - B)).toNat = b.2.1 - b.1 := by
      rw [show (b.2.1 : ℤ) - B - ((b.1 : ℤ) - B) = ((b.2.1 - b.1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub h3]; ring]
      exact Int.toNat_natCast _
    have e2 : ((b.2.2.2 : ℤ) - B - ((b.2.2.1 : ℤ) - B)).toNat = b.2.2.2 - b.2.2.1 := by
      rw [show (b.2.2.2 : ℤ) - B - ((b.2.2.1 : ℤ) - B) = ((b.2.2.2 - b.2.2.1 : ℕ) : ℤ) by
        push_cast [Nat.cast_sub h4]; ring]
      exact Int.toNat_natCast _
    simp only [dfsN, dfsB, q42]
    rw [e1, e2]
  | m + 1, vis, b, h1, h2, h3, h4 => by
    rw [dfsN, dfsB, movesN, List.map_map]
    congr 1
    apply List.map_congr_left
    intro v hv
    have hle := q44 (q39 v) (List.mem_map_of_mem hv)
    have hs := q45 B (vis.headD (B, B)) v (by omega) (by omega)
    simp only [Function.comp_apply]
    rw [q46, ← hs]
    by_cases hq : q40 (vis.headD (B, B)) (q39 v) ∈ vis
    · rw [if_pos hq, if_pos (List.mem_map_of_mem hq)]
    · rw [if_neg hq, if_neg (fun h => hq ((List.mem_map_of_injective (q43 B)).1 h))]
      have hq1 : (q40 (vis.headD (B, B)) (q39 v)).1 =
          (vis.headD (B, B)).1 + (q39 v).1.1 - (q39 v).2.1 := rfl
      have hq2 : (q40 (vis.headD (B, B)) (q39 v)).2 =
          (vis.headD (B, B)).2 + (q39 v).1.2 - (q39 v).2.2 := rfl
      rw [q47 φ B m _ _ (by simp only [List.headD_cons]; omega)
        (by simp only [List.headD_cons]; omega) (by simp only; omega) (by simp only; omega)]
      simp only [List.map_cons, q42, q41, Nat.cast_min, Nat.cast_max, min_sub_sub_right,
        max_sub_sub_right]

/-! ## The search the kernel evaluates: recursors and `Nat.beq` instead of instances

The kernel's memory grows with the terms it builds; integer pairs compared through the
decidability instances cost about four times as much as natural pairs compared by `Nat.beq`. -/

def memN (q : ℕ × ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun p _ ih => (Nat.beq q.1 p.1 && Nat.beq q.2 p.2) || ih) l

def sumN {M : Type*} [AddCommMonoid M] (f : (ℕ × ℕ) × (ℕ × ℕ) → M)
    (l : List ((ℕ × ℕ) × (ℕ × ℕ))) : M :=
  List.rec 0 (fun v _ ih => f v + ih) l

def minN (a b : ℕ) : ℕ := bif Nat.ble a b then a else b

def maxN (a b : ℕ) : ℕ := bif Nat.ble a b then b else a

/-- `dfsN` by the recursors. -/
def q48 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B m : ℕ) :
    List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ → M :=
  Nat.rec (motive := fun _ => List (ℕ × ℕ) → ℕ × ℕ × ℕ × ℕ → M)
    (fun _ b => φ (b.2.1 - b.1) (b.2.2.2 - b.2.2.1))
    (fun _ ih vis b => sumN (fun mv =>
      bif memN (q40 (vis.headD (B, B)) mv) vis then 0 else
        ih (q40 (vis.headD (B, B)) mv :: vis)
          (minN (q40 (vis.headD (B, B)) mv).1 b.1, maxN (q40 (vis.headD (B, B)) mv).1 b.2.1,
            minN (q40 (vis.headD (B, B)) mv).2 b.2.2.1,
            maxN (q40 (vis.headD (B, B)) mv).2 b.2.2.2)) movesN)
    m

lemma q49 {M : Type*} [AddCommMonoid M] (f : (ℕ × ℕ) × (ℕ × ℕ) → M) :
    ∀ l : List ((ℕ × ℕ) × (ℕ × ℕ)), sumN f l = (l.map f).sum
  | [] => rfl
  | v :: l => by
    show f v + sumN f l = (List.map f (v :: l)).sum
    rw [q49 f l, List.map_cons, List.sum_cons]

lemma q50 (q : ℕ × ℕ) : ∀ l : List (ℕ × ℕ), memN q l = decide (q ∈ l)
  | [] => by simp [memN]
  | p :: l => by
    show ((Nat.beq q.1 p.1 && Nat.beq q.2 p.2) || memN q l) = decide (q ∈ p :: l)
    rw [q50 q l]
    apply Bool.eq_iff_iff.2
    simp [Prod.ext_iff]

lemma q51 (a b : ℕ) : minN a b = min a b := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
    simp only [minN, h, cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [minN, h, cond_true]
    omega

lemma q52 (a b : ℕ) : maxN a b = max a b := by
  cases h : Nat.ble a b
  · have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq_true_of_le hle] at h; exact Bool.noConfusion h
    simp only [maxN, h, cond_false]
    omega
  · have := Nat.le_of_ble_eq_true h
    simp only [maxN, h, cond_true]
    omega

lemma q53 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B m : ℕ) (vis : List (ℕ × ℕ))
    (b : ℕ × ℕ × ℕ × ℕ) : q48 φ B (m + 1) vis b = sumN (fun mv =>
      bif memN (q40 (vis.headD (B, B)) mv) vis then 0 else
        q48 φ B m (q40 (vis.headD (B, B)) mv :: vis)
          (minN (q40 (vis.headD (B, B)) mv).1 b.1, maxN (q40 (vis.headD (B, B)) mv).1 b.2.1,
            minN (q40 (vis.headD (B, B)) mv).2 b.2.2.1,
            maxN (q40 (vis.headD (B, B)) mv).2 b.2.2.2)) movesN := rfl

lemma q54 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (B : ℕ) :
    ∀ (m : ℕ) (vis : List (ℕ × ℕ)) (b : ℕ × ℕ × ℕ × ℕ), q48 φ B m vis b = dfsN φ B m vis b
  | 0, vis, b => rfl
  | m + 1, vis, b => by
    rw [q53, q49, dfsN]
    congr 1
    apply List.map_congr_left
    intro mv _
    simp only [q50, q51, q52, Bool.cond_decide]
    split_ifs
    · rfl
    · exact q54 φ B m _ _

/-- The sum over the move lists, as the search that the kernel evaluates. -/
lemma q55 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (m : ℕ) :
    ((allL m).map (term φ)).sum =
      q48 φ (2 * m) m [(2 * m, 2 * m)] (2 * m, 2 * m, 2 * m, 2 * m) := by
  rw [q54, q47 φ (2 * m) m _ _ le_rfl le_rfl le_rfl le_rfl]
  have e1 : [(2 * m, 2 * m)].map (q41 (2 * m)) = [0] := by simp [q41]
  have e2 : q42 (2 * m) (2 * m, 2 * m, 2 * m, 2 * m) = box [0] := by simp [q42, box]
  rw [e1, e2, q38, q31 φ m [0] (List.nodup_singleton _)]
  congr 1
  exact List.map_congr_left (fun L _ => q37 φ L)

/-! The statistics packed into one natural number for the kernel, one base 2^64 q64 each:
the count, the sums of w + h and w h, the number of walks wider than the bound, and the
q89 values. The widths are at most four per move, which keeps every q64 below the base. -/

lemma q56 : ∀ v ∈ moves, |v.1| ≤ 2 ∧ |v.2| ≤ 2 := by decide

lemma q57 {m : ℕ} (D : Fin m → ℤ × ℤ) (hD : ∀ i, D i ∈ moves) :
    ∀ i : ℕ, |(preN D i).1| ≤ 2 * (i : ℤ) ∧ |(preN D i).2| ≤ 2 * (i : ℤ)
  | 0 => by simp [preN]
  | i + 1 => by
    obtain ⟨ih1, ih2⟩ := q57 D hD i
    have hd : |(if h : i < m then D ⟨i, h⟩ else (0 : ℤ × ℤ)).1| ≤ 2 ∧
        |(if h : i < m then D ⟨i, h⟩ else (0 : ℤ × ℤ)).2| ≤ 2 := by
      split_ifs with h
      · exact q56 _ (hD _)
      · simp
    obtain ⟨hd1, hd2⟩ := hd
    have e : preN D (i + 1) = preN D i + (if h : i < m then D ⟨i, h⟩ else 0) := rfl
    rw [e, Prod.fst_add, Prod.snd_add]
    rw [abs_le] at ih1 ih2 hd1 hd2
    push_cast
    exact ⟨abs_le.2 ⟨by linarith [ih1.1, hd1.1], by linarith [ih1.2, hd1.2]⟩,
      abs_le.2 ⟨by linarith [ih2.1, hd2.1], by linarith [ih2.2, hd2.2]⟩⟩

lemma q58 {m : ℕ} (c : Fin (m + 1) → ℤ) (W : ℕ) (h : ∀ i, |c i| ≤ W) :
    q9 c ≤ 2 * W := by
  unfold q9
  have h1 : univ.sup' univ_nonempty c ≤ W := Finset.sup'_le _ _ (fun i _ => (abs_le.1 (h i)).2)
  have h2 : -(W : ℤ) ≤ univ.inf' univ_nonempty c :=
    Finset.le_inf' _ _ (fun i _ => (abs_le.1 (h i)).1)
  omega

lemma q59 {D : Fin 7 → ℤ × ℤ} (hD : D ∈ SA) : ∀ i, D i ∈ moves := fun i =>
  List.mem_toFinset.1 (Fintype.mem_piFinset.1 (Finset.mem_filter.1 hD).1 i)

lemma q60 (D : Fin 7 → ℤ × ℤ) (hD : D ∈ SA) : wX D ≤ 28 ∧ wY D ≤ 28 := by
  have hb := q57 D (q59 hD)
  have hi : ∀ i : Fin (7 + 1), (i.val : ℤ) ≤ 7 := fun i => by
    exact_mod_cast Nat.lt_succ_iff.1 i.isLt
  constructor
  · have := q58 (fun i : Fin (7 + 1) => (pre D i).1) 14 (fun i => by
      have h1 := (hb i.val).1
      have h2 := hi i
      show |(preN D i.val).1| ≤ ((14 : ℕ) : ℤ)
      push_cast
      linarith)
    unfold wX
    omega
  · have := q58 (fun i : Fin (7 + 1) => (pre D i).2) 14 (fun i => by
      have h1 := (hb i.val).2
      have h2 := hi i
      show |(preN D i.val).2| ≤ ((14 : ℕ) : ℤ)
      push_cast
      linarith)
    unfold wY
    omega

lemma q61 : SA.card ≤ 4 ^ 7 := by
  calc SA.card ≤ (Fintype.piFinset (fun _ : Fin 7 => moves.toFinset)).card :=
        Finset.card_filter_le _ _
    _ = 4 ^ 7 := by
      rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        List.toFinset_card_of_nodup q25]
      rfl

lemma q62 {f : (Fin 7 → ℤ × ℤ) → ℕ} {c : ℕ} (h : ∀ D ∈ SA, f D ≤ c)
    (hc : 4 ^ 7 * c < 18446744073709551616) : ∑ D ∈ SA, f D < 18446744073709551616 :=
  calc ∑ D ∈ SA, f D ≤ ∑ _D ∈ SA, c := Finset.sum_le_sum h
    _ = SA.card * c := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 4 ^ 7 * c := Nat.mul_le_mul_right _ q61
    _ < 18446744073709551616 := hc

/-- A q64 in front of the others. -/
def pk (a x : ℕ) : ℕ := a + 18446744073709551616 * x

lemma q63 {α : Type*} (s : Finset α) (f g : α → ℕ) :
    ∑ x ∈ s, pk (f x) (g x) = pk (∑ x ∈ s, f x) (∑ x ∈ s, g x) := by
  simp only [pk, Finset.sum_add_distrib, Finset.mul_sum]

lemma q64 {a x N : ℕ} (ha : a < 18446744073709551616) (h : pk a x = N) :
    a = N % 18446744073709551616 ∧ x = N / 18446744073709551616 := by
  unfold pk at h
  subst h
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
  · rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt ha, zero_add]

def enc (w h : ℕ) : ℕ :=
  pk (1) (pk (w + h) (pk (w * h) (pk (if 14 < w ∨ 14 < h then 1 else 0) (pk ((1 - w) * (1 - h)) (pk ((2 - w) * (2 - h)) (pk ((3 - w) * (3 - h)) (pk ((4 - w) * (4 - h)) (pk ((5 - w) * (5 - h)) (pk ((6 - w) * (6 - h)) (pk ((7 - w) * (7 - h)) (pk ((8 - w) * (8 - h)) (pk ((9 - w) * (9 - h)) (pk ((10 - w) * (10 - h)) (pk ((11 - w) * (11 - h)) (pk ((12 - w) * (12 - h)) (((13 - w) * (13 - h))))))))))))))))))

lemma encs : ∑ D ∈ SA, enc (wX D) (wY D) = 140355251043002286965122992127449880118477979272314032019888457374886177751068405494838366390831455267591283601209615207346950426265155428670524233295421803251362071482821270716927572489460318165675557264027653306906330197073379386449473616722793874292855456798467640054848435734290058738955808018669471759413028502 := by
  rw [q28, q55]
  decide +kernel

lemma bnd0 : ∑ D ∈ SA, (1) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    norm_num)
    (by norm_num)

lemma bnd1 : ∑ D ∈ SA, (wX D + wY D) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    omega)
    (by norm_num)

lemma bnd2 : ∑ D ∈ SA, (wX D * wY D) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul hw hh).trans (by norm_num))
    (by norm_num)

lemma bnd3 : ∑ D ∈ SA, (if 14 < wX D ∨ 14 < wY D then 1 else 0) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    split_ifs <;> norm_num)
    (by norm_num)

lemma bnd4 : ∑ D ∈ SA, ((1 - wX D) * (1 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 1 _) (Nat.sub_le 1 _)).trans (by norm_num))
    (by norm_num)

lemma bnd5 : ∑ D ∈ SA, ((2 - wX D) * (2 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 2 _) (Nat.sub_le 2 _)).trans (by norm_num))
    (by norm_num)

lemma bnd6 : ∑ D ∈ SA, ((3 - wX D) * (3 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 3 _) (Nat.sub_le 3 _)).trans (by norm_num))
    (by norm_num)

lemma bnd7 : ∑ D ∈ SA, ((4 - wX D) * (4 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 4 _) (Nat.sub_le 4 _)).trans (by norm_num))
    (by norm_num)

lemma bnd8 : ∑ D ∈ SA, ((5 - wX D) * (5 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 5 _) (Nat.sub_le 5 _)).trans (by norm_num))
    (by norm_num)

lemma bnd9 : ∑ D ∈ SA, ((6 - wX D) * (6 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 6 _) (Nat.sub_le 6 _)).trans (by norm_num))
    (by norm_num)

lemma q65 : ∑ D ∈ SA, ((7 - wX D) * (7 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 7 _) (Nat.sub_le 7 _)).trans (by norm_num))
    (by norm_num)

lemma q66 : ∑ D ∈ SA, ((8 - wX D) * (8 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 8 _) (Nat.sub_le 8 _)).trans (by norm_num))
    (by norm_num)

lemma q67 : ∑ D ∈ SA, ((9 - wX D) * (9 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 9 _) (Nat.sub_le 9 _)).trans (by norm_num))
    (by norm_num)

lemma q68 : ∑ D ∈ SA, ((10 - wX D) * (10 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 10 _) (Nat.sub_le 10 _)).trans (by norm_num))
    (by norm_num)

lemma q69 : ∑ D ∈ SA, ((11 - wX D) * (11 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 11 _) (Nat.sub_le 11 _)).trans (by norm_num))
    (by norm_num)

lemma q70 : ∑ D ∈ SA, ((12 - wX D) * (12 - wY D)) < 18446744073709551616 :=
  q62 (c := 784) (fun D hD => by
    obtain ⟨hw, hh⟩ := q60 D hD
    exact (Nat.mul_le_mul (Nat.sub_le 12 _) (Nat.sub_le 12 _)).trans (by norm_num))
    (by norm_num)

lemma digits :
    ∑ D ∈ SA, (1) = 9878 ∧
    ∑ D ∈ SA, (wX D + wY D) = 79388 ∧
    ∑ D ∈ SA, (wX D * wY D) = 143388 ∧
    ∑ D ∈ SA, (if 14 < wX D ∨ 14 < wY D then 1 else 0) = 0 ∧
    ∑ D ∈ SA, ((1 - wX D) * (1 - wY D)) = 0 ∧
    ∑ D ∈ SA, ((2 - wX D) * (2 - wY D)) = 0 ∧
    ∑ D ∈ SA, ((3 - wX D) * (3 - wY D)) = 72 ∧
    ∑ D ∈ SA, ((4 - wX D) * (4 - wY D)) = 2028 ∧
    ∑ D ∈ SA, ((5 - wX D) * (5 - wY D)) = 12778 ∧
    ∑ D ∈ SA, ((6 - wX D) * (6 - wY D)) = 37124 ∧
    ∑ D ∈ SA, ((7 - wX D) * (7 - wY D)) = 81362 ∧
    ∑ D ∈ SA, ((8 - wX D) * (8 - wY D)) = 145100 ∧
    ∑ D ∈ SA, ((9 - wX D) * (9 - wY D)) = 231552 ∧
    ∑ D ∈ SA, ((10 - wX D) * (10 - wY D)) = 338044 ∧
    ∑ D ∈ SA, ((11 - wX D) * (11 - wY D)) = 465734 ∧
    ∑ D ∈ SA, ((12 - wX D) * (12 - wY D)) = 613212 ∧
    ∑ D ∈ SA, ((13 - wX D) * (13 - wY D)) = 780752 := by
  have h0 := encs
  simp only [enc, q63] at h0
  obtain ⟨e0, h1⟩ := q64 bnd0 h0
  rw [show (140355251043002286965122992127449880118477979272314032019888457374886177751068405494838366390831455267591283601209615207346950426265155428670524233295421803251362071482821270716927572489460318165675557264027653306906330197073379386449473616722793874292855456798467640054848435734290058738955808018669471759413028502 % 18446744073709551616 : ℕ) = 9878 by norm_num] at e0
  rw [show (140355251043002286965122992127449880118477979272314032019888457374886177751068405494838366390831455267591283601209615207346950426265155428670524233295421803251362071482821270716927572489460318165675557264027653306906330197073379386449473616722793874292855456798467640054848435734290058738955808018669471759413028502 / 18446744073709551616 : ℕ) = 7608673405028572082308020552125092581152784966986811315515910706117746085121330542669520601214780022012291343480942232331540668635570293005302368126583376347496960486329756045115168123185089397090693296746400097337088179909573962660360950606744567407353311118675873433506880201369495269462324764 by norm_num] at h1
  obtain ⟨e1, h2⟩ := q64 bnd1 h1
  rw [show (7608673405028572082308020552125092581152784966986811315515910706117746085121330542669520601214780022012291343480942232331540668635570293005302368126583376347496960486329756045115168123185089397090693296746400097337088179909573962660360950606744567407353311118675873433506880201369495269462324764 % 18446744073709551616 : ℕ) = 79388 by norm_num] at e1
  rw [show (7608673405028572082308020552125092581152784966986811315515910706117746085121330542669520601214780022012291343480942232331540668635570293005302368126583376347496960486329756045115168123185089397090693296746400097337088179909573962660360950606744567407353311118675873433506880201369495269462324764 / 18446744073709551616 : ℕ) = 412467011773232912437643711302796041483610199292090144080253163946409656406905073104713006067124004563683074282460097534989694979225222885188017689285043724487095388727209276813910974762596931794477193722542681944873153892680191107717387934244956482695757976027590022133854236 by norm_num] at h2
  obtain ⟨e2, h3⟩ := q64 bnd2 h2
  rw [show (412467011773232912437643711302796041483610199292090144080253163946409656406905073104713006067124004563683074282460097534989694979225222885188017689285043724487095388727209276813910974762596931794477193722542681944873153892680191107717387934244956482695757976027590022133854236 % 18446744073709551616 : ℕ) = 143388 by norm_num] at e2
  rw [show (412467011773232912437643711302796041483610199292090144080253163946409656406905073104713006067124004563683074282460097534989694979225222885188017689285043724487095388727209276813910974762596931794477193722542681944873153892680191107717387934244956482695757976027590022133854236 / 18446744073709551616 : ℕ) = 22359881512157162911224397118200399828887752498373197103574540634896887785480381363946228156360006883813893021004933714335947914261783593604461435594001090365303079962817373559846031233022598872258964425012194734243020052728595455295305208494932043002544128 by norm_num] at h3
  obtain ⟨e3, h4⟩ := q64 bnd3 h3
  rw [show (22359881512157162911224397118200399828887752498373197103574540634896887785480381363946228156360006883813893021004933714335947914261783593604461435594001090365303079962817373559846031233022598872258964425012194734243020052728595455295305208494932043002544128 % 18446744073709551616 : ℕ) = 0 by norm_num] at e3
  rw [show (22359881512157162911224397118200399828887752498373197103574540634896887785480381363946228156360006883813893021004933714335947914261783593604461435594001090365303079962817373559846031233022598872258964425012194734243020052728595455295305208494932043002544128 / 18446744073709551616 : ℕ) = 1212131605599963102587045288879440294466005345563473799356230672306460992460507560027279574052256850973080798590527128478011539004581433899807411708042053633530915014781472814178028267528754541925728180146225122513170506257805192313438208 by norm_num] at h4
  obtain ⟨e4, h5⟩ := q64 bnd4 h4
  rw [show (1212131605599963102587045288879440294466005345563473799356230672306460992460507560027279574052256850973080798590527128478011539004581433899807411708042053633530915014781472814178028267528754541925728180146225122513170506257805192313438208 % 18446744073709551616 : ℕ) = 0 by norm_num] at e4
  rw [show (1212131605599963102587045288879440294466005345563473799356230672306460992460507560027279574052256850973080798590527128478011539004581433899807411708042053633530915014781472814178028267528754541925728180146225122513170506257805192313438208 / 18446744073709551616 : ℕ) = 65709786006491131403204420664628161028700722727615140105407121935658838082756317505125365720808743365455263228589546870245693608267953752676320017041812104968414265056127601399612077615527936233460688848720286437081088 by norm_num] at h5
  obtain ⟨e5, h6⟩ := q64 bnd5 h5
  rw [show (65709786006491131403204420664628161028700722727615140105407121935658838082756317505125365720808743365455263228589546870245693608267953752676320017041812104968414265056127601399612077615527936233460688848720286437081088 % 18446744073709551616 : ℕ) = 0 by norm_num] at e5
  rw [show (65709786006491131403204420664628161028700722727615140105407121935658838082756317505125365720808743365455263228589546870245693608267953752676320017041812104968414265056127601399612077615527936233460688848720286437081088 / 18446744073709551616 : ℕ) = 3562134637089764161496197983641839230039591287429271441133207394008177385801945175813842390340329593524793277785038778963894743574645972794432900268146426556626741073356668440086851254245625687965768 by norm_num] at h6
  obtain ⟨e6, h7⟩ := q64 bnd6 h6
  rw [show (3562134637089764161496197983641839230039591287429271441133207394008177385801945175813842390340329593524793277785038778963894743574645972794432900268146426556626741073356668440086851254245625687965768 % 18446744073709551616 : ℕ) = 72 by norm_num] at e6
  rw [show (3562134637089764161496197983641839230039591287429271441133207394008177385801945175813842390340329593524793277785038778963894743574645972794432900268146426556626741073356668440086851254245625687965768 / 18446744073709551616 : ℕ) = 193103705610929311185027293007467542767271371597090239931684854430344362903449577970366483021620769215762388489707298143800898755479700675100805893797492312169750240916081347659756 by norm_num] at h7
  obtain ⟨e7, h8⟩ := q64 bnd7 h7
  rw [show (193103705610929311185027293007467542767271371597090239931684854430344362903449577970366483021620769215762388489707298143800898755479700675100805893797492312169750240916081347659756 % 18446744073709551616 : ℕ) = 2028 by norm_num] at e7
  rw [show (193103705610929311185027293007467542767271371597090239931684854430344362903449577970366483021620769215762388489707298143800898755479700675100805893797492312169750240916081347659756 / 18446744073709551616 : ℕ) = 10468172856918542571132325393201968468307652627995642937346664794442017526349130079148853554638161768978619065555412300991575968495025671963112909627158985454058 by norm_num] at h8
  obtain ⟨e8, h9⟩ := q64 bnd8 h8
  rw [show (10468172856918542571132325393201968468307652627995642937346664794442017526349130079148853554638161768978619065555412300991575968495025671963112909627158985454058 % 18446744073709551616 : ℕ) = 12778 by norm_num] at e8
  rw [show (10468172856918542571132325393201968468307652627995642937346664794442017526349130079148853554638161768978619065555412300991575968495025671963112909627158985454058 / 18446744073709551616 : ℕ) = 567480787671243671034327444679878767593389056163421805045887898928518452455767159421307205238800822206700773598167926458473492675373045944580 by norm_num] at h9
  obtain ⟨e9, h10⟩ := q64 bnd9 h9
  rw [show (567480787671243671034327444679878767593389056163421805045887898928518452455767159421307205238800822206700773598167926458473492675373045944580 % 18446744073709551616 : ℕ) = 37124 by norm_num] at e9
  rw [show (567480787671243671034327444679878767593389056163421805045887898928518452455767159421307205238800822206700773598167926458473492675373045944580 / 18446744073709551616 : ℕ) = 30763195141847382435255097998538459879043160958266934029155242963226096832093099199399461741500718000365611993594020838866 by norm_num] at h10
  obtain ⟨e10, h11⟩ := q64 q65 h10
  rw [show (30763195141847382435255097998538459879043160958266934029155242963226096832093099199399461741500718000365611993594020838866 % 18446744073709551616 : ℕ) = 81362 by norm_num] at e10
  rw [show (30763195141847382435255097998538459879043160958266934029155242963226096832093099199399461741500718000365611993594020838866 / 18446744073709551616 : ℕ) = 1667676150269322388721083085760683291411293031797777473171191351190872097931034833513038554249868490444 by norm_num] at h11
  obtain ⟨e11, h12⟩ := q64 q66 h11
  rw [show (1667676150269322388721083085760683291411293031797777473171191351190872097931034833513038554249868490444 % 18446744073709551616 : ℕ) = 145100 by norm_num] at e11
  rw [show (1667676150269322388721083085760683291411293031797777473171191351190872097931034833513038554249868490444 / 18446744073709551616 : ℕ) = 90404905256213094213193087796863038716968000239327777547634432336728151532222253184 by norm_num] at h12
  obtain ⟨e12, h13⟩ := q64 q67 h12
  rw [show (90404905256213094213193087796863038716968000239327777547634432336728151532222253184 % 18446744073709551616 : ℕ) = 231552 by norm_num] at e12
  rw [show (90404905256213094213193087796863038716968000239327777547634432336728151532222253184 / 18446744073709551616 : ℕ) = 4900859734106621779934985494532554486770640363653058366808598652 by norm_num] at h13
  obtain ⟨e13, h14⟩ := q64 q68 h13
  rw [show (4900859734106621779934985494532554486770640363653058366808598652 % 18446744073709551616 : ℕ) = 338044 by norm_num] at e13
  rw [show (4900859734106621779934985494532554486770640363653058366808598652 / 18446744073709551616 : ℕ) = 265676138538256547237268416328495476196711238 by norm_num] at h14
  obtain ⟨e14, h15⟩ := q64 q69 h14
  rw [show (265676138538256547237268416328495476196711238 % 18446744073709551616 : ℕ) = 465734 by norm_num] at e14
  rw [show (265676138538256547237268416328495476196711238 / 18446744073709551616 : ℕ) = 14402332329036879843908444 by norm_num] at h15
  obtain ⟨e15, h16⟩ := q64 q70 h15
  rw [show (14402332329036879843908444 % 18446744073709551616 : ℕ) = 613212 by norm_num] at e15
  rw [show (14402332329036879843908444 / 18446744073709551616 : ℕ) = 780752 by norm_num] at h16
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, h16⟩

lemma q71 : SA.card = 9878 := by
  have h := digits.1
  rw [Finset.card_eq_sum_ones]
  exact h

lemma q72 : ∑ D ∈ SA, (wX D + wY D) = 79388 := by
  have h := digits.2.1
  exact h

lemma q73 : ∑ D ∈ SA, wX D * wY D = 143388 := by
  have h := digits.2.2.1
  exact h

lemma q74 : ∀ D ∈ SA, wX D ≤ 14 ∧ wY D ≤ 14 := by
  have h : ∑ D ∈ SA, (if 14 < wX D ∨ 14 < wY D then 1 else 0) = 0 := by
    have h := digits.2.2.2.1
    exact h
  intro D hD
  have := (Finset.sum_eq_zero_iff.1 h) D hD
  by_cases hc : 14 < wX D ∨ 14 < wY D
  · rw [if_pos hc] at this; exact absurd this one_ne_zero
  · omega

/-- The q75, for n ≥ 14. -/
theorem q75 (n : ℕ) (hn : 14 ≤ n) : (a n : ℤ) = 9878 * n ^ 2 - 79388 * n + 143388 := by
  rw [q12, Nat.cast_sum]
  have e : ∀ D ∈ SA, (((n - wX D) * (n - wY D) : ℕ) : ℤ) =
      (n : ℤ) ^ 2 - ((wX D + wY D : ℕ) : ℤ) * n + ((wX D * wY D : ℕ) : ℤ) := by
    intro D hD
    have := q74 D hD
    push_cast [Nat.cast_sub (show wX D ≤ n by omega), Nat.cast_sub (show wY D ≤ n by omega)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_mul, q71]
  have h1 : ∑ D ∈ SA, ((wX D + wY D : ℕ) : ℤ) = 79388 := by exact_mod_cast q72
  have h2 : ∑ D ∈ SA, ((wX D * wY D : ℕ) : ℤ) = 143388 := by exact_mod_cast q73
  rw [h1, h2]
  simp

/-- The values below the q75 range, computed in the kernel. -/
lemma q76 : a 1 = 0 := by
  have h := digits.2.2.2.2.1
  rw [q12]
  exact h

lemma q77 : a 2 = 0 := by
  have h := digits.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q78 : a 3 = 72 := by
  have h := digits.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q79 : a 4 = 2028 := by
  have h := digits.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q80 : a 5 = 12778 := by
  have h := digits.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q81 : a 6 = 37124 := by
  have h := digits.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q82 : a 7 = 81362 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q83 : a 8 = 145100 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q84 : a 9 = 231552 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q85 : a 10 = 338044 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q86 : a 11 = 465734 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q87 : a 12 = 613212 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [q12]
  exact h

lemma q88 : a 13 = 780752 := by
  have h := digits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  rw [q12]
  exact h

theorem q89 : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 72 ∧ a 4 = 2028 ∧ a 5 = 12778 ∧ a 6 = 37124 ∧ a 7 = 81362 ∧ a 8 = 145100 ∧ a 9 = 231552 ∧ a 10 = 338044 ∧ a 11 = 465734 ∧ a 12 = 613212 ∧ a 13 = 780752 :=
  ⟨q76, q77, q78, q79, q80, q81, q82, q83, q84, q85, q86, q87, q88⟩

theorem q90 : a 0 = 0 := by
  rw [q12]
  apply Finset.sum_eq_zero
  intro D _
  simp

theorem vals : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 0 ∧ (a 3 : ℤ) = 72 ∧ (a 4 : ℤ) = 2028 ∧ (a 5 : ℤ) = 12778 ∧ (a 6 : ℤ) = 37124 ∧ (a 7 : ℤ) = 81362 ∧ (a 8 : ℤ) = 145100 ∧ (a 9 : ℤ) = 231552 ∧ (a 10 : ℤ) = 338044 ∧ (a 11 : ℤ) = 465734 ∧ (a 12 : ℤ) = 613212 ∧ (a 13 : ℤ) = 780752 ∧ (a 14 : ℤ) = 968044 ∧ (a 15 : ℤ) = 1175118 ∧ (a 16 : ℤ) = 1401948 ∧ (a 17 : ℤ) = 1648534 := by
  obtain ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, s12, s13⟩ := q89
  exact ⟨by rw [q90]; norm_num,
    by rw [s1]; norm_num,
    by rw [s2]; norm_num,
    by rw [s3]; norm_num,
    by rw [s4]; norm_num,
    by rw [s5]; norm_num,
    by rw [s6]; norm_num,
    by rw [s7]; norm_num,
    by rw [s8]; norm_num,
    by rw [s9]; norm_num,
    by rw [s10]; norm_num,
    by rw [s11]; norm_num,
    by rw [s12]; norm_num,
    by rw [s13]; norm_num,
    by rw [q75 14 (by norm_num)]; norm_num,
    by rw [q75 15 (by norm_num)]; norm_num,
    by rw [q75 16 (by norm_num)]; norm_num,
    by rw [q75 17 (by norm_num)]; norm_num⟩

/-- Hardin's empirical q75, for n > 13. -/
theorem q91 (n : ℕ) (hn : 13 < n) : (a n : ℤ) = 9878 * n ^ 2 - 79388 * n + 143388 := by
  exact q75 n (by omega)

/-- Barker's q92, for n > 16. -/
theorem q92 (n : ℕ) (hn : 16 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rcases Nat.lt_or_ge n 17 with h | h
  · omega
  rw [q75 n (by omega), q75 (n - 1) (by omega), q75 (n - 2) (by omega),
    q75 (n - 3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

open PowerSeries in
/-- Barker's g.f., with a(0) = 0 for the empty board. -/
theorem gf : mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 2 * X ^ 3 * (36 + 906 * X + 3455 * X ^ 2 + 2401 * X ^ 3 + 3148 * X ^ 4 - 196 * X ^ 5 + 1607 * X ^ 6 - 1337 * X ^ 7 + 579 * X ^ 8 - 705 * X ^ 9 + 137 * X ^ 10 - 155 * X ^ 11 + 15 * X ^ 12 - 13 * X ^ 13) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17⟩ := vals
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
  have hD : A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 := by
    rw [h3]; ring
  have hN : (2 * X ^ 3 * (36 + 906 * X + 3455 * X ^ 2 + 2401 * X ^ 3 + 3148 * X ^ 4 - 196 * X ^ 5 + 1607 * X ^ 6 - 1337 * X ^ 7 + 579 * X ^ 8 - 705 * X ^ 9 + 137 * X ^ 10 - 155 * X ^ 11 + 15 * X ^ 12 - 13 * X ^ 13) : PowerSeries ℤ) =
      C 72 * X ^ 3 + C 1812 * X ^ 4 + C 6910 * X ^ 5 + C 4802 * X ^ 6 + C 6296 * X ^ 7 - C 392 * X ^ 8 + C 3214 * X ^ 9 - C 2674 * X ^ 10 + C 1158 * X ^ 11 - C 1410 * X ^ 12 + C 274 * X ^ 13 - C 310 * X ^ 14 + C 30 * X ^ 15 - C 26 * X ^ 16 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 18 with h | h
  · interval_cases n <;>
      simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, coeff_C, pow_zero, Nat.zero_le, Nat.sub_zero, Nat.sub_self, if_true, if_false] <;> norm_num
  · have hq : (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
      rw [q75 n (by omega), q75 (n - 1) (by omega), q75 (n - 2) (by omega),
        q75 (n - 3) (by omega)]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega)]
      ring
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show n ≠ 3 by omega, show 3 ≤ n by omega, show n - 3 ≠ 0 by omega, show n ≠ 4 by omega, show 4 ≤ n by omega, show n - 4 ≠ 0 by omega, show n ≠ 5 by omega, show 5 ≤ n by omega, show n - 5 ≠ 0 by omega, show n ≠ 6 by omega, show 6 ≤ n by omega, show n - 6 ≠ 0 by omega, show n ≠ 7 by omega, show 7 ≤ n by omega, show n - 7 ≠ 0 by omega, show n ≠ 8 by omega, show 8 ≤ n by omega, show n - 8 ≠ 0 by omega, show n ≠ 9 by omega, show 9 ≤ n by omega, show n - 9 ≠ 0 by omega, show n ≠ 10 by omega, show 10 ≤ n by omega, show n - 10 ≠ 0 by omega, show n ≠ 11 by omega, show 11 ≤ n by omega, show n - 11 ≠ 0 by omega, show n ≠ 12 by omega, show 12 ≤ n by omega, show n - 12 ≠ 0 by omega, show n ≠ 13 by omega, show 13 ≤ n by omega, show n - 13 ≠ 0 by omega, show n ≠ 14 by omega, show 14 ≤ n by omega, show n - 14 ≠ 0 by omega, show n ≠ 15 by omega, show 15 ≤ n by omega, show n - 15 ≠ 0 by omega, show n ≠ 16 by omega, show 16 ≤ n by omega, show n - 16 ≠ 0 by omega, coeff_C, if_true, if_false]
    linear_combination hq

/-- Controls: the entry's terms a(1..13). -/
theorem conjecture :
    (∀ n : ℕ, 13 < n → (a n : ℤ) = 9878 * n ^ 2 - 79388 * n + 143388) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - PowerSeries.X) ^ 3 = 2 * PowerSeries.X ^ 3 * (36 + 906 * PowerSeries.X + 3455 * PowerSeries.X ^ 2 + 2401 * PowerSeries.X ^ 3 + 3148 * PowerSeries.X ^ 4 - 196 * PowerSeries.X ^ 5 + 1607 * PowerSeries.X ^ 6 - 1337 * PowerSeries.X ^ 7 + 579 * PowerSeries.X ^ 8 - 705 * PowerSeries.X ^ 9 + 137 * PowerSeries.X ^ 10 - 155 * PowerSeries.X ^ 11 + 15 * PowerSeries.X ^ 12 - 13 * PowerSeries.X ^ 13) ∧
    (∀ n : ℕ, 16 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) :=
  ⟨q91, gf, q92⟩

end OMA.S_oeis_a187303

theorem OMA.solution : type_of% @OMA.S_oeis_a187303.main :=
  OMA.S_oeis_a187303.conjecture
