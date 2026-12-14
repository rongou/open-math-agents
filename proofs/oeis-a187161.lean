import OMAStatements.S_oeis_a187161

namespace OMA.S_oeis_a187161

open Finset

/-! ## Tours as a starting square and a displacement sequence -/

/-- Prefix sums of a displacement sequence. -/
def q0 {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => 0
  | i + 1 => q0 D i + (if h : i < m then D ⟨i, h⟩ else 0)

def q1 {m : ℕ} (D : Fin m → ℤ × ℤ) (i : Fin (m + 1)) : ℤ × ℤ := q0 D i.val

/-- The displacements of a walk. -/
def q2 {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (j : Fin m) : ℤ × ℤ :=
  toZ (p j.succ) - toZ (p j.castSucc)

lemma q3 {n : ℕ} {q q' : Fin n × Fin n} (h : toZ q = toZ q') : q = q' := by
  simpa [toZ, Prod.ext_iff, Fin.ext_iff] using h

lemma q4 {m : ℕ} (D : Fin m → ℤ × ℤ) (j : Fin m) : q1 D j.succ = q1 D j.castSucc + D j := by
  simp [q1, q0]

lemma q5 {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) (i : Fin (m + 1)) :
    toZ (p i) = toZ (p 0) + q1 (q2 p) i := by
  induction i using Fin.induction with
  | zero => simp [q1, q0]
  | succ j ih => rw [q4, ← add_assoc, ← ih, q2]; abel

/-- `z` lies on the n X n board. -/
def q6 (n : ℕ) (z : ℤ × ℤ) : Prop := 0 ≤ z.1 ∧ z.1 < n ∧ 0 ≤ z.2 ∧ z.2 < n

instance (n : ℕ) (z : ℤ × ℤ) : Decidable (q6 n z) := by unfold q6; infer_instance

lemma q7 {n : ℕ} (q : Fin n × Fin n) : q6 n (toZ q) := by simp [q6, toZ]

/-- The square with integer coordinates `z`, when `z` is on the board. -/
def q8 {n : ℕ} (z : ℤ × ℤ) (h : q6 n z) : Fin n × Fin n :=
  (⟨z.1.toNat, by cases h; omega⟩, ⟨z.2.toNat, by cases h; omega⟩)

lemma q9 {n : ℕ} (z : ℤ × ℤ) (h : q6 n z) : toZ (q8 z h) = z :=
  Prod.ext (Int.toNat_of_nonneg h.1) (Int.toNat_of_nonneg h.2.2.1)

lemma q10 {n m : ℕ} (p : Fin (m + 1) → Fin n × Fin n) :
    IsTour n (m + 1) p ↔ Function.Injective p ∧ ∀ j : Fin m, q2 p j ∈ moves := by
  refine and_congr_right fun _ => ⟨fun hs j => hs j.castSucc j.succ (by simp), fun hs i j hij => ?_⟩
  have hi : (i : ℕ) < m := by have := j.isLt; omega
  rw [show j = (⟨i, hi⟩ : Fin m).succ from Fin.ext (by simp [hij])]
  exact hs _

/-- The starting squares of a walk with displacements `D` that stay on the board. -/
def q11 (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) : Finset (Fin n × Fin n) :=
  univ.filter (fun s => ∀ i : Fin (m + 1), q6 n (toZ s + q1 D i))

theorem q12 (n m : ℕ) :
    ((univ : Finset (Fin (m + 1) → Fin n × Fin n)).filter (IsTour n (m + 1))).card =
      ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset),
        if Function.Injective (q1 D) then (q11 n D).card else 0 := by
  rw [card_eq_sum_card_fiberwise (f := q2) (t := Fintype.piFinset fun _ : Fin m => moves.toFinset)]
  · refine sum_congr rfl fun D hD => ?_
    rw [Fintype.mem_piFinset] at hD
    split_ifs with hSA
    · refine card_bij' (fun p _ => p 0)
        (fun s hs i => q8 (toZ s + q1 D i) ((mem_filter.1 hs).2 i)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [mem_filter, mem_univ, true_and, q11] at hp ⊢
        exact fun i => hp.2 ▸ q5 p i ▸ q7 _
      · intro s hs
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨(q10 _).2 ⟨fun i i' h => hSA (by simpa [q9] using congrArg toZ h), fun j => ?_⟩, funext fun j => ?_⟩
        · simpa [q2, q9, q4, List.mem_toFinset] using hD j
        · simp [q2, q9, q4]
      · intro p hp
        simp only [mem_filter, mem_univ, true_and] at hp
        funext i
        exact q3 (by rw [q9, ← hp.2, ← q5])
      · exact fun s _ => q3 ((q9 _ _).trans (add_zero _))
    · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hd => hSA fun i i' h =>
        ((q10 p).1 (mem_filter.1 hp).2).1 (q3 ?_))
      rw [q5 p i, q5 p i', hd, h]
  · intro p hp
    simpa [List.mem_toFinset] using ((q10 p).1 (mem_filter.1 hp).2).2

/-! ## Counting the starting squares -/

/-- The squares `x` of a q13 of length n with `0 ≤ x + c i < n` for every `i`. -/
def q13 (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) : Finset (Fin n) :=
  univ.filter (fun x => ∀ i, 0 ≤ (x : ℤ) + c i ∧ (x : ℤ) + c i < n)

lemma q14 (n : ℕ) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    (q11 n D).card = (q13 n (fun i => (q1 D i).1)).card * (q13 n (fun i => (q1 D i).2)).card := by
  rw [← card_product]
  congr 1
  ext s
  simp [q11, q13, q6, toZ, forall_and, and_assoc]

/-- The q15 of the offsets `c`: largest minus smallest. -/
def q15 {m : ℕ} (c : Fin (m + 1) → ℤ) : ℕ :=
  ((univ.sup' univ_nonempty c) - (univ.inf' univ_nonempty c)).toNat

lemma q16 (n : ℕ) {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) :
    (q13 n c).card = n - q15 c := by
  set S := univ.sup' univ_nonempty c with hS
  set I := univ.inf' univ_nonempty c with hI
  have hle : ∀ i, c i ≤ S := fun i => le_sup' c (mem_univ i)
  have hge : ∀ i, I ≤ c i := fun i => inf'_le c (mem_univ i)
  obtain ⟨iS, -, hiS⟩ := exists_mem_eq_sup' univ_nonempty c
  obtain ⟨iI, -, hiI⟩ := exists_mem_eq_inf' univ_nonempty c
  have := hle 0
  have := hge 0
  have e : (q13 n c).map Fin.valEmbedding = Ico (-I).toNat (n - S.toNat) := by
    ext x
    simp only [q13, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
    refine ⟨fun ⟨y, h, hy⟩ => ?_, fun h => ⟨⟨x, by omega⟩, fun i => ?_, rfl⟩⟩
    · have := h iI
      have := h iS
      omega
    · have := hle i
      have := hge i
      dsimp only
      omega
  rw [← card_map Fin.valEmbedding, e, Nat.card_Ico, q15, ← hS, ← hI]
  omega

/-- The q15 and height of the walk with displacements `D`. -/
def q17 {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := q15 (fun i => (q1 D i).1)
def q18 {m : ℕ} (D : Fin m → ℤ × ℤ) : ℕ := q15 (fun i => (q1 D i).2)

theorem q19 (n : ℕ) : a n = ∑ D ∈ Fintype.piFinset (fun _ : Fin 7 => moves.toFinset),
    if Function.Injective (q1 D) then (n - q17 D) * (n - q18 D) else 0 := by
  unfold a
  rw [q12 n 7]
  refine Finset.sum_congr rfl (fun D _ => ?_)
  split_ifs
  · rw [q14, q16 _ _ (by simp [q1, q0]), q16 _ _ (by simp [q1, q0])]
    rfl
  · rfl

/-! ## The entry's formulas -/

/-- The self-avoiding displacement sequences. -/
def q20 : Finset (Fin 7 → ℤ × ℤ) :=
  (Fintype.piFinset (fun _ : Fin 7 => moves.toFinset)).filter (fun D => Function.Injective (q1 D))

theorem q21 (n : ℕ) : a n = ∑ D ∈ q20, (n - q17 D) * (n - q18 D) := by
  rw [q19, q20, Finset.sum_filter]

/-- A sum over the displacement sequences, one move at a time. -/
lemma q22 {β : Type*} [AddCommMonoid β] {m : ℕ} (S : Finset (ℤ × ℤ))
    (F : (Fin (m + 1) → ℤ × ℤ) → β) :
    ∑ D ∈ Fintype.piFinset (fun _ : Fin (m + 1) => S), F D =
      ∑ v ∈ S, ∑ D ∈ Fintype.piFinset (fun _ : Fin m => S), F (Fin.cons v D) := by
  rw [← sum_product' (f := fun v D => F (Fin.cons v D))]
  refine sum_bij' (fun D _ => (D 0, Fin.tail D)) (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_ <;>
    simp [Fin.forall_fin_succ, Fin.tail]

/-! ## Enumerating the move sequences as lists (cheap for the kernel) -/

/-- The squares visited from `p` along the moves `L`. -/
def q23 (p : ℤ × ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [p]
  | v :: L => p :: q23 (p + v) L

/-- Width of a list of integers together with 0: largest minus smallest. -/
def q24 (l : List ℤ) : ℕ := (l.foldr max 0 - l.foldr min 0).toNat

/-- All lists of `m` moves. -/
def q25 : ℕ → List (List (ℤ × ℤ))
  | 0 => [[]]
  | m + 1 => moves.flatMap (fun v => (q25 m).map (v :: ·))

/-- The summand of a statistic `φ (w, h)` for the move list `L` (0 unless self-avoiding). -/
def q26 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) : M :=
  if (q23 0 L).Nodup then
    φ (q24 ((q23 0 L).map Prod.fst)) (q24 ((q23 0 L).map Prod.snd)) else 0

lemma q27 (p : ℤ × ℤ) (L : List (ℤ × ℤ)) :
    q23 p L = (q23 0 L).map (p + ·) := by
  induction L generalizing p with
  | nil => simp [q23]
  | cons v L ih =>
    rw [q23, q23, ih (p + v), ih (0 + v)]
    simp [Function.comp_def, add_assoc]

lemma q28 {m : ℕ} (v : ℤ × ℤ) (D : Fin m → ℤ × ℤ) :
    ∀ i ≤ m, q0 (Fin.cons v D : Fin (m + 1) → ℤ × ℤ) (i + 1) = v + q0 D i
  | 0, _ => by simp [q0]
  | i + 1, h => by
    rw [q0, q28 v D i (by omega), q0, dif_pos (by omega), dif_pos (by omega), add_assoc]
    rfl

lemma q29 : ∀ {m : ℕ} (D : Fin m → ℤ × ℤ), List.ofFn (q1 D) = q23 0 (List.ofFn D)
  | 0, D => by simp [q1, q0, q23]
  | m + 1, D => by
    have key (i : Fin (m + 1)) : q1 D i.succ = D 0 + q1 (Fin.tail D) i :=
      (congrArg (q0 · (i + 1)) (Fin.cons_self_tail D)).symm.trans (q28 _ _ i i.is_le)
    rw [List.ofFn_succ (f := q1 D)]
    simp only [key]
    rw [show (List.ofFn fun i => D 0 + q1 (Fin.tail D) i) = (List.ofFn (q1 (Fin.tail D))).map (D 0 + ·)
      from List.map_ofFn.symm, q29 (Fin.tail D), ← q27,
      List.ofFn_succ (f := D), q23, zero_add]
    rfl

lemma q30 {l : List ℤ} {b M : ℤ} : l.foldr max b ≤ M ↔ b ≤ M ∧ ∀ x ∈ l, x ≤ M := by
  induction l <;> simp_all [and_left_comm]

lemma q31 {l : List ℤ} {b M : ℤ} : M ≤ l.foldr min b ↔ M ≤ b ∧ ∀ x ∈ l, M ≤ x := by
  induction l <;> simp_all [and_left_comm]

lemma q32 {m : ℕ} (c : Fin (m + 1) → ℤ) (h0 : c 0 = 0) : q15 c = q24 (List.ofFn c) := by
  rw [q15, q24, le_antisymm ((sup'_le_iff _ _).2 fun i _ => (q30.1 le_rfl).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩))
      (q30.2 ⟨h0 ▸ le_sup' c (mem_univ 0), List.forall_mem_ofFn_iff.2 fun i => le_sup' c (mem_univ i)⟩),
    le_antisymm (q31.2 ⟨h0 ▸ inf'_le c (mem_univ 0), List.forall_mem_ofFn_iff.2 fun i => inf'_le c (mem_univ i)⟩)
      ((le_inf'_iff _ _).2 fun i _ => (q31.1 le_rfl).2 _ (List.mem_ofFn.2 ⟨i, rfl⟩))]

lemma q33 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) {m : ℕ} (D : Fin m → ℤ × ℤ) :
    q26 φ (List.ofFn D) = if Function.Injective (q1 D) then φ (q17 D) (q18 D) else 0 := by
  unfold q26 q17 q18
  rw [← q29, List.map_ofFn, List.map_ofFn,
    q32 (fun i => (q1 D i).1) (by simp [q1, q0]),
    q32 (fun i => (q1 D i).2) (by simp [q1, q0])]
  by_cases h : Function.Injective (q1 D)
  · rw [if_pos (List.nodup_ofFn.2 h), if_pos h]
    rfl
  · rw [if_neg (mt List.nodup_ofFn.1 h), if_neg h]

lemma q34 : moves.Nodup := by decide

lemma q35 {M : Type*} [AddCommMonoid M] (l : List (ℤ × ℤ))
    (g : ℤ × ℤ → List (List (ℤ × ℤ))) (F : List (ℤ × ℤ) → M) :
    ((l.flatMap g).map F).sum = (l.map (fun v => ((g v).map F).sum)).sum := by
  induction l <;> simp [*]

lemma q36 {M : Type*} [AddCommMonoid M] : ∀ (m : ℕ) (F : List (ℤ × ℤ) → M),
    ∑ D ∈ Fintype.piFinset (fun _ : Fin m => moves.toFinset), F (List.ofFn D) =
      ((q25 m).map F).sum
  | 0, F => by simp [q25]
  | m + 1, F => by
    rw [q22, List.sum_toFinset _ q34, q25, q35]
    simp [← q36 m, Function.comp_def]

/-- A statistic summed over the self-avoiding sequences, as a list computation. -/
lemma q37 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∑ D ∈ q20, φ (q17 D) (q18 D) = ((q25 7).map (q26 φ)).sum := by
  rw [q20, Finset.sum_filter, ← q36]
  exact Finset.sum_congr rfl (fun D _ => (q33 φ D).symm)

/-! ## Depth-first enumeration: only the self-avoiding walks are visited -/

/-- The squares visited after following the moves `L` from the head of `vis`, most recent first. -/
def q38 : List (ℤ × ℤ) → List (ℤ × ℤ) → List (ℤ × ℤ)
  | vis, [] => vis
  | vis, v :: L => q38 ((vis.headD 0 + v) :: vis) L

/-- The summand of `φ` for the continuation `L` of the visited squares `vis`. -/
def q39 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (vis L : List (ℤ × ℤ)) : M :=
  if (q38 vis L).Nodup then
    φ (q24 ((q38 vis L).map Prod.fst)) (q24 ((q38 vis L).map Prod.snd)) else 0

/-- Depth-first sum of `φ (w, h)` over the self-avoiding continuations by `m` moves of the visited
squares `vis` (most recent first); a branch stops at its first repeated square. -/
def q40 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) : ℕ → List (ℤ × ℤ) → M
  | 0, vis => φ (q24 (vis.map Prod.fst)) (q24 (vis.map Prod.snd))
  | m + 1, vis => (moves.map (fun v =>
      if vis.headD 0 + v ∈ vis then 0 else q40 φ m ((vis.headD 0 + v) :: vis))).sum

lemma q41 : ∀ (vis L : List (ℤ × ℤ)), ∃ l, q38 vis L = l ++ vis
  | vis, [] => ⟨[], rfl⟩
  | vis, v :: L => by
    obtain ⟨l, hl⟩ := q41 (_ :: vis) L
    exact ⟨l ++ [_], by rw [q38, hl, List.append_assoc, List.singleton_append]⟩

lemma q42 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) :
    ∀ (m : ℕ) (vis : List (ℤ × ℤ)), vis.Nodup → q40 φ m vis = ((q25 m).map (q39 φ vis)).sum
  | 0, vis, h => by simp [q40, q25, q39, q38, h]
  | m + 1, vis, h => by
    rw [q40, q25, q35]
    simp only [List.map_map, Function.comp_def]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    split_ifs with hm
    · refine (List.sum_eq_zero fun x hx => ?_).symm
      obtain ⟨L, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l, hl⟩ := q41 (_ :: vis) L
      refine if_neg fun hn => ?_
      rw [q38, hl] at hn
      exact (List.nodup_cons.1 (List.nodup_append.1 hn).2.1).1 hm
    · exact q42 φ m _ (List.nodup_cons.2 ⟨hm, h⟩)

lemma q43 : ∀ (p : ℤ × ℤ) (vis L : List (ℤ × ℤ)),
    q38 (p :: vis) L = (q23 p L).reverse ++ vis
  | p, vis, [] => by simp [q38, q23]
  | p, vis, v :: L => by
    rw [q38, List.headD_cons, q43 (p + v) (p :: vis) L, q23, List.reverse_cons,
      List.append_assoc]
    rfl

lemma q44 (f : ℤ × ℤ → ℤ) (l : List (ℤ × ℤ)) : q24 (l.reverse.map f) = q24 (l.map f) := by
  simp only [q24, List.map_reverse, (List.reverse_perm _).foldr_eq]

lemma q45 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (L : List (ℤ × ℤ)) :
    q26 φ L = q39 φ [0] L := by
  unfold q26 q39
  rw [q43, List.append_nil, q44, q44]
  simp only [List.nodup_reverse]

lemma q46 {M : Type*} [AddCommMonoid M] (φ : ℕ → ℕ → M) (m : ℕ) :
    ((q25 m).map (q26 φ)).sum = q40 φ m [0] := by
  rw [q42 φ m [0] (List.nodup_singleton _)]
  congr 1
  exact List.map_congr_left (fun L _ => q45 φ L)

/-! The statistics needed, a few at a time in one pass over the walks each: the count,
the sums of w + h and w h, the number of walks wider than the bound, and the q63 values. -/

def q47 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (1, w + h, w * h, if 7 < w ∨ 7 < h then 1 else 0, (1 - w) * (1 - h), 0)

lemma q48 : ∑ D ∈ q20, q47 (q17 D) (q18 D) =
    (2172, 19816, 42860, 0, 0, 0) := by
  rw [q37, q46]
  decide +kernel

def q49 (w h : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  ((2 - w) * (2 - h), (3 - w) * (3 - h), (4 - w) * (4 - h), (5 - w) * (5 - h), (6 - w) * (6 - h), 0)

lemma q50 : ∑ D ∈ q20, q49 (q17 D) (q18 D) =
    (0, 0, 0, 472, 3504, 0) := by
  rw [q37, q46]
  decide +kernel

lemma q51 : q20.card = 2172 := by
  have h := congrArg (fun p => p.1) q48
  simp only [Prod.fst_sum, Prod.snd_sum, q47] at h
  rw [Finset.card_eq_sum_ones]
  exact h

lemma q52 : ∑ D ∈ q20, (q17 D + q18 D) = 19816 := by
  have h := congrArg (fun p => p.2.1) q48
  simp only [Prod.fst_sum, Prod.snd_sum, q47] at h
  exact h

lemma q53 : ∑ D ∈ q20, q17 D * q18 D = 42860 := by
  have h := congrArg (fun p => p.2.2.1) q48
  simp only [Prod.fst_sum, Prod.snd_sum, q47] at h
  exact h

lemma q54 : ∀ D ∈ q20, q17 D ≤ 7 ∧ q18 D ≤ 7 := by
  have h : ∑ D ∈ q20, (if 7 < q17 D ∨ 7 < q18 D then 1 else 0) = 0 := by
    have h := congrArg (fun p => p.2.2.2.1) q48
    simp only [Prod.fst_sum, Prod.snd_sum, q47] at h
    exact h
  intro D hD
  have := (Finset.sum_eq_zero_iff.1 h) D hD
  by_cases hc : 7 < q17 D ∨ 7 < q18 D
  · rw [if_pos hc] at this; exact absurd this one_ne_zero
  · omega

/-- The q55, for n ≥ 7. -/
theorem q55 (n : ℕ) (hn : 7 ≤ n) : (a n : ℤ) = 2172 * n ^ 2 - 19816 * n + 42860 := by
  rw [q21, Nat.cast_sum]
  have e : ∀ D ∈ q20, (((n - q17 D) * (n - q18 D) : ℕ) : ℤ) =
      (n : ℤ) ^ 2 - ((q17 D + q18 D : ℕ) : ℤ) * n + ((q17 D * q18 D : ℕ) : ℤ) := by
    intro D hD
    have := q54 D hD
    push_cast [Nat.cast_sub (show q17 D ≤ n by omega), Nat.cast_sub (show q18 D ≤ n by omega)]
    ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    ← Finset.sum_mul, q51]
  have h1 : ∑ D ∈ q20, ((q17 D + q18 D : ℕ) : ℤ) = 19816 := by exact_mod_cast q52
  have h2 : ∑ D ∈ q20, ((q17 D * q18 D : ℕ) : ℤ) = 42860 := by exact_mod_cast q53
  rw [h1, h2]
  simp

/-- The values below the q55 range, computed in the kernel. -/
lemma q56 (n : ℕ) : a n = ((q25 7).map (q26 (fun w h => (n - w) * (n - h)))).sum := by
  rw [q21]
  exact q37 (fun w h => (n - w) * (n - h))

lemma q57 : a 1 = 0 := by
  have h := congrArg (fun p => p.2.2.2.2.1) q48
  simp only [Prod.fst_sum, Prod.snd_sum, q47] at h
  rw [q21]
  exact h

lemma q58 : a 2 = 0 := by
  have h := congrArg (fun p => p.1) q50
  simp only [Prod.fst_sum, Prod.snd_sum, q49] at h
  rw [q21]
  exact h

lemma q59 : a 3 = 0 := by
  have h := congrArg (fun p => p.2.1) q50
  simp only [Prod.fst_sum, Prod.snd_sum, q49] at h
  rw [q21]
  exact h

lemma q60 : a 4 = 0 := by
  have h := congrArg (fun p => p.2.2.1) q50
  simp only [Prod.fst_sum, Prod.snd_sum, q49] at h
  rw [q21]
  exact h

lemma q61 : a 5 = 472 := by
  have h := congrArg (fun p => p.2.2.2.1) q50
  simp only [Prod.fst_sum, Prod.snd_sum, q49] at h
  rw [q21]
  exact h

lemma q62 : a 6 = 3504 := by
  have h := congrArg (fun p => p.2.2.2.2.1) q50
  simp only [Prod.fst_sum, Prod.snd_sum, q49] at h
  rw [q21]
  exact h

theorem q63 : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 472 ∧ a 6 = 3504 :=
  ⟨q57, q58, q59, q60, q61, q62⟩

theorem q64 : a 0 = 0 := by
  rw [q21]
  apply Finset.sum_eq_zero
  intro D _
  simp

theorem q65 : (a 0 : ℤ) = 0 ∧ (a 1 : ℤ) = 0 ∧ (a 2 : ℤ) = 0 ∧ (a 3 : ℤ) = 0 ∧ (a 4 : ℤ) = 0 ∧ (a 5 : ℤ) = 472 ∧ (a 6 : ℤ) = 3504 ∧ (a 7 : ℤ) = 10576 ∧ (a 8 : ℤ) = 23340 ∧ (a 9 : ℤ) = 40448 ∧ (a 10 : ℤ) = 61900 := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := q63
  exact ⟨by rw [q64]; norm_num,
    by rw [s1]; norm_num,
    by rw [s2]; norm_num,
    by rw [s3]; norm_num,
    by rw [s4]; norm_num,
    by rw [s5]; norm_num,
    by rw [s6]; norm_num,
    by rw [q55 7 (by norm_num)]; norm_num,
    by rw [q55 8 (by norm_num)]; norm_num,
    by rw [q55 9 (by norm_num)]; norm_num,
    by rw [q55 10 (by norm_num)]; norm_num⟩

/-- Hardin's empirical q55, for n > 6. -/
theorem q66 (n : ℕ) (hn : 6 < n) : (a n : ℤ) = 2172 * n ^ 2 - 19816 * n + 42860 := by
  exact q55 n (by omega)

/-- Barker's q67, for n > 9. -/
theorem q67 (n : ℕ) (hn : 9 < n) :
    (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
  rcases Nat.lt_or_ge n 10 with h | h
  · omega
  rw [q55 n (by omega), q55 (n - 1) (by omega), q55 (n - 2) (by omega),
    q55 (n - 3) (by omega)]
  push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
    Nat.cast_sub (show 3 ≤ n by omega)]
  ring

open PowerSeries in
/-- Barker's g.f., with a(0) = 0 for the empty board. -/
theorem q68 : mk (fun n => (a n : ℤ)) * (1 - X) ^ 3 = 4 * X ^ 5 * (118 + 522 * X + 370 * X ^ 2 + 413 * X ^ 3 - 337 * X ^ 4) := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := q65
  set A : PowerSeries ℤ := mk (fun n => (a n : ℤ)) with hA
  have h3 : (C (3 : ℤ) : PowerSeries ℤ) = 3 := map_ofNat C 3
  have hD : A * (1 - X) ^ 3 = A - C 3 * (A * X ^ 1) + C 3 * (A * X ^ 2) - A * X ^ 3 := by
    rw [h3]; ring
  have hN : (4 * X ^ 5 * (118 + 522 * X + 370 * X ^ 2 + 413 * X ^ 3 - 337 * X ^ 4) : PowerSeries ℤ) =
      C 472 * X ^ 5 + C 2088 * X ^ 6 + C 1480 * X ^ 7 + C 1652 * X ^ 8 - C 1348 * X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [map_sub, map_add, map_neg, coeff_C_mul, coeff_mul_X_pow', hA, coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 11 with h | h
  · interval_cases n <;>
      simp only [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, coeff_C, pow_zero, Nat.zero_le, Nat.sub_zero, Nat.sub_self, if_true, if_false] <;> norm_num
  · have hq : (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3) := by
      rw [q55 n (by omega), q55 (n - 1) (by omega), q55 (n - 2) (by omega),
        q55 (n - 3) (by omega)]
      push_cast [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 2 ≤ n by omega),
        Nat.cast_sub (show 3 ≤ n by omega)]
      ring
    simp only [show 1 ≤ n by omega, show 2 ≤ n by omega, show 3 ≤ n by omega, show n ≠ 5 by omega, show 5 ≤ n by omega, show n - 5 ≠ 0 by omega, show n ≠ 6 by omega, show 6 ≤ n by omega, show n - 6 ≠ 0 by omega, show n ≠ 7 by omega, show 7 ≤ n by omega, show n - 7 ≠ 0 by omega, show n ≠ 8 by omega, show 8 ≤ n by omega, show n - 8 ≠ 0 by omega, show n ≠ 9 by omega, show 9 ≤ n by omega, show n - 9 ≠ 0 by omega, coeff_C, if_true, if_false]
    linear_combination hq

/-- Controls: the entry's terms a(1..10). -/
theorem q69 : a 1 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 472 ∧ a 6 = 3504 ∧ a 7 = 10576 ∧ a 8 = 23340 ∧ a 9 = 40448 ∧ a 10 = 61900 := by
  obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10⟩ := q65
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- Hardin's q55 and Barker's conjectures. -/
theorem q70 :
    (∀ n : ℕ, 6 < n → (a n : ℤ) = 2172 * n ^ 2 - 19816 * n + 42860) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - PowerSeries.X) ^ 3 = 4 * PowerSeries.X ^ 5 * (118 + 522 * PowerSeries.X + 370 * PowerSeries.X ^ 2 + 413 * PowerSeries.X ^ 3 - 337 * PowerSeries.X ^ 4) ∧
    (∀ n : ℕ, 9 < n → (a n : ℤ) = 3 * a (n - 1) - 3 * a (n - 2) + a (n - 3)) :=
  ⟨q66, q68, q67⟩

end OMA.S_oeis_a187161

theorem OMA.solution : type_of% @OMA.S_oeis_a187161.main :=
  OMA.S_oeis_a187161.q70
