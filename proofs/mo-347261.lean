import OMAStatements.S_mo_347261

/-!
Every dominance chain refines to Brylawski H- and V-covers, and a chip-firing analysis of
H-step blocks following a V-only step shows by strong induction on row-prefix distance that
every strict dominance chain is matched or exceeded in length by an H-then-V chain with
the same endpoints. We also verify the explicit length-3 partition-of-14 witness.
-/

namespace MO347261Proof

open OMA.S_mo_347261

/-- Weak dominance order on partitions of `n`. -/
def Dominates {n : ℕ} (P Q : Partition n) : Prop :=
  ∀ k ≤ n, rowPrefix Q k ≤ rowPrefix P k

/-- Total row-prefix discrepancy between two partitions of `n`. -/
def rowDist {n : ℕ} (P Q : Partition n) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (rowPrefix P k - rowPrefix Q k)

lemma rowPrefix_zero {n : ℕ} (P : Partition n) : rowPrefix P 0 = 0 := by
  simp [rowPrefix]

lemma rowPrefix_eq_sum {n : ℕ} (P : Partition n) {k : ℕ} (hk : n ≤ k) :
    rowPrefix P k = n := by
  have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k) = Finset.univ := by
    ext i
    simp [lt_of_lt_of_le i.isLt hk]
  rw [rowPrefix, hfilt, P.2.2]

lemma rowPrefix_le_n {n : ℕ} (P : Partition n) (k : ℕ) : rowPrefix P k ≤ n := by
  calc rowPrefix P k
      ≤ ∑ i : Fin n, P.val i := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = n := P.2.2

lemma rowPrefix_succ {n : ℕ} (P : Partition n) (i : Fin n) :
    rowPrefix P (i.val + 1) = rowPrefix P i.val + P.val i := by
  unfold rowPrefix
  have hsplit : Finset.univ.filter (fun a : Fin n => a.val < i.val + 1) =
      insert i (Finset.univ.filter (fun a : Fin n => a.val < i.val)) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  have hnotin : i ∉ Finset.univ.filter (fun a : Fin n => a.val < i.val) := by simp
  rw [hsplit, Finset.sum_insert hnotin, add_comm]

lemma rowPrefix_ext {n : ℕ} {P Q : Partition n}
    (h : ∀ k ≤ n, rowPrefix P k = rowPrefix Q k) : P = Q := by
  ext i
  have h1 := h i.val (le_of_lt i.isLt)
  have h2 := h (i.val + 1) i.isLt
  rw [rowPrefix_succ, rowPrefix_succ, h1] at h2
  exact Nat.add_left_cancel h2

lemma dominates_refl {n : ℕ} (P : Partition n) : Dominates P P := fun _ _ => le_rfl

lemma dominates_trans {n : ℕ} {P Q R : Partition n}
    (hPQ : Dominates P Q) (hQR : Dominates Q R) : Dominates P R :=
  fun k hk => le_trans (hQR k hk) (hPQ k hk)

lemma dominates_antisymm {n : ℕ} {P Q : Partition n}
    (hPQ : Dominates P Q) (hQP : Dominates Q P) : P = Q :=
  rowPrefix_ext fun k hk => le_antisymm (hQP k hk) (hPQ k hk)

lemma strictlyDominates_iff {n : ℕ} {P Q : Partition n} :
    StrictlyDominates P Q ↔ Dominates P Q ∧ P ≠ Q :=
  ⟨fun ⟨hne, hdom⟩ => ⟨hdom, hne⟩, fun ⟨hdom, hne⟩ => ⟨hne, hdom⟩⟩

lemma strictlyDominates_imp_dominates {n : ℕ} {P Q : Partition n}
    (h : StrictlyDominates P Q) : Dominates P Q := h.2

lemma dominates_of_strict_or_eq {n : ℕ} {P Q : Partition n}
    (h : StrictlyDominates P Q) : Dominates P Q := h.2

lemma rowDist_pos_of_strict {n : ℕ} {P Q : Partition n} (h : StrictlyDominates P Q) :
    0 < rowDist P Q := by
  by_contra h0
  have hzero : rowDist P Q = 0 := Nat.eq_zero_of_not_pos h0
  rw [rowDist, Finset.sum_eq_zero_iff] at hzero
  have heq : P = Q := rowPrefix_ext fun k hk => by
    have hk' : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    have hsub := hzero k hk'
    have hle := h.2 k hk
    omega
  exact h.1 heq

lemma rowDist_add {n : ℕ} {P Q R : Partition n}
    (hPQ : Dominates P Q) (hQR : Dominates Q R) :
    rowDist P R = rowDist P Q + rowDist Q R := by
  unfold rowDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 := hPQ k hkn
  have h2 := hQR k hkn
  omega

lemma rowDist_lt_of_strict {n : ℕ} {P Q R : Partition n}
    (hPQ : StrictlyDominates P Q) (hQR : Dominates Q R) :
    rowDist Q R < rowDist P R := by
  rw [rowDist_add (strictlyDominates_imp_dominates hPQ) hQR]
  linarith [rowDist_pos_of_strict hPQ]

lemma part_val_le_n {n : ℕ} (P : Partition n) (i : Fin n) : P.val i ≤ n := by
  calc P.val i ≤ ∑ a : Fin n, P.val a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = n := P.2.2

lemma columnLength_antitone {n : ℕ} (P : Partition n) : Antitone (columnLength P) := by
  intro j₁ j₂ hle
  refine Finset.card_le_card fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact lt_of_le_of_lt hle hi

lemma sum_columnLength {n : ℕ} (P : Partition n) : ∑ j : Fin n, columnLength P j = n := by
  simp_rw [columnLength, Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ i : Fin n, ∑ j : Fin n, (if j.val < P.val i then 1 else 0)
      = ∑ i : Fin n, P.val i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_filter]
          have hbij : Finset.image id (Finset.range (P.val i)) =
              Finset.image Fin.val (Finset.univ.filter fun j : Fin n => j.val < P.val i) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
              true_and, id_eq, exists_eq_right]
            constructor
            · intro hm
              exact ⟨⟨m, lt_of_lt_of_le hm (part_val_le_n P i)⟩, hm, rfl⟩
            · rintro ⟨j, hj, rfl⟩
              exact hj
          have h1 := congrArg Finset.card hbij
          rw [Finset.card_image_of_injective _ Function.injective_id, Finset.card_range,
            Finset.card_image_of_injective _ Fin.val_injective] at h1
          exact h1.symm
    _ = n := P.2.2

/-- Conjugate partition of `P`. -/
def conj {n : ℕ} (P : Partition n) : Partition n :=
  ⟨columnLength P, columnLength_antitone P, sum_columnLength P⟩

lemma lt_columnLength_iff {n : ℕ} (P : Partition n) (i j : Fin n) :
    i.val < columnLength P j ↔ j.val < P.val i := by
  unfold columnLength
  let S : Finset (Fin n) := Finset.univ.filter fun a : Fin n => j.val < P.val a
  have hS : S = Finset.univ.filter (fun a : Fin n => a.val < S.card) := by
    ext a
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ha
      have hsub : Finset.univ.filter (fun b : Fin n => b.val ≤ a.val) ⊆
          Finset.univ.filter (fun b : Fin n => j.val < P.val b) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact lt_of_lt_of_le ha (P.2.1 hb)
      have hcard := Finset.card_le_card hsub
      have hcard_le : (Finset.univ.filter (fun b : Fin n => b.val ≤ a.val)).card = a.val + 1 := by
        have himg : Finset.image Fin.val (Finset.univ.filter (fun b : Fin n => b.val ≤ a.val)) =
            Finset.range (a.val + 1) := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨b, hb, rfl⟩; omega
          · intro hm; exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
        have := congrArg Finset.card himg
        rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
      omega
    · intro ha
      by_contra hnot
      have hsub : Finset.univ.filter (fun b : Fin n => j.val < P.val b) ⊆
          Finset.univ.filter (fun b : Fin n => b.val < a.val) := by
        intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        by_contra hge
        have hle : P.val b ≤ P.val a := P.2.1 (Nat.le_of_not_lt hge)
        omega
      have hcard := Finset.card_le_card hsub
      have hcard_lt : (Finset.univ.filter (fun b : Fin n => b.val < a.val)).card = a.val := by
        have himg : Finset.image Fin.val (Finset.univ.filter (fun b : Fin n => b.val < a.val)) =
            Finset.range a.val := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨b, hb, rfl⟩; exact hb
          · intro hm; exact ⟨⟨m, lt_trans hm a.isLt⟩, hm, rfl⟩
        have := congrArg Finset.card himg
        rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
      omega
  have hi_mem : i ∈ S ↔ i ∈ Finset.univ.filter (fun a : Fin n => a.val < S.card) := by
    rw [← hS]
  simpa [S] using hi_mem.symm

lemma conj_conj {n : ℕ} (P : Partition n) : conj (conj P) = P := by
  ext i
  change columnLength (conj P) i = P.val i
  unfold columnLength
  have heq : (Finset.univ.filter fun j : Fin n => i.val < (conj P).val j) =
      Finset.univ.filter fun j : Fin n => j.val < P.val i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact lt_columnLength_iff P i j
  rw [heq]
  have himg : Finset.image Fin.val (Finset.univ.filter fun j : Fin n => j.val < P.val i) =
      Finset.range (P.val i) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm (part_val_le_n P i)⟩, hm, rfl⟩
  have h := congrArg Finset.card himg
  rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h

lemma rowPrefix_conj {n : ℕ} (P : Partition n) {l : ℕ} (hl : l ≤ n) :
    rowPrefix (conj P) l = ∑ i : Fin n, min (P.val i) l := by
  unfold rowPrefix
  change (∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val < l), columnLength P j) =
    ∑ i : Fin n, min (P.val i) l
  simp only [columnLength, Finset.card_filter]
  have hinner : (∑ a ∈ Finset.univ.filter (fun j : Fin n => j.val < l),
        ∑ i : Fin n, if a.val < P.val i then 1 else 0) =
      ∑ a : Fin n, ∑ i : Fin n, if a.val < l ∧ a.val < P.val i then 1 else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.val < l
    · simp [ha]
    · simp [ha]
  rw [hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrew : (∑ j : Fin n, if j.val < l ∧ j.val < P.val i then 1 else 0) =
      (Finset.univ.filter fun j : Fin n => j.val < min (P.val i) l).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [lt_min_iff, and_comm]
  rw [hrew]
  have hle : min (P.val i) l ≤ n := le_trans (min_le_right _ _) hl
  have himg : Finset.image Fin.val (Finset.univ.filter fun j : Fin n => j.val < min (P.val i) l) =
      Finset.range (min (P.val i) l) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact hj
    · intro hm; exact ⟨⟨m, lt_of_lt_of_le hm hle⟩, hm, rfl⟩
  have h := congrArg Finset.card himg
  rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at h

lemma dominates_conj_iff {n : ℕ} {P Q : Partition n} :
    Dominates P Q ↔ Dominates (conj Q) (conj P) := by
  have half : ∀ {A B : Partition n}, Dominates A B → Dominates (conj B) (conj A) := by
    intro A B hAB l hl
    rw [rowPrefix_conj A hl, rowPrefix_conj B hl]
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => l ≤ B.val i
    let k : ℕ := S.card
    have hk_le : k ≤ n := by
      calc k ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
        _ = n := Finset.card_fin n
    have hmem : ∀ i : Fin n, i ∈ S ↔ i.val < k := by
      intro i
      constructor
      · intro hi
        have hsub : Finset.univ.filter (fun a : Fin n => a.val ≤ i.val) ⊆ S := by
          intro a ha
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi ha ⊢
          exact le_trans hi (B.2.1 ha)
        have hcard := Finset.card_le_card hsub
        have hcard_le : (Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)).card = i.val + 1 := by
          have himg : Finset.image Fin.val (Finset.univ.filter (fun a : Fin n => a.val ≤ i.val)) =
              Finset.range (i.val + 1) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; omega
            · intro hm; exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
          have := congrArg Finset.card himg
          rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
        change i.val < S.card
        omega
      · intro hi
        by_contra hnot
        have hsub : S ⊆ Finset.univ.filter (fun a : Fin n => a.val < i.val) := by
          intro a ha
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ha hnot ⊢
          by_contra hge
          exact hnot (le_trans ha (B.2.1 (Nat.le_of_not_lt hge)))
        have hcard := Finset.card_le_card hsub
        have hcard_lt : (Finset.univ.filter (fun a : Fin n => a.val < i.val)).card = i.val := by
          have himg : Finset.image Fin.val (Finset.univ.filter (fun a : Fin n => a.val < i.val)) =
              Finset.range i.val := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            constructor
            · rintro ⟨a, ha, rfl⟩; exact ha
            · intro hm; exact ⟨⟨m, lt_trans hm i.isLt⟩, hm, rfl⟩
          have := congrArg Finset.card himg
          rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
        change i.val < S.card at hi
        omega
    have hsplitA : (∑ i : Fin n, min (A.val i) l) ≤
        k * l + (n - rowPrefix A k) := by
      have hsplit : (∑ i : Fin n, min (A.val i) l) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), min (A.val i) l) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), min (A.val i) l) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), min (A.val i) l) ≤ k * l := by
        calc (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), min (A.val i) l)
            ≤ ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), l :=
              Finset.sum_le_sum fun _ _ => min_le_right _ _
          _ = (Finset.univ.filter (fun i : Fin n => i.val < k)).card * l := by
              rw [Finset.sum_const, smul_eq_mul]
          _ = k * l := by
              congr 1
              have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k) = S := by
                ext i; simp [hmem i]
              rw [hfilt]
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), min (A.val i) l) ≤
          n - rowPrefix A k := by
        have hsum_A : rowPrefix A k +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), A.val i = n := by
          unfold rowPrefix
          rw [Finset.sum_filter_add_sum_filter_not, A.2.2]
        have hle_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), min (A.val i) l) ≤
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), A.val i :=
          Finset.sum_le_sum fun _ _ => min_le_left _ _
        omega
      linarith
    have hsplitB : (∑ i : Fin n, min (B.val i) l) = k * l + (n - rowPrefix B k) := by
      have hsplit : (∑ i : Fin n, min (B.val i) l) =
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), min (B.val i) l) +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), min (B.val i) l) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val < k)]
      have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), min (B.val i) l) = k * l := by
        have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), min (B.val i) l =
            ∑ _i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), l := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hiS : i ∈ S := (hmem i).mpr hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hiS
          exact min_eq_right hiS
        rw [hcon, Finset.sum_const, smul_eq_mul]
        have hfilt : Finset.univ.filter (fun i : Fin n => i.val < k) = S := by
          ext i; simp [hmem i]
        rw [hfilt]
      have h2 : (∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), min (B.val i) l) =
          n - rowPrefix B k := by
        have hsum_B : rowPrefix B k +
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), B.val i = n := by
          unfold rowPrefix
          rw [Finset.sum_filter_add_sum_filter_not, B.2.2]
        have hcon : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), min (B.val i) l =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val < k), B.val i := by
          refine Finset.sum_congr rfl fun i hi => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          have hnotS : i ∉ S := mt (hmem i).mp hi
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnotS
          exact min_eq_left hnotS.le
        rw [hcon]
        omega
      rw [hsplit, h1, h2]
    have hABk := hAB k hk_le
    have hAle := rowPrefix_le_n A k
    have hBle := rowPrefix_le_n B k
    omega
  refine ⟨half, fun h => ?_⟩
  have := half h
  rwa [conj_conj, conj_conj] at this

lemma strictlyDominates_conj_iff {n : ℕ} {P Q : Partition n} :
    StrictlyDominates P Q ↔ StrictlyDominates (conj Q) (conj P) := by
  rw [strictlyDominates_iff, strictlyDominates_iff, dominates_conj_iff]
  constructor <;> rintro ⟨hdom, hne⟩ <;> refine ⟨hdom, fun heq => hne ?_⟩
  · have := congrArg conj heq
    simpa [conj_conj] using this.symm
  · rw [← heq]

lemma covers_conj_iff {n : ℕ} {P Q : Partition n} :
    Covers P Q ↔ Covers (conj Q) (conj P) := by
  rw [Covers, Covers, strictlyDominates_conj_iff]
  constructor
  · rintro ⟨hPQ, hno⟩
    refine ⟨hPQ, ?_⟩
    rintro ⟨R, hQR, hRP⟩
    apply hno
    refine ⟨conj R, ?_, ?_⟩
    · rwa [strictlyDominates_conj_iff, conj_conj]
    · rwa [strictlyDominates_conj_iff, conj_conj]
  · rintro ⟨hQP, hno⟩
    refine ⟨hQP, ?_⟩
    rintro ⟨R, hPR, hRQ⟩
    exact hno ⟨conj R, strictlyDominates_conj_iff.mp hRQ, strictlyDominates_conj_iff.mp hPR⟩

/-- An H-move lowers a box from row `i` to row `i + 1`. -/
def IsHMove {n : ℕ} (P Q : Partition n) (i : Fin n) : Prop :=
  ∃ j : Fin n, j.val = i.val + 1 ∧
    ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = i then 1 else 0) + (if a = j then 1 else 0)

lemma rowPrefix_of_isHMove {n : ℕ} {P Q : Partition n} {i : Fin n} (h : IsHMove P Q i) :
    ∀ k ≤ n, rowPrefix Q k = rowPrefix P k - (if k = i.val + 1 then 1 else 0) := by
  obtain ⟨j, hj, hval⟩ := h
  have h1 : 1 ≤ P.val i := by
    have hQi := hval i
    have hij : i ≠ j := by intro heq; subst heq; omega
    simp only [↓reduceIte, hij] at hQi
    omega
  intro k hk
  unfold rowPrefix
  have hsum : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), (Q.val a : ℤ)) =
      (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), (P.val a : ℤ)) -
        (if i.val < k ∧ ¬ j.val < k then 1 else 0) := by
    simp_rw [hval]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hsi : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k),
        if a = i then (1 : ℤ) else 0) = if i.val < k then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    have hsj : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k),
        if a = j then (1 : ℤ) else 0) = if j.val < k then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hsi, hsj]
    by_cases hi : i.val < k <;> by_cases hj' : j.val < k <;> simp [hi, hj'] <;> omega
  have hcond : (i.val < k ∧ ¬ j.val < k) ↔ k = i.val + 1 := by omega
  have hP_pos : k = i.val + 1 → 1 ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), P.val a := by
    intro hki
    have hi_mem : i ∈ Finset.univ.filter (fun a : Fin n => a.val < k) := by simp [hki]
    calc 1 ≤ P.val i := h1
      _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), P.val a :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
  by_cases hki : k = i.val + 1
  · have hpos : 1 ≤ rowPrefix P k := hP_pos hki
    have hcond_t : i.val < k ∧ ¬ j.val < k := hcond.mpr hki
    rw [if_pos hcond_t] at hsum
    rw [if_pos hki]
    have hZ : (rowPrefix Q k : ℤ) = (rowPrefix P k : ℤ) - 1 := by
      unfold rowPrefix; push_cast; exact hsum
    unfold rowPrefix at hpos hZ
    omega
  · have hcond_f : ¬ (i.val < k ∧ ¬ j.val < k) := fun h => hki (hcond.mp h)
    rw [if_neg hcond_f, sub_zero] at hsum
    rw [if_neg hki, Nat.sub_zero]
    have hZ : (rowPrefix Q k : ℤ) = (rowPrefix P k : ℤ) := by
      unfold rowPrefix; push_cast; exact hsum
    exact Int.ofNat.inj hZ

lemma covers_of_isHMove {n : ℕ} {P Q : Partition n} {i : Fin n} (h : IsHMove P Q i) :
    Covers P Q := by
  have hpref := rowPrefix_of_isHMove h
  obtain ⟨j, hj, hval⟩ := h
  have hi_le : i.val + 1 ≤ n := by have := j.isLt; omega
  have hP_pos : 1 ≤ P.val i := by
    have hQi := hval i
    have hij : i ≠ j := by intro heq; subst heq; omega
    simp only [↓reduceIte, hij] at hQi
    omega
  have hP_succ_pos : 1 ≤ rowPrefix P (i.val + 1) := by
    rw [rowPrefix_succ]
    omega
  have hstrict : StrictlyDominates P Q := by
    refine ⟨?_, fun k hk => by rw [hpref k hk]; exact Nat.sub_le _ _⟩
    intro heq
    have h1 := hpref (i.val + 1) hi_le
    rw [← heq] at h1
    simp only [↓reduceIte] at h1
    omega
  refine ⟨hstrict, ?_⟩
  rintro ⟨R, hPR, hRQ⟩
  have hR_eq : ∀ k ≤ n, k ≠ i.val + 1 → rowPrefix R k = rowPrefix P k := by
    intro k hk hne
    have h1 := hPR.2 k hk
    have h2 := hRQ.2 k hk
    rw [hpref k hk, if_neg hne, Nat.sub_zero] at h2
    omega
  have hR_mid : rowPrefix R (i.val + 1) = rowPrefix P (i.val + 1) ∨
      rowPrefix R (i.val + 1) = rowPrefix P (i.val + 1) - 1 := by
    have h1 := hPR.2 (i.val + 1) hi_le
    have h2 := hRQ.2 (i.val + 1) hi_le
    rw [hpref (i.val + 1) hi_le, if_pos rfl] at h2
    omega
  rcases hR_mid with hm | hm
  · apply hPR.1
    refine rowPrefix_ext fun k hk => ?_
    by_cases hki : k = i.val + 1
    · subst hki; exact hm.symm
    · exact (hR_eq k hk hki).symm
  · apply hRQ.1
    refine rowPrefix_ext fun k hk => ?_
    rw [hpref k hk]
    by_cases hki : k = i.val + 1
    · subst hki; simpa using hm
    · simp [hki, hR_eq k hk hki]

lemma isHStep_iff {n : ℕ} {P Q : Partition n} :
    IsHStep P Q ↔ ∃ i : Fin n, IsHMove P Q i := by
  constructor
  · rintro ⟨_, i, j, hj, hval⟩
    exact ⟨i, j, hj, hval⟩
  · rintro ⟨i, hi⟩
    exact ⟨covers_of_isHMove hi, i, hi⟩

lemma rowDist_of_isHMove {n : ℕ} {P Q : Partition n} {i : Fin n} (h : IsHMove P Q i) :
    rowDist P Q = 1 := by
  have hpref := rowPrefix_of_isHMove h
  obtain ⟨j, hj, hval⟩ := h
  have hi_le : i.val + 1 ≤ n := by have := j.isLt; omega
  have hP_pos : 1 ≤ P.val i := by
    have hQi := hval i
    have hij : i ≠ j := by intro heq; subst heq; omega
    simp only [↓reduceIte, hij] at hQi
    omega
  have hP_succ_pos : 1 ≤ rowPrefix P (i.val + 1) := by
    rw [rowPrefix_succ]; omega
  unfold rowDist
  have hsum : ∑ k ∈ Finset.range (n + 1), (rowPrefix P k - rowPrefix Q k) =
      ∑ k ∈ Finset.range (n + 1), if k = i.val + 1 then 1 else 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hpref k hkn]
    by_cases hki : k = i.val + 1
    · subst hki; simp; omega
    · simp [hki]
  rw [hsum, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hi_le]

lemma isHStep_iff_isVStep_conj {n : ℕ} {P Q : Partition n} :
    IsVStep P Q ↔ IsHStep (conj Q) (conj P) := by
  rw [IsVStep, IsHStep, covers_conj_iff]
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨i, j, hj, hcol⟩
    refine ⟨i, j, hj, fun a => ?_⟩
    change ((conj P).val a : ℤ) = ((conj Q).val a : ℤ) - _ + _
    change (columnLength P a : ℤ) = (columnLength Q a : ℤ) - _ + _
    have := hcol a
    omega
  · rintro ⟨i, j, hj, hval⟩
    refine ⟨i, j, hj, fun a => ?_⟩
    have := hval a
    change (columnLength P a : ℤ) = (columnLength Q a : ℤ) - _ + _ at this
    omega

/-- Moves one box from row `r₁` to row `r₂` (`r₁ < r₂`) when antitone preservation holds. -/
lemma mkMove {n : ℕ} (P : Partition n) (r₁ r₂ : Fin n) (hlt : r₁ < r₂)
    (hgap : P.val r₂ + 2 ≤ P.val r₁)
    (hmid : ∀ m : Fin n, r₁ < m → m < r₂ → P.val r₂ + 1 ≤ P.val m ∧ P.val m ≤ P.val r₁ - 1) :
    ∃ Q : Partition n, ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0) := by
  let q : Fin n → ℕ := fun a =>
    if a = r₁ then P.val r₁ - 1 else if a = r₂ then P.val r₂ + 1 else P.val a
  have hne12 : r₁ ≠ r₂ := ne_of_lt hlt
  have hq_val : ∀ a : Fin n, (q a : ℤ) =
      (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0) := by
    intro a
    dsimp [q]
    by_cases ha1 : a = r₁
    · rw [if_pos ha1, if_pos ha1, if_neg (ha1 ▸ hne12), ha1]; omega
    · by_cases ha2 : a = r₂
      · rw [if_neg ha1, if_pos ha2, if_neg ha1, if_pos ha2, ha2]; omega
      · rw [if_neg ha1, if_neg ha2, if_neg ha1, if_neg ha2]; omega
  have hq_anti : Antitone q := by
    intro a b hab
    rcases eq_or_lt_of_le hab with rfl | hab_lt
    · exact le_rfl
    have hle : P.val b ≤ P.val a := P.2.1 hab
    dsimp [q]
    by_cases ha1 : a = r₁
    · rw [if_pos ha1]
      have hb1 : b ≠ r₁ := ne_of_gt (ha1 ▸ hab_lt)
      rw [if_neg hb1]
      by_cases hb2 : b = r₂
      · rw [if_pos hb2]; omega
      · rw [if_neg hb2]
        have hr1b : r₁ < b := ha1 ▸ hab_lt
        rcases lt_trichotomy b r₂ with hlt2 | heq2 | hgt2
        · exact (hmid b hr1b hlt2).2
        · exact absurd heq2 hb2
        · have : P.val b ≤ P.val r₂ := P.2.1 hgt2.le
          omega
    · rw [if_neg ha1]
      by_cases ha2 : a = r₂
      · rw [if_pos ha2]
        have hb1 : b ≠ r₁ := ne_of_gt (lt_trans hlt (ha2 ▸ hab_lt))
        have hb2 : b ≠ r₂ := ne_of_gt (ha2 ▸ hab_lt)
        rw [if_neg hb1, if_neg hb2]
        have : P.val b ≤ P.val r₂ := P.2.1 (ha2 ▸ hab_lt).le
        omega
      · rw [if_neg ha2]
        by_cases hb1 : b = r₁
        · rw [if_pos hb1]
          have : P.val r₁ ≤ P.val a := P.2.1 (hb1 ▸ hab)
          omega
        · rw [if_neg hb1]
          by_cases hb2 : b = r₂
          · rw [if_pos hb2]
            rcases lt_trichotomy a r₁ with ha_lt | ha_eq | ha_gt
            · have : P.val r₁ ≤ P.val a := P.2.1 ha_lt.le
              omega
            · exact absurd ha_eq ha1
            · exact (hmid a ha_gt (hb2 ▸ hab_lt)).1
          · rw [if_neg hb2]
            exact hle
  have hq_sum : ∑ a : Fin n, q a = n := by
    have hZ : (∑ a : Fin n, (q a : ℤ)) = ∑ a : Fin n, (P.val a : ℤ) := by
      simp_rw [hq_val, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp [Finset.mem_univ]
    have hZ' : ((∑ a : Fin n, q a : ℕ) : ℤ) = (n : ℤ) := by
      calc ((∑ a : Fin n, q a : ℕ) : ℤ)
          = ∑ a : Fin n, (q a : ℤ) := by push_cast; rfl
        _ = ∑ a : Fin n, (P.val a : ℤ) := hZ
        _ = ((∑ a : Fin n, P.val a : ℕ) : ℤ) := by push_cast; rfl
        _ = (n : ℤ) := by rw [P.2.2]
    exact Int.ofNat.inj hZ'
  exact ⟨⟨q, hq_anti, hq_sum⟩, hq_val⟩

lemma mkHStep {n : ℕ} (P : Partition n) (i : Fin n) (hi : i.val + 1 < n)
    (hgap : P.val ⟨i.val + 1, hi⟩ + 2 ≤ P.val i) :
    ∃ Q : Partition n, IsHMove P Q i := by
  let j : Fin n := ⟨i.val + 1, hi⟩
  obtain ⟨Q, hQ⟩ := mkMove P i j (show i < j from Nat.lt_succ_self _) hgap
    (fun m hm1 hm2 => by exfalso; change i.val < m.val at hm1; change m.val < i.val + 1 at hm2; omega)
  exact ⟨Q, j, rfl, hQ⟩

lemma isVStep_iff_rows {n : ℕ} {P Q : Partition n} :
    IsVStep P Q ↔ ∃ r₁ r₂ : Fin n, r₁ < r₂ ∧ P.val r₂ + 2 = P.val r₁ ∧
      (∀ m : Fin n, r₁ < m → m < r₂ → P.val m = P.val r₁ - 1) ∧
      (∀ a : Fin n, (Q.val a : ℤ) =
        (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0)) := by
  constructor
  · intro hV
    have hH : IsHStep (conj Q) (conj P) := isHStep_iff_isVStep_conj.mp hV
    obtain ⟨c₁, c₂, hc, hcol⟩ := (isHStep_iff).mp hH
    let p := columnLength P
    let q := columnLength Q
    have hcol' : ∀ a : Fin n, (q a : ℤ) =
        (p a : ℤ) + (if a = c₁ then 1 else 0) - (if a = c₂ then 1 else 0) := by
      intro a
      have ha := hcol a
      change (p a : ℤ) = (q a : ℤ) - _ + _ at ha
      omega
    have hc_ne : c₁ ≠ c₂ := by intro h; subst h; omega
    have hqc₁ : q c₁ = p c₁ + 1 := by
      have := hcol' c₁; rw [if_pos rfl, if_neg hc_ne] at this; omega
    have hqc₂ : q c₂ + 1 = p c₂ := by
      have := hcol' c₂; rw [if_neg hc_ne.symm, if_pos rfl] at this; omega
    have hp_anti : Antitone p := columnLength_antitone P
    have hq_anti : Antitone q := columnLength_antitone Q
    have hp_c : p c₂ ≤ p c₁ := hp_anti (show c₁ ≤ c₂ by change c₁.val ≤ c₂.val; omega)
    have hp₂_pos : 1 ≤ p c₂ := by omega
    have hpc₁_lt : p c₁ < n := by
      have hq_le : q c₁ ≤ n := by
        calc q c₁ ≤ ∑ a : Fin n, q a := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
          _ = n := sum_columnLength Q
      omega
    let r₁ : Fin n := ⟨p c₂ - 1, by omega⟩
    let r₂ : Fin n := ⟨p c₁, hpc₁_lt⟩
    have hr1_val : r₁.val = p c₂ - 1 := rfl
    have hr2_val : r₂.val = p c₁ := rfl
    have hr_lt : r₁ < r₂ := by change p c₂ - 1 < p c₁; omega
    have hr_ne : r₁ ≠ r₂ := ne_of_lt hr_lt
    have hP_row : ∀ i : Fin n, P.val i = (Finset.univ.filter fun j : Fin n => i.val < p j).card := by
      intro i
      have hcc := congrArg (fun X : Partition n => X.val i) (conj_conj P)
      exact hcc.symm
    have hQ_row : ∀ i : Fin n, Q.val i = (Finset.univ.filter fun j : Fin n => i.val < q j).card := by
      intro i
      have hcc := congrArg (fun X : Partition n => X.val i) (conj_conj Q)
      exact hcc.symm
    have hP_lt : ∀ i : Fin n, r₁ ≤ i → ∀ j : Fin n, c₂ < j → ¬ i.val < p j := by
      intro i hi j hj
      have hjq : q j = p j := by
        have hj_gt : c₂.val < j.val := hj
        have hne1 : j ≠ c₁ := fun h => by have := congrArg Fin.val h; omega
        have hne2 : j ≠ c₂ := ne_of_gt hj
        have := hcol' j; rw [if_neg hne1, if_neg hne2] at this; omega
      have hqj : q j ≤ q c₂ := hq_anti hj.le
      have : r₁.val ≤ i.val := hi
      change ¬ i.val < p j; omega
    have hP_gt : ∀ i : Fin n, i ≤ r₂ → ∀ j : Fin n, j < c₁ → i.val < p j := by
      intro i hi j hj
      have hjq : q j = p j := by
        have hj_lt : j.val < c₁.val := hj
        have hne1 : j ≠ c₁ := ne_of_lt hj
        have hne2 : j ≠ c₂ := fun h => by have := congrArg Fin.val h; omega
        have := hcol' j; rw [if_neg hne1, if_neg hne2] at this; omega
      have hqj : q c₁ ≤ q j := hq_anti hj.le
      have : i.val ≤ r₂.val := hi
      change i.val < p j; omega
    have hP_filter_lt_r2 : ∀ i : Fin n, r₁ ≤ i → i < r₂ →
        (Finset.univ.filter fun j : Fin n => i.val < p j) =
          if i = r₁ then Finset.univ.filter (fun j : Fin n => j.val ≤ c₂.val)
          else Finset.univ.filter (fun j : Fin n => j.val ≤ c₁.val) := by
      intro i hi1 hi2
      by_cases h1 : i = r₁
      · rw [if_pos h1]
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hnot
          exact hP_lt i hi1 j (Nat.lt_of_not_le hnot) hlt
        · intro hj
          rcases lt_or_eq_of_le hj with hj_lt | hj_eq
          · rcases eq_or_lt_of_le (show j.val ≤ c₁.val by omega) with hjc | hj_lt'
            · have hj1 : j = c₁ := Fin.ext hjc
              have hir : i.val < r₂.val := hi2
              rw [hj1]; change i.val < p c₁; omega
            · exact hP_gt i hi2.le j hj_lt'
          · have hjc : j = c₂ := Fin.ext hj_eq
            rw [hjc, h1, hr1_val]; change p c₂ - 1 < p c₂; omega
      · rw [if_neg h1]
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hlt
          by_contra hnot
          have hc2_le : c₂ ≤ j := by change c₂.val ≤ j.val; omega
          rcases eq_or_lt_of_le hc2_le with rfl | hj_gt
          · have : r₁.val < i.val := lt_of_le_of_ne hi1 (fun h => h1 (Fin.ext h.symm))
            change i.val < p c₂ at hlt; change p c₂ - 1 < i.val at this; omega
          · exact hP_lt i hi1 j hj_gt hlt
        · intro hj
          rcases lt_or_eq_of_le hj with hj_lt | hj_eq
          · exact hP_gt i hi2.le j hj_lt
          · have hjc : j = c₁ := Fin.ext hj_eq
            rw [hjc]; exact hi2
    have hP_r2_filter : (Finset.univ.filter fun j : Fin n => r₂.val < p j) =
        Finset.univ.filter (fun j : Fin n => j.val < c₁.val) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hlt
        by_contra hnot
        have hc1_le : c₁ ≤ j := Nat.le_of_not_lt hnot
        have hpj : p j ≤ p c₁ := hp_anti hc1_le
        change p c₁ < p j at hlt
        omega
      · intro hj
        exact hP_gt r₂ le_rfl j hj
    have hcard_le : ∀ k : ℕ, k < n →
        (Finset.univ.filter fun j : Fin n => j.val ≤ k).card = k + 1 := by
      intro k hk
      have himg : Finset.image Fin.val (Finset.univ.filter fun j : Fin n => j.val ≤ k) =
          Finset.range (k + 1) := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; omega
        · intro hm; exact ⟨⟨m, by omega⟩, by simp; omega, rfl⟩
      have := congrArg Finset.card himg
      rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
    have hcard_lt : ∀ k : ℕ, k ≤ n →
        (Finset.univ.filter fun j : Fin n => j.val < k).card = k := by
      intro k hk
      have himg : Finset.image Fin.val (Finset.univ.filter fun j : Fin n => j.val < k) =
          Finset.range k := by
        ext m
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
      have := congrArg Finset.card himg
      rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
    have hPr1 : P.val r₁ = c₂.val + 1 := by
      rw [hP_row, hP_filter_lt_r2 r₁ le_rfl hr_lt, if_pos rfl, hcard_le c₂.val c₂.isLt]
    have hPr2 : P.val r₂ = c₁.val := by
      rw [hP_row, hP_r2_filter, hcard_lt c₁.val c₁.isLt.le]
    refine ⟨r₁, r₂, hr_lt, by omega, ?_, ?_⟩
    · intro m hm1 hm2
      have hm_ne : m ≠ r₁ := ne_of_gt hm1
      rw [hP_row, hP_filter_lt_r2 m hm1.le hm2, if_neg hm_ne, hcard_le c₁.val c₁.isLt]
      omega
    · intro a
      rw [hP_row a, hQ_row a]
      have hne_other : ∀ j : Fin n, j ≠ c₁ → j ≠ c₂ → (a.val < q j ↔ a.val < p j) := by
        intro j h1 h2
        have := hcol' j
        rw [if_neg h1, if_neg h2] at this
        have : q j = p j := by omega
        rw [this]
      by_cases ha1 : a = r₁
      · rw [if_pos ha1, if_neg (ha1 ▸ hr_ne)]
        have hsub : Finset.univ.filter (fun j : Fin n => a.val < p j) =
            insert c₂ (Finset.univ.filter fun j : Fin n => a.val < q j) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hj1 : j = c₁
          · rw [hj1]; have : a.val = p c₂ - 1 := congrArg Fin.val ha1
            simp [hc_ne, hqc₁]; omega
          · by_cases hj2 : j = c₂
            · rw [hj2]; have : a.val = p c₂ - 1 := congrArg Fin.val ha1
              simp only [true_or, iff_true]; omega
            · simp [hj2, hne_other j hj1 hj2]
        have hnotin : c₂ ∉ Finset.univ.filter (fun j : Fin n => a.val < q j) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          have : a.val = p c₂ - 1 := congrArg Fin.val ha1
          omega
        rw [hsub, Finset.card_insert_of_notMem hnotin]
        omega
      · by_cases ha2 : a = r₂
        · rw [if_neg ha1, if_pos ha2]
          have hsub : Finset.univ.filter (fun j : Fin n => a.val < q j) =
              insert c₁ (Finset.univ.filter fun j : Fin n => a.val < p j) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            by_cases hj1 : j = c₁
            · rw [hj1]; have : a.val = p c₁ := congrArg Fin.val ha2
              simp only [true_or, iff_true]; omega
            · by_cases hj2 : j = c₂
              · rw [hj2]; have : a.val = p c₁ := congrArg Fin.val ha2
                simp only [hc_ne.symm, false_or]; omega
              · simp [hj1, hne_other j hj1 hj2]
          have hnotin : c₁ ∉ Finset.univ.filter (fun j : Fin n => a.val < p j) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
            have : a.val = p c₁ := congrArg Fin.val ha2
            omega
          rw [hsub, Finset.card_insert_of_notMem hnotin]
          omega
        · rw [if_neg ha1, if_neg ha2]
          have hfilt : (Finset.univ.filter fun j : Fin n => a.val < q j) =
              Finset.univ.filter fun j : Fin n => a.val < p j := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj1 : j = c₁
            · rw [hj1]
              have hne_a : a.val ≠ p c₁ := fun h => ha2 (Fin.ext h)
              rw [hqc₁]
              constructor <;> intro h <;> omega
            · by_cases hj2 : j = c₂
              · rw [hj2]
                have hne_a : a.val ≠ p c₂ - 1 := fun h => ha1 (Fin.ext h)
                constructor <;> intro h <;> omega
              · exact hne_other j hj1 hj2
          rw [hfilt]; omega
  · rintro ⟨r₁, r₂, hr_lt, hgap, hmid, hQ_val⟩
    rw [isHStep_iff_isVStep_conj, isHStep_iff]
    have hPr1_pos : 2 ≤ P.val r₁ := by omega
    have hPr1_le : P.val r₁ ≤ n := part_val_le_n P r₁
    let c₁ : Fin n := ⟨P.val r₂, by omega⟩
    let c₂ : Fin n := ⟨P.val r₂ + 1, by omega⟩
    have hc_val : c₂.val = c₁.val + 1 := rfl
    have hc_ne : c₁ ≠ c₂ := by intro h; have := congrArg Fin.val h; dsimp [c₁, c₂] at this; omega
    refine ⟨c₁, c₂, hc_val, fun a => ?_⟩
    change (columnLength P a : ℤ) = (columnLength Q a : ℤ) -
      (if a = c₁ then 1 else 0) + (if a = c₂ then 1 else 0)
    have hQr1 : Q.val r₁ = P.val r₁ - 1 := by
      have := hQ_val r₁; rw [if_pos rfl, if_neg (ne_of_lt hr_lt)] at this; omega
    have hQr2 : Q.val r₂ = P.val r₂ + 1 := by
      have := hQ_val r₂; rw [if_neg (ne_of_gt hr_lt), if_pos rfl] at this; omega
    have hQ_other : ∀ i : Fin n, i ≠ r₁ → i ≠ r₂ → Q.val i = P.val i := by
      intro i h1 h2; have := hQ_val i; rw [if_neg h1, if_neg h2] at this; omega
    by_cases ha1 : a = c₁
    · rw [if_pos ha1, if_neg (ha1 ▸ hc_ne)]
      have hsub : (Finset.univ.filter fun i : Fin n => a.val < Q.val i) =
          insert r₂ (Finset.univ.filter fun i : Fin n => a.val < P.val i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        by_cases hi1 : i = r₁
        · rw [hi1]; have ha_v : a.val = P.val r₂ := congrArg Fin.val ha1
          simp [ne_of_lt hr_lt, hQr1]; omega
        · by_cases hi2 : i = r₂
          · rw [hi2]; have ha_v : a.val = P.val r₂ := congrArg Fin.val ha1
            simp only [true_or, iff_true]; omega
          · simp [hi2, hQ_other i hi1 hi2]
      have hnotin : r₂ ∉ Finset.univ.filter (fun i : Fin n => a.val < P.val i) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        have : a.val = P.val r₂ := congrArg Fin.val ha1
        omega
      unfold columnLength
      rw [hsub, Finset.card_insert_of_notMem hnotin]
      omega
    · by_cases ha2 : a = c₂
      · rw [if_neg ha1, if_pos ha2]
        have hsub : (Finset.univ.filter fun i : Fin n => a.val < P.val i) =
            insert r₁ (Finset.univ.filter fun i : Fin n => a.val < Q.val i) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          by_cases hi1 : i = r₁
          · rw [hi1]; have ha_v : a.val = P.val r₂ + 1 := congrArg Fin.val ha2
            simp only [true_or, iff_true]; omega
          · by_cases hi2 : i = r₂
            · rw [hi2]; have ha_v : a.val = P.val r₂ + 1 := congrArg Fin.val ha2
              simp [ne_of_gt hr_lt, hQr2]; omega
            · simp [hi1, hQ_other i hi1 hi2]
        have hnotin : r₁ ∉ Finset.univ.filter (fun i : Fin n => a.val < Q.val i) := by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          have : a.val = P.val r₂ + 1 := congrArg Fin.val ha2
          omega
        unfold columnLength
        rw [hsub, Finset.card_insert_of_notMem hnotin]
        omega
      · rw [if_neg ha1, if_neg ha2]
        have hfilt : (Finset.univ.filter fun i : Fin n => a.val < Q.val i) =
            Finset.univ.filter fun i : Fin n => a.val < P.val i := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hi1 : i = r₁
          · rw [hi1]
            have ha_ne : a.val ≠ P.val r₂ + 1 := fun h => ha2 (Fin.ext h)
            rw [hQr1]
            constructor <;> intro h <;> omega
          · by_cases hi2 : i = r₂
            · rw [hi2]
              have ha_ne : a.val ≠ P.val r₂ := fun h => ha1 (Fin.ext h)
              rw [hQr2]
              constructor <;> intro h <;> omega
            · rw [hQ_other i hi1 hi2]
        unfold columnLength
        rw [hfilt]; omega

lemma isVStep_of_isHMove_iff {n : ℕ} {P Q : Partition n} {i : Fin n} (h : IsHMove P Q i) :
    IsVStep P Q ↔ ∃ j : Fin n, j.val = i.val + 1 ∧ P.val i = P.val j + 2 := by
  obtain ⟨j, hj, hval⟩ := h
  constructor
  · intro hV
    obtain ⟨r₁, r₂, hr_lt, hgap, _, hQ_val⟩ := isVStep_iff_rows.mp hV
    have hne_ij : i ≠ j := by intro heq; subst heq; omega
    have hne_r : r₁ ≠ r₂ := ne_of_lt hr_lt
    have hr1_eq : r₁ = i := by
      by_contra hne
      have hQi := hval r₁
      have hQi' := hQ_val r₁
      rw [if_pos rfl, if_neg hne_r] at hQi'
      rw [if_neg hne] at hQi
      by_cases hjr : r₁ = j
      · rw [if_pos hjr] at hQi; omega
      · rw [if_neg hjr] at hQi; omega
    have hr2_eq : r₂ = j := by
      by_contra hne
      have hQj := hQ_val r₂
      have hQj' := hval r₂
      rw [if_neg hne_r.symm, if_pos rfl] at hQj
      rw [if_neg hne] at hQj'
      by_cases hir : r₂ = i
      · rw [if_pos hir] at hQj'; omega
      · rw [if_neg hir] at hQj'; omega
    rw [hr1_eq, hr2_eq] at hgap
    exact ⟨j, hj, hgap.symm⟩
  · rintro ⟨j', hj', hgap⟩
    have hj_eq : j' = j := Fin.ext (by omega)
    rw [hj_eq] at hgap
    refine isVStep_iff_rows.mpr ⟨i, j, show i < j from by change i.val < j.val; omega, hgap.symm,
      fun m hm1 hm2 => by exfalso; change i.val < m.val at hm1; change m.val < j.val at hm2; omega,
      hval⟩

lemma isHStep_of_isVStep_iff {n : ℕ} {P Q : Partition n} {r₁ r₂ : Fin n}
    (hr_lt : r₁ < r₂)
    (hQ_val : ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0)) :
    IsHStep P Q ↔ r₂.val = r₁.val + 1 := by
  have hne_r : r₁ ≠ r₂ := ne_of_lt hr_lt
  constructor
  · intro hH
    obtain ⟨i, j, hj, hval⟩ := isHStep_iff.mp hH
    have hne_ij : i ≠ j := by intro heq; subst heq; omega
    have hi_eq : i = r₁ := by
      by_contra hne
      have h1 := hval i
      have h2 := hQ_val i
      rw [if_pos rfl, if_neg hne_ij] at h1
      rw [if_neg hne] at h2
      by_cases hir : i = r₂
      · rw [if_pos hir] at h2; omega
      · rw [if_neg hir] at h2; omega
    have hj_eq : j = r₂ := by
      by_contra hne
      have h1 := hval j
      have h2 := hQ_val j
      rw [if_neg hne_ij.symm, if_pos rfl] at h1
      rw [if_neg hne] at h2
      by_cases hjr : j = r₁
      · rw [if_pos hjr] at h2; omega
      · rw [if_neg hjr] at h2; omega
    subst hi_eq; subst hj_eq; exact hj
  · intro hsucc
    exact isHStep_iff.mpr ⟨r₁, r₂, hsucc, hQ_val⟩

lemma mkVStep {n : ℕ} (P : Partition n) (r₁ r₂ : Fin n) (hlt : r₁ < r₂)
    (hgap : P.val r₂ + 2 = P.val r₁)
    (hmid : ∀ m : Fin n, r₁ < m → m < r₂ → P.val m = P.val r₁ - 1) :
    ∃ Q : Partition n, IsVStep P Q ∧ ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0) := by
  obtain ⟨Q, hQ⟩ := mkMove P r₁ r₂ hlt (by omega)
    (fun m hm1 hm2 => by have := hmid m hm1 hm2; omega)
  exact ⟨Q, isVStep_iff_rows.mpr ⟨r₁, r₂, hlt, hgap, hmid, hQ⟩, hQ⟩

lemma rowPrefix_of_move {n : ℕ} {P Q : Partition n} {r₁ r₂ : Fin n} (hr : r₁ < r₂)
    (hval : ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0)) :
    ∀ k ≤ n, rowPrefix Q k =
      rowPrefix P k - (if r₁.val < k ∧ k ≤ r₂.val then 1 else 0) := by
  have h1 : 1 ≤ P.val r₁ := by
    have := hval r₁
    rw [if_pos rfl, if_neg (ne_of_lt hr)] at this
    omega
  intro k hk
  have hsum : (rowPrefix Q k : ℤ) = (rowPrefix P k : ℤ) -
      (if r₁.val < k ∧ k ≤ r₂.val then 1 else 0) := by
    unfold rowPrefix
    push_cast
    simp_rw [hval]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hs1 : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k),
        if a = r₁ then (1 : ℤ) else 0) = if r₁.val < k then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    have hs2 : (∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k),
        if a = r₂ then (1 : ℤ) else 0) = if r₂.val < k then 1 else 0 := by
      simp [Finset.sum_ite_eq']
    rw [hs1, hs2]
    change r₁.val < r₂.val at hr
    by_cases h1k : r₁.val < k <;> by_cases h2k : r₂.val < k <;> simp [h1k, h2k] <;> omega
  by_cases hcond : r₁.val < k ∧ k ≤ r₂.val
  · rw [if_pos hcond] at hsum ⊢
    have hi_mem : r₁ ∈ Finset.univ.filter (fun a : Fin n => a.val < k) := by
      simp [hcond.1]
    have hpos : 1 ≤ rowPrefix P k := by
      unfold rowPrefix
      calc 1 ≤ P.val r₁ := h1
        _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => a.val < k), P.val a :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi_mem
    omega
  · rw [if_neg hcond, sub_zero] at hsum
    rw [if_neg hcond, Nat.sub_zero]
    exact Int.ofNat.inj hsum

lemma cover_exists {n : ℕ} {P Q : Partition n} (hPQ : StrictlyDominates P Q) :
    ∃ R : Partition n, (IsHStep P R ∨ IsVStep P R) ∧ Dominates R Q := by
  have hex : ∃ k : ℕ, k ≤ n ∧ rowPrefix Q k < rowPrefix P k := by
    by_contra hno
    push Not at hno
    exact hPQ.1 (rowPrefix_ext fun k hk => le_antisymm (hno k hk) (hPQ.2 k hk))
  classical
  let k₀ : ℕ := Nat.find hex
  have hk₀_spec : k₀ ≤ n ∧ rowPrefix Q k₀ < rowPrefix P k₀ := Nat.find_spec hex
  have hk₀_le : k₀ ≤ n := hk₀_spec.1
  have hk₀_lt_pref : rowPrefix Q k₀ < rowPrefix P k₀ := hk₀_spec.2
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hk0 : k₀ = 0 := by omega
    rw [hk0, rowPrefix_zero, rowPrefix_zero] at hk₀_lt_pref
    omega
  have hk₀_lt_n : k₀ < n := by
    rcases eq_or_lt_of_le hk₀_le with hkn | hlt
    · rw [hkn, rowPrefix_eq_sum Q le_rfl, rowPrefix_eq_sum P le_rfl] at hk₀_lt_pref
      omega
    · exact hlt
  let i₀ : Fin n := ⟨k₀ - 1, by omega⟩
  have hi₀_succ : i₀.val + 1 = k₀ := by dsimp [i₀]; omega
  have hpref_prev : rowPrefix P i₀.val = rowPrefix Q i₀.val := by
    have hlt_k₀ : i₀.val < k₀ := by omega
    have h1 := not_and.mp (Nat.find_min hex hlt_k₀) (by omega)
    have h2 := hPQ.2 i₀.val (by omega)
    omega
  have hQ_lt_P_i₀ : Q.val i₀ < P.val i₀ := by
    have h1 := hk₀_lt_pref
    rw [← hi₀_succ, rowPrefix_succ, rowPrefix_succ, hpref_prev] at h1
    omega
  let S₁ : Finset (Fin n) := Finset.univ.filter fun a : Fin n => i₀ ≤ a ∧ P.val a = P.val i₀
  have hS₁_ne : S₁.Nonempty := ⟨i₀, by simp [S₁]⟩
  let i : Fin n := S₁.max' hS₁_ne
  have hi_mem : i ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
  have hi₀_le_i : i₀ ≤ i := (Finset.mem_filter.mp hi_mem).2.1
  have hPi_eq : P.val i = P.val i₀ := (Finset.mem_filter.mp hi_mem).2.2
  have hi_lt : i.val + 1 < n := by
    by_contra hge
    have hi_last : i.val + 1 = n := by have := i.isLt; omega
    have hP_tail : ∀ a : Fin n, i₀ ≤ a → P.val a = P.val i₀ := by
      intro a ha
      have ha_le_i : a ≤ i := by change a.val ≤ i.val; omega
      exact le_antisymm (P.2.1 ha) (hPi_eq ▸ P.2.1 ha_le_i)
    by_cases hP1 : P.val i₀ = 1
    · have hQ_tail : ∀ a : Fin n, i₀ ≤ a → Q.val a = 0 := by
        intro a ha
        have hQa : Q.val a ≤ Q.val i₀ := Q.2.1 ha
        omega
      have hQn_eq : rowPrefix Q n = rowPrefix Q i₀.val := by
        unfold rowPrefix
        have hfilt : Finset.univ.filter (fun a : Fin n => a.val < n) =
            Finset.univ.filter (fun a : Fin n => a.val < i₀.val) ∪
            Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        rw [hfilt, Finset.sum_union]
        · have h0 : ∑ a ∈ Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val), Q.val a = 0 :=
            Finset.sum_eq_zero fun a ha => hQ_tail a (Finset.mem_filter.mp ha).2
          rw [h0, add_zero]
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
          omega
      rw [rowPrefix_eq_sum Q le_rfl, ← hpref_prev] at hQn_eq
      have hPn : rowPrefix P (i₀.val + 1) ≤ n := rowPrefix_le_n P _
      rw [rowPrefix_succ] at hPn
      omega
    · have hP2 : 2 ≤ P.val i₀ := by omega
      have hPall : ∀ a : Fin n, 2 ≤ P.val a := by
        intro a
        rcases le_total a i₀ with ha | ha
        · exact le_trans hP2 (P.2.1 ha)
        · rw [hP_tail a ha]; exact hP2
      have hsum_ge : 2 * n ≤ ∑ a : Fin n, P.val a := by
        calc 2 * n = ∑ _a : Fin n, 2 := by simp [mul_comm]
          _ ≤ ∑ a : Fin n, P.val a := Finset.sum_le_sum fun a _ => hPall a
      rw [P.2.2] at hsum_ge
      have : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i₀.isLt
      omega
  let i1 : Fin n := ⟨i.val + 1, hi_lt⟩
  have hPi1_lt : P.val i1 < P.val i := by
    have hle : P.val i1 ≤ P.val i := P.2.1 (show i ≤ i1 by change i.val ≤ i.val + 1; omega)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hi1_mem : i1 ∈ S₁ := by
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨le_trans hi₀_le_i (show i ≤ i1 by change i.val ≤ i.val + 1; omega), heq.trans hPi_eq⟩
    have hle_max : i1 ≤ i := Finset.le_max' S₁ i1 hi1_mem
    change i.val + 1 ≤ i.val at hle_max
    omega
  have hQ_le_P_on_mid : ∀ a : Fin n, i₀ ≤ a → a ≤ i → Q.val a < P.val a := by
    intro a ha1 ha2
    have hQa : Q.val a ≤ Q.val i₀ := Q.2.1 ha1
    have hPa : P.val a = P.val i₀ := le_antisymm (P.2.1 ha1) (hPi_eq ▸ P.2.1 ha2)
    omega
  by_cases hgap : P.val i1 + 2 ≤ P.val i
  · obtain ⟨R, hHR⟩ := mkHStep P i hi_lt hgap
    refine ⟨R, Or.inl (isHStep_iff.mpr ⟨i, hHR⟩), fun k hk => ?_⟩
    rw [rowPrefix_of_isHMove hHR k hk]
    by_cases hki : k = i.val + 1
    · rw [if_pos hki]
      have hlt_k : rowPrefix Q k < rowPrefix P k := by
        have hsplit : ∀ X : Partition n, rowPrefix X k = rowPrefix X i₀.val +
            ∑ a ∈ Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val ∧ a.val < k), X.val a := by
          intro X
          unfold rowPrefix
          have hunion : Finset.univ.filter (fun a : Fin n => a.val < k) =
              Finset.univ.filter (fun a : Fin n => a.val < i₀.val) ∪
              Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val ∧ a.val < k) := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor <;> intro h <;> omega
          rw [hunion, Finset.sum_union]
          rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
          omega
        rw [hsplit Q, hsplit P, hpref_prev]
        refine Nat.add_lt_add_left ?_ _
        refine Finset.sum_lt_sum (fun a ha => ?_) ⟨i₀, by simp [hki]; change i₀.val ≤ i.val; exact hi₀_le_i, hQ_lt_P_i₀⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact (hQ_le_P_on_mid a ha.1 (by change a.val ≤ i.val; omega)).le
      omega
    · rw [if_neg hki, Nat.sub_zero]
      exact hPQ.2 k hk
  · let c : ℕ := P.val i1
    have hPi_c : P.val i = c + 1 := by dsimp [c]; omega
    have hc_pos : 1 ≤ c := by
      by_contra h0
      have hc0 : c = 0 := by omega
      have hPi1 : P.val i₀ = 1 := by omega
      have hQ_tail : ∀ a : Fin n, i₀ ≤ a → Q.val a = 0 := by
        intro a ha
        have hQa : Q.val a ≤ Q.val i₀ := Q.2.1 ha
        omega
      have hQn_eq : rowPrefix Q n = rowPrefix Q i₀.val := by
        unfold rowPrefix
        have hfilt : Finset.univ.filter (fun a : Fin n => a.val < n) =
            Finset.univ.filter (fun a : Fin n => a.val < i₀.val) ∪
            Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; omega
        rw [hfilt, Finset.sum_union]
        · have h0' : ∑ a ∈ Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val), Q.val a = 0 :=
            Finset.sum_eq_zero fun a ha => hQ_tail a (Finset.mem_filter.mp ha).2
          rw [h0', add_zero]
        · rw [Finset.disjoint_left]
          intro a ha1 ha2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
          omega
      rw [rowPrefix_eq_sum Q le_rfl, ← hpref_prev] at hQn_eq
      have hPn : rowPrefix P (i₀.val + 1) ≤ n := rowPrefix_le_n P _
      rw [rowPrefix_succ] at hPn
      omega
    let S₂ : Finset (Fin n) := Finset.univ.filter fun a : Fin n => i < a ∧ P.val a < c
    have hS₂_ne : S₂.Nonempty := by
      by_contra hno
      rw [Finset.not_nonempty_iff_eq_empty] at hno
      have hge_c : ∀ a : Fin n, i < a → c ≤ P.val a := by
        intro a ha
        by_contra hlt
        have haS : a ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha, Nat.lt_of_not_le hlt⟩
        rw [hno] at haS
        simp at haS
      have hle_i_ge : ∀ a : Fin n, a ≤ i → 2 ≤ P.val a := by
        intro a ha
        have : P.val i ≤ P.val a := P.2.1 ha
        omega
      have hsum_split : (∑ a : Fin n, P.val a) =
          (∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ i), P.val a) +
          (∑ a ∈ Finset.univ.filter (fun a : Fin n => i < a), P.val a) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => a ≤ i)]
        congr 2; ext a; simp [not_le]
      have hcard1 : (Finset.univ.filter (fun a : Fin n => a ≤ i)).card = i.val + 1 := by
        have himg : Finset.image Fin.val (Finset.univ.filter fun a : Fin n => a ≤ i) =
            Finset.range (i.val + 1) := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
          constructor
          · rintro ⟨a, ha, rfl⟩; change a.val ≤ i.val at ha; omega
          · intro hm; exact ⟨⟨m, by omega⟩, by change m ≤ i.val; omega, rfl⟩
        have := congrArg Finset.card himg
        rwa [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
      have hcard2 : (Finset.univ.filter (fun a : Fin n => i < a)).card = n - (i.val + 1) := by
        have htot : (Finset.univ.filter (fun a : Fin n => a ≤ i)).card +
            (Finset.univ.filter (fun a : Fin n => i < a)).card = n := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (fun a => a ≤ i)
          simp only [Finset.card_univ, Fintype.card_fin, not_le] at this
          exact this
        omega
      have h1 : 2 * (i.val + 1) ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ i), P.val a := by
        calc 2 * (i.val + 1) = ∑ _a ∈ Finset.univ.filter (fun a : Fin n => a ≤ i), 2 := by
              rw [Finset.sum_const, hcard1, smul_eq_mul, mul_comm]
          _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => a ≤ i), P.val a :=
              Finset.sum_le_sum fun a ha => hle_i_ge a (Finset.mem_filter.mp ha).2
      have h2 : n - (i.val + 1) ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => i < a), P.val a := by
        calc n - (i.val + 1) = ∑ _a ∈ Finset.univ.filter (fun a : Fin n => i < a), 1 := by
              rw [Finset.sum_const, hcard2, smul_eq_mul, mul_one]
          _ ≤ ∑ a ∈ Finset.univ.filter (fun a : Fin n => i < a), P.val a :=
              Finset.sum_le_sum fun a ha => le_trans hc_pos (hge_c a (Finset.mem_filter.mp ha).2)
      rw [P.2.2] at hsum_split
      omega
    let j : Fin n := S₂.min' hS₂_ne
    have hj_mem : j ∈ S₂ := Finset.min'_mem S₂ hS₂_ne
    have hi_lt_j : i < j := (Finset.mem_filter.mp hj_mem).2.1
    have hPj_lt : P.val j < c := (Finset.mem_filter.mp hj_mem).2.2
    have hmid_c : ∀ m : Fin n, i < m → m < j → P.val m = c := by
      intro m hm1 hm2
      have hm_le : P.val m ≤ c := P.2.1 (show i1 ≤ m by change i.val + 1 ≤ m.val; exact hm1)
      have hm_ge : c ≤ P.val m := by
        by_contra hlt
        have hmS : m ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ m, hm1, Nat.lt_of_not_le hlt⟩
        have hmin := Finset.min'_le S₂ m hmS
        exact not_lt_of_ge hmin hm2
      omega
    have hpref_strict_range : ∀ k : ℕ, i₀.val < k → k ≤ j.val → rowPrefix Q k < rowPrefix P k := by
      intro k hk1 hk2
      have hsplit : ∀ X : Partition n, rowPrefix X k = rowPrefix X i₀.val +
          ∑ a ∈ Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val ∧ a.val < k), X.val a := by
        intro X
        unfold rowPrefix
        have hunion : Finset.univ.filter (fun a : Fin n => a.val < k) =
            Finset.univ.filter (fun a : Fin n => a.val < i₀.val) ∪
            Finset.univ.filter (fun a : Fin n => i₀.val ≤ a.val ∧ a.val < k) := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor <;> intro h <;> omega
        rw [hunion, Finset.sum_union]
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
        omega
      rw [hsplit Q, hsplit P, hpref_prev]
      refine Nat.add_lt_add_left ?_ _
      refine Finset.sum_lt_sum (fun a ha => ?_) ⟨i₀, by simp; omega, hQ_lt_P_i₀⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      rcases le_or_gt a i with hai | hia
      · exact (hQ_le_P_on_mid a ha.1 hai).le
      · have haj : a < j := by change a.val < j.val; omega
        have hPa : P.val a = c := hmid_c a hia haj
        have hQa : Q.val a ≤ Q.val i₀ := Q.2.1 ha.1
        omega
    by_cases hgap2 : P.val j + 2 ≤ c
    · let j' : Fin n := ⟨j.val - 1, by omega⟩
      have hj'_val : j'.val = j.val - 1 := rfl
      have hij' : i < j' := by
        by_contra hno
        have hj'_le : j'.val ≤ i.val := Nat.le_of_not_lt hno
        have hj_eq : j = i1 := Fin.ext (by dsimp [i1]; change i.val < j.val at hi_lt_j; omega)
        rw [hj_eq] at hPj_lt
        exact lt_irrefl c hPj_lt
      have hj'_succ : j'.val + 1 < n := by change i.val < j.val at hi_lt_j; have := j.isLt; omega
      have hPj' : P.val j' = c := hmid_c j' hij' (by change j'.val < j.val; change i.val < j.val at hi_lt_j; omega)
      have hgap_j' : P.val ⟨j'.val + 1, hj'_succ⟩ + 2 ≤ P.val j' := by
        have hjeq : (⟨j'.val + 1, hj'_succ⟩ : Fin n) = j :=
          Fin.ext (by change j'.val + 1 = j.val; change i.val < j.val at hi_lt_j; omega)
        rw [hjeq, hPj']
        exact hgap2
      obtain ⟨R, hHR⟩ := mkHStep P j' hj'_succ hgap_j'
      refine ⟨R, Or.inl (isHStep_iff.mpr ⟨j', hHR⟩), fun k hk => ?_⟩
      rw [rowPrefix_of_isHMove hHR k hk]
      by_cases hkj : k = j'.val + 1
      · rw [if_pos hkj]
        have hlt_k : rowPrefix Q k < rowPrefix P k := by
          have hi_lt' : i.val < j.val := hi_lt_j
          have hi₀_le' : i₀.val ≤ i.val := hi₀_le_i
          exact hpref_strict_range k (by omega) (by omega)
        omega
      · rw [if_neg hkj, Nat.sub_zero]
        exact hPQ.2 k hk
    · have hgap_V : P.val j + 2 = P.val i := by omega
      have hmid_V : ∀ m : Fin n, i < m → m < j → P.val m = P.val i - 1 := by
        intro m hm1 hm2
        rw [hmid_c m hm1 hm2, hPi_c]
        omega
      obtain ⟨R, hVR, hRval⟩ := mkVStep P i j hi_lt_j hgap_V hmid_V
      refine ⟨R, Or.inr hVR, fun k hk => ?_⟩
      rw [rowPrefix_of_move hi_lt_j hRval k hk]
      by_cases hcond : i.val < k ∧ k ≤ j.val
      · rw [if_pos hcond]
        have hlt_k : rowPrefix Q k < rowPrefix P k :=
          hpref_strict_range k (by change i₀.val ≤ i.val at hi₀_le_i; omega) hcond.2
        omega
      · rw [if_neg hcond, Nat.sub_zero]
        exact hPQ.2 k hk

/-- Prepends a partition `P` to a chain `c` of length `L`. -/
def prependChain {n L : ℕ} (P : Partition n) (c : Fin (L + 1) → Partition n) :
    Fin (L + 2) → Partition n :=
  Fin.cases P c

lemma prependChain_zero {n L : ℕ} (P : Partition n) (c : Fin (L + 1) → Partition n) :
    prependChain P c 0 = P := rfl

lemma prependChain_succ {n L : ℕ} (P : Partition n) (c : Fin (L + 1) → Partition n)
    (i : Fin (L + 1)) : prependChain P c i.succ = c i := rfl

lemma prependChain_last {n L : ℕ} (P : Partition n) (c : Fin (L + 1) → Partition n) :
    prependChain P c (Fin.last (L + 1)) = c (Fin.last L) := rfl

/-- Concatenates two chains sharing an endpoint. -/
def concatChain {n L₁ L₂ : ℕ} (c₁ : Fin (L₁ + 1) → Partition n)
    (c₂ : Fin (L₂ + 1) → Partition n) : Fin (L₁ + L₂ + 1) → Partition n :=
  fun i => if h : i.val ≤ L₁ then c₁ ⟨i.val, Nat.lt_succ_of_le h⟩ else c₂ ⟨i.val - L₁, by omega⟩

lemma concatChain_zero {n L₁ L₂ : ℕ} (c₁ : Fin (L₁ + 1) → Partition n)
    (c₂ : Fin (L₂ + 1) → Partition n) : concatChain c₁ c₂ 0 = c₁ 0 := by
  simp [concatChain]

lemma concatChain_last {n L₁ L₂ : ℕ} (c₁ : Fin (L₁ + 1) → Partition n)
    (c₂ : Fin (L₂ + 1) → Partition n) (hjoin : c₁ (Fin.last L₁) = c₂ 0) :
    concatChain c₁ c₂ (Fin.last (L₁ + L₂)) = c₂ (Fin.last L₂) := by
  dsimp [concatChain, Fin.last]
  split_ifs with h
  · have hL2 : L₂ = 0 := by omega
    subst hL2
    simpa [Fin.last] using hjoin
  · congr 1; ext; dsimp [Fin.last]; omega

lemma concatChain_step {n L₁ L₂ : ℕ} (c₁ : Fin (L₁ + 1) → Partition n)
    (c₂ : Fin (L₂ + 1) → Partition n) (hjoin : c₁ (Fin.last L₁) = c₂ 0)
    (i : Fin (L₁ + L₂)) :
    (i.val < L₁ ∧ ∃ j : Fin L₁, j.val = i.val ∧
      concatChain c₁ c₂ i.castSucc = c₁ j.castSucc ∧
      concatChain c₁ c₂ i.succ = c₁ j.succ) ∨
    (L₁ ≤ i.val ∧ ∃ j : Fin L₂, j.val = i.val - L₁ ∧
      concatChain c₁ c₂ i.castSucc = c₂ j.castSucc ∧
      concatChain c₁ c₂ i.succ = c₂ j.succ) := by
  by_cases hi : i.val < L₁
  · left
    refine ⟨hi, ⟨i.val, hi⟩, rfl, ?_, ?_⟩
    · dsimp [concatChain, Fin.castSucc]
      rw [dif_pos (by omega)]
    · dsimp [concatChain, Fin.succ]
      rw [dif_pos (by omega)]
  · right
    have hge : L₁ ≤ i.val := Nat.le_of_not_lt hi
    refine ⟨hge, ⟨i.val - L₁, by omega⟩, rfl, ?_, ?_⟩
    · dsimp [concatChain, Fin.castSucc]
      by_cases heq : i.val = L₁
      · rw [dif_pos (by omega)]
        simpa [Fin.last, heq] using hjoin
      · rw [dif_neg (by omega)]
    · dsimp [concatChain, Fin.succ]
      rw [dif_neg (by omega)]
      congr 1; apply Fin.ext; simp; omega

/-- Every strict dominance relation refines to an H/V cover chain of length at least `1`. -/
lemma refine_pair {n : ℕ} :
    ∀ d : ℕ, ∀ P Q : Partition n, rowDist P Q ≤ d → StrictlyDominates P Q →
      ∃ (M : ℕ) (e : Fin (M + 1) → Partition n),
        1 ≤ M ∧ e 0 = P ∧ e (Fin.last M) = Q ∧
        ∀ i : Fin M, IsHStep (e i.castSucc) (e i.succ) ∨ IsVStep (e i.castSucc) (e i.succ) := by
  intro d
  induction d with
  | zero =>
    intro P Q hd hPQ
    exfalso
    have hpos := rowDist_pos_of_strict hPQ
    omega
  | succ d ih =>
    intro P Q hd hPQ
    obtain ⟨R, hPR, hRQ⟩ := cover_exists hPQ
    have hPR_strict : StrictlyDominates P R := by
      rcases hPR with hH | hV
      · exact hH.1.1
      · exact hV.1.1
    by_cases hR_eq : R = Q
    · subst hR_eq
      refine ⟨1, ![P, R], le_rfl, rfl, rfl, fun i => ?_⟩
      fin_cases i
      exact hPR
    · have hRQ_strict : StrictlyDominates R Q := ⟨hR_eq, hRQ⟩
      have hdist_lt : rowDist R Q < rowDist P Q := rowDist_lt_of_strict hPR_strict hRQ
      obtain ⟨M, e, hM1, he0, heL, he_step⟩ := ih R Q (by omega) hRQ_strict
      refine ⟨M + 1, prependChain P e, by omega, rfl, heL, fun i => ?_⟩
      refine Fin.cases ?_ ?_ i
      · change IsHStep (prependChain P e 0) (prependChain P e (0 : Fin (M + 1)).succ) ∨
            IsVStep (prependChain P e 0) (prependChain P e (0 : Fin (M + 1)).succ)
        rw [prependChain_zero, prependChain_succ, he0]
        exact hPR
      · intro j
        exact he_step j

lemma refine_chain {n : ℕ} :
    ∀ (L : ℕ) (c : Fin (L + 1) → Partition n),
      (∀ i : Fin L, StrictlyDominates (c i.castSucc) (c i.succ)) →
      ∃ (K : ℕ) (e : Fin (K + 1) → Partition n),
        L ≤ K ∧ e 0 = c 0 ∧ e (Fin.last K) = c (Fin.last L) ∧
        ∀ i : Fin K, IsHStep (e i.castSucc) (e i.succ) ∨ IsVStep (e i.castSucc) (e i.succ) := by
  intro L
  induction L with
  | zero =>
    intro c _
    exact ⟨0, c, le_rfl, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ L ih =>
    intro c hc
    obtain ⟨M, e₁, hM1, he₁0, he₁L, he₁_step⟩ :=
      refine_pair (rowDist (c 0) (c 1)) (c 0) (c 1) le_rfl (hc 0)
    let c_tail : Fin (L + 1) → Partition n := fun i => c i.succ
    obtain ⟨K, e₂, hLK, he₂0, he₂L, he₂_step⟩ := ih c_tail (fun i => hc i.succ)
    have hjoin : e₁ (Fin.last M) = e₂ 0 := by rw [he₁L, he₂0]; rfl
    refine ⟨M + K, concatChain e₁ e₂, by omega, ?_, ?_, fun i => ?_⟩
    · rw [concatChain_zero, he₁0]
    · rw [concatChain_last e₁ e₂ hjoin, he₂L]; rfl
    · rcases concatChain_step e₁ e₂ hjoin i with ⟨_, j, _, h1, h2⟩ | ⟨_, j, _, h1, h2⟩
      · rw [h1, h2]; exact he₁_step j
      · rw [h1, h2]; exact he₂_step j

/-- Constructs a `Partition 14` from a row-length list of sum 14. -/
def mkPart14 (xs : List ℕ) (hanti : Antitone (fun i : Fin 14 => (xs[i.val]?).getD 0))
    (hsum : (∑ i : Fin 14, (xs[i.val]?).getD 0) = 14) : OMA.S_mo_347261.Partition 14 :=
  ⟨fun i => (xs[i.val]?).getD 0, hanti, hsum⟩

lemma part14_example :
    ∃ a b c d : OMA.S_mo_347261.Partition 14,
      HasRows a [5, 4, 3, 2] ∧ HasRows b [4, 4, 4, 2] ∧
      HasRows c [4, 4, 3, 3] ∧ HasRows d [4, 4, 3, 2, 1] ∧
      IsVStep a b ∧ ¬ IsHStep a b ∧ IsHStep b c ∧ IsVStep b c ∧
      IsHStep c d ∧ ¬ IsVStep c d := by
  let a : OMA.S_mo_347261.Partition 14 := mkPart14 [5, 4, 3, 2] (by decide) (by decide)
  let b : OMA.S_mo_347261.Partition 14 := mkPart14 [4, 4, 4, 2] (by decide) (by decide)
  let c : OMA.S_mo_347261.Partition 14 := mkPart14 [4, 4, 3, 3] (by decide) (by decide)
  let d : OMA.S_mo_347261.Partition 14 := mkPart14 [4, 4, 3, 2, 1] (by decide) (by decide)
  have ha : HasRows a [5, 4, 3, 2] := fun _ => rfl
  have hb : HasRows b [4, 4, 4, 2] := fun _ => rfl
  have hc : HasRows c [4, 4, 3, 3] := fun _ => rfl
  have hd : HasRows d [4, 4, 3, 2, 1] := fun _ => rfl
  have hab_V : IsVStep a b := by
    refine isVStep_iff_rows.mpr ⟨0, 2, by decide, by decide, ?_, ?_⟩
    · intro m hm1 hm2
      fin_cases m <;> simp at hm1 hm2 <;> decide
    · intro x
      fin_cases x <;> decide
  have hab_notH : ¬ IsHStep a b := by
    intro hH
    obtain ⟨i, j, hj, hval⟩ := isHStep_iff.mp hH
    have h0 := hval 0
    have h1 := hval 1
    have hij : i ≠ j := by intro h; subst h; omega
    by_cases hi0 : i = 0
    · have hj1 : j = 1 := Fin.ext (by omega)
      subst hi0; subst hj1
      have : (b.val 1 : ℤ) = (a.val 1 : ℤ) + 1 := by simpa using h1
      revert this; decide
    · have hi0' : (0 : Fin 14) ≠ i := Ne.symm hi0
      have hj0' : (0 : Fin 14) ≠ j := fun h => by have := congrArg Fin.val h; omega
      have : (b.val 0 : ℤ) = (a.val 0 : ℤ) := by simpa [hi0', hj0'] using h0
      revert this; decide
  have hbc_move : IsHMove b c 2 := by
    refine ⟨3, rfl, fun x => ?_⟩
    fin_cases x <;> decide
  have hbc_H : IsHStep b c := isHStep_iff.mpr ⟨2, hbc_move⟩
  have hbc_V : IsVStep b c :=
    (isVStep_of_isHMove_iff hbc_move).mpr ⟨3, rfl, by decide⟩
  have hcd_move : IsHMove c d 3 := by
    refine ⟨4, rfl, fun x => ?_⟩
    fin_cases x <;> decide
  have hcd_H : IsHStep c d := isHStep_iff.mpr ⟨3, hcd_move⟩
  have hcd_notV : ¬ IsVStep c d := by
    intro hV
    obtain ⟨j, hj, hgap⟩ := (isVStep_of_isHMove_iff hcd_move).mp hV
    have hj4 : j = 4 := Fin.ext (by omega)
    subst hj4
    revert hgap; decide
  exact ⟨a, b, c, d, ha, hb, hc, hd, hab_V, hab_notH, hbc_H, hbc_V, hcd_H, hcd_notV⟩

/-- Gap between consecutive row lengths `x` and `x + 1`. -/
def gap {n : ℕ} (X : Partition n) (x : ℕ) (hx : x + 1 < n) : ℕ :=
  X.val ⟨x, by omega⟩ - X.val ⟨x + 1, hx⟩

lemma gap_ge_two_of_isHMove {n : ℕ} {P Q : Partition n} {s : Fin n} (h : IsHMove P Q s) :
    ∃ hs : s.val + 1 < n, 2 ≤ gap P s.val hs := by
  obtain ⟨j, hj, hval⟩ := h
  have hs : s.val + 1 < n := by have := j.isLt; omega
  have hj_eq : j = ⟨s.val + 1, hs⟩ := Fin.ext hj
  have hPs : P.val s - 1 = Q.val s := by
    have := hval s
    have hne : s ≠ j := by intro heq; subst heq; omega
    rw [if_pos rfl, if_neg hne] at this; omega
  have hPj : P.val j + 1 = Q.val j := by
    have := hval j
    have hne : j ≠ s := by intro heq; subst heq; omega
    rw [if_neg hne, if_pos rfl] at this; omega
  have hQanti : Q.val j ≤ Q.val s := Q.2.1 (show s ≤ j by change s.val ≤ j.val; omega)
  refine ⟨hs, ?_⟩
  dsimp [gap]
  rw [← hj_eq]
  omega

lemma two_step_swap {n : ℕ} {P Q R : Partition n} {r₁ r₂ s : Fin n}
    (hr_gap : r₁.val + 2 ≤ r₂.val)
    (hP_gap : P.val r₂ + 2 = P.val r₁)
    (hP_mid : ∀ m : Fin n, r₁ < m → m < r₂ → P.val m = P.val r₁ - 1)
    (hQ_val : ∀ a : Fin n, (Q.val a : ℤ) =
      (P.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0))
    (hQR : IsHMove Q R s)
    (hcase : (s.val + 1 ≠ r₁.val ∧ s ≠ r₂) ∨
      (∃ hs : s.val + 1 < n, 3 ≤ gap Q s.val hs)) :
    ∃ Q₁ : Partition n, IsHStep P Q₁ ∧
      ∃ (M : ℕ) (e : Fin (M + 1) → Partition n),
        1 ≤ M ∧ e 0 = Q₁ ∧ e (Fin.last M) = R ∧
        ∀ i : Fin M, IsHStep (e i.castSucc) (e i.succ) ∨ IsVStep (e i.castSucc) (e i.succ) := by
  obtain ⟨s', hs', hR_val⟩ := hQR
  have hs_lt : s.val + 1 < n := by have := s'.isLt; omega
  have hs'_eq : s' = ⟨s.val + 1, hs_lt⟩ := Fin.ext hs'
  have hr_lt : r₁ < r₂ := by change r₁.val < r₂.val; omega
  have hr_ne : r₁ ≠ r₂ := ne_of_lt hr_lt
  have hs_ne : s ≠ s' := by intro h; subst h; omega
  let c : ℕ := P.val r₁ - 1
  have hPr1 : P.val r₁ = c + 1 := by dsimp [c]; omega
  have hPr2 : P.val r₂ = c - 1 := by dsimp [c]; omega
  have hQr_const : ∀ m : Fin n, r₁ ≤ m → m ≤ r₂ → Q.val m = c := by
    intro m hm1 hm2
    rcases eq_or_lt_of_le hm1 with hm1_eq | hm1'
    · rw [← hm1_eq]
      have := hQ_val r₁; rw [if_pos rfl, if_neg hr_ne] at this; omega
    · rcases eq_or_lt_of_le hm2 with hm2_eq | hm2'
      · rw [hm2_eq]
        have := hQ_val r₂; rw [if_neg hr_ne.symm, if_pos rfl] at this; omega
      · have := hQ_val m
        rw [if_neg (ne_of_gt hm1'), if_neg (ne_of_lt hm2')] at this
        have hmP := hP_mid m hm1' hm2'
        omega
  have hQ_gap2 : Q.val s' + 2 ≤ Q.val s := by
    have := gap_ge_two_of_isHMove ⟨s', hs', hR_val⟩
    rcases this with ⟨hs2, hg2⟩
    dsimp [gap] at hg2
    have heq : (⟨s.val + 1, hs2⟩ : Fin n) = s' := Fin.ext hs'.symm
    rw [heq] at hg2
    omega
  have hnot_in_mid : ¬ (r₁.val ≤ s.val ∧ s.val < r₂.val) := by
    rintro ⟨h1, h2⟩
    have hQs := hQr_const s h1 (le_of_lt h2)
    have hQs' := hQr_const s' (by change r₁.val ≤ s'.val; omega) (by change s'.val ≤ r₂.val; omega)
    omega
  by_cases hdisj : s.val + 1 < r₁.val ∨ r₂.val < s.val
  · have hPs : P.val s = Q.val s := by
      have hne1 : s ≠ r₁ := fun h => by subst h; omega
      have hne2 : s ≠ r₂ := fun h => by subst h; omega
      have := hQ_val s; rw [if_neg hne1, if_neg hne2] at this; omega
    have hPs' : P.val s' = Q.val s' := by
      have hne1 : s' ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
      have hne2 : s' ≠ r₂ := fun h => by have := congrArg Fin.val h; omega
      have := hQ_val s'; rw [if_neg hne1, if_neg hne2] at this; omega
    have hP_gap_s : P.val ⟨s.val + 1, hs_lt⟩ + 2 ≤ P.val s := by rw [← hs'_eq]; omega
    obtain ⟨Q₁, hPQ₁⟩ := mkHStep P s hs_lt hP_gap_s
    obtain ⟨s'₁, hs'₁, hQ₁_val⟩ := hPQ₁
    have hs'₁_eq : s'₁ = s' := Fin.ext (by omega)
    rw [hs'₁_eq] at hQ₁_val
    have hQ₁_r1 : Q₁.val r₁ = P.val r₁ := by
      have hne1 : r₁ ≠ s := fun h => by subst h; omega
      have hne2 : r₁ ≠ s' := fun h => by have := congrArg Fin.val h; omega
      have := hQ₁_val r₁; rw [if_neg hne1, if_neg hne2] at this; omega
    have hQ₁_r2 : Q₁.val r₂ = P.val r₂ := by
      have hne1 : r₂ ≠ s := fun h => by subst h; omega
      have hne2 : r₂ ≠ s' := fun h => by have := congrArg Fin.val h; omega
      have := hQ₁_val r₂; rw [if_neg hne1, if_neg hne2] at this; omega
    have hQ₁_mid : ∀ m : Fin n, r₁ < m → m < r₂ → Q₁.val m = Q₁.val r₁ - 1 := by
      intro m hm1 hm2
      have hne1 : m ≠ s := fun h => by
        have := congrArg Fin.val h; change r₁.val < m.val at hm1; change m.val < r₂.val at hm2; omega
      have hne2 : m ≠ s' := fun h => by
        have := congrArg Fin.val h; change r₁.val < m.val at hm1; change m.val < r₂.val at hm2; omega
      have := hQ₁_val m; rw [if_neg hne1, if_neg hne2] at this
      have := hP_mid m hm1 hm2
      omega
    have hR_from_Q₁ : ∀ a : Fin n, (R.val a : ℤ) =
        (Q₁.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂ then 1 else 0) := by
      intro a
      have ha1 := hQ_val a
      have ha2 := hR_val a
      have ha3 := hQ₁_val a
      omega
    have hQ₁R : IsVStep Q₁ R :=
      isVStep_iff_rows.mpr ⟨r₁, r₂, hr_lt, by omega, hQ₁_mid, hR_from_Q₁⟩
    refine ⟨Q₁, isHStep_iff.mpr ⟨s, s', hs', hQ₁_val⟩, 1, ![Q₁, R], le_rfl, rfl, rfl, fun i => ?_⟩
    fin_cases i
    exact Or.inr hQ₁R
  · have h3 : ∃ hs : s.val + 1 < n, 3 ≤ gap Q s.val hs := by
      rcases hcase with ⟨h1, h2⟩ | h
      · exfalso
        have : s.val + 1 = r₁.val ∨ s.val = r₂.val := by omega
        rcases this with h | h
        · exact h1 h
        · exact h2 (Fin.ext h)
      · exact h
    obtain ⟨hs2, hgap3⟩ := h3
    have hQ_gap3 : Q.val s' + 3 ≤ Q.val s := by
      dsimp [gap] at hgap3
      have heq : (⟨s.val + 1, hs2⟩ : Fin n) = s' := Fin.ext hs'.symm
      rw [heq] at hgap3
      omega
    have hcase_loc : s.val + 1 = r₁.val ∨ s = r₂ := by
      by_cases hlt1 : s.val < r₁.val
      · left; omega
      · right; apply Fin.ext; omega
    rcases hcase_loc with hsr1 | rfl
    · have hs'_r1 : s' = r₁ := Fin.ext (by omega)
      have hPs : P.val s = Q.val s := by
        have := hQ_val s
        rw [if_neg (fun h => by subst h; omega), if_neg (fun h => by subst h; omega)] at this
        omega
      have hQs' : Q.val s' = c := by rw [hs'_r1]; exact hQr_const r₁ le_rfl hr_lt.le
      have hP_gap_s : P.val ⟨s.val + 1, hs_lt⟩ + 2 ≤ P.val s := by
        rw [← hs'_eq, hs'_r1, hPr1]
        omega
      obtain ⟨Q₁, s₁', hs₁', hQ₁_val⟩ := mkHStep P s hs_lt hP_gap_s
      have hs₁'_eq : s₁' = r₁ := Fin.ext (by omega)
      rw [hs₁'_eq] at hQ₁_val
      have hr1_succ : r₁.val + 1 < n := by have := r₂.isLt; omega
      let r₁' : Fin n := ⟨r₁.val + 1, hr1_succ⟩
      have hr1'_lt_r2 : r₁' < r₂ := by change r₁.val + 1 < r₂.val; omega
      have hQ₁_r1 : Q₁.val r₁ = c + 2 := by
        have := hQ₁_val r₁; rw [if_neg (fun h => by subst h; omega), if_pos rfl] at this; omega
      have hQ₁_r1' : Q₁.val r₁' = c := by
        have hne1 : r₁' ≠ s := fun h => by have := congrArg Fin.val h; dsimp [r₁'] at this; omega
        have hne2 : r₁' ≠ r₁ := fun h => by have := congrArg Fin.val h; dsimp [r₁'] at this; omega
        have := hQ₁_val r₁'; rw [if_neg hne1, if_neg hne2] at this
        have := hP_mid r₁' (by change r₁.val < r₁.val + 1; omega) hr1'_lt_r2
        omega
      obtain ⟨Q₂, r₂'', hr₂'', hQ₂_val⟩ := mkHStep Q₁ r₁ hr1_succ (by change Q₁.val r₁' + 2 ≤ Q₁.val r₁; omega)
      have hr₂''_eq : r₂'' = r₁' := Fin.ext (by dsimp [r₁']; omega)
      rw [hr₂''_eq] at hQ₂_val
      have hQ₂_r1' : Q₂.val r₁' = c + 1 := by
        have := hQ₂_val r₁'; rw [if_neg (ne_of_gt (show r₁ < r₁' by change r₁.val < r₁.val + 1; omega)), if_pos rfl] at this
        omega
      have hQ₂_r2 : Q₂.val r₂ = c - 1 := by
        have hne1 : r₂ ≠ s := fun h => by subst h; omega
        have hne2 : r₂ ≠ r₁ := hr_ne.symm
        have hne3 : r₂ ≠ r₁' := ne_of_gt hr1'_lt_r2
        have h1 := hQ₁_val r₂; rw [if_neg hne1, if_neg hne2] at h1
        have h2 := hQ₂_val r₂; rw [if_neg hne2, if_neg hne3] at h2
        omega
      have hQ₂_mid : ∀ m : Fin n, r₁' < m → m < r₂ → Q₂.val m = Q₂.val r₁' - 1 := by
        intro m hm1 hm2
        have hm1' : r₁ < m := lt_trans (show r₁ < r₁' by change r₁.val < r₁.val + 1; omega) hm1
        have hne_s : m ≠ s := fun h => by subst h; change r₁.val < m.val at hm1'; omega
        have h1 := hQ₁_val m; rw [if_neg hne_s, if_neg (ne_of_gt hm1')] at h1
        have h2 := hQ₂_val m; rw [if_neg (ne_of_gt hm1'), if_neg (ne_of_gt hm1)] at h2
        have := hP_mid m hm1' hm2
        omega
      have hR_from_Q₂ : ∀ a : Fin n, (R.val a : ℤ) =
          (Q₂.val a : ℤ) - (if a = r₁' then 1 else 0) + (if a = r₂ then 1 else 0) := by
        intro a
        have ha_Q := hQ_val a
        have ha_R := hR_val a
        have ha_Q₁ := hQ₁_val a
        have ha_Q₂ := hQ₂_val a
        rw [hs'_r1] at ha_R
        by_cases ha_r1 : a = r₁ <;> by_cases ha_r1' : a = r₁' <;> by_cases ha_r2 : a = r₂ <;>
          by_cases ha_s : a = s <;> simp [ha_r1, ha_r1', ha_r2, ha_s] at ha_Q ha_R ha_Q₁ ha_Q₂ ⊢ <;> omega
      have hQ₂R : IsVStep Q₂ R :=
        isVStep_iff_rows.mpr ⟨r₁', r₂, hr1'_lt_r2, by omega, hQ₂_mid, hR_from_Q₂⟩
      refine ⟨Q₁, isHStep_iff.mpr ⟨s, r₁, hsr1.symm, hQ₁_val⟩, 2, ![Q₁, Q₂, R], by decide, rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact Or.inl (isHStep_iff.mpr ⟨r₁, r₁', rfl, hQ₂_val⟩)
      · exact Or.inr hQ₂R
    · have hPs' : P.val s' = Q.val s' := by
        have hne1 : s' ≠ r₁ := fun h => by have := congrArg Fin.val h; omega
        have hne2 : s' ≠ s := hs_ne.symm
        have := hQ_val s'; rw [if_neg hne1, if_neg hne2] at this; omega
      have hQs : Q.val s = c := hQr_const s hr_lt.le le_rfl
      have hP_gap_s : P.val ⟨s.val + 1, hs_lt⟩ + 2 ≤ P.val s := by
        rw [← hs'_eq, hPr2]; omega
      obtain ⟨Q₁, s₁', hs₁', hQ₁_val⟩ := mkHStep P s hs_lt hP_gap_s
      have hs₁'_eq : s₁' = s' := Fin.ext (by omega)
      rw [hs₁'_eq] at hQ₁_val
      have hr2_pos : 1 ≤ s.val := by omega
      let r₂' : Fin n := ⟨s.val - 1, by omega⟩
      have hr1_lt_r2' : r₁ < r₂' := by change r₁.val < s.val - 1; omega
      have hr2'_lt_s : r₂' < s := by change s.val - 1 < s.val; omega
      have hQ₁_s : Q₁.val s = c - 2 := by
        have := hQ₁_val s; rw [if_pos rfl, if_neg hs_ne] at this; omega
      have hQ₁_r2' : Q₁.val r₂' = c := by
        have hne1 : r₂' ≠ s := ne_of_lt hr2'_lt_s
        have hne2 : r₂' ≠ s' := fun h => by have := congrArg Fin.val h; dsimp [r₂'] at this; omega
        have := hQ₁_val r₂'; rw [if_neg hne1, if_neg hne2] at this
        have := hP_mid r₂' hr1_lt_r2' hr2'_lt_s
        omega
      have hr2'_succ : r₂'.val + 1 < n := by dsimp [r₂']; omega
      obtain ⟨Q₂, s₂', hs₂', hQ₂_val⟩ := mkHStep Q₁ r₂' hr2'_succ
        (by have heq : (⟨r₂'.val + 1, hr2'_succ⟩ : Fin n) = s := Fin.ext (by dsimp [r₂']; omega)
            rw [heq]; omega)
      have hr2'_val : r₂'.val = s.val - 1 := rfl
      have hs₂'_eq : s₂' = s := Fin.ext (by omega)
      rw [hs₂'_eq] at hQ₂_val
      have hQ₂_r1 : Q₂.val r₁ = c + 1 := by
        have hne_s : r₁ ≠ s := hr_ne
        have hne_s' : r₁ ≠ s' := fun h => by have := congrArg Fin.val h; omega
        have hne_r2' : r₁ ≠ r₂' := ne_of_lt hr1_lt_r2'
        have h1 := hQ₁_val r₁; rw [if_neg hne_s, if_neg hne_s'] at h1
        have h2 := hQ₂_val r₁; rw [if_neg hne_r2', if_neg hne_s] at h2
        omega
      have hQ₂_r2' : Q₂.val r₂' = c - 1 := by
        have := hQ₂_val r₂'; rw [if_pos rfl, if_neg (ne_of_lt hr2'_lt_s)] at this; omega
      have hQ₂_mid : ∀ m : Fin n, r₁ < m → m < r₂' → Q₂.val m = Q₂.val r₁ - 1 := by
        intro m hm1 hm2
        have hm_lt_s : m < s := lt_trans hm2 hr2'_lt_s
        have hne_s' : m ≠ s' := fun h => by have := congrArg Fin.val h; change m.val < s.val at hm_lt_s; omega
        have h1 := hQ₁_val m; rw [if_neg (ne_of_lt hm_lt_s), if_neg hne_s'] at h1
        have h2 := hQ₂_val m; rw [if_neg (ne_of_lt hm2), if_neg (ne_of_lt hm_lt_s)] at h2
        have := hP_mid m hm1 hm_lt_s
        omega
      have hR_from_Q₂ : ∀ a : Fin n, (R.val a : ℤ) =
          (Q₂.val a : ℤ) - (if a = r₁ then 1 else 0) + (if a = r₂' then 1 else 0) := by
        intro a
        have ha_Q := hQ_val a
        have ha_R := hR_val a
        have ha_Q₁ := hQ₁_val a
        have ha_Q₂ := hQ₂_val a
        by_cases ha_r1 : a = r₁ <;> by_cases ha_r2' : a = r₂' <;> by_cases ha_s : a = s <;>
          by_cases ha_s' : a = s' <;> simp [ha_r1, ha_r2', ha_s, ha_s'] at ha_Q ha_R ha_Q₁ ha_Q₂ ⊢ <;> omega
      have hQ₂R : IsVStep Q₂ R :=
        isVStep_iff_rows.mpr ⟨r₁, r₂', hr1_lt_r2', by omega, hQ₂_mid, hR_from_Q₂⟩
      refine ⟨Q₁, isHStep_iff.mpr ⟨s, s', hs', hQ₁_val⟩, 2, ![Q₁, Q₂, R], by decide, rfl, rfl, fun i => ?_⟩
      fin_cases i
      · exact Or.inl (isHStep_iff.mpr ⟨r₂', s, by dsimp [r₂']; omega, hQ₂_val⟩)
      · exact Or.inr hQ₂R

lemma h_commute {n : ℕ} {A B C : Partition n} {a b : Fin n}
    (hab : IsHMove A B a) (hbc : IsHMove B C b) (hne : a ≠ b)
    (hb_succ : b.val + 1 < n) (hgap : A.val ⟨b.val + 1, hb_succ⟩ + 2 ≤ A.val b) :
    ∃ B' : Partition n, IsHMove A B' b ∧ IsHMove B' C a := by
  obtain ⟨a', ha', hB_val⟩ := hab
  obtain ⟨b', hb', hC_val⟩ := hbc
  obtain ⟨B', b'', hb'', hB'_val⟩ := mkHStep A b hb_succ hgap
  have hb''_eq : b'' = b' := Fin.ext (by omega)
  rw [hb''_eq] at hB'_val
  refine ⟨B', ⟨b', hb', hB'_val⟩, a', ha', fun x => ?_⟩
  have h1 := hB_val x
  have h2 := hC_val x
  have h3 := hB'_val x
  omega

lemma gap_le_after_HMove {n : ℕ} {P Q : Partition n} {a b : Fin n}
    (hab : IsHMove P Q a) (hne : a ≠ b) (hb : b.val + 1 < n) :
    gap P b.val hb ≤ gap Q b.val hb := by
  obtain ⟨a', ha', hQ_val⟩ := hab
  let b1 : Fin n := ⟨b.val + 1, hb⟩
  have h1 := hQ_val b
  have h2 := hQ_val b1
  have hne1 : b ≠ a := hne.symm
  have ha'_val : a'.val = a.val + 1 := by omega
  have hb1_val : b1.val = b.val + 1 := rfl
  dsimp [gap]
  change P.val b - P.val b1 ≤ Q.val b - Q.val b1
  have hPanti : P.val b1 ≤ P.val b := P.2.1 (by change b.val ≤ b.val + 1; omega)
  by_cases hb_a' : b = a'
  · have hb1_ne_a : b1 ≠ a := fun h => by have := congrArg Fin.val h; have := congrArg Fin.val hb_a'; omega
    have hb1_ne_a' : b1 ≠ a' := fun h => by have := congrArg Fin.val h; have := congrArg Fin.val hb_a'; omega
    rw [if_neg hne1, if_pos hb_a'] at h1
    rw [if_neg hb1_ne_a, if_neg hb1_ne_a'] at h2
    omega
  · have hb1_ne_a' : b1 ≠ a' := fun h => by
      have hv := congrArg Fin.val h
      apply hne
      exact Fin.ext (by omega)
    rw [if_neg hne1, if_neg hb_a'] at h1
    rw [if_neg hb1_ne_a'] at h2
    split_ifs at h2 <;> omega

lemma gap_le_after_H_chain {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ m) (P : Fin (m + 1) → Partition n) (s : Fin m → Fin n) (b : Fin n)
      (hb : b.val + 1 < n),
      (∀ t : Fin m, IsHMove (P t.castSucc) (P t.succ) (s t)) →
      (∀ t : Fin m, t.val < k → s t ≠ b) →
      gap (P 0) b.val hb ≤ gap (P ⟨k, Nat.lt_succ_of_le hk⟩) b.val hb := by
  intro k
  induction k with
  | zero =>
    intro m hk P s b hb _ _
    exact le_rfl
  | succ k ih =>
    intro m hk P s b hb hP hs_ne
    have hk' : k ≤ m := by omega
    have h1 := ih m hk' P s b hb hP (fun t ht => hs_ne t (by omega))
    let tk : Fin m := ⟨k, by omega⟩
    have h2 := gap_le_after_HMove (hP tk) (hs_ne tk (by dsimp [tk]; omega)) hb
    exact le_trans h1 h2

lemma abelian_reorder_H {n : ℕ} :
    ∀ (k m : ℕ) (hk : k ≤ m) (P : Fin (m + 2) → Partition n) (s : Fin (m + 1) → Fin n),
      (∀ t : Fin (m + 1), IsHMove (P t.castSucc) (P t.succ) (s t)) →
      (∀ t : Fin (m + 1), t.val < k → s t ≠ s ⟨k, Nat.lt_succ_of_le hk⟩) →
      (∃ hb : (s ⟨k, Nat.lt_succ_of_le hk⟩).val + 1 < n,
        2 ≤ gap (P 0) (s ⟨k, Nat.lt_succ_of_le hk⟩).val hb) →
      ∃ Q : Partition n, IsHMove (P 0) Q (s ⟨k, Nat.lt_succ_of_le hk⟩) ∧
        ∃ (e : Fin (m + 1) → Partition n), e 0 = Q ∧ e (Fin.last m) = P (Fin.last (m + 1)) ∧
          ∀ t : Fin m, ∃ u : Fin n, IsHMove (e t.castSucc) (e t.succ) u := by
  intro k
  induction k with
  | zero =>
    intro m hk P s hP _ _
    refine ⟨P 1, ?_, fun i => P i.succ, rfl, rfl, fun t => ⟨s t.succ, ?_⟩⟩
    · simpa using hP 0
    · simpa using hP t.succ
  | succ k ih =>
    intro m hk P s hP hs_ne ⟨hb, hgap0⟩
    let b := s ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hgap_k := gap_le_after_H_chain k (m + 1) (by omega) P s b hb hP
      (fun t ht => hs_ne t (by omega))
    have hgap_k' : (P ⟨k, by omega⟩).val ⟨b.val + 1, hb⟩ + 2 ≤ (P ⟨k, by omega⟩).val b := by
      have := le_trans hgap0 hgap_k
      dsimp [gap] at this
      omega
    let tk : Fin (m + 1) := ⟨k, by omega⟩
    let tk1 : Fin (m + 1) := ⟨k + 1, Nat.lt_succ_of_le hk⟩
    have hP_tk : IsHMove (P ⟨k, by omega⟩) (P ⟨k + 1, by omega⟩) (s tk) := by
      simpa [tk, Fin.castSucc, Fin.succ] using hP tk
    have hP_tk1 : IsHMove (P ⟨k + 1, by omega⟩) (P ⟨k + 2, by omega⟩) b := by
      simpa [tk1, b, Fin.castSucc, Fin.succ] using hP tk1
    have hne_kb : s tk ≠ b := hs_ne tk (by dsimp [tk]; omega)
    obtain ⟨B', hB'1, hB'2⟩ := h_commute hP_tk hP_tk1 hne_kb hb hgap_k'
    let P' : Fin (m + 2) → Partition n := fun i => if i.val = k + 1 then B' else P i
    let s' : Fin (m + 1) → Fin n := fun t =>
      if t.val = k then b else if t.val = k + 1 then s tk else s t
    have hP'0 : P' 0 = P 0 := by simp [P']
    have hP'last : P' (Fin.last (m + 1)) = P (Fin.last (m + 1)) := by
      dsimp [P', Fin.last]; rw [if_neg (by omega)]
    have hs'k : s' ⟨k, Nat.lt_succ_of_le (by omega : k ≤ m)⟩ = b := by simp [s']
    have hP'steps : ∀ t : Fin (m + 1), IsHMove (P' t.castSucc) (P' t.succ) (s' t) := by
      intro t
      by_cases htk : t.val = k
      · have h1 : P' t.castSucc = P ⟨k, by omega⟩ := by
          dsimp [P', Fin.castSucc]; rw [if_neg (by omega)]; congr 1; ext; exact htk
        have h2 : P' t.succ = B' := by
          dsimp [P', Fin.succ]; rw [if_pos (by omega)]
        have hs't : s' t = b := by dsimp [s']; rw [if_pos htk]
        rw [h1, h2, hs't]; exact hB'1
      · by_cases htk1 : t.val = k + 1
        · have h1 : P' t.castSucc = B' := by
            dsimp [P', Fin.castSucc]; rw [if_pos htk1]
          have h2 : P' t.succ = P ⟨k + 2, by omega⟩ := by
            dsimp [P', Fin.succ]; rw [if_neg (by omega)]; congr 1; ext; dsimp; omega
          have hs't : s' t = s tk := by dsimp [s']; rw [if_neg htk, if_pos htk1]
          rw [h1, h2, hs't]; exact hB'2
        · have h1 : P' t.castSucc = P t.castSucc := by
            dsimp [P', Fin.castSucc]; rw [if_neg htk1]
          have h2 : P' t.succ = P t.succ := by
            dsimp [P', Fin.succ]; rw [if_neg (by omega)]
          have hs't : s' t = s t := by dsimp [s']; rw [if_neg htk, if_neg htk1]
          rw [h1, h2, hs't]; exact hP t
    have hs'_ne : ∀ t : Fin (m + 1), t.val < k → s' t ≠ s' ⟨k, Nat.lt_succ_of_le (by omega)⟩ := by
      intro t ht
      rw [hs'k]
      have ht' : s' t = s t := by dsimp [s']; rw [if_neg (by omega), if_neg (by omega)]
      rw [ht']
      exact hs_ne t (by omega)
    have hgap_b : ∃ hb' : (s' ⟨k, Nat.lt_succ_of_le (by omega : k ≤ m)⟩).val + 1 < n,
        2 ≤ gap (P' 0) (s' ⟨k, Nat.lt_succ_of_le (by omega : k ≤ m)⟩).val hb' := by
      refine ⟨by rw [hs'k]; exact hb, ?_⟩
      simpa [hP'0, hs'k] using hgap0
    obtain ⟨Q, hQ, e, he0, heL, he_steps⟩ :=
      ih m (by omega) P' s' hP'steps hs'_ne hgap_b
    rw [hP'0, hs'k] at hQ
    rw [hP'last] at heL
    exact ⟨Q, hQ, e, he0, heL, he_steps⟩

lemma block_swap {n : ℕ} (m : ℕ) (P₀ : Partition n) (P : Fin (m + 2) → Partition n)
    (hV₀ : IsVStep P₀ (P 0))
    (hr_only : ¬ IsHStep P₀ (P 0))
    (s : Fin (m + 1) → Fin n)
    (hH_steps : ∀ t : Fin (m + 1), IsHMove (P t.castSucc) (P t.succ) (s t)) :
    (∀ t : Fin (m + 1), IsVStep (P t.castSucc) (P t.succ)) ∨
    (∃ Q : Partition n, IsHStep P₀ Q ∧
      ∃ (M : ℕ) (e : Fin (M + 1) → Partition n),
        m + 1 ≤ M ∧ e 0 = Q ∧ e (Fin.last M) = P (Fin.last (m + 1)) ∧
        ∀ i : Fin M, IsHStep (e i.castSucc) (e i.succ) ∨ IsVStep (e i.castSucc) (e i.succ)) := by
  obtain ⟨r₁, r₂, hr_lt, hP₀_gap, hP₀_mid, hP₀_val⟩ := isVStep_iff_rows.mp hV₀
  have hr_gap : r₁.val + 2 ≤ r₂.val := by
    have hne : r₂.val ≠ r₁.val + 1 := fun h => hr_only ((isHStep_of_isVStep_iff hr_lt hP₀_val).mpr h)
    change r₁.val < r₂.val at hr_lt
    omega
  by_cases hC1 : ∃ j : Fin (m + 1),
      (s j).val + 1 ≠ r₁.val ∧ s j ≠ r₂ ∧
      ∃ hj : (s j).val + 1 < n, 2 ≤ gap (P 0) (s j).val hj
  · right
    obtain ⟨j₀, hj₀1, hj₀2, hj₀_lt, hgap_j₀⟩ := hC1
    let x := s j₀
    have hex : ∃ k : ℕ, ∃ hk : k ≤ m, s ⟨k, Nat.lt_succ_of_le hk⟩ = x :=
      ⟨j₀.val, Nat.lt_succ_iff.mp j₀.isLt, rfl⟩
    classical
    let k : ℕ := Nat.find hex
    have hk_spec : ∃ hk : k ≤ m, s ⟨k, Nat.lt_succ_of_le hk⟩ = x := Nat.find_spec hex
    have hk_le : k ≤ m := hk_spec.1
    have hsk_eq : s ⟨k, Nat.lt_succ_of_le hk_le⟩ = x := hk_spec.2
    have hsk_ne : ∀ t : Fin (m + 1), t.val < k → s t ≠ s ⟨k, Nat.lt_succ_of_le hk_le⟩ := by
      intro t ht heq
      rw [hsk_eq] at heq
      have hmin := Nat.find_min hex ht
      exact hmin ⟨by omega, heq⟩
    have hgap_x : ∃ hb : (s ⟨k, Nat.lt_succ_of_le hk_le⟩).val + 1 < n,
        2 ≤ gap (P 0) (s ⟨k, Nat.lt_succ_of_le hk_le⟩).val hb :=
      ⟨by rw [hsk_eq]; exact hj₀_lt, by simpa [hsk_eq] using hgap_j₀⟩
    obtain ⟨Q', hPQ', e₁, he₁0, he₁L, he₁_steps⟩ :=
      abelian_reorder_H k m hk_le P s hH_steps hsk_ne hgap_x
    rw [hsk_eq] at hPQ'
    obtain ⟨Q₁, hQ₁H, M₁, e₂, hM₁, he₂0, he₂L, he₂_steps⟩ :=
      two_step_swap hr_gap hP₀_gap hP₀_mid hP₀_val hPQ' (Or.inl ⟨hj₀1, hj₀2⟩)
    have hjoin : e₂ (Fin.last M₁) = e₁ 0 := by rw [he₂L, he₁0]
    refine ⟨Q₁, hQ₁H, M₁ + m, concatChain e₂ e₁, by omega, ?_, ?_, fun i => ?_⟩
    · rw [concatChain_zero, he₂0]
    · rw [concatChain_last e₂ e₁ hjoin, he₁L]
    · rcases concatChain_step e₂ e₁ hjoin i with ⟨_, j, _, h1, h2⟩ | ⟨_, j, _, h1, h2⟩
      · rw [h1, h2]; exact he₂_steps j
      · rw [h1, h2]; exact Or.inl (isHStep_iff.mpr (he₁_steps j))
  · by_cases hC2 : ∃ j : Fin (m + 1),
        ((s j).val + 1 = r₁.val ∨ s j = r₂) ∧
        ∃ hj : (s j).val + 1 < n, 3 ≤ gap (P 0) (s j).val hj
    · right
      obtain ⟨j₀, hj₀_loc, hj₀_lt, hgap_j₀⟩ := hC2
      let x := s j₀
      have hex : ∃ k : ℕ, ∃ hk : k ≤ m, s ⟨k, Nat.lt_succ_of_le hk⟩ = x :=
        ⟨j₀.val, Nat.lt_succ_iff.mp j₀.isLt, rfl⟩
      classical
      let k : ℕ := Nat.find hex
      have hk_spec : ∃ hk : k ≤ m, s ⟨k, Nat.lt_succ_of_le hk⟩ = x := Nat.find_spec hex
      have hk_le : k ≤ m := hk_spec.1
      have hsk_eq : s ⟨k, Nat.lt_succ_of_le hk_le⟩ = x := hk_spec.2
      have hsk_ne : ∀ t : Fin (m + 1), t.val < k → s t ≠ s ⟨k, Nat.lt_succ_of_le hk_le⟩ := by
        intro t ht heq
        rw [hsk_eq] at heq
        have hmin := Nat.find_min hex ht
        exact hmin ⟨by omega, heq⟩
      have hgap_x : ∃ hb : (s ⟨k, Nat.lt_succ_of_le hk_le⟩).val + 1 < n,
          2 ≤ gap (P 0) (s ⟨k, Nat.lt_succ_of_le hk_le⟩).val hb :=
        ⟨by rw [hsk_eq]; exact hj₀_lt, by simpa [hsk_eq] using le_trans (by decide) hgap_j₀⟩
      obtain ⟨Q', hPQ', e₁, he₁0, he₁L, he₁_steps⟩ :=
        abelian_reorder_H k m hk_le P s hH_steps hsk_ne hgap_x
      rw [hsk_eq] at hPQ'
      obtain ⟨Q₁, hQ₁H, M₁, e₂, hM₁, he₂0, he₂L, he₂_steps⟩ :=
        two_step_swap hr_gap hP₀_gap hP₀_mid hP₀_val hPQ' (Or.inr ⟨hj₀_lt, hgap_j₀⟩)
      have hjoin : e₂ (Fin.last M₁) = e₁ 0 := by rw [he₂L, he₁0]
      refine ⟨Q₁, hQ₁H, M₁ + m, concatChain e₂ e₁, by omega, ?_, ?_, fun i => ?_⟩
      · rw [concatChain_zero, he₂0]
      · rw [concatChain_last e₂ e₁ hjoin, he₁L]
      · rcases concatChain_step e₂ e₁ hjoin i with ⟨_, j, _, h1, h2⟩ | ⟨_, j, _, h1, h2⟩
        · rw [h1, h2]; exact he₂_steps j
        · rw [h1, h2]; exact Or.inl (isHStep_iff.mpr (he₁_steps j))
    · left
      have hC1_neg : ∀ j : Fin (m + 1), (s j).val + 1 ≠ r₁.val → s j ≠ r₂ →
          ∀ hj : (s j).val + 1 < n, gap (P 0) (s j).val hj ≤ 1 := by
        intro j h1 h2 hj
        by_contra hgt
        exact hC1 ⟨j, h1, h2, hj, by omega⟩
      have hC2_neg : ∀ j : Fin (m + 1), ((s j).val + 1 = r₁.val ∨ s j = r₂) →
          ∀ hj : (s j).val + 1 < n, gap (P 0) (s j).val hj ≤ 2 := by
        intro j h12 hj
        by_contra hgt
        exact hC2 ⟨j, h12, hj, by omega⟩
      have hP0_mid_gap : ∀ y : ℕ, r₁.val ≤ y → y < r₂.val →
          ∀ hy : y + 1 < n, gap (P 0) y hy = 0 := by
        intro y hy1 hy2 hy
        let y0 : Fin n := ⟨y, by omega⟩
        let y1 : Fin n := ⟨y + 1, hy⟩
        have hy0_eq : (P 0).val y0 = P₀.val r₁ - 1 := by
          rcases eq_or_lt_of_le hy1 with h_eq | h_lt
          · have hy0r1 : y0 = r₁ := Fin.ext h_eq.symm
            rw [hy0r1]
            have := hP₀_val r₁; rw [if_pos rfl, if_neg (ne_of_lt hr_lt)] at this; omega
          · have hlt2 : y0 < r₂ := by change y < r₂.val; exact hy2
            have hlt1 : r₁ < y0 := by change r₁.val < y; exact h_lt
            have := hP₀_val y0; rw [if_neg (ne_of_gt hlt1), if_neg (ne_of_lt hlt2)] at this
            have := hP₀_mid y0 hlt1 hlt2; omega
        have hy1_eq : (P 0).val y1 = P₀.val r₁ - 1 := by
          have hy1_gt : r₁ < y1 := by change r₁.val < y + 1; omega
          rcases eq_or_lt_of_le (show y + 1 ≤ r₂.val by omega) with h_eq | h_lt
          · have hy1r2 : y1 = r₂ := Fin.ext h_eq
            rw [hy1r2]
            have := hP₀_val r₂; rw [if_neg (ne_of_lt hr_lt).symm, if_pos rfl] at this; omega
          · have hlt2 : y1 < r₂ := by change y + 1 < r₂.val; exact h_lt
            have := hP₀_val y1; rw [if_neg (ne_of_gt hy1_gt), if_neg (ne_of_lt hlt2)] at this
            have := hP₀_mid y1 hy1_gt hlt2; omega
        dsimp [gap]
        change (P 0).val y0 - (P 0).val y1 = 0
        omega
      let fired : ℕ → ℕ → ℕ := fun t x =>
        ((Finset.univ : Finset (Fin (m + 1))).filter (fun j => j.val < t ∧ (s j).val = x)).card
      have hfired_zero : ∀ x : ℕ, fired 0 x = 0 := by
        intro x; simp [fired]
      have hfired_succ : ∀ t : ℕ, ∀ ht : t < m + 1, ∀ x : ℕ,
          fired (t + 1) x = fired t x + if (s ⟨t, ht⟩).val = x then 1 else 0 := by
        intro t ht x
        dsimp [fired]
        by_cases hst : (s ⟨t, ht⟩).val = x
        · rw [if_pos hst]
          have hfilt : (Finset.univ.filter (fun j : Fin (m + 1) => j.val < t + 1 ∧ (s j).val = x)) =
              insert ⟨t, ht⟩ (Finset.univ.filter (fun j : Fin (m + 1) => j.val < t ∧ (s j).val = x)) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
            constructor
            · rintro ⟨hj1, hj2⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hlt | heq
              · right; exact ⟨hlt, hj2⟩
              · left; exact heq
            · rintro (rfl | ⟨hj1, hj2⟩)
              · exact ⟨Nat.lt_succ_self _, hst⟩
              · exact ⟨Nat.lt_succ_of_lt hj1, hj2⟩
          have hnotin : (⟨t, ht⟩ : Fin (m + 1)) ∉
              Finset.univ.filter (fun j : Fin (m + 1) => j.val < t ∧ (s j).val = x) := by
            simp
          rw [hfilt, Finset.card_insert_of_notMem hnotin]
        · rw [if_neg hst, add_zero]
          congr 1; ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hj1, hj2⟩
            refine ⟨?_, hj2⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with hlt | heq
            · exact hlt
            · exfalso; apply hst; have : (⟨t, ht⟩ : Fin (m + 1)) = j := Fin.ext heq.symm; rw [this, hj2]
          · rintro ⟨hj1, hj2⟩
            exact ⟨Nat.lt_succ_of_lt hj1, hj2⟩
      have hgap_formula : ∀ t : ℕ, ∀ ht : t ≤ m + 1, ∀ x : ℕ, ∀ hx : x + 1 < n,
          (gap (P ⟨t, Nat.lt_succ_of_le ht⟩) x hx : ℤ) =
            (gap (P 0) x hx : ℤ) +
            (if 0 < x then (fired t (x - 1) : ℤ) else 0) +
            (fired t (x + 1) : ℤ) -
            2 * (fired t x : ℤ) := by
        intro t
        induction t with
        | zero =>
          intro ht x hx
          simp [hfired_zero]
        | succ t ih =>
          intro ht x hx
          have ht' : t ≤ m + 1 := by omega
          have ht_lt : t < m + 1 := by omega
          have ih_t := ih ht' x hx
          obtain ⟨st', hst', hP_val⟩ := hH_steps ⟨t, ht_lt⟩
          have h1 : (P ⟨t + 1, Nat.lt_succ_of_le ht⟩).val ⟨x, by omega⟩ =
              ((P ⟨t, Nat.lt_succ_of_le ht'⟩).val ⟨x, by omega⟩ : ℤ) -
              (if (s ⟨t, ht_lt⟩).val = x then 1 else 0) +
              (if (s ⟨t, ht_lt⟩).val + 1 = x then 1 else 0) := by
            have h := hP_val ⟨x, by omega⟩
            change ((P ⟨t + 1, Nat.lt_succ_of_le ht⟩).val ⟨x, by omega⟩ : ℤ) =
              ((P ⟨t, Nat.lt_succ_of_le ht'⟩).val ⟨x, by omega⟩ : ℤ) - _ + _ at h
            have he1 : ((⟨x, by omega⟩ : Fin n) = s ⟨t, ht_lt⟩) ↔ (s ⟨t, ht_lt⟩).val = x := by
              simp [Fin.ext_iff, eq_comm]
            have he2 : ((⟨x, by omega⟩ : Fin n) = st') ↔ (s ⟨t, ht_lt⟩).val + 1 = x := by
              simp [Fin.ext_iff, hst', eq_comm]
            simp only [he1, he2] at h
            exact h
          have h2 : (P ⟨t + 1, Nat.lt_succ_of_le ht⟩).val ⟨x + 1, hx⟩ =
              ((P ⟨t, Nat.lt_succ_of_le ht'⟩).val ⟨x + 1, hx⟩ : ℤ) -
              (if (s ⟨t, ht_lt⟩).val = x + 1 then 1 else 0) +
              (if (s ⟨t, ht_lt⟩).val + 1 = x + 1 then 1 else 0) := by
            have h := hP_val ⟨x + 1, hx⟩
            change ((P ⟨t + 1, Nat.lt_succ_of_le ht⟩).val ⟨x + 1, hx⟩ : ℤ) =
              ((P ⟨t, Nat.lt_succ_of_le ht'⟩).val ⟨x + 1, hx⟩ : ℤ) - _ + _ at h
            have he1 : ((⟨x + 1, hx⟩ : Fin n) = s ⟨t, ht_lt⟩) ↔ (s ⟨t, ht_lt⟩).val = x + 1 := by
              simp [Fin.ext_iff, eq_comm]
            have he2 : ((⟨x + 1, hx⟩ : Fin n) = st') ↔ (s ⟨t, ht_lt⟩).val + 1 = x + 1 := by
              simp [Fin.ext_iff, hst', eq_comm]
            simp only [he1, he2] at h
            exact h
          have hanti_t : (P ⟨t, Nat.lt_succ_of_le ht'⟩).val ⟨x + 1, hx⟩ ≤
              (P ⟨t, Nat.lt_succ_of_le ht'⟩).val ⟨x, by omega⟩ :=
            (P ⟨t, Nat.lt_succ_of_le ht'⟩).2.1 (by change x ≤ x + 1; omega)
          have hanti_t1 : (P ⟨t + 1, Nat.lt_succ_of_le ht⟩).val ⟨x + 1, hx⟩ ≤
              (P ⟨t + 1, Nat.lt_succ_of_le ht⟩).val ⟨x, by omega⟩ :=
            (P ⟨t + 1, Nat.lt_succ_of_le ht⟩).2.1 (by change x ≤ x + 1; omega)
          have hf_x := hfired_succ t ht_lt x
          have hf_p := hfired_succ t ht_lt (x + 1)
          have hf_m := hfired_succ t ht_lt (x - 1)
          dsimp [gap] at ih_t ⊢
          by_cases hx0 : 0 < x
          · have heqm : (s ⟨t, ht_lt⟩).val + 1 = x ↔ (s ⟨t, ht_lt⟩).val = x - 1 := by omega
            simp only [heqm] at h1
            have heqp : (s ⟨t, ht_lt⟩).val + 1 = x + 1 ↔ (s ⟨t, ht_lt⟩).val = x := by omega
            simp only [heqp] at h2
            rw [if_pos hx0] at ih_t ⊢
            split_ifs at h1 h2 hf_x hf_p hf_m <;> omega
          · have hx_zero : x = 0 := by omega
            subst hx_zero
            rw [if_neg (lt_irrefl 0)] at ih_t ⊢
            rw [if_neg (Nat.succ_ne_zero _)] at h1
            have heqp : (s ⟨t, ht_lt⟩).val + 1 = 0 + 1 ↔ (s ⟨t, ht_lt⟩).val = 0 := by omega
            simp only [heqp] at h2
            split_ifs at h2 hf_x hf_p <;> omega
      have hInv : ∀ t : ℕ, ∀ ht : t ≤ m + 1,
          (∀ x : ℕ, fired t x ≤ 1) ∧
          (∀ x : ℕ, r₁.val ≤ x → x < r₂.val → fired t x = 0) ∧
          (∀ x : ℕ, x + 1 < r₁.val → fired t x = 1 → fired t (x + 1) = 1) ∧
          (∀ x : ℕ, r₂.val < x → fired t x = 1 → fired t (x - 1) = 1) ∧
          (∀ j : Fin (m + 1), j.val < t →
            ∀ hj : (s j).val + 1 < n, gap (P j.castSucc) (s j).val hj = 2) := by
        intro t
        induction t with
        | zero =>
          intro ht
          refine ⟨fun x => by rw [hfired_zero]; omega,
                  fun x _ _ => hfired_zero x,
                  fun x _ h => by rw [hfired_zero] at h; omega,
                  fun x _ h => by rw [hfired_zero] at h; omega,
                  fun j hj => by omega⟩
        | succ t ih =>
          intro ht
          have ht_lt : t < m + 1 := by omega
          obtain ⟨hI1, hI2, hI3, hI4, hI5⟩ := ih (by omega)
          let jt : Fin (m + 1) := ⟨t, ht_lt⟩
          let x : ℕ := (s jt).val
          have hst_x : (s ⟨t, ht_lt⟩).val = x := rfl
          obtain ⟨hx_lt, hgap_t⟩ := gap_ge_two_of_isHMove (hH_steps jt)
          have hgap_t' : 2 ≤ gap (P ⟨t, Nat.lt_succ_of_le (by omega)⟩) x hx_lt := hgap_t
          have hform := hgap_formula t (by omega) x hx_lt
          have hfx0 : fired t x = 0 := by
            by_contra hne
            have hfx1 : fired t x = 1 := by have := hI1 x; omega
            have hfm1 : fired t (x - 1) ≤ 1 := hI1 (x - 1)
            have hfp1 : fired t (x + 1) ≤ 1 := hI1 (x + 1)
            by_cases hloc : x + 1 = r₁.val ∨ s jt = r₂
            · have hP0_le : gap (P 0) x hx_lt ≤ 2 := hC2_neg jt hloc hx_lt
              rcases hloc with h_r1 | h_r2
              · have hr1_0 : fired t r₁.val = 0 := hI2 r₁.val le_rfl hr_lt
                have heq : x + 1 = r₁.val := h_r1
                rw [heq, hr1_0] at hform
                split_ifs at hform <;> omega
              · have h_val : x = r₂.val := congrArg Fin.val h_r2
                have hr2m_0 : fired t (x - 1) = 0 := hI2 (x - 1) (by omega) (by omega)
                rw [hr2m_0] at hform
                split_ifs at hform <;> omega
            · have hne1 : (s jt).val + 1 ≠ r₁.val := fun h => hloc (Or.inl h)
              have hne2 : s jt ≠ r₂ := fun h => hloc (Or.inr h)
              have hP0_le : gap (P 0) x hx_lt ≤ 1 := hC1_neg jt hne1 hne2 hx_lt
              split_ifs at hform <;> omega
          have hnot_mid : ¬ (r₁.val ≤ x ∧ x < r₂.val) := by
            rintro ⟨h1, h2⟩
            have hP0_0 : gap (P 0) x hx_lt = 0 := hP0_mid_gap x h1 h2 hx_lt
            rw [hP0_0, hfx0] at hform
            by_cases heq1 : x = r₁.val
            · have hf1 : fired t (x + 1) = 0 := hI2 (x + 1) (by omega) (by omega)
              have hf0 : fired t (x - 1) ≤ 1 := hI1 (x - 1)
              split_ifs at hform <;> omega
            · have hf0 : fired t (x - 1) = 0 := hI2 (x - 1) (by omega) (by omega)
              have hf1 : fired t (x + 1) ≤ 1 := by
                by_cases hlt : x + 1 < r₂.val
                · rw [hI2 (x + 1) (by omega) hlt]; omega
                · exact hI1 (x + 1)
              split_ifs at hform <;> omega
          have hgap_eq2 : gap (P jt.castSucc) x hx_lt = 2 := by
            change gap (P ⟨t, Nat.lt_succ_of_le (by omega)⟩) x hx_lt = 2
            by_cases hlt_r1 : x + 1 < r₁.val
            · have hne1 : (s jt).val + 1 ≠ r₁.val := by omega
              have hne2 : s jt ≠ r₂ := fun h => by have := congrArg Fin.val h; change x = r₂.val at this; omega
              have hP0_le : gap (P 0) x hx_lt ≤ 1 := hC1_neg jt hne1 hne2 hx_lt
              have hfm0 : 0 < x → fired t (x - 1) = 0 := by
                intro hx0; by_contra hne
                have h1 : fired t (x - 1) = 1 := by have := hI1 (x - 1); omega
                have := hI3 (x - 1) (by omega) h1
                rw [show x - 1 + 1 = x by omega] at this
                omega
              have hfp1 : fired t (x + 1) ≤ 1 := hI1 (x + 1)
              rw [hfx0] at hform
              split_ifs at hform with hx0
              · rw [hfm0 hx0] at hform; omega
              · omega
            · by_cases heq_r1 : x + 1 = r₁.val
              · have hP0_le : gap (P 0) x hx_lt ≤ 2 := hC2_neg jt (Or.inl heq_r1) hx_lt
                have hfm0 : 0 < x → fired t (x - 1) = 0 := by
                  intro hx0; by_contra hne
                  have h1 : fired t (x - 1) = 1 := by have := hI1 (x - 1); omega
                  have := hI3 (x - 1) (by omega) h1
                  rw [show x - 1 + 1 = x by omega] at this
                  omega
                have hfp0 : fired t (x + 1) = 0 := by
                  rw [heq_r1]; exact hI2 r₁.val le_rfl hr_lt
                rw [hfx0, hfp0] at hform
                split_ifs at hform with hx0
                · rw [hfm0 hx0] at hform; omega
                · omega
              · by_cases heq_r2 : s jt = r₂
                · have hP0_le : gap (P 0) x hx_lt ≤ 2 := hC2_neg jt (Or.inr heq_r2) hx_lt
                  have hx_eq : x = r₂.val := congrArg Fin.val heq_r2
                  have hfm0 : fired t (x - 1) = 0 := hI2 (x - 1) (by omega) (by omega)
                  have hfp0 : fired t (x + 1) = 0 := by
                    by_contra hne
                    have h1 : fired t (x + 1) = 1 := by have := hI1 (x + 1); omega
                    have := hI4 (x + 1) (by omega) h1
                    rw [show x + 1 - 1 = x by omega] at this
                    omega
                  rw [hfx0, hfm0, hfp0] at hform
                  split_ifs at hform <;> omega
                · have hgt_r2 : r₂.val < x := by
                    have hne_r2 : x ≠ r₂.val := fun h => heq_r2 (Fin.ext h)
                    omega
                  have hne1 : (s jt).val + 1 ≠ r₁.val := by omega
                  have hP0_le : gap (P 0) x hx_lt ≤ 1 := hC1_neg jt hne1 heq_r2 hx_lt
                  have hfp0 : fired t (x + 1) = 0 := by
                    by_contra hne
                    have h1 : fired t (x + 1) = 1 := by have := hI1 (x + 1); omega
                    have := hI4 (x + 1) (by omega) h1
                    rw [show x + 1 - 1 = x by omega] at this
                    omega
                  have hfm1 : fired t (x - 1) ≤ 1 := hI1 (x - 1)
                  rw [hfx0, hfp0] at hform
                  split_ifs at hform <;> omega
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro y
            rw [hfired_succ t ht_lt y, hst_x]
            by_cases hy : x = y
            · rw [if_pos hy, ← hy, hfx0]
            · rw [if_neg hy, add_zero]; exact hI1 y
          · intro y hy1 hy2
            rw [hfired_succ t ht_lt y, hst_x, if_neg (fun h => hnot_mid ⟨by omega, by omega⟩), add_zero]
            exact hI2 y hy1 hy2
          · intro y hy1 hfy
            rw [hfired_succ t ht_lt y, hst_x] at hfy
            rw [hfired_succ t ht_lt (y + 1), hst_x]
            by_cases hyx : x = y
            · rw [← hyx] at hy1 ⊢
              have hne1 : (s jt).val + 1 ≠ r₁.val := by change x + 1 ≠ r₁.val; omega
              have hne2 : s jt ≠ r₂ := fun h => by have := congrArg Fin.val h; change x = r₂.val at this; omega
              have hP0_le : gap (P 0) x hx_lt ≤ 1 := hC1_neg jt hne1 hne2 hx_lt
              have hfm0 : 0 < x → fired t (x - 1) = 0 := by
                intro hx0; by_contra hne
                have h1 : fired t (x - 1) = 1 := by have := hI1 (x - 1); omega
                have := hI3 (x - 1) (by omega) h1
                rw [show x - 1 + 1 = x by omega] at this
                omega
              rw [hfx0] at hform
              have hf_p1 : fired t (x + 1) = 1 := by
                have hfp_le := hI1 (x + 1)
                split_ifs at hform with hx0
                · rw [hfm0 hx0] at hform; omega
                · omega
              rw [hf_p1, if_neg (by omega), add_zero]
            · rw [if_neg hyx, add_zero] at hfy
              have hpy := hI3 y hy1 hfy
              rw [hpy, if_neg (fun h => by rw [h] at hfx0; omega), add_zero]
          · intro y hy1 hfy
            rw [hfired_succ t ht_lt y, hst_x] at hfy
            rw [hfired_succ t ht_lt (y - 1), hst_x]
            by_cases hyx : x = y
            · rw [← hyx] at hy1 ⊢
              have hne1 : (s jt).val + 1 ≠ r₁.val := by change x + 1 ≠ r₁.val; omega
              have hne2 : s jt ≠ r₂ := fun h => by have := congrArg Fin.val h; change x = r₂.val at this; omega
              have hP0_le : gap (P 0) x hx_lt ≤ 1 := hC1_neg jt hne1 hne2 hx_lt
              have hfp0 : fired t (x + 1) = 0 := by
                by_contra hne
                have h1 : fired t (x + 1) = 1 := by have := hI1 (x + 1); omega
                have := hI4 (x + 1) (by omega) h1
                rw [show x + 1 - 1 = x by omega] at this
                omega
              rw [hfx0, hfp0] at hform
              have hf_m1 : fired t (x - 1) = 1 := by
                have hfm_le := hI1 (x - 1)
                split_ifs at hform <;> omega
              rw [hf_m1, if_neg (by omega), add_zero]
            · rw [if_neg hyx, add_zero] at hfy
              have hmy := hI4 y hy1 hfy
              rw [hmy, if_neg (fun h => by rw [h] at hfx0; omega), add_zero]
          · intro j hj hj_lt
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
            · exact hI5 j hlt hj_lt
            · have hj_eq : j = jt := Fin.ext heq
              subst hj_eq
              exact hgap_eq2
      have hI5 := (hInv (m + 1) le_rfl).2.2.2.2
      intro t
      obtain ⟨ht_lt, hgap_t⟩ := gap_ge_two_of_isHMove (hH_steps t)
      have h2 := hI5 t t.isLt ht_lt
      refine (isVStep_of_isHMove_iff (hH_steps t)).mpr ⟨⟨(s t).val + 1, ht_lt⟩, rfl, ?_⟩
      dsimp [gap] at h2
      have hle : (P t.castSucc).val ⟨(s t).val + 1, ht_lt⟩ ≤ (P t.castSucc).val (s t) :=
        (P t.castSucc).2.1 (by change (s t).val ≤ (s t).val + 1; omega)
      omega

lemma dominates_of_hv_chain {n L : ℕ} (c : Fin (L + 1) → Partition n)
    (hc : ∀ i : Fin L, IsHStep (c i.castSucc) (c i.succ) ∨ IsVStep (c i.castSucc) (c i.succ)) :
    Dominates (c 0) (c (Fin.last L)) := by
  induction L with
  | zero => exact dominates_refl _
  | succ L ih =>
    have h0 : Dominates (c 0) (c 1) := by
      rcases hc 0 with h | h
      · exact h.1.1.2
      · exact h.1.1.2
    let c_tail : Fin (L + 1) → Partition n := fun i => c i.succ
    have htail := ih c_tail (fun i => hc i.succ)
    exact dominates_trans h0 (by simpa [c_tail] using htail)

lemma hv_of_cover_chain {n : ℕ} :
    ∀ d : ℕ, ∀ (L : ℕ) (c : Fin (L + 1) → Partition n),
      rowDist (c 0) (c (Fin.last L)) ≤ d →
      (∀ i : Fin L, IsHStep (c i.castSucc) (c i.succ) ∨ IsVStep (c i.castSucc) (c i.succ)) →
      ∃ (K : ℕ) (e : Fin (K + 1) → Partition n),
        L ≤ K ∧ e 0 = c 0 ∧ e (Fin.last K) = c (Fin.last L) ∧ IsHVChain e := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro L c hd hc
    cases L with
    | zero =>
      exact ⟨0, c, le_rfl, rfl, rfl, ⟨0, le_rfl, fun i => Fin.elim0 i⟩⟩
    | succ L' =>
      let c_tail : Fin (L' + 1) → Partition n := fun i => c i.succ
      have h0_strict : StrictlyDominates (c 0) (c 1) := by
        rcases hc 0 with h | h
        · exact h.1.1
        · exact h.1.1
      have htail_dom : Dominates (c 1) (c (Fin.last (L' + 1))) :=
        dominates_of_hv_chain c_tail (fun i => hc i.succ)
      have hdist_lt : rowDist (c_tail 0) (c_tail (Fin.last L')) < rowDist (c 0) (c (Fin.last (L' + 1))) :=
        rowDist_lt_of_strict h0_strict htail_dom
      obtain ⟨K', d', hLK', hd'0, hd'L, p, hp_le, hd'_hv⟩ :=
        ih (rowDist (c_tail 0) (c_tail (Fin.last L'))) (by omega) L' c_tail le_rfl (fun i => hc i.succ)
      have hc1_d0 : c 1 = d' 0 := hd'0.symm
      have hd'L' : d' (Fin.last K') = c (Fin.last (L' + 1)) := by simpa [c_tail] using hd'L
      by_cases hH0 : IsHStep (c 0) (d' 0)
      · refine ⟨K' + 1, prependChain (c 0) d', by omega, rfl, hd'L', ⟨p + 1, by omega, fun i => ?_⟩⟩
        refine Fin.cases ?_ ?_ i
        · simp only [Fin.val_castSucc, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
            prependChain_zero, Fin.succ_zero_eq_one]
          change IsHStep (c 0) (prependChain (c 0) d' (0 : Fin (K' + 1)).succ)
          rw [prependChain_succ]; exact hH0
        · intro j
          have := hd'_hv j
          simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Fin.castSucc_succ, prependChain_succ]
          exact this
      · have hV0 : IsVStep (c 0) (d' 0) := by
          rw [← hc1_d0]
          rcases hc 0 with h | h
          · exfalso; apply hH0; rw [← hc1_d0]; exact h
          · exact h
        cases p with
        | zero =>
          refine ⟨K' + 1, prependChain (c 0) d', by omega, rfl, hd'L', ⟨0, by omega, fun i => ?_⟩⟩
          refine Fin.cases ?_ ?_ i
          · simp only [Fin.val_castSucc, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
              prependChain_zero, Fin.succ_zero_eq_one]
            change IsVStep (c 0) (prependChain (c 0) d' (0 : Fin (K' + 1)).succ)
            rw [prependChain_succ]; exact hV0
          · intro j
            have := hd'_hv j
            simp only [Fin.val_succ, Nat.not_lt_zero, ↓reduceIte, Fin.castSucc_succ, prependChain_succ]
            simp only [Nat.not_lt_zero, ↓reduceIte] at this
            exact this
        | succ p' =>
          have hp_lt : p' + 1 ≤ K' := hp_le
          let d_pref : Fin (p' + 2) → Partition n := fun i => d' ⟨i.val, by omega⟩
          have hd_pref_steps : ∀ i : Fin (p' + 1), IsHMove (d_pref i.castSucc) (d_pref i.succ)
              (Classical.choose (isHStep_iff.mp (by
                have := hd'_hv ⟨i.val, by omega⟩
                rw [if_pos (by simp; omega)] at this
                exact this))) := by
            intro i
            exact Classical.choose_spec (isHStep_iff.mp (by
              have := hd'_hv ⟨i.val, by omega⟩
              rw [if_pos (by simp; omega)] at this
              exact this))
          let s : Fin (p' + 1) → Fin n := fun i =>
            Classical.choose (isHStep_iff.mp (by
              have := hd'_hv ⟨i.val, by omega⟩
              rw [if_pos (by simp; omega)] at this
              exact this))
          rcases block_swap p' (c 0) d_pref hV0 hH0 s hd_pref_steps with hAllV | ⟨Q, hQH, M, e₁, hM_ge, he₁0, he₁L, he₁_steps⟩
          · refine ⟨K' + 1, prependChain (c 0) d', by omega, rfl, hd'L', ⟨0, by omega, fun i => ?_⟩⟩
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.val_castSucc, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte,
                prependChain_zero, Fin.succ_zero_eq_one]
              change IsVStep (c 0) (prependChain (c 0) d' (0 : Fin (K' + 1)).succ)
              rw [prependChain_succ]; exact hV0
            · intro j
              simp only [Fin.val_succ, Nat.not_lt_zero, ↓reduceIte, Fin.castSucc_succ, prependChain_succ]
              by_cases hj : j.val < p' + 1
              · have := hAllV ⟨j.val, hj⟩
                dsimp [d_pref, Fin.castSucc, Fin.succ] at this
                convert this using 2 <;> apply Fin.ext <;> dsimp <;> omega
              · have := hd'_hv j
                rw [if_neg hj] at this
                exact this
          · let d_suf : Fin (K' - (p' + 1) + 1) → Partition n :=
              fun i => d' ⟨(p' + 1) + i.val, by omega⟩
            have hjoin : e₁ (Fin.last M) = d_suf 0 := by
              rw [he₁L]
              exact congrArg d' (Fin.ext (by simp [d_pref, d_suf]))
            let e₂ : Fin (M + (K' - (p' + 1)) + 1) → Partition n := concatChain e₁ d_suf
            have he₂0 : e₂ 0 = Q := by dsimp [e₂]; rw [concatChain_zero, he₁0]
            have he₂L : e₂ (Fin.last (M + (K' - (p' + 1)))) = c (Fin.last (L' + 1)) := by
              dsimp [e₂]
              rw [concatChain_last e₁ d_suf hjoin, ← hd'L']
              dsimp [d_suf, Fin.last]
              apply congrArg d'; apply Fin.ext; dsimp; omega
            have he₂_steps : ∀ i : Fin (M + (K' - (p' + 1))),
                IsHStep (e₂ i.castSucc) (e₂ i.succ) ∨ IsVStep (e₂ i.castSucc) (e₂ i.succ) := by
              intro i
              dsimp [e₂]
              rcases concatChain_step e₁ d_suf hjoin i with ⟨_, j, _, h1, h2⟩ | ⟨_, j, _, h1, h2⟩
              · rw [h1, h2]; exact he₁_steps j
              · rw [h1, h2]
                right
                have hj' : (p' + 1) + j.val < K' := by omega
                have := hd'_hv ⟨(p' + 1) + j.val, hj'⟩
                rw [if_neg (by simp; omega)] at this
                simpa [d_suf, Fin.castSucc, Fin.succ, add_assoc] using this
            have hQ_strict : StrictlyDominates (c 0) Q := hQH.1.1
            have hQ_dom : Dominates Q (c (Fin.last (L' + 1))) := by
              rw [← he₂0, ← he₂L]
              exact dominates_of_hv_chain e₂ he₂_steps
            have hdist_lt2 : rowDist (e₂ 0) (e₂ (Fin.last (M + (K' - (p' + 1))))) <
                rowDist (c 0) (c (Fin.last (L' + 1))) := by
              rw [he₂0, he₂L]
              exact rowDist_lt_of_strict hQ_strict hQ_dom
            obtain ⟨K₂, d₂, hK₂_ge, hd₂0, hd₂L, p₂, hp₂_le, hd₂_hv⟩ :=
              ih (rowDist (e₂ 0) (e₂ (Fin.last (M + (K' - (p' + 1)))))) (by omega)
                (M + (K' - (p' + 1))) e₂ le_rfl he₂_steps
            refine ⟨K₂ + 1, prependChain (c 0) d₂, by omega, rfl, by rw [prependChain_last, hd₂L, he₂L],
              ⟨p₂ + 1, by omega, fun i => ?_⟩⟩
            refine Fin.cases ?_ ?_ i
            · simp only [Fin.val_castSucc, Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte,
                prependChain_zero, Fin.succ_zero_eq_one]
              change IsHStep (c 0) (prependChain (c 0) d₂ (0 : Fin (K₂ + 1)).succ)
              rw [prependChain_succ, hd₂0, he₂0]; exact hQH
            · intro j
              simp only [Fin.val_succ, Nat.add_lt_add_iff_right, Fin.castSucc_succ, prependChain_succ]
              exact hd₂_hv j

end MO347261Proof

theorem OMA.solution : type_of% @OMA.S_mo_347261.main := by
  refine ⟨?_, MO347261Proof.part14_example⟩
  intro n L c hc
  obtain ⟨K₁, e, hLK₁, he0, heL, he_steps⟩ := MO347261Proof.refine_chain L c hc
  obtain ⟨K₂, d, hK₁K₂, hd0, hdL, hd_hv⟩ :=
    MO347261Proof.hv_of_cover_chain (MO347261Proof.rowDist (e 0) (e (Fin.last K₁))) K₁ e le_rfl he_steps
  exact ⟨K₂, d, le_trans hLK₁ hK₁K₂, hd0.trans he0, hdL.trans heL, hd_hv⟩

