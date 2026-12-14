import OMAStatements.S_oeis_a049125

namespace Antigravity2_oeis_a049125

open OMA.S_oeis_a049125 PowerSeries Finset BigOperators

def q1 (m : ℕ) (e : Fin m → ℕ) : Prop :=
  (∀ i : Fin m, e i ≤ i.val) ∧ ∀ i j k : Fin m, i < j → j < k → e i < e k

instance (m : ℕ) (e : Fin m → ℕ) : Decidable (q1 m e) := by
  unfold q1
  infer_instance

def q2 (m : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun i : Fin m => range (i.val + 1)).filter fun e => q1 m e

lemma q3 {m : ℕ} {e : Fin m → ℕ} :
    e ∈ q2 m ↔ q1 m e := by
  simp only [q2, mem_filter, Fintype.mem_piFinset, mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩

lemma q4 (m : ℕ) : invSeqCount m = (q2 m).card := by
  unfold invSeqCount
  have hset : {e : Fin m → ℕ | (∀ i : Fin m, e i ≤ i.val) ∧
      ∀ i j k : Fin m, i < j → j < k → e i < e k} = (q2 m : Set (Fin m → ℕ)) := by
    ext e
    simp [q3, q1]
  rw [hset, Set.ncard_coe_finset]

def q5 {m : ℕ} (e : Fin m → ℕ) : ℕ :=
  Finset.univ.sup e

lemma q6 {m : ℕ} (e : Fin m → ℕ) (i : Fin m) : e i ≤ q5 e :=
  Finset.le_sup (Finset.mem_univ i)

lemma q7 {m : ℕ} (e : Fin m → ℕ) (k : ℕ) :
    q5 e ≤ k ↔ ∀ i : Fin m, e i ≤ k := by
  simp [q5]

lemma q8 {m : ℕ} (hm : 0 < m) (e : Fin m → ℕ) (k : ℕ)
    (h : ∀ i : Fin m, e i < k) : q5 e < k := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty e
  change q5 e < k
  unfold q5
  rw [hi]
  exact h i

lemma q9 {m : ℕ} {e : Fin m → ℕ} (he : q1 m e) : q5 e ≤ m - 1 := by
  rw [q7]
  intro i
  have := he.1 i
  omega

def q10 {m : ℕ} (e : Fin m → ℕ) : ℕ :=
  if m = 0 then 0 else (m - 1) - q5 e

lemma q11 {m : ℕ} (e : Fin m → ℕ) : q10 e ≤ m := by grind [q10]

def q12 (m h : ℕ) : Finset (Fin m → ℕ) :=
  (q2 m).filter fun e => q10 e = h

def f (m h : ℕ) : ℕ := (q12 m h).card

lemma q13 : f 0 0 = 1 := by tauto

lemma q14 (h : ℕ) : f 0 (h + 1) = 0 := by tauto

lemma q15 {m h : ℕ} (hmh : m < h) : f m h = 0 := by
  unfold f q12
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e _
  have := q11 e
  omega

lemma q16 (m : ℕ) :
    invSeqCount m = ∑ h ∈ range (m + 1), f m h := by
  rw [q4]
  have hpart : q2 m = (range (m + 1)).biUnion (q12 m) := by
    ext e
    simp only [mem_biUnion, mem_range, q12, mem_filter]
    constructor
    · intro he
      exact ⟨q10 e, Nat.lt_succ_of_le (q11 e), he, rfl⟩
    · simp
  rw [hpart, card_biUnion]
  · rfl
  · intro h1 _ h2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro e he1 he2
    simp only [q12, mem_filter] at he1 he2
    exact hne (he1.2.symm.trans he2.2)

lemma q17 : f 1 0 = 1 := by tauto

lemma q18 (h : ℕ) : f 1 (h + 1) = 0 := by tauto

lemma q19 (m : ℕ) : f (m + 1) 0 = ∑ h' ∈ range (m + 1), f m h' := by
  cases m with
  | zero => simp [q17, q13]
  | succ m' =>
    set n := m' + 1
    rw [← q16 n, q4]
    unfold f q12
    refine Finset.card_bij (fun e _ => fun i : Fin n => e (Fin.castSucc i)) ?_ ?_ ?_
    · intro e he
      simp only [mem_filter, q3] at he ⊢
      exact ⟨fun i => he.1.1 (Fin.castSucc i),
        fun i j k hij hjk => he.1.2 _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
          (Fin.castSucc_lt_castSucc_iff.mpr hjk)⟩
    · intro e1 he1 e2 he2 hpre
      simp only [mem_filter, q3] at he1 he2
      have hlast1 : e1 ⟨n, by omega⟩ = n := by
        have hmax : q5 e1 = n := by
          have hs := he1.2
          simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hs
          have hle := q9 he1.1
          omega
        have : Nonempty (Fin (n + 1)) := ⟨⟨0, by omega⟩⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty e1
        have heq : e1 i = n := by rw [← hi]; exact hmax
        have hile : i.val = n := by have := he1.1.1 i; omega
        grind
      have hlast2 : e2 ⟨n, by omega⟩ = n := by
        have hmax : q5 e2 = n := by
          have hs := he2.2
          simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hs
          have hle := q9 he2.1
          omega
        have : Nonempty (Fin (n + 1)) := ⟨⟨0, by omega⟩⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty e2
        have heq : e2 i = n := by rw [← hi]; exact hmax
        have hile : i.val = n := by have := he2.1.1 i; omega
        grind
      funext i
      by_cases hi : i.val < n
      · exact congrFun hpre ⟨i.val, hi⟩
      · grind
    · intro e' he'
      rw [q3] at he'
      let e : Fin (n + 1) → ℕ := fun i =>
        if hi : i.val < n then e' ⟨i.val, hi⟩ else n
      refine ⟨e, ?_, ?_⟩
      · simp only [mem_filter, q3]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i
          simp only [e]
          split_ifs with hi
          · exact he'.1 ⟨i.val, hi⟩
          · omega
        · intro i j k hij hjk
          have hi : i.val < n := by omega
          simp only [e, hi, dite_true]
          by_cases hk : k.val < n
          · have hj : j.val < n := by omega
            simp only [hk, dite_true]
            exact he'.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk
          · simp only [hk, dite_false]
            have := he'.1 ⟨i.val, hi⟩
            omega
        · simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          have hge : n ≤ q5 e := by
            have := q6 e ⟨n, by omega⟩
            grind
          have hle : q5 e ≤ n := by
            rw [q7]
            intro i
            simp only [e]
            split_ifs with hi
            · have := he'.1 ⟨i.val, hi⟩; omega
            · omega
          omega
      · grind

lemma q20 (m h : ℕ) (hm : 1 ≤ m) :
    f (m + 1) (h + 1) =
      (∑ h' ∈ Icc (h + 1) m, f m h') +
      (∑ h'' ∈ Icc h (m - 1), (h'' + 1 - h) * f (m - 1) h'') := by
  by_cases hhm : m < h + 1
  · have h0 : f (m + 1) (h + 1) = 0 := by
      unfold f q12
      rw [card_eq_zero, filter_eq_empty_iff]
      intro e _
      simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      omega
    have h1 : Icc (h + 1) m = ∅ := Icc_eq_empty (by omega)
    have h2 : Icc h (m - 1) = ∅ := Icc_eq_empty (by omega)
    rw [h0, h1, h2]
    simp
  set S := q12 (m + 1) (h + 1)
  set S1 := S.filter fun e => e ⟨m - 1, by omega⟩ < e ⟨m, by omega⟩
  set S2 := S.filter fun e => e ⟨m, by omega⟩ ≤ e ⟨m - 1, by omega⟩
  have hsplit : S.card = S1.card + S2.card := by
    have hunion : S = S1 ∪ S2 := by
      ext e
      grind
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      grind
    rw [hunion, card_union_of_disjoint hdisj]
  change S.card = _
  rw [hsplit]
  congr 1
  · -- S1.card = ∑ h' ∈ Icc (h + 1) m, f m h'
    have hT1 : (∑ h' ∈ Icc (h + 1) m, f m h') =
        ((q2 m).filter fun e' => h + 1 ≤ q10 e').card := by
      have hbi : (q2 m).filter (fun e' => h + 1 ≤ q10 e') =
          (Icc (h + 1) m).biUnion (q12 m) := by
        ext e'
        simp only [mem_filter, mem_biUnion, mem_Icc, q12]
        constructor
        · rintro ⟨he', hle⟩
          exact ⟨q10 e', ⟨hle, q11 e'⟩, he', rfl⟩
        · rintro ⟨h', ⟨hh', _⟩, he', rfl⟩
          exact ⟨he', hh'⟩
      rw [hbi, card_biUnion]
      · rfl
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e ha hb
        simp only [q12, mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [hT1]
    refine Finset.card_bij (fun e _ => fun i : Fin m => e (Fin.castSucc i)) ?_ ?_ ?_
    · intro e he
      simp only [S1, S, q12, mem_filter, q3] at he ⊢
      obtain ⟨⟨hval, hsl⟩, hinc⟩ := he
      have hpre_val : q1 m (fun i : Fin m => e (Fin.castSucc i)) :=
        ⟨fun i => hval.1 (Fin.castSucc i),
         fun i j k hij hjk => hval.2 _ _ _ (Fin.castSucc_lt_castSucc_iff.mpr hij)
           (Fin.castSucc_lt_castSucc_iff.mpr hjk)⟩
      have hall_lt : ∀ i : Fin m, e (Fin.castSucc i) < e ⟨m, by omega⟩ := by
        intro i
        by_cases him : i.val = m - 1
        · have : Fin.castSucc i = ⟨m - 1, by omega⟩ := Fin.ext him
          rw [this]; exact hinc
        · exact hval.2 (Fin.castSucc i) ⟨m - 1, by omega⟩ ⟨m, by omega⟩
            (by show i.val < m - 1; omega) (by show m - 1 < m; omega)
      have hmax_e : q5 e = e ⟨m, by omega⟩ := by
        apply le_antisymm
        · rw [q7]
          intro i
          by_cases hi : i.val < m
          · exact (hall_lt ⟨i.val, hi⟩).le
          · have : i = ⟨m, by omega⟩ := Fin.ext (by show i.val = m; omega)
            rw [this]
        · exact q6 e ⟨m, by omega⟩
      have hmax_pre_lt : q5 (fun i : Fin m => e (Fin.castSucc i)) < e ⟨m, by omega⟩ :=
        q8 hm _ _ hall_lt
      simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hsl
      have hm0 : m ≠ 0 := by omega
      simp only [q10, hm0, if_false]
      refine ⟨hpre_val, ?_⟩
      omega
    · intro e1 he1 e2 he2 hpre
      simp only [S1, S, q12, mem_filter, q3] at he1 he2
      have hmax_last : ∀ e : Fin (m + 1) → ℕ, q1 (m + 1) e → q10 e = h + 1 →
          e ⟨m - 1, by omega⟩ < e ⟨m, by omega⟩ → e ⟨m, by omega⟩ = m - (h + 1) := by
        intro e hval hsl hinc
        have hall_lt : ∀ i : Fin m, e (Fin.castSucc i) < e ⟨m, by omega⟩ := by
          intro i
          by_cases him : i.val = m - 1
          · have : Fin.castSucc i = ⟨m - 1, by omega⟩ := Fin.ext him
            rw [this]; exact hinc
          · exact hval.2 (Fin.castSucc i) ⟨m - 1, by omega⟩ ⟨m, by omega⟩
              (by show i.val < m - 1; omega) (by show m - 1 < m; omega)
        have hmax_e : q5 e = e ⟨m, by omega⟩ := by
          apply le_antisymm
          · rw [q7]
            intro i
            by_cases hi : i.val < m
            · exact (hall_lt ⟨i.val, hi⟩).le
            · have : i = ⟨m, by omega⟩ := Fin.ext (by show i.val = m; omega)
              rw [this]
          · exact q6 e ⟨m, by omega⟩
        simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hmax_e] at hsl
        omega
      have hl1 := hmax_last e1 he1.1.1 he1.1.2 he1.2
      have hl2 := hmax_last e2 he2.1.1 he2.1.2 he2.2
      funext i
      by_cases hi : i.val < m
      · exact congrFun hpre ⟨i.val, hi⟩
      · have hieq : i = ⟨m, by omega⟩ := Fin.ext (by show i.val = m; omega)
        rw [hieq, hl1, hl2]
    · intro e' he'
      simp only [mem_filter, q3] at he'
      obtain ⟨hval', hsl'⟩ := he'
      have hm0 : m ≠ 0 := by omega
      simp only [q10, hm0, if_false] at hsl'
      have hmax'_lt : q5 e' < m - (h + 1) := by omega
      let e : Fin (m + 1) → ℕ := fun i =>
        if hi : i.val < m then e' ⟨i.val, hi⟩ else m - (h + 1)
      refine ⟨e, ?_, ?_⟩
      · simp only [S1, S, q12, mem_filter, q3]
        have he_val : q1 (m + 1) e := by
          refine ⟨?_, ?_⟩
          · intro i
            simp only [e]
            split_ifs with hi
            · exact hval'.1 ⟨i.val, hi⟩
            · omega
          · intro i j k hij hjk
            have hi : i.val < m := by omega
            simp only [e, hi, dite_true]
            by_cases hk : k.val < m
            · have hj : j.val < m := by omega
              simp only [hk, dite_true]
              exact hval'.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk⟩ hij hjk
            · simp only [hk, dite_false]
              exact lt_of_le_of_lt (q6 e' ⟨i.val, hi⟩) hmax'_lt
        have hmax_e : q5 e = m - (h + 1) := by
          apply le_antisymm
          · rw [q7]
            intro i
            simp only [e]
            split_ifs with hi
            · exact (lt_of_le_of_lt (q6 e' ⟨i.val, hi⟩) hmax'_lt).le
            · exact le_rfl
          · have := q6 e ⟨m, by omega⟩
            simpa [e] using this
        have hsl_e : q10 e = h + 1 := by
          simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hmax_e]
          omega
        have hinc_e : e ⟨m - 1, by omega⟩ < e ⟨m, by omega⟩ := by
          have h1 : m - 1 < m := by omega
          have h2 : ¬ m < m := Nat.lt_irrefl m
          simp only [e, h1, h2, dite_true, dite_false]
          exact lt_of_le_of_lt (q6 e' ⟨m - 1, h1⟩) hmax'_lt
        exact ⟨⟨he_val, hsl_e⟩, hinc_e⟩
      · funext i
        simp [e, i.isLt]
  · -- S2.card = ∑ h'' ∈ Icc h (m - 1), (h'' + 1 - h) * f (m - 1) h''
    set P : Finset ((Fin (m - 1) → ℕ) × ℕ) :=
      (q2 (m - 1)).biUnion fun e'' =>
        (Icc (m - 1 - q10 e'') (m - (h + 1))).map
          ⟨fun y => (e'', y), fun y1 y2 hy => (Prod.mk.inj hy).2⟩
    have hP_card : P.card = ∑ h'' ∈ Icc h (m - 1), (h'' + 1 - h) * f (m - 1) h'' := by
      have hdisj : (q2 (m - 1) : Set (Fin (m - 1) → ℕ)).PairwiseDisjoint
          (fun e'' => (Icc (m - 1 - q10 e'') (m - (h + 1))).map
            ⟨fun y => (e'', y), fun y1 y2 hy => (Prod.mk.inj hy).2⟩) := by
        intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [mem_map] at hp1 hp2
        obtain ⟨y1, _, rfl⟩ := hp1
        obtain ⟨y2, _, heq⟩ := hp2
        exact hne (Prod.mk.inj heq).1.symm
      rw [card_biUnion hdisj]
      have hcard_each : ∀ e'' ∈ q2 (m - 1),
          ((Icc (m - 1 - q10 e'') (m - (h + 1))).map
            ⟨fun y => (e'', y), fun y1 y2 hy => (Prod.mk.inj hy).2⟩).card =
          if h ≤ q10 e'' then q10 e'' + 1 - h else 0 := by
        intro e'' _
        rw [card_map, Nat.card_Icc]
        have hsl_le : q10 e'' ≤ m - 1 := q11 e''
        by_cases hh : h ≤ q10 e''
        · rw [if_pos hh]
          omega
        · rw [if_neg hh]
          omega
      rw [sum_congr rfl hcard_each]
      have hpart : q2 (m - 1) = (range m).biUnion (q12 (m - 1)) := by
        ext e''
        simp only [mem_biUnion, mem_range, q12, mem_filter]
        constructor
        · intro he''
          have := q11 e''
          exact ⟨q10 e'', by omega, he'', rfl⟩
        · rintro ⟨_, _, he'', _⟩
          exact he''
      rw [hpart, sum_biUnion]
      · have hterm : ∀ h'' ∈ range m,
            ∑ e'' ∈ q12 (m - 1) h'', (if h ≤ q10 e'' then q10 e'' + 1 - h else 0) =
            if h ≤ h'' then (h'' + 1 - h) * f (m - 1) h'' else 0 := by
          intro h'' _
          have hc : ∀ e'' ∈ q12 (m - 1) h'',
              (if h ≤ q10 e'' then q10 e'' + 1 - h else 0) =
              if h ≤ h'' then h'' + 1 - h else 0 := by
            intro e'' he''
            simp only [q12, mem_filter] at he''
            rw [he''.2]
          rw [sum_congr rfl hc, sum_const, smul_eq_mul]
          by_cases hh : h ≤ h''
          · simp [hh, f, mul_comm]
          · simp [hh]
        rw [sum_congr rfl hterm]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext h''
        simp only [mem_filter, mem_range, mem_Icc]
        omega
      · intro a _ b _ hab
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro e ha hb
        simp only [q12, mem_filter] at ha hb
        exact hab (ha.2.symm.trans hb.2)
    rw [← hP_card]
    refine Finset.card_bij
      (fun e _ => (fun i : Fin (m - 1) => e ⟨i.val, by omega⟩, e ⟨m, by omega⟩)) ?_ ?_ ?_
    · intro e he
      simp only [S2, S, q12, mem_filter, q3] at he
      obtain ⟨⟨hval, hsl⟩, hdec⟩ := he
      let e'' : Fin (m - 1) → ℕ := fun i => e ⟨i.val, by omega⟩
      have hval'' : q1 (m - 1) e'' :=
        ⟨fun i => hval.1 ⟨i.val, by omega⟩,
         fun i j k hij hjk => hval.2 ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ ⟨k.val, by omega⟩ hij hjk⟩
      have hall_lt_y : ∀ i : Fin (m - 1), e'' i < e ⟨m, by omega⟩ := fun i =>
        hval.2 ⟨i.val, by omega⟩ ⟨m - 1, by omega⟩ ⟨m, by omega⟩
          (by show i.val < m - 1; omega) (by show m - 1 < m; omega)
      have hmax_e : q5 e = e ⟨m - 1, by omega⟩ := by
        apply le_antisymm
        · rw [q7]
          intro i
          by_cases hi : i.val < m - 1
          · exact le_trans (hall_lt_y ⟨i.val, hi⟩).le hdec
          · by_cases hi2 : i.val = m - 1
            · have : i = ⟨m - 1, by omega⟩ := Fin.ext hi2
              rw [this]
            · have : i = ⟨m, by omega⟩ := Fin.ext (by show i.val = m; omega)
              rw [this]; exact hdec
        · exact q6 e ⟨m - 1, by omega⟩
      simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hmax_e] at hsl
      have hx_eq : e ⟨m - 1, by omega⟩ = m - (h + 1) := by omega
      simp only [P, mem_biUnion, mem_map, mem_Icc]
      refine ⟨e'', q3.mpr hval'', e ⟨m, by omega⟩, ⟨?_, ?_⟩, rfl⟩
      · by_cases hm1 : m = 1
        · subst hm1; simp [q10]
        · have hm2 : 0 < m - 1 := by omega
          have hlt := q8 hm2 e'' (e ⟨m, by omega⟩) hall_lt_y
          have hle := q9 hval''
          have hne0 : m - 1 ≠ 0 := by omega
          simp only [q10, hne0, if_false]
          omega
      · rw [← hx_eq]; exact hdec
    · intro e1 he1 e2 he2 hpair
      simp only [S2, S, q12, mem_filter, q3] at he1 he2
      have hx_of : ∀ e : Fin (m + 1) → ℕ, q1 (m + 1) e → q10 e = h + 1 →
          e ⟨m, by omega⟩ ≤ e ⟨m - 1, by omega⟩ → e ⟨m - 1, by omega⟩ = m - (h + 1) := by
        intro e hval hsl hdec
        have hmax_e : q5 e = e ⟨m - 1, by omega⟩ := by
          apply le_antisymm
          · rw [q7]
            intro i
            by_cases hi : i.val < m - 1
            · have hlt := hval.2 ⟨i.val, by omega⟩ ⟨m - 1, by omega⟩ ⟨m, by omega⟩
                (by show i.val < m - 1; omega) (by show m - 1 < m; omega)
              exact le_trans hlt.le hdec
            · by_cases hi2 : i.val = m - 1
              · have : i = ⟨m - 1, by omega⟩ := Fin.ext hi2; rw [this]
              · have : i = ⟨m, by omega⟩ := Fin.ext (by show i.val = m; omega); rw [this]; exact hdec
          · exact q6 e ⟨m - 1, by omega⟩
        simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hmax_e] at hsl
        omega
      have hx1 := hx_of e1 he1.1.1 he1.1.2 he1.2
      have hx2 := hx_of e2 he2.1.1 he2.1.2 he2.2
      have hpre := (Prod.mk.inj hpair).1
      have hy := (Prod.mk.inj hpair).2
      funext i
      by_cases hi : i.val < m - 1
      · exact congrFun hpre ⟨i.val, hi⟩
      · by_cases hi2 : i.val = m - 1
        · have : i = ⟨m - 1, by omega⟩ := Fin.ext hi2
          rw [this, hx1, hx2]
        · have : i = ⟨m, by omega⟩ := Fin.ext (by show i.val = m; omega)
          rw [this, hy]
    · intro p hp
      simp only [P, mem_biUnion, mem_map, mem_Icc] at hp
      obtain ⟨e'', he'', y, ⟨hy_lo, hy_hi⟩, rfl⟩ := hp
      rw [q3] at he''
      let e : Fin (m + 1) → ℕ := fun i =>
        if hi : i.val < m - 1 then e'' ⟨i.val, hi⟩
        else if i.val = m - 1 then m - (h + 1)
        else y
      have hall_lt_y : ∀ i : Fin (m - 1), e'' i < y := by
        intro i
        have hm2 : m - 1 ≠ 0 := by have := i.isLt; omega
        have hle := q9 he''
        simp only [q10, hm2, if_false] at hy_lo
        have := q6 e'' i
        omega
      refine ⟨e, ?_, ?_⟩
      · simp only [S2, S, q12, mem_filter, q3]
        have he_val : q1 (m + 1) e := by
          refine ⟨?_, ?_⟩
          · intro i
            simp only [e]
            split_ifs with hi1 hi2
            · exact he''.1 ⟨i.val, hi1⟩
            · omega
            · omega
          · intro i j k hij hjk
            have hi : i.val < m - 1 := by omega
            simp only [e, hi, dite_true]
            by_cases hk1 : k.val < m - 1
            · have hj : j.val < m - 1 := by omega
              simp only [hk1, dite_true]
              exact he''.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩ ⟨k.val, hk1⟩ hij hjk
            · simp only [hk1, dite_false]
              by_cases hk2 : k.val = m - 1
              · simp only [hk2, if_true]
                exact lt_of_lt_of_le (hall_lt_y ⟨i.val, hi⟩) hy_hi
              · simp only [hk2, if_false]
                exact hall_lt_y ⟨i.val, hi⟩
        have hmax_e : q5 e = m - (h + 1) := by
          apply le_antisymm
          · rw [q7]
            intro i
            simp only [e]
            split_ifs with hi1 hi2
            · exact le_trans (hall_lt_y ⟨i.val, hi1⟩).le hy_hi
            · exact le_rfl
            · exact hy_hi
          · have := q6 e ⟨m - 1, by omega⟩
            simpa [e] using this
        have hsl_e : q10 e = h + 1 := by
          simp only [q10, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, hmax_e]
          omega
        have hdec_e : e ⟨m, by omega⟩ ≤ e ⟨m - 1, by omega⟩ := by
          have h1 : ¬ m < m - 1 := by omega
          grind
        exact ⟨⟨he_val, hsl_e⟩, hdec_e⟩
      · apply Prod.ext
        · funext i
          change (if hi : i.val < m - 1 then e'' ⟨i.val, hi⟩
            else if i.val = m - 1 then m - (h + 1) else y) = e'' i
          simp [i.isLt]
        · change (if hi : m < m - 1 then e'' ⟨m, hi⟩
            else if m = m - 1 then m - (h + 1) else y) = y
          have h1 : ¬ m < m - 1 := by omega
          have h2 : m ≠ m - 1 := by omega
          simp [h1, h2]

lemma q21 (f g : PowerSeries ℚ) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g) n

def q22 : ℕ → ℚ
  | 0 => 0
  | 1 => 1
  | n + 2 =>
    let lhs := 2 * q22 (n + 1) +
      ∑ i ∈ (range (n + 2)).attach,
        have _ : i.1 < n + 2 := mem_range.mp i.2
        have _ : n + 1 - i.1 < n + 2 := by omega
        q22 i.1 * q22 (n + 1 - i.1)
    let a2 := ∑ i ∈ (Icc 1 (n + 1)).attach,
      have hi := mem_Icc.mp i.2
      have _ : i.1 < n + 2 := by omega
      have _ : n + 2 - i.1 < n + 2 := by omega
      q22 i.1 * q22 (n + 2 - i.1)
    let a3 := ∑ i ∈ (Icc 1 (n + 1)).attach,
      have hi := mem_Icc.mp i.2
      have _ : i.1 < n + 2 := by omega
      ∑ j ∈ (Icc 1 (n + 1 - i.1)).attach,
        have hj := mem_Icc.mp j.2
        have _ : j.1 < n + 2 := by omega
        have _ : n + 2 - i.1 - j.1 < n + 2 := by omega
        q22 i.1 * q22 j.1 * q22 (n + 2 - i.1 - j.1)
    lhs - a2 + a3

lemma q23 : q22 0 = 0 := by rw [q22]
lemma q24 : q22 1 = 1 := by rw [q22]
lemma q25 (n : ℕ) :
    q22 (n + 2) =
      (2 * q22 (n + 1) + ∑ i ∈ range (n + 2), q22 i * q22 (n + 1 - i)) -
      (∑ i ∈ Icc 1 (n + 1), q22 i * q22 (n + 2 - i)) +
      (∑ i ∈ Icc 1 (n + 1), ∑ j ∈ Icc 1 (n + 1 - i),
        q22 i * q22 j * q22 (n + 2 - i - j)) := by
  rw [q22]
  have h1 : (∑ i ∈ (range (n + 2)).attach, q22 i.1 * q22 (n + 1 - i.1)) =
      ∑ i ∈ range (n + 2), q22 i * q22 (n + 1 - i) :=
    sum_attach (range (n + 2)) (fun i => q22 i * q22 (n + 1 - i))
  have h2 : (∑ i ∈ (Icc 1 (n + 1)).attach, q22 i.1 * q22 (n + 2 - i.1)) =
      ∑ i ∈ Icc 1 (n + 1), q22 i * q22 (n + 2 - i) :=
    sum_attach (Icc 1 (n + 1)) (fun i => q22 i * q22 (n + 2 - i))
  have h3 : (∑ i ∈ (Icc 1 (n + 1)).attach,
        ∑ j ∈ (Icc 1 (n + 1 - i.1)).attach, q22 i.1 * q22 j.1 * q22 (n + 2 - i.1 - j.1)) =
      ∑ i ∈ Icc 1 (n + 1), ∑ j ∈ Icc 1 (n + 1 - i), q22 i * q22 j * q22 (n + 2 - i - j) := by
    trans (∑ i ∈ (Icc 1 (n + 1)).attach,
        ∑ j ∈ Icc 1 (n + 1 - i.1), q22 i.1 * q22 j * q22 (n + 2 - i.1 - j))
    · refine sum_congr rfl fun i _ => ?_
      exact sum_attach (Icc 1 (n + 1 - i.1)) (fun j => q22 i.1 * q22 j * q22 (n + 2 - i.1 - j))
    · exact sum_attach (Icc 1 (n + 1))
        (fun i => ∑ j ∈ Icc 1 (n + 1 - i), q22 i * q22 j * q22 (n + 2 - i - j))
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg (2 * q22 (n + 1) + ·) h1) h2) h3

noncomputable def q26 : PowerSeries ℚ := PowerSeries.mk q22

lemma q27 : PowerSeries.coeff 0 q26 = 0 := by simp [q26, q23]
lemma q28 : PowerSeries.coeff 1 q26 = 1 := by simp [q26, q24]

lemma q29 : (1 + q26) ^ 2 * PowerSeries.X = q26 * (1 + q26 - q26 ^ 2) := by
  ext n
  cases n with
  | zero =>
    simp [q26, q23]
  | succ m =>
    cases m with
    | zero =>
      rw [mul_comm, PowerSeries.coeff_succ_X_mul, sq, q21, q21]
      simp [sum_range_succ, q26, q23, q24, sq, q21]
    | succ k =>
      have hLHS : PowerSeries.coeff (k + 2) ((1 + q26) ^ 2 * PowerSeries.X) =
          2 * q22 (k + 1) + ∑ i ∈ range (k + 2), q22 i * q22 (k + 1 - i) := by
        rw [mul_comm, PowerSeries.coeff_succ_X_mul]
        have hexp : (1 + q26) ^ 2 = 1 + PowerSeries.C 2 * q26 + q26 * q26 := by
          have h2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := map_ofNat _ 2
          grind
        rw [hexp, map_add, map_add, PowerSeries.coeff_one, if_neg (by omega : k + 1 ≠ 0),
          zero_add, PowerSeries.coeff_C_mul, q21]
        simp [q26]
      have hA2 : PowerSeries.coeff (k + 2) (q26 * q26) =
          ∑ i ∈ Icc 1 (k + 1), q22 i * q22 (k + 2 - i) := by
        rw [q21]
        simp only [q26, coeff_mk]
        rw [sum_range_succ, sum_range_succ']
        simp only [q23, zero_mul, mul_zero, Nat.sub_self, add_zero]
        refine sum_nbij (fun i => i + 1) ?_ ?_ ?_ ?_
        · simp
        · simp
        · intro i hi
          simp only [mem_coe, mem_Icc] at hi
          exact ⟨i - 1, by simp only [mem_coe, mem_range]; omega, by dsimp only; omega⟩
        · intro _ _; rfl
      have hA3 : PowerSeries.coeff (k + 2) (q26 * q26 * q26) =
          ∑ i ∈ Icc 1 (k + 1), ∑ j ∈ Icc 1 (k + 1 - i),
            q22 i * q22 j * q22 (k + 2 - i - j) := by
        rw [q21]
        have hstep : ∑ s ∈ range (k + 3),
            PowerSeries.coeff s (q26 * q26) * PowerSeries.coeff (k + 2 - s) q26 =
            ∑ s ∈ Icc 2 (k + 1),
              (∑ i ∈ Icc 1 (s - 1), q22 i * q22 (s - i)) * q22 (k + 2 - s) := by
          have hzero : ∀ s ∈ range (k + 3), s ∉ Icc 2 (k + 1) →
              PowerSeries.coeff s (q26 * q26) * PowerSeries.coeff (k + 2 - s) q26 = 0 := by
            intro s hs hnot
            simp only [mem_range] at hs
            simp only [mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with hlt | hgt
            · have hs01 : s = 0 ∨ s = 1 := by omega
              rcases hs01 with rfl | rfl
              · simp [q21, q26, q23]
              · simp [q21, sum_range_succ, q26, q23]
            · have hsk : s = k + 2 := by omega
              subst hsk
              simp [q26, q23]
          rw [← sum_subset (show Icc 2 (k + 1) ⊆ range (k + 3) by
            intro s hs; simp only [mem_Icc, mem_range] at hs ⊢; omega) hzero]
          refine sum_congr rfl fun s hs => ?_
          simp only [mem_Icc] at hs
          congr 1
          · rw [q21]
            simp only [q26, coeff_mk]
            have hsub : Icc 1 (s - 1) ⊆ range (s + 1) := by
              intro i hi; simp only [mem_Icc, mem_range] at hi ⊢; omega
            symm
            refine sum_subset hsub ?_
            intro i hi hnot
            simp only [mem_range] at hi
            simp only [mem_Icc, not_and_or, not_le] at hnot
            rcases hnot with h0 | hs'
            · have : i = 0 := by omega
              subst this; simp [q23]
            · have : i = s := by omega
              subst this; simp [q23]
          · simp [q26]
        rw [hstep]
        have hflat1 : ∑ s ∈ Icc 2 (k + 1),
              (∑ i ∈ Icc 1 (s - 1), q22 i * q22 (s - i)) * q22 (k + 2 - s) =
            ∑ p ∈ (Icc 2 (k + 1)).sigma (fun s => Icc 1 (s - 1)),
              q22 p.2 * q22 (p.1 - p.2) * q22 (k + 2 - p.1) := by
          rw [sum_sigma]
          refine sum_congr rfl fun s _ => ?_
          rw [sum_mul]
        have hflat2 : ∑ i ∈ Icc 1 (k + 1), ∑ j ∈ Icc 1 (k + 1 - i),
              q22 i * q22 j * q22 (k + 2 - i - j) =
            ∑ p ∈ (Icc 1 (k + 1)).sigma (fun i => Icc 1 (k + 1 - i)),
              q22 p.1 * q22 p.2 * q22 (k + 2 - p.1 - p.2) := by
          rw [sum_sigma]
        rw [hflat1, hflat2]
        refine sum_nbij (fun p => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [mem_sigma, mem_Icc] at hp ⊢
          omega
        · intro p1 hp1 p2 hp2 heq
          simp only [mem_coe, mem_sigma, mem_Icc] at hp1 hp2
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨h2, h1⟩ := heq
          exact Sigma.ext (by omega) (heq_of_eq h2)
        · intro q hq
          simp only [mem_coe, mem_sigma, mem_Icc] at hq
          refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
          · simp only [mem_coe, mem_sigma, mem_Icc]; omega
          · exact Sigma.ext rfl (heq_of_eq (by dsimp only; omega))
        · intro p hp
          simp only [mem_sigma, mem_Icc] at hp
          have h1 : k + 2 - p.2 - (p.1 - p.2) = k + 2 - p.1 := by omega
          rw [h1]
      have hRHS : PowerSeries.coeff (k + 2) (q26 * (1 + q26 - q26 ^ 2)) =
          q22 (k + 2) + PowerSeries.coeff (k + 2) (q26 * q26) -
            PowerSeries.coeff (k + 2) (q26 * q26 * q26) := by
        have hring : q26 * (1 + q26 - q26 ^ 2) = q26 + q26 * q26 - q26 * q26 * q26 := by
          ring
        rw [hring, map_sub, map_add]
        simp [q26]
      rw [hLHS, hRHS, hA2, hA3, q25]
      ring

lemma q30 : IsUnit (1 + q26) := by simp [PowerSeries.isUnit_iff_constantCoeff, q26, q23]

noncomputable def q31 : PowerSeries ℚ := (q30.unit⁻¹ : (PowerSeries ℚ)ˣ)

lemma q32 : (1 + q26) * q31 = 1 :=
  q30.unit.mul_inv

noncomputable def B : PowerSeries ℚ := q26 ^ 2 * q31

lemma q33 : IsUnit (1 - B) := by simp [PowerSeries.isUnit_iff_constantCoeff, B, q26, q23]

noncomputable def q34 : PowerSeries ℚ := (q33.unit⁻¹ : (PowerSeries ℚ)ˣ)

lemma q35 : (1 - B) * q34 = 1 :=
  q33.unit.mul_inv

lemma q36 : PowerSeries.X * (1 + q26) * q34 = q26 := by
  have h1 : (1 - B) * (1 + q26) = 1 + q26 - q26 ^ 2 := by grind [B, q32, mul_one]
  have h2 : (1 - B) * (PowerSeries.X * (1 + q26) * q34) = (1 - B) * q26 := by
    have hL : (1 - B) * (PowerSeries.X * (1 + q26) * q34) = PowerSeries.X * (1 + q26) := by grind [q35, mul_one]
    have hR : (1 - B) * q26 = PowerSeries.X * (1 + q26) := by
      have hmul : (1 + q26) * ((1 - B) * q26) = (1 + q26) * (PowerSeries.X * (1 + q26)) := by
        calc (1 + q26) * ((1 - B) * q26)
            = q26 * ((1 - B) * (1 + q26)) := by ring
          _ = q26 * (1 + q26 - q26 ^ 2) := by rw [h1]
          _ = (1 + q26) ^ 2 * PowerSeries.X := q29.symm
          _ = (1 + q26) * (PowerSeries.X * (1 + q26)) := by ring
      grind
    grind
  exact mul_left_cancel₀ q33.ne_zero h2

lemma q37 :
    PowerSeries.X ^ 2 * (1 + q26) * q34 ^ 2 = B := by
  have hmul : (1 + q26) * (PowerSeries.X ^ 2 * (1 + q26) * q34 ^ 2) = (1 + q26) * B := by grind [q36, q32, mul_one, B]
  exact mul_left_cancel₀ q30.ne_zero hmul

noncomputable def q38 (h : ℕ) : PowerSeries ℚ := (1 + q26) * B ^ h

lemma q39 : PowerSeries.coeff 0 B = 0 := by
  simp [B, sq, q21, q26, q23]

lemma q40 : PowerSeries.coeff 1 B = 0 := by simp [sq, q21, q26, q23, sum_range_succ, B]

lemma q41 {h m : ℕ} (hm : m < 2 * h) : PowerSeries.coeff m (B ^ h) = 0 := by
  induction h generalizing m with
  | zero => omega
  | succ h ih =>
    rw [pow_succ, q21]
    refine Finset.sum_eq_zero fun i hi => ?_
    by_cases hlt : i < 2 * h
    · rw [ih hlt, zero_mul]
    · have hrem : m - i = 0 ∨ m - i = 1 := by omega
      rcases hrem with h0 | h1
      · rw [h0, q39, mul_zero]
      · rw [h1, q40, mul_zero]

lemma q42 (P : PowerSeries ℚ) {h m : ℕ} (hm : m < 2 * h) :
    PowerSeries.coeff m (P * B ^ h) = 0 := by
  rw [q21]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [q41 (by omega : m - i < 2 * h), mul_zero]

lemma q43 (N : ℕ) :
    (∑ r ∈ range (N + 1), B ^ r) = q34 - B ^ (N + 1) * q34 := by
  have h1 : (1 - B) * (∑ r ∈ range (N + 1), B ^ r) = 1 - B ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ']
      ring
  have h2 : (1 - B) * (∑ r ∈ range (N + 1), B ^ r) =
      (1 - B) * (q34 - B ^ (N + 1) * q34) := by
    rw [h1, mul_sub]
    have hL : (1 - B) * q34 = 1 := q35
    have hR : (1 - B) * (B ^ (N + 1) * q34) = B ^ (N + 1) := by grind
    rw [hL, hR]
  exact mul_left_cancel₀ q33.ne_zero h2

lemma q44 (N : ℕ) :
    (∑ r ∈ range (N + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) =
      q34 ^ 2 - (((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) *
        B ^ (N + 1) * q34 ^ 2 := by
  have hstep1 : (1 - B) * (∑ r ∈ range (N + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) =
      (∑ r ∈ range (N + 1), B ^ r) - ((N + 1 : ℕ) : PowerSeries ℚ) * B ^ (N + 1) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ (fun r => ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) (N + 1), mul_add, ih,
        sum_range_succ (fun r => B ^ r) (N + 1)]
      push_cast
      rw [pow_succ (a := B) (n := N + 1)]
      ring
  have hstep2 : (1 - B) ^ 2 * (∑ r ∈ range (N + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) =
      1 - (((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) * B ^ (N + 1) := by
    rw [sq, mul_assoc, hstep1, mul_sub]
    have hg : (1 - B) * (∑ r ∈ range (N + 1), B ^ r) = 1 - B ^ (N + 1) := by grind [q43, mul_sub, q35]
    rw [hg]
    push_cast
    ring
  have hmul : (1 - B) ^ 2 * (∑ r ∈ range (N + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) =
      (1 - B) ^ 2 * (q34 ^ 2 -
        (((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) *
          B ^ (N + 1) * q34 ^ 2) := by
    rw [hstep2, mul_sub]
    have hsq : (1 - B) ^ 2 * q34 ^ 2 = 1 := by
      rw [← mul_pow, q35, one_pow]
    have h2 : (1 - B) ^ 2 * ((((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) *
          B ^ (N + 1) * q34 ^ 2) =
        (((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) * B ^ (N + 1) := by
      calc (1 - B) ^ 2 * ((((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) *
              B ^ (N + 1) * q34 ^ 2)
          = ((((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) *
              B ^ (N + 1)) * ((1 - B) ^ 2 * q34 ^ 2) := by ring
        _ = (((N + 2 : ℕ) : PowerSeries ℚ) - ((N + 1 : ℕ) : PowerSeries ℚ) * B) * B ^ (N + 1) := by grind
    rw [hsq, h2]
  exact mul_left_cancel₀ (pow_ne_zero 2 q33.ne_zero) hmul

lemma q45 (h : ℕ) : PowerSeries.coeff 0 (q38 h) = if h = 0 then 1 else 0 := by
  cases h with
  | zero => simp [q38, q26, q23]
  | succ h =>
    simp only [Nat.succ_ne_zero, if_false, q38]
    exact q42 (1 + q26) (by omega)

lemma q46 (m : ℕ) :
    PowerSeries.coeff (m + 1) (q38 0) =
      ∑ h' ∈ range (m + 1), PowerSeries.coeff m (q38 h') := by
  have h1 : PowerSeries.coeff (m + 1) (q38 0) = PowerSeries.coeff (m + 1) q26 := by
    simp [q38]
  rw [h1, ← q36]
  have hsum : ∑ h' ∈ range (m + 1), PowerSeries.coeff m (q38 h') =
      PowerSeries.coeff (m + 1) (PowerSeries.X * (1 + q26) * (∑ r ∈ range (m + 1), B ^ r)) := by
    rw [mul_assoc, PowerSeries.coeff_succ_X_mul, mul_sum, map_sum]
    refine sum_congr rfl fun r _ => by rfl
  rw [hsum, q43 m, mul_sub, map_sub]
  have hrem : PowerSeries.coeff (m + 1)
      (PowerSeries.X * (1 + q26) * (B ^ (m + 1) * q34)) = 0 := by
    have hrearr : PowerSeries.X * (1 + q26) * (B ^ (m + 1) * q34) =
        (PowerSeries.X * (1 + q26) * q34) * B ^ (m + 1) := by ring
    rw [hrearr]
    exact q42 _ (by omega)
  rw [hrem, sub_zero]

lemma q47 (m h : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff (m + 1) (q38 (h + 1)) =
      (∑ h' ∈ Icc (h + 1) m, PowerSeries.coeff m (q38 h')) +
      (∑ h'' ∈ Icc h (m - 1), ((h'' + 1 - h : ℕ) : ℚ) * PowerSeries.coeff (m - 1) (q38 h'')) := by
  have hF_split : q38 (h + 1) = q26 * B ^ (h + 1) + B ^ (h + 1) := by grind [q38]
  rw [hF_split, map_add]
  congr 1
  · have hsum1 : ∑ h' ∈ Icc (h + 1) m, PowerSeries.coeff m (q38 h') =
        ∑ r ∈ range (m + 1), PowerSeries.coeff m (q38 (h + 1 + r)) := by
      have hsub : Icc (h + 1) m ⊆ (range (m + 1)).image (fun r => h + 1 + r) := by
        intro h' hh'
        simp only [mem_Icc, mem_image, mem_range] at hh' ⊢
        exact ⟨h' - (h + 1), by omega, by omega⟩
      have hzero : ∀ h' ∈ (range (m + 1)).image (fun r => h + 1 + r), h' ∉ Icc (h + 1) m →
          PowerSeries.coeff m (q38 h') = 0 := by
        intro h' hh' hnot
        simp only [mem_image, mem_range] at hh'
        obtain ⟨r, _, rfl⟩ := hh'
        simp only [mem_Icc, not_and_or, not_le] at hnot
        unfold q38
        exact q42 (1 + q26) (by omega)
      rw [sum_subset hsub hzero, sum_image (fun a _ b _ hab => by omega)]
    rw [hsum1]
    have hpack : ∑ r ∈ range (m + 1), PowerSeries.coeff m (q38 (h + 1 + r)) =
        PowerSeries.coeff (m + 1) (PowerSeries.X * (1 + q26) * B ^ (h + 1) *
          (∑ r ∈ range (m + 1), B ^ r)) := by
      rw [mul_assoc, mul_assoc, PowerSeries.coeff_succ_X_mul]
      have : (1 + q26) * (B ^ (h + 1) * ∑ r ∈ range (m + 1), B ^ r) =
          ∑ r ∈ range (m + 1), q38 (h + 1 + r) := by
        rw [mul_sum, mul_sum]
        refine sum_congr rfl fun r _ => by simp only [q38, pow_add]
      rw [this, map_sum]
    rw [hpack, q43 m, mul_sub, map_sub]
    have hmain : PowerSeries.X * (1 + q26) * B ^ (h + 1) * q34 = q26 * B ^ (h + 1) := by grind [q36]
    have hrem : PowerSeries.coeff (m + 1)
        (PowerSeries.X * (1 + q26) * B ^ (h + 1) * (B ^ (m + 1) * q34)) = 0 := by
      have : PowerSeries.X * (1 + q26) * B ^ (h + 1) * (B ^ (m + 1) * q34) =
          (PowerSeries.X * (1 + q26) * B ^ (h + 1) * q34) * B ^ (m + 1) := by ring
      rw [this]
      exact q42 _ (by omega)
    rw [hmain, hrem, sub_zero]
  · have hsum2 : ∑ h'' ∈ Icc h (m - 1), ((h'' + 1 - h : ℕ) : ℚ) * PowerSeries.coeff (m - 1) (q38 h'') =
        ∑ r ∈ range (m + 1), ((r + 1 : ℕ) : ℚ) * PowerSeries.coeff (m - 1) (q38 (h + r)) := by
      have hsub : Icc h (m - 1) ⊆ (range (m + 1)).image (fun r => h + r) := by
        intro h'' hh''
        simp only [mem_Icc, mem_image, mem_range] at hh'' ⊢
        exact ⟨h'' - h, by omega, by omega⟩
      have hzero : ∀ h'' ∈ (range (m + 1)).image (fun r => h + r), h'' ∉ Icc h (m - 1) →
          ((h'' + 1 - h : ℕ) : ℚ) * PowerSeries.coeff (m - 1) (q38 h'') = 0 := by
        intro h'' hh'' hnot
        simp only [mem_image, mem_range] at hh''
        obtain ⟨r, _, rfl⟩ := hh''
        simp only [mem_Icc, not_and_or, not_le] at hnot
        unfold q38
        rw [q42 (1 + q26) (by omega), mul_zero]
      rw [sum_subset hsub hzero, sum_image (fun a _ b _ hab => by omega)]
      refine sum_congr rfl fun r _ => ?_
      have : h + r + 1 - h = r + 1 := by omega
      rw [this]
    rw [hsum2]
    have hpack : ∑ r ∈ range (m + 1), ((r + 1 : ℕ) : ℚ) * PowerSeries.coeff (m - 1) (q38 (h + r)) =
        PowerSeries.coeff (m + 1) (PowerSeries.X ^ 2 * (1 + q26) * B ^ h *
          (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r)) := by
      have hm2 : m + 1 = ((m - 1) + 1) + 1 := by omega
      have hX2 : PowerSeries.X ^ 2 * (1 + q26) * B ^ h *
          (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) =
          PowerSeries.X * (PowerSeries.X * ((1 + q26) * B ^ h *
            (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r))) := by ring
      rw [hX2]
      have hcoeff_shift : PowerSeries.coeff (m + 1)
          (PowerSeries.X * (PowerSeries.X * ((1 + q26) * B ^ h *
            (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r)))) =
          PowerSeries.coeff (m - 1) ((1 + q26) * B ^ h *
            (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r)) := by
        conv_lhs => rw [hm2]
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, ← hm2]
      rw [hcoeff_shift]
      have hsum_eq : (1 + q26) * B ^ h *
            (∑ r ∈ range (m + 1), ((r + 1 : ℕ) : PowerSeries ℚ) * B ^ r) =
          ∑ r ∈ range (m + 1), PowerSeries.C ((r + 1 : ℕ) : ℚ) * q38 (h + r) := by
        rw [mul_sum]
        refine sum_congr rfl fun r _ => ?_
        have hC : PowerSeries.C ((r + 1 : ℕ) : ℚ) = ((r + 1 : ℕ) : PowerSeries ℚ) := map_natCast _ _
        rw [hC]
        simp only [q38, pow_add]
        ring
      rw [hsum_eq, map_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [PowerSeries.coeff_C_mul]
    rw [hpack, q44 m, mul_sub, map_sub]
    have hmain : PowerSeries.X ^ 2 * (1 + q26) * B ^ h * q34 ^ 2 = B ^ (h + 1) := by grind [q37, pow_succ']
    have hrem : PowerSeries.coeff (m + 1)
        (PowerSeries.X ^ 2 * (1 + q26) * B ^ h *
          ((((m + 2 : ℕ) : PowerSeries ℚ) - ((m + 1 : ℕ) : PowerSeries ℚ) * B) *
            B ^ (m + 1) * q34 ^ 2)) = 0 := by
      have : PowerSeries.X ^ 2 * (1 + q26) * B ^ h *
          ((((m + 2 : ℕ) : PowerSeries ℚ) - ((m + 1 : ℕ) : PowerSeries ℚ) * B) *
            B ^ (m + 1) * q34 ^ 2) =
          (PowerSeries.X ^ 2 * (1 + q26) * B ^ h *
            (((m + 2 : ℕ) : PowerSeries ℚ) - ((m + 1 : ℕ) : PowerSeries ℚ) * B) * q34 ^ 2) *
            B ^ (m + 1) := by ring
      rw [this]
      exact q42 _ (by omega)
    rw [hmain, hrem, sub_zero]

lemma q48 : ∀ m h : ℕ, (f m h : ℚ) = PowerSeries.coeff m (q38 h) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro h
    cases m with
    | zero =>
      cases h with
      | zero => simp [q13, q45]
      | succ h => simp [q14, q45]
    | succ m' =>
      cases h with
      | zero =>
        rw [q19, q46]
        push_cast
        refine sum_congr rfl fun h' _ => ih m' (Nat.lt_succ_self m') h'
      | succ h' =>
        cases m' with
        | zero =>
          rw [q18]
          symm
          unfold q38
          exact q42 (1 + q26) (by omega)
        | succ m'' =>
          have hm1 : 1 ≤ m'' + 1 := Nat.succ_pos m''
          rw [q20 (m'' + 1) h' hm1, q47 (m'' + 1) h' hm1]
          push_cast
          congr 1
          · grind
          · grind

lemma q49 : A = q26 := by
  ext n
  cases n with
  | zero => simp [A, q26, q23]
  | succ m =>
    simp only [A, coeff_mk, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have h1 : (invSeqCount m : ℚ) = (f (m + 1) 0 : ℚ) := by
      rw [q16, q19]
    rw [h1, q48 (m + 1) 0]
    simp [q38]

lemma q50 : (1 + A) ^ 2 * PowerSeries.X = A * (1 + A - A ^ 2) := by
  rw [q49]
  exact q29

end Antigravity2_oeis_a049125

theorem OMA.solution : type_of% @OMA.S_oeis_a049125.main :=
  Antigravity2_oeis_a049125.q50
