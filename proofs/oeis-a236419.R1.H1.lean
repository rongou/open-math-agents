import OMAReductions.R_oeis_a236419_R1

namespace A236419Finite

open OMA.S_oeis_a236419

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L71-L98 (via LTS Wiki)
theorem strictPartitionCount_eq_subsetCount (n : ℕ) :
    q n =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  unfold q
  refine Finset.card_bij' (fun p _ => p.parts.toFinset)
    (fun s hs => ⟨s.val, fun {i} hi => by
        have := (Finset.mem_powerset.1 (Finset.mem_filter.1 hs).1) hi
        exact (Finset.mem_Icc.1 this).1,
      by simpa [Finset.sum_val] using (Finset.mem_filter.1 hs).2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [Multiset.mem_toFinset] at hi
      exact Finset.mem_Icc.2 ⟨p.parts_pos hi, by
        have := Multiset.le_sum_of_mem hi; rw [p.parts_sum] at this; exact this⟩
    · rw [Finset.sum_eq_multiset_sum, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]
      simpa using p.parts_sum
  · intro s hs
    simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
    exact s.nodup
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.1 hp).2
    ext1
    simp [Multiset.dedup_eq_self.2 hnd]
  · intro s hs
    ext1
    simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L100-L103 (via LTS Wiki)
theorem subsetCount_zero (n : ℕ) :
    ((Finset.Icc 1 0).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      if n = 0 then 1 else 0 := by
  by_cases h : n = 0 <;> simp [h, Finset.filter_singleton, eq_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L105-L125 (via LTS Wiki)
theorem subsetCount_succ (K n : ℕ) :
    ((Finset.Icc 1 (K + 1)).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card +
        if K + 1 ≤ n then
          ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n - (K + 1))).card
        else 0 := by
  simp only [Finset.card_filter]
  have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : K + 1 ∉ Finset.Icc 1 K := by simp
  rw [hIcc, Finset.sum_powerset_insert hnot]
  congr 1
  have key : ∀ t ∈ (Finset.Icc 1 K).powerset,
      (if ∑ x ∈ insert (K + 1) t, x = n then 1 else 0) =
        if K + 1 ≤ n then (if ∑ x ∈ t, x = n - (K + 1) then 1 else 0) else 0 := by
    intro t ht
    have hKt : K + 1 ∉ t := fun h => hnot (Finset.mem_powerset.1 ht h)
    rw [Finset.sum_insert hKt]
    split_ifs <;> omega
  rw [Finset.sum_congr rfl key]
  split_ifs <;> simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L128-L135 (via LTS Wiki)
theorem subsetCount_of_le (n : ℕ) : ∀ K, n ≤ K →
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = n)).card =
      ((Finset.Icc 1 n).powerset.filter (fun s => ∑ x ∈ s, x = n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih =>
    rw [subsetCount_succ, if_neg (by omega), add_zero, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L145-L148 (via LTS Wiki)
theorem tbl_length (N : ℕ) (t : ℕ → List ℕ)
    (h0 : t 0 = 1 :: List.replicate N 0)
    (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
    (K : ℕ) : (t K).length = N + 1 := by
  induction K with
  | zero => simp [h0]
  | succ K ih => simp [hs, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L150-L172 (via LTS Wiki)
theorem tbl_getD (N : ℕ) (t : ℕ → List ℕ)
    (h0 : t 0 = 1 :: List.replicate N 0)
    (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
    (K : ℕ) : ∀ i ≤ N, (t K).getD i 0 =
    ((Finset.Icc 1 K).powerset.filter (fun s => ∑ x ∈ s, x = i)).card := by
  induction K with
  | zero =>
    intro i hi
    rw [subsetCount_zero]
    rcases i with _ | i
    · simp [h0]
    · simp [h0, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    intro i hi
    have hlen := tbl_length N t h0 hs K
    rw [subsetCount_succ, ← ih i hi]
    simp only [hs, List.getD_eq_getElem?_getD, List.getElem?_zipWith]
    have h1 : i < (t K).length := by omega
    rw [List.getElem?_eq_getElem h1]
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, ← ih (i - (K + 1)) (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_replicate, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    · rw [if_neg hk, List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show i < K + 1 by omega]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L177-L184 (via LTS Wiki)
theorem strictPartitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    q n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) N).getD n 0 := by
  rw [strictPartitionCount_eq_subsetCount,
    tbl_getD N (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) rfl (fun _ => rfl)
      N n hn,
    subsetCount_of_le n N hn]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L367-L371 (via LTS Wiki)
theorem pc_le_card (n : ℕ) : ∀ p : n.Partition, ∀ i ∈ p.parts, i ≤ n := by
  intro p i hi
  have := Multiset.le_sum_of_mem hi
  rw [p.parts_sum] at this
  exact this

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L373-L376 (via LTS Wiki)
theorem partitionCount_eq_bounded (n : ℕ) :
    pt n = (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  unfold pt
  rw [Finset.filter_true_of_mem (fun p _ => pc_le_card n p), Finset.card_univ]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L378-L414 (via LTS Wiki)
theorem bounded_zero (n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ 0)).card =
      if n = 0 then 1 else 0 := by
  have key : ∀ p : n.Partition, (∀ i ∈ p.parts, i ≤ 0) ↔ p.parts = 0 := by
    intro p
    constructor
    · intro h
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have := p.parts_pos hi
      have := h i hi
      omega
    · intro h i hi
      rw [h] at hi
      simp at hi
  simp only [key]
  split_ifs with hn
  · subst hn
    rw [Finset.card_eq_one]
    refine ⟨Nat.Partition.indiscrete 0, ?_⟩
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _; exact Subsingleton.elim _ _
    · intro _
      have := p.parts_sum
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      have h1 := p.parts_pos hi
      have h2 := Multiset.le_sum_of_mem hi
      omega
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro p _ hp
    have := p.parts_sum
    rw [hp] at this
    simp at this
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L416-L460 (via LTS Wiki)
theorem bounded_succ (K n : ℕ) :
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card +
        if K + 1 ≤ n then
          (Finset.univ.filter (fun p : (n - (K + 1)).Partition => ∀ i ∈ p.parts, i ≤ K + 1)).card
        else 0 := by
  rw [← Finset.card_filter_add_card_filter_not (fun p : n.Partition => K + 1 ∈ p.parts),
    Finset.filter_filter, Finset.filter_filter, add_comm]
  congr 1
  · congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hK⟩ i hi
      have := h i hi
      have : i ≠ K + 1 := fun e => hK (e ▸ hi)
      omega
    · intro h
      exact ⟨fun i hi => by have := h i hi; omega, fun hm => by have := h _ hm; omega⟩
  · split_ifs with hn
    · refine Finset.card_bij'
        (fun p hp => Nat.Partition.partitionWithPartEquiv (by omega) hn
          ⟨p, (Finset.mem_filter.1 hp).2.2⟩)
        (fun q _ => ((Nat.Partition.partitionWithPartEquiv (n := n) (a := K + 1)
          (by omega) hn).symm q).1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        intro i hi
        rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
        exact hp.1 i (Multiset.mem_of_mem_erase hi)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts]
        refine ⟨fun i hi => ?_, Multiset.mem_cons_self _ _⟩
        rcases Multiset.mem_cons.1 hi with h | h
        · omega
        · exact hq i h
      · intro p hp
        simp
      · intro q hq
        simp
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro p _ ⟨_, hm⟩
      have := pc_le_card n p _ hm
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L463-L469 (via LTS Wiki)
theorem bounded_of_le (n : ℕ) : ∀ K, n ≤ K →
    (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ K)).card =
      (Finset.univ.filter (fun p : n.Partition => ∀ i ∈ p.parts, i ≤ n)).card := by
  intro K hK
  induction K, hK using Nat.le_induction with
  | base => rfl
  | succ K hK ih => rw [bounded_succ, if_neg (by omega), add_zero, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L472-L495 (via LTS Wiki)
theorem scan_spec (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ m ≤ N + 1, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).length = m ∧
      ∀ j < m, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) m).getD j 0 =
        f (m - 1 - j) := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (by omega)
    refine ⟨congrArg Nat.succ hlen, ?_⟩
    intro j hj
    rcases j with _ | j
    · show List.getD (_ :: _) 0 0 = _
      rw [List.getD_cons_zero, show m + 1 - 1 - 0 = m by omega, hf m (by omega)]
      congr 1
      split_ifs with h
      · rw [hget k (by omega)]; congr 1; omega
      · rfl
    · show List.getD (_ :: _) (j + 1) 0 = _
      rw [List.getD_cons_succ, hget j (by omega)]
      congr 1; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L497-L499 (via LTS Wiki)
theorem getD_reverse_of_lt (l : List ℕ) (i : ℕ) (hi : i < l.length) :
    l.reverse.getD i 0 = l.getD (l.length - 1 - i) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse hi]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L501-L509 (via LTS Wiki)
theorem scan_rev (N k : ℕ) (old : List ℕ) (f : ℕ → ℕ)
    (hf : ∀ i ≤ N, f i = old.getD i 0 + if k + 1 ≤ i then f (i - (k + 1)) else 0) :
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse.getD
        i 0 = f i := by
  intro i hi
  obtain ⟨hlen, hget⟩ := scan_spec N k old f hf (N + 1) le_rfl
  rw [getD_reverse_of_lt _ i (by omega), hlen, hget _ (by omega)]
  congr 1; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L512-L543 (via LTS Wiki)
theorem prow_spec (N : ℕ) (K : ℕ) :
    (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).length = N + 1 ∧
    ∀ i ≤ N, (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K).getD i 0 =
      (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  induction K with
  | zero =>
    refine ⟨by simp, fun i hi => ?_⟩
    rw [bounded_zero]
    rcases i with _ | i
    · simp
    · simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
  | succ K ih =>
    obtain ⟨_, hrow⟩ := ih
    have hf : ∀ i ≤ N,
        (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card =
          (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
            (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
              (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r)
                (N + 1)).reverse) K).getD i 0 +
          if K + 1 ≤ i then
            (Finset.univ.filter (fun p : (i - (K + 1)).Partition => ∀ j ∈ p.parts, j ≤ K + 1)).card
          else 0 := by
      intro i hi
      rw [hrow i hi, bounded_succ]
    obtain ⟨hlen, _⟩ := scan_spec N K _ _ hf (N + 1) le_rfl
    exact ⟨by simp only [List.length_reverse]; exact hlen, scan_rev N K _ _ hf⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L546-L551 (via LTS Wiki)
theorem partitionCount_eq_rec (N n : ℕ) (hn : n ≤ N) :
    pt n = (Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      N).getD n 0 := by
  rw [(prow_spec N N).2 n hn, bounded_of_le n N hn, ← partitionCount_eq_bounded]


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L670-L681 (via LTS Wiki)
theorem pack_lt (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    l.foldr (fun a acc => a + 2 ^ w * acc) 0 < 2 ^ (w * l.length) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hP := ih (fun x hx => hl x (by simp [hx]))
    simp only [List.foldr_cons, List.length_cons]
    calc a + 2 ^ w * l.foldr (fun a acc => a + 2 ^ w * acc) 0
        < 2 ^ w * (l.foldr (fun a acc => a + 2 ^ w * acc) 0 + 1) := by rw [mul_add]; omega
      _ ≤ 2 ^ w * 2 ^ (w * l.length) := Nat.mul_le_mul_left _ hP
      _ = 2 ^ (w * (l.length + 1)) := by rw [← pow_add]; ring_nf

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L684-L698 (via LTS Wiki)
theorem pack_digit (w : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) (i : ℕ) :
    (l.foldr (fun a acc => a + 2 ^ w * acc) 0 / 2 ^ (w * i)) % 2 ^ w = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih =>
    have ha : a < 2 ^ w := hl a (by simp)
    have hl' : ∀ x ∈ l, x < 2 ^ w := fun x hx => hl x (by simp [hx])
    have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
    simp only [List.foldr_cons]
    rcases i with _ | i
    · rw [mul_zero, pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
      simp
    · rw [show w * (i + 1) = w + w * i by ring, pow_add, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt ha, zero_add, ih hl' i]
      simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L700-L709 (via LTS Wiki)
theorem pack_append (w : ℕ) (l₁ l₂ : List ℕ) :
    (l₁ ++ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 +
        2 ^ (w * l₁.length) * l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ with
  | nil => simp
  | cons a l₁ ih =>
    simp only [List.cons_append, List.foldr_cons, List.length_cons, ih]
    rw [show w * (l₁.length + 1) = w + w * l₁.length by ring, pow_add]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L711-L715 (via LTS Wiki)
theorem pack_replicate_zero (w k : ℕ) :
    (List.replicate k 0).foldr (fun a acc => a + 2 ^ w * acc) 0 = 0 := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L718-L721 (via LTS Wiki)
theorem pack_shift (w k : ℕ) (l : List ℕ) :
    (List.replicate k 0 ++ l).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      2 ^ (w * k) * l.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  rw [pack_append, pack_replicate_zero, List.length_replicate, zero_add]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L724-L735 (via LTS Wiki)
theorem pack_add (w : ℕ) (l₁ l₂ : List ℕ) (h : l₁.length = l₂.length) :
    (List.zipWith (· + ·) l₁ l₂).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l₁.foldr (fun a acc => a + 2 ^ w * acc) 0 + l₂.foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, List.length_cons] at h ⊢
      rw [ih l₂ (by omega)]
      ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L738-L752 (via LTS Wiki)
theorem pack_take (w m : ℕ) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ w) :
    (l.take m).foldr (fun a acc => a + 2 ^ w * acc) 0 =
      l.foldr (fun a acc => a + 2 ^ w * acc) 0 % 2 ^ (w * m) := by
  have hsplit := pack_append w (l.take m) (l.drop m)
  rw [List.take_append_drop] at hsplit
  have hlt := pack_lt w (l.take m) (fun x hx => hl x (List.mem_of_mem_take hx))
  rw [List.length_take] at hsplit hlt
  rcases le_total m l.length with hm | hm
  · rw [min_eq_left hm] at hsplit hlt
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  · rw [min_eq_right hm] at hsplit hlt
    rw [List.take_of_length_le hm]
    have hfull := pack_lt w l hl
    refine (Nat.mod_eq_of_lt (lt_of_lt_of_le hfull ?_)).symm
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)

section PackQ

variable (w N : ℕ) (hw : N < w) (t : ℕ → List ℕ) (h0 : t 0 = 1 :: List.replicate N 0)
  (hs : ∀ K, t (K + 1) = List.zipWith (· + ·) (t K) (List.replicate (K + 1) 0 ++ t K))
  (Q : ℕ → ℕ) (hQ0 : Q 0 = 1)
  (hQs : ∀ K, Q (K + 1) = Q K + (2 ^ (w * (K + 1)) * Q K) % 2 ^ (w * (N + 1)))
include h0 hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L764-L771 (via LTS Wiki)
theorem tbl_entry_le (K x : ℕ) (hx : x ∈ t K) : x ≤ 2 ^ K := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := tbl_length N t h0 hs K
  have h := tbl_getD N t h0 hs K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ ((Finset.Icc 1 K).powerset).card := Finset.card_filter_le _ _
    _ = 2 ^ K := by rw [Finset.card_powerset, Nat.card_Icc]; congr 1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L773-L793 (via LTS Wiki)
include hw hQ0 hQs in
theorem Q_eq_pack : ∀ K ≤ N, Q K = (t K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K hK
  induction K with
  | zero =>
    rw [hQ0, h0]
    simp only [List.foldr_cons, pack_replicate_zero]
    ring
  | succ K ih =>
    have hl := tbl_length N t h0 hs K
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ t K, x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact lt_of_le_of_lt (tbl_entry_le N t h0 hs K x h)
          (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [hQs, ih (by omega), hs, List.zipWith_eq_zipWith_take_min]
    have hmin : min (t K).length (List.replicate (K + 1) 0 ++ t K).length = N + 1 := by
      simp [hl]
    rw [hmin, List.take_of_length_le (by omega),
      pack_add w _ _ (by simp [hl]), pack_take w (N + 1) _ hbound, pack_shift]

end PackQ

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L798-L816 (via LTS Wiki)
theorem strictPartitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    q n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have ht0 : (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) 0 =
      1 :: List.replicate N 0 := rfl
  have hts : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) (K + 1) =
      List.zipWith (· + ·) ((fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
        (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K)
        (List.replicate (K + 1) 0 ++ (fun K => Nat.rec (motive := fun _ => List ℕ)
          (1 :: List.replicate N 0)
          (fun k l => List.zipWith (· + ·) l (List.replicate (k + 1) 0 ++ l)) K) K) :=
    fun _ => rfl
  rw [Q_eq_pack w N hw _ ht0 hts (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => B + (2 ^ (w * (K + 1)) * B) % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N le_rfl,
    pack_digit w _ (fun x hx => lt_of_le_of_lt (tbl_entry_le N _ ht0 hts N x hx)
      (Nat.pow_lt_pow_right (by norm_num) hw)) n]
  exact strictPartitionCount_eq_rec N n hn

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1294-L1299 (via LTS Wiki)
theorem partitionCount_le_two_pow (n : ℕ) : pt n ≤ 2 ^ n := by
  unfold pt
  calc Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
        Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
    _ = 2 ^ (n - 1) := composition_card n
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1302-L1315 (via LTS Wiki)
theorem geo_iter (A P X M : ℕ) (G : ℕ → ℕ) (hG0 : G 0 = 1)
    (hGs : ∀ j, G (j + 1) = (1 + X * G j) % M) (h : P ≡ A + X * P [MOD M]) :
    ∀ j, P ≡ A * G j + X ^ (j + 1) * P [MOD M] := by
  intro j
  induction j with
  | zero => simpa [hG0] using h
  | succ j ih =>
    have step : P ≡ A + X * (A * G j + X ^ (j + 1) * P) [MOD M] :=
      h.trans (Nat.ModEq.add_left _ (Nat.ModEq.mul_left _ ih))
    refine step.trans ?_
    have e : A + X * (A * G j + X ^ (j + 1) * P) =
        A * (1 + X * G j) + X ^ (j + 1 + 1) * P := by ring
    rw [e, hGs]
    exact Nat.ModEq.add_right _ (Nat.ModEq.mul_left _ (Nat.mod_modEq _ _).symm)

section PackP

variable (w N : ℕ) (hw : N < w) (pr : ℕ → List ℕ)
  (hpr : ∀ K, pr K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
    (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
      (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K)
include hpr

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1325-L1325 (via LTS Wiki)
theorem pr_length (K : ℕ) : (pr K).length = N + 1 := by rw [hpr]; exact (prow_spec N K).1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1327-L1329 (via LTS Wiki)
theorem pr_getD (K i : ℕ) (hi : i ≤ N) : (pr K).getD i 0 =
    (Finset.univ.filter (fun p : i.Partition => ∀ j ∈ p.parts, j ≤ K)).card := by
  rw [hpr]; exact (prow_spec N K).2 i hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1331-L1341 (via LTS Wiki)
include hw in
theorem pr_entry_lt (K x : ℕ) (hx : x ∈ pr K) : x < 2 ^ w := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
  have hlen := pr_length N pr hpr K
  have h := pr_getD N pr hpr K i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [h]
  calc _ ≤ (Finset.univ : Finset i.Partition).card := Finset.card_filter_le _ _
    _ = pt i := by rw [Finset.card_univ]; rfl
    _ ≤ 2 ^ i := partitionCount_le_two_pow i
    _ < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1344-L1366 (via LTS Wiki)
theorem pr_succ_eq (K : ℕ) : pr (K + 1) =
    List.zipWith (· + ·) (pr K) ((List.replicate (K + 1) 0 ++ pr (K + 1)).take (N + 1)) := by
  apply List.ext_getElem
  · simp [pr_length N pr hpr]
  · intro i h1 h2
    have hi : i ≤ N := by rw [pr_length N pr hpr] at h1; omega
    have e1 := pr_getD N pr hpr (K + 1) i hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at e1
    rw [e1, List.getElem_zipWith, List.getElem_take, bounded_succ]
    have e0 := pr_getD N pr hpr K i hi
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e0
    rw [e0]
    congr 1
    by_cases hk : K + 1 ≤ i
    · rw [if_pos hk, List.getElem_append_right (by simp; omega)]
      have e2 := pr_getD N pr hpr (K + 1) (i - (K + 1)) (by omega)
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [pr_length N pr hpr]; omega), Option.getD_some] at e2
      simp only [List.length_replicate]
      rw [e2]
    · rw [if_neg hk, List.getElem_append_left (by simp; omega)]
      simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1368-L1414 (via LTS Wiki)
include hw in
theorem P_eq_pack (P : ℕ → ℕ) (hP0 : P 0 = 1)
    (hPs : ∀ K, P (K + 1) = (P K * Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
        % 2 ^ (w * (N + 1))) :
    ∀ K, P K = (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0 := by
  intro K
  induction K with
  | zero =>
    rw [hP0, hpr]
    show 1 = (1 :: List.replicate N 0).foldr (fun a acc => a + 2 ^ w * acc) 0
    simp only [List.foldr_cons, pack_replicate_zero]; ring
  | succ K ih =>
    set M := 2 ^ (w * (N + 1)) with hM
    set X := 2 ^ (w * (K + 1)) with hX
    set A := (pr K).foldr (fun a acc => a + 2 ^ w * acc) 0
    set Pk := (pr (K + 1)).foldr (fun a acc => a + 2 ^ w * acc) 0 with hPk
    have hbound : ∀ x ∈ List.replicate (K + 1) 0 ++ pr (K + 1), x < 2 ^ w := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · rw [List.eq_of_mem_replicate h]; exact Nat.two_pow_pos w
      · exact pr_entry_lt w N hw pr hpr (K + 1) x h
    have hP : Pk = A + (X * Pk) % M := by
      rw [hPk]
      conv_lhs => rw [pr_succ_eq N pr hpr K]
      rw [pack_add w _ _ (by simp [pr_length N pr hpr]), pack_take w (N + 1) _ hbound,
        pack_shift]
    have hPlt : Pk < M := by
      have := pack_lt w (pr (K + 1)) (fun x hx => pr_entry_lt w N hw pr hpr (K + 1) x hx)
      rwa [pr_length N pr hpr] at this
    have hmod : Pk ≡ A + X * Pk [MOD M] := by
      conv_lhs => rw [hP]
      exact Nat.ModEq.add_left _ (Nat.mod_modEq _ _)
    have hit := geo_iter A Pk X M (fun j => Nat.rec (motive := fun _ => ℕ) 1
      (fun _ g => (1 + X * g) % M) j) rfl (fun _ => rfl) hmod (N / (K + 1))
    have hdvd : M ∣ X ^ (N / (K + 1) + 1) := by
      rw [hM, hX, ← pow_mul]
      apply Nat.pow_dvd_pow
      have : N + 1 ≤ (K + 1) * (N / (K + 1) + 1) := Nat.lt_mul_div_succ N (by omega)
      calc w * (N + 1) ≤ w * ((K + 1) * (N / (K + 1) + 1)) := Nat.mul_le_mul_left _ this
        _ = w * (K + 1) * (N / (K + 1) + 1) := by ring
    have hzero : X ^ (N / (K + 1) + 1) * Pk ≡ 0 [MOD M] :=
      (Nat.modEq_zero_iff_dvd.2 (Dvd.dvd.mul_right hdvd Pk))
    have hfin := hit.trans (Nat.ModEq.add_left _ hzero)
    rw [add_zero] at hfin
    rw [hPs, ih]
    exact Eq.trans (hfin.symm : _ % M = Pk % M) (Nat.mod_eq_of_lt hPlt)

end PackP

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/56a54b64f89352837096b995fc2e5df79a67444d/reductions/oeis-a000009.R8.lean#L1419-L1436 (via LTS Wiki)
theorem partitionCount_eq_packed (w N n : ℕ) (hw : N < w) (hn : n ≤ N) :
    pt n = ((Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) N) / 2 ^ (w * n)) % 2 ^ w := by
  have hpr : ∀ K, (fun K => Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse)
      K) K = Nat.rec (motive := fun _ => List ℕ) (1 :: List.replicate N 0)
      (fun k old => (Nat.rec (motive := fun _ => List ℕ) []
        (fun i r => (old.getD i 0 + if k + 1 ≤ i then r.getD k 0 else 0) :: r) (N + 1)).reverse) K :=
    fun _ => rfl
  rw [P_eq_pack w N hw _ hpr (fun K => Nat.rec (motive := fun _ => ℕ) 1
      (fun K B => (B * Nat.rec (motive := fun _ => ℕ) 1
        (fun _ g => (1 + 2 ^ (w * (K + 1)) * g) % 2 ^ (w * (N + 1))) (N / (K + 1)))
          % 2 ^ (w * (N + 1))) K) rfl (fun _ => rfl) N,
    pack_digit w _ (fun x hx => pr_entry_lt w N hw _ hpr N x hx) n]
  exact partitionCount_eq_rec N n hn


set_option maxRecDepth 10000 in
private theorem fastPower (e : ℕ) :
    (2 : ZMod 80662281083)^e = npowBinRecAuto e (2 : ZMod 80662281083) := by
  change npowRecAuto e (2 : ZMod 80662281083) = _
  rw [npowRec_eq_npowBinRec]

set_option maxRecDepth 10000 in
private theorem primeLarge : Nat.Prime 80662281083 := by
  apply lucas_primality _ (2 : ZMod 80662281083)
  · rw [fastPower]; decide +kernel
  intro r hr hd
  rw [show 80662281083 - 1 = 2 * 3079 * 13098779 by decide] at hd
  rcases hr.dvd_mul.mp hd with h | h
  · rcases hr.dvd_mul.mp h with h | h
    · have := (Nat.dvd_prime Nat.prime_two).mp h
      rcases this with h1 | rfl
      · exact (hr.ne_one h1).elim
      · rw [fastPower]; decide +kernel
    · have := (Nat.dvd_prime (by norm_num1 : Nat.Prime 3079)).mp h
      rcases this with h1 | rfl
      · exact (hr.ne_one h1).elim
      · rw [fastPower]; decide +kernel
  · have := (Nat.dvd_prime (by norm_num1 : Nat.Prime 13098779)).mp h
    rcases this with h1 | rfl
    · exact (hr.ne_one h1).elim
    · rw [fastPower]; decide +kernel


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem countPrime37 : (pt 37 + q 37).Prime := by
  have h : pt 37 + q 37 = 22397 := by
    rw [partitionCount_eq_packed 38 37 37 (by decide) le_rfl,
      strictPartitionCount_eq_packed 38 37 37 (by decide) le_rfl]
    decide +kernel
  rw [h]
  norm_num1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem countPrime43 : (pt 43 + q 43).Prime := by
  have h : pt 43 + q 43 = 64871 := by
    rw [partitionCount_eq_packed 44 43 43 (by decide) le_rfl,
      strictPartitionCount_eq_packed 44 43 43 (by decide) le_rfl]
    decide +kernel
  rw [h]
  norm_num1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem countPrime53 : (pt 53 + q 53).Prime := by
  have h : pt 53 + q 53 = 335051 := by
    rw [partitionCount_eq_packed 54 53 53 (by decide) le_rfl,
      strictPartitionCount_eq_packed 54 53 53 (by decide) le_rfl]
    decide +kernel
  rw [h]
  norm_num1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem countPrime157 : (pt 157 + q 157).Prime := by
  have h : pt 157 + q 157 = 80662281083 := by
    rw [partitionCount_eq_packed 158 157 157 (by decide) le_rfl,
      strictPartitionCount_eq_packed 158 157 157 (by decide) le_rfl]
    decide +kernel
  rw [h]
  exact primeLarge

private def witnesses : List (ℕ × ℕ) :=
  [(19, 37), (51, 37), (33, 37), (96, 37), (80, 37), (29, 37), (29, 37), (51, 37),
   (27, 37), (102, 37), (62, 37), (31, 37), (45, 37), (29, 37), (64, 37), (52, 37),
   (25, 37), (31, 37), (35, 37), (38, 37), (64, 37), (65, 53), (39, 37), (56, 37),
   (19, 37), (62, 43), (64, 37), (120, 37), (39, 37), (31, 37), (68, 37), (29, 37),
   (17, 37), (70, 37), (45, 37), (44, 37), (80, 37), (70, 37), (96, 37), (56, 37),
   (11, 37), (29, 37), (23, 37), (38, 37), (17, 37), (29, 37), (39, 37), (32, 37),
   (62, 37), (34, 37), (25, 37), (22, 37), (11, 37), (35, 37), (74, 43), (35, 37),
   (76, 43), (29, 37), (33, 37), (32, 37), (7, 37), (34, 37), (9, 37), (22, 37),
   (17, 37), (45, 37), (13, 43), (14, 37), (92, 53), (29, 37), (5, 37), (18, 37),
   (17, 37), (8, 37), (56, 37), (10, 37), (52, 37), (12, 37), (21, 37), (32, 37),
   (19, 37), (29, 37), (120, 37), (26, 37), (1, 37), (2, 37), (58, 37), (32, 37),
   (7, 37), (34, 37), (9, 37), (16, 37), (25, 37), (36, 37), (70, 37), (14, 37),
   (7, 37), (35, 37), (5, 37), (18, 37), (33, 37), (8, 37), (15, 37), (10, 37),
   (13, 37), (12, 37), (52, 37), (18, 37), (84, 37), (19, 37), (44, 37), (24, 37),
   (21, 37), (33, 37), (17, 37), (54, 37), (50, 37), (26, 37), (56, 37), (28, 37),
   (11, 37), (25, 37), (64, 43), (35, 37), (44, 37), (31, 43), (72, 37), (36, 37),
   (38, 37), (32, 37), (50, 37), (22, 37), (15, 37), (16, 37), (72, 37), (25, 37),
   (17, 53), (17, 37), (84, 37), (39, 37), (44, 37), (24, 37), (52, 43), (33, 37),
   (54, 37), (39, 37), (50, 37), (30, 37), (15, 37), (16, 37), (34, 37), (45, 37),
   (32, 37), (20, 37), (34, 37), (31, 43), (40, 37), (19, 37), (7, 37), (35, 37),
   (9, 37), (55, 53), (56, 37), (30, 37), (48, 37), (14, 37), (21, 37), (18, 53),
   (5, 37), (18, 37), (13, 37), (8, 37), (72, 37), (10, 37), (11, 43), (12, 37),
   (7, 37), (13, 37), (9, 37), (28, 43), (56, 37), (13, 37), (50, 37), (14, 37),
   (3, 37), (4, 37), (62, 43), (6, 37), (58, 43), (13, 37), (26, 37), (27, 43),
   (28, 37), (33, 37), (26, 37), (19, 43), (28, 37), (11, 37), (40, 37), (11, 37),
   (13, 37), (4, 43), (26, 37), (25, 37), (28, 37), (17, 43), (42, 37), (12, 53),
   (21, 37), (25, 37), (22, 37), (33, 37), (32, 37), (26, 37), (32, 37), (19, 37),
   (34, 37), (33, 37), (42, 37), (14, 43), (40, 37), (11, 37), (40, 37), (27, 37),
   (58, 43), (38, 43), (66, 37), (17, 43), (44, 37), (42, 37), (48, 37), (15, 37),
   (16, 37), (19, 37), (5, 37), (39, 43), (20, 37), (8, 37), (44, 43), (10, 37),
   (24, 37), (7, 37), (60, 37), (9, 37), (66, 37), (4, 43), (30, 37), (6, 43),
   (14, 37), (13, 37), (54, 37), (22, 43), (18, 37), (39, 43), (32, 37), (13, 37),
   (34, 37), (21, 37), (50, 37), (45, 43), (3, 43), (17, 37), (26, 37), (5, 37),
   (28, 37), (5, 37), (8, 37), (23, 43), (8, 37), (19, 37), (10, 37), (11, 43),
   (12, 37), (21, 37), (66, 37), (22, 53), (32, 37), (27, 37), (26, 37), (15, 37),
   (16, 37), (22, 53), (50, 37), (25, 53), (20, 37), (17, 37), (48, 37), (3, 37),
   (4, 37), (18, 43), (6, 37), (14, 43), (48, 37), (5, 37), (16, 37), (1, 37),
   (2, 37), (7, 37), (10, 37), (9, 37), (12, 37), (274, 157), (24, 37), (13, 43),
   (14, 37), (4, 43), (44, 37), (6, 43), (18, 37), (14, 53), (22, 43), (21, 43),
   (50, 37), (7, 37), (30, 43), (9, 37), (48, 37), (13, 37), (16, 37), (5, 37),
   (14, 37), (33, 53), (8, 37), (13, 37), (10, 37), (5, 37), (12, 37), (21, 43),
   (8, 37), (13, 37), (10, 37), (21, 37), (12, 37), (29, 53), (28, 43), (5, 43),
   (26, 37), (21, 37), (28, 37), (17, 37), (36, 37), (13, 37), (26, 37), (6, 43),
   (28, 37), (23, 43), (36, 37), (19, 43), (38, 43), (21, 37), (13, 53), (17, 37),
   (36, 37), (5, 37), (26, 37), (27, 43), (8, 37), (11, 37), (10, 37), (11, 43),
   (12, 37), (21, 37), (40, 37), (3, 43), (36, 37), (28, 53), (26, 37), (27, 43),
   (22, 37), (29, 53), (42, 37), (3, 43), (4, 43), (6, 43), (40, 37), (9, 43),
   (36, 37), (15, 37), (16, 37), (24, 53), (14, 43), (13, 53), (20, 37), (17, 53),
   (18, 43), (30, 53), (24, 37), (380, 157), (21, 53), (13, 37), (36, 53), (11, 53),
   (30, 37), (26, 53), (60, 37), (19, 43), (28, 53), (5, 37), (32, 53), (9, 43),
   (8, 37), (4, 43), (10, 37), (15, 37), (12, 37), (29, 53), (60, 43), (17, 53),
   (20, 37), (15, 37), (16, 37), (7, 43), (24, 37), (9, 43), (20, 37), (273, 157),
   (121, 157), (25, 53), (24, 37), (456, 157), (143, 157), (17, 53), (18, 43), (15, 53),
   (30, 37), (13, 37), (60, 53), (39, 53), (20, 53), (35, 53), (54, 43), (13, 37),
   (5, 53), (21, 37), (58, 53), (7, 53), (32, 53), (5, 37), (26, 37), (9, 37),
   (8, 37), (29, 53), (10, 37), (11, 43), (12, 37), (27, 43), (28, 37), (3, 43),
   (18, 37), (3, 43), (4, 43), (21, 43), (6, 43), (5, 37), (36, 37), (13, 37),
   (8, 37), (13, 53), (10, 37), (5, 37), (12, 37), (19, 43), (8, 37), (21, 37),
   (10, 37), (11, 43), (12, 37), (10, 53), (26, 37), (27, 43), (28, 37), (29, 53),
   (42, 43)]

private def phi (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p-1)

private def valid (i : ℕ) : Bool :=
  let n := i + 128
  let (k, s) := witnesses.getD i (0, 0)
  decide (0 < k ∧ k < n ∧ 6*s = 6*phi k + phi (n-k) + 6 ∧
    (s = 37 ∨ s = 43 ∨ s = 53 ∨ s = 157))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem allValid : (List.range 473).all valid = true := by decide +kernel

theorem witnesses_work (n : ℕ) (lo : 127 < n) (hi : n ≤ 600) :
    ∃ k s : ℕ, 0 < k ∧ k < n ∧ 6*s = 6*Nat.totient k + Nat.totient (n-k) + 6 ∧
      s.Prime ∧ (pt s + q s).Prime := by
  let i := n - 128
  have hin : i ∈ List.range 473 := List.mem_range.mpr (by dsimp [i]; omega)
  have h := List.all_eq_true.mp allValid i hin
  have hn : i + 128 = n := by dsimp [i]; omega
  obtain ⟨k, s, he⟩ : ∃ k s, witnesses.getD i (0, 0) = (k, s) := by
    generalize witnesses.getD i (0, 0) = pair
    exact ⟨pair.1, pair.2, rfl⟩
  simp only [valid, he, hn, decide_eq_true_eq, phi, ← Nat.totient_eq_div_primeFactors_mul] at h
  obtain ⟨hk, hkn, heq, hs⟩ := h
  refine ⟨k, s, hk, hkn, heq, ?_⟩
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨by norm_num1, countPrime37⟩
  · exact ⟨by norm_num1, countPrime43⟩
  · exact ⟨by norm_num1, countPrime53⟩
  · exact ⟨by norm_num1, countPrime157⟩

end A236419Finite

theorem OMA.solution : OMA.R_oeis_a236419_R1.H1 :=
  A236419Finite.witnesses_work
