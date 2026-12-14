import OMAReductions.R_SnakeInBox_snake_upper_bound_R1

-- Step SnakeInBox.snake_upper_bound.R1.H1: hypothesis H2 of reduction SnakeInBox.snake_upper_bound.R1
-- Credit: @scipher888

namespace SnakeUpperBoundH1

open SnakeInBox SimpleGraph symmDiff

/-- An induced linear forest: every vertex has degree ≤ 2 and every nonempty subset has a vertex
of degree ≤ 1. -/
private structure IsLinearForest {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Prop where
  deg_le_two : ∀ v ∈ A, (A.filter (G.Adj v)).card ≤ 2
  has_leaf : ∀ T ⊆ A, T.Nonempty → ∃ v ∈ T, (T.filter (G.Adj v)).card ≤ 1

private lemma IsLinearForest.mono {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {A B : Finset V} (h : IsLinearForest G A) (hBA : B ⊆ A) :
    IsLinearForest G B where
  deg_le_two v hv :=
    le_trans (Finset.card_le_card (Finset.filter_subset_filter _ hBA)) (h.deg_le_two v (hBA hv))
  has_leaf T hTB hT := h.has_leaf T (hTB.trans hBA) hT

private lemma IsLinearForest.pullback {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : W → V) (hf : Function.Injective f) (hadj : ∀ x y, H.Adj x y ↔ G.Adj (f x) (f y))
    {A : Finset V} (hA : IsLinearForest G A) :
    IsLinearForest H (Finset.univ.filter fun w => f w ∈ A) := by
  set B := Finset.univ.filter fun w => f w ∈ A
  have himg : ∀ T ⊆ B, T.image f ⊆ A := by
    intro T hTB y hy
    rcases Finset.mem_image.mp hy with ⟨w, hw, rfl⟩
    exact (Finset.mem_filter.mp (hTB hw)).2
  have hcard : ∀ (T : Finset W) (w : W),
      (T.filter (H.Adj w)).card = ((T.image f).filter (G.Adj (f w))).card := by
    intro T w
    rw [← Finset.card_image_of_injective _ hf]
    congr 1
    ext y
    simp only [Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hxT, hwx⟩, rfl⟩
      exact ⟨⟨x, hxT, rfl⟩, (hadj w x).mp hwx⟩
    · rintro ⟨⟨x, hxT, rfl⟩, hwx⟩
      exact ⟨x, ⟨hxT, (hadj w x).mpr hwx⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · intro w hw
    rw [hcard B w]
    have hfw : f w ∈ A := (Finset.mem_filter.mp hw).2
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ (himg B Finset.Subset.rfl)))
      (hA.deg_le_two (f w) hfw)
  · intro T hTB hT
    obtain ⟨y, hy, hdeg⟩ := hA.has_leaf (T.image f) (himg T hTB) (hT.image f)
    rcases Finset.mem_image.mp hy with ⟨w, hwT, rfl⟩
    refine ⟨w, hwT, ?_⟩
    rw [hcard T w]
    exact hdeg

private lemma toSubgraph_adj_exists_idx {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {x y : V} (h : P.toSubgraph.Adj x y) :
    ∃ j < P.length, (P.getVert j = x ∧ P.getVert (j + 1) = y) ∨
      (P.getVert j = y ∧ P.getVert (j + 1) = x) := by
  obtain ⟨j, hsym, hj⟩ := P.toSubgraph_adj_iff.mp h
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hsym
  exact ⟨j, hj, hsym⟩

private lemma mem_support_iff_exists_getVert {V : Type*} {G : SimpleGraph V} {u v : V}
    (P : G.Walk u v) {x : V} : x ∈ P.support ↔ ∃ i ≤ P.length, P.getVert i = x := by
  induction P with
  | nil => simp [eq_comm]
  | @cons a b c hab rest ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, SimpleGraph.Walk.length_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := ih.mp hx
        exact ⟨i + 1, Nat.succ_le_succ hi, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | zero => exact Or.inl rfl
      | succ i => exact Or.inr (ih.mpr ⟨i, Nat.le_of_succ_le_succ hi, rfl⟩)

private lemma getVert_inj_of_nodup {V : Type*} {G : SimpleGraph V} {u v : V}
    {P : G.Walk u v} (hnd : P.support.Nodup) {i j : ℕ}
    (hi : i ≤ P.length) (hj : j ≤ P.length) (heq : P.getVert i = P.getVert j) : i = j := by
  have hi' : i < P.support.length := by rw [P.length_support]; omega
  have hj' : j < P.support.length := by rw [P.length_support]; omega
  have h1 : P.support[i]'hi' = P.support[j]'hj' := by
    rw [← P.getVert_eq_support_getElem hi, ← P.getVert_eq_support_getElem hj]
    exact heq
  exact (List.Nodup.getElem_inj_iff hnd).mp h1

private lemma isLinearForest_of_induced_path {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V} (P : G.Walk u v)
    (hPath : P.IsPath) (hInd : P.toSubgraph.IsInduced) :
    IsLinearForest G P.support.toFinset := by
  have hnd : P.support.Nodup := hPath.support_nodup
  have hadj_idx : ∀ {i i' : ℕ}, i ≤ P.length → i' ≤ P.length →
      G.Adj (P.getVert i) (P.getVert i') → i' = i + 1 ∨ i = i' + 1 := by
    intro i i' hi hi' hadj
    have hmem1 : P.getVert i ∈ P.toSubgraph.verts := by
      rw [SimpleGraph.Walk.mem_verts_toSubgraph]
      exact (mem_support_iff_exists_getVert P).mpr ⟨i, hi, rfl⟩
    have hmem2 : P.getVert i' ∈ P.toSubgraph.verts := by
      rw [SimpleGraph.Walk.mem_verts_toSubgraph]
      exact (mem_support_iff_exists_getVert P).mpr ⟨i', hi', rfl⟩
    obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := toSubgraph_adj_exists_idx P (hInd hmem1 hmem2 hadj)
    · have e1 := getVert_inj_of_nodup hnd (le_of_lt hj) hi h1
      have e2 := getVert_inj_of_nodup hnd hj hi' h2
      omega
    · have e1 := getVert_inj_of_nodup hnd (le_of_lt hj) hi' h1
      have e2 := getVert_inj_of_nodup hnd hj hi h2
      omega
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := (mem_support_iff_exists_getVert P).mp (List.mem_toFinset.mp hx)
    have hsub : P.support.toFinset.filter (G.Adj (P.getVert i)) ⊆
        {P.getVert (i - 1), P.getVert (i + 1)} := by
      intro y hy
      simp only [Finset.mem_filter, List.mem_toFinset] at hy
      obtain ⟨i', hi', rfl⟩ := (mem_support_iff_exists_getVert P).mp hy.1
      rcases hadj_idx hi hi' hy.2 with rfl | h
      · simp
      · have : i' = i - 1 := by omega
        subst this; simp
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  · intro T hTA hT
    let I := (Finset.range (P.length + 1)).filter fun i => P.getVert i ∈ T
    have hI : I.Nonempty := by
      obtain ⟨x, hxT⟩ := hT
      obtain ⟨i, hi, rfl⟩ := (mem_support_iff_exists_getVert P).mp (List.mem_toFinset.mp (hTA hxT))
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hxT⟩⟩
    let i0 := I.min' hI
    have hi0_mem : i0 ∈ I := Finset.min'_mem I hI
    have hi0_le : i0 ≤ P.length := by
      have := (Finset.mem_filter.mp hi0_mem).1
      rw [Finset.mem_range] at this; omega
    have hi0_T : P.getVert i0 ∈ T := (Finset.mem_filter.mp hi0_mem).2
    refine ⟨P.getVert i0, hi0_T, ?_⟩
    have hsub : T.filter (G.Adj (P.getVert i0)) ⊆ {P.getVert (i0 + 1)} := by
      intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨i', hi', rfl⟩ := (mem_support_iff_exists_getVert P).mp (List.mem_toFinset.mp (hTA hy.1))
      have hi'_I : i' ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hy.1⟩
      have hle : i0 ≤ i' := Finset.min'_le I i' hi'_I
      rcases hadj_idx hi0_le hi' hy.2 with rfl | h
      · simp
      · omega
    exact le_trans (Finset.card_le_card hsub) (by simp)

/- ### Finite kernel verification on `Q_3` and `Q_4` -/

private def hasBit (m u : ℕ) : Bool := (m / 2 ^ u) % 2 == 1

private def nbrs3 : ℕ → List ℕ
  | 0 => [1, 2, 4] | 1 => [0, 3, 5] | 2 => [0, 3, 6] | 3 => [1, 2, 7]
  | 4 => [0, 5, 6] | 5 => [1, 4, 7] | 6 => [2, 4, 7] | 7 => [3, 5, 6]
  | _ => []

private def nbrs4 : ℕ → List ℕ
  | 0 => [1, 2, 4, 8]    | 1 => [0, 3, 5, 9]    | 2 => [0, 3, 6, 10]   | 3 => [1, 2, 7, 11]
  | 4 => [0, 5, 6, 12]   | 5 => [1, 4, 7, 13]   | 6 => [2, 4, 7, 14]   | 7 => [3, 5, 6, 15]
  | 8 => [9, 10, 12, 0]  | 9 => [8, 11, 13, 1]  | 10 => [8, 11, 14, 2] | 11 => [9, 10, 15, 3]
  | 12 => [8, 13, 14, 4] | 13 => [9, 12, 15, 5] | 14 => [10, 12, 15, 6]| 15 => [11, 13, 14, 7]
  | _ => []

private def deg3 (m u : ℕ) : ℕ := (nbrs3 u).countP (hasBit m)

private def degLeTwo3 (m : ℕ) : Bool :=
  (List.range 8).all fun u => !hasBit m u || deg3 m u ≤ 2

private def peel3Step (m : ℕ) : ℕ :=
  (List.range 8).foldl (fun acc u => if hasBit m u && 2 ≤ deg3 m u then acc + 2 ^ u else acc) 0

private def peel3 (m : ℕ) : ℕ := Nat.iterate peel3Step 8 m

private def pop8 (m : ℕ) : ℕ := (List.range 8).countP (hasBit m)

private def hasBit4 (m0 m1 u : ℕ) : Bool :=
  if u < 8 then hasBit m0 u else hasBit m1 (u - 8)

private def deg4 (m0 m1 u : ℕ) : ℕ := (nbrs4 u).countP (hasBit4 m0 m1)

private def degLeTwo4 (m0 m1 : ℕ) : Bool :=
  (List.range 16).all fun u => !hasBit4 m0 m1 u || deg4 m0 m1 u ≤ 2

private def peel4Step (p : ℕ × ℕ) : ℕ × ℕ :=
  ((List.range 8).foldl
      (fun acc u => if hasBit p.1 u && 2 ≤ deg4 p.1 p.2 u then acc + 2 ^ u else acc) 0,
   (List.range 8).foldl
      (fun acc u => if hasBit p.2 u && 2 ≤ deg4 p.1 p.2 (u + 8) then acc + 2 ^ u else acc) 0)

private def peel4Zero (m0 m1 : ℕ) : Bool :=
  Nat.iterate peel4Step 16 (m0, m1) == (0, 0)

private lemma q3_check :
    (List.range 256).all (fun m => !(degLeTwo3 m && (peel3 m == 0)) || pop8 m ≤ 5) = true := by
  decide +kernel

private lemma q4_check :
    ((List.range 256).filter (fun m0 => degLeTwo3 m0 && (peel3 m0 == 0) && (pop8 m0 == 5))).all
      (fun m0 =>
        ((List.range 256).filter (fun m1 => degLeTwo3 m1 && (peel3 m1 == 0) && (4 ≤ pop8 m1))).all
          (fun m1 => !(degLeTwo4 m0 m1 && peel4Zero m0 m1))) = true := by
  decide +kernel

private def decode3 (u : Fin 8) : Finset (Fin 3) :=
  Finset.univ.filter fun i : Fin 3 => (u.val / 2 ^ i.val) % 2 = 1

private def decode4 (u : Fin 16) : Finset (Fin 4) :=
  Finset.univ.filter fun i : Fin 4 => (u.val / 2 ^ i.val) % 2 = 1

private def G3 : SimpleGraph (Fin 8) where
  Adj u v := v.val ∈ nbrs3 u.val
  symm := ⟨fun u v h => by revert u v h; decide +kernel⟩
  loopless := ⟨fun u h => by revert u h; decide +kernel⟩

private def G4 : SimpleGraph (Fin 16) where
  Adj u v := v.val ∈ nbrs4 u.val
  symm := ⟨fun u v h => by revert u v h; decide +kernel⟩
  loopless := ⟨fun u h => by revert u h; decide +kernel⟩

private instance : DecidableRel G3.Adj := fun u v => inferInstanceAs (Decidable (v.val ∈ nbrs3 u.val))
private instance : DecidableRel G4.Adj := fun u v => inferInstanceAs (Decidable (v.val ∈ nbrs4 u.val))
private instance (n : ℕ) : DecidableRel (Hypercube n).Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ ((a ∆ b).card = 1 ∨ (b ∆ a).card = 1)))

private lemma decode3_bijective : Function.Bijective decode3 := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · intro s
    have : ∀ s : Finset (Fin 3), ∃ u : Fin 8, decode3 u = s := by decide +kernel
    exact this s

private lemma decode4_bijective : Function.Bijective decode4 := by
  refine ⟨?_, ?_⟩
  · decide +kernel
  · intro s
    have : ∀ s : Finset (Fin 4), ∃ u : Fin 16, decode4 u = s := by decide +kernel
    exact this s

private lemma decode3_adj (u v : Fin 8) :
    G3.Adj u v ↔ (Hypercube 3).Adj (decode3 u) (decode3 v) := by
  revert u v; decide +kernel

private lemma decode4_adj (u v : Fin 16) :
    G4.Adj u v ↔ (Hypercube 4).Adj (decode4 u) (decode4 v) := by
  revert u v; decide +kernel

private def maskToSet3 (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter fun u : Fin 8 => hasBit m u.val = true

private def setToMask3 (A : Finset (Fin 8)) : ℕ :=
  (List.range 8).foldl (fun acc u => if h : u < 8 then if ⟨u, h⟩ ∈ A then acc + 2 ^ u else acc else acc) 0

private lemma foldl_pow2_lt (f : ℕ → Bool) :
    (List.range 8).foldl (fun acc u => if f u then acc + 2 ^ u else acc) 0 < 256 := by
  have h : ∀ l : List ℕ, ∀ init : ℕ,
      l.foldl (fun acc u => if f u then acc + 2 ^ u else acc) init ≤
        init + (l.map (2 ^ ·)).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hfa : f a = true
      · simp only [hfa, ↓reduceIte]
        have h1 := ih (init + 2 ^ a)
        omega
      · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
        exact le_trans (ih init) (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  have h2 := h (List.range 8) 0
  have hsum : ((List.range 8).map (2 ^ ·)).sum = 255 := by decide +kernel
  omega

private lemma setToMask3_lt (A : Finset (Fin 8)) : setToMask3 A < 256 := by
  have hf : setToMask3 A =
      (List.range 8).foldl (fun acc k => if (if h : k < 8 then decide (⟨k, h⟩ ∈ A) else false) then acc + 2 ^ k else acc) 0 := by
    simp only [setToMask3]
    congr 1; funext acc k
    split_ifs <;> simp_all
  rw [hf]
  exact foldl_pow2_lt _

private lemma hasBit_foldl_pow2 (p : ℕ → Bool) (u : ℕ) (hu : u < 8) :
    hasBit ((List.range 8).foldl (fun acc k => if p k then acc + 2 ^ k else acc) 0) u = p u := by
  -- Check by case analysis on u : Fin 8 and evaluating the 8-step fold
  have hstep : ∀ (k : ℕ) (acc : ℕ), acc < 2 ^ k →
      (∀ j < k, hasBit (if p k then acc + 2 ^ k else acc) j = hasBit acc j) ∧
      hasBit (if p k then acc + 2 ^ k else acc) k = p k ∧
      (if p k then acc + 2 ^ k else acc) < 2 ^ (k + 1) := by
    intro k acc hacc
    by_cases hpk : p k = true
    · simp only [hpk, ↓reduceIte]
      refine ⟨?_, ?_, ?_⟩
      · intro j hj
        simp only [hasBit]
        have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hj)]
        have h2 : 2 ∣ 2 ^ (k - j) := dvd_pow_self 2 (by omega)
        obtain ⟨t, ht⟩ := h2
        rw [hpow, ht, show acc + 2 ^ j * (2 * t) = acc + (2 * t) * 2 ^ j by ring,
            Nat.add_mul_div_right _ _ (by positivity), Nat.add_mul_mod_self_left]
      · simp only [hasBit]
        rw [Nat.add_div_right acc (by positivity), Nat.div_eq_of_lt hacc]
        simp
      · rw [pow_succ]; omega
    · simp only [hpk, Bool.false_eq_true, ↓reduceIte]
      refine ⟨fun _ _ => trivial, ?_, ?_⟩
      · simp only [hasBit, Nat.div_eq_of_lt hacc]
        cases h : p k <;> simp_all
      · rw [pow_succ]; omega
  -- Apply iteratively for k = 0..7
  have hgen : ∀ n : ℕ, n ≤ 8 →
      let v := (List.range n).foldl (fun acc k => if p k then acc + 2 ^ k else acc) 0
      v < 2 ^ n ∧ ∀ j < n, hasBit v j = p j := by
    intro n hn
    induction n with
    | zero => exact ⟨by norm_num, fun j hj => by omega⟩
    | succ n ih =>
      obtain ⟨hlt, hbits⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨hlow, hcur, hlt'⟩ := hstep n _ hlt
      refine ⟨hlt', fun j hj => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hjn | rfl
      · rw [hlow j hjn, hbits j hjn]
      · exact hcur
  exact (hgen 8 le_rfl).2 u hu

private lemma maskToSet3_setToMask3 (A : Finset (Fin 8)) :
    maskToSet3 (setToMask3 A) = A := by
  ext u
  simp only [maskToSet3, Finset.mem_filter, Finset.mem_univ, true_and]
  have hf : setToMask3 A =
      (List.range 8).foldl (fun acc k => if (if h : k < 8 then decide (⟨k, h⟩ ∈ A) else false) then acc + 2 ^ k else acc) 0 := by
    simp only [setToMask3]
    congr 1; funext acc k
    split_ifs <;> simp_all
  rw [hf, hasBit_foldl_pow2 _ u.val u.isLt]
  simp [u.isLt]

private lemma card_maskToSet3 (m : ℕ) : (maskToSet3 m).card = pop8 m := by
  simp only [maskToSet3, pop8]
  have : ∀ n : ℕ, ∀ (f : ℕ → Bool),
      ((Finset.univ.filter fun u : Fin n => f u.val = true).card) = (List.range n).countP f := by
    intro n f
    rw [List.countP_eq_length_filter]
    have h1 : (Finset.univ.filter fun u : Fin n => f u.val = true).card =
        ((Finset.range n).filter fun k => f k = true).card := by
      refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hu ⊢
        exact ⟨u.isLt, hu⟩
      · intro u₁ _ u₂ _ h; exact Fin.ext h
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        exact ⟨⟨k, hk.1⟩, by simp [hk.2], rfl⟩
    rw [h1, ← List.toFinset_range, ← List.toFinset_filter,
        List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  exact this 8 (hasBit m)

private lemma deg3_eq_card (m : ℕ) (u : Fin 8) :
    deg3 m u.val = ((maskToSet3 m).filter (G3.Adj u)).card := by
  simp only [deg3]
  have hnd : (nbrs3 u.val).Nodup := by revert u; decide +kernel
  have hlt : ∀ k ∈ nbrs3 u.val, k < 8 := by revert u; decide +kernel
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun k hk => ⟨k, hlt k (List.mem_of_mem_filter (List.mem_toFinset.mp hk))⟩) ?_ ?_ ?_
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter] at hk
    rw [Finset.mem_filter]
    exact ⟨by simp [maskToSet3, hk.2], hk.1⟩
  · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
  · intro v hv
    rw [Finset.mem_filter] at hv
    have hv1 : hasBit m v.val = true := by simpa [maskToSet3] using hv.1
    have hv2 : v.val ∈ nbrs3 u.val := hv.2
    exact ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hv2, hv1⟩), rfl⟩

private lemma maskToSet3_peel3Step (m : ℕ) :
    maskToSet3 (peel3Step m) =
      (maskToSet3 m).filter fun u => 2 ≤ ((maskToSet3 m).filter (G3.Adj u)).card := by
  ext u
  rw [Finset.mem_filter]
  have hmem3 (x : ℕ) (v : Fin 8) : v ∈ maskToSet3 x ↔ hasBit x v.val = true := by
    simp [maskToSet3]
  rw [hmem3, hmem3]
  simp only [peel3Step]
  rw [hasBit_foldl_pow2 (fun k => hasBit m k && decide (2 ≤ deg3 m k)) u.val u.isLt]
  simp only [Bool.and_eq_true, decide_eq_true_eq, deg3_eq_card]

private lemma peel3Step_eq_zero_of_empty {m : ℕ} (hm : maskToSet3 m = ∅) :
    peel3Step m = 0 := by
  have h0 : ∀ k < 8, hasBit m k = false := by
    intro k hk
    by_contra h
    have ht : hasBit m k = true := by cases hc : hasBit m k <;> simp_all
    have : (⟨k, hk⟩ : Fin 8) ∈ maskToSet3 m := by simp [maskToSet3, ht]
    rw [hm] at this; simp at this
  have : ∀ l : List ℕ, (∀ k ∈ l, k < 8) →
      l.foldl (fun acc u => if hasBit m u && 2 ≤ deg3 m u then acc + 2 ^ u else acc) 0 = 0 := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.foldl_cons, h0 a (hl a List.mem_cons_self), Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ih (fun k hk => hl k (List.mem_cons_of_mem a hk))
  exact this (List.range 8) (fun k hk => List.mem_range.mp hk)

private lemma peel3_eq_zero_of_lf {A : Finset (Fin 8)} (hA : IsLinearForest G3 A) :
    peel3 (setToMask3 A) = 0 := by
  set m := setToMask3 A
  have hsub : ∀ k, maskToSet3 (Nat.iterate peel3Step k m) ⊆ A := by
    intro k
    induction k with
    | zero => simp [m, maskToSet3_setToMask3]
    | succ k ih =>
      rw [Function.iterate_succ_apply', maskToSet3_peel3Step]
      exact (Finset.filter_subset _ _).trans ih
  have hcard : ∀ k, (maskToSet3 (Nat.iterate peel3Step k m)).card ≤ A.card - k := by
    intro k
    induction k with
    | zero => simp [m, maskToSet3_setToMask3]
    | succ k ih =>
      rw [Function.iterate_succ_apply', maskToSet3_peel3Step]
      set T := maskToSet3 (Nat.iterate peel3Step k m)
      by_cases hT : T.Nonempty
      · obtain ⟨v, hvT, hdeg⟩ := hA.has_leaf T (hsub k) hT
        have hlt : (T.filter fun u => 2 ≤ (T.filter (G3.Adj u)).card).card < T.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hv' : v ∈ T.filter fun u => 2 ≤ (T.filter (G3.Adj u)).card := by rw [heq]; exact hvT
          simp only [Finset.mem_filter] at hv'
          omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        simp [hT]
  have h7 : maskToSet3 (Nat.iterate peel3Step 7 m) = ∅ ∨
      (maskToSet3 (Nat.iterate peel3Step 7 m)).card ≤ 1 := by
    have hc := hcard 7
    have hA8 : A.card ≤ 8 := le_trans (Finset.card_le_univ A) (by decide)
    omega
  have h8 : maskToSet3 (Nat.iterate peel3Step 8 m) = ∅ := by
    have hc := hcard 8
    have hA8 : A.card ≤ 8 := le_trans (Finset.card_le_univ A) (by decide)
    exact Finset.card_eq_zero.mp (by omega)
  -- Peel one step from empty gives 0; actually wait: if iterate 8 is empty, could iterate 8 be nonzero?
  -- No! Every peel3Step produces a value < 256 determined by its lower 8 bits!
  have hlt8 : ∀ k, 1 ≤ k → Nat.iterate peel3Step k m < 256 := by
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply']
      exact foldl_pow2_lt (fun u => hasBit (Nat.iterate peel3Step k m) u && decide (2 ≤ deg3 (Nat.iterate peel3Step k m) u))
  have hzero : ∀ x < 256, maskToSet3 x = ∅ → x = 0 := by
    intro x hx hemp
    have hbit : ∀ i : Fin 8, (x / 2 ^ i.val) % 2 = 0 := by
      intro i
      by_contra h
      have h1 : (x / 2 ^ i.val) % 2 = 1 := by
        have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i.val); omega
      have : i ∈ maskToSet3 x := by simp [maskToSet3, hasBit, h1]
      rw [hemp] at this; simp at this
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
    have h4 := hbit 4; have h5 := hbit 5; have h6 := hbit 6; have h7 := hbit 7
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  exact hzero _ (hlt8 8 (by omega)) h8

private lemma degLeTwo3_of_lf {A : Finset (Fin 8)} (hA : IsLinearForest G3 A) :
    degLeTwo3 (setToMask3 A) = true := by
  simp only [degLeTwo3, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq]
  intro u hu
  by_cases hb : hasBit (setToMask3 A) u = true
  · right
    have huA : (⟨u, hu⟩ : Fin 8) ∈ A := by
      rw [← maskToSet3_setToMask3 A]
      simp [maskToSet3, hb]
    have hdeg := deg3_eq_card (setToMask3 A) ⟨u, hu⟩
    rw [maskToSet3_setToMask3] at hdeg
    rw [hdeg]
    exact hA.deg_le_two ⟨u, hu⟩ huA
  · left; cases hc : hasBit (setToMask3 A) u <;> simp_all

private lemma card_le_five_of_lf_G3 {A : Finset (Fin 8)} (hA : IsLinearForest G3 A) :
    A.card ≤ 5 := by
  have hm := setToMask3_lt A
  have hd := degLeTwo3_of_lf hA
  have hp := peel3_eq_zero_of_lf hA
  have hchk := List.all_eq_true.mp q3_check (setToMask3 A) (List.mem_range.mpr hm)
  simp only [hd, hp, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or,
    decide_eq_true_eq] at hchk
  rw [← maskToSet3_setToMask3 A, card_maskToSet3]
  exact hchk

/- ### Extending to `G4` -/

private def maskToSet4 (m0 m1 : ℕ) : Finset (Fin 16) :=
  Finset.univ.filter fun u : Fin 16 => hasBit4 m0 m1 u.val = true

private lemma deg4_eq_card (m0 m1 : ℕ) (u : Fin 16) :
    deg4 m0 m1 u.val = ((maskToSet4 m0 m1).filter (G4.Adj u)).card := by
  simp only [deg4]
  have hnd : (nbrs4 u.val).Nodup := by revert u; decide +kernel
  have hlt : ∀ k ∈ nbrs4 u.val, k < 16 := by revert u; decide +kernel
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _)]
  refine Finset.card_bij (fun k hk => ⟨k, hlt k (List.mem_of_mem_filter (List.mem_toFinset.mp hk))⟩) ?_ ?_ ?_
  · intro k hk
    simp only [List.mem_toFinset, List.mem_filter] at hk
    rw [Finset.mem_filter]
    exact ⟨by simp [maskToSet4, hk.2], hk.1⟩
  · intro k₁ _ k₂ _ h; exact congrArg Fin.val h
  · intro v hv
    rw [Finset.mem_filter] at hv
    have hv1 : hasBit4 m0 m1 v.val = true := by simpa [maskToSet4] using hv.1
    have hv2 : v.val ∈ nbrs4 u.val := hv.2
    exact ⟨v.val, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hv2, hv1⟩), rfl⟩

private lemma maskToSet4_peel4Step (p : ℕ × ℕ) :
    maskToSet4 (peel4Step p).1 (peel4Step p).2 =
      (maskToSet4 p.1 p.2).filter fun u => 2 ≤ ((maskToSet4 p.1 p.2).filter (G4.Adj u)).card := by
  ext u
  rw [Finset.mem_filter]
  have hmem4 (a b : ℕ) (v : Fin 16) : v ∈ maskToSet4 a b ↔ hasBit4 a b v.val = true := by
    simp [maskToSet4]
  rw [hmem4, hmem4]
  simp only [peel4Step]
  by_cases hu : u.val < 8
  · simp only [hasBit4, hu, ↓reduceIte]
    rw [hasBit_foldl_pow2 (fun k => hasBit p.1 k && decide (2 ≤ deg4 p.1 p.2 k)) u.val hu]
    simp only [Bool.and_eq_true, decide_eq_true_eq, deg4_eq_card]
  · simp only [hasBit4, hu, ↓reduceIte]
    have hu' : u.val - 8 < 8 := by omega
    rw [hasBit_foldl_pow2 (fun k => hasBit p.2 k && decide (2 ≤ deg4 p.1 p.2 (k + 8))) (u.val - 8) hu']
    have hadd : u.val - 8 + 8 = u.val := by omega
    rw [hadd]
    simp only [Bool.and_eq_true, decide_eq_true_eq, deg4_eq_card]

private lemma peel4Zero_of_lf {B : Finset (Fin 16)} {m0 m1 : ℕ}
    (hB : IsLinearForest G4 B) (hmaskB : maskToSet4 m0 m1 = B) :
    peel4Zero m0 m1 = true := by
  simp only [peel4Zero, beq_iff_eq]
  have hsub : ∀ k, maskToSet4 (Nat.iterate peel4Step k (m0, m1)).1
      (Nat.iterate peel4Step k (m0, m1)).2 ⊆ B := by
    intro k
    induction k with
    | zero => simp [hmaskB]
    | succ k ih =>
      rw [Function.iterate_succ_apply', maskToSet4_peel4Step]
      exact (Finset.filter_subset _ _).trans ih
  have hcard : ∀ k, (maskToSet4 (Nat.iterate peel4Step k (m0, m1)).1
      (Nat.iterate peel4Step k (m0, m1)).2).card ≤ B.card - k := by
    intro k
    induction k with
    | zero => simp [hmaskB]
    | succ k ih =>
      rw [Function.iterate_succ_apply', maskToSet4_peel4Step]
      set T := maskToSet4 (Nat.iterate peel4Step k (m0, m1)).1 (Nat.iterate peel4Step k (m0, m1)).2
      by_cases hT : T.Nonempty
      · obtain ⟨v, hvT, hdeg⟩ := hB.has_leaf T (hsub k) hT
        have hlt : (T.filter fun u => 2 ≤ (T.filter (G4.Adj u)).card).card < T.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.filter_subset _ _, ?_⟩
          intro heq
          have hv' : v ∈ T.filter fun u => 2 ≤ (T.filter (G4.Adj u)).card := by rw [heq]; exact hvT
          simp only [Finset.mem_filter] at hv'
          omega
        omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        simp [hT]
  set res := Nat.iterate peel4Step 16 (m0, m1) with hres_def
  have h16 : maskToSet4 res.1 res.2 = ∅ := by
    have hc := hcard 16
    rw [← hres_def] at hc
    have hB16 : B.card ≤ 16 := le_trans (Finset.card_le_univ B) (by decide)
    exact Finset.card_eq_zero.mp (by omega)
  have hlt16 : res.1 < 256 ∧ res.2 < 256 := by
    have hstep16 : res = peel4Step (Nat.iterate peel4Step 15 (m0, m1)) := by
      rw [hres_def, show (16 : ℕ) = 15 + 1 from rfl, Function.iterate_succ_apply']
    rw [hstep16]
    simp only [peel4Step]
    exact ⟨foldl_pow2_lt _, foldl_pow2_lt _⟩
  have hzero8 : ∀ x < 256, (∀ i : Fin 8, hasBit x i.val = false) → x = 0 := by
    intro x hx hb
    have hbit : ∀ i : Fin 8, (x / 2 ^ i.val) % 2 = 0 := by
      intro i
      have hi := hb i
      simp only [hasBit, beq_eq_false_iff_ne] at hi
      have := Nat.mod_two_eq_zero_or_one (x / 2 ^ i.val); omega
    have h0 := hbit 0; have h1 := hbit 1; have h2 := hbit 2; have h3 := hbit 3
    have h4 := hbit 4; have h5 := hbit 5; have h6 := hbit 6; have h7 := hbit 7
    norm_num at h0 h1 h2 h3 h4 h5 h6 h7
    omega
  apply Prod.ext
  · refine hzero8 res.1 hlt16.1 fun i => ?_
    by_contra h
    have ht : hasBit res.1 i.val = true := by cases hc : hasBit res.1 i.val <;> simp_all
    have hmem : (⟨i.val, by omega⟩ : Fin 16) ∈ maskToSet4 res.1 res.2 := by
      simp [maskToSet4, hasBit4, i.isLt, ht]
    rw [h16] at hmem; simp at hmem
  · refine hzero8 res.2 hlt16.2 fun i => ?_
    by_contra h
    have ht : hasBit res.2 i.val = true := by cases hc : hasBit res.2 i.val <;> simp_all
    have hmem : (⟨i.val + 8, by omega⟩ : Fin 16) ∈ maskToSet4 res.1 res.2 := by
      simp [maskToSet4, hasBit4, show ¬(i.val + 8 < 8) by omega, ht]
    rw [h16] at hmem; simp at hmem

private def swap4 (u : Fin 16) : Fin 16 := ⟨(u.val + 8) % 16, Nat.mod_lt _ (by omega)⟩

private lemma swap4_inj : Function.Injective swap4 := by decide +kernel

private lemma swap4_adj : ∀ x y : Fin 16, G4.Adj x y ↔ G4.Adj (swap4 x) (swap4 y) := by
  decide +kernel

private lemma card_le_eight_of_lf_G4 {A : Finset (Fin 16)} (hA : IsLinearForest G4 A) :
    A.card ≤ 8 := by
  let f0 : Fin 8 → Fin 16 := fun u => ⟨u.val, by omega⟩
  let f1 : Fin 8 → Fin 16 := fun u => ⟨u.val + 8, by omega⟩
  have hf0_inj : Function.Injective f0 := fun a b h => Fin.ext (Fin.mk.inj h)
  have hf1_inj : Function.Injective f1 := fun a b h => Fin.ext (by have := Fin.mk.inj h; omega)
  have hf0_adj : ∀ x y : Fin 8, G3.Adj x y ↔ G4.Adj (f0 x) (f0 y) := by decide +kernel
  have hf1_adj : ∀ x y : Fin 8, G3.Adj x y ↔ G4.Adj (f1 x) (f1 y) := by decide +kernel
  set A0 := Finset.univ.filter fun w : Fin 8 => f0 w ∈ A
  set A1 := Finset.univ.filter fun w : Fin 8 => f1 w ∈ A
  have hA0 : IsLinearForest G3 A0 := hA.pullback f0 hf0_inj hf0_adj
  have hA1 : IsLinearForest G3 A1 := hA.pullback f1 hf1_inj hf1_adj
  have hcard_sum : A.card = A0.card + A1.card := by
    have hsplit : A = A0.image f0 ∪ A1.image f1 := by
      ext u
      simp only [Finset.mem_union, Finset.mem_image, A0, A1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hu
        by_cases h : u.val < 8
        · exact Or.inl ⟨⟨u.val, h⟩, hu, Fin.ext rfl⟩
        · have heq : f1 ⟨u.val - 8, by omega⟩ = u := Fin.ext (by dsimp [f1]; omega)
          exact Or.inr ⟨⟨u.val - 8, by omega⟩, heq.symm ▸ hu, heq⟩
      · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) <;> exact hw
    have hdisj : Disjoint (A0.image f0) (A1.image f1) := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      rcases Finset.mem_image.mp h1 with ⟨w1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨w2, _, h⟩
      have := Fin.mk.inj h; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ hf0_inj, Finset.card_image_of_injective _ hf1_inj]
  have hc0 : A0.card ≤ 5 := card_le_five_of_lf_G3 hA0
  have hc1 : A1.card ≤ 5 := card_le_five_of_lf_G3 hA1
  have hno54 : ∀ {B : Finset (Fin 16)}, IsLinearForest G4 B →
      let B0 := Finset.univ.filter fun w : Fin 8 => f0 w ∈ B
      let B1 := Finset.univ.filter fun w : Fin 8 => f1 w ∈ B
      B0.card = 5 → 4 ≤ B1.card → False := by
    intro B hB B0 B1 hB0_5 hB1_4
    have hB0_lf : IsLinearForest G3 B0 := hB.pullback f0 hf0_inj hf0_adj
    have hB1_lf : IsLinearForest G3 B1 := hB.pullback f1 hf1_inj hf1_adj
    set m0 := setToMask3 B0
    set m1 := setToMask3 B1
    have hmaskB : maskToSet4 m0 m1 = B := by
      ext u
      simp only [maskToSet4, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : u.val < 8
      · simp only [hasBit4, h, ↓reduceIte]
        have : (⟨u.val, h⟩ : Fin 8) ∈ maskToSet3 m0 ↔ (⟨u.val, h⟩ : Fin 8) ∈ B0 := by
          rw [maskToSet3_setToMask3]
        simp only [maskToSet3, B0, Finset.mem_filter, Finset.mem_univ, true_and, f0] at this
        exact this
      · simp only [hasBit4, h, ↓reduceIte]
        have h' : u.val - 8 < 8 := by omega
        have : (⟨u.val - 8, h'⟩ : Fin 8) ∈ maskToSet3 m1 ↔ (⟨u.val - 8, h'⟩ : Fin 8) ∈ B1 := by
          rw [maskToSet3_setToMask3]
        simp only [maskToSet3, B1, Finset.mem_filter, Finset.mem_univ, true_and, f1] at this
        have heq : (⟨u.val - 8 + 8, by omega⟩ : Fin 16) = u := Fin.ext (by dsimp; omega)
        rwa [heq] at this
    have hdeg4 : degLeTwo4 m0 m1 = true := by
      simp only [degLeTwo4, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        decide_eq_true_eq]
      intro u hu
      by_cases hb : hasBit4 m0 m1 u = true
      · right
        have huB : (⟨u, hu⟩ : Fin 16) ∈ B := by rw [← hmaskB]; simp [maskToSet4, hb]
        have hdeg := deg4_eq_card m0 m1 ⟨u, hu⟩
        rw [hmaskB] at hdeg
        rw [hdeg]
        exact hB.deg_le_two ⟨u, hu⟩ huB
      · left; cases hc : hasBit4 m0 m1 u <;> simp_all
    have hpeel4 : peel4Zero m0 m1 = true := peel4Zero_of_lf hB hmaskB
    have hm0_mem : m0 ∈ (List.range 256).filter
        (fun m => degLeTwo3 m && (peel3 m == 0) && (pop8 m == 5)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (setToMask3_lt B0), ?_⟩
      rw [show degLeTwo3 m0 = true from degLeTwo3_of_lf hB0_lf,
          show peel3 m0 = 0 from peel3_eq_zero_of_lf hB0_lf]
      simp only [beq_self_eq_true, Bool.and_self, Bool.true_and, beq_iff_eq]
      rw [← card_maskToSet3, show maskToSet3 m0 = B0 from maskToSet3_setToMask3 B0, hB0_5]
    have hm1_mem : m1 ∈ (List.range 256).filter
        (fun m => degLeTwo3 m && (peel3 m == 0) && (4 ≤ pop8 m)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_range.mpr (setToMask3_lt B1), ?_⟩
      rw [show degLeTwo3 m1 = true from degLeTwo3_of_lf hB1_lf,
          show peel3 m1 = 0 from peel3_eq_zero_of_lf hB1_lf]
      simp only [beq_self_eq_true, Bool.and_self, Bool.true_and, decide_eq_true_eq]
      rw [← card_maskToSet3, show maskToSet3 m1 = B1 from maskToSet3_setToMask3 B1]
      exact hB1_4
    have hchk := List.all_eq_true.mp (List.all_eq_true.mp q4_check m0 hm0_mem) m1 hm1_mem
    simp [hdeg4, hpeel4] at hchk
  by_contra hgt
  push Not at hgt
  by_cases h5 : A0.card = 5
  · exact hno54 hA h5 (show 4 ≤ A1.card by omega)
  · have h15 : A1.card = 5 := by omega
    have h04 : 4 ≤ A0.card := by omega
    let B := Finset.univ.filter fun w : Fin 16 => swap4 w ∈ A
    have hB_lf : IsLinearForest G4 B := hA.pullback swap4 swap4_inj swap4_adj
    have hB0_eq : (Finset.univ.filter fun w : Fin 8 => f0 w ∈ B) = A1 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, A1]
      have : swap4 (f0 w) = f1 w := Fin.ext (by simp [swap4, f0, f1, Nat.mod_eq_of_lt (by omega : w.val + 8 < 16)])
      rw [this]
    have hB1_eq : (Finset.univ.filter fun w : Fin 8 => f1 w ∈ B) = A0 := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, B, A0]
      have : swap4 (f1 w) = f0 w := Fin.ext (by simp [swap4, f0, f1]; omega)
      rw [this]
    exact hno54 hB_lf (by rw [hB0_eq]; exact h15) (by rw [hB1_eq]; exact h04)

private lemma card_le_eight_of_lf_Hypercube4 {A : Finset (Finset (Fin 4))}
    (hA : IsLinearForest (Hypercube 4) A) : A.card ≤ 8 := by
  let B := Finset.univ.filter fun u : Fin 16 => decode4 u ∈ A
  have hB : IsLinearForest G4 B := hA.pullback decode4 decode4_bijective.1 decode4_adj
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun s _ => (decode4_bijective.2 s).choose) ?_ ?_ ?_
    · intro s hs
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(decode4_bijective.2 s).choose_spec]; exact hs
    · intro s₁ _ s₂ _ h
      have h1 := (decode4_bijective.2 s₁).choose_spec
      have h2 := (decode4_bijective.2 s₂).choose_spec
      rw [h] at h1; exact h1.symm.trans h2
    · intro u hu
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨decode4 u, hu, decode4_bijective.1 ?_⟩
      exact (decode4_bijective.2 (decode4 u)).choose_spec
  rw [hcard]
  exact card_le_eight_of_lf_G4 hB

/- ### Fiber decomposition of `Hypercube n` into `2^(n - 4)` copies of `Hypercube 4` -/

private lemma snake_length_le_of_ge_four {n : ℕ} (hn : 4 ≤ n)
    {S : Subgraph (Hypercube n)} {k : ℕ} (hS : IsSnakeInGraphOfLength (Hypercube n) S k) :
    k ≤ 2 ^ (n - 1) := by
  obtain ⟨hInd, u, v, P, hPath, rfl, rfl⟩ := hS
  have hlf : IsLinearForest (Hypercube n) P.support.toFinset :=
    isLinearForest_of_induced_path P hPath hInd
  set A := P.support.toFinset
  have hAcard : A.card = P.length + 1 := by
    rw [List.toFinset_card_of_nodup hPath.support_nodup, P.length_support]
  -- Embed `Finset (Fin 4)` into `Finset (Fin n)` for each fixed tail `t : Finset (Fin (n - 4))`
  let emb4 : Fin 4 → Fin n := fun i => ⟨i.val, by omega⟩
  let embT : Fin (n - 4) → Fin n := fun j => ⟨j.val + 4, by omega⟩
  let lift (t : Finset (Fin (n - 4))) (s : Finset (Fin 4)) : Finset (Fin n) :=
    s.image emb4 ∪ t.image embT
  have hlift_inj : ∀ t, Function.Injective (lift t) := by
    intro t s₁ s₂ h
    ext i
    have hi : emb4 i ∈ lift t s₁ ↔ emb4 i ∈ lift t s₂ := by rw [h]
    simp only [lift, Finset.mem_union, Finset.mem_image] at hi
    constructor
    · intro h1
      rcases hi.mp (Or.inl ⟨i, h1, rfl⟩) with ⟨i', hi', heq⟩ | ⟨j, _, heq⟩
      · exact (Fin.ext (Fin.mk.inj heq) : i' = i) ▸ hi'
      · have := Fin.mk.inj heq; omega
    · intro h2
      rcases hi.mpr (Or.inl ⟨i, h2, rfl⟩) with ⟨i', hi', heq⟩ | ⟨j, _, heq⟩
      · exact (Fin.ext (Fin.mk.inj heq) : i' = i) ▸ hi'
      · have := Fin.mk.inj heq; omega
  have hlift_adj : ∀ t (s₁ s₂ : Finset (Fin 4)),
      (Hypercube 4).Adj s₁ s₂ ↔ (Hypercube n).Adj (lift t s₁) (lift t s₂) := by
    intro t s₁ s₂
    have hsd : (lift t s₁ ∆ lift t s₂).card = (s₁ ∆ s₂).card := by
      refine Finset.card_bij (fun x hx => ⟨x.val, by
        simp only [Finset.mem_symmDiff, lift, Finset.mem_union, Finset.mem_image] at hx
        rcases hx with ⟨⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩, hnot⟩ | ⟨⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩, hnot⟩
        · exact i.isLt
        · exact absurd (Or.inr ⟨j, hj, rfl⟩) hnot
        · exact i.isLt
        · exact absurd (Or.inr ⟨j, hj, rfl⟩) hnot⟩) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_symmDiff, lift, Finset.mem_union, Finset.mem_image] at hx ⊢
        rcases hx with ⟨⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, hnot⟩ | ⟨⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩, hnot⟩
        · exact Or.inl ⟨hi, fun h2 => hnot (Or.inl ⟨i, h2, rfl⟩)⟩
        · exact absurd (Or.inr ⟨j, hj, rfl⟩) hnot
        · exact Or.inr ⟨hi, fun h1 => hnot (Or.inl ⟨i, h1, rfl⟩)⟩
        · exact absurd (Or.inr ⟨j, hj, rfl⟩) hnot
      · intro x₁ _ x₂ _ h; exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        refine ⟨emb4 i, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_symmDiff, lift, Finset.mem_union, Finset.mem_image] at hi ⊢
        rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine Or.inl ⟨Or.inl ⟨i, h1, rfl⟩, ?_⟩
          rintro (⟨i', hi', heq⟩ | ⟨j, _, heq⟩)
          · exact h2 ((Fin.ext (Fin.mk.inj heq) : i' = i) ▸ hi')
          · have := Fin.mk.inj heq; omega
        · refine Or.inr ⟨Or.inl ⟨i, h1, rfl⟩, ?_⟩
          rintro (⟨i', hi', heq⟩ | ⟨j, _, heq⟩)
          · exact h2 ((Fin.ext (Fin.mk.inj heq) : i' = i) ▸ hi')
          · have := Fin.mk.inj heq; omega
    simp only [Hypercube, SimpleGraph.fromRel_adj, hsd, ne_eq, (hlift_inj t).eq_iff]
    rw [show (s₂ ∆ s₁).card = (s₁ ∆ s₂).card by rw [symmDiff_comm],
        show (lift t s₂ ∆ lift t s₁).card = (lift t s₁ ∆ lift t s₂).card by rw [symmDiff_comm], hsd]
  let tailOf (x : Finset (Fin n)) : Finset (Fin (n - 4)) :=
    Finset.univ.filter fun j : Fin (n - 4) => embT j ∈ x
  let headOf (x : Finset (Fin n)) : Finset (Fin 4) :=
    Finset.univ.filter fun i : Fin 4 => emb4 i ∈ x
  have hreconstruct : ∀ x : Finset (Fin n), lift (tailOf x) (headOf x) = x := by
    intro x
    ext k
    simp only [lift, tailOf, headOf, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
    · intro hk
      by_cases h : k.val < 4
      · exact Or.inl ⟨⟨k.val, h⟩, hk, Fin.ext rfl⟩
      · have heq : embT ⟨k.val - 4, by omega⟩ = k := Fin.ext (by dsimp [embT]; omega)
        exact Or.inr ⟨⟨k.val - 4, by omega⟩, heq.symm ▸ hk, heq⟩
  have hfiber_le : ∀ t : Finset (Fin (n - 4)), (A.filter fun x => tailOf x = t).card ≤ 8 := by
    intro t
    have hlf4 : IsLinearForest (Hypercube 4) (Finset.univ.filter fun s => lift t s ∈ A) :=
      hlf.pullback (lift t) (hlift_inj t) (hlift_adj t)
    have hle := card_le_eight_of_lf_Hypercube4 hlf4
    have hbij : (A.filter fun x => tailOf x = t).card ≤
        (Finset.univ.filter fun s : Finset (Fin 4) => lift t s ∈ A).card := by
      refine Finset.card_le_card_of_injOn headOf ?_ ?_
      · intro x hx
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [← hx.2, hreconstruct x]
        exact hx.1
      · intro x₁ hx₁ x₂ hx₂ hhead
        have ht1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₁)).2
        have ht2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hx₂)).2
        rw [← hreconstruct x₁, ← hreconstruct x₂, ht1, ht2, hhead]
    exact le_trans hbij hle
  have htotal : A.card ≤ 2 ^ (n - 4) * 8 := by
    have hpart : A.card = ∑ t : Finset (Fin (n - 4)), (A.filter fun x => tailOf x = t).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext x; simp
      · intro t₁ _ t₂ _ hne
        simp only [Function.onFun, Finset.disjoint_left]
        intro x h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart]
    calc ∑ t : Finset (Fin (n - 4)), (A.filter fun x => tailOf x = t).card
        ≤ ∑ _t : Finset (Fin (n - 4)), 8 := Finset.sum_le_sum fun t _ => hfiber_le t
      _ = Fintype.card (Finset (Fin (n - 4))) * 8 := by simp
      _ = 2 ^ (n - 4) * 8 := by simp [Fintype.card_finset, Fintype.card_fin]
  have hpow : 2 ^ (n - 4) * 8 = 2 ^ (n - 1) := by
    rw [show (8 : ℕ) = 2 ^ 3 from rfl, ← pow_add]
    congr 1; omega
  omega


private lemma card_le_five_of_lf_Hypercube3 {A : Finset (Finset (Fin 3))}
    (hA : IsLinearForest (Hypercube 3) A) : A.card ≤ 5 := by
  let B := Finset.univ.filter fun u : Fin 8 => decode3 u ∈ A
  have hB : IsLinearForest G3 B := hA.pullback decode3 decode3_bijective.1 decode3_adj
  have hcard : A.card = B.card := by
    refine Finset.card_bij (fun s _ => (decode3_bijective.2 s).choose) ?_ ?_ ?_
    · intro s hs
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [(decode3_bijective.2 s).choose_spec]; exact hs
    · intro s₁ _ s₂ _ h
      have h1 := (decode3_bijective.2 s₁).choose_spec
      have h2 := (decode3_bijective.2 s₂).choose_spec
      rw [h] at h1; exact h1.symm.trans h2
    · intro u hu
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      refine ⟨decode3 u, hu, decode3_bijective.1 ?_⟩
      exact (decode3_bijective.2 (decode3 u)).choose_spec
  rw [hcard]
  exact card_le_five_of_lf_G3 hB

private lemma hypercube2_deg_two :
    ∀ v : Finset (Fin 2), (Finset.univ.filter ((Hypercube 2).Adj v)).card = 2 := by
  decide +kernel

private lemma snake_length_le_all {n : ℕ} (hn : 1 ≤ n)
    {S : Subgraph (Hypercube n)} {k : ℕ} (hS : IsSnakeInGraphOfLength (Hypercube n) S k) :
    k ≤ 2 ^ (n - 1) := by
  by_cases h4 : 4 ≤ n
  · exact snake_length_le_of_ge_four h4 hS
  · obtain ⟨hInd, u, v, P, hPath, rfl, rfl⟩ := hS
    have hlf : IsLinearForest (Hypercube n) P.support.toFinset :=
      isLinearForest_of_induced_path P hPath hInd
    have hAcard : P.support.toFinset.card = P.length + 1 := by
      rw [List.toFinset_card_of_nodup hPath.support_nodup, P.length_support]
    have hcases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases hcases with rfl | rfl | rfl
    · have hle : P.support.toFinset.card ≤ 2 := by
        calc P.support.toFinset.card ≤ Fintype.card (Finset (Fin 1)) := Finset.card_le_univ _
          _ = 2 := by decide
      omega
    · have hlt : P.support.toFinset.card < 4 := by
        by_contra hge
        have hle4 : P.support.toFinset.card ≤ 4 := by
          calc P.support.toFinset.card ≤ Fintype.card (Finset (Fin 2)) := Finset.card_le_univ _
            _ = 4 := by decide
        have heq4 : P.support.toFinset.card = Fintype.card (Finset (Fin 2)) := by
          have : Fintype.card (Finset (Fin 2)) = 4 := by decide
          omega
        have huniv : P.support.toFinset = Finset.univ := Finset.eq_univ_of_card _ heq4
        obtain ⟨w, -, hdeg⟩ := hlf.has_leaf Finset.univ (by rw [huniv]) Finset.univ_nonempty
        have h2 := hypercube2_deg_two w
        omega
      omega
    · have hle : P.support.toFinset.card ≤ 5 := card_le_five_of_lf_Hypercube3 hlf
      omega

end SnakeUpperBoundH1

theorem OMA.solution : OMA.R_SnakeInBox_snake_upper_bound_R1.H1 := by
  intro n hn _
  apply csSup_le'
  rintro k ⟨S, hS⟩
  exact SnakeUpperBoundH1.snake_length_le_all hn hS
