import OMAStatements.S_mo_105613

/-!
Acyclic orientations of complete multipartite graphs are reconstructible
from their full vertex-deletion decks on at least five vertices.
Credit: @UlteriorAI. The topological indexing follows Worker 3's work on
the ordered-card approach. For the word encoding of these orientations,
see Carballosa, Khera, and Reyes, arXiv:2303.09021. The acyclicity,
isolate, and shortcut lemmas come from the merged R1 by @UlteriorAI.
The checker requires the root statement as this reduction's import.
-/

namespace OMA.R_mo_105613_R2
open OMA.S_mo_105613
open Classical
open scoped BigOperators

noncomputable section

/-- Two vertices are in the same part when neither arc joins them. -/
private def SamePart {V : Type} (R : V → V → Prop) (i j : V) : Prop :=
  ¬ R i j ∧ ¬ R j i

/-- The underlying graph is complete multipartite. -/
private def Multipartite {V : Type} (R : V → V → Prop) : Prop :=
  ∀ ⦃i j k⦄, SamePart R i j → SamePart R j k → SamePart R i k

private def indicator (p : Prop) : ℤ := if p then 1 else 0

private theorem indicator_bounds (p : Prop) : 0 ≤ indicator p ∧ indicator p ≤ 1 := by
  by_cases h : p <;> simp [indicator, h]

private theorem indicator_eq {p q : Prop} (h : indicator p = indicator q) : p ↔ q := by
  by_cases hp : p <;> by_cases hq : q <;> simp_all [indicator]

set_option maxHeartbeats 1000000 in
/-- The pair counts at consecutive ranks determine the adjacent pairs
except for the two small orders. -/
private theorem ordered_pairs {m : ℕ} (hm : 4 ≤ m) (E F : ℕ → ℕ → Prop)
    (etr : ∀ ⦃i j k⦄, E i j → E j k → E i k)
    (ftr : ∀ ⦃i j k⦄, F i j → F j k → F i k)
    (h : let x := fun i j => indicator (E i j) - indicator (F i j)
      ∀ i j : ℕ, i < j → j < m →
        ((i : ℤ) + 1) * x (i+1) (j+1) + (j - (i : ℤ)) * x i (j+1) +
          (m - (j : ℤ)) * x i j = 0) :
    ∀ i j : ℕ, i < j → j ≤ m → (E i j ↔ F i j) := by
  let x : ℕ → ℕ → ℤ := fun i j => indicator (E i j) - indicator (F i j)
  change ∀ i j : ℕ, i < j → j < m →
    ((i : ℤ) + 1) * x (i+1) (j+1) + (j - (i : ℤ)) * x i (j+1) +
      (m - (j : ℤ)) * x i j = 0 at h
  have bounds (i j : ℕ) : -1 ≤ x i j ∧ x i j ≤ 1 := by
    have := indicator_bounds (E i j)
    have := indicator_bounds (F i j)
    dsimp [x]
    omega
  have pos {i j : ℕ} (hx : x i j = 1) : E i j ∧ ¬ F i j := by
    by_cases he : E i j <;> by_cases hf : F i j <;> simp_all [x, indicator]
  have neg {i j : ℕ} (hx : x i j = -1) : F i j ∧ ¬ E i j := by
    by_cases he : E i j <;> by_cases hf : F i j <;> simp_all [x, indicator]
  have adj (i : ℕ) (hi : i + 1 < m) :
      ((i : ℤ) + 1) * x (i+1) (i+2) + x i (i+2) +
        (m - (i : ℤ) - 1) * x i (i+1) = 0 := by
    have step := h i (i+1) (by omega) hi
    push_cast at step
    convert step using 1; ring
  have first : x 0 1 = 0 := by
    have h0 := adj 0 (by omega)
    norm_num at h0
    have := bounds 0 1
    have := bounds 1 2
    have := bounds 0 2
    rcases (show x 0 1 = -1 ∨ x 0 1 = 0 ∨ x 0 1 = 1 by omega) with hx | hx | hx
    all_goals simp only [hx, mul_neg_one, mul_zero, mul_one] at h0; omega
  have next (i : ℕ) (hi : 1 ≤ i) (him : i+1 < m) (hz : x i (i+1) = 0) :
      x (i+1) (i+2) = 0 := by
    have step := adj i him
    have := bounds (i+1) (i+2)
    have := bounds i (i+2)
    rcases (show x (i+1) (i+2) = -1 ∨ x (i+1) (i+2) = 0 ∨
      x (i+1) (i+2) = 1 by omega) with hx | hx | hx
    all_goals simp only [hx, hz, mul_neg_one, mul_zero, mul_one] at step; omega
  have adjacent : ∀ i : ℕ, i < m → x i (i + 1) = 0 := by
    rcases (show m = 4 ∨ m = 5 ∨ 6 ≤ m by omega) with rfl | rfl | large
    · suffices hz : x 1 2 = 0 by
        intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
        · exact first
        · exact hz
        · exact next 1 (by omega) (by omega) hz
        · exact next 2 (by omega) (by omega) (next 1 (by omega) (by omega) hz)
      have h0 := h 0 1 (by omega) (by omega)
      have h1 := h 1 2 (by omega) (by omega)
      have h2 := h 2 3 (by omega) (by omega)
      have h3 := h 0 2 (by omega) (by omega)
      have h4 := h 1 3 (by omega) (by omega)
      norm_num [first] at h0 h1 h2 h3 h4
      have := bounds 1 2
      have := bounds 2 3
      have := bounds 3 4
      have := bounds 1 3
      have := bounds 2 4
      have := bounds 0 3
      have := bounds 1 4
      rcases (show x 1 2 = -1 ∨ x 1 2 = 0 ∨ x 1 2 = 1 by omega) with hm | hz | hp
      · have s := (neg hm).1
        have t := (neg (show x 2 4 = -1 by omega)).1
        exact ((pos (show x 1 4 = 1 by omega)).2 (ftr s t)).elim
      · exact hz
      · have s := (pos hp).1
        have t := (pos (show x 2 4 = 1 by omega)).1
        exact ((neg (show x 1 4 = -1 by omega)).2 (etr s t)).elim
    · suffices hz : x 1 2 = 0 by
        intro i hi
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl
        · exact first
        · exact hz
        · exact next 1 (by omega) (by omega) hz
        · exact next 2 (by omega) (by omega) (next 1 (by omega) (by omega) hz)
        · exact next 3 (by omega) (by omega)
            (next 2 (by omega) (by omega) (next 1 (by omega) (by omega) hz))
      have h0 := h 0 1 (by omega) (by omega)
      have h1 := h 1 2 (by omega) (by omega)
      have h2 := h 2 3 (by omega) (by omega)
      have h3 := h 0 2 (by omega) (by omega)
      norm_num [first] at h0 h1 h2 h3
      have := bounds 1 2
      have := bounds 2 3
      have := bounds 3 4
      have := bounds 1 3
      have := bounds 2 4
      have := bounds 0 3
      omega
    · have second : x 1 2 = 0 := by
        have h1 := adj 1 (by omega)
        norm_num at h1
        have := bounds 1 2
        have := bounds 2 3
        have := bounds 1 3
        rcases (show x 1 2 = -1 ∨ x 1 2 = 0 ∨ x 1 2 = 1 by omega) with hx | hx | hx
        all_goals simp only [hx, mul_neg_one, mul_zero, mul_one] at h1; omega
      intro i
      induction i with
      | zero => exact fun _ => first
      | succ i ih =>
        intro hi
        by_cases hz : i = 0
        · subst i; exact second
        · exact next i (by omega) hi (ih (by omega))
  have allzero (d : ℕ) : ∀ i j, i < j → j ≤ m → j - i = d → x i j = 0 := by
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro i j hij hj hd
      by_cases hd1 : j = i + 1
      · rw [hd1]; exact adjacent i (by omega)
      have eq := h i (j-1) (by omega) (by omega)
      have he : j - 1 + 1 = j := by omega
      rw [he, ih (j - (i+1)) (by omega) (i+1) j (by omega) hj rfl,
        ih (j-1-i) (by omega) i (j-1) (by omega) (by omega) rfl] at eq
      simp only [mul_zero, zero_add, add_zero] at eq
      exact (mul_eq_zero.mp eq).resolve_left (by omega)
  intro i j hij hj
  exact indicator_eq (sub_eq_zero.mp (allzero (j-i) i j hij hj rfl))


private theorem exists_topological {V : Type} [Fintype V] {R : V → V → Prop}
    (hw : WellFounded R) {k : ℕ} (hk : Fintype.card V = k) :
    ∃ e : Fin k ≃ V, ∀ {i j}, R (e i) (e j) → i < j := by
  let reach (x y : V) : Prop := x = y ∨ Relation.TransGen R x y
  have : IsPartialOrder V reach := {
    refl := fun x => Or.inl rfl
    trans := by
      intro x y z
      rintro (rfl | hxy) (rfl | hyz)
      · exact Or.inl rfl
      · exact Or.inr hyz
      · exact Or.inr hxy
      · exact Or.inr (hxy.trans hyz)
    antisymm := by
      intro x y
      rintro (rfl | hxy) (heq | hyx)
      · rfl
      · rfl
      · exact heq.symm
      · exact (hw.transGen.irrefl.irrefl x (hxy.trans hyx)).elim }
  obtain ⟨r, hr, inc⟩ := extend_partialOrder reach
  let _ : LinearOrder V := {
    le := r
    le_refl := hr.refl
    le_trans := hr.trans
    le_antisymm := hr.antisymm
    le_total := hr.total
    toDecidableLE := Classical.decRel r }
  let t := Fintype.orderIsoFinOfCardEq V hk
  refine ⟨t.toEquiv, ?_⟩
  intro i j hij
  apply t.lt_iff_lt.mp
  exact lt_of_le_of_ne (inc _ _ (Or.inr (Relation.TransGen.single hij)))
    (fun he => hw.irrefl.irrefl _ (he ▸ hij))

private def cardIndex {n : ℕ} {V : Type} (e : Fin (n + 1) ≃ V) (v : Fin (n + 1)) :
    Fin n ≃ {w : V // w ≠ e v} :=
  Equiv.ofBijective (fun i => ⟨e (v.succAbove i), fun h => Fin.succAbove_ne _ _
    (e.injective h)⟩) (by
      constructor
      · intro i j h
        exact (Fin.strictMono_succAbove v).injective (e.injective (congrArg Subtype.val h))
      · rintro ⟨x, hx⟩
        obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq (show e.symm x ≠ v from
          fun h => hx (by simpa using congrArg e h))
        exact ⟨i, Subtype.ext (by simp [hi])⟩)

private theorem cardIndex_val {n : ℕ} {V : Type} (e : Fin (n + 1) ≃ V)
    (v : Fin (n + 1)) (p : Fin n) :
    (cardIndex e v p).val = e (v.succAbove p) := rfl


private theorem preserves_ordered_parts {n : ℕ}
    {A B : Fin n → Fin n → Prop} (ma : Multipartite A) (mb : Multipartite B)
    (af : ∀ ⦃i j⦄, A i j → i < j) (bf : ∀ ⦃i j⦄, B i j → i < j)
    (h : Isomorphic A B) :
    ∀ i j, SamePart A i j ↔ SamePart B i j := by
  obtain ⟨f, hf⟩ := h
  let pred (R : Fin n → Fin n → Prop) (u v : Fin n) : Prop :=
    R u v ∨ ∃ w, R u w ∧ R w v
  let predecessors (R : Fin n → Fin n → Prop) (v : Fin n) :=
    (Finset.univ : Finset (Fin n)).filter (fun u => pred R u v)
  let rank (R : Fin n → Fin n → Prop) (v : Fin n) := (predecessors R v).card
  have psym {R : Fin n → Fin n → Prop} {u v} (h : SamePart R u v) : SamePart R v u :=
    ⟨h.2, h.1⟩
  have edge {R : Fin n → Fin n → Prop} (fw : ∀ ⦃i j⦄, R i j → i < j)
      {i j} (lt : i < j) (hpart : ¬ SamePart R i j) : R i j := by
    by_contra hn
    exact hpart ⟨hn, fun h => lt_asymm lt (fw h)⟩
  have pred_forwards {R : Fin n → Fin n → Prop} (fw : ∀ ⦃i j⦄, R i j → i < j)
      {u v} (h : pred R u v) : u < v := by
    rcases h with h | ⟨w, hu, hv⟩
    · exact fw h
    · exact (fw hu).trans (fw hv)
  have pred_subset {R : Fin n → Fin n → Prop} (mr : Multipartite R)
      (fw : ∀ ⦃i j⦄, R i j → i < j) {i j} (lt : i < j) :
      predecessors R i ⊆ predecessors R j := by
    intro u hu
    have hui : pred R u i := (Finset.mem_filter.mp hu).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hp : SamePart R u j
    · rcases hui with hui | ⟨v, huv, hvi⟩
      · refine Or.inr ⟨i, hui, edge fw lt ?_⟩
        exact fun hij => (mr hp (psym hij)).1 hui
      · refine Or.inr ⟨v, huv, edge fw ((fw hvi).trans lt) ?_⟩
        exact fun hvj => (mr hp (psym hvj)).1 huv
    · exact Or.inl (edge fw ((pred_forwards fw hui).trans lt) hp)
  have mono {R : Fin n → Fin n → Prop} (mr : Multipartite R)
      (fw : ∀ ⦃i j⦄, R i j → i < j) : Monotone (rank R) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rfl
    · exact Finset.card_le_card (pred_subset mr fw hlt)
  have strict {i j : Fin n} (lt : i < j) (hd : ¬ SamePart B i j) : rank B i < rank B j := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨pred_subset mb bf lt, ?_⟩
    intro eq
    have hi : i ∈ predecessors B j := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl (edge bf lt hd)⟩
    rw [← eq] at hi
    exact (lt_irrefl i) (pred_forwards bf (Finset.mem_filter.mp hi).2)
  have rank_map (i : Fin n) : rank A i = rank B (f i) := by
    simp only [rank, predecessors, Finset.card_filter]
    rw [← Equiv.sum_comp f (fun u => if pred B u (f i) then (1 : ℕ) else 0)]
    apply Finset.sum_congr rfl
    intro u _
    have hp : pred A u i ↔ pred B (f u) (f i) := by
      constructor
      · rintro (h | ⟨w, huw, hwi⟩)
        · exact Or.inl ((hf _ _).1 h)
        · exact Or.inr ⟨f w, (hf _ _).1 huw, (hf _ _).1 hwi⟩
      · rintro (h | ⟨w, huw, hwi⟩)
        · exact Or.inl ((hf _ _).2 h)
        · obtain ⟨v, rfl⟩ := f.surjective w
          exact Or.inr ⟨v, (hf _ _).2 huw, (hf _ _).2 hwi⟩
    by_cases hh : pred A u i
    · simp [hh, hp.mp hh]
    · have hh' : ¬ pred B (f u) (f i) := fun h => hh (hp.mpr h)
      simp [hh, hh']
  have monotone_rank_eq {a b : Fin n → ℕ} (ha : Monotone a) (hb : Monotone b)
      (g : Equiv.Perm (Fin n)) (hg : ∀ u, a u = b (g u)) (i : Fin n) :
      a i ≤ b i := by
    by_contra! bad
    let s (d : Fin n → ℕ) := (Finset.univ : Finset (Fin n)).filter (fun j => d j ≤ b i)
    have counts : (s a).card = (s b).card := by
      simp only [s, Finset.card_filter]
      rw [← Equiv.sum_comp g (fun j => if b j ≤ b i then (1 : ℕ) else 0)]
      exact Finset.sum_congr rfl (fun j _ => by rw [hg j])
    have lb : Finset.Iic i ⊆ s b := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb (Finset.mem_Iic.mp hj)⟩
    have ub : s a ⊆ Finset.Iio i := by
      intro j hj
      apply Finset.mem_Iio.mpr
      by_contra! hle
      exact (not_le_of_gt bad) ((ha hle).trans (Finset.mem_filter.mp hj).2)
    have hlow := Finset.card_le_card lb
    have hupp := Finset.card_le_card ub
    rw [Fin.card_Iic] at hlow
    rw [Fin.card_Iio] at hupp
    omega
  have rank_eq (i : Fin n) : rank A i = rank B i := le_antisymm
    (monotone_rank_eq (mono ma af) (mono mb bf) f rank_map i)
    (monotone_rank_eq (mono mb bf) (mono ma af) f.symm
      (fun v => by simpa using (rank_map (f.symm v)).symm) i)
  have fixes_part (i : Fin n) : SamePart B (f i) i := by
    have heq : rank B (f i) = rank B i := (rank_map i).symm.trans (rank_eq i)
    by_contra hn
    rcases lt_trichotomy (f i) i with hlt | h | hlt
    · exact (strict hlt hn).ne heq
    · exact hn ⟨fun hij => (lt_irrefl _) (h ▸ bf hij),
        fun hij => (lt_irrefl _) (h ▸ bf hij)⟩
    · exact (strict hlt (fun hp => hn (psym hp))).ne heq.symm
  intro i j
  have congr : SamePart A i j ↔ SamePart B (f i) (f j) := by
    simp only [SamePart, hf]
  rw [congr]
  exact ⟨fun h => mb (psym (fixes_part i)) (mb h (fixes_part j)),
    fun h => mb (fixes_part i) (mb h (psym (fixes_part j)))⟩

private theorem sum_ordered_pairs {m : ℕ} (E : Fin (m+1) → Fin (m+1) → Prop)
    {p q : Fin m} (hpq : p < q) :
    (∑ v : Fin (m+1), indicator (E (v.succAbove p) (v.succAbove q))) =
      ((p.val : ℤ)+1) * indicator (E p.succ q.succ) +
        (q.val - (p.val : ℤ)) * indicator (E p.castSucc q.succ) +
        (m - (q.val : ℤ)) * indicator (E p.castSucc q.castSucc) := by
  let term (v : Fin (m+1)) := indicator (E (v.succAbove p) (v.succAbove q))
  have pq : p.castSucc < q.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hpq
  have cover : Finset.Iic p.castSucc ∪ Finset.Ioc p.castSucc q.castSucc ∪
      Finset.Ioi q.castSucc = (Finset.univ : Finset (Fin (m+1))) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_Iic, Finset.mem_Ioc, Finset.mem_Ioi, Finset.mem_univ,
      iff_true]
    rcases le_or_gt v p.castSucc with hp | hp
    · exact Or.inl (Or.inl hp)
    · rcases le_or_gt v q.castSucc with hq | hq
      · exact Or.inl (Or.inr ⟨hp, hq⟩)
      · exact Or.inr hq
  have disj1 : Disjoint (Finset.Iic p.castSucc) (Finset.Ioc p.castSucc q.castSucc) := by
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    exact (Finset.mem_Ioc.mp hw).1.not_ge (Finset.mem_Iic.mp hv)
  have disj2 : Disjoint (Finset.Iic p.castSucc ∪ Finset.Ioc p.castSucc q.castSucc)
      (Finset.Ioi q.castSucc) := by
    refine Finset.disjoint_left.mpr fun v hv hw => ?_
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_Ioi.mp hw).not_ge ((Finset.mem_Iic.mp hv).trans pq.le)
    · exact (Finset.mem_Ioi.mp hw).not_ge (Finset.mem_Ioc.mp hv).2
  have first : ∑ v ∈ Finset.Iic p.castSucc, term v =
      ∑ _v ∈ Finset.Iic p.castSucc, indicator (E p.succ q.succ) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv := Finset.mem_Iic.mp hv
    simp only [term, Fin.succAbove_of_le_castSucc _ _ hv,
      Fin.succAbove_of_le_castSucc _ _ (hv.trans pq.le)]
  have middle : ∑ v ∈ Finset.Ioc p.castSucc q.castSucc, term v =
      ∑ _v ∈ Finset.Ioc p.castSucc q.castSucc, indicator (E p.castSucc q.succ) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv := Finset.mem_Ioc.mp hv
    simp only [term, Fin.succAbove_of_castSucc_lt _ _ hv.1,
      Fin.succAbove_of_le_castSucc _ _ hv.2]
  have last : ∑ v ∈ Finset.Ioi q.castSucc, term v =
      ∑ _v ∈ Finset.Ioi q.castSucc, indicator (E p.castSucc q.castSucc) := by
    apply Finset.sum_congr rfl
    intro v hv
    have hv := Finset.mem_Ioi.mp hv
    simp only [term, Fin.succAbove_of_castSucc_lt _ _ hv,
      Fin.succAbove_of_castSucc_lt _ _ (pq.trans hv)]
  change ∑ v, term v = _
  rw [← cover, Finset.sum_union disj2, Finset.sum_union disj1, first, middle, last]
  simp only [Finset.sum_const, nsmul_eq_mul, Fin.card_Iic, Fin.card_Ioc, Fin.card_Ioi,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
  rw [Nat.cast_sub hpq.le, Nat.cast_sub q.isLt.le]

private theorem multipartite_of_same_deck {n : ℕ} (hn : 4 ≤ n)
    {A B : Fin n → Fin n → Prop} (a : Multipartite A) (hd : HaveSameDeck A B) :
    Multipartite B := by
  obtain ⟨f, cards⟩ := hd
  intro i j k hij hjk
  have count : ({i, j, k} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card count
  have diff : v ≠ i ∧ v ≠ j ∧ v ≠ k := by simpa using hv
  obtain ⟨u, rfl⟩ := f.surjective v
  obtain ⟨p, hp⟩ := cards u
  let i' : {w : Fin n // w ≠ f u} := ⟨i, diff.1.symm⟩
  let j' : {w : Fin n // w ≠ f u} := ⟨j, diff.2.1.symm⟩
  let k' : {w : Fin n // w ≠ f u} := ⟨k, diff.2.2.symm⟩
  have transport (x y : {w : Fin n // w ≠ f u}) :
      SamePart A (p.symm x).val (p.symm y).val ↔ SamePart B x.val y.val := by
    have hxy := hp (p.symm x) (p.symm y)
    have hyx := hp (p.symm y) (p.symm x)
    simp only [deleteVertex, Equiv.apply_symm_apply] at hxy hyx
    simp only [SamePart, hxy, hyx]
  exact (transport i' k').1 (a ((transport i' j').2 hij) ((transport j' k').2 hjk))

/-- Reconstruction of acyclic orientations of complete multipartite graphs. -/
theorem reconstruct_multipartite {m : ℕ} (hm : 4 ≤ m)
    {A B : Fin (m+1) → Fin (m+1) → Prop}
    (ha : WellFounded A) (hb : WellFounded B) (ma : Multipartite A)
    (hd : HaveSameDeck A B) : Isomorphic A B := by
  have mb := multipartite_of_same_deck (by omega) ma hd
  obtain ⟨ea, af⟩ := exists_topological ha (Fintype.card_fin (m+1))
  obtain ⟨eb, bf⟩ := exists_topological hb (Fintype.card_fin (m+1))
  obtain ⟨f, cards⟩ := hd
  let g := (ea.trans f).trans eb.symm
  let E (i j : Fin (m+1)) := SamePart A (ea i) (ea j)
  let F (i j : Fin (m+1)) := SamePart B (eb i) (eb j)
  have cardEq (v : Fin (m+1)) (p q : Fin m) :
      E (v.succAbove p) (v.succAbove q) ↔ F ((g v).succAbove p) ((g v).succAbove q) := by
    have eq : eb (g v) = f (ea v) := by simp [g]
    obtain ⟨d, dp⟩ := cards (ea v)
    let da := (cardIndex ea v).trans d
    let db : Fin m ≃ {w : Fin (m+1) // w ≠ f (ea v)} :=
      (cardIndex eb (g v)).trans (Equiv.subtypeEquivRight (fun w => by rw [eq]))
    let iso := da.trans db.symm
    let a (i j : Fin m) := A (ea (v.succAbove i)) (ea (v.succAbove j))
    let b (i j : Fin m) := B (eb ((g v).succAbove i)) (eb ((g v).succAbove j))
    have isop : Isomorphic a b := by
      refine ⟨iso, fun i j => ?_⟩
      have h (k : Fin m) : (d (cardIndex ea v k)).val = eb ((g v).succAbove (iso k)) := by
        change (da k).val = eb ((g v).succAbove (iso k))
        have hdb : db (iso k) = da k := db.apply_symm_apply (da k)
        exact (congrArg Subtype.val hdb).symm
      simpa only [deleteVertex, cardIndex_val, h] using dp (cardIndex ea v i) (cardIndex ea v j)
    exact preserves_ordered_parts (by intro i j k hij hjk; exact ma hij hjk)
      (by intro i j k hij hjk; exact mb hij hjk)
      (by
        intro i j h
        exact (Fin.strictMono_succAbove v).lt_iff_lt.mp (af h))
      (by
        intro i j h
        exact (Fin.strictMono_succAbove (g v)).lt_iff_lt.mp (bf h)) isop p q
  let e (i j : ℕ) := E (Fin.ofNat (m+1) i) (Fin.ofNat (m+1) j)
  let b (i j : ℕ) := F (Fin.ofNat (m+1) i) (Fin.ofNat (m+1) j)
  have eAt (i j : Fin (m+1)) : e i.val j.val = E i j := by simp [e]
  have bAt (i j : Fin (m+1)) : b i.val j.val = F i j := by simp [b]
  have same (i j : Fin (m+1)) (hij : i < j) : E i j ↔ F i j := by
    rw [← eAt, ← bAt]
    refine ordered_pairs hm e b (by intro i j k hij hjk; exact ma hij hjk)
      (by intro i j k hij hjk; exact mb hij hjk) ?_ i.val j.val hij (by omega)
    dsimp only
    intro p q hpq hq
    let i : Fin m := ⟨p, by omega⟩
    let j : Fin m := ⟨q, hq⟩
    have sums :
        (∑ v : Fin (m+1), indicator (E (v.succAbove i) (v.succAbove j))) =
        (∑ v : Fin (m+1), indicator (F (v.succAbove i) (v.succAbove j))) := by
      rw [← Equiv.sum_comp g (fun v => indicator (F (v.succAbove i) (v.succAbove j)))]
      exact Finset.sum_congr rfl (fun v _ => congrArg indicator (propext (cardEq v i j)))
    rw [sum_ordered_pairs E (show i < j from hpq), sum_ordered_pairs F (show i < j from hpq)] at sums
    simp only [← eAt, ← bAt, Fin.val_succ, Fin.val_castSucc, i, j] at sums
    linear_combination sums
  refine ⟨ea.symm.trans eb, ?_⟩
  intro x y
  obtain ⟨i, rfl⟩ := ea.surjective x
  obtain ⟨j, rfl⟩ := ea.surjective y
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  by_cases hij : i < j
  · have na : ¬ A (ea j) (ea i) := fun h => hij.not_gt (af h)
    have nb : ¬ B (eb j) (eb i) := fun h => hij.not_gt (bf h)
    have eq := same i j hij
    simp only [E, F, SamePart, na, nb, not_false_eq_true, and_true] at eq
    exact not_iff_not.mp eq
  · exact iff_of_false (fun h => hij (af h)) (fun h => hij (bf h))


private theorem arc_card_congr {V W : Type} [Fintype V] [Fintype W]
    {A : V → V → Prop} {B : W → W → Prop} (h : Isomorphic A B) :
    Fintype.card {e : V × V // A e.1 e.2} = Fintype.card {e : W × W // B e.1 e.2} := by
  obtain ⟨f, hf⟩ := h
  apply Fintype.card_congr
  exact (f.prodCongr f).subtypeEquiv (fun p => hf p.1 p.2)

private theorem outside_three {n : ℕ} (hn : 4 ≤ n) (a b c : Fin n) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ c := by
  have bound : ({a, b, c} : Finset (Fin n)).card ≤ 3 := Finset.card_le_three
  have lt : ({a, b, c} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    simpa using lt_of_le_of_lt bound (show 3 < n by omega)
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_notMem_of_card_lt_card lt
  exact ⟨v, by simpa using hv⟩

private theorem arc_count_cards {n : ℕ} (R : Fin n → Fin n → Prop) (hir : Std.Irrefl R) :
    (∑ v : Fin n, Fintype.card {e : {u : Fin n // u ≠ v} × {u : Fin n // u ≠ v} //
      deleteVertex R v e.1 e.2}) =
      Fintype.card {e : Fin n × Fin n // R e.1 e.2} * (n - 2) := by
  let Arc := {e : Fin n × Fin n // R e.1 e.2}
  let CardArc (v : Fin n) := {e : {u : Fin n // u ≠ v} × {u : Fin n // u ≠ v} //
      deleteVertex R v e.1 e.2}
  let Other (e : Arc) := {v : Fin n // v ≠ e.val.1 ∧ v ≠ e.val.2}
  let countBoth : (Σ v, CardArc v) ≃ (Σ e, Other e) := {
    toFun := fun ⟨v, ⟨⟨x, y⟩, h⟩⟩ =>
      ⟨⟨(x.val, y.val), h⟩, ⟨v, Ne.symm x.property, Ne.symm y.property⟩⟩
    invFun := fun ⟨⟨⟨x, y⟩, h⟩, ⟨v, hx, hy⟩⟩ =>
      ⟨v, ⟨(⟨x, Ne.symm hx⟩, ⟨y, Ne.symm hy⟩), h⟩⟩
    left_inv := fun _ => rfl
    right_inv := by rintro ⟨⟨⟨x, y⟩, h⟩, ⟨v, hx, hy⟩⟩; rfl }
  have other_count (e : Arc) : Fintype.card (Other e) = n - 2 := by
    have hne : e.val.1 ≠ e.val.2 := fun h => hir.irrefl _ (h ▸ e.property)
    change Fintype.card {v : Fin n // v ≠ e.val.1 ∧ v ≠ e.val.2} = n - 2
    rw [Fintype.card_of_subtype ({e.val.1, e.val.2} : Finset (Fin n))ᶜ (by simp)]
    simp [Finset.card_compl, hne]
    omega
  change (∑ v, Fintype.card (CardArc v)) = Fintype.card Arc * (n - 2)
  calc
    _ = Fintype.card (Σ v, CardArc v) := Fintype.card_sigma.symm
    _ = Fintype.card (Σ e, Other e) := Fintype.card_congr countBoth
    _ = _ := by simp [Fintype.card_sigma, other_count]

/-- Every arc occurs in exactly (n-2) cards. -/
private theorem arc_count_eq {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Fin n → Prop}
    (ha : Std.Irrefl A) (hb : Std.Irrefl B) (hd : HaveSameDeck A B) :
    Fintype.card {e : Fin n × Fin n // A e.1 e.2} =
      Fintype.card {e : Fin n × Fin n // B e.1 e.2} := by
  obtain ⟨f, hf⟩ := hd
  apply Nat.eq_of_mul_eq_mul_right (show 0 < n - 2 by omega)
  rw [← arc_count_cards A ha, ← arc_count_cards B hb]
  let countB (v : Fin n) := Fintype.card
    {e : {u : Fin n // u ≠ v} × {u : Fin n // u ≠ v} // deleteVertex B v e.1 e.2}
  calc
    _ = ∑ v : Fin n, countB (f v) := Finset.sum_congr rfl (fun v _ => arc_card_congr (hf v))
    _ = ∑ v : Fin n, countB v := Equiv.sum_comp f countB

private theorem wf_of_iso {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (ha : WellFounded A) (h : Isomorphic A B) : WellFounded B := by
  obtain ⟨f, hf⟩ := h
  apply (ha.onFun (f := f.symm)).mono
  intro x y hxy
  exact (hf (f.symm x) (f.symm y)).2 (by simpa using hxy)

private theorem wf_of_source_deletion {V : Type} {R : V → V → Prop} (v : V)
    (hs : ∀ x, ¬ R x v) (hd : WellFounded (deleteVertex R v)) : WellFounded R := by
  apply WellFounded.wellFounded_iff_has_min.mpr
  intro s hnonempty
  by_cases hv : v ∈ s
  · exact ⟨v, hv, fun x _ => hs x⟩
  · let t : Set {w : V // w ≠ v} := {w | w.val ∈ s}
    obtain ⟨x, hx⟩ := hnonempty
    obtain ⟨m, hm, minimal⟩ := hd.has_min t ⟨⟨x, fun h => hv (h ▸ hx)⟩, hx⟩
    refine ⟨m.val, hm, fun y hy => ?_⟩
    exact minimal ⟨y, fun h => hv (h ▸ hy)⟩ hy

/-- A loopless digraph sharing a DAG's deck is itself acyclic. -/
private theorem wellFounded_of_sameDeck {n : ℕ} (hn : 4 ≤ n) {A B : Fin n → Fin n → Prop}
    (ha : WellFounded A) (hb : Std.Irrefl B) (hd : HaveSameDeck A B) : WellFounded B := by
  have counts := arc_count_eq (by omega) ha.irrefl hb hd
  obtain ⟨f, cards⟩ := hd
  have cards_wf (v : Fin n) : WellFounded (deleteVertex B v) := by
    obtain ⟨u, rfl⟩ := f.surjective v
    exact wf_of_iso (ha.onFun (f := Subtype.val)) (cards u)
  by_contra bad
  -- A source could be added back to its acyclic card.
  have pred_exists (v : Fin n) : ∃ x, B x v := by
    by_contra! h
    exact bad (wf_of_source_deletion v h (cards_wf v))
  -- Deleting v exposes a source whose only predecessor in B was v.
  have exposed (v : Fin n) : ∃ w, B v w ∧ ∀ z, B z w → z = v := by
    obtain ⟨x, hx, _, _⟩ := outside_three hn v v v
    obtain ⟨w, _, hw⟩ := (cards_wf v).has_min Set.univ ⟨⟨x, hx⟩, Set.mem_univ _⟩
    have only (z : Fin n) (hz : B z w.val) : z = v := by
      by_contra hne
      exact hw ⟨z, hne⟩ (Set.mem_univ _) hz
    obtain ⟨z, hz⟩ := pred_exists w.val
    exact ⟨w.val, only z hz ▸ hz, only⟩
  choose g hg unique using exposed
  have inj : Function.Injective g := fun i j h => unique j i (h ▸ hg i)
  have oneB (x y z : Fin n) (hx : B x z) (hy : B y z) : x = y := by
    obtain ⟨v, rfl⟩ := Finite.surjective_of_injective inj z
    exact (unique v x hx).trans (unique v y hy).symm
  -- A fork with two arrows ending at z would survive in some card.
  have oneA (x y z : Fin n) (hx : A x z) (hy : A y z) : x = y := by
    obtain ⟨v, vx, vy, vz⟩ := outside_three hn x y z
    let x' : {u : Fin n // u ≠ v} := ⟨x, vx.symm⟩
    let y' : {u : Fin n // u ≠ v} := ⟨y, vy.symm⟩
    let z' : {u : Fin n // u ≠ v} := ⟨z, vz.symm⟩
    obtain ⟨p, hp⟩ := cards v
    exact congrArg Subtype.val (p.injective (Subtype.ext (oneB _ _ _
      ((hp x' z').1 hx) ((hp y' z').1 hy))))
  -- Head projection is onto for B, and injective with a missing source for A.
  let headA (e : {e : Fin n × Fin n // A e.1 e.2}) := e.val.2
  let headB (e : {e : Fin n × Fin n // B e.1 e.2}) := e.val.2
  have injA : Function.Injective headA := by
    rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨c, d⟩, hcd⟩ h
    change b = d at h
    subst d
    exact Subtype.ext (Prod.ext (oneA a c b hab hcd) rfl)
  have surB : Function.Surjective headB := by
    intro v
    obtain ⟨x, hx⟩ := pred_exists v
    exact ⟨⟨(x, v), hx⟩, rfl⟩
  obtain ⟨s, _, hs⟩ := ha.has_min Set.univ ⟨⟨0, by omega⟩, Set.mem_univ _⟩
  have upper := Fintype.card_lt_of_injective_of_notMem headA injA (b := s) (by
    rintro ⟨e, rfl⟩
    exact hs e.val.1 (Set.mem_univ _) e.property)
  exact (not_lt_of_ge (Fintype.card_le_of_surjective headB surB)) (counts ▸ upper)

private theorem isolated_iff_count {V : Type} [Fintype V] [DecidableEq V] (R : V → V → Prop) (v : V) :
    (∀ x, ¬ R v x ∧ ¬ R x v) ↔
    Fintype.card {e : {u : V // u ≠ v} × {u : V // u ≠ v} // deleteVertex R v e.1 e.2} =
      Fintype.card {e : V × V // R e.1 e.2} := by
  let CardArc := {e : {u : V // u ≠ v} × {u : V // u ≠ v} // deleteVertex R v e.1 e.2}
  let Arc := {e : V × V // R e.1 e.2}
  let incl (e : CardArc) : Arc := ⟨(e.val.1.val, e.val.2.val), e.property⟩
  have inj : Function.Injective incl := by
    intro a b h
    apply Subtype.ext
    exact Prod.ext (Subtype.ext (congrArg (fun e : Arc => e.val.1) h))
      (Subtype.ext (congrArg (fun e : Arc => e.val.2) h))
  constructor
  · intro isolated
    apply Fintype.card_of_bijective (f := incl)
    refine ⟨inj, ?_⟩
    rintro ⟨⟨x, y⟩, hxy⟩
    have hx : x ≠ v := fun h => (isolated y).1 (h ▸ hxy)
    have hy : y ≠ v := fun h => (isolated x).2 (h ▸ hxy)
    exact ⟨⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩, rfl⟩
  · intro equal x
    have onto := ((Fintype.bijective_iff_injective_and_card incl).2 ⟨inj, equal⟩).2
    constructor
    · intro h
      obtain ⟨e, he⟩ := onto ⟨(v, x), h⟩
      exact e.val.1.property (congrArg (fun p : Arc => p.val.1) he)
    · intro h
      obtain ⟨e, he⟩ := onto ⟨(x, v), h⟩
      exact e.val.2.property (congrArg (fun p : Arc => p.val.2) he)

/-- An isolated vertex is identified by deletion losing no arcs. Its card
isomorphism extends by matching the two isolated vertices. -/
private theorem reconstruct_isolated {n : ℕ} (hn : 3 ≤ n) {A B : Fin n → Fin n → Prop}
    (ha : Std.Irrefl A) (hb : Std.Irrefl B) (hd : HaveSameDeck A B)
    {v : Fin n} (isol : ∀ x, ¬ A v x ∧ ¬ A x v) : Isomorphic A B := by
  have total := arc_count_eq hn ha hb hd
  obtain ⟨f, cards⟩ := hd
  have isolB := (isolated_iff_count B (f v)).2
    ((arc_card_congr (cards v)).symm.trans (((isolated_iff_count A v).1 isol).trans total))
  obtain ⟨p, hp⟩ := cards v
  let ext := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr p).trans (Equiv.optionSubtypeNe (f v)))
  have center : ext v = f v := by simp [ext]
  have outside (x : Fin n) (hx : x ≠ v) : ext x = (p ⟨x, hx⟩).val := by
    simp [ext, Equiv.optionSubtypeNe_symm_of_ne hx]
  refine ⟨ext, fun x y => ?_⟩
  by_cases hx : x = v
  · subst x
    simp [center, (isol y).1, (isolB (ext y)).1]
  by_cases hy : y = v
  · subst y
    simp [center, (isol x).2, (isolB (ext x)).2]
  rw [outside x hx, outside y hy]
  exact hp ⟨x, hx⟩ ⟨y, hy⟩

private theorem iso_symm {V W : Type} {A : V → V → Prop} {B : W → W → Prop}
    (h : Isomorphic A B) : Isomorphic B A := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.symm, fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm⟩

private theorem deck_symm {n : ℕ} {A B : Fin n → Fin n → Prop}
    (h : HaveSameDeck A B) : HaveSameDeck B A := by
  obtain ⟨f, cards⟩ := h
  refine ⟨f.symm, fun v => ?_⟩
  obtain ⟨u, rfl⟩ := f.surjective v
  rw [f.symm_apply_apply]
  exact iso_symm (cards u)

/-- A missing shortcut on a directed two-edge path survives deletion
outside its three vertices and can therefore be read from the deck. -/
private theorem missing_shortcut_of_sameDeck {n : ℕ} (hn : 4 ≤ n)
    {A B : Fin n → Fin n → Prop} (hd : HaveSameDeck A B)
    (h : ∃ x y z, A x y ∧ A y z ∧ ¬ A x z) : ∃ x y z, B x y ∧ B y z ∧ ¬ B x z := by
  obtain ⟨x, y, z, hxy, hyz, hxz⟩ := h
  obtain ⟨v, vx, vy, vz⟩ := outside_three hn x y z
  let x' : {u : Fin n // u ≠ v} := ⟨x, vx.symm⟩
  let y' : {u : Fin n // u ≠ v} := ⟨y, vy.symm⟩
  let z' : {u : Fin n // u ≠ v} := ⟨z, vz.symm⟩
  obtain ⟨f, cards⟩ := hd
  obtain ⟨p, hp⟩ := cards v
  exact ⟨(p x').val, (p y').val, (p z').val, (hp x' y').1 hxy, (hp y' z').1 hyz,
    fun edge => hxz ((hp x' z').2 edge)⟩

/-- Strict orders without isolates whose underlying graph contains an induced
edge and an isolated third vertex. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∀ x y z, A x y → A y z → A x z) → (∀ x y z, B x y → B y z → B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ x y z, (¬ A x y ∧ ¬ A y x) ∧ (¬ A y z ∧ ¬ A z y) ∧ (A x z ∨ A z x)) →
    HaveSameDeck A B → Isomorphic A B

/-- Isolate-free DAGs with a missing shortcut and an underlying induced edge
with an isolated third vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ (A B : Fin n → Fin n → Prop),
    WellFounded A → WellFounded B →
    (∃ x y z, A x y ∧ A y z ∧ ¬ A x z) → (∃ x y z, B x y ∧ B y z ∧ ¬ B x z) →
    (∀ v, ∃ w, A v w ∨ A w v) → (∀ v, ∃ w, B v w ∨ B w v) →
    (∃ x y z, (¬ A x y ∧ ¬ A y x) ∧ (¬ A y z ∧ ¬ A z y) ∧ (A x z ∨ A z x)) →
    HaveSameDeck A B → Isomorphic A B

theorem main : H1 → H2 → type_of% @OMA.S_mo_105613.main := by
  intro orders paths n hn A B ha hb hd
  have wb := wellFounded_of_sameDeck (by omega) ha hb hd
  by_cases multipartite : Multipartite A
  · cases n with
    | zero => omega
    | succ m => exact reconstruct_multipartite (by omega) ha wb multipartite hd
  have forbidden : ∃ x y z, SamePart A x y ∧ SamePart A y z ∧ (A x z ∨ A z x) := by
    by_contra h
    apply multipartite
    intro x y z hxy hyz
    exact ⟨fun e => h ⟨x, y, z, hxy, hyz, Or.inl e⟩,
      fun e => h ⟨x, y, z, hxy, hyz, Or.inr e⟩⟩
  have hba := deck_symm hd
  by_cases ia : ∃ v, ∀ x, ¬ A v x ∧ ¬ A x v
  · obtain ⟨v, hv⟩ := ia
    exact reconstruct_isolated (by omega) ha.irrefl hb hd hv
  by_cases ib : ∃ v, ∀ x, ¬ B v x ∧ ¬ B x v
  · obtain ⟨v, hv⟩ := ib
    exact iso_symm (reconstruct_isolated (by omega) hb ha.irrefl hba hv)
  have incident {R : Fin n → Fin n → Prop} (h : ¬ ∃ v, ∀ x, ¬ R v x ∧ ¬ R x v) :
      ∀ v, ∃ x, R v x ∨ R x v := by
    intro v
    by_contra! hnone
    exact h ⟨v, hnone⟩
  by_cases shortA : ∃ x y z, A x y ∧ A y z ∧ ¬ A x z
  · exact paths n hn A B ha wb shortA (missing_shortcut_of_sameDeck (by omega) hd shortA)
      (incident ia) (incident ib) forbidden hd
  · have transitive {R : Fin n → Fin n → Prop} (h : ¬ ∃ x y z, R x y ∧ R y z ∧ ¬ R x z) :
        ∀ x y z, R x y → R y z → R x z := by
      intro x y z hxy hyz
      by_contra hxz
      exact h ⟨x, y, z, hxy, hyz, hxz⟩
    have shortB := fun h => shortA (missing_shortcut_of_sameDeck (by omega) hba h)
    exact orders n hn A B ha wb (transitive shortA) (transitive shortB)
      (incident ia) (incident ib) forbidden hd


end
end OMA.R_mo_105613_R2
