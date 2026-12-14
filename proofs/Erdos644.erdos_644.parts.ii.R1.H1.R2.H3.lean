import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R2
import Mathlib

/-!
For positive rank `k`, the transversal bound for subfamilies of at most six edges lies
between `k` and `2 * ((k + 1) / 2)`. These bounds give the asymptotic case of the exact result
of Erdős, Fon-Der-Flaass, Kostochka and Tuza (*Small transversals in uniform hypergraphs*, 1992).
-/

open Finset Filter Asymptotics

/-- Double counting the misses gives a vertex missing at most two edges. The remaining
edges have a common point by the complement-union argument from
`proofs/Erdos644.erdos_644.parts.ii.R1.H2.lean` (@BAIPIAOKER). -/
private lemma six_small {k : ℕ} (hk : 0 < k) (E : Finset (Finset (Fin (2 * k - 1))))
    (hu : ∀ e ∈ E, e.card = k) (hE : E.card ≤ 6) :
    (E : Set (Finset (Fin (2 * k - 1)))).HasFiniteTransversal 2 := by
  classical
  let misses (v : Fin (2 * k - 1)) := E.filter (fun e => v ∉ e)
  have hcompl (e) (he : e ∈ E) : (eᶜ).card = k - 1 := by
    rw [card_compl, Fintype.card_fin, hu e he]
    omega
  have hsum : (∑ v, (misses v).card) = E.card * (k - 1) := by
    calc
      _ = ∑ v : Fin (2 * k - 1), ∑ e ∈ E, (if v ∉ e then 1 else 0) := by
        simp only [misses, card_filter]
      _ = ∑ e ∈ E, ∑ v : Fin (2 * k - 1), (if v ∉ e then 1 else 0) := sum_comm
      _ = ∑ _e ∈ E, (k - 1) := by
        refine sum_congr rfl fun e he => ?_
        rw [← card_filter]
        have hfilter : univ.filter (fun v => v ∉ e) = eᶜ := by ext v; simp
        rw [hfilter, hcompl e he]
      _ = _ := by simp [smul_eq_mul]
  obtain ⟨v, hv⟩ : ∃ v, (misses v).card ≤ 2 := by
    by_contra! h
    have hlow : (2 * k - 1) * 3 ≤ ∑ v, (misses v).card := by
      calc
        _ = ∑ _v : Fin (2 * k - 1), (3 : ℕ) := by simp [smul_eq_mul]
        _ ≤ _ := sum_le_sum fun v _ => h v
    have hhigh := Nat.mul_le_mul_right (k - 1) hE
    rw [hsum] at hlow
    omega
  have hcard : ((misses v).biUnion fun e => eᶜ).card < (univ : Finset (Fin (2 * k - 1))).card := by
    calc
      _ ≤ ∑ e ∈ misses v, (eᶜ).card := card_biUnion_le
      _ = ∑ _e ∈ misses v, (k - 1) :=
        sum_congr rfl fun e he => hcompl e (mem_filter.mp he).1
      _ = (misses v).card * (k - 1) := by simp [smul_eq_mul]
      _ ≤ 2 * (k - 1) := Nat.mul_le_mul_right _ hv
      _ < _ := by simp; omega
  obtain ⟨w, _, hw⟩ := exists_mem_notMem_of_card_lt_card hcard
  refine ⟨{v, w}, card_le_two, ?_⟩
  intro e he
  by_cases hve : v ∈ e
  · exact ⟨v, by simp, hve⟩
  · refine ⟨w, by simp, ?_⟩
    by_contra hwe
    exact hw (mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hve⟩, mem_compl.mpr hwe⟩)

/-- The complete `k`-uniform family on `2 * k - 1` vertices needs at least `k` points. -/
private lemma six_lower {k : ℕ} (hk : 0 < k) :
    (k : ℕ∞) ≤ Hypergraph.subfamilyTransversalBound k 6 2 := by
  classical
  unfold Hypergraph.subfamilyTransversalBound
  refine le_iInf₂ fun b hb => ?_
  let F : Set (Finset (Fin (2 * k - 1))) := {e | e.card = k}
  obtain ⟨S, hS, hhit⟩ := hb _ F (fun _ he => he)
    (fun E hEF hE => six_small hk E (fun _ he => hEF he) hE)
  suffices k ≤ b by exact_mod_cast this
  by_contra! h
  have hsize : k ≤ Sᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨e, he, hek⟩ := exists_subset_card_eq hsize
  obtain ⟨v, hv, hve⟩ := hhit e hek
  exact (mem_compl.mp (he hve)) hv

/-- Split each of two disjoint edges into two parts of size at most `m`. Any two-point
transversal must choose one point in each edge. An edge disjoint from each union of two
halves rules out all four possibilities. -/
private lemma six_cover {V : Type} {m : ℕ} {F : Set (Finset V)}
    (hu : ∀ e ∈ F, e.card ≤ 2 * m)
    (hl : ∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F →
      E.card ≤ 6 → (E : Set (Finset V)).HasFiniteTransversal 2) :
    F.HasFiniteTransversal (2 * m) := by
  classical
  by_cases hempty : F = ∅
  · subst F
    exact ⟨∅, by simp, by simp⟩
  by_contra hF
  have avoid (T : Finset V) (hT : T.card ≤ 2 * m) : ∃ e ∈ F, Disjoint T e := by
    by_contra! h
    exact hF ⟨T, hT, fun e he => not_disjoint_iff.mp (h e he)⟩
  obtain ⟨A, hA⟩ := Set.nonempty_iff_ne_empty.mpr hempty
  obtain ⟨B, hB, hAB⟩ := avoid A (hu A hA)
  have split (e : Finset V) (he : e ∈ F) : ∃ t, t.card ≤ m ∧ (e \ t).card ≤ m := by
    by_cases h : e.card ≤ m
    · exact ⟨e, h, by simp⟩
    obtain ⟨t, hte, ht⟩ := exists_subset_card_eq (show m ≤ e.card by omega)
    refine ⟨t, ht.le, ?_⟩
    have hcard := hu e he
    rw [card_sdiff_of_subset hte, ht]
    omega
  obtain ⟨A₀, hA₀, hA₁⟩ := split A hA
  obtain ⟨B₀, hB₀, hB₁⟩ := split B hB
  let A₁ := A \ A₀
  let B₁ := B \ B₀
  have small_union {s t : Finset V} (hs : s.card ≤ m) (ht : t.card ≤ m) :
      (s ∪ t).card ≤ 2 * m := (card_union_le s t).trans (by omega)
  obtain ⟨E₀₀, hE₀₀, hd₀₀⟩ := avoid (A₀ ∪ B₀) (small_union hA₀ hB₀)
  obtain ⟨E₀₁, hE₀₁, hd₀₁⟩ := avoid (A₀ ∪ B₁) (small_union hA₀ hB₁)
  obtain ⟨E₁₀, hE₁₀, hd₁₀⟩ := avoid (A₁ ∪ B₀) (small_union hA₁ hB₀)
  obtain ⟨E₁₁, hE₁₁, hd₁₁⟩ := avoid (A₁ ∪ B₁) (small_union hA₁ hB₁)
  let sample : Finset (Finset V) := {A, B, E₀₀, E₀₁, E₁₀, E₁₁}
  have hsample : (sample : Set (Finset V)) ⊆ F := by
    simp [sample, Set.insert_subset_iff, hA, hB, hE₀₀, hE₀₁, hE₁₀, hE₁₁]
  obtain ⟨S, hS, hhit⟩ := hl sample hsample card_le_six
  obtain ⟨x, hxS, hxA⟩ := hhit A (by simp [sample])
  obtain ⟨y, hyS, hyB⟩ := hhit B (by simp [sample])
  have hxy : x ≠ y := fun h => disjoint_left.mp hAB hxA (h.symm ▸ hyB)
  have hpair : ({x, y} : Finset V) ⊆ S := by
    simpa only [insert_subset_iff, singleton_subset_iff] using And.intro hxS hyS
  have hSeq : S = {x, y} := (eq_of_subset_of_card_le hpair (by simpa [hxy] using hS)).symm
  have misses {T e : Finset V} (he : e ∈ sample) (hd : Disjoint T e)
      (hx : x ∈ T) (hy : y ∈ T) : False := by
    obtain ⟨z, hzS, hze⟩ := hhit e he
    have hz : z = x ∨ z = y := by simpa [hSeq] using hzS
    exact disjoint_left.mp hd (hz.elim (fun h => h.symm ▸ hx) (fun h => h.symm ▸ hy)) hze
  by_cases hx : x ∈ A₀ <;> by_cases hy : y ∈ B₀
  · exact misses (by simp [sample]) hd₀₀ (mem_union_left _ hx) (mem_union_right _ hy)
  · exact misses (by simp [sample]) hd₀₁ (mem_union_left _ hx)
      (mem_union_right _ (mem_sdiff.mpr ⟨hyB, hy⟩))
  · exact misses (by simp [sample]) hd₁₀ (mem_union_left _ (mem_sdiff.mpr ⟨hxA, hx⟩))
      (mem_union_right _ hy)
  · exact misses (by simp [sample]) hd₁₁ (mem_union_left _ (mem_sdiff.mpr ⟨hxA, hx⟩))
      (mem_union_right _ (mem_sdiff.mpr ⟨hyB, hy⟩))

private lemma six_upper (k : ℕ) :
    Hypergraph.subfamilyTransversalBound k 6 2 ≤ ((2 * ((k + 1) / 2) : ℕ) : ℕ∞) := by
  unfold Hypergraph.subfamilyTransversalBound
  refine iInf₂_le _ ?_
  intro V F hu hl
  exact six_cover (fun e he => by rw [hu e he]; omega) hl

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R2.H3 := by
  unfold R_Erdos644_erdos_644_parts_ii_R1_H1_R2.H3 IsEquivalent
  simp only [one_mul]
  have hsmall : (fun _ : ℕ => (1 : ℝ)) =o[atTop] (fun k : ℕ => (k : ℝ)) := by
    refine (isLittleO_one_left_iff ℝ).2 ?_
    simpa only [Real.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
  refine (IsBigOWith.of_bound (c := 1) ?_).isBigO.trans_isLittleO hsmall
  filter_upwards [eventually_gt_atTop 0] with k hk
  have hupper : Hypergraph.subfamilyTransversalBound k 6 2 ≤ ((k + 1 : ℕ) : ℕ∞) :=
    (six_upper k).trans (by exact_mod_cast (show 2 * ((k + 1) / 2) ≤ k + 1 by omega))
  have hfinite := (hupper.trans_lt (ENat.natCast_lt_top _)).ne
  have hlow : k ≤ (Hypergraph.subfamilyTransversalBound k 6 2).toNat := by
    simpa only [ENat.toNat_natCast] using ENat.toNat_le_toNat (six_lower hk) hfinite
  have hhigh := ENat.toNat_le_of_le_natCast hupper
  have hlo : (k : ℝ) ≤ ((Hypergraph.subfamilyTransversalBound k 6 2).toNat : ℝ) := by
    exact_mod_cast hlow
  have hhi : ((Hypergraph.subfamilyTransversalBound k 6 2).toNat : ℝ) ≤ (k : ℝ) + 1 := by
    exact_mod_cast hhigh
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_one, mul_one, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith
