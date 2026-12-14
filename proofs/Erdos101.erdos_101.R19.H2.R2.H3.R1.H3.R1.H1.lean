import OMAReductions.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H3_R1

-- Step Erdos101.erdos_101.R19.H2.R2.H3.R1.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R19.H2.R2.H3.R1.H3.R1
-- H1 := with at most 3 sites per coordinate fibre, some pair of coordinate-injective classes
-- carries a 1/25 share of the relation.
-- Proof: the conflict graph (common first or second coordinate) has degree <= 4, so a greedy
-- induction colours T with 5 colours; each colour class is injective in both coordinates.
-- The 25 pairs of classes split the incidences of R x T; take the heaviest pair.

open EuclideanGeometry

namespace OMA.E101E1C

lemma color5 : ∀ (T : Finset ℝ²), (∀ (i : Fin 2) (u : ℝ), (T.filter (fun x => x i = u)).card ≤ 3) →
    ∃ c : ℝ² → Fin 5, ∀ x ∈ T, ∀ y ∈ T, x ≠ y → (x 0 = y 0 ∨ x 1 = y 1) → c x ≠ c y := by
  classical
  intro T
  induction T using Finset.induction_on with
  | empty => intro _; exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    intro h
    have hs : ∀ (i : Fin 2) (u : ℝ), (s.filter (fun x => x i = u)).card ≤ 3 := fun i u =>
      (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert a s))).trans (h i u)
    obtain ⟨c, hc⟩ := ih hs
    have hfib : ∀ i : Fin 2, (s.filter (fun x => x i = a i)).card ≤ 2 := by
      intro i
      have h1 := h i (a i)
      rw [Finset.filter_insert, if_pos rfl,
        Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.1 hm).1)] at h1
      omega
    let N := (s.filter (fun x => x 0 = a 0)) ∪ (s.filter (fun x => x 1 = a 1))
    have hN : (N.image c).card ≤ 4 := by
      have h0 := hfib 0
      have h1 := hfib 1
      exact Finset.card_image_le.trans ((Finset.card_union_le _ _).trans (by omega))
    have hk : ∃ k : Fin 5, k ∉ N.image c := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have hsub : (Finset.univ : Finset (Fin 5)) ⊆ N.image c := fun k _ => hall k
      have := Finset.card_le_card hsub
      simp only [Finset.card_univ, Fintype.card_fin] at this
      omega
    obtain ⟨k, hk⟩ := hk
    refine ⟨Function.update c a k, ?_⟩
    intro x hx y hy hxy hcon
    rw [Finset.mem_insert] at hx hy
    have key : ∀ z ∈ s, (a 0 = z 0 ∨ a 1 = z 1) → k ≠ c z := by
      intro z hz hcz hkz
      apply hk
      rw [hkz]
      apply Finset.mem_image_of_mem
      rcases hcz with h0 | h1
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hz, h0.symm⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hz, h1.symm⟩)
    have hzne : ∀ z ∈ s, z ≠ a := fun z hz hza => ha (hza ▸ hz)
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact absurd (hx.trans hy.symm) hxy
    · rw [hx] at hcon ⊢
      rw [Function.update_self, Function.update_of_ne (hzne y hy)]
      exact key y hy hcon
    · rw [hy] at hcon ⊢
      rw [Function.update_self, Function.update_of_ne (hzne x hx)]
      exact fun h => key x hx (hcon.imp Eq.symm Eq.symm) h.symm
    · rw [Function.update_of_ne (hzne x hx), Function.update_of_ne (hzne y hy)]
      exact hc x hx y hy hxy hcon

end OMA.E101E1C

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R19_H2_R2_H3_R1_H3_R1.H1 := by
  classical
  intro T R hRT hT P _ d hd
  obtain ⟨c, hc⟩ := OMA.E101E1C.color5 T hT
  have hinj : ∀ (S : Finset ℝ²), S ⊆ T → ∀ k, ∀ i : Fin 2,
      Set.InjOn (fun x : ℝ² => x i) ((S.filter (fun x => c x = k) : Finset ℝ²) : Set ℝ²) := by
    intro S hS k i x hx y hy hxy
    simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy hxy
    by_contra hne
    refine hc x (hS hx.1) y (hS hy.1) hne ?_ (hx.2.trans hy.2.symm)
    fin_cases i
    · left; exact hxy
    · right; exact hxy
  let e : Fin 5 × Fin 5 → ℕ := fun ab =>
    (((R.filter (fun x => c x = ab.1)) ×ˢ (T.filter (fun x => c x = ab.2))).filter
      (fun e => P e.1 e.2)).card
  have htot : ((R ×ˢ T).filter (fun e => P e.1 e.2)).card = ∑ ab, e ab := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun z : ℝ² × ℝ² => (c z.1, c z.2))
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun ab _ => ?_
    congr 1
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_product, Prod.ext_iff]
    tauto
  have hsum : d * R.card ≤ (((R ×ˢ T).filter (fun e => P e.1 e.2)).card : ℝ) := by
    have h1 : ((R ×ˢ T).filter (fun e => P e.1 e.2)).card = ∑ z ∈ R, (T.filter (P z)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
    rw [h1]; push_cast
    calc d * R.card = ∑ z ∈ R, d := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun z hz => hd z hz
  rw [htot] at hsum
  push_cast at hsum
  have hex : ∃ ab ∈ (Finset.univ : Finset (Fin 5 × Fin 5)), d * R.card / 25 ≤ (e ab : ℝ) := by
    apply Finset.exists_le_of_sum_le Finset.univ_nonempty
    have h25 : (Finset.univ : Finset (Fin 5 × Fin 5)).card = 25 := by simp
    rw [Finset.sum_const, h25, nsmul_eq_mul]
    push_cast
    linarith
  obtain ⟨⟨a, b⟩, -, hab⟩ := hex
  refine ⟨R.filter (fun x => c x = a), Finset.filter_subset _ _,
    T.filter (fun x => c x = b), Finset.filter_subset _ _,
    fun i => hinj R hRT a i, fun i => hinj T subset_rfl b i, ?_⟩
  simp only [e] at hab
  linarith
