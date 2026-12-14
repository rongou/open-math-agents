import OMAReductions.R_mo_206188_R1_H2_R2

-- Credit: @longvvy
/-!
Choose a maximal normal B modulo which relative generation fails, and a
minimal normal extension A of B. A generating element modulo A can be
modified by any element of A. The maximal overgroups that obstruct such
a lift have distinct indices dividing [A : B]. Conversely [A : B] divides
the factorial of each such index, by the action on cosets.

There is at most one normal obstruction. For at most seventeen indices,
the factorial restriction and the overlaps with one chosen coset suffice.
We use the coset counting lemmas of the imported reduction.
-/

open OMA.R_mo_206188_R1_H2_R2
open OMA.R_mo_206188_R1_H2_R2.CosetCover
open OMA.R_mo_206188_R1_H2_R2.RelativeCyclic
open Finset
open scoped Classical

namespace RelativeLift

/-- After removing the coset of index p, a coset of coprime index d
loses exactly a fraction 1/p of its size. -/
private def cost (p d : ℕ) : ℚ :=
  1 / (d : ℚ) - if p.Coprime d then 1 / ((p : ℚ) * d) else 0

private def cutoff (m : ℕ) : ℕ := if m ≤ 6 then 72 else if m ≤ 10 then 43 else 27

/-- m = 11 groups together all minima at least eleven. In this case
p = 0 in the certificate means that we discard all overlap savings. -/
private def excess (m p d : ℕ) : ℚ :=
  if m ≤ d ∧ (m = 11 ∨ d ∣ m.factorial) ∧ (m = 6 → p = 6 → d ≠ 9) then
    max (cost p d - 1 / (cutoff m : ℚ)) 0
  else 0

private def passes (m p : ℕ) : Prop :=
  17 * (1 / (cutoff m : ℚ)) + ∑ d ∈ range (cutoff m), excess m p d < 1

private instance (m p : ℕ) : Decidable (passes m p) := by
  unfold passes
  infer_instance

private theorem check_small (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 10) : passes m m := by
  interval_cases m <;> decide +kernel

private theorem check_nine : passes 6 9 := by decide +kernel
private theorem check_large : passes 11 0 := by decide +kernel

/-- Charge every index a baseline 1/k, then sum the positive excesses
over *all* admissible indices below k. Larger indices cost at most 1/k. -/
private theorem sum_bound (D : Finset ℕ) (size : D.card ≤ 17) (m p : ℕ)
    (test : passes m p)
    (hD : ∀ d ∈ D, m ≤ d ∧ (m = 11 ∨ d ∣ m.factorial) ∧ (m = 6 → p = 6 → d ≠ 9)) :
    ∑ d ∈ D, cost p d < 1 := by
  let k := cutoff m
  have hk : 0 < k := by unfold k cutoff; split_ifs <;> decide
  have nonneg (d : ℕ) : 0 ≤ excess m p d := by
    unfold excess
    split
    · exact le_max_right _ _
    · exact le_rfl
  have each (d : ℕ) (hd : d ∈ D) :
      cost p d ≤ 1 / (k : ℚ) + if d < k then excess m p d else 0 := by
    split
    · rw [excess, if_pos (hD d hd)]
      exact sub_le_iff_le_add'.mp (le_max_left _ _)
    · rename_i h
      have le : (k : ℚ) ≤ d := by exact_mod_cast Nat.le_of_not_gt h
      rw [add_zero]
      refine le_trans ?_ (one_div_le_one_div_of_le (by positivity) le)
      unfold cost
      split <;> simp
      positivity
  have hsum : (∑ d ∈ D, if d < k then excess m p d else 0) ≤
      ∑ d ∈ range k, excess m p d := by
    rw [← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun d hd => mem_range.mpr (mem_filter.mp hd).2) (fun d _ _ => nonneg d)
  refine lt_of_le_of_lt (sum_le_sum each) ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_right (by exact_mod_cast size : (D.card : ℚ) ≤ 17)
      (by positivity : (0 : ℚ) ≤ 1 / (k : ℚ))) hsum) test

/-- Use the minimum index as the distinguished coset, except that for
minimum 6 we prefer 9 when present, to gain more coprime intersections. -/
private theorem choose_index (D : Finset ℕ) (hne : D.Nonempty) (size : D.card ≤ 17)
    (lo : ∀ d ∈ D, 2 ≤ d) (div : ∀ d ∈ D, ∀ e ∈ D, d ∣ e.factorial) :
    ∃ p ∈ D, ∑ d ∈ D, cost p d < 1 := by
  let m := D.min' hne
  have hm : m ∈ D := D.min'_mem _
  have least (d : ℕ) (hd : d ∈ D) : m ≤ d := D.min'_le _ hd
  by_cases small : m ≤ 10
  · by_cases special : m = 6 ∧ 9 ∈ D
    · refine ⟨9, special.2, sum_bound D size 6 9 check_nine ?_⟩
      intro d hd
      rw [← special.1]
      exact ⟨least d hd, Or.inr (div d hd m hm), by omega⟩
    · refine ⟨m, hm, sum_bound D size m m (check_small m (lo m hm) small) ?_⟩
      intro d hd
      exact ⟨least d hd, Or.inr (div d hd m hm), fun h _ e => special ⟨h, e ▸ hd⟩⟩
  · refine ⟨m, hm, lt_of_le_of_lt ?_ (sum_bound D size 11 0 check_large ?_)⟩
    · apply sum_le_sum
      intro d _
      simp only [cost, Nat.cast_zero, zero_mul, div_zero, ite_self, sub_zero]
      split <;> simp
      positivity
    · intro d hd
      have := least d hd
      exact ⟨by omega, Or.inl rfl, by omega⟩

/-- With these indices even the union of arbitrary right cosets misses a point. -/
private theorem avoid {G : Type} [Group G] [Fintype G]
    (D : Finset ℕ) (size : D.card ≤ 17) (lo : ∀ d ∈ D, 2 ≤ d)
    (div : ∀ d ∈ D, ∀ e ∈ D, d ∣ e.factorial)
    (K : ℕ → Subgroup G) (u : ℕ → G) (idx : ∀ d ∈ D, (K d).index = d) :
    ∃ z : G, ∀ d ∈ D, z * (u d)⁻¹ ∉ K d := by
  classical
  rcases D.eq_empty_or_nonempty with h | h
  · exact ⟨1, by simp [h]⟩
  obtain ⟨p, hp, cheap⟩ := choose_index D h size lo div
  let C (d : ℕ) := univ.filter (fun z : G => z * (u d)⁻¹ ∈ K d)
  let g := (Nat.card G : ℚ)
  have hpos : 0 < g := by
    unfold g
    exact_mod_cast (Nat.card_pos (α := G))
  have one (d : ℕ) (hd : d ∈ D) : ((C d).card : ℚ) = g / d := by
    exact (right_coset_card_ratio (K d) (u d)).trans (by rw [idx d hd])
  have loss (d : ℕ) (hd : d ∈ D) :
      ((C d).card : ℚ) - ((C p ∩ C d).card : ℚ) ≤ g * cost p d := by
    rw [one d hd, cost]
    split
    · rename_i cop
      have hc : (K p).index.Coprime (K d).index := by rwa [idx p hp, idx d hd]
      have inter : ((C p ∩ C d).card : ℚ) = g / ((p : ℚ) * d) := by
        simpa only [C, g, idx p hp, idx d hd, Nat.cast_mul] using
          right_coset_inter_card_ratio (K p) (K d) hc (u p) (u d)
      rw [inter, mul_sub, mul_one_div, mul_one_div]
    · rw [sub_zero, mul_one_div]
      exact sub_le_self _ (by positivity)
  let T := D.erase p
  have total : ((C p ∪ T.biUnion C).card : ℚ) + ∑ d ∈ T, ((C p ∩ C d).card : ℚ) ≤
      ((C p).card : ℚ) + ∑ d ∈ T, ((C d).card : ℚ) := by
    exact_mod_cast card_union_biUnion_add_star_le (C p) C T
  have saved : (∑ d ∈ T, (((C d).card : ℚ) - ((C p ∩ C d).card : ℚ))) ≤
      g * ∑ d ∈ T, cost p d := by
    rw [mul_sum]
    exact sum_le_sum fun d hd => loss d (mem_erase.mp hd).2
  rw [sum_sub_distrib] at saved
  have hpp : ¬ p.Coprime p := Nat.not_coprime_of_dvd_of_dvd (lo p hp) dvd_rfl dvd_rfl
  have base : ((C p).card : ℚ) = g * cost p p := by
    rw [one p hp, cost, if_neg hpp, sub_zero, mul_one_div]
  have strict : ((C p ∪ T.biUnion C).card : ℚ) < g := by
    have heq : (∑ d ∈ T, cost p d) + cost p p = ∑ d ∈ D, cost p d :=
      sum_erase_add D (cost p) hp
    rw [← heq] at cheap
    have hlt := mul_lt_mul_of_pos_left cheap hpos
    rw [mul_one, mul_add] at hlt
    linarith
  by_contra! hall
  have full : C p ∪ T.biUnion C = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨d, hd, hit⟩ := hall z
    have hz : z ∈ C d := mem_filter.mpr ⟨mem_univ _, hit⟩
    by_cases eq : d = p
    · exact mem_union_left _ (eq ▸ hz)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨d, mem_erase.mpr ⟨eq, hd⟩, hz⟩)
  simp [full, g, Nat.card_eq_fintype_card] at strict

variable {G : Type} [Group G] [Fintype G]

/-- A maximal subgroup M missing a chief factor A/B is a point stabilizer
in degree [G : M]. The action kernel intersects A in precisely B. -/
private theorem layer_index (B A M : Subgroup G) [B.Normal] [A.Normal] (hBA : B < A)
    (minimal : ∀ L : Subgroup G, L.Normal → B < L → L ≤ A → A ≤ L)
    (hBM : B ≤ M) (miss : ¬ A ≤ M) (maximal : IsCoatom M) :
    (M.subgroupOf A).index = M.index ∧
    M.index ∣ B.relIndex A ∧ B.relIndex A ∣ M.index.factorial ∧
    (M.Normal → M.index = B.relIndex A) := by
  have hsup : M ⊔ A = ⊤ :=
    maximal.2 _ (lt_of_le_of_ne le_sup_left (fun e => miss (sup_eq_left.mp e.symm)))
  have eq := relIndex_eq_index_of_normal_sup A M hsup
  have core : M.normalCore ⊓ A = B := by
    have below : B ≤ M.normalCore ⊓ A :=
      le_inf (Subgroup.normal_le_normalCore.mpr hBM) hBA.le
    rcases below.eq_or_lt with e | h
    · exact e.symm
    · exact False.elim (miss ((minimal _ (by infer_instance) h inf_le_right).trans
        (inf_le_left.trans M.normalCore_le)))
  have key : M.normalCore.relIndex A = B.relIndex A := by
    rw [← Subgroup.inf_relIndex_right, core]
  refine ⟨eq, ?_, ?_, ?_⟩
  · rw [← eq]
    exact Subgroup.relIndex_dvd_of_le_left A hBM
  · rw [← key]
    apply dvd_trans (Subgroup.relIndex_dvd_index_of_normal M.normalCore A)
    rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card,
      ← Nat.card_perm]
    exact Subgroup.card_subgroup_dvd_card _
  · intro hM
    rw [← key, M.normalCore_eq_self, eq]

/-- Lift a generator from H joined with A to H joined with B. -/
private theorem lift (H B A : Subgroup G) [B.Normal] [A.Normal] (hBA : B < A)
    (minimal : ∀ L : Subgroup G, L.Normal → B < L → L ≤ A → A ≤ L)
    (unique : ∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L)
    (few : (univ.filter (fun M : Subgroup G => IsCoatom M ∧ H ≤ M ∧ ¬ M.Normal)).card ≤ 16)
    (x : G) (hx : H ⊔ A ⊔ Subgroup.zpowers x = ⊤) :
    ∃ g : G, H ⊔ B ⊔ Subgroup.zpowers g = ⊤ := by
  classical
  let S := univ.filter fun M : Subgroup G =>
    IsCoatom M ∧ H ⊔ B ≤ M ∧ ∃ z : A, (z : G) * x ∈ M
  have mem (M : Subgroup G) :
      M ∈ S ↔ IsCoatom M ∧ H ⊔ B ≤ M ∧ ∃ z : A, (z : G) * x ∈ M := by simp [S]
  have above {M : Subgroup G} (hM : M ∈ S) : H ≤ M :=
    le_sup_left.trans ((mem M).mp hM).2.1
  have inj {M L : Subgroup G} (hM : M ∈ S) (hL : L ∈ S) (he : M.index = L.index) :
      M = L := index_injective_over H unique (above hM) (above hL) he
  have info (M : Subgroup G) (hM : M ∈ S) :
      (M.subgroupOf A).index = M.index ∧
      M.index ∣ B.relIndex A ∧ B.relIndex A ∣ M.index.factorial ∧
      (M.Normal → M.index = B.relIndex A) := by
    obtain ⟨maximal, h, z, hz⟩ := (mem M).mp hM
    apply layer_index B A M hBA minimal (le_sup_right.trans h) _ maximal
    intro ha
    have hxm : x ∈ M := by
      simpa [mul_assoc] using M.mul_mem (M.inv_mem (ha z.property)) hz
    apply maximal.ne_top
    apply top_unique
    rw [← hx]
    exact sup_le (sup_le (above hM) ha) (Subgroup.zpowers_le.mpr hxm)
  have normal : (S.filter (fun M => M.Normal)).card ≤ 1 := by
    apply card_le_one.mpr
    intro M hM L hL
    obtain ⟨hm, nm⟩ := mem_filter.mp hM
    obtain ⟨hl, nl⟩ := mem_filter.mp hL
    exact inj hm hl (((info M hm).2.2.2 nm).trans ((info L hl).2.2.2 nl).symm)
  have other : (S.filter (fun M => ¬ M.Normal)).card ≤ 16 := by
    refine le_trans (card_le_card ?_) few
    intro M hM
    obtain ⟨hm, nm⟩ := mem_filter.mp hM
    exact mem_filter.mpr ⟨mem_univ _, ((mem M).mp hm).1, above hm, nm⟩
  let D := S.image (fun M => M.index)
  have size : D.card ≤ 17 := by
    refine card_image_le.trans ?_
    have := card_filter_add_card_filter_not (s := S) (fun M => M.Normal)
    omega
  have lo (d : ℕ) (hd : d ∈ D) : 2 ≤ d := by
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hd
    have hn : M.index ≠ 1 := fun e => ((mem M).mp hm).1.ne_top (Subgroup.index_eq_one.mp e)
    have h0 : M.index ≠ 0 := M.index_ne_zero_of_finite
    omega
  have div (d : ℕ) (hd : d ∈ D) (e : ℕ) (he : e ∈ D) : d ∣ e.factorial := by
    obtain ⟨M, hm, rfl⟩ := mem_image.mp hd
    obtain ⟨L, hl, rfl⟩ := mem_image.mp he
    exact dvd_trans (info M hm).2.1 (info L hl).2.2.1
  have data (d : ℕ) : ∃ K : Subgroup A, ∃ u : A, d ∈ D →
      K.index = d ∧ ∀ M ∈ S, M.index = d → ∀ z : A,
        ((z : G) * x ∈ M ↔ z * u⁻¹ ∈ K) := by
    by_cases hd : d ∈ D
    · obtain ⟨M, hm, rfl⟩ := mem_image.mp hd
      obtain ⟨u, hu⟩ := ((mem M).mp hm).2.2
      refine ⟨M.subgroupOf A, u, fun _ => ⟨(info M hm).1, ?_⟩⟩
      intro L hl eq z
      have e := inj hl hm eq
      subst L
      change ((z : G) * x ∈ M ↔ (z : G) * (u : G)⁻¹ ∈ M)
      constructor
      · intro hz
        simpa [mul_inv_rev, mul_assoc] using M.mul_mem hz (M.inv_mem hu)
      · intro hz
        simpa [mul_assoc] using M.mul_mem hz hu
    · exact ⟨⊥, 1, fun h => (hd h).elim⟩
  choose K u hu using data
  obtain ⟨z, hz⟩ := avoid D size lo div K u (fun d hd => (hu d hd).1)
  refine ⟨(z : G) * x, ?_⟩
  rcases eq_top_or_exists_le_coatom (H ⊔ B ⊔ Subgroup.zpowers ((z : G) * x)) with
    h | ⟨M, hM, le⟩
  · exact h
  · have hit : (z : G) * x ∈ M := le (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))
    have hm := (mem M).mpr ⟨hM, le_sup_left.trans le, z, hit⟩
    have hd : M.index ∈ D := mem_image_of_mem _ hm
    exact (hz _ hd (((hu M.index hd).2 M hm rfl z).mp hit)).elim

end RelativeLift

theorem OMA.solution : OMA.R_mo_206188_R1_H2_R2.H1 := by
  classical
  intro G _ _ H _ unique bad count _
  let P (N : Subgroup G) := ∃ g : G, H ⊔ N ⊔ Subgroup.zpowers g = ⊤
  suffices P ⊥ by simpa [P] using this
  by_contra fail
  obtain ⟨B, hb⟩ := exists_maximal_of_wellFoundedGT
    (fun N : Subgroup G => N.Normal ∧ ¬ P N) ⟨⊥, inferInstance, fail⟩
  have bnorm : B.Normal := hb.1.1
  have proper : B < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro eq
    exact hb.1.2 ⟨1, by simp [eq]⟩
  obtain ⟨A, ha⟩ := exists_minimal_of_wellFoundedLT
    (fun N : Subgroup G => N.Normal ∧ B < N) ⟨⊤, inferInstance, proper⟩
  have anorm : A.Normal := ha.1.1
  have good : P A := by
    by_contra f
    exact ha.1.2.not_ge (hb.2 ⟨anorm, f⟩ ha.1.2.le)
  obtain ⟨x, hx⟩ := good
  exact hb.1.2 (RelativeLift.lift H B A ha.1.2
    (fun _ hn hlt le => ha.2 ⟨hn, hlt⟩ le) unique count.le x hx)
