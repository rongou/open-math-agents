import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2

/-! A finite averaging proof for cuts separating pairs of divisibility witnesses. -/

open Finset

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R2_H1_R2.H1 := by
  classical
  intro s t f _
  let T := t.filter (fun p => 2 ≤ (s.filter (fun q => p ∣ f q)).card)
  let hit := fun (u : Finset ℕ) (p : ℕ) =>
    p ∣ Nat.gcd (∏ q ∈ u, f q) (∏ q ∈ s \ u, f q)
  have half (p : ℕ) (hp : p ∈ T) :
      s.powerset.card ≤ 2 * (s.powerset.filter (fun u => hit u p)).card := by
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (mem_filter.mp hp).2
    obtain ⟨has, hda⟩ := mem_filter.mp ha
    obtain ⟨hbs, hdb⟩ := mem_filter.mp hb
    let cut := fun v : Finset ℕ => if b ∈ v then v else insert a v
    have props (v : Finset ℕ) (hv : v ∈ (s.erase a).powerset) :
        v ⊆ s ∧ a ∉ v := by
      have h := mem_powerset.mp hv
      exact ⟨h.trans (erase_subset _ _), fun ha => notMem_erase a s (h ha)⟩
    have bound : (s.erase a).powerset.card ≤
        (s.powerset.filter (fun u => hit u p)).card := by
      apply card_le_card_of_injOn cut
      · intro v hv
        obtain ⟨hvs, hav⟩ := props v hv
        by_cases h : b ∈ v
        · simp only [cut, if_pos h]
          exact mem_filter.mpr ⟨mem_powerset.mpr hvs, Nat.dvd_gcd
            (hdb.trans (dvd_prod_of_mem f h))
            (hda.trans (dvd_prod_of_mem f (mem_sdiff.mpr ⟨has, hav⟩)))⟩
        · simp only [cut, if_neg h]
          exact mem_filter.mpr ⟨mem_powerset.mpr (insert_subset has hvs), Nat.dvd_gcd
            (hda.trans (dvd_prod_of_mem f (mem_insert_self a v)))
            (hdb.trans (dvd_prod_of_mem f (mem_sdiff.mpr
              ⟨hbs, by simp [hab.symm, h]⟩)))⟩
      · have recover (v : Finset ℕ) (hv : v ∈ (s.erase a).powerset) :
            (cut v).erase a = v := by
          have hav := (props v hv).2
          by_cases h : b ∈ v <;> simp [cut, h, hav]
        intro v hv w hw he
        rw [← recover v hv, ← recover w hw, he]
    have hc : s.powerset.card = 2 * (s.erase a).powerset.card := by
      simp only [card_powerset]
      rw [← card_erase_add_one has, pow_succ, mul_comm]
    omega
  by_contra! hn
  have bad (u : Finset ℕ) (hu : u ∈ s.powerset) :
      2 * (T.filter (hit u)).card < T.card := by
    apply lt_of_le_of_lt _ (hn u (mem_powerset.mp hu))
    exact Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter _ (filter_subset _ _)))
  have upper := sum_lt_sum_of_nonempty (s := s.powerset)
    (show s.powerset.Nonempty from ⟨∅, by simp⟩) bad
  have lower := sum_le_sum half
  simp only [sum_const, smul_eq_mul, ← mul_sum] at upper lower
  simp_rw [card_filter] at upper lower
  rw [sum_comm] at upper
  rw [Nat.mul_comm T.card s.powerset.card] at lower
  omega
