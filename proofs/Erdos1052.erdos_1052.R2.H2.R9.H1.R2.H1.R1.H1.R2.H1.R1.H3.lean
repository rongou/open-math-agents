import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H1.R2.H1.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R9.H1.R2.H1.R1.H1.R2.H1.R1
-- Credit: @shayan621993
-- H3 := ∀ (c B : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime ∧ Odd p) →     (∀ p ∈ S, ∀ r ∈ (1+p).primeFactors, Odd r → r ∣ c ∨ r ∈ S) →     (∀ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ S → A.image f ⊆ S →       Disjoint A (A.image f) → Set.InjOn f A →       (∀ p ∈ A, f p ∣ 1+p) → A.card ≤ B) →     ∃ T : Finset ℕ, T.card ≤ c.primeFactors.card + 4*B ∧       (∀ r ∈ T, r.Prime ∧ Odd r) ∧       ∀ p ∈ S, (∃ r ∈ (1+p).primeFactors, Odd r) → ∃ r ∈ T, r ∣ 1+p
namespace OMA.P_Erdos1052_H3

/- Proof idea: take a maximal family A of disjoint pairs p, g p (g p in S dividing 1+p).
Then card A <= B. T = odd primes of c, A, g A and g of g A cover every p. -/
theorem h3_aux (c B : ℕ) (S : Finset ℕ) (hc : 0 < c) (hS : ∀ p ∈ S, p.Prime ∧ Odd p)
    (hsupp : ∀ p ∈ S, ∀ r ∈ (1+p).primeFactors, Odd r → r ∣ c ∨ r ∈ S)
    (hmatch : ∀ (A : Finset ℕ) (f : ℕ → ℕ), A ⊆ S → A.image f ⊆ S →
      Disjoint A (A.image f) → Set.InjOn f A →
      (∀ p ∈ A, f p ∣ 1+p) → A.card ≤ B) :
    ∃ T : Finset ℕ, T.card ≤ c.primeFactors.card + 4*B ∧
      (∀ r ∈ T, r.Prime ∧ Odd r) ∧
      ∀ p ∈ S, (∃ r ∈ (1+p).primeFactors, Odd r) → ∃ r ∈ T, r ∣ 1+p := by
  classical
  let P : ℕ → Prop := fun p => ∃ r ∈ S, r ∣ 1 + p
  let g : ℕ → ℕ := fun p => if h : P p then h.choose else 0
  have hg : ∀ p, P p → g p ∈ S ∧ g p ∣ 1 + p := by
    intro p hp
    have := hp.choose_spec
    simp only [g, dif_pos hp]
    exact this
  have hgne : ∀ p ∈ S.filter P, g p ≠ p := by
    intro p hp heq
    rw [Finset.mem_filter] at hp
    have h1 := (hg p hp.2).2
    rw [heq, add_comm] at h1
    have h2 : p ∣ 1 := (Nat.dvd_add_right (dvd_refl p)).mp h1
    exact (hS p hp.1).1.one_lt.ne' (Nat.dvd_one.mp h2)
  obtain ⟨A, hAmem, hAmax⟩ := Finset.exists_max_image
    ((S.filter P).powerset.filter (fun A : Finset ℕ => Disjoint A (A.image g) ∧ Set.InjOn g A))
    Finset.card ⟨∅, by simp⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hAmem
  obtain ⟨hAS', hAdisj, hAinj⟩ := hAmem
  have hAS : A ⊆ S := hAS'.trans (Finset.filter_subset _ _)
  have himg : A.image g ⊆ S := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact (hg p (Finset.mem_filter.mp (hAS' hp)).2).1
  have hcard : A.card ≤ B := hmatch A g hAS himg hAdisj hAinj
    (fun p hp => (hg p (Finset.mem_filter.mp (hAS' hp)).2).2)
  have hmax : ∀ q ∈ S.filter P, q ∉ A → q ∉ A.image g → g q ∉ A → g q ∉ A.image g → False := by
    intro q hq h1 h2 h3 h4
    have hgood : insert q A ∈ (S.filter P).powerset.filter
        (fun A : Finset ℕ => Disjoint A (A.image g) ∧ Set.InjOn g A) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hq hAS', ?_, ?_⟩
      · rw [Finset.image_insert, Finset.disjoint_insert_left, Finset.disjoint_insert_right]
        refine ⟨?_, h3, hAdisj⟩
        simp only [Finset.mem_insert, not_or]
        exact ⟨(hgne q hq).symm, h2⟩
      · rw [Finset.coe_insert, Set.injOn_insert (by exact_mod_cast h1)]
        refine ⟨hAinj, ?_⟩
        rintro ⟨x, hx, hgx⟩
        exact h4 (Finset.mem_image.mpr ⟨x, hx, hgx⟩)
    have h5 := hAmax _ hgood
    have h6 := Finset.card_lt_card (Finset.ssubset_insert h1)
    omega
  refine ⟨c.primeFactors.filter Odd ∪ (A ∪ (A.image g ∪
    ((A.image g).filter (· ∈ S.filter P)).image g)), ?_, ?_, ?_⟩
  · have e0 := Finset.card_union_le (c.primeFactors.filter Odd) (A ∪ (A.image g ∪
      ((A.image g).filter (· ∈ S.filter P)).image g))
    have e0' := Finset.card_union_le A (A.image g ∪
      ((A.image g).filter (· ∈ S.filter P)).image g)
    have e0'' := Finset.card_union_le (A.image g)
      (((A.image g).filter (· ∈ S.filter P)).image g)
    have e1 : (c.primeFactors.filter Odd).card ≤ c.primeFactors.card := Finset.card_filter_le _ _
    have e2 : (A.image g).card ≤ A.card := Finset.card_image_le
    have e3 : (((A.image g).filter (· ∈ S.filter P)).image g).card ≤
        ((A.image g).filter (· ∈ S.filter P)).card := Finset.card_image_le
    have e4 : ((A.image g).filter (· ∈ S.filter P)).card ≤ (A.image g).card :=
      Finset.card_filter_le _ _
    omega
  · intro r hr
    simp only [Finset.mem_union] at hr
    rcases hr with hr | hr | hr | hr
    · rw [Finset.mem_filter] at hr
      exact ⟨Nat.prime_of_mem_primeFactors hr.1, hr.2⟩
    · exact hS r (hAS hr)
    · exact hS r (himg hr)
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_filter] at hx
      exact hS _ (hg x (Finset.mem_filter.mp hx.2).2).1
  · rintro p hp ⟨r, hr, hodd⟩
    have hrp := Nat.dvd_of_mem_primeFactors hr
    rcases hsupp p hp r hr hodd with hrc | hrS
    · refine ⟨r, Finset.mem_union_left _ ?_, hrp⟩
      rw [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_of_mem_primeFactors hr, hrc, hc.ne'⟩, hodd⟩
    · have hpS' : p ∈ S.filter P := Finset.mem_filter.mpr ⟨hp, r, hrS, hrp⟩
      have hgp := (hg p (Finset.mem_filter.mp hpS').2).2
      by_cases h1 : p ∈ A
      · exact ⟨g p, Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem g h1))), hgp⟩
      by_cases h2 : p ∈ A.image g
      · exact ⟨g p, Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem g
            (Finset.mem_filter.mpr ⟨h2, hpS'⟩)))), hgp⟩
      by_cases h3 : g p ∈ A
      · exact ⟨g p, Finset.mem_union_right _ (Finset.mem_union_left _ h3), hgp⟩
      by_cases h4 : g p ∈ A.image g
      · exact ⟨g p, Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ h4)), hgp⟩
      exact (hmax p hpS' h1 h2 h3 h4).elim

end OMA.P_Erdos1052_H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H1_R2_H1_R1_H1_R2_H1_R1.H3 :=
  fun c B S hc hS hsupp hmatch => OMA.P_Erdos1052_H3.h3_aux c B S hc hS hsupp hmatch
