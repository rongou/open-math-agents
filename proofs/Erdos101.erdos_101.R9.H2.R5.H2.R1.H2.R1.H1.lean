import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H2_R1

open scoped Classical

namespace OMA.E101H1Aux

theorem par (a b : Fin 3 → ℝ) (ha : a ≠ 0) (h01 : a 0 * b 1 = a 1 * b 0)
    (h02 : a 0 * b 2 = a 2 * b 0) (h12 : a 1 * b 2 = a 2 * b 1) : ∃ t : ℝ, b = t • a := by
  by_cases a0 : a 0 = 0
  · by_cases a1 : a 1 = 0
    · have a2 : a 2 ≠ 0 := by
        intro a2
        apply ha
        funext j
        fin_cases j <;> simp [a0, a1, a2]
      refine ⟨b 2 / a 2, ?_⟩
      have hb0 : b 0 = 0 := by
        have : a 2 * b 0 = 0 := by rw [← h02, a0]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h a2
        · exact h
      have hb1 : b 1 = 0 := by
        have : a 2 * b 1 = 0 := by rw [← h12, a1]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h a2
        · exact h
      funext j
      fin_cases j
      · simp [a0, hb0]
      · simp [a1, hb1]
      · simp; field_simp
    · refine ⟨b 1 / a 1, ?_⟩
      have hb0 : b 0 = 0 := by
        have : a 1 * b 0 = 0 := by rw [← h01, a0]; ring
        rcases mul_eq_zero.mp this with h | h
        · exact absurd h a1
        · exact h
      funext j
      fin_cases j
      · simp [a0, hb0]
      · simp; field_simp
      · simp; field_simp; linarith
  · refine ⟨b 0 / a 0, ?_⟩
    funext j
    fin_cases j
    · simp; field_simp
    · simp; field_simp; linarith
    · simp; field_simp; linarith

theorem key (v u w1 w2 : Fin 3 → ℝ) (hv : v ≠ 0) (hvu : ∀ t : ℝ, u ≠ t • v) (hw2 : w2 ≠ 0)
    (h1 : w1 0 * v 0 + w1 1 * v 1 + w1 2 * v 2 = 0)
    (h2 : w1 0 * u 0 + w1 1 * u 1 + w1 2 * u 2 = 0)
    (h3 : w2 0 * v 0 + w2 1 * v 1 + w2 2 * v 2 = 0)
    (h4 : w2 0 * u 0 + w2 1 * u 1 + w2 2 * u 2 = 0) : ∃ t : ℝ, w1 = t • w2 := by
  set d : Fin 3 → ℝ := ![w2 1 * w1 2 - w2 2 * w1 1, w2 2 * w1 0 - w2 0 * w1 2,
    w2 0 * w1 1 - w2 1 * w1 0] with hd
  by_cases hd0 : d = 0
  · have e0 : d 0 = 0 := by rw [hd0]; rfl
    have e1 : d 1 = 0 := by rw [hd0]; rfl
    have e2 : d 2 = 0 := by rw [hd0]; rfl
    simp [d] at e0 e1 e2
    exact par w2 w1 hw2 (by linarith) (by linarith) (by linarith)
  · exfalso
    have p0 : d 0 = w2 1 * w1 2 - w2 2 * w1 1 := rfl
    have p1 : d 1 = w2 2 * w1 0 - w2 0 * w1 2 := rfl
    have p2 : d 2 = w2 0 * w1 1 - w2 1 * w1 0 := rfl
    obtain ⟨s, hs⟩ := par d v hd0
      (by rw [p0, p1]; linear_combination w1 2 * h3 - w2 2 * h1)
      (by rw [p0, p2]; linear_combination -(w1 1 * h3) + w2 1 * h1)
      (by rw [p1, p2]; linear_combination w1 0 * h3 - w2 0 * h1)
    obtain ⟨r, hr⟩ := par d u hd0
      (by rw [p0, p1]; linear_combination w1 2 * h4 - w2 2 * h2)
      (by rw [p0, p2]; linear_combination -(w1 1 * h4) + w2 1 * h2)
      (by rw [p1, p2]; linear_combination w1 0 * h4 - w2 0 * h2)
    have hs0 : s ≠ 0 := by
      rintro rfl
      apply hv
      rw [hs]; simp
    apply hvu (r / s)
    rw [hr, hs, smul_smul]
    congr 1
    field_simp

end OMA.E101H1Aux

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H2_R1.H1 := by
  intro η hη V W hVpos hv hind hW hcap hWnz f g c hc hg hits hsize
  -- lines of W all of whose slabs are hit inside U
  let L : Finset (Fin 3 → ℝ) → Finset (Fin 3 → ℝ) := fun U => W.filter (fun w =>
    ∀ j : Fin 4, ∃ z ∈ U, w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
      c j.castSucc < f z / g z ∧ f z / g z < c j.succ)
  let deg : Finset (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℕ := fun U v =>
    ((L U).filter (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)).card
  have hpart : ∀ U ⊆ V, ∀ v ∈ U, ∀ i : Fin 4,
      ¬ (c i.castSucc < f v / g v ∧ f v / g v < c i.succ) →
      deg U v ≤ (U.filter (fun u => u ≠ v ∧ c i.castSucc < f u / g u ∧ f u / g u < c i.succ ∧
            ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧
              w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 ∧
              ∀ j : Fin 4, ∃ z ∈ U, w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
                c j.castSucc < f z / g z ∧ f z / g z < c j.succ)).card := by
    intro U hU v hvU i hout
    let F : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun w =>
      if h : ∃ z ∈ U, w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
        c i.castSucc < f z / g z ∧ f z / g z < c i.succ then h.choose else 0
    have hF : ∀ w ∈ L U, F w ∈ U ∧ w 0 * F w 0 + w 1 * F w 1 + w 2 * F w 2 = 0 ∧
        c i.castSucc < f (F w) / g (F w) ∧ f (F w) / g (F w) < c i.succ := by
      intro w hw
      have hex : ∃ z ∈ U, w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
          c i.castSucc < f z / g z ∧ f z / g z < c i.succ := (Finset.mem_filter.mp hw).2 i
      have := hex.choose_spec
      simp only [F, dif_pos hex]
      exact ⟨this.1, this.2⟩
    apply Finset.card_le_card_of_injOn F
    · intro w hw
      have hw' := Finset.mem_filter.mp hw
      have hwL := Finset.mem_filter.mp hw'.1
      obtain ⟨h1, h2, h3, h4⟩ := hF w hw'.1
      refine Finset.mem_filter.mpr ⟨h1, ?_, h3, h4, w, hWnz w hwL.1, hw'.2, h2, hwL.2⟩
      intro heq
      apply hout
      rw [← heq]
      exact ⟨h3, h4⟩
    · intro w1 hw1 w2 hw2 heq
      have hw1' := Finset.mem_filter.mp hw1
      have hw2' := Finset.mem_filter.mp hw2
      have hw1L := Finset.mem_filter.mp hw1'.1
      have hw2L := Finset.mem_filter.mp hw2'.1
      obtain ⟨a1, a2, a3, a4⟩ := hF w1 hw1'.1
      obtain ⟨b1, b2, b3, b4⟩ := hF w2 hw2'.1
      by_contra hne
      have hzv : F w1 ≠ v := by
        intro heq'
        apply hout
        rw [← heq']
        exact ⟨a3, a4⟩
      obtain ⟨t, ht⟩ := OMA.E101H1Aux.key v (F w1) w1 w2 (hv v (hU hvU))
        (hind (F w1) (hU a1) v (hU hvU) hzv) (hWnz w2 hw2L.1) hw1'.2 a2 hw2'.2
        (by rw [heq]; exact b2)
      exact hW w1 hw1L.1 w2 hw2L.1 hne t ht
  have main : ∀ k : ℕ, ∀ U ⊆ V, U.card = k → η * (V.card : ℝ) * U.card ≤ (L U).card →
      0 < (L U).card → ∃ U' ⊆ U, U'.Nonempty ∧ ∀ v ∈ U', ∀ i : Fin 4,
        ¬ (c i.castSucc < f v / g v ∧ f v / g v < c i.succ) →
        η * (V.card : ℝ) ≤ (U'.filter (fun u => u ≠ v ∧ c i.castSucc < f u / g u ∧
            f u / g u < c i.succ ∧
            ∃ w : Fin 3 → ℝ, w ≠ 0 ∧
              w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0 ∧
              w 0 * u 0 + w 1 * u 1 + w 2 * u 2 = 0 ∧
              ∀ j : Fin 4, ∃ z ∈ U', w 0 * z 0 + w 1 * z 1 + w 2 * z 2 = 0 ∧
                c j.castSucc < f z / g z ∧ f z / g z < c j.succ)).card := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro U hU hk hQ hpos
      by_cases hex : ∃ v ∈ U, (deg U v : ℝ) < η * V.card
      · obtain ⟨v, hvU, hlt⟩ := hex
        have hsub : (L U).filter (fun w => ¬ (w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)) ⊆
            L (U.erase v) := by
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          have hwL := Finset.mem_filter.mp hw'.1
          refine Finset.mem_filter.mpr ⟨hwL.1, ?_⟩
          intro j
          obtain ⟨z, hz, hz1, hz2⟩ := hwL.2 j
          refine ⟨z, Finset.mem_erase.mpr ⟨?_, hz⟩, hz1, hz2⟩
          rintro rfl
          exact hw'.2 hz1
        have hsplit := Finset.card_filter_add_card_filter_not
          (s := L U) (fun w => w 0 * v 0 + w 1 * v 1 + w 2 * v 2 = 0)
        have hc1 := Finset.card_le_card hsub
        have hce := Finset.card_erase_of_mem hvU
        have hUpos : 0 < U.card := Finset.card_pos.mpr ⟨v, hvU⟩
        have hR : ((L U).card : ℝ) ≤ deg U v + (L (U.erase v)).card := by
          have : (L U).card ≤ deg U v + (L (U.erase v)).card := by
            simp only [deg]; omega
          exact_mod_cast this
        have hcR : ((U.erase v).card : ℝ) = U.card - 1 := by
          rw [hce]; push_cast [Nat.one_le_iff_ne_zero.mpr hUpos.ne']; ring
        have hQ' : η * (V.card : ℝ) * (U.erase v).card < (L (U.erase v)).card := by
          rw [hcR]; nlinarith
        have hnn : 0 ≤ η * (V.card : ℝ) * (U.erase v).card := by positivity
        obtain ⟨U', hU', hne, hgood⟩ := ih (U.erase v).card (by omega) (U.erase v)
          ((Finset.erase_subset v U).trans hU) rfl hQ'.le
          (by exact_mod_cast (lt_of_le_of_lt hnn hQ'))
        exact ⟨U', hU'.trans (Finset.erase_subset v U), hne, hgood⟩
      · push Not at hex
        refine ⟨U, le_refl U, ?_, ?_⟩
        · obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
          obtain ⟨z, hz, -⟩ := (Finset.mem_filter.mp hw).2 0
          exact ⟨z, hz⟩
        · intro v hvU i hout
          have h1 := hex v hvU
          have h2 := hpart U hU v hvU i hout
          exact h1.trans (by exact_mod_cast h2)
  have hLV : L V = W := by
    apply Finset.filter_true_of_mem
    intro w hw j
    obtain ⟨z, hz, h1, h2⟩ := hits w hw j
    exact ⟨z, hz, h1, h2⟩
  have hVr : (0 : ℝ) < V.card := by exact_mod_cast hVpos
  obtain ⟨U, hU, hne, hgood⟩ := main V.card V (le_refl V) rfl
    (by rw [hLV]; nlinarith)
    (by
      have : (0 : ℝ) < W.card := lt_of_lt_of_le (by positivity) hsize
      rw [hLV]; exact_mod_cast this)
  exact ⟨U, hU, hne, hgood⟩
