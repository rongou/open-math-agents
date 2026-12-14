import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R1

namespace OMA.Gap1052

lemma prod_ge_one (s : Multiset ℕ) (hs : ∀ x ∈ s, 0 < x) :
    1 ≤ (s.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    have h1 := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have h2 : (1 : ℝ) ≤ 1 + 1 / (a : ℝ) := by
      have : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
      linarith
    nlinarith

lemma prod_le_pow (M : ℕ) (hM : 0 < M) (s : Multiset ℕ) (hs : ∀ x ∈ s, M ≤ x) :
    (s.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod ≤ (1 + 1 / (M : ℝ)) ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
    have h1 := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx))
    have ha := hs a (Multiset.mem_cons_self a t)
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h2 : 1 / (a : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le hMr (by exact_mod_cast ha)
    have h3 : (0 : ℝ) ≤ 1 / (a : ℝ) := by positivity
    have h4 : 0 ≤ (t.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod :=
      le_trans zero_le_one (prod_ge_one t (fun x hx => lt_of_lt_of_le hM (hs x (Multiset.mem_cons_of_mem hx))))
    rw [mul_comm ((1 + 1 / (M : ℝ)) ^ t.card)]
    exact mul_le_mul (by linarith) h1 h4 (by positivity)

lemma fin_min (M : ℕ) (f : ℕ → ℝ) (hf : ∀ x, 0 < f x) :
    ∃ δ > 0, ∀ x < M, δ ≤ f x := by
  induction M with
  | zero => exact ⟨1, one_pos, fun x hx => absurd hx (Nat.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨δ, hδ, h⟩ := ih
    refine ⟨min δ (f n), lt_min hδ (hf n), fun x hx => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h' | h'
    · exact (min_le_left _ _).trans (h x h')
    · subst h'; exact min_le_right _ _

lemma key (k : ℕ) : ∀ T : ℝ, ∃ δ > 0, ∀ s : Multiset ℕ, s.card ≤ k → (∀ x ∈ s, 0 < x) →
    (s.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod < T →
    (s.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod ≤ T - δ := by
  induction k with
  | zero =>
    intro T
    by_cases hT : T ≤ 1
    · refine ⟨1, one_pos, fun s _ hs hlt => ?_⟩
      have := prod_ge_one s hs
      linarith
    · push Not at hT
      refine ⟨T - 1, by linarith, fun s hc _ hlt => ?_⟩
      have : s = 0 := Multiset.card_eq_zero.mp (Nat.le_zero.mp hc)
      subst this
      simp
  | succ k ih =>
    intro T
    by_cases hT : T ≤ 1
    · refine ⟨1, one_pos, fun s _ hs hlt => ?_⟩
      have := prod_ge_one s hs
      linarith
    push Not at hT
    have hlim : Filter.Tendsto (fun n : ℕ => (1 + 1 / ((n : ℝ) + 1)) ^ (k + 1))
        Filter.atTop (nhds ((1 + 0) ^ (k + 1))) :=
      ((tendsto_one_div_add_atTop_nhds_zero_nat).const_add 1).pow (k + 1)
    simp only [add_zero, one_pow] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (show (1 : ℝ) < (1 + T) / 2 by linarith))).exists
    set M : ℕ := n + 1 with hMdef
    have hMpos : 0 < M := Nat.succ_pos n
    have hMb : (1 + 1 / (M : ℝ)) ^ (k + 1) < (1 + T) / 2 := by
      simpa [hMdef] using hn
    choose d hd hd' using fun x : ℕ => ih (T / (1 + 1 / (x : ℝ)))
    obtain ⟨δ1, hδ1, hmin⟩ := fin_min M d hd
    refine ⟨min δ1 ((T - 1) / 2), lt_min hδ1 (by linarith), fun s hc hs hlt => ?_⟩
    by_cases hex : ∃ x ∈ s, x < M
    · obtain ⟨x, hx, hxM⟩ := hex
      have hxpos := hs x hx
      rw [← Multiset.cons_erase hx] at hlt ⊢
      rw [Multiset.map_cons, Multiset.prod_cons] at hlt ⊢
      set Q := ((s.erase x).map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod
      have hf : (1 : ℝ) ≤ 1 + 1 / (x : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (x : ℝ) := by positivity
        linarith
      have hf0 : (0 : ℝ) < 1 + 1 / (x : ℝ) := by linarith
      have hc' : (s.erase x).card ≤ k := by
        rw [Multiset.card_erase_of_mem hx, Nat.pred_eq_sub_one]; omega
      have hs' : ∀ y ∈ s.erase x, 0 < y := fun y hy => hs y (Multiset.mem_of_mem_erase hy)
      have hQ : Q < T / (1 + 1 / (x : ℝ)) := by
        rw [lt_div_iff₀ hf0]; linarith
      have h1 := hd' x (s.erase x) hc' hs' hQ
      have h2 : (1 + 1 / (x : ℝ)) * Q ≤ T - (1 + 1 / (x : ℝ)) * d x := by
        have := mul_le_mul_of_nonneg_left h1 hf0.le
        rw [mul_sub, mul_div_cancel₀ _ hf0.ne'] at this
        exact this
      have h3 : d x ≤ (1 + 1 / (x : ℝ)) * d x := by
        nlinarith [hd x]
      have h4 := hmin x hxM
      have h5 := min_le_left δ1 ((T - 1) / 2)
      linarith
    · push Not at hex
      have h1 := prod_le_pow M hMpos s hex
      have hb : (1 : ℝ) ≤ 1 + 1 / (M : ℝ) := by
        have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
        linarith
      have h2 : (1 + 1 / (M : ℝ)) ^ s.card ≤ (1 + 1 / (M : ℝ)) ^ (k + 1) :=
        pow_le_pow_right₀ hb hc
      have h5 := min_le_right δ1 ((T - 1) / 2)
      linarith

end OMA.Gap1052

open OMA.Gap1052 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H1_R2_H2_R1.H2 := by
  intro K
  obtain ⟨δ, hδ, hgap⟩ := key (K + 1) 2
  refine ⟨⌈2 / δ⌉₊, ?_⟩
  intro S e b hS hb hp D N hlt
  let s : Multiset ℕ := 5 ^ b ::ₘ S.val.map (fun p => p ^ e p)
  have hcard : s.card ≤ K + 1 := by
    simp only [s, Multiset.card_cons, Multiset.card_map, Finset.card_val]; omega
  have hpos : ∀ x ∈ s, 0 < x := by
    intro x hx
    simp only [s, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val] at hx
    rcases hx with h | ⟨p, hpS, rfl⟩
    · subst h; positivity
    · have := (hp p hpS).2.1
      positivity
  have hDpos : (0 : ℝ) < (D : ℝ) := by
    have : 0 < D := by
      simp only [D]
      exact Nat.mul_pos (by positivity) (Finset.prod_pos fun i hi => by
        have := (hp i hi).2.1; positivity)
    exact_mod_cast this
  have hprod : (s.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod = (N : ℝ) / (D : ℝ) := by
    simp only [s, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
    rw [← Finset.prod_eq_multiset_prod]
    have hc : ∀ p ∈ S, ((fun x : ℕ => 1 + 1 / (x : ℝ)) ∘ (fun p => p ^ e p)) p
        = (1 + (p : ℝ) ^ e p) / (p : ℝ) ^ e p := by
      intro p hpS
      have : (0 : ℝ) < (p : ℝ) ^ e p := by
        have := (hp p hpS).2.1
        positivity
      simp only [Function.comp, Nat.cast_pow]
      field_simp
      ring
    rw [Finset.prod_congr rfl hc, Finset.prod_div_distrib]
    simp only [N, D]
    push_cast
    have h5 : (0 : ℝ) < 5 ^ b := by positivity
    have hP : (0 : ℝ) < ∏ p ∈ S, (p : ℝ) ^ e p :=
      Finset.prod_pos fun i hi => by have := (hp i hi).2.1; positivity
    field_simp
    ring
  have hltR : (N : ℝ) < 2 * (D : ℝ) := by exact_mod_cast hlt
  have hlt2 : (s.map (fun x : ℕ => 1 + 1 / (x : ℝ))).prod < 2 := by
    rw [hprod, div_lt_iff₀ hDpos]; linarith
  have hg := hgap s hcard hpos hlt2
  rw [hprod, div_le_iff₀ hDpos] at hg
  have hsub : ((2 * D - N : ℕ) : ℝ) = 2 * (D : ℝ) - N := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have hceil : 2 / δ ≤ (⌈2 / δ⌉₊ : ℝ) := Nat.le_ceil _
  have key2 : (N : ℝ) ≤ (⌈2 / δ⌉₊ : ℝ) * ((2 * D - N : ℕ) : ℝ) := by
    rw [hsub]
    have h1 : δ * D ≤ 2 * D - N := by nlinarith
    have h2 : (N : ℝ) ≤ 2 / δ * (δ * D) := by
      rw [div_mul_eq_mul_div, mul_comm δ, ← mul_assoc, mul_div_assoc, div_self hδ.ne']
      linarith
    have h3 : 0 ≤ 2 / δ := by positivity
    have h4 : (0 : ℝ) ≤ 2 * D - N := by linarith
    calc (N : ℝ) ≤ 2 / δ * (δ * D) := h2
      _ ≤ 2 / δ * (2 * D - N) := mul_le_mul_of_nonneg_left h1 h3
      _ ≤ (⌈2 / δ⌉₊ : ℝ) * (2 * D - N) := mul_le_mul_of_nonneg_right hceil h4
  exact_mod_cast key2
