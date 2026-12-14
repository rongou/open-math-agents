import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1

namespace E1052R1H3

lemma bnd (m : ℕ) (r : ℝ) (hr : 1 < r) :
    ∃ N : ℕ, ∀ μ : ℕ, N < μ → (1 + 1 / (μ : ℝ)) ^ m < r := by
  have h : Filter.Tendsto (fun μ : ℕ => (1 + 1 / (μ : ℝ)) ^ m) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun n : ℕ => 1 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    have := (h0.const_add 1).pow m
    rwa [add_zero, one_pow] at this
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hr))
  exact ⟨N, fun μ hμ => hN μ hμ.le⟩

lemma hmin (μ : ℕ) (hμ : 0 < μ) (y : ℕ) (hy : μ ≤ y) (T : Finset ℕ) (hT : ∀ p ∈ T, μ ≤ p) :
    (1 + 1 / (y : ℝ)) * ∏ p ∈ T, (1 + 1 / (p : ℝ)) ≤ (1 + 1 / (μ : ℝ)) ^ (T.card + 1) := by
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  rw [pow_succ, mul_comm]
  apply mul_le_mul
  · rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun p _ => by positivity)
    intro p hp
    have : (μ : ℝ) ≤ p := by exact_mod_cast hT p hp
    linarith [one_div_le_one_div_of_le hμ' this]
  · have : (μ : ℝ) ≤ y := by exact_mod_cast hy
    linarith [one_div_le_one_div_of_le hμ' this]
  · positivity
  · positivity

lemma one_lt_lhs (y : ℕ) (hy : 0 < y) (T : Finset ℕ) :
    1 < (1 + 1 / (y : ℝ)) * ∏ p ∈ T, (1 + 1 / (p : ℝ)) := by
  have h1 : (1 : ℝ) ≤ ∏ p ∈ T, (1 + 1 / (p : ℝ)) := by
    calc (1 : ℝ) = ∏ p ∈ T, (1 : ℝ) := by simp
      _ ≤ ∏ p ∈ T, (1 + 1 / (p : ℝ)) := by
        apply Finset.prod_le_prod (fun _ _ => zero_le_one)
        intro p _
        have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
        linarith
  have h2 : (1 : ℝ) < 1 + 1 / (y : ℝ) := by
    have : (0 : ℝ) < 1 / (y : ℝ) := by
      have : (0 : ℝ) < y := by exact_mod_cast hy
      positivity
    linarith
  nlinarith

theorem G (K : ℕ) : ∀ r : ℝ, ∃ N : ℕ, ∀ (y : ℕ) (T : Finset ℕ), T.card ≤ K →
    (∀ p ∈ T, 0 < p) → 0 < y →
    (1 + 1 / (y : ℝ)) * ∏ p ∈ T, (1 + 1 / (p : ℝ)) = r → y ≤ N := by
  induction K with
  | zero =>
    intro r
    by_cases hr : 1 < r
    · obtain ⟨N0, hN0⟩ := bnd 1 r hr
      refine ⟨N0, fun y T hc hpos hy heq => ?_⟩
      have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hT
      by_contra hlt
      push Not at hlt
      have h1 := hN0 y hlt
      have h2 := hmin y hy y le_rfl ∅ (by simp)
      simp only [Finset.card_empty, zero_add] at h2
      linarith
    · refine ⟨0, fun y T _ _ hy heq => ?_⟩
      have := one_lt_lhs y hy T
      linarith
  | succ K ih =>
    intro r
    by_cases hr : 1 < r
    · obtain ⟨N0, hN0⟩ := bnd (K + 2) r hr
      choose f hf using ih
      refine ⟨max N0 ((Finset.range (N0 + 1)).sup (fun t => f (r / (1 + 1 / (t : ℝ))))),
        fun y T hc hpos hy heq => ?_⟩
      by_cases hm : ∀ p ∈ T, y ≤ p
      · have h2 := hmin y hy y le_rfl T hm
        have h3 : (1 + 1 / (y : ℝ)) ^ (T.card + 1) ≤ (1 + 1 / (y : ℝ)) ^ (K + 2) := by
          apply pow_le_pow_right₀ _ (by omega)
          have : (0 : ℝ) ≤ 1 / (y : ℝ) := by positivity
          linarith
        have hyN : y ≤ N0 := by
          by_contra hlt
          push Not at hlt
          have := hN0 y hlt
          linarith
        exact le_trans hyN (le_max_left _ _)
      · push Not at hm
        obtain ⟨p0, hp0, hp0y⟩ := hm
        have hne : T.Nonempty := ⟨p0, hp0⟩
        set t := T.min' hne with ht
        have htT : t ∈ T := Finset.min'_mem T hne
        have htle : ∀ p ∈ T, t ≤ p := fun p hp => Finset.min'_le T p hp
        have htpos : 0 < t := hpos t htT
        have hty : t < y := lt_of_le_of_lt (htle p0 hp0) hp0y
        have h2 := hmin t htpos y hty.le T htle
        have h3 : (1 + 1 / (t : ℝ)) ^ (T.card + 1) ≤ (1 + 1 / (t : ℝ)) ^ (K + 2) := by
          apply pow_le_pow_right₀ _ (by omega)
          have : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
          linarith
        have htN : t ≤ N0 := by
          by_contra hlt
          push Not at hlt
          have := hN0 t hlt
          linarith
        have hsplit := Finset.mul_prod_erase T (fun p => (1 + 1 / (p : ℝ))) htT
        have hfac : (0 : ℝ) < 1 + 1 / (t : ℝ) := by positivity
        have heq' : (1 + 1 / (y : ℝ)) * ∏ p ∈ T.erase t, (1 + 1 / (p : ℝ)) =
            r / (1 + 1 / (t : ℝ)) := by
          rw [eq_div_iff hfac.ne', ← heq, ← hsplit]
          ring
        have hcard : (T.erase t).card ≤ K := by
          rw [Finset.card_erase_of_mem htT]; omega
        have hyf := hf _ y (T.erase t) hcard (fun p hp => hpos p (Finset.mem_of_mem_erase hp)) hy heq'
        refine le_trans hyf (le_trans ?_ (le_max_right _ _))
        exact Finset.le_sup (f := fun t : ℕ => f (r / (1 + 1 / (t : ℝ))))
          (Finset.mem_range.mpr (by omega))
    · refine ⟨0, fun y T _ _ hy heq => ?_⟩
      have := one_lt_lhs y hy T
      linarith

end E1052R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R1_H1_R2_H2_R1.H3 := by
  intro A B K hA hB
  obtain ⟨N, hN⟩ := E1052R1H3.G K ((B : ℝ) / A)
  apply (Set.finite_Iic N).subset
  intro a ha
  obtain ⟨T, hc, hpos, heq⟩ := ha
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hy : 0 < 2 ^ a := by positivity
  have hprod : ∏ p ∈ T, (1 + 1 / (p : ℝ)) =
      (∏ p ∈ T, (1 + (p : ℝ))) / ∏ p ∈ T, (p : ℝ) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have : (p : ℝ) ≠ 0 := by have := hpos p hp; positivity
    field_simp
    ring
  have hP : (0 : ℝ) < ∏ p ∈ T, (p : ℝ) :=
    Finset.prod_pos (fun p hp => by have := hpos p hp; positivity)
  have hR : (A : ℝ) * (1 + 2 ^ a) * ∏ p ∈ T, (1 + (p : ℝ)) = B * 2 ^ a * ∏ p ∈ T, (p : ℝ) := by
    have := congrArg (fun x : ℕ => (x : ℝ)) heq
    push_cast at this
    linarith
  have key : (1 + 1 / ((2 ^ a : ℕ) : ℝ)) * ∏ p ∈ T, (1 + 1 / (p : ℝ)) = B / A := by
    rw [hprod]
    push_cast
    field_simp
    linear_combination hR
  have h2 := hN (2 ^ a) T hc hpos hy key
  have h3 : a < 2 ^ a := Nat.lt_two_pow_self
  show a ≤ N
  omega
