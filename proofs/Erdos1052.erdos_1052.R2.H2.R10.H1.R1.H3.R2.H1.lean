import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2
import Mathlib

/-! Bounded-support shifted-product finiteness via Dickson's lemma along a strictly increasing dyadic ratio. -/

private lemma finite_fixed_card (k : ℕ) {f : ℕ → ℚ} (hf : StrictMono f) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ j, 0 < v j) ∧
      f a = ∏ j, (1 + 1 / (v j : ℚ))}.Finite := by
  classical
  by_contra hi
  obtain ⟨g, hg, h⟩ := Nat.exists_strictMono_subsequence fun N => by
    obtain ⟨a, ha, hN⟩ := Set.Infinite.exists_gt hi N
    exact ⟨a, hN, ha⟩
  choose v hv heq using h
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le v
  have hprod : (∏ t, (1 + 1 / (v j t : ℚ))) ≤ ∏ t, (1 + 1 / (v i t : ℚ)) := by
    refine Finset.prod_le_prod (fun _ _ => by positivity) fun t _ => ?_
    have hpos : 0 < (v i t : ℚ) := by exact_mod_cast hv i t
    have hden : (v i t : ℚ) ≤ (v j t : ℚ) := by exact_mod_cast hle t
    linarith [one_div_le_one_div_of_le hpos hden]
  exact (hf (hg hij)).not_ge (by simpa only [heq] using hprod)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R1_H3_R2.H1 := by
  classical
  intro C D K hC hD
  let f : ℕ → ℚ := fun a => (2 * (D : ℚ) / (C : ℚ)) * (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)
  have hf : StrictMono f := by
    intro i j hij
    have hpow : (2 : ℚ) ^ i < (2 : ℚ) ^ j := pow_lt_pow_right₀ (by norm_num) hij
    have hcoef : 0 < 2 * (D : ℚ) / (C : ℚ) := by positivity
    dsimp only [f]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_lt_mul_of_pos_left hpow hcoef]
  refine (Set.finite_iUnion fun k : Fin (K + 1) => finite_fixed_card k.val hf).subset ?_
  rintro a ⟨P, hcard, hpos, hbal⟩
  refine Set.mem_iUnion.mpr ⟨⟨P.card, Nat.lt_succ_of_le hcard⟩, P.orderEmbOfFin rfl,
    fun j => hpos _ (P.orderEmbOfFin_mem rfl j), ?_⟩
  have hmap : (∏ j : Fin P.card, (1 + 1 / ((P.orderEmbOfFin rfl j : ℕ) : ℚ))) =
      ∏ p ∈ P, (1 + 1 / (p : ℚ)) := by
    conv_rhs => rw [← P.map_orderEmbOfFin_univ (k := P.card) rfl, Finset.prod_map]
    rfl
  rw [hmap]
  have hcast : ((2 : ℚ) ^ a + 1) * (C : ℚ) * (∏ p ∈ P, ((p : ℚ) + 1)) =
      (2 : ℚ) ^ (a + 1) * (D : ℚ) * (∏ p ∈ P, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_pow, Nat.cast_one,
      Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) hbal
  have hden : (∏ p ∈ P, (p : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp => Nat.cast_ne_zero.mpr (hpos p hp).ne'
  have hterm : ∀ p ∈ P, (1 + 1 / (p : ℚ)) = ((p : ℚ) + 1) / (p : ℚ) := by
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hpos p hp).ne'
    field_simp [hp0]
  rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  have hC0 : (C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hC.ne'
  have h2a : (2 : ℚ) ^ a + 1 ≠ 0 := by positivity
  dsimp only [f]
  field_simp [hC0, hden, h2a]
  rw [pow_succ] at hcast
  linarith
