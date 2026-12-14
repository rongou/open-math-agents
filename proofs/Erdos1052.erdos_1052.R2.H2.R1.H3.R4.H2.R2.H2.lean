import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2
import Mathlib

/-! Finiteness of the possible exponents by Dickson’s lemma. -/
private lemma finite_fixed_length (n : ℕ) (r : ℚ) :
    {a : ℕ | ∃ f : Fin n → ℕ, (∀ k, 0 < f k) ∧
      (1 + 1 / (2 : ℚ) ^ a) * ∏ k, (1 + 1 / (f k : ℚ)) = r}.Finite := by
  classical
  by_contra hinf
  let T := {a : ℕ | ∃ f : Fin n → ℕ, (∀ k, 0 < f k) ∧
      (1 + 1 / (2 : ℚ) ^ a) * ∏ k, (1 + 1 / (f k : ℚ)) = r}
  have : Infinite T := Set.Infinite.to_subtype hinf
  let a := Nat.Subtype.orderIsoOfNat T
  have hw (i : ℕ) := (a i).property
  change ∀ i, ∃ f : Fin n → ℕ, (∀ k, 0 < f k) ∧
    (1 + 1 / (2 : ℚ) ^ (a i : ℕ)) * ∏ k, (1 + 1 / (f k : ℚ)) = r at hw
  choose f hf he using hw
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le f
  have ha : (a i : ℕ) < (a j : ℕ) := a.strictMono hij
  have hpow : (2 : ℚ) ^ (a i : ℕ) < 2 ^ (a j : ℕ) :=
    pow_lt_pow_right₀ (by norm_num) ha
  have hfactor := one_div_lt_one_div_of_lt (by positivity) hpow
  have hprod : (∏ k, (1 + 1 / (f j k : ℚ))) ≤ ∏ k, (1 + 1 / (f i k : ℚ)) := by
    apply Finset.prod_le_prod
    · intros
      positivity
    · intro k _
      apply add_le_add_right
      apply one_div_le_one_div_of_le
      · exact_mod_cast hf i k
      · exact_mod_cast hle k
  have hp : 0 < ∏ k, (1 + 1 / (f j k : ℚ)) :=
    Finset.prod_pos fun _ _ => by positivity
  have hlt := mul_lt_mul_of_pos_right (add_lt_add_right hfactor (1 : ℚ)) hp
  have hweak := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 1 + 1 / (2 : ℚ) ^ (a i : ℕ) by positivity)
  exact (lt_irrefl r) (by simpa only [he] using hlt.trans_le hweak)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H2_R2.H2 := by
  classical
  intro c σ K hσ
  let T (n : Fin (K+1)) := {a : ℕ | ∃ f : Fin n.val → ℕ, (∀ k, 0 < f k) ∧
    (1 + 1 / (2 : ℚ) ^ a) * ∏ k, (1 + 1 / (f k : ℚ)) = 2 * c / σ}
  apply (Set.finite_iUnion (fun n => (finite_fixed_length n.val (2 * c / σ) : (T n).Finite))).subset
  rintro a ⟨S, hcard, hpos, heq⟩
  let n : Fin (K+1) := ⟨S.card, by omega⟩
  let e : Fin n.val ≃ S := (Finset.equivFinOfCardEq (s := S) rfl).symm
  refine Set.mem_iUnion.mpr ⟨n, fun k => (e k).val, fun k => hpos _ (e k).property, ?_⟩
  have hindex (g : ℕ → ℚ) : (∏ k, g (e k)) = ∏ p ∈ S, g p := by
    calc
      _ = ∏ p : S, g p := Fintype.prod_equiv e _ _ fun _ => rfl
      _ = _ := Finset.prod_coe_sort S g
  rw [hindex (fun p => 1 + 1 / (p : ℚ))]
  have hrat : ((2 : ℚ) ^ a + 1) * σ * (∏ p ∈ S, (1 + (p : ℚ))) =
      2 ^ (a + 1) * c * ∏ p ∈ S, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      Nat.cast_prod] using congrArg (fun t : ℕ => (t : ℚ)) heq
  have hden : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    ne_of_gt (Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp)
  have hpiece (p : ℕ) (hp : p ∈ S) : 1 + 1 / (p : ℚ) = (1 + p) / p := by
    have hn : (p : ℚ) ≠ 0 := by exact_mod_cast (hpos p hp).ne'
    field_simp
    ring
  rw [Finset.prod_congr rfl hpiece, Finset.prod_div_distrib]
  have hs : (σ : ℚ) ≠ 0 := by exact_mod_cast hσ.ne'
  field_simp
  rw [pow_succ] at hrat
  linarith only [hrat]
