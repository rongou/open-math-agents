import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R3
import Mathlib

private lemma fixed_size (c D k : ℕ) (hc : 0 < c) (hd : 0 < D) :
    {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}.Finite := by
  classical
  by_contra hinf
  let A := {a : ℕ | ∃ S : Finset ℕ, S.card = k ∧ (∀ p ∈ S, 0 < p) ∧
      ((2^a+1)*D)*(∏ p ∈ S, (1+p)) = (2*(2^a*c))*∏ p ∈ S, p}
  have : Infinite A := Set.Infinite.to_subtype hinf
  let a (n : ℕ) : ℕ := (Nat.Subtype.orderIsoOfNat A n).val
  have ha : StrictMono a := fun _ _ h => (Nat.Subtype.orderIsoOfNat A).strictMono h
  have mem (n : ℕ) : a n ∈ A := (Nat.Subtype.orderIsoOfNat A n).property
  choose S card pos eqn using mem
  let e (n : ℕ) := (Finset.equivFinOfCardEq (card n)).symm
  let v (n : ℕ) (t : Fin k) : ℕ := (e n t).val
  obtain ⟨i,j,hij,hv⟩ := wellQuasiOrdered_le v
  let r (p : ℕ) : ℚ := (1+p)/p
  have identity (n : ℕ) :
      (∏ t, r (v n t)) = (2*(2:ℚ)^(a n)*c)/(((2:ℚ)^(a n)+1)*D) := by
    rw [Fintype.prod_equiv (e n) _ (fun t => r t.val) (fun _ => rfl),
      Finset.prod_coe_sort]
    simp only [r, Finset.prod_div_distrib]
    have hp : (0:ℚ) < ∏ p ∈ S n, (p : ℚ) :=
      Finset.prod_pos fun p h => by exact_mod_cast pos n p h
    have h := eqn n
    have h' : (((2:ℚ)^a n+1)*D)*(∏ p ∈ S n, (1+(p:ℚ))) =
        (2*((2:ℚ)^a n*c))*∏ p ∈ S n, (p:ℚ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_prod] using congrArg (fun x : ℕ => (x : ℚ)) h
    apply (div_eq_div_iff hp.ne' (by positivity)).2
    linarith only [h']
  have cmp : (∏ t, r (v j t)) ≤ ∏ t, r (v i t) := by
    apply Finset.prod_le_prod
    · intro t _
      dsimp [r]
      positivity
    · intro t _
      have hi : (0:ℚ) < v i t := by exact_mod_cast pos i _ (e i t).property
      have hj : (0:ℚ) < v j t := by exact_mod_cast pos j _ (e j t).property
      apply (div_le_div_iff₀ hj hi).2
      have h : (v i t : ℚ) ≤ v j t := by exact_mod_cast hv t
      linarith
  rw [identity, identity] at cmp
  have hcross := (div_le_div_iff₀ (by positivity) (by positivity)).1 cmp
  have hpow : (2:ℚ)^a i < 2^a j := pow_lt_pow_right₀ (by norm_num) (ha hij)
  have hpos : 0 < ((2:ℚ)^a j - 2^a i)*c*D := by positivity
  linarith only [hcross, hpos]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R15_H1_R3.H2 := by
  intro c D K hc hd
  apply ((Finset.range (K+1)).finite_toSet.biUnion fun k _ => fixed_size c D k hc hd).subset
  rintro a ⟨S, hK, hp, he⟩
  exact Set.mem_iUnion₂.mpr ⟨S.card, Finset.mem_range.mpr (by omega), S, rfl, hp, he⟩
