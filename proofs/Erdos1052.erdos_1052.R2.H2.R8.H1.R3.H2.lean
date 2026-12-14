import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3

private lemma loss (S : Finset ℕ) :
    1 - ∏ p ∈ S, ((p : ℝ) / (1+p)) ≤ ∑ p ∈ S, (1 / (1+(p:ℝ))) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    rw [Finset.prod_insert hp, Finset.sum_insert hp]
    have hprod : ∏ q ∈ S, ((q:ℝ)/(1+q)) ≤ 1 :=
      Finset.prod_le_one (fun _ _ => by positivity) (fun _ _ => by
        apply (div_le_one (by positivity)).2
        linarith)
    have hd : (p:ℝ)/(1+p) = 1 - 1/(1+p) := by field_simp; ring
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hprod) (show 0 ≤ 1/(1+(p:ℝ)) by positivity)]

private lemma bounded_factor (A B K a : ℕ) (S : Finset ℕ)
    (hA : 0 < A) (hB : 0 < B) (ha : 8*B*(K+1)+2 ≤ a)
    (hp : ∀ p ∈ S, 0 < p) (hc : S.card ≤ a+1)
    (hk : (S.filter (fun p => p ≤ a^2)).card ≤ K)
    (he : (2^a+1)*A*(∏ p ∈ S, (1+p)) = 2^a*B*(∏ p ∈ S,p)) :
    ∃ p ∈ S, p ≤ 4*B*(K+1) := by
  let P := ∏ p ∈ S, ((p:ℝ)/(1+p))
  have hn : (0:ℝ) < ∏ p ∈ S, (1+(p:ℝ)) := Finset.prod_pos fun _ _ => by positivity
  have e : ((2:ℝ)^a+1)*A = 2^a*B*P := by
    dsimp [P]
    rw [Finset.prod_div_distrib, ← mul_div_assoc, eq_div_iff hn.ne']
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n:ℝ)) he
  have hP : P ≤ 1 := Finset.prod_le_one (fun _ _ => by positivity) (fun _ _ => by
    apply (div_le_one (by positivity)).2
    linarith)
  have hAB : A < B := by
    by_contra! h
    have h' : (B:ℝ) ≤ A := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_left h' (show 0 ≤ (2:ℝ)^a by positivity)
    have := mul_le_mul_of_nonneg_left hP (show 0 ≤ (2:ℝ)^a*B by positivity)
    have : (0:ℝ) < A := by exact_mod_cast hA
    nlinarith
  by_contra! hall
  let T := S.filter (fun p => p ≤ a^2)
  let U := S.filter (fun p => ¬ p ≤ a^2)
  have hs (V : Finset ℕ) (D : ℝ) (hD : 0 < D)
      (h : ∀ p ∈ V, D ≤ 1+(p:ℝ)) :
      (∑ p ∈ V, 1/(1+(p:ℝ))) * D ≤ V.card := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _p ∈ V, (1:ℝ) := Finset.sum_le_sum fun p hm => by
        rw [one_div_mul_eq_div, div_le_one (by positivity)]
        exact h p hm
      _ = _ := by simp
  have ht := hs T (4*B*(K+1)) (by positivity) (by
    intro p hm
    have := hall p (Finset.mem_filter.mp hm).1
    exact_mod_cast (show 4*B*(K+1) ≤ 1+p by omega))
  have hu := hs U (4*B*(a+1)) (by positivity) (by
    intro p hm
    have hh := (Finset.mem_filter.mp hm).2
    have hba : 8*B+2 ≤ a := by nlinarith
    have : 4*B*(a+1) ≤ 1+p := by nlinarith [Nat.mul_le_mul_right a hba]
    exact_mod_cast this)
  have htc : (T.card:ℝ) ≤ K := by exact_mod_cast hk
  have huc : (U.card:ℝ) ≤ (a:ℝ)+1 := by
    exact_mod_cast (le_trans (Finset.card_filter_le ..) hc : U.card ≤ a+1)
  have shrink (x n : ℝ) (hnn : 0 ≤ n) (h : x*(4*B*(n+1)) ≤ n+1) :
      x*(4*B) ≤ 1 := by
    apply (le_of_mul_le_mul_right _ (show 0 < n+1 by linarith))
    linarith only [h]
  have t := shrink _ K (by positivity) (ht.trans (by linarith))
  have u := shrink _ a (by positivity) (hu.trans huc)
  have split := Finset.sum_filter_add_sum_filter_not S (fun p => p ≤ a^2)
    (fun p => 1/(1+(p:ℝ)))
  change (∑ p ∈ T, _) + (∑ p ∈ U, _) = _ at split
  have hl := mul_le_mul_of_nonneg_right (loss S) (show 0 ≤ 4*(B:ℝ) by positivity)
  change (1-P)*(4*B) ≤ _ at hl
  rw [← split, add_mul] at hl
  have hgap : (A:ℝ)+1 ≤ B := by exact_mod_cast hAB
  have hpow : 2*B < 2^a := by
    have := Nat.lt_two_pow_self (n := a)
    nlinarith
  have hpow' : 2*(B:ℝ) < 2^a := by exact_mod_cast hpow
  have hlow : (B:ℝ)-1/2 ≤ B*P := by linarith
  have := mul_le_mul_of_nonneg_left hlow (show 0 ≤ (2:ℝ)^a by positivity)
  have := mul_le_mul_of_nonneg_left hgap (show 0 ≤ (2:ℝ)^a by positivity)
  nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R3.H2 := by
  classical
  intro A B K
  induction K using Nat.strong_induction_on generalizing A B with
  | h K ih =>
    intro hA hB
    let M := 4*B*(K+1)
    let N := 8*B*(K+1)+2
    let F (p : ℕ) := {a : ℕ | ∃ S : Finset ℕ, (∀ q ∈ S, 0 < q) ∧ S.card ≤ a+1 ∧
      (S.filter (fun q => q ≤ a^2)).card ≤ K-1 ∧
      (2^a+1)*(A*(1+p))*(∏ q ∈ S, (1+q)) = 2^a*(B*p)*(∏ q ∈ S,q)}
    let I := {p : ℕ | 0 < p ∧ p ≤ M ∧ 0 < K}
    have hI : I.Finite := (Set.finite_Iic M).subset fun _ hp => hp.2.1
    have hf : (⋃ p ∈ I, F p).Finite := hI.biUnion fun p hp =>
      ih (K-1) (by have := hp.2.2; omega) _ _ (by positivity) (Nat.mul_pos hB hp.1)
    apply ((Set.finite_Iio N).union hf).subset
    rintro a ⟨S,hp,hc,hk,he⟩
    by_cases ha : a < N
    · exact Or.inl ha
    right
    obtain ⟨p,hm,hmM⟩ := bounded_factor A B K a S hA hB (by omega) hp hc hk he
    have hpa : p ≤ a^2 := by dsimp [N] at ha; nlinarith [Nat.le_mul_self a]
    have hmem : p ∈ S.filter (fun q => q ≤ a^2) := Finset.mem_filter.mpr ⟨hm,hpa⟩
    have hK : 0 < K := lt_of_lt_of_le (Finset.card_pos.mpr ⟨p,hmem⟩) hk
    apply Set.mem_iUnion₂.mpr
    refine ⟨p,⟨hp p hm,hmM,hK⟩, S.erase p,fun q hq => hp q (Finset.mem_of_mem_erase hq),
      (Finset.card_erase_le ..).trans hc,?_,?_⟩
    · rw [Finset.filter_erase, Finset.card_erase_of_mem hmem]
      omega
    · rw [← Finset.mul_prod_erase S (fun q => 1+q) hm,
          ← Finset.mul_prod_erase S (fun q => q) hm] at he
      linear_combination he
