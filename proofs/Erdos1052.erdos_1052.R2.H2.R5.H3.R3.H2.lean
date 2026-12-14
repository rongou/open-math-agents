import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3
import Mathlib.Order.WellQuasiOrder

/-! Bounded support gives a coordinatewise monotone subsequence of prime tuples. -/
private lemma split_core {a c : ℕ} (ha : a ≠ 0) (hc : Odd c) :
    (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) =
    (1 + 2 ^ a) * ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p) := by
  have hn : ¬ 2 ∣ c := by obtain ⟨z, hz⟩ := hc; omega
  have hx : 2 ∉ c.primeFactors := fun h => hn (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Nat.primeFactors_pow _ ha,
    Nat.prime_two.primeFactors, Finset.singleton_union, Finset.prod_insert hx]
  simp only [Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hn, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have h : 2 ≠ p := fun e => hx (e ▸ hp)
  simp [Finsupp.single_apply, h, Ne.symm h]

private lemma tuple_bound (k : ℕ) (C D : ℚ) (hc : 0 < C) :
    ∃ A : ℕ, ∀ (a : ℕ) (v : Fin k → ℕ), (∀ i, 0 < v i) →
      C * (1 + 1 / (2 : ℚ)^a) * (∏ i, (1 + 1 / (v i : ℚ))) = D → a ≤ A := by
  classical
  by_contra! h
  choose a v hv he ha using h
  have w : WellQuasiOrdered ((· ≤ ·) : (Fin k → ℕ) → _ → Prop) :=
    WellQuasiOrdered.pi (fun _ => wellQuasiOrdered_le)
  obtain ⟨g, hg⟩ := w.exists_monotone_subseq v
  let j := a (g 0) + 1
  have hj := g.strictMono.id_le j
  have halt : a (g 0) < a (g j) := (Nat.lt_succ_self _).trans_le (hj.trans (ha (g j)).le)
  have hp : (∏ i, (1 + 1 / (v (g j) i : ℚ))) ≤ ∏ i, (1 + 1 / (v (g 0) i : ℚ)) := by
    apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _
      apply add_le_add_right
      apply one_div_le_one_div_of_le
      · exact_mod_cast hv (g 0) i
      · exact_mod_cast hg 0 j (Nat.zero_le _) i
  have hs : 1 / (2 : ℚ)^a (g j) < 1 / (2 : ℚ)^a (g 0) :=
    one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) halt)
  have strict := mul_lt_mul_of_pos_left (add_lt_add_right hs 1) hc
  have pos : 0 < ∏ i, (1 + 1 / (v (g j) i : ℚ)) := Finset.prod_pos fun i _ => by positivity
  have := mul_lt_mul_of_pos_right strict pos
  have := mul_le_mul_of_nonneg_left hp (show 0 ≤ C * (1 + 1 / (2 : ℚ)^a (g 0)) by positivity)
  linarith [he (g j), he (g 0)]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R3.H2 := by
  classical
  intro c K hc
  let C := ∏ p ∈ c.primeFactors, (1 + p ^ c.factorization p)
  have hC : 0 < C := Finset.prod_pos fun p _ => by omega
  choose A hA using fun k => tuple_bound k (C : ℚ) (2 * (c : ℚ)) (by exact_mod_cast hC)
  refine ⟨(Finset.range (K+1)).sup A, ?_⟩
  intro a S b u hk hprime he
  by_cases hz : a = 0
  · simp [hz]
  let e := (S.equivFinOfCardEq rfl).symm
  let v : Fin S.card → ℕ := fun i => (e i).val
  have hv (i) : 0 < v i := (hprime _ (e i).property).1.pos
  have reidx (f : ℕ → ℚ) : (∏ i, f (v i)) = ∏ p ∈ S, f p := by
    exact (e.prod_comp (fun x : S => f x.val)).trans (Finset.prod_finset_coe f S)
  apply le_trans (hA S.card a v hv ?_) (Finset.le_sup (f := A) (Finset.mem_range.mpr (by omega)))
  change (∏ p ∈ (2 ^ a * c).primeFactors, _) * _ = _ at he
  rw [split_core hz hc] at he
  change (1 + 2 ^ a) * C * (∏ p ∈ S, (1+p)) = 2 * (2^a*c) * ∏ p ∈ S, p at he
  have eqn : (1 + (2 : ℚ)^a) * (C : ℚ) * (∏ p ∈ S, (1 + (p : ℚ))) =
      2 * (2^a * (c : ℚ)) * ∏ p ∈ S, (p : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using congrArg (Nat.cast : ℕ → ℚ) he
  rw [reidx (fun p => 1 + 1 / (p : ℚ))]
  have hn (p) (hp : p ∈ S) : (p : ℚ) ≠ 0 := by exact_mod_cast (hprime p hp).1.ne_zero
  have hr (x : ℚ) (hx : x ≠ 0) : 1 + 1 / x = (1+x)/x := by field_simp; ring
  rw [hr _ (by positivity), Finset.prod_congr rfl (fun p hp => hr _ (hn p hp)),
    Finset.prod_div_distrib]
  have hd : (∏ p ∈ S, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hn
  field_simp
  linarith only [eqn]
