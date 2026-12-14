import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! Bounded products of normalized factors form a partially well-ordered set. -/
open scoped BigOperators NNReal

private noncomputable def factor (p : ℕ) : ℝ≥0 := p / (1 + (p : ℝ≥0))

private lemma factors_ordered : (Set.range factor).IsPWO := by
  rw [← Set.image_univ]
  apply (Set.isPWO_of_wellQuasiOrderedLE _).image_of_monotone
  intro a b h
  unfold factor
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hab : (a : ℝ≥0) ≤ b := by exact_mod_cast h
  simpa only [mul_add, mul_one, mul_comm (b : ℝ≥0) (a : ℝ≥0)] using
    add_le_add_left hab ((a : ℝ≥0) * b)

private lemma products_ordered {A C : Set ℝ≥0} (ha : A.IsPWO) (hc : C.IsPWO) :
    ((fun x : ℝ≥0 × ℝ≥0 => x.1 * x.2) '' (A ×ˢ C)).IsPWO :=
  (ha.prod hc).image_of_monotone fun _ _ h => mul_le_mul' h.1 h.2

private lemma bounded_products (B : ℕ) :
    {x : ℝ≥0 | ∃ S : Finset ℕ, S.card ≤ B ∧ x = ∏ p ∈ S, factor p}.IsPWO := by
  induction B with
  | zero =>
    apply (Set.finite_singleton (1 : ℝ≥0)).isPWO.mono
    rintro _ ⟨S, hs, rfl⟩
    simp_all
  | succ B ih =>
    apply ((products_ordered factors_ordered ih).insert 1).mono
    rintro _ ⟨S, hs, rfl⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
    · simp
    · apply Set.mem_insert_of_mem
      refine ⟨(factor p, ∏ i ∈ S.erase p, factor i), ⟨⟨p, rfl⟩, S.erase p, ?_, rfl⟩, ?_⟩
      · rw [Finset.card_erase_of_mem hp]
        omega
      · exact Finset.mul_prod_erase _ _ hp

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro b k Q B hb hQ
  let f (m : ℕ) : ℝ≥0 := ((2 : ℝ≥0)^k / (2 * Q)) * (1 + 1 / 2^(b*m))
  set s : Set ℕ := {m | _} with hsdef
  by_cases hs : s.Nonempty
  · have ordered : (f '' s).IsPWO := by
      apply (products_ordered (products_ordered factors_ordered (bounded_products B))
        (bounded_products B)).mono
      rintro _ ⟨m, ⟨hk, d, S, T, hd, hS, hT, hB, he⟩, rfl⟩
      let X := ∏ p ∈ S, factor p
      let Y := ∏ p ∈ T, factor p
      refine ⟨(factor d * X, Y), ⟨⟨(factor d, X), ⟨⟨d, rfl⟩, S, by omega, rfl⟩, rfl⟩,
        T, by omega, rfl⟩, ?_⟩
      change factor d * X * Y = f m
      have hn := congrArg (fun z : ℕ => z * 2^k) he
      rw [show 2^(b*m+1-k)*Q*(d*(∏ p ∈ S, p)*(∏ p ∈ T, p))*2^k =
        (2^(b*m+1-k)*2^k)*Q*(d*(∏ p ∈ S, p)*(∏ p ∈ T, p)) by ring,
        ← pow_add, Nat.sub_add_cancel (by omega), pow_succ] at hn
      have hr : ((1+(d : ℝ≥0)) * (∏ p ∈ S, (1+(p : ℝ≥0))) *
        (∏ p ∈ T, (1+(p : ℝ≥0)))) * (2^(b*m)+1) * 2^k =
        (2^(b*m)*2)*Q*((d : ℝ≥0)*(∏ p ∈ S, (p : ℝ≥0))*(∏ p ∈ T, (p : ℝ≥0))) := by
        have hc := congrArg (fun z : ℕ => (z : ℝ≥0)) hn
        push_cast at hc
        exact hc
      dsimp [X,Y,f,factor]
      rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
      have h1 : 0 < ∏ p ∈ S, (1+(p : ℝ≥0)) := Finset.prod_pos fun _ _ => by positivity
      have h2 : 0 < ∏ p ∈ T, (1+(p : ℝ≥0)) := Finset.prod_pos fun _ _ => by positivity
      have h3 : 0 < (Q : ℝ≥0) := by exact_mod_cast hQ
      field_simp
      linear_combination -hr
    obtain ⟨n, hn⟩ := Set.IsPWO.exists_minimalFor f s ordered hs
    apply (Set.finite_Iic n).subset
    intro m hm
    by_contra! h
    have hmn : n < m := by exact lt_of_not_ge h
    have hp : (2 : ℝ≥0)^(b*n) < 2^(b*m) :=
      pow_lt_pow_right₀ (by norm_num) (Nat.mul_lt_mul_of_pos_left hmn hb)
    have hlt : f m < f n := by
      dsimp [f]
      gcongr
    exact (minimalFor_iff_forall_lt.mp hn).2 hlt hm
  · simp [Set.not_nonempty_iff_eq_empty.mp hs]
