import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1

/-! Finiteness of the feasible exponents by Dickson’s lemma on tuples of primes. -/
private def gain (a : ℕ) : ℚ :=
  (2 : ℚ)^a * 3130002 / (((2 : ℚ)^a + 1) * 2097152)

private lemma gain_mono : StrictMono gain := by
  intro a b hab
  have h : (2 : ℚ)^a < 2^b := pow_lt_pow_right₀ (by norm_num) hab
  unfold gain
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  nlinarith

private def attainable (k : ℕ) : Set ℕ :=
  {a | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
    (∏ i, ((v i : ℚ) + 1) / (v i : ℚ)) = gain a}

private lemma finite_attainable (k : ℕ) : (attainable k).Finite := by
  classical
  by_contra hinf
  have : Infinite (attainable k) := Set.infinite_coe_iff.mpr hinf
  let e := Nat.Subtype.orderIsoOfNat (attainable k)
  have hw (n : ℕ) := (e n).property
  change ∀ n : ℕ, ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
    (∏ i, ((v i : ℚ) + 1) / (v i : ℚ)) = gain (e n).val at hw
  choose v hp he using hw
  obtain ⟨a,b,hab,hle⟩ := wellQuasiOrdered_le v
  have hlt := gain_mono (show (e a).val < (e b).val from e.strictMono hab)
  rw [← he a, ← he b] at hlt
  apply (not_le_of_gt hlt)
  apply Finset.prod_le_prod
  · intro i _
    positivity
  · intro i _
    have ha : (0 : ℚ) < v a i := by exact_mod_cast hp a i
    have hb : (0 : ℚ) < v b i := by exact_mod_cast hp b i
    have hi : (v a i : ℚ) ≤ v b i := by exact_mod_cast hle i
    apply (div_le_div_iff₀ hb ha).2
    nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R3_H2_R1.H1 := by
  classical
  intro N
  apply ((Set.finite_Iic N).biUnion (fun k _ => finite_attainable k)).subset
  rintro a ⟨P,hN,hp,hbal⟩
  apply Set.mem_iUnion₂.mpr
  refine ⟨P.card,hN,?_⟩
  let e := P.orderIsoOfFin rfl
  refine ⟨fun i => (e i).val, fun i => (hp _ (e i).property).1.pos, ?_⟩
  let f (p : ℕ) : ℚ := ((p : ℚ) + 1) / p
  change (∏ i, f (e i).val) = gain a
  rw [Fintype.prod_equiv e.toEquiv (fun i => f (e i).val) (fun p : P => f p.val) (fun _ => rfl),
    ← Finset.prod_subtype P (fun _ => Iff.rfl) f]
  unfold f gain
  rw [Finset.prod_div_distrib]
  have hpos : 0 < ∏ p ∈ P, (p : ℚ) :=
    Finset.prod_pos fun p h => by exact_mod_cast (hp p h).1.pos
  apply (div_eq_div_iff hpos.ne' (by positivity)).2
  have h : ((2 : ℚ)^a+1)*2^21*(∏ p ∈ P, ((p : ℚ)+1)) =
      2^(a+1)*1565001*(∏ p ∈ P, (p : ℚ)) := by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_prod, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using congrArg (fun n : ℕ => (n : ℚ)) hbal
  rw [pow_succ (2 : ℚ) a] at h
  linarith only [h]
