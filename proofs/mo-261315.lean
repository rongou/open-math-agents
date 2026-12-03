import OMAStatements.S_mo_261315

namespace OMA.S_mo_261315

open Module

variable {S : Type} [AddCommGroup S] [Module ℂ S]

/-- Conjugating a product by an involution that anticommutes with every factor. -/
lemma conj_prod_neg (x : Module.End ℂ S) (hx : x * x = 1) :
    ∀ L : List (Module.End ℂ S), (∀ y ∈ L, x * y * x = -y) →
      x * L.prod * x = (-1 : ℂ) ^ L.length • L.prod := by
  intro L
  induction L with
  | nil => intro _; simp [hx]
  | cons y L ih =>
    intro h
    have e : x * (y * L.prod) * x = (x * y * x) * (x * L.prod * x) := by
      rw [show (x * y * x) * (x * L.prod * x) = x * y * (x * x) * L.prod * x by noncomm_ring, hx]
      noncomm_ring
    rw [List.prod_cons, e, h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),
      List.length_cons, pow_succ]
    simp only [mul_smul_comm, neg_mul, smul_neg, mul_neg, neg_smul, one_smul, mul_comm (-1 : ℂ),
      mul_smul, neg_one_smul]

/-- An endomorphism sent to its negative by conjugation with an involution has trace zero. -/
lemma trace_zero_of_conj [FiniteDimensional ℂ S] (x P : Module.End ℂ S) (hx : x * x = 1)
    (h : x * P * x = -P) : LinearMap.trace ℂ S P = 0 := by
  have h1 : LinearMap.trace ℂ S (x * P * x) = LinearMap.trace ℂ S P := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, hx, one_mul]
  rw [h, map_neg] at h1
  have : (2 : ℂ) * LinearMap.trace ℂ S P = 0 := by linear_combination -h1
  simpa using this

/-- Conjugating the product by one of its own factors. -/
lemma conj_mem {n : ℕ} (E : Fin n → Module.End ℂ S) (hsq : ∀ i, E i * E i = 1)
    (hanti' : ∀ i j, i ≠ j → E i * E j * E i = -E j) (l : List (Fin n)) (hl : l.Nodup)
    (j : Fin n) (hj : j ∈ l) :
    E j * (l.map E).prod * E j = (-1 : ℂ) ^ (l.length - 1) • (l.map E).prod := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hj
  have hnd := hl
  rw [List.nodup_append, List.nodup_cons] at hnd
  have c1 := conj_prod_neg (E j) (hsq j) (l1.map E) (by
    intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact hanti' j k (fun h => hnd.2.2 k hk j List.mem_cons_self h.symm))
  have c2 := conj_prod_neg (E j) (hsq j) (l2.map E) (by
    intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
    exact hanti' j k (fun h => hnd.2.1.1 (h ▸ hk)))
  have e : E j * (List.map E (l1 ++ j :: l2)).prod * E j =
      (E j * (l1.map E).prod * E j) * (E j * E j * E j) * (E j * (l2.map E).prod * E j) := by
    simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
    rw [show (E j * (l1.map E).prod * E j) * (E j * E j * E j) * (E j * (l2.map E).prod * E j)
        = E j * (l1.map E).prod * (E j * E j) * E j * (E j * E j) * (l2.map E).prod * E j by
        noncomm_ring, hsq]
    noncomm_ring
  rw [e, c1, c2, hsq, one_mul]
  simp only [List.length_map, List.map_append, List.map_cons, List.prod_append,
    List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← pow_add, List.length_append, List.length_cons,
    show l1.length + (l2.length + 1) - 1 = l2.length + l1.length by omega, mul_assoc]

theorem solution : type_of% @main := by
  intro n S _ _ _ _ E hsq hanti hirr l hl r Γ hΓ t d
  have hanti' : ∀ i j, i ≠ j → E i * E j * E i = -E j := fun i j hij => by
    rw [hanti i j hij, neg_mul, mul_assoc, hsq, mul_one]
  split_ifs with h0 h1
  · -- empty product
    subst h0
    simp [Γ, t, d, LinearMap.trace_one]
  · -- some generator is missing, or the length is even: the trace vanishes
    suffices hP : LinearMap.trace ℂ S (l.map E).prod = 0 by
      simp only [t, Γ, map_smul, hP, smul_zero]
    rcases h1 with ⟨i, hi⟩ | hev
    · by_cases hodd : Even l.length
      · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil l h0
        obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hj
        have hnd := hl
        rw [List.nodup_append, List.nodup_cons] at hnd
        apply trace_zero_of_conj (E j) _ (hsq j)
        have c1 := conj_prod_neg (E j) (hsq j) (l1.map E) (by
          intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
          exact hanti' j k (fun h => hnd.2.2 k hk j List.mem_cons_self h.symm))
        have c2 := conj_prod_neg (E j) (hsq j) (l2.map E) (by
          intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
          exact hanti' j k (fun h => hnd.2.1.1 (h ▸ hk)))
        have e : E j * (List.map E (l1 ++ j :: l2)).prod * E j =
            (E j * (l1.map E).prod * E j) * (E j * E j * E j) * (E j * (l2.map E).prod * E j) := by
          simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
          rw [show (E j * (l1.map E).prod * E j) * (E j * E j * E j) * (E j * (l2.map E).prod * E j)
              = E j * (l1.map E).prod * (E j * E j) * E j * (E j * E j) * (l2.map E).prod * E j by
              noncomm_ring, hsq]
          noncomm_ring
        rw [e, c1, c2, hsq, one_mul]
        simp only [List.length_map, List.map_append, List.map_cons, List.prod_append,
          List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul]
        rw [List.length_append, List.length_cons] at hodd
        have hs : (-1 : ℂ) ^ (l2.length + l1.length) = -1 := by
          rcases hodd with ⟨m, hm⟩
          exact Odd.neg_one_pow ⟨m - 1, by omega⟩
        rw [← pow_add, hs, neg_one_smul, mul_assoc]
      · apply trace_zero_of_conj (E i) _ (hsq i)
        rw [conj_prod_neg (E i) (hsq i) (l.map E) (by
          intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
          exact hanti' i k (fun h => hi (h ▸ hk))), List.length_map,
          Odd.neg_one_pow (Nat.not_even_iff_odd.1 hodd), neg_one_smul]
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil l h0
      obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hj
      have hnd := hl
      rw [List.nodup_append, List.nodup_cons] at hnd
      apply trace_zero_of_conj (E j) _ (hsq j)
      have c1 := conj_prod_neg (E j) (hsq j) (l1.map E) (by
        intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
        exact hanti' j k (fun h => hnd.2.2 k hk j List.mem_cons_self h.symm))
      have c2 := conj_prod_neg (E j) (hsq j) (l2.map E) (by
        intro y hy; obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
        exact hanti' j k (fun h => hnd.2.1.1 (h ▸ hk)))
      have e : E j * (List.map E (l1 ++ j :: l2)).prod * E j =
          (E j * (l1.map E).prod * E j) * (E j * E j * E j) * (E j * (l2.map E).prod * E j) := by
        simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons]
        rw [show (E j * (l1.map E).prod * E j) * (E j * E j * E j) * (E j * (l2.map E).prod * E j)
            = E j * (l1.map E).prod * (E j * E j) * E j * (E j * E j) * (l2.map E).prod * E j by
            noncomm_ring, hsq]
        noncomm_ring
      rw [e, c1, c2, hsq, one_mul]
      simp only [List.length_map, List.map_append, List.map_cons, List.prod_append,
        List.prod_cons, smul_mul_assoc, mul_smul_comm, smul_smul]
      rw [List.length_append, List.length_cons] at hev
      have hs : (-1 : ℂ) ^ (l2.length + l1.length) = -1 := by
        rcases hev with ⟨m, hm⟩
        exact Odd.neg_one_pow ⟨m - 1, by omega⟩
      rw [← pow_add, hs, neg_one_smul, mul_assoc]
  · have hall : ∀ i, i ∈ l := fun i => by
      by_contra hi
      exact h1 (Or.inl ⟨i, hi⟩)
    have hodd : ¬ Even l.length := fun he => h1 (Or.inr he)
    have hc : ∀ i, E i * Γ = Γ * E i := by
      intro i
      have h := conj_mem E hsq hanti' l hl i (hall i)
      have hs : (-1 : ℂ) ^ (l.length - 1) = 1 := by
        apply Even.neg_one_pow
        rcases Nat.not_even_iff_odd.1 hodd with ⟨m, hm⟩
        exact ⟨m, by omega⟩
      rw [hs, one_smul] at h
      have hP : E i * (l.map E).prod = (l.map E).prod * E i := by
        calc E i * (l.map E).prod = E i * (l.map E).prod * (E i * E i) := by rw [hsq, mul_one]
          _ = (E i * (l.map E).prod * E i) * E i := by noncomm_ring
          _ = _ := by rw [h]
      simp only [Γ, mul_smul_comm, smul_mul_assoc, hP]
    have hU : ∀ i x, x ∈ LinearMap.ker (Γ - 1) → E i x ∈ LinearMap.ker (Γ - 1) := by
      intro i x hx
      rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at hx ⊢
      have := congrArg (fun f => f x) (hc i)
      simp only [Module.End.mul_apply] at this
      rw [← this, hx]
    rcases hirr _ hU with hb | ht
    · right
      have hneg : Γ = -1 := by
        ext v
        have h2 : (Γ + 1) v ∈ LinearMap.ker (Γ - 1) := by
          rw [LinearMap.mem_ker, ← Module.End.mul_apply,
            show (Γ - 1) * (Γ + 1) = Γ ^ 2 - 1 by noncomm_ring, hΓ, sub_self, LinearMap.zero_apply]
        rw [hb, Submodule.mem_bot, LinearMap.add_apply, Module.End.one_apply] at h2
        rw [LinearMap.neg_apply, Module.End.one_apply, eq_neg_iff_add_eq_zero, h2]
      simp only [t, d, hneg, map_neg, LinearMap.trace_one]
    · left
      have hone : Γ = 1 := by
        ext v
        have : v ∈ LinearMap.ker (Γ - 1) := ht ▸ Submodule.mem_top
        rwa [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] at this
      simp only [t, d, hone, LinearMap.trace_one]

end OMA.S_mo_261315

theorem OMA.solution : type_of% @OMA.S_mo_261315.main := OMA.S_mo_261315.solution
