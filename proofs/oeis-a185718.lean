import OMAStatements.S_oeis_a185718

/-! Bobby Browning's A185718 construction, first formal proof in #77433 and shortening in
#123715. Each sufficiently large twin pair is attained both with and without the factor 3.
For example, 3 + 13 = 5 + 11. A finite seed interval with both choices extends by Bertrand. -/
open OMA.S_oeis_a185718
namespace A185718

private def pool (x : ℕ) := (Finset.Ioc 2 x).filter Nat.Prime
private def Rep (x t : ℕ) (b : Bool) :=
  ∃ s ⊆ pool x, s.sum id = t ∧ decide (3 ∈ s) = b

private theorem grow {x y t b} (h : Rep x t b) (hxy : x ≤ y) : Rep y t b := by
  obtain ⟨s, hs, hsum, hb⟩ := h
  exact ⟨s, hs.trans (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right hxy)), hsum, hb⟩

private theorem coverage (x : ℕ) (hx : 31 ≤ x) (t : ℕ) (lo : 31 ≤ t) (hi : t ≤ 31 + x)
    (b : Bool) : Rep x t b := by
  induction x using Nat.strong_induction_on generalizing t with
  | h x ih =>
    by_cases small : x ≤ 63
    · have seed : ∀ i : Fin 64, ∀ flag : Bool, ∃ s ∈ (pool 31).powerset,
          s.sum id = i.val + 31 ∧ decide (3 ∈ s) = flag := by decide +kernel
      obtain ⟨s, hs, he, hb⟩ := seed ⟨t - 31, by omega⟩ b
      exact grow (x := 31) ⟨s, Finset.mem_powerset.mp hs, by simpa [Nat.sub_add_cancel lo] using he, hb⟩ hx
    obtain ⟨q, hq, lower, upper⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
    by_cases short : t ≤ 31 + (q - 1)
    · exact grow (ih (q - 1) (by omega) (by omega) t lo short) (by omega)
    obtain ⟨s, hs, he, hb⟩ := ih (q - 1) (by omega) (by omega) (t - q) (by omega) (by omega)
    have old {r} (hr : r ∈ s) := Finset.mem_filter.mp (hs hr)
    have fresh : q ∉ s := fun h => by have := (Finset.mem_Ioc.mp (old h).1).2; omega
    refine ⟨insert q s, Finset.insert_subset ?_ (hs.trans (Finset.filter_subset_filter _ (Finset.Ioc_subset_Ioc_right (by omega)))), ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hq⟩
    · rw [Finset.sum_insert fresh, he]; simp only [id]; omega
    · simpa [show 3 ≠ q by omega] using hb

/-- Every pair (t,t+2) from 37 onward is attained with either choice of divisibility by 3. -/
theorem fiber (t : ℕ) (ht : 37 ≤ t) (b : Bool) :
    ∃ n : ℕ, 0 < n ∧ A n = t ∧ B n = t+2 ∧ decide (3 ∣ n) = b := by
  obtain ⟨s, hs, he, hb⟩ := coverage t (by omega) (t-6) (by omega) (by omega) b
  have old {p} (hp : p ∈ s) := Finset.mem_filter.mp (hs hp)
  have htwo : 2 ∉ s := fun h => (lt_irrefl 2) (Finset.mem_Ioc.mp (old h).1).1
  let f : ℕ →₀ ℕ := Finsupp.onFinset (insert 2 s)
    (fun p => if p = 2 then 3 else if p ∈ s then 1 else 0) (by intro p; split_ifs <;> simp_all)
  have supp : f.support = insert 2 s := by ext p; simp [Finsupp.mem_support_iff, f]; split_ifs <;> simp_all
  have primes : ∀ p ∈ f.support, Nat.Prime p := by
    rw [supp]; exact (Finset.forall_mem_insert ..).mpr ⟨Nat.prime_two, fun p h => (old h).2⟩
  let n := f.prod (· ^ ·)
  have hf : n.factorization = f := Nat.prod_pow_factorization_eq_self primes
  have factors : n.primeFactors = insert 2 s := congrArg Finsupp.support hf |>.trans supp
  have hn : n ≠ 0 := fun h => by simpa [h] using factors.symm
  refine ⟨n, Nat.pos_of_ne_zero hn, ?_, ?_, ?_⟩
  · simp only [A, factors, hf, Finset.sum_insert htwo, f, Finsupp.onFinset_apply, ite_true, Nat.reduceMul]
    have eq := Finset.sum_congr (s₂ := s) rfl (fun p hp => show p * (if p = 2 then 3 else if p ∈ s then 1 else 0) = id p by
      simp [hp, ne_of_mem_of_not_mem hp htwo]); omega
  · simp only [B, factors, hf, Finset.sum_insert htwo, f, Finsupp.onFinset_apply, ite_true, Nat.reducePow]
    have eq := Finset.sum_congr (s₂ := s) rfl (fun p hp => show p ^ (if p = 2 then 3 else if p ∈ s then 1 else 0) = id p by
      simp [hp, ne_of_mem_of_not_mem hp htwo]); omega
  · have test : 3 ∈ n.primeFactors ↔ 3 ∣ n := by simp [Nat.mem_primeFactors_of_ne_zero hn, Nat.prime_three]
    simpa [← test, factors] using hb

end A185718

theorem OMA.solution : type_of% @OMA.S_oeis_a185718.main := by
  intro twins finite
  apply twins
  apply ((finite.image A).union (Set.finite_Iio 37)).subset
  intro p hp
  by_cases small : p < 37
  · exact Or.inr small
  obtain ⟨n, hn, ha, hb, _⟩ := A185718.fiber p (by omega) false
  exact Or.inl ⟨n, ⟨hn, ha ▸ hp.1, hb ▸ hp.2, by rw [ha, hb]⟩, ha⟩
