import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2
import Mathlib

/-! Finiteness of bounded-support solutions via Dickson’s lemma. -/

private lemma finiteProductFiber (k A B : ℕ) (hA : 0 < A) :
    {x : Fin k → ℕ | (∀ i, 0 < x i) ∧
      A * (∏ i, (1 + x i)) = B * ∏ i, x i}.Finite := by
  apply WellQuasiOrderedLE.finite_of_isAntichain
  intro x hx y hy hne hle
  obtain ⟨hxpos, hx⟩ := hx
  obtain ⟨hypos, hy⟩ := hy
  obtain ⟨j, hj⟩ : ∃ j, x j < y j := by
    by_contra! h
    exact hne (le_antisymm hle h)
  have hlt : (∏ i, ((1 + y i) * x i)) < ∏ i, ((1 + x i) * y i) := by
    apply Finset.prod_lt_prod
    · exact fun i _ => Nat.mul_pos (by omega) (hxpos i)
    · intro i _
      simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_comm (y i) (x i), Nat.add_le_add_iff_right] using hle i
    · exact ⟨j, Finset.mem_univ _, by simpa only [Nat.add_mul, Nat.one_mul, Nat.mul_comm (y j) (x j), Nat.add_lt_add_iff_right] using hj⟩
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hlt
  have hbad := Nat.mul_lt_mul_of_pos_left hlt hA
  rw [← Nat.mul_assoc, hy, ← Nat.mul_assoc, hx] at hbad
  simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hbad

private lemma splitCore (a c : ℕ) (ha : a ≠ 0) (hc : Odd c) :
    (∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q)) =
      (1+2^a)*(∏ q ∈ c.primeFactors, (1+q^c.factorization q)) := by
  have hn : c ≠ 0 := by obtain ⟨d, hd⟩ := hc; omega
  have hd : ¬ 2 ∣ c := by obtain ⟨d, hd⟩ := hc; omega
  have hm : 2 ∉ c.primeFactors := fun h => hd (Nat.dvd_of_mem_primeFactors h)
  rw [Nat.primeFactors_mul (by positivity) hn, Nat.primeFactors_prime_pow ha Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert hm]
  simp only [Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) hn,
    Finsupp.add_apply, Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hd, add_zero]
  congr 1
  apply Finset.prod_congr rfl
  intro q hq
  have hq2 : 2 ≠ q := fun e => hm (e ▸ hq)
  simp [Finsupp.single_eq_of_ne hq2.symm]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R16_H1_R2.H1 := by
  classical
  intro c K hc
  let A := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hA : 0 < A := Finset.prod_pos fun _ _ => by omega
  let T (k : Fin (K+1)) := {x : Fin (k.val+1) → ℕ | (∀ i, 0 < x i) ∧
    A * (∏ i, (1+x i)) = (2*c) * ∏ i, x i}
  let U (k : Fin (K+1)) := (fun x : Fin (k.val+1) → ℕ => Nat.log 2 (x 0)) '' T k
  have hU : (⋃ k, U k).Finite := Set.finite_iUnion fun k =>
    (finiteProductFiber _ _ _ hA).image _
  apply (hU.insert 0).subset
  intro a ha
  obtain ⟨S, hK, hp, he⟩ := ha
  by_cases hz : a = 0
  · simp [hz]
  apply Set.mem_insert_of_mem
  let k : Fin (K+1) := ⟨S.card, by omega⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k, ?_⟩
  let p := S.orderEmbOfFin rfl
  let x : Fin (k.val+1) → ℕ := Fin.cons (2^a) p
  have prodMap (f : ℕ → ℕ) : (∏ i, f (p i)) = ∏ q ∈ S, f q := by
    conv_rhs => rw [← S.map_orderEmbOfFin_univ rfl]
    rw [Finset.prod_map]
    rfl
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    refine Fin.cases (by change 0 < (2:ℕ)^a; positivity) (fun j => ?_) i
    exact (hp _ (S.orderEmbOfFin_mem rfl j)).1.pos
  · change A * (∏ i, (1+x i)) = (2*c) * ∏ i, x i
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp only [x, Fin.cons_zero, Fin.cons_succ]
    rw [prodMap (fun q => 1+q), prodMap (fun q => q)]
    rw [splitCore a c hz hc] at he
    simpa [A, mul_assoc, mul_comm, mul_left_comm] using he
  · simp [x, Nat.log_pow]
