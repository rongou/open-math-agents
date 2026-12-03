import FormalConjectures.ErdosProblems.«1100»

-- Problem: Erdős Problem 1100 — eq omega
-- Upstream: formal-conjectures FormalConjectures/ErdosProblems/1100.lean:177 (declaration Erdos1100.erdos_1100.variants.eq_omega)
-- Credit: @ldy985 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.ex (k : ℕ) : ∃ n : ℕ, 0 < n ∧ Squarefree n ∧ n.primeFactors.card = k ∧
    ∀ d d' : ℕ, d ∣ n → d' ∣ n → d < d' → d.Coprime d' → ¬ d'.Prime →
      ∃ e, e ∣ n ∧ d < e ∧ e < d' := by
  induction k with
  | zero => exact ⟨1, one_pos, squarefree_one, by simp, fun d d' a b h _ _ => by simp_all [Nat.dvd_one]⟩
  | succ k ih =>
    obtain ⟨n, hn, hsq, hc, hQ⟩ := ih
    obtain ⟨p, hpn, hp⟩ := Nat.exists_infinite_primes (n + 1)
    have hnd : ¬ p ∣ n := fun h => by have := Nat.le_of_dvd hn h; omega
    have hx {x} (hx : x ∣ n * p) (h : ¬ p ∣ x) : x ∣ n :=
      (hp.coprime_iff_not_dvd.2 h).symm.dvd_of_dvd_mul_right hx
    have hm : 0 < n * p := Nat.mul_pos hn hp.pos
    refine ⟨n * p, hm, Nat.squarefree_mul_iff.2
      ⟨(hp.coprime_iff_not_dvd.2 hnd).symm, hsq, hp.prime.squarefree⟩, ?_,
      fun d d' hd hd' hlt hdd' hnp => ?_⟩
    · rw [Nat.primeFactors_mul hn.ne' hp.ne_zero, hp.primeFactors,
        Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.2 fun h =>
          hnd (Nat.dvd_of_mem_primeFactors h)), hc, Finset.card_singleton]
    · have := Nat.le_of_dvd hm hd'
      by_cases hpd' : p ∣ d'
      · have hpd : ¬ p ∣ d := fun h => hp.ne_one (Nat.eq_one_of_dvd_coprimes hdd' h hpd')
        exact ⟨p, dvd_mul_left p n, by have := Nat.le_of_dvd hn (hx hd hpd); omega,
          by have := Nat.le_of_dvd (by omega) hpd'; exact lt_of_le_of_ne this fun h => hnp (h ▸ hp)⟩
      · have hpd : ¬ p ∣ d := fun h => by
          have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd hm) h
          have := Nat.le_of_dvd hn (hx hd' hpd')
          omega
        obtain ⟨e, he, h1, h2⟩ := hQ d d' (hx hd hpd) (hx hd' hpd') hlt hdd' hnp
        exact ⟨e, he.mul_right p, h1, h2⟩

theorem OMA.solution : type_of% @Erdos1100.erdos_1100.variants.eq_omega := by
  intro k
  obtain ⟨n, hn, hsq, hc, hQ⟩ := OMA.ex k
  have hω : ArithmeticFunction.cardDistinctFactors n = n.primeFactors.card := by
    exact (List.card_toFinset _).symm
  have h1 := Erdos1100.erdos_1100.variants.omega_le n hn
  have hf : (Set.ofPred (· ∣ n)).Finite :=
    (Set.finite_Iic n).subset fun d hd => Nat.le_of_dvd hn hd
  have hcard : hf.toFinset.card = n.divisors.card := by
    congr 1
    ext d
    simp [hn.ne']
  have h2 : Erdos1100.tauPerp n ≤ n.primeFactors.card := by
    refine Finset.card_le_card_of_injOn (fun i => Nat.nth (· ∣ n) ((i : ℕ) + 1)) (fun i hi => ?_)
      fun i _ j _ hij => ?_
    · have hi0 := i.isLt
      have hi1 : (i : ℕ) + 1 < hf.toFinset.card := by rw [hcard]; omega
      have hb : Nat.nth (· ∣ n) ((i : ℕ) + 1) ∣ n := Nat.nth_mem_of_lt_card hf hi1
      refine Nat.mem_primeFactors.2 ⟨?_, hb, hn.ne'⟩
      by_contra hnp
      obtain ⟨e, he, h1, h2⟩ := hQ _ _ (Nat.nth_mem_of_lt_card hf (by omega)) hb
        (Nat.nth_lt_nth_of_lt_card hf (Nat.lt_succ_self _) hi1) (by simpa using hi) hnp
      have := Nat.le_nth_of_lt_nth_succ (p := (· ∣ n)) h2 he
      omega
    · apply Fin.ext
      exact Nat.add_right_cancel (Nat.nth_injOn hf
        (by rw [Set.mem_Iio, hcard]; omega)
        (by rw [Set.mem_Iio, hcard]; omega) hij)
  exact ⟨n, hsq, hω.trans hc, by omega⟩
