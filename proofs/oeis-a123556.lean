import OMAStatements.S_oeis_a123556

open OMA.S_oeis_a123556

private theorem mi {r n i j : ℕ} (hr : r.Prime) (hn : ¬ r ∣ n)
    (hi : i < r) (hj : j < r) (h : i * n ≡ j * n [MOD r]) : i = j :=
  (h.cancel_right_of_coprime (hr.coprime_iff_not_dvd.2 hn)).eq_of_lt_of_lt hi hj

theorem OMA.solution : type_of% @OMA.S_oeis_a123556.main := by
  classical
  intro tuples n hn p hp
  obtain ⟨hpp, hpn⟩ := hp.1
  have := hpp.two_le
  have start {L q : ℕ} (hL : p ≤ L) (hq : ∀ i < L, (q + i * n).Prime) : q = p := by
    let f (i : Fin p) : Fin p := ⟨(q + i * n) % p, Nat.mod_lt _ hpp.pos⟩
    obtain ⟨i, hi⟩ := (show f.Injective from fun i j hij => Fin.ext (mi hpp hpn i.2 j.2
      (Nat.ModEq.add_left_cancel' q (congrArg Fin.val hij)))).bijective_of_finite.2 ⟨0, hpp.pos⟩
    have heq := (Nat.prime_dvd_prime_iff_eq hpp (hq i (by omega))).1
      (Nat.dvd_of_mod_eq_zero (congrArg Fin.val hi))
    have hq' : q.Prime := by simpa using hq 0 (by omega)
    rcases (show q ≤ p by omega).lt_or_eq with h | h
    · by_contra
      exact (not_le_of_gt h) (hp.2 ⟨hq', fun hd => by
        have := (Nat.prime_dvd_prime_iff_eq hq' hpp).1 (heq ▸ dvd_add dvd_rfl (dvd_mul_of_dvd_right hd _))
        omega⟩)
    · exact h
  split_ifs with good
  · refine ⟨⟨p, good⟩, fun L ⟨q, hq⟩ => ?_⟩
    by_contra! hlt
    have := Nat.prime_dvd_prime_iff_eq hpp (start hlt.le hq ▸ hq p hlt) |>.1 (dvd_add dvd_rfl (dvd_mul_right p n))
    nlinarith
  · let H := (Finset.range (p - 1)).image (· * n)
    obtain ⟨m, hm⟩ := (tuples H fun r hr => by
      by_cases hd : r ∣ n
      · refine ⟨1, ?_⟩
        simp only [H, Finset.forall_mem_image]
        intro i _ h
        have := hr.one_lt
        simpa [Nat.ModEq, Nat.mod_eq_of_lt this] using
          ((dvd_mul_of_dvd_right hd i).modEq_zero_nat.symm.trans h)
      · refine ⟨(p - 1) * n, ?_⟩
        simp only [H, Finset.forall_mem_image, Finset.mem_range]
        intro i hi h
        have := hp.2 ⟨hr, hd⟩
        have := mi hr hd (show i < r by omega) (show p - 1 < r by omega) h
        omega).nonempty
    refine ⟨⟨m, fun i hi => hm _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 hi, rfl⟩)⟩, fun L ⟨q, hq⟩ => ?_⟩
    by_contra! hlt
    exact good fun i hi => start (by omega : p ≤ L) hq ▸ hq i (by omega)
