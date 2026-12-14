import OMAReductions.R_Singmaster_singmaster_R1_H3_R2

/-! Uniform multiplicity when a large prime power divides the binomial value. -/

namespace OMA.SingmasterPrimePower

private theorem col_mono {n i j : ℕ} (h : i ≤ j) (hj : j ≤ n / 2) :
    n.choose i ≤ n.choose j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    subst i
    exact le_rfl
  | succ j ih =>
    rcases eq_or_lt_of_le h with e | e
    · rw [e]
    · exact (ih (by omega) (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

private theorem row_eq {n m k : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) (hm : k ≤ m)
    (he : n.choose k = m.choose k) : n = m := by
  have step (a b : ℕ) (ha : k ≤ a) (hab : a < b) : a.choose k < b.choose k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hp : 0 < a.choose j := Nat.choose_pos (by omega)
    have hs : a.choose (j + 1) < (a + 1).choose (j + 1) := by
      rw [Nat.choose_succ_succ']; omega
    exact hs.trans_le (Nat.choose_le_choose _ (by omega))
  rcases lt_trichotomy n m with h | h | h
  · exact False.elim ((step n m hn h).ne he)
  · exact h
  · exact False.elim ((step m n hm h).ne he.symm)

private theorem edge_bound (r n k t : ℕ) (hhalf : k ≤ n / 2)
    (ht : n.choose k = t) (hcap : t ≤ n ^ r) :
    k ≤ 2 ^ (r + 1) * (r + 1).factorial + 2 * (r + 1) := by
  let s := r + 1
  let M := 2 ^ s * s.factorial
  change k ≤ M + 2 * s
  by_contra! h
  have hns : s ≤ n := by omega
  have hsmall : n.choose s ≤ t := (col_mono (by omega) hhalf).trans_eq ht
  have hdesc : (n + 1 - s) ^ s ≤ s.factorial * t := by
    calc
      _ ≤ n.descFactorial s := Nat.pow_sub_le_descFactorial n s
      _ = s.factorial * n.choose s := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ _ := Nat.mul_le_mul_left _ hsmall
  have hpow : n ^ s ≤ M * n ^ r := by
    calc
      _ ≤ (2 * (n + 1 - s)) ^ s := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ s * (n + 1 - s) ^ s := mul_pow ..
      _ ≤ 2 ^ s * (s.factorial * t) := Nat.mul_le_mul_left _ hdesc
      _ = M * t := by simp only [M, mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ hcap
  have hlt : M * n ^ r < n * n ^ r :=
    mul_lt_mul_of_pos_right (by omega) (pow_pos (by omega) _)
  exact hlt.not_ge (by simpa only [s, pow_succ, Nat.mul_comm (n ^ r) n] using hpow)

private theorem large_has_few : OMA.R_Singmaster_singmaster_R1_H3_R2.H1 := by
  intro r _
  let N := 2 ^ (r + 1) * (r + 1).factorial + 2 * (r + 1)
  refine ⟨2 * N + 1, ?_⟩
  rintro t ht ⟨p, e, hp, _, hdp, htr⟩
  have cap (n k : ℕ) (hkn : k < n) (heq : n.choose k = t) : t ≤ n ^ r := by
    have he : e ≤ (n.choose k).factorization p :=
      (hp.pow_dvd_iff_le_factorization (by omega)).mp (by rwa [heq])
    have hpn : p ^ e ≤ n :=
      (pow_le_pow_right₀ hp.one_lt.le he).trans (Nat.pow_factorization_choose_le (by omega))
    exact htr.trans (Nat.pow_le_pow_left hpn r)
  have symm (n k : ℕ) (hkn : k < n) (heq : n.choose k = t) : n.choose (n - k) = t := by
    rw [Nat.choose_symm hkn.le, heq]
  constructor
  · apply (Set.finite_Iic (2 * t, t)).subset
    rintro ⟨n,k⟩ ⟨hk, hkn, heq⟩
    have b (j : ℕ) (hj : j < n) : j + 1 ≤ n.choose j := by
      simpa only [Nat.choose_succ_self_right] using Nat.choose_le_choose j hj
    have hb := b k hkn
    have hb' := b (n-k) (by omega)
    rw [heq] at hb
    rw [symm n k hkn heq] at hb'
    exact ⟨by omega, by omega⟩
  · let code : ℕ × ℕ → ℕ := fun x =>
      if x.2 ≤ x.1 - x.2 then x.2 else N + (x.1 - x.2)
    have maps : ∀ x ∈ Singmaster.solutions t, code x ∈ Set.Iio (2 * N + 1) := by
      rintro ⟨n,k⟩ ⟨hk, hkn, heq⟩
      change (if k ≤ n - k then k else N + (n - k)) < 2 * N + 1
      split_ifs with h
      · have hb : k ≤ N := edge_bound r n k t (by omega) heq (cap n k hkn heq)
        omega
      · have hb : n - k ≤ N := edge_bound r n (n-k) t (by omega) (symm n k hkn heq)
          (cap n k hkn heq)
        omega
    have inj : Set.InjOn code (Singmaster.solutions t) := by
      rintro ⟨n,k⟩ ⟨hk, hkn, heq⟩ ⟨m,j⟩ ⟨hj, hjm, hfe⟩ hc
      change (if k ≤ n - k then k else N + (n - k)) =
        (if j ≤ m - j then j else N + (m - j)) at hc
      split_ifs at hc with hn hm hm
      · subst j
        have hn' := row_eq hk hkn.le hjm.le (heq.trans hfe.symm)
        subst m; rfl
      · have hb : k ≤ N := edge_bound r n k t (by omega) heq (cap n k hkn heq)
        omega
      · have hb : j ≤ N := edge_bound r m j t (by omega) hfe (cap m j hjm hfe)
        omega
      · have hj' : n - k = m - j := by omega
        have hchoose : n.choose (n-k) = m.choose (n-k) := by
          rw [symm n k hkn heq, hj', symm m j hjm hfe]
        have hnm : n = m := row_eq (by omega) (by omega) (by omega) hchoose
        subst m
        have hkj : k = j := by omega
        subst j; rfl
    simpa only [Set.ncard_Iio_nat] using Set.ncard_le_ncard_of_injOn code maps inj

end OMA.SingmasterPrimePower

/-- Kummer's valuation bound makes the value at most a fixed power of its row;
only boundedly many edge columns can satisfy that condition. -/
theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H3_R2.H1 :=
  OMA.SingmasterPrimePower.large_has_few
