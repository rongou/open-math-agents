import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R4.H1,
-- solved in proofs/Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4.H1.lean (LTS c3af89f). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c3af89f11f062f6a645ce4b08a52d443f2152a0e/proofs/Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4.H1.lean (via LTS Wiki)

/-! Proof of `Erdos396.erdos_396.R3.H2.R1.H2.R1.H2.R1.H2.R4.H1`. -/

-- Credit: @Lexovian

private lemma prod_range_succ_eq_factorial_17 (m : ℕ) :
    ∏ i ∈ Finset.range m, (i + 1) = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R4.H1 := by
  intro k B hB hkB
  dsimp only
  set S : Finset ℕ := (Finset.range (B + 1)).filter Nat.Prime
  set P : ℕ := ∏ q ∈ S, q
  set M : ℕ := (k + 1).factorial * P
  have hP_pos : 0 < P := Finset.prod_pos fun q hq => (Finset.mem_filter.mp hq).2.pos
  have h2memS : 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
  have h2leP : 2 ≤ P := Nat.le_of_dvd hP_pos (Finset.dvd_prod_of_mem _ h2memS)
  have hkM : k + 1 < M := by
    have hfac_ge : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial (k + 1)
    change k + 1 < (k + 1).factorial * P
    nlinarith
  refine ⟨hkM, ?_, ?_⟩
  · intro p hp hpdvd
    rcases hp.dvd_mul.mp hpdvd with hfac | hP
    · have := hp.dvd_factorial.mp hfac
      omega
    · obtain ⟨q, hqS, hpq⟩ := hp.prime.exists_mem_finset_dvd hP
      have hq := Finset.mem_filter.mp hqS
      have hpeq : p = q := ((hq.2.dvd_iff_eq hp.ne_one).mp hpq).symm
      have hqlt : q < B + 1 := Finset.mem_range.mp hq.1
      omega
  · intro t
    set n : ℕ := M * (t + 1) - 1
    have hMle : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (Nat.succ_pos t)
    have hkn : k < n := by omega
    have hn1 : n + 1 = M * (t + 1) := by omega
    refine ⟨hkn, fun p hp hpB => ?_⟩
    set v : ℕ := (k + 1).factorial.factorization p
    have hv_eq : v = padicValNat p (k + 1).factorial := Nat.factorization_def _ hp
    have hpmemS : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
    have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem _ hpmemS
    have hpv_dvd : p ^ (v + 1) ∣ n + 1 := by
      have h1 : p ^ (v + 1) ∣ M := by
        rw [pow_succ]
        exact mul_dvd_mul (Nat.ordProj_dvd _ _) hp_dvd_P
      rw [hn1]
      exact h1.trans (dvd_mul_right M (t + 1))
    refine ⟨hv_eq ▸ hpv_dvd, ?_⟩
    have hterm : ∀ i ∈ Finset.range (k + 1),
        padicValNat p (n - i) ≤ (i + 1).factorization p := by
      intro i hi
      have hik : i < k + 1 := Finset.mem_range.mp hi
      rw [← Nat.factorization_def (n - i) hp]
      set u : ℕ := (i + 1).factorization p
      have hu_le : u ≤ v := by
        have hidvd : i + 1 ∣ (k + 1).factorial :=
          Nat.dvd_factorial (Nat.succ_pos i) (by omega)
        exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp
          ((Nat.ordProj_dvd (i + 1) p).trans hidvd)
      by_contra hlt
      push Not at hlt
      have hni : p ^ (u + 1) ∣ n - i :=
        (hp.pow_dvd_iff_le_factorization (by omega)).mpr (Nat.succ_le_of_lt hlt)
      have hsum : p ^ (u + 1) ∣ n + 1 :=
        (pow_dvd_pow p (by omega : u + 1 ≤ v + 1)).trans hpv_dvd
      have heq : (n + 1) - (n - i) = i + 1 := by omega
      have hi1 : p ^ (u + 1) ∣ i + 1 := heq ▸ Nat.dvd_sub hsum hni
      have hle : u + 1 ≤ u :=
        (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero i)).mp hi1
      omega
    have hsum_le : ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i) ≤ v := by
      calc
        ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
            ≤ ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p :=
              Finset.sum_le_sum hterm
        _ = v := by
              show ∑ i ∈ Finset.range (k + 1), (i + 1).factorization p =
                (k + 1).factorial.factorization p
              rw [← prod_range_succ_eq_factorial_17 (k + 1),
                Nat.factorization_prod (fun i _ => Nat.succ_ne_zero i),
                Finsupp.finsetSum_apply]
    omega
