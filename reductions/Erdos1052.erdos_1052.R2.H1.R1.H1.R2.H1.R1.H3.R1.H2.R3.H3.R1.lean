import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3

/-! Bound overlap primes using the Fermat index and the distinct prime factor count. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1

/-- At fixed factor count, the unitary abundancy equation has finitely many
solutions. Ordering the full prime powers gives the usual finite branching
argument for products of factors of the form 1 + 1 / x. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    n.primeFactors.card = k → n ≤ B

/-- For sufficiently many distinct prime factors, the residual odd part is
coprime to every distinguished Fermat number of sufficiently large index.
The two cutoffs allow either the index or the factor count to stay small. -/
def H2 : Prop :=
  ∃ K S : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < padicValNat 2 n →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    4 ≤ (n.primeFactors.filter (fun q => q ≠ 2 ∧ n.factorization q = 1)).card →
    K < n.primeFactors.card → S < (n.factorization 2).factorization 2 →
    Nat.Coprime (2 ^ (2 ^ (n.factorization 2).factorization 2) + 1)
      ((n / 2 ^ padicValNat 2 n) / (2 ^ padicValNat 2 n + 1))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3.H3 := by
  classical
  intro hcount hcop
  choose B hB using hcount
  obtain ⟨K, S, h⟩ := hcop
  let M := (Finset.range (K + 1)).sup B
  refine ⟨Finset.Iic (max M (2 ^ (2 ^ S) + 1)), ?_⟩
  intro n hn ha hd hc
  dsimp only
  intro p hp hg
  apply Finset.mem_Iic.mpr
  have hF := hg.trans (Nat.gcd_dvd_left _ _)
  have hP := hg.trans (Nat.gcd_dvd_right _ _)
  by_cases hs : (n.factorization 2).factorization 2 ≤ S
  · apply le_trans (Nat.le_of_dvd (by positivity) hF) (le_trans _ (le_max_right _ _))
    gcongr <;> norm_num
  by_cases hk : n.primeFactors.card ≤ K
  · have hn0 : n ≠ 0 := by
      rintro rfl
      simp at ha
    have hodd : 0 < n / 2 ^ padicValNat 2 n :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0)
        pow_padicValNat_dvd) (by positivity)
    have hpos := Nat.div_pos (Nat.le_of_dvd hodd hd) (by positivity)
    exact (Nat.le_of_dvd hpos hP).trans ((Nat.div_le_self _ _).trans
      ((Nat.div_le_self _ _).trans ((hB _ n hn rfl).trans
        ((Finset.le_sup (f := B) (Finset.mem_range.mpr (by omega : n.primeFactors.card < K + 1))).trans
          (le_max_left M _)))))
  · have hunit := h n hn ha hd hc (by omega) (by omega)
    exact False.elim (hp.not_dvd_one (hunit ▸ hg : p ∣ 1))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H3_R1_H2_R3_H3_R1
