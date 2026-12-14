import OMAReductions.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `CongruentNumber.Tunnell_even_converse.R1.H2.R1.H2.R1.H1`

Proves both conjuncts of `H1`:
1. Every even squarefree `n ≥ 127` factors as `n = 2 * m` with `m` odd, squarefree, and `65 ≤ m`
   (since `m` cannot be divisible by `2` without `4 ∣ n`, and `2 * 64 = 128` is even).
2. Any `ℤ`-module `G : Type` with `Module.rank ℤ G < ℵ₀` containing a non-torsion element `P`
   admits a `ℤ`-linearly independent `Fin 1`-family `fun _ => P`, hence `1 ≤ Module.rank ℤ G`
   (`LinearIndependent.cardinal_le_rank`), and passing to `Cardinal.toNat` gives
   `1 ≤ Module.finrank ℤ G`.
-/

namespace OMA.CongruentNumberEvenFactorRankH1

private lemma even_squarefree_factor (n : ℕ) (hn : 127 ≤ n) (hsq : Squarefree n)
    (heven : Even n) :
    ∃ m : ℕ, n = 2 * m ∧ Odd m ∧ Squarefree m ∧ 65 ≤ m := by
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp heven
  have hsqm : Squarefree m := hsq.squarefree_of_dvd ⟨2, hm.trans (mul_comm 2 m)⟩
  have hodd : Odd m := by
    rw [← Nat.not_even_iff_odd]
    intro hm_even
    obtain ⟨k, hk⟩ := even_iff_two_dvd.mp hm_even
    have hdvd4 : 2 * 2 ∣ n := ⟨k, by rw [hm, hk]; ring⟩
    have hu : IsUnit (2 : ℕ) := hsq 2 hdvd4
    rw [Nat.isUnit_iff] at hu
    omega
  have hm65 : 65 ≤ m := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  exact ⟨m, hm, hodd, hsqm, hm65⟩

private lemma one_le_finrank_of_nontorsion (G : Type) [AddCommGroup G]
    (hfin : Module.rank ℤ G < Cardinal.aleph0)
    (hnt : ∃ P : G, ∀ k : ℤ, k ≠ 0 → k • P ≠ 0) :
    1 ≤ Module.finrank ℤ G := by
  obtain ⟨P, hP⟩ := hnt
  have hli : LinearIndependent ℤ (fun _ : Fin 1 => P) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.sum_univ_one] at hg
    fin_cases i
    by_contra hne
    exact hP (g 0) hne hg
  have hrank : ((1 : ℕ) : Cardinal) ≤ Module.rank ℤ G := by
    simpa only [Cardinal.mk_fin] using hli.cardinal_le_rank
  have hle := Cardinal.toNat_le_toNat hrank hfin
  rwa [Cardinal.toNat_natCast] at hle

end OMA.CongruentNumberEvenFactorRankH1

theorem OMA.solution :
    OMA.R_CongruentNumber_Tunnell_even_converse_R1_H2_R1_H2_R1.H1 :=
  ⟨OMA.CongruentNumberEvenFactorRankH1.even_squarefree_factor,
    OMA.CongruentNumberEvenFactorRankH1.one_le_finrank_of_nontorsion⟩
