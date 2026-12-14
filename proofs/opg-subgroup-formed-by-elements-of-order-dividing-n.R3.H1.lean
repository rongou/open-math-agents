import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3
import Mathlib.GroupTheory.Sylow

/-!
# Converse of Lagrange's theorem for finite nilpotent groups

Proves `OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3.H1`:
for any finite nilpotent group `G` and any positive divisor `n` of `|G|`,
there exists a subgroup `H ≤ G` of cardinality `n`.

By `Group.isNilpotent_of_finite_tfae`, every Sylow `p`-subgroup of `G` is normal
(hence unique), and `G` is isomorphic to the direct product of its Sylow subgroups.
For each prime factor `p` of `|G|`, Sylow's theorem produces a subgroup of order
`p ^ (n.factorization p)` inside the unique Sylow `p`-subgroup of `G`.
Taking their product inside the direct product and transporting across the
isomorphism yields a subgroup of `G` of order `n`.
-/

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R3.H1 := by
  intro G _ _ hnil n hn hdvd
  have hcardG_pos : 0 < Nat.card G := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos
  have hdvd' : n ∣ Nat.card G := by
    rwa [Nat.card_eq_fintype_card]
  have htfae := @Group.isNilpotent_of_finite_tfae G _ _
  have hnorm : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), (↑P : Subgroup G).Normal :=
    (htfae.out 0 3).mp hnil
  obtain ⟨e⟩ := (htfae.out 0 4).mp hnil
  have hK : ∀ (p : (Nat.card G).primeFactors) (P : Sylow p.1 G),
      ∃ K : Subgroup (P : Subgroup G), Nat.card K = p.1 ^ (n.factorization p.1) := by
    intro p P
    have hp : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    have hle : n.factorization p.1 ≤ (Nat.card G).factorization p.1 :=
      (Nat.factorization_le_iff_dvd hn.ne' hcardG_pos.ne').mpr hdvd' p.1
    have hpow_dvd : p.1 ^ (n.factorization p.1) ∣ Nat.card (P : Subgroup G) := by
      rw [Sylow.card_eq_multiplicity P]
      exact Nat.pow_dvd_pow p.1 hle
    exact Sylow.exists_subgroup_card_pow_prime p.1 hpow_dvd
  choose K hK_card using hK
  let Hpi : Subgroup (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p.1 G, (P : Subgroup G)) :=
    Subgroup.pi Set.univ fun p => Subgroup.pi Set.univ fun P => K p P
  refine ⟨e.mapSubgroup Hpi, ?_⟩
  rw [Subgroup.card_mapSubgroup]
  have hcard_Hpi : Nat.card Hpi =
      ∏ p : (Nat.card G).primeFactors,
        Nat.card (Subgroup.pi Set.univ fun P : Sylow p.1 G => K p P) := by
    have e1 : Hpi ≃ ∀ p : (Nat.card G).primeFactors,
        Subgroup.pi Set.univ fun P : Sylow p.1 G => K p P :=
      { toFun := fun x p => ⟨x.1 p, fun P _ => x.2 p (Set.mem_univ p) P (Set.mem_univ P)⟩
        invFun := fun x => ⟨fun p => (x p).1, fun p _ P _ => (x p).2 P (Set.mem_univ P)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e1, Nat.card_pi]
  rw [hcard_Hpi]
  have hcard_factor : ∀ p : (Nat.card G).primeFactors,
      Nat.card (Subgroup.pi Set.univ fun P : Sylow p.1 G => K p P) =
        p.1 ^ (n.factorization p.1) := by
    intro p
    have hp : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    let P0 : Sylow p.1 G := Classical.arbitrary _
    letI : Unique (Sylow p.1 G) := Sylow.unique_of_normal P0 (hnorm p.1 P0)
    have e2 : (Subgroup.pi Set.univ fun P : Sylow p.1 G => K p P) ≃ ∀ P : Sylow p.1 G, K p P :=
      { toFun := fun x P => ⟨x.1 P, x.2 P (Set.mem_univ P)⟩
        invFun := fun x => ⟨fun P => (x P).1, fun P _ => (x P).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e2, Nat.card_congr (Equiv.piUnique _), hK_card p default]
  simp_rw [hcard_factor]
  rw [Finset.prod_coe_sort (Nat.card G).primeFactors (fun p => p ^ n.factorization p)]
  have hsub : n.primeFactors ⊆ (Nat.card G).primeFactors :=
    Nat.primeFactors_mono hdvd' hcardG_pos.ne'
  rw [← Finset.prod_subset hsub]
  · exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  · intro p _ hp_not
    have hfac : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp_not)
    rw [hfac, pow_zero]
