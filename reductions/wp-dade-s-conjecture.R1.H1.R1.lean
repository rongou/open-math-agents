import OMAReductions.R_wp_dade_s_conjecture_R1

/-!
Sub-reduction of Dade's conjecture for solvable finite groups (OMA.R_wp_dade_s_conjecture_R1.H1)
into three regimes after establishing two unconditional local-global structural results:
1. Super-Sylow defect vanishing (alternatingCount_eq_zero_of_sylow_exp_lt): whenever
   padicValNat p (Nat.card G) < d, every subgroup H of G has padicValNat p (Nat.card H) < d,
   forcing localCount p d P chi H = 0 for all H and hence alternatingCount p d P chi = 0.
2. Prime-Sylow radical chain collapse (chain_length_le_one_of_padicValNat_eq_one): whenever
   padicValNat p (Nat.card G) = 1, every non-trivial strictly increasing p-subgroup chain C
   satisfies C.length <= 1.

The remaining range d <= padicValNat p (Nat.card G) with 1 <= padicValNat p (Nat.card G) splits into:
- H1: Nilpotent finite groups (Group.IsNilpotent G).
- H2: Non-nilpotent solvable finite groups with prime-order Sylow p-subgroups
  (padicValNat p (Nat.card G) = 1, d <= 1, with collapsed chain length C.length <= 1).
- H3: Non-nilpotent solvable finite groups with higher Sylow p-subgroups
  (2 <= padicValNat p (Nat.card G), d <= padicValNat p (Nat.card G)).
-/

open OMA.S_wp_dade_s_conjecture

namespace OMA.R_wp_dade_s_conjecture_R1_H1_R1

private lemma alternatingCount_eq_zero_of_sylow_exp_lt {G : Type} [Group G] [Finite G]
    {p d : ℕ} (hp : p.Prime) (P : Ideal AlgebraicIntegers) (χ : IrreducibleCharacter G)
    (hlt : padicValNat p (Nat.card G) < d) :
    alternatingCount p d P χ = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hloc : ∀ H : Subgroup G, localCount p d P χ H = 0 := by
    intro H
    have hdvdG : p ^ padicValNat p (Nat.card H) ∣ Nat.card G :=
      dvd_trans pow_padicValNat_dvd (Subgroup.card_subgroup_dvd_card H)
    have hle : padicValNat p (Nat.card H) ≤ padicValNat p (Nat.card G) :=
      (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hdvdG
    have hemp : IsEmpty {φ : IrreducibleCharacter H // defect p φ = d ∧ InducesToBlock P H φ χ} := by
      refine ⟨fun ⟨φ, hdef, _⟩ => ?_⟩
      have hlt_φ : defect p φ < d :=
        lt_of_le_of_lt ((Nat.sub_le _ _).trans hle) hlt
      exact (ne_of_lt hlt_φ) hdef
    unfold localCount
    exact @Nat.card_of_isEmpty _ hemp
  unfold alternatingCount
  apply finsum_eq_zero_of_forall_eq_zero
  intro C
  by_cases hc : IsPChain p C
  · simp [hc, hloc]
  · simp [hc]

private lemma chain_length_le_one_of_padicValNat_eq_one {G : Type} [Group G] [Finite G]
    {p : ℕ} (hp : p.Prime) (hval : padicValNat p (Nat.card G) = 1)
    (C : List (Subgroup G)) (hC : IsPChain p C) :
    C.length ≤ 1 := by
  match C with
  | [] => simp
  | [_] => simp
  | Q₁ :: Q₂ :: rest =>
    exfalso
    have : Fact p.Prime := ⟨hp⟩
    rcases hC with ⟨hpair, hmem⟩
    have hlt : Q₁ < Q₂ := (List.pairwise_cons.mp hpair).1 Q₂ List.mem_cons_self
    obtain ⟨hne₁, hp₁⟩ := hmem Q₁ List.mem_cons_self
    obtain ⟨_, hp₂⟩ := hmem Q₂ (List.mem_cons_of_mem Q₁ List.mem_cons_self)
    have hcard₁ : 1 < Nat.card Q₁ := (Subgroup.one_lt_card_iff_ne_bot Q₁).mpr hne₁
    have hcard₁₂ : Nat.card Q₁ < Nat.card Q₂ :=
      Set.ncard_lt_ncard (SetLike.coe_ssubset_coe.mpr hlt)
    obtain ⟨k₁, hk₁⟩ := IsPGroup.iff_card.mp hp₁
    obtain ⟨k₂, hk₂⟩ := IsPGroup.iff_card.mp hp₂
    have hk₁_pos : 1 ≤ k₁ := by
      rcases k₁ with _ | k₁
      · rw [pow_zero] at hk₁
        omega
      · omega
    have hk₁₂ : k₁ < k₂ := by
      rw [hk₁, hk₂] at hcard₁₂
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp hcard₁₂
    have hk₂_ge : 2 ≤ k₂ := by omega
    have hdvd₂ : p ^ 2 ∣ Nat.card Q₂ := by
      rw [hk₂]
      exact pow_dvd_pow p hk₂_ge
    have hdvdG : p ^ 2 ∣ Nat.card G :=
      dvd_trans hdvd₂ (Subgroup.card_subgroup_dvd_card Q₂)
    have hval_ge : 2 ≤ padicValNat p (Nat.card G) :=
      (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hdvdG
    omega

def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsNilpotent G → ∀ (p : ℕ),
    p.Prime → 1 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ padicValNat p (Nat.card G) → alternatingCount p d P χ = 0

def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ Group.IsNilpotent G → ∀ (p : ℕ),
    p.Prime → padicValNat p (Nat.card G) = 1 → TrivialPCore (G := G) p →
    (∀ C : List (Subgroup G), IsPChain p C → C.length ≤ 1) →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ 1 → alternatingCount p d P χ = 0

def H3 : Prop :=
  ∀ (G : Type) [Group G] [Finite G], Group.IsSolvable G → ¬ Group.IsNilpotent G → ∀ (p : ℕ),
    p.Prime → 2 ≤ padicValNat p (Nat.card G) → TrivialPCore (G := G) p →
    ∀ (P : Ideal AlgebraicIntegers), P.IsMaximal → (p : AlgebraicIntegers) ∈ P →
    ∀ (χ : IrreducibleCharacter G),
      (∃ ψ : IrreducibleCharacter G, SameBlock P χ ψ ∧ 0 < defect p ψ) →
      ∀ d : ℕ, d ≤ padicValNat p (Nat.card G) → alternatingCount p d P χ = 0

theorem main : H1 → H2 → H3 → OMA.R_wp_dade_s_conjecture_R1.H1 := by
  intro h1 h2 h3 G _ _ hsolv p hp hdvd hcore P hPmax hpP χ hpos d
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : p ^ 1 ∣ Nat.card G := by simpa using hdvd
  have hval_ge : 1 ≤ padicValNat p (Nat.card G) :=
    (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mp hp1
  rcases lt_or_ge (padicValNat p (Nat.card G)) d with hlt | hle
  · exact alternatingCount_eq_zero_of_sylow_exp_lt hp P χ hlt
  · by_cases hnil : Group.IsNilpotent G
    · exact h1 G hnil p hp hval_ge hcore P hPmax hpP χ hpos d hle
    · rcases eq_or_lt_of_le hval_ge with hval1 | hval2
      · have hval_eq : padicValNat p (Nat.card G) = 1 := hval1.symm
        have hd1 : d ≤ 1 := hval_eq ▸ hle
        exact h2 G hsolv hnil p hp hval_eq hcore
          (chain_length_le_one_of_padicValNat_eq_one hp hval_eq) P hPmax hpP χ hpos d hd1
      · exact h3 G hsolv hnil p hp hval2 hcore P hPmax hpP χ hpos d hle

end OMA.R_wp_dade_s_conjecture_R1_H1_R1
