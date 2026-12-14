import OMAReductions.R_mo_121719_R1
import Mathlib

/-!
Proof of `OMA.R_mo_121719_R1.H1` (Brunault's Sylow embedding theorem for `p`-groups).
Credit: @bigdegenenergy

Every group `H` of order `p ^ n` embeds via Cayley's theorem into `Equiv.Perm (Fin (p ^ n))`.
Its image is a `p`-subgroup, so it is contained in some Sylow `p`-subgroup `Q`, which is
isomorphic to a fixed Sylow `p`-subgroup `P` of `Equiv.Perm (Fin (p ^ n))`. By Sylow's theorem
and Legendre's formula, `Nat.card P = p ^ ((p ^ n - 1) / (p - 1))`.
-/

private lemma padicValNat_factorial_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ) :
    padicValNat p (Nat.factorial (p ^ n)) = (p ^ n - 1) / (p - 1) := by
  have hp : p.Prime := Fact.out
  have hmul : (p - 1) * padicValNat p (Nat.factorial (p ^ n)) = p ^ n - 1 := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', padicValNat_factorial_mul, mul_add, ih]
      have h1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      have h2 : 1 ≤ p := hp.one_le
      have h3 : 1 ≤ p * p ^ k := by
        rw [← pow_succ']
        exact Nat.one_le_pow (k + 1) p hp.pos
      zify [h1, h2, h3]
      ring
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  rw [← hmul, Nat.mul_div_cancel_left _ hp1]

theorem OMA.solution : OMA.R_mo_121719_R1.H1 := by
  intro p hp n
  have : Fact p.Prime := ⟨hp⟩
  let S := Equiv.Perm (Fin (p ^ n))
  have hbot : IsPGroup p (⊥ : Subgroup S) :=
    IsPGroup.iff_card.mpr ⟨0, by simp⟩
  obtain ⟨P, -⟩ := hbot.exists_le_sylow
  refine ⟨(P : Subgroup S), inferInstance, ?_, ?_⟩
  · rw [Sylow.card_eq_multiplicity, Nat.card_eq_fintype_card, Fintype.card_perm,
      Fintype.card_fin, Nat.factorization_def _ hp, padicValNat_factorial_prime_pow]
  · intro H _ hH
    have hH_ne : Nat.card H ≠ 0 := by
      rw [hH]
      exact pow_ne_zero n hp.ne_zero
    have : Finite H := Nat.finite_of_card_ne_zero hH_ne
    let _ : Fintype H := Fintype.ofFinite H
    have hH_fin : Fintype.card H = p ^ n := by
      rw [← Nat.card_eq_fintype_card, hH]
    let e : H ≃ Fin (p ^ n) := Fintype.equivFinOfCardEq hH_fin
    let φ : H →* S := (Equiv.permCongrHom e).toMonoidHom.comp (MulAction.toPermHom H H)
    have hφ_inj : Function.Injective φ := by
      intro x y hxy
      have h1 : MulAction.toPermHom H H x = MulAction.toPermHom H H y :=
        (Equiv.permCongrHom e).injective hxy
      have h2 := congrArg (fun σ : Equiv.Perm H => σ 1) h1
      simpa using h2
    have hrange_card : Nat.card φ.range = p ^ n :=
      (Nat.card_congr (Equiv.ofInjective φ hφ_inj)).symm.trans hH
    have hrange_pgroup : IsPGroup p φ.range :=
      IsPGroup.iff_card.mpr ⟨n, hrange_card⟩
    obtain ⟨Q, hQ⟩ := hrange_pgroup.exists_le_sylow
    let ψ : H →* Q := φ.codRestrict (Q : Subgroup S) (fun h => hQ ⟨h, rfl⟩)
    have hψ_inj : Function.Injective ψ := by
      intro x y hxy
      exact hφ_inj (congrArg Subtype.val hxy)
    refine ⟨(Sylow.equiv Q P).toMonoidHom.comp ψ, ?_⟩
    exact (Sylow.equiv Q P).injective.comp hψ_inj
