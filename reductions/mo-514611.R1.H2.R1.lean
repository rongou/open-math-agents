import OMAReductions.R_mo_514611_R1

/-!
An odd fixed-point-free Frobenius excludes the proper groups in Jones's
classification in prime degree at least seven. Splitting the assertion leaves
that permutation criterion, the arithmetic odd-derangement witness, and the
three small prime degrees. For the group classification see Gareth A. Jones,
arXiv:1209.5169, Theorem 1.2(1).
-/

namespace OMA.R_mo_514611_R1_H2_R1

open Polynomial OMA.S_mo_514611
open scoped Classical

/-- A subgroup in prime degree at least seven containing a full cycle and an
odd derangement contains a transposition. Divisibility of the order supplies
the full cycle by Cauchy's theorem. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : Subgroup (Equiv.Perm V)),
    (Fintype.card V).Prime → 7 ≤ Fintype.card V →
    Fintype.card V ∣ Nat.card G →
    (∃ τ ∈ G, Equiv.Perm.sign τ = -1 ∧ ∀ v, τ v ≠ v) →
    ∃ τ ∈ G, τ.IsSwap

/-- The polynomial supplies an odd derangement in prime degree at least seven. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 7 ≤ p →
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal,
      Equiv.Perm.sign (Gal.galActionHom (f p) (f p).SplittingField σ) = -1 ∧
      ∀ x, Gal.galActionHom (f p) (f p).SplittingField σ x ≠ x

/-- The small prime degrees use direct transposition witnesses. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → p < 7 →
    letI : Fact (((f p).map (algebraMap ℚ (f p).SplittingField)).Splits) :=
      ⟨SplittingField.splits (f p)⟩
    ∃ σ : (f p).Gal, (Gal.galActionHom (f p) (f p).SplittingField σ).IsSwap

theorem main : H1 → H2 → H3 → OMA.R_mo_514611_R1.H2 := by
  intro criterion oddWitness small p hp
  classical
  by_cases lower : 7 ≤ p
  · let P := f p
    let E := P.SplittingField
    have : Fact ((P.map (algebraMap ℚ E)).Splits) := ⟨SplittingField.splits P⟩
    let ρ := Gal.galActionHom P E
    have faithful : Function.Injective ρ := Gal.galActionHom_injective P E
    have degree : P.natDegree = p := OMA.R_mo_514611_R1.f_degree hp.pos
    have irr : Irreducible P := OMA.R_mo_514611_R1.f_irreducible p hp
    have card : Fintype.card (P.rootSet E) = p :=
      (card_rootSet_eq_natDegree irr.separable (SplittingField.splits P)).trans degree
    have dvd : p ∣ Nat.card P.Gal := by
      rw [← degree]
      exact Gal.prime_degree_dvd_card irr (degree ▸ hp)
    have dvdRange : p ∣ Nat.card ρ.range := by
      rw [← Nat.card_congr (MonoidHom.ofInjective faithful).toEquiv]
      exact dvd
    have primeCard : (Fintype.card (P.rootSet E)).Prime := by rwa [card]
    have lowerCard : 7 ≤ Fintype.card (P.rootSet E) := by rwa [card]
    have dvdCard : Fintype.card (P.rootSet E) ∣ Nat.card ρ.range := by rwa [card]
    obtain ⟨σ, sign, fixed⟩ := oddWitness p hp lower
    have hσ : ∃ τ ∈ ρ.range, Equiv.Perm.sign τ = -1 ∧ ∀ v, τ v ≠ v :=
      ⟨ρ σ, ⟨σ, rfl⟩, sign, fixed⟩
    obtain ⟨τ, hτ, swap⟩ := criterion ρ.range primeCard lowerCard dvdCard hσ
    obtain ⟨γ, hγ⟩ := MonoidHom.mem_range.mp hτ
    exact ⟨γ, hγ.symm ▸ swap⟩
  · exact small p hp (Nat.lt_of_not_ge lower)

end OMA.R_mo_514611_R1_H2_R1
