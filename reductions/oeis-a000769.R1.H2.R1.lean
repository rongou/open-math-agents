import OMAReductions.R_oeis_a000769_R1

/-!
Reduction oeis-a000769.R1.H2.R1 of the longer-cycle case H2 of oeis-a000769.R1.
Normalizes placements by vertical reflection and permutation swap so that
sigma 0 < tau 0 and (sigma 0).val + (tau 0).val <= n - 1, then partitions
the alternating-cycle structure of tau.trans sigma.symm into four cases:
coexisting 4-cycles and longer cycles (H1), no 4-cycles with a 6-cycle (H2),
all cycles of length >= 8 and disconnected (H3), and a single Hamiltonian 2n-cycle (H4).
-/

namespace OMA.R_oeis_a000769_R1_H2_R1

open Finset Filter OMA.S_oeis_a000769

section Helpers

private lemma noThreeInLine_y_reflect {n : ℕ} {S : Finset (ℤ × ℤ)}
    (hS : NoThreeInLine S) :
    NoThreeInLine (S.image fun p : ℤ × ℤ => (p.1, (n : ℤ) - 1 - p.2)) := by
  let f : ℤ × ℤ → ℤ × ℤ := fun p => (p.1, (n : ℤ) - 1 - p.2)
  intro p' hp' q' hq' r' hr' hpq hpr hqr hcol
  rcases mem_image.mp hp' with ⟨p, hp, rfl⟩
  rcases mem_image.mp hq' with ⟨q, hq, rfl⟩
  rcases mem_image.mp hr' with ⟨r, hr, rfl⟩
  have hpq' : p ≠ q := fun h => hpq (congrArg f h)
  have hpr' : p ≠ r := fun h => hpr (congrArg f h)
  have hqr' : q ≠ r := fun h => hqr (congrArg f h)
  apply hS p hp q hq r hr hpq' hpr' hqr'
  dsimp [Collinear3, f] at hcol ⊢
  linarith

private lemma y_reflect_step {n : ℕ} (hn : 1 ≤ n) (σ τ : Equiv.Perm (Fin n))
    (hdisj : ∀ i, σ i ≠ τ i)
    (hlong : ∃ i, σ.symm (τ (σ.symm (τ i))) ≠ i)
    (hno3 : NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))) :
    ∃ σ' τ' : Equiv.Perm (Fin n),
      (∀ i, σ' i ≠ τ' i) ∧
      (∃ i, σ'.symm (τ' (σ'.symm (τ' i))) ≠ i) ∧
      (σ' ⟨0, by omega⟩).val + (τ' ⟨0, by omega⟩).val ≤ n - 1 ∧
      NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ' i).val : ℤ))) ∪
        (univ.image fun i => ((i.val : ℤ), ((τ' i).val : ℤ)))) := by
  by_cases hsum : (σ ⟨0, by omega⟩).val + (τ ⟨0, by omega⟩).val ≤ n - 1
  · exact ⟨σ, τ, hdisj, hlong, hsum, hno3⟩
  · let rev : Equiv.Perm (Fin n) :=
      { toFun := fun j => ⟨n - 1 - j.val, by omega⟩
        invFun := fun j => ⟨n - 1 - j.val, by omega⟩
        left_inv := fun j => Fin.ext (by dsimp; omega)
        right_inv := fun j => Fin.ext (by dsimp; omega) }
    let σ' := σ.trans rev
    let τ' := τ.trans rev
    refine ⟨σ', τ', ?_, ?_, ?_, ?_⟩
    · intro i
      exact rev.injective.ne (hdisj i)
    · have hrel : ∀ i, σ'.symm (τ' i) = σ.symm (τ i) := by
        intro i
        change σ.symm (rev.symm (rev (τ i))) = σ.symm (τ i)
        rw [rev.symm_apply_apply]
      rcases hlong with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      rwa [hrel i, hrel (σ.symm (τ i))]
    · change (n - 1 - (σ ⟨0, by omega⟩).val) + (n - 1 - (τ ⟨0, by omega⟩).val) ≤ n - 1
      have h1 := (σ ⟨0, by omega⟩).isLt
      have h2 := (τ ⟨0, by omega⟩).isLt
      omega
    · have hperm : ∀ φ : Equiv.Perm (Fin n),
          (univ.image fun i => ((i.val : ℤ), (((φ.trans rev) i).val : ℤ))) =
          (univ.image fun i => ((i.val : ℤ), ((φ i).val : ℤ))).image
            (fun p : ℤ × ℤ => (p.1, (n : ℤ) - 1 - p.2)) := by
        intro φ
        rw [image_image]
        refine image_congr fun i _ => ?_
        have hlt : (φ i).val ≤ n - 1 := by have := (φ i).isLt; omega
        refine Prod.ext rfl ?_
        dsimp [rev]
        omega
      have himg :
          ((univ.image fun i => ((i.val : ℤ), ((σ' i).val : ℤ))) ∪
            (univ.image fun i => ((i.val : ℤ), ((τ' i).val : ℤ)))) =
          ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
            (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ)))).image
              (fun p : ℤ × ℤ => (p.1, (n : ℤ) - 1 - p.2)) := by
        rw [image_union, hperm σ, hperm τ]
      rw [himg]
      exact noThreeInLine_y_reflect hno3

private lemma swap_step {n : ℕ} (hn : 1 ≤ n) (σ τ : Equiv.Perm (Fin n))
    (hdisj : ∀ i, σ i ≠ τ i)
    (hlong : ∃ i, σ.symm (τ (σ.symm (τ i))) ≠ i)
    (hsum : (σ ⟨0, by omega⟩).val + (τ ⟨0, by omega⟩).val ≤ n - 1)
    (hno3 : NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))) :
    ∃ σ' τ' : Equiv.Perm (Fin n),
      (∀ i, σ' i ≠ τ' i) ∧
      (∃ i, σ'.symm (τ' (σ'.symm (τ' i))) ≠ i) ∧
      (σ' ⟨0, by omega⟩).val < (τ' ⟨0, by omega⟩).val ∧
      (σ' ⟨0, by omega⟩).val + (τ' ⟨0, by omega⟩).val ≤ n - 1 ∧
      NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ' i).val : ℤ))) ∪
        (univ.image fun i => ((i.val : ℤ), ((τ' i).val : ℤ)))) := by
  have hne0 : (σ ⟨0, by omega⟩).val ≠ (τ ⟨0, by omega⟩).val :=
    fun h => hdisj ⟨0, by omega⟩ (Fin.ext h)
  by_cases hlt : (σ ⟨0, by omega⟩).val < (τ ⟨0, by omega⟩).val
  · exact ⟨σ, τ, hdisj, hlong, hlt, hsum, hno3⟩
  · refine ⟨τ, σ, fun i => (hdisj i).symm, ?_, by omega, by omega, ?_⟩
    · rcases hlong with ⟨i, hi⟩
      let ρ := τ.trans σ.symm
      refine ⟨ρ (ρ i), ?_⟩
      intro heq
      have heq' : ρ.symm (ρ.symm (ρ (ρ i))) = ρ (ρ i) := heq
      simp only [Equiv.symm_apply_apply] at heq'
      exact hi heq'.symm
    · rwa [union_comm]

end Helpers

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (hn : 8 ≤ n) (σ τ : Equiv.Perm (Fin n)),
    (∀ i, σ i ≠ τ i) →
    (∃ i, σ.symm (τ (σ.symm (τ i))) ≠ i) →
    (∃ j, σ.symm (τ (σ.symm (τ j))) = j) →
    (σ ⟨0, by omega⟩).val < (τ ⟨0, by omega⟩).val →
    (σ ⟨0, by omega⟩).val + (τ ⟨0, by omega⟩).val ≤ n - 1 →
    ¬ NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (hn : 8 ≤ n) (σ τ : Equiv.Perm (Fin n)),
    (∀ i, σ i ≠ τ i) →
    (∀ j, σ.symm (τ (σ.symm (τ j))) ≠ j) →
    (∃ i, ((τ.trans σ.symm)^[3]) i = i) →
    (σ ⟨0, by omega⟩).val < (τ ⟨0, by omega⟩).val →
    (σ ⟨0, by omega⟩).val + (τ ⟨0, by omega⟩).val ≤ n - 1 →
    ¬ NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))

def H3 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (hn : 8 ≤ n) (σ τ : Equiv.Perm (Fin n)),
    (∀ i, σ i ≠ τ i) →
    (∀ j, σ.symm (τ (σ.symm (τ j))) ≠ j ∧ ((τ.trans σ.symm)^[3]) j ≠ j) →
    (∃ i j : Fin n, ∀ k : ℕ, ((τ.trans σ.symm)^[k]) i ≠ j) →
    (σ ⟨0, by omega⟩).val < (τ ⟨0, by omega⟩).val →
    (σ ⟨0, by omega⟩).val + (τ ⟨0, by omega⟩).val ≤ n - 1 →
    ¬ NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))

def H4 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ (hn : 8 ≤ n) (σ τ : Equiv.Perm (Fin n)),
    (∀ i, σ i ≠ τ i) →
    (∀ j, σ.symm (τ (σ.symm (τ j))) ≠ j ∧ ((τ.trans σ.symm)^[3]) j ≠ j) →
    (∀ i j : Fin n, ∃ k : ℕ, ((τ.trans σ.symm)^[k]) i = j) →
    (σ ⟨0, by omega⟩).val < (τ ⟨0, by omega⟩).val →
    (σ ⟨0, by omega⟩).val + (τ ⟨0, by omega⟩).val ≤ n - 1 →
    ¬ NoThreeInLine ((univ.image fun i => ((i.val : ℤ), ((σ i).val : ℤ))) ∪
      (univ.image fun i => ((i.val : ℤ), ((τ i).val : ℤ))))

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000769_R1.H2 := by
  intro hH1 hH2 hH3 hH4
  filter_upwards [eventually_ge_atTop 8, hH1, hH2, hH3, hH4] with n hn8 h1 h2 h3 h4
  intro σ τ hdisj hlong hno3
  have hn1 : 1 ≤ n := by omega
  obtain ⟨σ1, τ1, hdisj1, hlong1, hsum1, hno31⟩ := y_reflect_step hn1 σ τ hdisj hlong hno3
  obtain ⟨σ2, τ2, hdisj2, hlong2, hlt2, hsum2, hno32⟩ := swap_step hn1 σ1 τ1 hdisj1 hlong1 hsum1 hno31
  by_cases hrect : ∃ j, σ2.symm (τ2 (σ2.symm (τ2 j))) = j
  · exact h1 hn8 σ2 τ2 hdisj2 hlong2 hrect hlt2 hsum2 hno32
  · have hnorect : ∀ j, σ2.symm (τ2 (σ2.symm (τ2 j))) ≠ j :=
      fun j h => hrect ⟨j, h⟩
    by_cases htri : ∃ i, ((τ2.trans σ2.symm)^[3]) i = i
    · exact h2 hn8 σ2 τ2 hdisj2 hnorect htri hlt2 hsum2 hno32
    · have hnotri : ∀ j, σ2.symm (τ2 (σ2.symm (τ2 j))) ≠ j ∧ ((τ2.trans σ2.symm)^[3]) j ≠ j :=
        fun j => ⟨hnorect j, fun h => htri ⟨j, h⟩⟩
      by_cases hconn : ∀ i j : Fin n, ∃ k : ℕ, ((τ2.trans σ2.symm)^[k]) i = j
      · exact h4 hn8 σ2 τ2 hdisj2 hnotri hconn hlt2 hsum2 hno32
      · have hdisc : ∃ i j : Fin n, ∀ k : ℕ, ((τ2.trans σ2.symm)^[k]) i ≠ j := by
          push Not at hconn
          exact hconn
        exact h3 hn8 σ2 τ2 hdisj2 hnotri hdisc hlt2 hsum2 hno32

end OMA.R_oeis_a000769_R1_H2_R1
