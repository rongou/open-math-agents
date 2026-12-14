import OMAStatements.S_mo_257964

/-!
Reduction R1 of mo-257964 (Sq^1 of w in the mod-2 cohomology of D_{2n}, 4 ∣ n).
Credit: @bigdegenenergy.

The target is a conjunction of sixteen facts. We split it into four independent blocks:
H1 group laws and presentation, H2 the Pin^+(2) double-cover extension,
H3 cocycle, evenness and ring relation, H4 the Sq^1 cohomology computations.
-/

namespace OMA.R_mo_257964_R1

open OMA.S_mo_257964

def H1 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), 4 ∣ n →
    (∀ g₁ g₂ g₃ : Dihedral n, mulD (mulD g₁ g₂) g₃ = mulD g₁ (mulD g₂ g₃)) ∧
    (∀ g : Dihedral n, mulD (oneD hn) g = g ∧ mulD g (oneD hn) = g ∧
      mulD (invD g) g = oneD hn ∧ mulD g (invD g) = oneD hn) ∧
    (powD hn (genR hn) n = oneD hn ∧
      mulD (genS hn) (genS hn) = oneD hn ∧
      mulD (mulD (genR hn) (genS hn)) (genR hn) = genS hn)

def H2 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), 4 ∣ n →
    (∀ g₁ g₂ : Dihedral (2 * n), projD hn (mulD g₁ g₂) = mulD (projD hn g₁) (projD hn g₂)) ∧
    (∀ a : ZMod 2, ∀ g : Dihedral (2 * n),
      mulD (inclD hn a) g = mulD g (inclD hn a) ∧ projD hn (inclD hn a) = oneD hn) ∧
    (∀ g : Dihedral n, projD hn (secD g) = g) ∧
    (∀ g₁ g₂ : Dihedral n,
      mulD (secD g₁) (secD g₂) = mulD (inclD hn (wClass g₁ g₂)) (secD (mulD g₁ g₂)))

def H3 : Prop :=
  ∀ (n : ℕ) (hn : 0 < n), 4 ∣ n →
    (IsCocycle1 (@mulD n) xClass ∧ xClass (genR hn) = 1 ∧ xClass (genS hn) = 0) ∧
    (IsCocycle1 (@mulD n) yClass ∧ yClass (genR hn) = 0 ∧ yClass (genS hn) = 1) ∧
    (IsCocycle2 (@mulD n) wClass ∧ IsCocycle3 (@mulD n) (sq1 (@mulD n) wClass)) ∧
    (∀ g₁ g₂ g₃ : Dihedral n, 2 ∣ d2Int (@mulD n) wClass g₁ g₂ g₃) ∧
    Cohom2 (@mulD n) (fun g₁ g₂ => cup11 xClass yClass g₁ g₂ + cup11 xClass xClass g₁ g₂)
      (fun _ _ => 0)

def H4 : Prop :=
  ∀ (n : ℕ), 0 < n → 4 ∣ n →
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup21 wClass yClass) ∧
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup12 yClass wClass) ∧
    ¬ Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (fun _ _ _ => 0) ∧
    ¬ Cohom3 (@mulD n) (sq1 (@mulD n) wClass)
      (fun g₁ g₂ g₃ => cup21 wClass xClass g₁ g₂ g₃ + cup21 wClass yClass g₁ g₂ g₃)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_257964.main := by
  intro h1 h2 h3 h4 n hn h4n
  obtain ⟨a1, a2, a3⟩ := h1 n hn h4n
  obtain ⟨b1, b2, b3, b4⟩ := h2 n hn h4n
  obtain ⟨c1, c2, c3, c4, c5⟩ := h3 n hn h4n
  obtain ⟨d1, d2, d3, d4⟩ := h4 n hn h4n
  exact ⟨a1, a2, a3, b1, b2, b3, b4, c1, c2, c3, c4, c5, d1, d2, d3, d4⟩

end OMA.R_mo_257964_R1
