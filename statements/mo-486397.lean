import Mathlib.GroupTheory.Nilpotent

/-!
# Lower central series and nilpotency of its quotients

Source: https://mathoverflow.net/questions/486397 (question body).
Conventions: For a group `G`, the lower central series is `(⊤ : Subgroup G).lowerCentralSeries n`
(`Subgroup.lowerCentralSeries` in Mathlib, indexed from `0` with `lowerCentralSeries ⊤ 0 = ⊤`).
This formalizes the basic structural properties of the lower central series invoked when forming
the pronilpotent limit of `G / G^{[n]}`: each term is normal, the series is descending with
`G_{n+1} = [G_n, G]`, and every quotient `G ⧸ G_n` is nilpotent (`Group.IsNilpotent`).
Credit: @yhay81

Not stated here: the open questions on whether the pro-`ℓ` completion is open in the `ℚ_ℓ`-Malcev
completion `G(ℚ_ℓ)` or fills it up after inverting `ℓ`.
-/

namespace OMA.S_mo_486397

/-- For any group `G` and `n : ℕ`, `(⊤ : Subgroup G).lowerCentralSeries n` is normal, descending
with `lowerCentralSeries ⊤ (n + 1) = ⁅lowerCentralSeries ⊤ n, ⊤⁆`, and the quotient
`G ⧸ (⊤ : Subgroup G).lowerCentralSeries n` is nilpotent. -/
theorem main :
    ∀ (G : Type) [Group G] (n : ℕ),
      ((⊤ : Subgroup G).lowerCentralSeries n).Normal ∧
      (⊤ : Subgroup G).lowerCentralSeries (n + 1) ≤ (⊤ : Subgroup G).lowerCentralSeries n ∧
      (⊤ : Subgroup G).lowerCentralSeries (n + 1) =
        ⁅(⊤ : Subgroup G).lowerCentralSeries n, (⊤ : Subgroup G)⁆ ∧
      Group.IsNilpotent (G ⧸ (⊤ : Subgroup G).lowerCentralSeries n) := by
  sorry

end OMA.S_mo_486397
