import FormalConjectures.ErdosProblems.«654»

-- Reduction Erdos654.erdos_654.variants.general_position_one_sub_eps.R1
-- of Erdős Problem 654 (general position, (1 - o(1))n distinct distances).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Equidistant-Shell Decomposition Reduction (`Erdos654.variants.general_position_one_sub_eps.R1`)

For any finite set `A : Finset ℝ²` in general position (`NonTrilinear A ∧ NoFourConcyclic A`),
every circle centered at `x ∈ A` contains at most `3` points of `A.erase x`. Thus every realized
distance radius `r` from `x` forms a shell of cardinality `1`, `2`, or `3`, giving the exact
pointwise decomposition
```
  (#A - 1) - distinctDistancesFrom A x = n2(x) + 2 * n3(x),
```
proved inline below. Summing over `x ∈ A` and averaging reduces the `(1 - ε) n` distinct-distance
bound to two subquadratic shell-count bounds:
1. `H1`: total 3-point equidistant shells around points of `A` are `o(n²)` (circumcenter incidences).
2. `H2`: total 2-point equidistant shells around points of `A` are `o(n²)` (the `AtMostTwoPerCircle`
   / Erdős–Pach perpendicular-bisector core).
-/

namespace OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1

open EuclideanGeometry Filter Finset
open scoped Classical

/-- Under `NoFourConcyclic A`, every circle centered at `x` contains at most 3 points of `A.erase x`. -/
private lemma shell_card_le_three (A : Finset ℝ²) (hA : NoFourConcyclic (A : Set ℝ²))
    (x : ℝ²) (r : ℝ) :
    #((A.erase x).filter fun y ↦ dist y x = r) ≤ 3 := by
  by_contra! h4
  obtain ⟨T, hT, hT4⟩ := Finset.exists_subset_card_eq h4
  refine hA (T : Set ℝ²) (fun y hy ↦ ?_) (by rw [Set.ncard_coe_finset, hT4])
    ⟨x, r, fun y hy ↦ (Finset.mem_filter.1 (hT (Finset.mem_coe.1 hy))).2⟩
  exact Finset.mem_of_mem_erase (Finset.mem_filter.1 (hT (Finset.mem_coe.1 hy))).1

/-- Exact equidistant-shell decomposition at a pin `x ∈ A` when no four points of `A` are concyclic:
`distinctDistancesFrom A x + n2(x) + 2 * n3(x) = #A - 1`. -/
private lemma shell_decomposition (A : Finset ℝ²) (hA : NoFourConcyclic (A : Set ℝ²))
    {x : ℝ²} (hx : x ∈ A) :
    distinctDistancesFrom A x +
      #(((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2) +
      2 * #(((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3) = #A - 1 := by
  set S : Finset ℝ² := A.erase x
  set D : Finset ℝ := S.image fun y ↦ dist y x
  have hS_card : #S = #A - 1 := Finset.card_erase_of_mem hx
  have hfiber : #S = ∑ r ∈ D, #(S.filter fun y ↦ dist y x = r) :=
    Finset.card_eq_sum_card_image (fun y ↦ dist y x) S
  have hpt : ∀ r ∈ D,
      #(S.filter fun y ↦ dist y x = r) =
        1 + (if #(S.filter fun y ↦ dist y x = r) = 2 then 1 else 0) +
          2 * (if #(S.filter fun y ↦ dist y x = r) = 3 then 1 else 0) := by
    intro r hr
    obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.1 hr
    have hpos : 1 ≤ #(S.filter fun z ↦ dist z x = dist y x) :=
      Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hyS, rfl⟩⟩
    have hle3 : #(S.filter fun z ↦ dist z x = dist y x) ≤ 3 :=
      shell_card_le_three A hA x (dist y x)
    split_ifs <;> omega
  have hsum : ∑ r ∈ D, #(S.filter fun y ↦ dist y x = r) =
      #D +
        #(D.filter fun r ↦ #(S.filter fun y ↦ dist y x = r) = 2) +
        2 * #(D.filter fun r ↦ #(S.filter fun y ↦ dist y x = r) = 3) := by
    calc
      ∑ r ∈ D, #(S.filter fun y ↦ dist y x = r)
          = ∑ r ∈ D, (1 + (if #(S.filter fun y ↦ dist y x = r) = 2 then 1 else 0) +
              2 * (if #(S.filter fun y ↦ dist y x = r) = 3 then 1 else 0)) :=
            Finset.sum_congr rfl hpt
      _ = (∑ _r ∈ D, 1) +
            (∑ r ∈ D, if #(S.filter fun y ↦ dist y x = r) = 2 then 1 else 0) +
            ∑ r ∈ D, 2 * (if #(S.filter fun y ↦ dist y x = r) = 3 then 1 else 0) := by
            simp only [Finset.sum_add_distrib]
      _ = #D +
            #(D.filter fun r ↦ #(S.filter fun y ↦ dist y x = r) = 2) +
            2 * #(D.filter fun r ↦ #(S.filter fun y ↦ dist y x = r) = 3) := by
            rw [← Finset.mul_sum]
            simp
  have hD : #D = distinctDistancesFrom A x := by
    unfold distinctDistancesFrom
    congr 1
    ext d
    simp [D, S]
  omega

/-- Total number of 3-point equidistant shells centered at points of `A` is `o(n²)`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ((∑ x ∈ A,
      #(((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3) : ℕ) : ℝ)
      ≤ ε * (n : ℝ) ^ 2

/-- Total number of 2-point equidistant shells centered at points of `A` is `o(n²)`. -/
def H2 : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², #A = n → InGeneralPosition A →
    ((∑ x ∈ A,
      #(((A.erase x).image fun y ↦ dist y x).filter
        fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2) : ℕ) : ℝ)
      ≤ ε * (n : ℝ) ^ 2

theorem main :
    H1 → H2 → type_of% @Erdos654.erdos_654.variants.general_position_one_sub_eps := by
  intro h1 h2 ε hε
  have hf1 := h1 (ε / 6) (by linarith)
  have hf2 := h2 (ε / 3) (by linarith)
  have hf3 : ∀ᶠ n : ℕ in atTop, max 1 (Nat.floor (3 / ε) + 1) ≤ n :=
    Filter.eventually_ge_atTop _
  filter_upwards [hf1, hf2, hf3] with n hn1 hn2 hnge
  intro A hAn hgp
  have h1le : 1 ≤ n := le_trans (le_max_left _ _) hnge
  have hfloor : Nat.floor (3 / ε) + 1 ≤ n := le_trans (le_max_right _ _) hnge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h3_lt : 3 < ε * (n : ℝ) := by
    have hlt : 3 / ε < (n : ℝ) := by
      have h1' : 3 / ε < (Nat.floor (3 / ε) : ℝ) + 1 := Nat.lt_floor_add_one (3 / ε)
      have h2' : ((Nat.floor (3 / ε) + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfloor
      push_cast at h2'
      linarith
    have := (div_lt_iff₀ hε).1 hlt
    linarith
  have hn_lt : (n : ℝ) < (ε / 3) * (n : ℝ) ^ 2 := by nlinarith
  have hbound3 := hn1 A hAn hgp
  have hbound2 := hn2 A hAn hgp
  have hsum_nat :
      (∑ x ∈ A, distinctDistancesFrom A x) +
        (∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
          fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2)) +
        2 * (∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
          fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3)) =
      n * (n - 1) := by
    calc
      (∑ x ∈ A, distinctDistancesFrom A x) +
          (∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
            fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2)) +
          2 * (∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
            fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3))
          = ∑ x ∈ A, (distinctDistancesFrom A x +
              #(((A.erase x).image fun y ↦ dist y x).filter
                fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2) +
              2 * #(((A.erase x).image fun y ↦ dist y x).filter
                fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3)) := by
            rw [Finset.mul_sum]
            simp only [Finset.sum_add_distrib]
      _ = ∑ _x ∈ A, (#A - 1) := Finset.sum_congr rfl fun x hx ↦ shell_decomposition A hgp.2 hx
      _ = n * (n - 1) := by simp [hAn]
  have hsum_real :
      (∑ x ∈ A, (distinctDistancesFrom A x : ℝ)) +
        ((∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
          fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2) : ℕ) : ℝ) +
        2 * ((∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
          fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3) : ℕ) : ℝ) =
      (n : ℝ) * ((n : ℝ) - 1) := by
    have hcast :
        (((∑ x ∈ A, distinctDistancesFrom A x) +
          (∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
            fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 2)) +
          2 * (∑ x ∈ A, #(((A.erase x).image fun y ↦ dist y x).filter
            fun r ↦ #((A.erase x).filter fun y ↦ dist y x = r) = 3)) : ℕ) : ℝ) =
        ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hsum_nat
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_sub h1le, Nat.cast_one] at hcast
    exact hcast
  have hsum_gt : ∑ _x ∈ A, (1 - ε) * (n : ℝ) < ∑ x ∈ A, (distinctDistancesFrom A x : ℝ) := by
    have hconst : ∑ _x ∈ A, (1 - ε) * (n : ℝ) = (n : ℝ) * ((1 - ε) * (n : ℝ)) := by
      simp [hAn]
    rw [hconst]
    linarith
  by_contra! hall
  have hsum_le : ∑ x ∈ A, (distinctDistancesFrom A x : ℝ) ≤ ∑ _x ∈ A, (1 - ε) * (n : ℝ) :=
    Finset.sum_le_sum fun x hx ↦ hall x hx
  linarith

end OMA.R_Erdos654_erdos_654_variants_general_position_one_sub_eps_R1
