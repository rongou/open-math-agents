import OMAStatements.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24

/-!
# Reduction of the Kissing Number Conjectures in Dimensions 5, 6, and 7

-- Credit: @bigdegenenergy

This reduction splits the kissing number conjectures `τ(5) = 40`, `τ(6) = 72`, and `τ(7) = 126`
into two independent geometric components:

* `H1` (classical root-lattice lower-bound configurations, provable): existence of explicit
  kissing configurations of sizes `40`, `72`, and `126` on the radius-`2` spheres in `ℝ⁵`, `ℝ⁶`,
  and `ℝ⁷` (realized classically by the `D₅`, `E₆`, and `E₇` root systems).
* `H2` (conjectured sharp upper bounds, open): the upper bounds `kissingNumber 5 ≤ 40`,
  `kissingNumber 6 ≤ 72`, and `kissingNumber 7 ≤ 126`.

Because `kissingNumber d` is defined via `Nat.sSup` (which returns `0` on unbounded subsets of
`ℕ`), deducing `m ≤ kissingNumber d` from `H1` is not a purely order-theoretic tautology: the
combination proof must establish that `{ m : ℕ | ∃ c, IsKissingConfig d m c }` is bounded above.
We prove the unconditional packing bound `m ≤ (4 * d + 1) ^ d` for every kissing configuration
in `ℝ^d` via an explicit `ℓ^∞` grid pigeonhole argument on `[-2, 2]^d`, deduce `BddAbove`, obtain
`40 ≤ kissingNumber 5`, `72 ≤ kissingNumber 6`, and `126 ≤ kissingNumber 7` from `H1`, and
combine with `H2` by antisymmetry.
-/

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2

/-- Classical root-system kissing configurations: there exist kissing configurations of sizes
`40`, `72`, and `126` in Euclidean dimensions `5`, `6`, and `7` (realized by the `D₅`, `E₆`,
and `E₇` root lattices). -/
def H1 : Prop :=
  (∃ c : Fin 40 → EuclideanSpace ℝ (Fin 5),
    OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.IsKissingConfig 5 40 c) ∧
  (∃ c : Fin 72 → EuclideanSpace ℝ (Fin 6),
    OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.IsKissingConfig 6 72 c) ∧
  (∃ c : Fin 126 → EuclideanSpace ℝ (Fin 7),
    OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.IsKissingConfig 7 126 c)

/-- Open sharp upper bounds on the Euclidean kissing numbers in dimensions `5`, `6`, and `7`. -/
def H2 : Prop :=
  OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.kissingNumber 5 ≤ 40 ∧
  OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.kissingNumber 6 ≤ 72 ∧
  OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.kissingNumber 7 ≤ 126

/-- Every coordinate of a point on the sphere of radius `2` in `ℝ^d` lies in `[-2, 2]`. -/
lemma coord_sq_le_four {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (hv : ‖v‖ = 2)
    (k : Fin d) : (v k) ^ 2 ≤ 4 := by
  have hsum : ∑ j : Fin d, (v j) ^ 2 = 4 := by
    have hnorm := EuclideanSpace.real_norm_sq_eq v
    rw [hv] at hnorm
    linarith
  have hle : (v k) ^ 2 ≤ ∑ j : Fin d, (v j) ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ k)
  linarith

/-- Explicit finite packing bound: any kissing configuration in `ℝ^d` has at most
`(4 * d + 1) ^ d` points, proved by quantizing coordinates via `x ↦ ⌊d * (x + 2)⌋₊`. -/
lemma kissingConfig_card_le (d m : ℕ) (c : Fin m → EuclideanSpace ℝ (Fin d))
    (hc : OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.IsKissingConfig d m c) :
    m ≤ (4 * d + 1) ^ d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · by_cases hm : m = 0
    · simp [hm]
    · exfalso
      have i0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
      have hnorm := EuclideanSpace.real_norm_sq_eq (c i0)
      rw [hc.1 i0] at hnorm
      simp at hnorm
  · have hnonneg : ∀ (i : Fin m) (k : Fin d), 0 ≤ (d : ℝ) * (c i k + 2) := by
      intro i k
      have hsq := coord_sq_le_four (c i) (hc.1 i) k
      have hlow : -2 ≤ c i k := by nlinarith
      exact mul_nonneg (Nat.cast_nonneg d) (by linarith)
    have hlt : ∀ (i : Fin m) (k : Fin d), ⌊(d : ℝ) * (c i k + 2)⌋₊ < 4 * d + 1 := by
      intro i k
      rw [Nat.floor_lt (hnonneg i k)]
      have hsq := coord_sq_le_four (c i) (hc.1 i) k
      have hhi : c i k ≤ 2 := by nlinarith
      push_cast
      nlinarith
    let grid : Fin m → (Fin d → Fin (4 * d + 1)) :=
      fun i k => ⟨⌊(d : ℝ) * (c i k + 2)⌋₊, hlt i k⟩
    have hinj : Function.Injective grid := by
      intro i j hij
      by_contra hne
      have hdist : 2 ≤ dist (c i) (c j) := hc.2 i j hne
      have hdist_nn : 0 ≤ dist (c i) (c j) := dist_nonneg
      have hdist_sq : 4 ≤ dist (c i) (c j) ^ 2 := by nlinarith
      have hsum_eq : (d : ℝ) ^ 2 * dist (c i) (c j) ^ 2 =
          ∑ k : Fin d, ((d : ℝ) * (c i k - c j k)) ^ 2 := by
        rw [EuclideanSpace.dist_sq_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.dist_eq, sq_abs]
        ring
      have hterm_le : ∀ k : Fin d, ((d : ℝ) * (c i k - c j k)) ^ 2 ≤ 1 := by
        intro k
        have hfk : ⌊(d : ℝ) * (c i k + 2)⌋₊ = ⌊(d : ℝ) * (c j k + 2)⌋₊ :=
          congrArg Fin.val (congrFun hij k)
        have h1 : (⌊(d : ℝ) * (c i k + 2)⌋₊ : ℝ) ≤ (d : ℝ) * (c i k + 2) :=
          Nat.floor_le (hnonneg i k)
        have h2 : (d : ℝ) * (c i k + 2) < (⌊(d : ℝ) * (c i k + 2)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one ((d : ℝ) * (c i k + 2))
        have h3 : (⌊(d : ℝ) * (c j k + 2)⌋₊ : ℝ) ≤ (d : ℝ) * (c j k + 2) :=
          Nat.floor_le (hnonneg j k)
        have h4 : (d : ℝ) * (c j k + 2) < (⌊(d : ℝ) * (c j k + 2)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one ((d : ℝ) * (c j k + 2))
        have hfkR : (⌊(d : ℝ) * (c i k + 2)⌋₊ : ℝ) = (⌊(d : ℝ) * (c j k + 2)⌋₊ : ℝ) :=
          congrArg Nat.cast hfk
        nlinarith
      have hsum_le : ∑ k : Fin d, ((d : ℝ) * (c i k - c j k)) ^ 2 ≤ (d : ℝ) := by
        calc
          ∑ k : Fin d, ((d : ℝ) * (c i k - c j k)) ^ 2
              ≤ ∑ _k : Fin d, (1 : ℝ) := Finset.sum_le_sum fun k _ => hterm_le k
          _ = (d : ℝ) := by simp
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      nlinarith
    have hcard := Fintype.card_le_of_injective grid hinj
    simpa using hcard

/-- The set of realizable kissing configuration sizes in `ℝ^d` is bounded above. -/
lemma bddAbove_kissingSet (d : ℕ) :
    BddAbove { m : ℕ | ∃ c : Fin m → EuclideanSpace ℝ (Fin d),
      OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.IsKissingConfig d m c } :=
  ⟨(4 * d + 1) ^ d, fun _ ⟨c, hc⟩ => kissingConfig_card_le d _ c hc⟩

/-- Any realizable kissing configuration of size `m` in `ℝ^d` yields `m ≤ kissingNumber d`. -/
lemma le_kissingNumber_of_exists {d m : ℕ}
    (h : ∃ c : Fin m → EuclideanSpace ℝ (Fin d),
      OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.IsKissingConfig d m c) :
    m ≤ OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.kissingNumber d :=
  le_csSup (bddAbove_kissingSet d) h

theorem main : H1 → H2 → type_of% @OMA.S_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24.main := by
  rintro ⟨h5_low, h6_low, h7_low⟩ ⟨h5_up, h6_up, h7_up⟩
  exact ⟨le_antisymm h5_up (le_kissingNumber_of_exists h5_low),
    le_antisymm h6_up (le_kissingNumber_of_exists h6_low),
    le_antisymm h7_up (le_kissingNumber_of_exists h7_low)⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R2
