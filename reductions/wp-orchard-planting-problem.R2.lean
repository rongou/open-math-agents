import OMAStatements.S_wp_orchard_planting_problem

/-!
# Reduction R2 of the Orchard-planting problem

We split the Burr–Grünbaum–Sloane orchard-planting conjecture into two independent parts and
discharge all degenerate (collinear) configurations as well as all small non-exceptional
cardinalities `3 ≤ n ≤ 6` directly:

* `H1`: The classical Burr–Grünbaum–Sloane (1974) attainability theorem asserting that for every
  `n ≥ 3`, there exists an `n`-point configuration in the Euclidean plane achieving
  `n * (n - 3) / 6 + 1` exact three-point lines.
* `H2`: The open non-collinear upper bound `threePointLines P ≤ P.card * (P.card - 3) / 6 + 1`
  for non-collinear configurations of `P.card ≥ 8` points outside the remaining sporadic sizes
  `11`, `16`, and `19`.

To combine `H1` and `H2` into `main`, we prove in this file:
1. Any two distinct exact three-point lines share at most one point.
2. Any collinear configuration of `n ≥ 4` points has zero exact three-point lines.
3. Double-counting point–line incidences yields the Johnson packing bound
   `3 * threePointLines P ≤ P.card * ((P.card - 1) / 2)`, which establishes the sharp upper bound
   `threePointLines P ≤ n * (n - 3) / 6 + 1` for `n = 3, 4, 6`.
4. Complement-pair uniqueness establishes `threePointLines P ≤ 2` for `n = 5` (while `n = 7` is
   the first sporadic exception excluded by `main`).

Credit: @bigdegenenergy
-/

namespace OMA.R_wp_orchard_planting_problem_R2

open OMA.S_wp_orchard_planting_problem
open scoped Classical BigOperators

private lemma threePointLines_eq_card (P : Finset Plane) :
    threePointLines P =
      ((P.powersetCard 3).filter fun (T : Finset Plane) =>
        Collinear ℝ (T : Set Plane) ∧
          ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T).card := by
  have heq :
      {T : Finset Plane | T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T} =
      (((P.powersetCard 3).filter fun (T : Finset Plane) =>
        Collinear ℝ (T : Set Plane) ∧
          ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T) : Set (Finset Plane)) := by
    ext T
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard,
      Set.mem_ofPred_eq, and_assoc]
  rw [threePointLines, heq, Set.ncard_coe_finset]

private lemma collinear_union_of_two_common {T U : Set Plane}
    (hT : Collinear ℝ T) (hU : Collinear ℝ U)
    {a b : Plane} (haT : a ∈ T) (hbT : b ∈ T) (haU : a ∈ U) (hbU : b ∈ U)
    (hab : a ≠ b) : Collinear ℝ (T ∪ U) := by
  have hspan : Collinear ℝ (↑(affineSpan ℝ ({a, b} : Set Plane)) : Set Plane) := by
    rw [collinear_iff_rank_le_one, ← direction_affineSpan, AffineSubspace.affineSpan_coe,
      direction_affineSpan]
    exact collinear_pair ℝ a b
  refine hspan.subset fun x hx => ?_
  rcases hx with hxT | hxU
  · exact hT.mem_affineSpan_of_mem_of_ne haT hbT hxT hab
  · exact hU.mem_affineSpan_of_mem_of_ne haU hbU hxU hab

private lemma card_inter_le_one_of_ne {P T₁ T₂ : Finset Plane}
    (hc₁ : T₁.card = 3) (hcol₁ : Collinear ℝ (T₁ : Set Plane))
    (hmax₁ : ∀ p ∈ P, Collinear ℝ (insert p (T₁ : Set Plane)) → p ∈ T₁)
    (hT₂P : T₂ ⊆ P) (hc₂ : T₂.card = 3) (hcol₂ : Collinear ℝ (T₂ : Set Plane))
    (hne : T₁ ≠ T₂) : (T₁ ∩ T₂).card ≤ 1 := by
  by_contra hlt
  have hone : 1 < (T₁ ∩ T₂).card := Nat.lt_of_not_ge hlt
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp hone
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_inter.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_inter.mp hb
  have hcolU : Collinear ℝ ((T₁ : Set Plane) ∪ (T₂ : Set Plane)) :=
    collinear_union_of_two_common hcol₁ hcol₂ ha₁ hb₁ ha₂ hb₂ hab
  have hsub : T₂ ⊆ T₁ := by
    intro x hx
    refine hmax₁ x (hT₂P hx) (hcolU.subset fun y hy => ?_)
    rcases Set.mem_insert_iff.mp hy with rfl | hy₁
    · exact Or.inr hx
    · exact Or.inl hy₁
  have heq : T₂ = T₁ := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact hne heq.symm

private lemma threePointLines_eq_zero_of_collinear {P : Finset Plane}
    (hP : Collinear ℝ (P : Set Plane)) (hc : 4 ≤ P.card) : threePointLines P = 0 := by
  rw [threePointLines_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro T hT ⟨_, hmax⟩
  obtain ⟨hTP, hTc⟩ := Finset.mem_powersetCard.mp hT
  have hPT : P ⊆ T := by
    intro p hp
    refine hmax p hp (hP.subset fun x hx => ?_)
    rcases Set.mem_insert_iff.mp hx with rfl | hxT
    · exact hp
    · exact hTP hxT
  have hle : P.card ≤ T.card := Finset.card_le_card hPT
  omega

private lemma johnson_triple_bound (P : Finset Plane) :
    3 * threePointLines P ≤ P.card * ((P.card - 1) / 2) := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  have htrip {T : Finset Plane} (hT : T ∈ triples) :
      T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T := by
    simpa only [triples, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hT
  have hdeg {p : Plane} (hp : p ∈ P) :
      (triples.filter fun T => p ∈ T).card ≤ (P.card - 1) / 2 := by
    let star := triples.filter fun T => p ∈ T
    have hdisj : (star : Set (Finset Plane)).PairwiseDisjoint (fun T => T.erase p) := by
      intro T₁ hT₁ T₂ hT₂ hne
      obtain ⟨hT₁', hp₁⟩ := Finset.mem_filter.mp hT₁
      obtain ⟨hT₂', hp₂⟩ := Finset.mem_filter.mp hT₂
      obtain ⟨_, hc₁, hcol₁, hmax₁⟩ := htrip hT₁'
      obtain ⟨hT₂P, hc₂, hcol₂, _⟩ := htrip hT₂'
      refine Finset.disjoint_left.mpr fun q hq₁ hq₂ => ?_
      obtain ⟨hqne, hqT₁⟩ := Finset.mem_erase.mp hq₁
      obtain ⟨_, hqT₂⟩ := Finset.mem_erase.mp hq₂
      have hinter := card_inter_le_one_of_ne hc₁ hcol₁ hmax₁ hT₂P hc₂ hcol₂ hne
      have hpair : ({p, q} : Finset Plane) ⊆ T₁ ∩ T₂ := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact Finset.mem_inter.mpr ⟨hp₁, hp₂⟩
        · rw [Finset.mem_singleton.mp hz']
          exact Finset.mem_inter.mpr ⟨hqT₁, hqT₂⟩
      have hcard2 : ({p, q} : Finset Plane).card = 2 := Finset.card_pair hqne.symm
      have hle := Finset.card_le_card hpair
      omega
    have hsub : star.biUnion (fun T => T.erase p) ⊆ P.erase p := by
      intro q hq
      obtain ⟨T, hT, hqT⟩ := Finset.mem_biUnion.mp hq
      obtain ⟨hT', _⟩ := Finset.mem_filter.mp hT
      obtain ⟨hTP, _, _, _⟩ := htrip hT'
      obtain ⟨hqne, hqmem⟩ := Finset.mem_erase.mp hqT
      exact Finset.mem_erase.mpr ⟨hqne, hTP hqmem⟩
    have hcardU : (star.biUnion (fun T => T.erase p)).card = 2 * star.card := by
      rw [Finset.card_biUnion hdisj]
      calc
        ∑ T ∈ star, (T.erase p).card = ∑ _ ∈ star, 2 := by
          refine Finset.sum_congr rfl fun T hT => ?_
          obtain ⟨hT', hpT⟩ := Finset.mem_filter.mp hT
          obtain ⟨_, hc, _, _⟩ := htrip hT'
          rw [Finset.card_erase_of_mem hpT, hc]
        _ = 2 * star.card := by simp [Nat.mul_comm]
    have hle : (star.biUnion (fun T => T.erase p)).card ≤ (P.erase p).card :=
      Finset.card_le_card hsub
    rw [hcardU, Finset.card_erase_of_mem hp] at hle
    change star.card ≤ (P.card - 1) / 2
    omega
  have hsum :
      3 * triples.card = ∑ p ∈ P, (triples.filter fun T => p ∈ T).card := by
    calc
      3 * triples.card
        = ∑ _ ∈ triples, 3 := by simp [Nat.mul_comm]
      _ = ∑ T ∈ triples, (P.filter fun p => p ∈ T).card := by
            refine Finset.sum_congr rfl fun T hT => ?_
            obtain ⟨hTP, hc, _, _⟩ := htrip hT
            have hfeq : (P.filter fun p => p ∈ T) = T := by
              ext p
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hp => hTP hp
            rw [hfeq, hc]
      _ = ∑ T ∈ triples, ∑ p ∈ P, (if p ∈ T then 1 else 0) := by
            simp only [Finset.card_filter]
      _ = ∑ p ∈ P, ∑ T ∈ triples, (if p ∈ T then 1 else 0) := Finset.sum_comm
      _ = ∑ p ∈ P, (triples.filter fun T => p ∈ T).card := by
            simp only [Finset.card_filter]
  have htot :
      ∑ p ∈ P, (triples.filter fun T => p ∈ T).card ≤ ∑ _ ∈ P, ((P.card - 1) / 2) :=
    Finset.sum_le_sum fun p hp => hdeg hp
  rw [threePointLines_eq_card]
  change 3 * triples.card ≤ P.card * ((P.card - 1) / 2)
  rw [hsum]
  simpa using htot

private lemma five_point_bound {P : Finset Plane} (hP : P.card = 5) :
    threePointLines P ≤ 2 := by
  let triples := (P.powersetCard 3).filter fun (T : Finset Plane) =>
    Collinear ℝ (T : Set Plane) ∧
      ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T
  have htrip {T : Finset Plane} (hT : T ∈ triples) :
      T ⊆ P ∧ T.card = 3 ∧ Collinear ℝ (T : Set Plane) ∧
        ∀ p ∈ P, Collinear ℝ (insert p (T : Set Plane)) → p ∈ T := by
    simpa only [triples, Finset.mem_filter, Finset.mem_powersetCard, and_assoc] using hT
  rw [threePointLines_eq_card]
  change triples.card ≤ 2
  rcases triples.eq_empty_or_nonempty with hemp | ⟨T₀, hT₀⟩
  · simp [hemp]
  · obtain ⟨hT₀P, hc₀, hcol₀, hmax₀⟩ := htrip hT₀
    have hcomp_card : (P \ T₀).card = 2 := by
      rw [Finset.card_sdiff_of_subset hT₀P, hP, hc₀]
    have hcontain {T : Finset Plane} (hT : T ∈ triples.erase T₀) : P \ T₀ ⊆ T := by
      obtain ⟨hne, hTm⟩ := Finset.mem_erase.mp hT
      obtain ⟨hTP, hc, hcol, hmax⟩ := htrip hTm
      have hinter : (T ∩ T₀).card ≤ 1 :=
        card_inter_le_one_of_ne hc hcol hmax hT₀P hc₀ hcol₀ hne
      have hsdiff_eq := Finset.card_sdiff_add_card_inter T T₀
      have hsdiff_sub : T \ T₀ ⊆ P \ T₀ := Finset.sdiff_subset_sdiff hTP (Finset.Subset.refl T₀)
      have hfeq : T \ T₀ = P \ T₀ :=
        Finset.eq_of_subset_of_card_le hsdiff_sub (by omega)
      rw [← hfeq]
      exact Finset.sdiff_subset
    have herase_le : (triples.erase T₀).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun T₁ hT₁ T₂ hT₂ => ?_
      by_contra hne
      obtain ⟨_, hT₁m⟩ := Finset.mem_erase.mp hT₁
      obtain ⟨_, hT₂m⟩ := Finset.mem_erase.mp hT₂
      obtain ⟨_, hc₁, hcol₁, hmax₁⟩ := htrip hT₁m
      obtain ⟨hT₂P, hc₂, hcol₂, _⟩ := htrip hT₂m
      have hinter : (T₁ ∩ T₂).card ≤ 1 :=
        card_inter_le_one_of_ne hc₁ hcol₁ hmax₁ hT₂P hc₂ hcol₂ hne
      have hsub : P \ T₀ ⊆ T₁ ∩ T₂ := Finset.subset_inter (hcontain hT₁) (hcontain hT₂)
      have hle := Finset.card_le_card hsub
      omega
    have hcard_add := Finset.card_erase_add_one hT₀
    omega

/-- Burr–Grünbaum–Sloane (1974) attainability: for every `n ≥ 3`, there exists a planar
configuration of `n` points determining `n * (n - 3) / 6 + 1` exact three-point lines. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    ∃ P : Finset Plane, P.card = n ∧ threePointLines P = n * (n - 3) / 6 + 1

/-- Non-collinear orchard-planting upper bound for `n ≥ 8` outside the remaining sporadic
cardinalities `11`, `16`, and `19`. -/
def H2 : Prop :=
  ∀ P : Finset Plane, 8 ≤ P.card → P.card ≠ 11 → P.card ≠ 16 → P.card ≠ 19 →
    ¬ Collinear ℝ (P : Set Plane) →
    threePointLines P ≤ P.card * (P.card - 3) / 6 + 1

theorem main : H1 → H2 → type_of% @OMA.S_wp_orchard_planting_problem.main := by
  intro h1 h2 n hn h7 h11 h16 h19
  refine ⟨h1 n hn, ?_⟩
  intro P hPcard
  by_cases hsmall : n ≤ 7
  · have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · have hj := johnson_triple_bound P
      rw [hPcard] at hj
      omega
    · have hj := johnson_triple_bound P
      rw [hPcard] at hj
      omega
    · have hf := five_point_bound hPcard
      omega
    · have hj := johnson_triple_bound P
      rw [hPcard] at hj
      omega
  · by_cases hcol : Collinear ℝ (P : Set Plane)
    · rw [threePointLines_eq_zero_of_collinear hcol (by omega)]
      omega
    · have hub := h2 P (by omega) (by omega) (by omega) (by omega) hcol
      rwa [hPcard] at hub

end OMA.R_wp_orchard_planting_problem_R2
