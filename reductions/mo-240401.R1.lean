import OMAStatements.S_mo_240401

/-!
Credit: @bigdegenenergy.

The empty face and the vertices determine the first two g-entries, independently
of the topology. When there are enough vertices, these entries are realized by
all monomials of degree at most one in exactly `m - (n + 2)` variables (with the
usual truncation). This settles the realization problem through dimension two
once the vertex bound is known. The remaining obligations are the vertex bound
and the realization of the higher layers, with divisibility imposed only
between monomials of degree at least two.

The number of variables is natural: in any full witness, downward closure forces
every variable occurring in a monomial to occur as a degree-one monomial. Thus
there are exactly `g₁` active variables whenever the cutoff is at least one.
-/

namespace OMA.R_mo_240401_R1

open OMA.S_mo_240401
open scoped BigOperators

/-- The whole low-degree part, on a fixed set of variables. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (X : Complex m), PureComplex X n → n + 2 ≤ m →
    ∃ L : Finset (Fin (m - (n + 2)) → ℕ),
      (∀ a, a ∈ L ↔ degree a ≤ min 1 ((n + 1) / 2)) ∧
      (∀ i ≤ min 1 ((n + 1) / 2),
        (↑(L.filter fun a => degree a = i).card : ℤ) =
          gEntry (hPolynomial X (n + 1)) i)

/-- The topological obstruction to a sphere on at most a single facet's vertices. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (X : Complex m), PureComplex X n →
    Nonempty (↥(realization X) ≃ₜ Sphere n) → n + 2 ≤ m

/-- In higher dimensions, realize the remaining layers on the fixed variables.
Only divisors still lying in these layers have to be accounted for here. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (X : Complex m), PureComplex X n →
    Nonempty (↥(realization X) ≃ₜ Sphere n) → n + 2 ≤ m → 3 ≤ n →
    ∃ T : Finset (Fin (m - (n + 2)) → ℕ),
      (∀ a ∈ T, 2 ≤ degree a ∧ degree a ≤ (n + 1) / 2) ∧
      (∀ a ∈ T, ∀ b, (∀ v, b v ≤ a v) → 2 ≤ degree b → b ∈ T) ∧
      (∀ i, 2 ≤ i → i ≤ (n + 1) / 2 →
        (↑(T.filter fun a => degree a = i).card : ℤ) =
          gEntry (hPolynomial X (n + 1)) i)

lemma coeff_one_sub_pow (d : ℕ) :
    (((1 : Polynomial ℤ) - Polynomial.X) ^ d).coeff 0 = 1 ∧
    (((1 : Polynomial ℤ) - Polynomial.X) ^ d).coeff 1 = -(d : ℤ) := by
  induction d with
  | zero => simp [Polynomial.coeff_one]
  | succ d ih =>
      constructor
      · rw [pow_succ, Polynomial.mul_coeff_zero, ih.1]
        simp
      · rw [pow_succ, Polynomial.mul_coeff_one, ih.1, ih.2]
        simp [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]

private lemma initial_entries {n m : ℕ} {X : Complex m} (hp : PureComplex X n) :
    gEntry (hPolynomial X (n + 1)) 0 = 1 ∧
    gEntry (hPolynomial X (n + 1)) 1 = (m : ℤ) - (n + 2 : ℕ) := by
  classical
  let f (j : ℕ) := (Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = j).card
  have hf0 : f 0 = 1 := by
    have hs : (Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = 0) = {∅} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_eq_zero,
        Finset.mem_singleton]
      refine ⟨And.right, ?_⟩
      rintro rfl
      exact ⟨hp.1, rfl⟩
    dsimp only [f]
    rw [hs, Finset.card_singleton]
  have hf1 : f 1 = m := by
    have hs : (Finset.univ.filter fun s : Finset (Fin m) => X s ∧ s.card = 1) =
        Finset.univ.image (fun v : Fin m => ({v} : Finset (Fin m))) := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨_, hc⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
        exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨hp.2.1 v, Finset.card_singleton _⟩
    dsimp only [f]
    rw [hs, Finset.card_image_of_injective _ Finset.singleton_injective]
    simp
  let P (j : ℕ) := Polynomial.C (f j : ℤ) * Polynomial.X ^ j *
    ((1 : Polynomial ℤ) - Polynomial.X) ^ (n + 1 - j)
  have hc (i j : ℕ) : (P j).coeff i =
      if j ≤ i then (f j : ℤ) *
        (((1 : Polynomial ℤ) - Polynomial.X) ^ (n + 1 - j)).coeff (i - j) else 0 := by
    dsimp only [P]
    rw [mul_right_comm, Polynomial.coeff_mul_X_pow']
    simp only [Polynomial.coeff_C_mul]
  have hsum (i : ℕ) (hi : i ≤ 1) :
      (hPolynomial X (n + 1)).coeff i = (P 0).coeff i + (P 1).coeff i := by
    change (∑ j ∈ Finset.range (n + 1 + 1), P j).coeff i = _
    rw [Polynomial.finsetSum_coeff, Finset.sum_range_succ', Finset.sum_range_succ']
    have hz : (∑ j ∈ Finset.range n, (P (j + 1 + 1)).coeff i) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      rw [hc, if_neg (by omega)]
    rw [hz]
    simp [add_comm]
  have h0 : (hPolynomial X (n + 1)).coeff 0 = 1 := by
    rw [hsum 0 (by omega), hc, hc, hf0]
    simp [(coeff_one_sub_pow (n + 1)).1]
  have h1 : (hPolynomial X (n + 1)).coeff 1 = (m : ℤ) - (n + 1 : ℕ) := by
    rw [hsum 1 (by omega), hc, hc, hf0, hf1]
    simp [(coeff_one_sub_pow (n + 1)).2, (coeff_one_sub_pow n).1]
    ring
  refine ⟨h0, ?_⟩
  change (hPolynomial X (n + 1)).coeff 1 - (hPolynomial X (n + 1)).coeff 0 = _
  rw [h1, h0]
  push_cast
  ring

private lemma degree_zero_iff {q : ℕ} (a : Fin q → ℕ) : degree a = 0 ↔ a = 0 := by
  exact Fintype.sum_eq_zero_iff_of_nonneg (fun _ => Nat.zero_le _)

private lemma degree_single {q : ℕ} (v : Fin q) :
    degree (Pi.single (M := fun _ => ℕ) v 1) = 1 := by
  exact Fintype.sum_pi_single' v 1

private lemma degree_one_iff {q : ℕ} (a : Fin q → ℕ) :
    degree a = 1 ↔ ∃ v, Pi.single v 1 = a := by
  classical
  constructor
  · intro h
    have hp : 0 < ∑ v, a v := by change 0 < degree a; omega
    obtain ⟨v, hv, hpos⟩ := Finset.sum_pos_iff.mp hp
    have hadd := Finset.add_sum_erase Finset.univ a hv
    change a v + (∑ w ∈ Finset.univ.erase v, a w) = degree a at hadd
    have hv1 : a v = 1 := by omega
    have hrest : (∑ w ∈ Finset.univ.erase v, a w) = 0 := by omega
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => Nat.zero_le (a w))).1 hrest
    refine ⟨v, funext fun w => ?_⟩
    by_cases h : w = v
    · subst w
      simp [hv1]
    · rw [Pi.single_eq_of_ne h, hz w (by simp [h])]
  · rintro ⟨v, rfl⟩
    exact degree_single v

/-- The algebraic special case, requiring no sphere theorem. -/
lemma low_degree_case : H1 := by
  classical
  intro n m X hp hm
  let q := m - (n + 2)
  let k := min 1 ((n + 1) / 2)
  let U : Finset (Fin q → ℕ) :=
    Finset.univ.image (fun v : Fin q => Pi.single v 1)
  let L : Finset (Fin q → ℕ) := (insert 0 U).filter (fun a => degree a ≤ k)
  have hU (a : Fin q → ℕ) : a ∈ U ↔ degree a = 1 := by
    simp only [U, Finset.mem_image, Finset.mem_univ, true_and, degree_one_iff]
  have hk : k ≤ 1 := min_le_left _ _
  have hL (a : Fin q → ℕ) : a ∈ L ↔ degree a ≤ k := by
    simp only [L, Finset.mem_filter, Finset.mem_insert, hU, ← degree_zero_iff a]
    omega
  have hcardU : U.card = q := by
    have hinj : Function.Injective (fun v : Fin q => Pi.single (M := fun _ => ℕ) v 1) := by
      intro v w he
      by_contra hne
      have he' := congrFun he v
      simp [Pi.single_eq_of_ne hne] at he'
    dsimp only [U]
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hg := initial_entries hp
  refine ⟨L, hL, ?_⟩
  intro i hi
  have hcase : i = 0 ∨ i = 1 := by omega
  rcases hcase with rfl | rfl
  · have he : (L.filter fun a => degree a = 0) = {0} := by
      ext a
      simp only [Finset.mem_filter, hL, Finset.mem_singleton, ← degree_zero_iff a]
      omega
    rw [he, Finset.card_singleton, hg.1]
    rfl
  · have he : (L.filter fun a => degree a = 1) = U := by
      ext a
      simp only [Finset.mem_filter, hL, hU]
      omega
    rw [he, hcardU, hg.2]
    exact Int.ofNat_sub hm

/-- The union is a divisibility order ideal: when a divisor drops below degree
 two, it is in the full low-degree layer. The two layers have disjoint degrees. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_240401.main := by
  classical
  intro head vertex tail n m X hp hs
  have hm := vertex n m X hp hs
  obtain ⟨L, hL, hLc⟩ := head n m X hp hm
  by_cases hn : 3 ≤ n
  · obtain ⟨T, hT, hTd, hTc⟩ := tail n m X hp hs hm hn
    refine ⟨m - (n + 2), L ∪ T, ?_, ?_, ?_⟩
    · intro a ha b hb
      have hle : degree b ≤ degree a := Finset.sum_le_sum (fun v _ => hb v)
      rcases Finset.mem_union.mp ha with ha | ha
      · exact Finset.mem_union_left _ ((hL b).2 (hle.trans ((hL a).1 ha)))
      · by_cases h : 2 ≤ degree b
        · exact Finset.mem_union_right _ (hTd a ha b hb h)
        · apply Finset.mem_union_left _
          exact (hL b).2 (le_min (by omega) (hle.trans (hT a ha).2))
    · intro a ha
      rcases Finset.mem_union.mp ha with ha | ha
      · exact ((hL a).1 ha).trans (min_le_right _ _)
      · exact (hT a ha).2
    · intro i hi
      by_cases h : i ≤ 1
      · have he : ((L ∪ T).filter fun a => degree a = i) =
            (L.filter fun a => degree a = i) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨ha | ha, he⟩
            · exact ⟨ha, he⟩
            · have := (hT a ha).1
              omega
          · exact fun ⟨ha, he⟩ => ⟨Or.inl ha, he⟩
        rw [he]
        exact hLc i (le_min h hi)
      · have he : ((L ∪ T).filter fun a => degree a = i) =
            (T.filter fun a => degree a = i) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_union]
          constructor
          · rintro ⟨ha | ha, he⟩
            · have := (hL a).1 ha
              have := min_le_left 1 ((n + 1) / 2)
              omega
            · exact ⟨ha, he⟩
          · exact fun ⟨ha, he⟩ => ⟨Or.inr ha, he⟩
        rw [he]
        exact hTc i (by omega) hi
  · refine ⟨m - (n + 2), L, ?_, ?_, ?_⟩
    · intro a ha b hb
      have hle : degree b ≤ degree a := Finset.sum_le_sum (fun v _ => hb v)
      exact (hL b).2 (hle.trans ((hL a).1 ha))
    · exact fun a ha => ((hL a).1 ha).trans (min_le_right _ _)
    · exact fun i hi => hLc i (le_min (by omega) hi)

end OMA.R_mo_240401_R1
