import OMAStatements.S_opg_growth_of_finitely_presented_groups

-- Credit: @Ethant35
/-!
A finite-group route to Adyan's question.

A marking of a finite group gives two tests at a single radius. Bound the
number of elements reached, and cover the loops of length at most
twice the radius by a small set modulo relators of bounded length.
Pigeonholing the short relators produces one finite presentation. The
second test bounds the size of each fiber. Submultiplicativity then gives
the upper bound at all large radii in every marking.

The lower obstruction is also finite. Polynomial growth would force all
these quotients to have a large abelian section at bounded index.
-/

namespace OMA.R_opg_growth_of_finitely_presented_groups_R2

open OMA.S_opg_growth_of_finitely_presented_groups
open scoped Pointwise
open Filter

section Words

variable {G : Type} [Group G] {S T : Set G}

lemma ball_zero (S : Set G) : ball S 0 = 1 := by
  ext x
  simp [ball, Set.mem_one, eq_comm]

lemma ball_step (S : Set G) (n : ℕ) :
    ball S (n + 1) = insert 1 (S ∪ S⁻¹) * ball S n := by
  ext g
  rw [Set.mem_mul]
  constructor
  · rintro ⟨l, hl, hw, rfl⟩
    cases l with
    | nil =>
      exact ⟨1, Set.mem_insert _ _, 1, ⟨[], by simp, by simp, rfl⟩, one_mul _⟩
    | cons x l =>
      refine ⟨x, Or.inr (hw x (by simp)), l.prod, ?_, rfl⟩
      exact ⟨l, Nat.le_of_succ_le_succ hl, fun y hy => hw y (List.mem_cons_of_mem _ hy), rfl⟩
  · rintro ⟨x, hx, y, ⟨l, hl, hw, rfl⟩, rfl⟩
    rcases hx with rfl | hx
    · rw [one_mul]
      exact ⟨l, hl.trans (Nat.le_succ _), hw, rfl⟩
    · refine ⟨x :: l, Nat.succ_le_succ hl, ?_, rfl⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hx
      · exact hw z hz

lemma ball_power (S : Set G) (n : ℕ) :
    ball S n = (insert 1 (S ∪ S⁻¹)) ^ n := by
  induction n with
  | zero => rw [ball_zero, pow_zero]
  | succ n ih => rw [ball_step, ih, pow_succ']

lemma ball_image {Q : Type} [Group Q] (π : G →* Q) (S : Set G) (n : ℕ) :
    π '' ball S n = ball (π '' S) n := by
  rw [ball_power, ball_power, Set.image_pow, Set.image_insert_eq, map_one,
    Set.image_union, Set.image_inv]

lemma letters_finite (hS : S.Finite) : (insert 1 (S ∪ S⁻¹)).Finite := by
  exact (hS.union hS.inv).insert _

lemma balls_finite (hS : S.Finite) (n : ℕ) : (ball S n).Finite := by
  induction n with
  | zero => rw [ball_zero]; exact Set.finite_one
  | succ n ih => rw [ball_step]; exact (letters_finite hS).mul ih

lemma inverse_word {x : G} {n : ℕ} (hx : x ∈ ball S n) : x⁻¹ ∈ ball S n := by
  obtain ⟨l, h, e, rfl⟩ := hx
  refine ⟨(l.map fun a => a⁻¹).reverse, by simpa using h, ?_, (List.prod_inv_reverse l).symm⟩
  intro z hz
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
  simpa only [inv_inv, or_comm] using e a ha

lemma ball_sum (S : Set G) (m n : ℕ) :
    ball S (m + n) = ball S m * ball S n := by
  rw [ball_power, ball_power, ball_power, pow_add]

lemma reaches (h : Subgroup.closure S = ⊤) (x : G) : ∃ n : ℕ, x ∈ ball S n := by
  have hx : x ∈ Subgroup.closure S := by rw [h]; exact Subgroup.mem_top _
  induction hx using Subgroup.closure_induction with
  | mem y hy =>
    exact ⟨1, [y], le_rfl, fun z hz => Or.inl ((List.mem_singleton.mp hz).symm ▸ hy),
      List.prod_singleton⟩
  | one => exact ⟨0, [], le_rfl, by simp, rfl⟩
  | mul a b _ _ ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    exact ⟨m + n, by rw [ball_sum]; exact Set.mul_mem_mul hm hn⟩
  | inv x _ hx => exact hx.imp fun _ hw => inverse_word hw

lemma ball_inclusion {n m : ℕ} (h : n ≤ m) : ball S n ⊆ ball S m := by
  rw [ball_power, ball_power]
  exact Set.pow_subset_pow_right (Set.mem_insert _ _) h

lemma compare_markings (hS : S.Finite) (hg : Subgroup.closure S = ⊤) (hT : T.Finite) :
    ∃ a : ℕ, 1 ≤ a ∧ ∀ n, growth T n ≤ growth S (a * n) := by
  choose rad hr using reaches hg
  obtain ⟨a, ha⟩ := ((letters_finite hT).image rad).exists_le
  have hi : insert 1 (T ∪ T⁻¹) ⊆ ball S (a+1) := by
    intro x hx
    exact ball_inclusion ((ha _ (Set.mem_image_of_mem rad hx)).trans (Nat.le_succ _)) (hr x)
  refine ⟨a+1, Nat.succ_pos _, fun n => Set.ncard_le_ncard ?_ (balls_finite hS _)⟩
  rw [ball_power, ball_power, pow_mul, ← ball_power S (a+1)]
  exact Set.pow_subset_pow_left hi

lemma block_growth (hS : S.Finite) (m k : ℕ) : growth S (m*k) ≤ growth S m ^ k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, pow_zero, growth, ball_zero]
    exact (Set.ncard_singleton (1 : G)).le
  | succ k ih =>
    rw [Nat.mul_succ, pow_succ]
    refine le_trans ?_ (Nat.mul_le_mul_right _ ih)
    unfold growth
    rw [ball_sum, ← Set.ncard_prod]
    rw [← Set.image_mul_prod]
    exact Set.ncard_image_le ((balls_finite hS _).prod (balls_finite hS _))

end Words

/-- One ball for each requested precision suffices. For a comparison factor
    a, round a*n up to the next multiple of the chosen block length m.
    Once n ≥ m the rounded radius is at most (a+1)*n. -/
lemma sparse_entropy (f g : ℕ → ℕ) (a : ℕ)
    (hcomp : ∀ n, g n ≤ f (a*n)) (hm : Monotone f)
    (hb : ∀ m k, f (m*k) ≤ f m ^ k)
    (hs : ∀ j : ℕ, ∃ k ≥ j, ∃ m : ℕ, 0 < m ∧ f m ^ k ≤ 2 ^ m) :
    IsSubexponential g := by
  intro c hc
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (2 : ℝ) hc
  obtain ⟨k, hk, m, hpos, hsmall⟩ := hs (j * (a+1) + 1)
  apply eventually_atTop.mpr
  refine ⟨m, fun n hn => ?_⟩
  let q := a*n / m + 1
  have hlow : a*n ≤ m*q := (Nat.lt_mul_div_succ _ hpos).le
  have hupp : m*q ≤ (a+1)*n := by
    dsimp only [q]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_div_le _ _) hn
  have hblock : g n ^ k ≤ 2 ^ (m * q) := by
    calc
      _ ≤ (f m ^ q) ^ k :=
        Nat.pow_le_pow_left ((hcomp n).trans ((hm hlow).trans (hb m q))) _
      _ = (f m ^ k) ^ q := by rw [← pow_mul, ← pow_mul, Nat.mul_comm q]
      _ ≤ (2 ^ m) ^ q := Nat.pow_le_pow_left hsmall _
      _ = _ := (pow_mul _ _ _).symm
  have hexp : j * (m*q) ≤ n*k := by
    calc
      _ ≤ j * ((a+1)*n) := Nat.mul_le_mul_left _ hupp
      _ = n * (j * (a+1)) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left n (by omega)
  have hc0 : 0 ≤ c := le_trans zero_le_one hc.le
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ (g n : ℝ))
    (pow_nonneg hc0 n) (by omega : k ≠ 0)).mp
  calc
    _ ≤ (2 : ℝ) ^ (m*q) := by exact_mod_cast hblock
    _ ≤ (c ^ j) ^ (m*q) := pow_le_pow_left₀ (by norm_num) hj.le _
    _ ≤ (c ^ n) ^ k := by
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_right₀ hc.le hexp

lemma polynomial_rescale (f g : ℕ → ℕ) (a : ℕ) (hcomp : ∀ n, g n ≤ f (a*n))
    (hf : IsPolynomiallyBounded f) : IsPolynomiallyBounded g := by
  obtain ⟨C, e, h⟩ := hf
  refine ⟨C * (a+1)^e, e, fun n => ?_⟩
  rw [Nat.mul_assoc, ← Nat.mul_pow]
  exact (hcomp n).trans ((h _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (by rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega) _)))

section Quotients

variable {d : ℕ} {R : Set (FreeGroup (Fin d))} {Q : Type} [Group Q] {f : Fin d → Q}

lemma image_marking (h : ∀ w ∈ R, FreeGroup.lift f w = 1) (n : ℕ) :
    PresentedGroup.toGroup h '' ball (Set.range (PresentedGroup.of (rels := R))) n =
      ball (Set.range f) n := by
  rw [ball_image, ← Set.range_comp]
  simp only [Function.comp_def, PresentedGroup.toGroup.of]

lemma growth_quotient (h : ∀ w ∈ R, FreeGroup.lift f w = 1) (n : ℕ) :
    growth (Set.range f) n ≤ growth (Set.range (PresentedGroup.of (rels := R))) n := by
  unfold growth
  rw [← image_marking h]
  exact Set.ncard_image_le (balls_finite (Set.finite_range _) n)

/-- Each quotient point in the ball has a fixed short lift. A different
    lift differs by a loop of length at most 2r. Cover such loops by A
    modulo the chosen relators, and count pairs of a representative and
    a quotient point. No injectivity radius assumption is needed. -/
lemma growth_lift (R : Set (FreeGroup (Fin d))) (r : ℕ)
    {A : Set (FreeGroup (Fin d))} (hA : A.Finite)
    (hloop : ∀ w ∈ ball (Set.range (FreeGroup.of : Fin d → _)) (r+r),
      FreeGroup.lift f w = 1 → ∃ a ∈ A, w * a⁻¹ ∈ Subgroup.normalClosure R) :
    growth (Set.range (PresentedGroup.of (rels := R))) r ≤ A.ncard * growth (Set.range f) r := by
  let B := ball (Set.range (FreeGroup.of : Fin d → _)) r
  let π := FreeGroup.lift f
  let σ := Function.invFunOn π B
  let F : FreeGroup (Fin d) × Q → PresentedGroup R :=
    fun z => PresentedGroup.mk R (z.1 * σ z.2)
  have he : ball (Set.range (PresentedGroup.of (rels := R))) r = PresentedGroup.mk R '' B := by
    unfold B
    rw [ball_image, ← Set.range_comp]
    rfl
  have him : π '' B = ball (Set.range f) r := by
    unfold B π
    rw [ball_image, ← Set.range_comp]
    simp only [Function.comp_def, FreeGroup.lift_apply_of]
  have hsub : PresentedGroup.mk R '' B ⊆ F '' (A ×ˢ (π '' B)) := by
    rintro _ ⟨u, hu, rfl⟩
    have hv : σ (π u) ∈ B := Function.invFunOn_apply_mem (f := π) hu
    have heq : π (σ (π u)) = π u := Function.invFunOn_apply_eq (f := π) hu
    have hw : u * (σ (π u))⁻¹ ∈ ball (Set.range (FreeGroup.of : Fin d → _)) (r+r) := by
      rw [ball_sum]
      exact Set.mul_mem_mul hu (inverse_word hv)
    have hid : π (u * (σ (π u))⁻¹) = 1 := by rw [map_mul, map_inv, heq, mul_inv_cancel]
    obtain ⟨a, ha, hrel⟩ := hloop _ hw hid
    refine ⟨(a, π u), ⟨ha, u, hu, rfl⟩, ?_⟩
    have heq' := PresentedGroup.mk_eq_one_iff.mpr hrel
    rw [map_mul, map_inv] at heq'
    have hrep := eq_of_mul_inv_eq_one heq'
    change PresentedGroup.mk R (a * σ (π u)) = PresentedGroup.mk R u
    rw [map_mul, ← hrep, ← map_mul, inv_mul_cancel_right]
  have hfin : (A ×ˢ (π '' B)).Finite :=
    hA.prod ((balls_finite (Set.finite_range _) r).image π)
  unfold growth
  rw [he, ← him, ← Set.ncard_prod]
  exact (Set.ncard_le_ncard hsub (hfin.image F)).trans (Set.ncard_image_le hfin)

end Quotients

/-- Finite construction problem. Both the alphabet size d and the allowed
    relator length L must work for all k. The marking, quotient, radius
    and subset of short relators may vary freely with k. If all short
    loops follow from R then A can be the singleton containing 1. -/
def H1 : Prop :=
  ∃ d L : ℕ, ∀ k : ℕ,
    ∃ R : ↥(𝒫 (ball (Set.range (FreeGroup.of : Fin d → _)) L)),
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : Fin d → Q) (r : ℕ),
      0 < r ∧ Subgroup.closure (Set.range f) = ⊤ ∧
      (∀ w ∈ R.val, FreeGroup.lift f w = 1) ∧
      ∃ A : Set (FreeGroup (Fin d)), A.Finite ∧
      (∀ w ∈ ball (Set.range (FreeGroup.of : Fin d → _)) (r+r),
        FreeGroup.lift f w = 1 → ∃ a ∈ A, w * a⁻¹ ∈ Subgroup.normalClosure R.val) ∧
      (A.ncard * growth (Set.range f) r) ^ k ≤ 2 ^ r ∧
      ∀ H : Subgroup Q, H.index ≤ k →
        k * Nat.card (Abelianization H) ^ k < Nat.card Q

/-- Finite polynomial growth forces a large abelian section. This is the
    uniform integer form needed here of the consequence of L. Sabatini,
    On finite groups with polynomial diameter, arXiv:2106.13577, Thm 1.1(A).
    At the diameter D the ball bound gives |Q| ≤ C (D+1)^e. The symmetric
    marking with identity has at most 2d+1 elements. -/
def H2 : Prop :=
  ∀ d C e : ℕ, ∃ b : ℕ, ∀ (Q : Type) [Group Q] [Finite Q] (f : Fin d → Q),
    Subgroup.closure (Set.range f) = ⊤ →
    (∀ n : ℕ, growth (Set.range f) n ≤ C * (n+1)^e) →
    ∃ H : Subgroup Q, H.index ≤ b ∧ Nat.card Q ≤ b * Nat.card (Abelianization H) ^ b

theorem main : H1 → H2 → type_of% @OMA.S_opg_growth_of_finitely_presented_groups.main := by
  rintro ⟨d, L, h⟩ hsection
  have hfin := balls_finite (Set.finite_range (FreeGroup.of : Fin d → _)) L
  let _ := hfin.powerset.to_subtype
  obtain ⟨R, hR⟩ := frequently_exists.mp (Eventually.frequently (Eventually.of_forall
    (f := atTop) h))
  have hrfin : R.val.Finite := hfin.subset R.property
  let _ := hrfin.to_subtype
  let S := Set.range (PresentedGroup.of (rels := R.val))
  have hS : S.Finite := Set.finite_range _
  have hg : Subgroup.closure S = ⊤ := PresentedGroup.closure_range_of R.val
  have hunbounded := frequently_atTop.mp hR
  refine ⟨PresentedGroup R.val, inferInstance, inferInstance, ?_⟩
  intro T hT ht
  constructor
  · obtain ⟨a, _, ha⟩ := compare_markings hS hg hT
    refine sparse_entropy (growth S) (growth T) a ha ?_ (block_growth hS) ?_
    · intro n m hnm
      exact Set.ncard_le_ncard (ball_inclusion hnm) (balls_finite hS _)
    · intro j
      obtain ⟨k, hk, Q, gQ, finQ, f, r, hr, _, _, A, hA, hloop, hsmall, _⟩ := hunbounded j
      refine ⟨k, hk, r, hr, ?_⟩
      exact (Nat.pow_le_pow_left (growth_lift R.val r hA hloop) k).trans hsmall
  · intro hpoly
    obtain ⟨a, _, ha⟩ := compare_markings hT ht hS
    obtain ⟨C, e, hbound⟩ := polynomial_rescale _ _ a ha hpoly
    obtain ⟨b, hb⟩ := hsection d C e
    obtain ⟨k, hk, Q, gQ, finQ, f, r, _, hgen, hrel, _, _, _, _, hsmall⟩ := hunbounded b
    obtain ⟨H, hi, hlarge⟩ := hb Q f hgen fun n => (growth_quotient hrel n).trans (hbound n)
    have hpos : 0 < Nat.card (Abelianization H) := Nat.card_pos
    exact (hsmall H (hi.trans hk)).not_ge
      (hlarge.trans (Nat.mul_le_mul hk (Nat.pow_le_pow_right hpos hk)))

end OMA.R_opg_growth_of_finitely_presented_groups_R2
