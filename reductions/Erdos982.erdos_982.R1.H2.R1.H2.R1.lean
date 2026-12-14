import OMAReductions.R_Erdos982_erdos_982_R1_H2_R1

/-!
# Erdős 982. Mixed distances across cuts of a convex polygon
Author: Ethan (@Ethant35)

For a partition S = A ∪ B, a mixed radius at i is a distance from i
attained both in A and in B. Count pin-radius pairs, so a given radius
can contribute once at each pin. Put s = |S|, a = |A| and b = |B| ≤ a.

We adapt the bisector counting argument of Peiwei Wu and Qian Peng,
Average pinned distances in the rational plane, hexagon:2612.00264,
https://hexagonmath.org/pdf/2612.00264v1. We allow arbitrary real
coordinates and keep a quantitative term for the overlap of the two
lists at each pin.

Counts in this file INCLUDE distance zero when the pin is a target.
Thus failure at every vertex of a 2m-gon gives a sum at most 2m².
A minimal nonempty subset with sum at most s²/2 must satisfy, for
every cut with b positive, both inequalities below for its mixed count L.

  2 L ≥ 2 s − (a − b)²
  L > b + b² (s (a − b) + 4a) / (2 s²)

The second bound is useful even far from a bisection. In particular,
one shared pin-radius pair per point on the small side never suffices.

The stronger q = 2 estimate below even proves the Wu–Peng average
when each subset of size ≥ 3 has some cut with overlap at most
b²(a − b)/(2s). We deduce their rational case by an integer descent.
It suffices to preserve the existing distance equalities on each subset
by a nonconstant integer placement, allowing other points to coincide.

We then let arbitrary exterior points join a rational set. A point
outside the rational plane can have rational squared distance to at
most two rational pins, by solving two linear equations. The resulting
bound a(b+2) ≤ 2b(b+1) for a failing rational part of size a with
b exterior vertices yields two_thirds. If at least two thirds of the
vertices are rational, some rational pin attains the desired bound.

H1 is proved by bisector_bound. H2, the case with simultaneous
large overlaps, is open. We use the threshold lemma hK_of_genA
from the parent reduction to handle its comparison encoding.
-/

open private OMA.R_Erdos982_erdos_982_R1_H2_R1.hK_of_genA from
  OMAReductions.R_Erdos982_erdos_982_R1_H2_R1

namespace OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- At most two pins can witness a fixed nontrivial equality. -/
def H1 : Prop := ∀ {n : ℕ} (p : Fin n → ℝ²), Function.Injective p →
  IsCcwConvexPolygon p → ∀ x y, x ≠ y →
    (univ.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))).card ≤ 2

/-- The remaining case has a balanced-cut obstruction on the whole polygon,
and an induced subset with large overlap on every cut. -/
def H2 : Prop := ∀ m : ℕ, 7 ≤ m → ∀ [NeZero (2*m)] (p : Fin (2*m) → ℝ²),
  Function.Injective p → IsCcwConvexPolygon p → p 0 = 0 →
  (∀ v, ∃ r : ℝ, 2 < ((univ.erase v).filter (fun j ↦ dist (p v) (p j) = r)).card) →
  let R := fun (i : Fin (2*m)) (Y : Finset (Fin (2*m))) ↦ Y.image (fun j ↦ dist (p i) (p j))
  let L := fun (S A B : Finset (Fin (2*m))) ↦ ∑ i ∈ S, (R i A ∩ R i B).card
  (∀ A B, Disjoint A B → A ∪ B = univ →
    4 * A.card * B.card + 2 * (2*m) ≤ 2 * L univ A B + (2*m)^2) →
  (∃ S, S.Nonempty ∧ 2 * (∑ i ∈ S, (R i S).card) ≤ S.card^2 ∧
    ∀ A B, Disjoint A B → A ∪ B = S → 0 < B.card → B.card ≤ A.card →
      let s := S.card
      let a := A.card
      let b := B.card
      4 * a * b + 2 * s ≤ 2 * L S A B + s^2 ∧
      2 * b * s^2 + a * b^2 * (s + 4) < 2 * s^2 * L S A B + s * b^3) →
  (∀ q : Fin (2*m) → ℝ², Function.Injective q → IsCcwConvexPolygon q →
    (∀ i x y, dist (p i) (p x) = dist (p i) (p y) → dist (q i) (q x) = dist (q i) (q y)) →
    3 * (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = q i j)).card < 2*(2*m)) →
  ∃ i, m < (R i univ).card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos654.erdos_654.variants.general_position.R1.H2.lean#L7-L17 (via LTS Wiki)
theorem e654_collinear_perpBisector (y z : EuclideanSpace ℝ (Fin 2)) (hyz : y ≠ z) :
    Collinear ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 1 + 1) := ⟨by simp⟩
  rw [collinear_iff_rank_le_one]
  have h1 : vectorSpan ℝ (AffineSubspace.perpBisector y z : Set (EuclideanSpace ℝ (Fin 2))) =
      (ℝ ∙ (z -ᵥ y))ᗮ := by
    rw [← AffineSubspace.direction_perpBisector]
    rfl
  rw [h1, ← Module.finrank_eq_rank, Submodule.finrank_orthogonal_span_singleton (n := 1)]
  · simp
  · exact vsub_ne_zero.mpr hyz.symm

theorem at_most_two {n : ℕ} (T : Finset (Fin n))
    (bad : ∀ {i j k}, i ∈ T → j ∈ T → k ∈ T → i < j → j < k → False) : T.card ≤ 2 := by
  by_contra! h
  obtain ⟨i, j, k, hi, hj, hk, hij, hik, hjk⟩ := two_lt_card_iff.mp h
  rcases lt_or_gt_of_ne hij with h1 | h1
  · rcases lt_or_gt_of_ne hjk with h2 | h2
    · exact bad hi hj hk h1 h2
    rcases lt_or_gt_of_ne hik with h3 | h3
    · exact bad hi hk hj h3 h2
    · exact bad hk hi hj h3 h1
  · rcases lt_or_gt_of_ne hik with h2 | h2
    · exact bad hj hi hk h1 h2
    rcases lt_or_gt_of_ne hjk with h3 | h3
    · exact bad hj hk hi h3 h2
    · exact bad hk hj hi h3 h1

theorem bisector_bound : H1 := by
  intro n p hp hpoly x y hxy
  let T := univ.filter (fun i ↦ dist (p i) (p x) = dist (p i) (p y))
  have ht {i : Fin n} (hi : i ∈ T) : p i ∈ AffineSubspace.perpBisector (p x) (p y) :=
    AffineSubspace.mem_perpBisector_iff_dist_eq.mpr (mem_filter.mp hi).2
  have bad {i j k : Fin n} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
      (hij : i < j) (hjk : j < k) : False := by
    have h : (∡ (p i) (p j) (p k)).sign ≠ 0 := by rw [hpoly hij hjk]; exact one_ne_zero
    have hnc := affineIndependent_iff_not_collinear_set.mp
      (oangle_ne_zero_and_ne_pi_iff_affineIndependent.mp (Real.Angle.sign_ne_zero_iff.mp h))
    apply hnc
    apply (e654_collinear_perpBisector _ _ (hp.ne hxy)).subset
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact ht hi
    · exact ht hj
    · exact ht hk
  exact at_most_two T @bad

/-- The collision count is the sum of the squares of the sizes of
the nonempty distance classes. The first inequality uses the integer
bound j² + 2 ≥ 3j. The second uses (b j − t)² ≥ 0. -/
theorem pin_moments {ι : Type} (Y : Finset ι) (f : ι → ℝ) (b t : ℕ) :
    let E := ∑ x ∈ Y, (Y.filter (fun y ↦ f x = f y)).card
    3 * Y.card ≤ E + 2 * (Y.image f).card ∧
    2 * b * t * Y.card ≤ b^2 * E + t^2 * (Y.image f).card := by
  intro E
  let F := fun r ↦ (Y.filter (fun x ↦ f x = r)).card
  have hmaps : ∀ x ∈ Y, f x ∈ Y.image f := fun x hx ↦ mem_image_of_mem f hx
  have h0 : ∑ r ∈ Y.image f, F r = Y.card :=
    (card_eq_sum_card_fiberwise hmaps).symm
  have he : ∑ r ∈ Y.image f, (F r)^2 = E := by
    calc
      _ = ∑ r ∈ Y.image f, ∑ _x ∈ Y with f _x = r, F r := by
        simp only [sum_const, smul_eq_mul, F, pow_two]
      _ = ∑ x ∈ Y, F (f x) := sum_fiberwise_of_maps_to' hmaps F
      _ = E := by
        apply sum_congr rfl
        intro x _
        apply congrArg Finset.card
        exact filter_congr fun _ _ ↦ eq_comm
  constructor
  · rw [← he, ← h0, mul_sum, mul_comm 2, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    by_cases h : F r ≤ 1
    · interval_cases F r <;> decide
    · nlinarith
  · have ht : ∑ _r ∈ Y.image f, t^2 = t^2 * (Y.image f).card := by simp [mul_comm]
    rw [← he, ← h0, mul_sum, mul_sum, ← ht, ← sum_add_distrib]
    apply sum_le_sum
    intro r _
    zify
    nlinarith [sq_nonneg ((b : ℤ) * F r - t)]

/-- Sum the local estimates over a set of pins X. -/
theorem moments {ι : Type} (d : ι → ι → ℝ) (X Y : Finset ι) (b t : ℕ) :
    let C := ∑ i ∈ X, (Y.image (d i)).card
    let E := ∑ i ∈ X, ∑ x ∈ Y, (Y.filter (fun y ↦ d i x = d i y)).card
    3 * X.card * Y.card ≤ E + 2 * C ∧
    2 * b * t * X.card * Y.card ≤ b^2 * E + t^2 * C := by
  intro C E
  have h1 := sum_le_sum (s := X) fun i _ ↦ (pin_moments Y (d i) b t).1
  have h2 := sum_le_sum (s := X) fun i _ ↦ (pin_moments Y (d i) b t).2
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← mul_sum] at h1 h2
  constructor
  · simpa only [E, C, mul_assoc, mul_comm, mul_left_comm] using h1
  · simpa only [E, C, mul_assoc, mul_comm, mul_left_comm] using h2

/-- Count triples by their ordered target pair. The diagonal pairs
have every pin as a witness, while the others have at most two. -/
theorem collisions {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (X Y : Finset ι) :
    (∑ i ∈ X, ∑ x ∈ Y, (Y.filter (fun y ↦ d i x = d i y)).card) + 2 * Y.card ≤
      X.card * Y.card + 2 * Y.card^2 := by
  have hrow (x : ι) (hx : x ∈ Y) :
      (∑ i ∈ X, (Y.filter (fun y ↦ d i x = d i y)).card) + 2 ≤ X.card + 2 * Y.card := by
    simp only [card_filter]
    rw [sum_comm]
    have hcol (y : ι) (_ : y ∈ Y) :
        (∑ i ∈ X, if d i x = d i y then 1 else 0) + (if y = x then 2 else 0) ≤
        (if y = x then X.card else 0) + 2 := by
      by_cases he : y = x
      · simp [he]
      rw [← card_filter, if_neg he, if_neg he, add_zero, zero_add]
      exact (card_le_card (filter_subset_filter _ (subset_univ X))).trans (hq x y (Ne.symm he))
    have hs := sum_le_sum hcol
    simpa only [sum_add_distrib, sum_ite_eq', if_pos hx, sum_const, smul_eq_mul,
      mul_comm (Y.card) 2] using hs
  have hs := sum_le_sum hrow
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at hs
  rw [sum_comm]
  simpa only [pow_two, mul_assoc, mul_comm, mul_left_comm] using hs

/-- For any targets Y, at least |Y| (|X| + 1 − |Y|) radii are
occupied in total over the pins X, counting the diagonal. -/
theorem basic_count {ι : Type} [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (X Y : Finset ι) :
    X.card * Y.card + Y.card ≤ (∑ i ∈ X, (Y.image (d i)).card) + Y.card^2 := by
  linarith only [(moments d X Y 1 1).1, collisions d hq X Y]

/-- The overlap term is exact. No assumption is made on the way
equal distances are distributed within a radius class. -/
theorem cut_identity {ι : Type} [DecidableEq ι] (d : ι → ι → ℝ) {S A B : Finset ι}
    (hu : A ∪ B = S) :
    (∑ i ∈ S, (S.image (d i)).card) +
      (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) =
      (∑ i ∈ S, (A.image (d i)).card) + ∑ i ∈ S, (B.image (d i)).card := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← hu, image_union, card_union_add_card_inter]

/-- A bound most useful for balanced cuts. -/
theorem balanced_cut {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    {S A B : Finset ι} (hd : Disjoint A B) (hu : A ∪ B = S)
    (hs : 2 * (∑ i ∈ S, (S.image (d i)).card) ≤ S.card^2) :
    4 * A.card * B.card + 2 * S.card ≤
      2 * (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) + S.card^2 := by
  have hc : S.card = A.card + B.card := by rw [← hu, card_union_of_disjoint hd]
  have hA := basic_count d hq S A
  have hB := basic_count d hq S B
  rw [hc] at hA hB hs ⊢
  linarith only [hA, hB, hs, cut_identity d hu]

/-- Keep the contribution of the pins in A. Within A the lower
moment estimate consumes the same bisector budget as pins in B.
Use the square (|B| j − |S|)² for each shell of a pin in B. -/
theorem cut_budget {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    {S A B : Finset ι} (hd : Disjoint A B) (hu : A ∪ B = S) :
    let s := S.card
    let a := A.card
    let b := B.card
    let U := ∑ i ∈ A, (A.image (d i)).card
    let T := ∑ i ∈ S, (S.image (d i)).card
    let L := ∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card
    s^2 * (U + a*b + b) + 2 * a * b^2 * (s + 1) ≤
      s^2 * (T + L) + b^2 * (a*b + 2*U) := by
  intro s a b U T L
  let V := ∑ i ∈ B, (A.image (d i)).card
  let W := ∑ i ∈ S, (B.image (d i)).card
  let E := fun (X : Finset ι) ↦ ∑ i ∈ X, ∑ x ∈ A, (A.filter (fun y ↦ d i x = d i y)).card
  have hc : s = a + b := by unfold s a b; rw [← hu, card_union_of_disjoint hd]
  have he : E S = E A + E B := by unfold E; rw [← hu, sum_union hd]
  have hi : T + L = U + V + W := by
    rw [show T + L = (∑ i ∈ S, (A.image (d i)).card) + W from cut_identity d hu]
    congr 1
    rw [← hu, sum_union hd]
  have hw : a*b + b ≤ W := by
    have h : s*b+b ≤ W + b^2 := basic_count d hq S B
    rw [hc] at h
    linarith only [h]
  have hsmall : E B + 2*a ≤ a*b + 2*U := by
    have h : E S + 2*a ≤ s*a + 2*a^2 := collisions d hq S A
    have h' : 3*a*a ≤ E A + 2*U := (moments d A A 1 1).1
    rw [he, hc] at h
    linarith only [h, h']
  have hm : 2*b*s*b*a ≤ b^2 * E B + s^2 * V := (moments d B A b s).2
  rw [hi]
  linarith only [hm, Nat.mul_le_mul_left (b^2) hsmall, Nat.mul_le_mul_left (s^2) hw]

/-- The parameter q interpolates between the threshold needed here
(q = 0), the sum conjecture of Fishburn (q = 1), and the stronger
rational-plane threshold of Wu and Peng (q = 2). -/
theorem budget_arithmetic {s a b U T L q : ℕ} (hc : s = a+b) (hb : 0 < b) (hba : b ≤ a)
    (hU : a^2 + q*a ≤ 2*U) (hT : 2*T ≤ s^2 + q*s)
    (hstrict : a^2 + q*a < 2*U ∨ 2*T < s^2 + q*s)
    (hbudget : s^2 * (U + a*b + b) + 2*a*b^2*(s+1) ≤ s^2 * (T+L) + b^2 * (a*b + 2*U)) :
    2*b*s^2 + a*b^2*(s+4) < 2*s^2*L + s*b^3 + q*b*(s^2 + 2*a*b) := by
  subst s
  zify at *
  have hc : 0 < ((a : ℤ) + b)^2 - 2*b^2 := by
    nlinarith [mul_nonneg (show 0 ≤ (a : ℤ) - b by omega) (show 0 ≤ (a : ℤ) + b by omega)]
  have hs : 0 < ((a : ℤ) + b)^2 := by positivity
  rcases hstrict with h | h
  · linarith only [hbudget, mul_lt_mul_of_pos_left h hc, mul_le_mul_of_nonneg_left hT hs.le]
  · linarith only [hbudget, mul_le_mul_of_nonneg_left hU hc.le, mul_lt_mul_of_pos_left h hs]

/-- If the sum falls below the threshold on S but not on A, then even
an unbalanced cut must have substantial intersection of the lists. -/
theorem mixed_cut {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    {S A B : Finset ι} (hd : Disjoint A B) (hu : A ∪ B = S)
    (hb : 0 < B.card) (hba : B.card ≤ A.card)
    (hs : 2 * (∑ i ∈ S, (S.image (d i)).card) ≤ S.card^2)
    (ha : A.card^2 < 2 * (∑ i ∈ A, (A.image (d i)).card)) :
    let s := S.card
    let a := A.card
    let b := B.card
    let L := ∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card
    2*b*s^2 + a*b^2*(s+4) < 2*s^2*L + s*b^3 := by
  have hc : S.card = A.card + B.card := by rw [← hu, card_union_of_disjoint hd]
  simpa only [zero_mul, add_zero] using budget_arithmetic (q := 0) hc hb hba
    (by simpa using ha.le) (by simpa using hs) (.inl (by simpa using ha)) (cut_budget d hq hd hu)

/-- Work inside a smallest set with a low sum. Its proper nonempty
subsets are strictly above the threshold, hence all cuts pay the cost. -/
theorem mixed_core {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (P : Finset ι) (hp : P.Nonempty)
    (ht : 2 * (∑ i ∈ P, (P.image (d i)).card) ≤ P.card^2) :
    ∃ S ⊆ P, S.Nonempty ∧ 2 * (∑ i ∈ S, (S.image (d i)).card) ≤ S.card^2 ∧
      ∀ A B, Disjoint A B → A ∪ B = S → 0 < B.card → B.card ≤ A.card →
        let s := S.card
        let a := A.card
        let b := B.card
        let L := ∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card
        4*a*b + 2*s ≤ 2*L + s^2 ∧ 2*b*s^2 + a*b^2*(s+4) < 2*s^2*L + s*b^3 := by
  let F := P.powerset.filter fun S ↦ S.Nonempty ∧ 2 * (∑ i ∈ S, (S.image (d i)).card) ≤ S.card^2
  obtain ⟨S, hS, hmin⟩ := F.exists_min_image Finset.card
    ⟨P, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hp, ht⟩⟩
  obtain ⟨hs, hi, hlow⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  refine ⟨S, hsub, hi, hlow, ?_⟩
  intro A B hd hu hb hba
  refine ⟨balanced_cut d hq hd hu hlow, mixed_cut d hq hd hu hb hba hlow ?_⟩
  by_contra! ha
  have hsA : A ⊆ S := by rw [← hu]; exact subset_union_left
  have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (hsA.trans hsub),
    card_pos.mp (hb.trans_le hba), ha⟩
  have hh := hmin A hA
  rw [← hu, card_union_of_disjoint hd] at hh
  omega

/-- A useful sufficient condition allowing many overlaps. In a suitable
cut of each subset, the shared list need only be as small as the
smaller side of the cut. No relation between cuts is required. -/
theorem sparse_split_bound {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (P : Finset ι) (hp : P.Nonempty)
    (hcut : ∀ S ⊆ P, 2 ≤ S.card → ∃ A B, Disjoint A B ∧ A ∪ B = S ∧
      0 < B.card ∧ B.card ≤ A.card ∧
      (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) ≤ B.card) :
    P.card^2 < 2 * (∑ i ∈ P, (P.image (d i)).card) := by
  by_contra! ht
  obtain ⟨S, hs, hi, hlow, h⟩ := mixed_core d hq P hp ht
  have htwo : 2 ≤ S.card := by
    by_contra! hf
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show S.card = 1 from by have := card_pos.mpr hi; omega)
    simp at hlow
  obtain ⟨A, B, hd, hu, hb, hba, hmix⟩ := hcut S hs htwo
  have hh := (h A B hd hu hb hba).2
  have h1 := Nat.mul_le_mul_left (2*S.card^2) hmix
  have h2 := Nat.mul_le_mul_right (S.card * B.card^2) hba
  linarith only [hh, h1, h2, Nat.zero_le (A.card * B.card^2)]

/-- Injectivity makes zero an additional distance at every pin. -/
theorem diagonal_count {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p) (i : Fin n) :
    (univ.image (fun j ↦ dist (p i) (p j))).card =
      {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard + 1 := by
  let f := fun j ↦ dist (p i) (p j)
  have h : {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)} =
      (↑((univ.erase i).image f) : Set ℝ) := by
    ext x
    simp only [Set.mem_ofPred_eq, mem_coe, mem_image, mem_erase, mem_univ, and_true, f]
    exact exists_congr fun _ ↦ and_congr_right fun _ ↦ eq_comm
  have hn : f i ∉ (univ.erase i).image f := by
    intro hi
    obtain ⟨j, hj, he⟩ := mem_image.mp hi
    unfold f at he
    rw [dist_self, dist_eq_zero] at he
    exact (mem_erase.mp hj).1 (hp he).symm
  have hu : univ.image f = insert (f i) ((univ.erase i).image f) := by
    rw [← image_insert, insert_erase (mem_univ _)]
  rw [h, Set.ncard_coe_finset]
  exact congrArg Finset.card hu |>.trans (card_insert_of_notMem hn)

/-- Wu and Peng obtain the stronger sum threshold by finding disjoint
lists on every cut they use. Here the same conclusion holds with a
positive overlap allowance b²(a − b)/(2s) on an unbalanced cut. -/
theorem strong_split_bound {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (hself : ∀ x y, x ≠ y → d x x ≠ d x y)
    (P : Finset ι) (hp : 2 ≤ P.card)
    (hcut : ∀ S ⊆ P, 3 ≤ S.card → ∃ A B, Disjoint A B ∧ A ∪ B = S ∧
      0 < B.card ∧ B.card ≤ A.card ∧
      2*S.card*(∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) + B.card^3 ≤
        A.card*B.card^2) :
    P.card^2 + 2*P.card ≤ 2 * (∑ i ∈ P, (P.image (d i)).card) := by
  by_contra! ht
  let F := P.powerset.filter fun S ↦ 2 ≤ S.card ∧
    2 * (∑ i ∈ S, (S.image (d i)).card) < S.card^2 + 2*S.card
  obtain ⟨S, hS, hmin⟩ := F.exists_min_image Finset.card
    ⟨P, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hp, ht⟩⟩
  obtain ⟨hs, htwo, hlow⟩ := mem_filter.mp hS
  have hsub := mem_powerset.mp hs
  have hthree : 3 ≤ S.card := by
    by_contra! hf
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    simp [hxy, hself x y hxy, Ne.symm (hself y x hxy.symm)] at hlow
  obtain ⟨A, B, hd, hu, hb, hba, hmix⟩ := hcut S hsub hthree
  have hc : S.card = A.card + B.card := by rw [← hu, card_union_of_disjoint hd]
  have ha : A.card^2 + 2*A.card ≤ 2 * (∑ i ∈ A, (A.image (d i)).card) := by
    by_contra! ha
    have hsA : A ⊆ S := by rw [← hu]; exact subset_union_left
    have hA : A ∈ F := mem_filter.mpr ⟨mem_powerset.mpr (hsA.trans hsub), by omega, ha⟩
    have hh := hmin A hA
    omega
  have hh := budget_arithmetic hc hb hba ha hlow.le (.inr hlow) (cut_budget d hq hd hu)
  linarith only [hh, Nat.mul_le_mul_left S.card hmix]

/-- Squares preserve integer residues modulo two. -/
theorem pair_parity (x y : ℤ) : (x^2 + y^2) % 2 = (x+y) % 2 := by
  have sq (z : ℤ) : z^2 % 2 = z % 2 := by
    rw [pow_two, Int.mul_emod]
    rcases (show z % 2 = 0 ∨ z % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
  rw [Int.add_emod, sq, sq, ← Int.add_emod]

/-- A nonconstant integer placement of any two points suffices, even
if it collapses other points. Only actual distance equalities need to be
preserved. Minimize one nonzero squared distance. When parity is
constant, translation and division by 1+i halve the minimum. -/
theorem parity_split {ι : Type} [DecidableEq ι] (S : Finset ι) (d : ι → ι → ℝ)
    {u v : ι} (hu : u ∈ S) (hv : v ∈ S) (X Y : ι → ℤ)
    (hne : 0 < (X u - X v)^2 + (Y u - Y v)^2)
    (htie : ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S, d i x = d i y →
      (X i - X x)^2 + (Y i - Y x)^2 = (X i - X y)^2 + (Y i - Y y)^2) :
    ∃ A B, Disjoint A B ∧ A ∪ B = S ∧ 0 < B.card ∧ B.card ≤ A.card ∧
      ∀ i ∈ S, Disjoint (A.image (d i)) (B.image (d i)) := by
  let D := fun (f g : ι → ℤ) (x y : ι) ↦ (f x - f y)^2 + (g x - g y)^2
  let P := fun k : ℕ ↦ 0 < k ∧ ∃ f g : ι → ℤ, D f g u v = k ∧
    ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S, d i x = d i y → D f g i x = D f g i y
  have hex : ∃ k, P k := by
    change 0 < D X Y u v at hne
    exact ⟨(D X Y u v).toNat, by omega, X, Y, by omega, htie⟩
  obtain ⟨hk, f, g, hfg, h⟩ := Nat.find_spec hex
  let bit := fun x ↦ (f x + g x) % 2
  have tied {i x y : ι} (hi : i ∈ S) (hx : x ∈ S) (hy : y ∈ S)
      (he : d i x = d i y) : bit x = bit y := by
    have hh := congrArg (fun z : ℤ ↦ z % 2) (h i hi x hx y hy he)
    change D f g i x % 2 = D f g i y % 2 at hh
    unfold D at hh
    rw [pair_parity, pair_parity] at hh
    unfold bit
    omega
  have diff : ∃ z ∈ S, bit z ≠ bit u := by
    by_contra! hall
    let F := fun i ↦ (f i + g i - (f u + g u)) / 2
    let G := fun i ↦ (f i - g i - (f u - g u)) / 2
    have halves {x y : ι} (hx : x ∈ S) (hy : y ∈ S) :
        2 * D F G x y = D f g x y := by
      have h1 := hall x hx
      have h2 := hall y hy
      unfold bit at h1 h2
      have hp : 2 * (F x - F y) = (f x - f y) + (g x - g y) := by unfold F; omega
      have hm : 2 * (G x - G y) = (f x - f y) - (g x - g y) := by unfold G; omega
      unfold D
      nlinarith only [congrArg (fun z : ℤ ↦ z^2) hp, congrArg (fun z : ℤ ↦ z^2) hm]
    have hhalf := halves hu hv
    have hp : P (D F G u v).toNat := by
      refine ⟨by omega, F, G, by omega, ?_⟩
      intro i hi x hx y hy he
      linarith only [halves hi hx, halves hi hy, h i hi x hx y hy he]
    have := Nat.find_min' hex hp
    omega
  let A := S.filter fun x ↦ bit x = bit u
  let B := S.filter fun x ↦ bit x ≠ bit u
  obtain ⟨z, hz, hzu⟩ := diff
  have hA : 0 < A.card := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, rfl⟩⟩
  have hB : 0 < B.card := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, hzu⟩⟩
  have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb ↦ (mem_filter.mp hb).2 (mem_filter.mp ha).2
  have hU : A ∪ B = S := filter_union_filter_not_eq _ _
  have hs (i : ι) (hi : i ∈ S) : Disjoint (A.image (d i)) (B.image (d i)) := by
    rw [disjoint_left]
    intro r hr hs
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
    obtain ⟨y, hy, he⟩ := mem_image.mp hs
    obtain ⟨hx, hxu⟩ := mem_filter.mp hx
    obtain ⟨hy, hyu⟩ := mem_filter.mp hy
    exact hyu ((tied hi hy hx he).trans hxu)
  rcases le_total B.card A.card with hl | hl
  · exact ⟨A, B, hd, hU, hB, hl, hs⟩
  · exact ⟨B, A, hd.symm, (union_comm _ _).trans hU, hA, hl, fun i hi ↦ (hs i hi).symm⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Arxiv.2607.27197.maxwell_conjecture.variants.polynomial_bound.R3.H1.lean#L509-L524 (via LTS Wiki)
lemma rational_common_multiple {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * q i = z := by
  classical
  let D := ∏ i, (q i).den
  have hD : 0 < D := Finset.prod_pos (fun i _ => (q i).den_pos)
  refine ⟨D, hD, ?_⟩
  intro i
  have hdvd : (q i).den ∣ D := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ i)
  obtain ⟨k, hk⟩ := hdvd
  refine ⟨(k : ℤ) * (q i).num, ?_⟩
  rw [hk]
  push_cast
  calc
    ((q i).den : ℚ) * k * q i = k * (q i * (q i).den) := by ring
    _ = k * (q i).num := by rw [Rat.mul_den_eq_num]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/proofs/Erdos654.erdos_654.parts.ii.R1.H1.lean#L9-L12 (via LTS Wiki)
lemma dist_sq_coord (q r : ℝ²) :
    dist q r ^ 2 = (q 0 - r 0) ^ 2 + (q 1 - r 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

/-- Clearing a single denominator preserves distinctness and every tie. -/
theorem integral_model {n : ℕ} (p : Fin n → ℝ²) (hp : Function.Injective p)
    (A : Finset (Fin n)) (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j) :
    ∃ X Y : Fin n → ℤ, (∀ x ∈ A, ∀ y ∈ A, x ≠ y → 0 < (X x - X y)^2 + (Y x - Y y)^2) ∧
      ∀ i ∈ A, ∀ x ∈ A, ∀ y ∈ A, dist (p i) (p x) = dist (p i) (p y) →
        (X i - X x)^2 + (Y i - Y x)^2 = (X i - X y)^2 + (Y i - Y y)^2 := by
  let q := fun (i : Fin n) (j : Fin 2) ↦ if hi : i ∈ A then (hr i hi j).choose else 0
  have hq {i : Fin n} (hi : i ∈ A) (j : Fin 2) : (q i j : ℝ) = p i j := by
    simp only [q, dif_pos hi]
    exact (hr i hi j).choose_spec
  obtain ⟨D, hD, hz⟩ := rational_common_multiple (fun z : Fin n × Fin 2 ↦ q z.1 z.2)
  choose Z hZ using hz
  have hcoord {i : Fin n} (hi : i ∈ A) (j : Fin 2) : (Z (i,j) : ℝ) = (D : ℝ) * p i j := by
    rw [← hq hi j]
    exact_mod_cast (hZ (i,j)).symm
  let X := fun i ↦ Z (i,0)
  let Y := fun i ↦ Z (i,1)
  have hsq {i j : Fin n} (hi : i ∈ A) (hj : j ∈ A) :
      (((X i - X j)^2 + (Y i - Y j)^2 : ℤ) : ℝ) = (D : ℝ)^2 * dist (p i) (p j)^2 := by
    unfold X Y
    push_cast
    rw [hcoord hi, hcoord hj, hcoord hi, hcoord hj, dist_sq_coord]
    ring
  refine ⟨X, Y, ?_, ?_⟩
  · intro x hx y hy hxy
    have hd : 0 < dist (p x) (p y) := dist_pos.mpr (hp.ne hxy)
    have hh : 0 < (((X x - X y)^2 + (Y x - Y y)^2 : ℤ) : ℝ) := by
      rw [hsq hx hy]
      positivity
    exact_mod_cast hh
  · intro i hi x hx y hy he
    apply Int.cast_injective (α := ℝ)
    rw [hsq hi hx, hsq hi hy, he]

/-- The full Wu–Peng sum bound holds with only a local integer model
for each subset, with at least two distinct images per model. -/
theorem model_sum_bound {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → ι → ℝ)
    (hq : ∀ x y, x ≠ y → (univ.filter (fun i ↦ d i x = d i y)).card ≤ 2)
    (hself : ∀ x y, x ≠ y → d x x ≠ d x y)
    (P : Finset ι) (hp : 2 ≤ P.card)
    (hmodel : ∀ S ⊆ P, 3 ≤ S.card → ∃ u ∈ S, ∃ v ∈ S, ∃ X Y : ι → ℤ,
      0 < (X u - X v)^2 + (Y u - Y v)^2 ∧
      ∀ i ∈ S, ∀ x ∈ S, ∀ y ∈ S, d i x = d i y →
        (X i - X x)^2 + (Y i - Y x)^2 = (X i - X y)^2 + (Y i - Y y)^2) :
    P.card^2 + 2*P.card ≤ 2 * (∑ i ∈ P, (P.image (d i)).card) := by
  apply strong_split_bound d hq hself P hp
  intro S hs hcard
  obtain ⟨u, hu, v, hv, X, Y, hn, he⟩ := hmodel S hs hcard
  obtain ⟨A, B, hd, hU, hb, hba, hsep⟩ := parity_split S d hu hv X Y hn he
  refine ⟨A, B, hd, hU, hb, hba, ?_⟩
  have hz : (∑ i ∈ S, (A.image (d i) ∩ B.image (d i)).card) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [disjoint_iff_inter_eq_empty.mp (hsep i hi), card_empty]
  rw [hz, mul_zero, zero_add, pow_succ, mul_comm]
  exact Nat.mul_le_mul_right _ hba

/-- The average bound for any set of rational vertices. Distances to self are
included on the right, hence the extra term twice the number of vertices. -/
theorem rational_sum_on {n : ℕ} (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (A : Finset (Fin n)) (ha : 2 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ q : ℚ, (q : ℝ) = p i j) :
    A.card^2 + 2*A.card ≤ 2 * (∑ i ∈ A, (A.image (fun j ↦ dist (p i) (p j))).card) := by
  let d := fun i j ↦ dist (p i) (p j)
  have hself (x y : Fin n) (hxy : x ≠ y) : d x x ≠ d x y := by
    unfold d
    rw [dist_self]
    exact (dist_pos.mpr (hp.ne hxy)).ne
  obtain ⟨X, Y, hn', ht⟩ := integral_model p hp A hr
  exact model_sum_bound d (bisector_bound p hp hc) hself A ha (by
      intro S hS hs
      obtain ⟨u, hu, v, hv, huv⟩ := one_lt_card.mp (show 1 < S.card by omega)
      exact ⟨u, hu, v, hv, X, Y, hn' u (hS hu) v (hS hv) huv,
        fun i hi x hx y hy ↦ ht i (hS hi) x (hS hx) y (hS hy)⟩)

theorem rational_sum {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (hr : ∀ i j, ∃ q : ℚ, (q : ℝ) = p i j) :
    n^2 + 2*n ≤ 2 * (∑ i, (univ.image (fun j ↦ dist (p i) (p j))).card) := by
  simpa only [card_univ, Fintype.card_fin] using rational_sum_on p hp hc univ
    (by simpa using hn) (fun i _ ↦ hr i)

/-- In odd order the rational bound is one more than the conjectured
bound for arbitrary real coordinates. -/
theorem rational_pin_ccw {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (hr : ∀ i j, ∃ q : ℚ, (q : ℝ) = p i j) :
    ∃ i, (n+1)/2 ≤ {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard := by
  by_contra! h
  have : NeZero n := ⟨by omega⟩
  have hlt (i : Fin n) (_ : i ∈ univ) :
      2 * (univ.image (fun j ↦ dist (p i) (p j))).card < n+2 := by
    have := diagonal_count p hp i
    have hi := h i
    omega
  have hs := sum_lt_sum_of_nonempty univ_nonempty hlt
  rw [← mul_sum, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hs
  linarith only [hs, rational_sum hn p hp hc hr]

theorem rational_pin {n : ℕ} (hn : 2 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsConvexPolygon p)
    (hr : ∀ i j, ∃ q : ℚ, (q : ℝ) = p i j) :
    ∃ i, (n+1)/2 ≤ {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard := by
  have : NeZero n := ⟨by omega⟩
  rcases hc with hc | hc
  · exact rational_pin_ccw hn p hp hc hr
  · obtain ⟨i, hi⟩ := rational_pin_ccw hn (fun j ↦ p (-j)) (hp.comp neg_injective) hc
      (fun j k ↦ hr (-j) k)
    refine ⟨-i, hi.trans ?_⟩
    apply Set.ncard_le_ncard
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨-j, neg_injective.ne hj, rfl⟩
    · exact (Set.finite_range (fun j ↦ dist (p (-i)) (p j))).subset
        (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)

/-- Three noncollinear rational centers with rational squared
distances determine a point with rational coordinates. -/
theorem solve_two_lines {u v : ℝ} {a b c d e f : ℚ}
    (hdet : (a : ℝ)*d - b*c ≠ 0)
    (h1 : 2*a*u + 2*b*v = e) (h2 : 2*c*u + 2*d*v = f) :
    (∃ x : ℚ, (x : ℝ) = u) ∧ ∃ y : ℚ, (y : ℝ) = v := by
  have hne : (2 : ℝ)*((a : ℝ)*d - b*c) ≠ 0 := mul_ne_zero two_ne_zero hdet
  constructor
  · refine ⟨(e*d - f*b) / (2*(a*d - b*c)), ?_⟩
    push_cast
    apply (div_eq_iff hne).mpr
    linear_combination -(d : ℝ) * h1 + (b : ℝ) * h2
  · refine ⟨(a*f - c*e) / (2*(a*d - b*c)), ?_⟩
    push_cast
    apply (div_eq_iff hne).mpr
    linear_combination (c : ℝ) * h1 - (a : ℝ) * h2

theorem rational_location {x y z t : ℝ²}
    (hdet : (x 0 - y 0) * (z 1 - y 1) - (x 1 - y 1) * (z 0 - y 0) ≠ 0)
    (hx : ∀ j, ∃ r : ℚ, (r : ℝ) = x j)
    (hy : ∀ j, ∃ r : ℚ, (r : ℝ) = y j)
    (hz : ∀ j, ∃ r : ℚ, (r : ℝ) = z j)
    (dx : ∃ r : ℚ, (r : ℝ) = dist x t ^ 2)
    (dy : ∃ r : ℚ, (r : ℝ) = dist y t ^ 2)
    (dz : ∃ r : ℚ, (r : ℝ) = dist z t ^ 2) :
    ∀ j, ∃ r : ℚ, (r : ℝ) = t j := by
  choose X hX using hx
  choose Y hY using hy
  choose Z hZ using hz
  obtain ⟨rx, hx'⟩ := dx
  obtain ⟨ry, hy'⟩ := dy
  obtain ⟨rz, hz'⟩ := dz
  rw [dist_sq_coord] at hx' hy' hz'
  have loc := solve_two_lines (u := t 0) (v := t 1)
    (a := X 0 - Y 0) (b := X 1 - Y 1) (c := Z 0 - Y 0) (d := Z 1 - Y 1)
    (e := X 0^2 + X 1^2 - rx - (Y 0^2 + Y 1^2 - ry))
    (f := Z 0^2 + Z 1^2 - rz - (Y 0^2 + Y 1^2 - ry))
    (by push_cast; simpa only [hX, hY, hZ] using hdet)
    (by push_cast; simp only [hX, hY, hx', hy']; ring)
    (by push_cast; simp only [hZ, hY, hz', hy']; ring)
  intro i
  fin_cases i
  · exact loc.1
  · exact loc.2

/-- Each point outside the rational plane has rational squared
distance to at most two rational vertices. -/
theorem outsider_quota {n : ℕ} {p : Fin n → ℝ²} (hc : IsCcwConvexPolygon p)
    (A : Finset (Fin n)) (hr : ∀ i ∈ A, ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
    {x : Fin n} (hx : ¬ ∀ j, ∃ r : ℚ, (r : ℝ) = p x j) :
    (A.filter (fun i ↦ ∃ r : ℚ, (r : ℝ) = dist (p i) (p x) ^ 2)).card ≤ 2 := by
  let T := A.filter (fun i ↦ ∃ r : ℚ, (r : ℝ) = dist (p i) (p x) ^ 2)
  have bad {i j k : Fin n} (hi : i ∈ T) (hj : j ∈ T) (hk : k ∈ T)
      (hij : i < j) (hjk : j < k) : False := by
    obtain ⟨hi, di⟩ := mem_filter.mp hi
    obtain ⟨hj, dj⟩ := mem_filter.mp hj
    obtain ⟨hk, dk⟩ := mem_filter.mp hk
    refine hx (rational_location ?_ (hr i hi) (hr j hj) (hr k hk) di dj dk)
    have ho := hc hij hjk
    rw [E982C.sign_oangle_eq] at ho
    intro h
    change SignType.sign ((p i 0 - p j 0) * (p k 1 - p j 1) -
      (p i 1 - p j 1) * (p k 0 - p j 0)) = 1 at ho
    rw [h, sign_zero] at ho
    exact zero_ne_one ho
  exact at_most_two T @bad

/-- At rational pins, all but at most two of the distances supplied
by each exterior target fall outside the list of rational squared radii. -/
theorem overlap_bound {n : ℕ} {p : Fin n → ℝ²} (hc : IsCcwConvexPolygon p)
    (A B : Finset (Fin n)) (hr : ∀ i ∈ A, ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
    (ho : ∀ i ∈ B, ¬ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j) :
    let d := fun i j ↦ dist (p i) (p j)
    (∑ i ∈ A, (A.image (d i) ∩ B.image (d i)).card) ≤ 2*B.card := by
  intro d
  let good := fun i x ↦ ∃ r : ℚ, (r : ℝ) = (d i x)^2
  have hrat (i x : Fin n) (hi : i ∈ A) (hx : x ∈ A) : good i x := by
    choose u hu using hr i hi
    choose v hv using hr x hx
    refine ⟨(u 0 - v 0)^2 + (u 1 - v 1)^2, ?_⟩
    unfold d
    push_cast
    rw [hu, hu, hv, hv, dist_sq_coord]
  calc
    _ ≤ ∑ i ∈ A, (B.filter (good i)).card := by
      apply sum_le_sum
      intro i hi
      refine le_trans (card_le_card (t := (B.filter (good i)).image (d i)) ?_) card_image_le
      intro r h
      obtain ⟨ha, hb⟩ := mem_inter.mp h
      obtain ⟨x, hx, hxr⟩ := mem_image.mp ha
      obtain ⟨y, hy, hyr⟩ := mem_image.mp hb
      refine mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, ?_⟩, hyr⟩
      unfold good
      rw [hyr, ← hxr]
      exact hrat i x hi hx
    _ = ∑ x ∈ B, (A.filter (fun i ↦ good i x)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _x ∈ B, 2 := sum_le_sum fun x hx ↦ outsider_quota hc A hr (ho x hx)
    _ = _ := by simp [mul_comm]

/-- The bound for an arbitrary rational part and an arbitrary remainder.
When every pin in the rational part sees at most n/2 distances including
the diagonal, its size a and the remainder size b obey a(b+2) ≤ 2b(b+1). -/
theorem rational_obstruction {n : ℕ} (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (A B : Finset (Fin n)) (hd : Disjoint A B) (hu : A ∪ B = univ) (ha : 2 ≤ A.card)
    (hr : ∀ i ∈ A, ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
    (ho : ∀ i ∈ B, ¬ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)
    (hpin : ∀ i ∈ A, 2*(univ.image (fun j ↦ dist (p i) (p j))).card ≤ n) :
    A.card * (B.card + 2) ≤ 2*B.card*(B.card+1) := by
  let d := fun i j ↦ dist (p i) (p j)
  have hn : n = A.card + B.card := by
    rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]
  have he : (∑ i ∈ A, (univ.image (d i)).card) +
      (∑ i ∈ A, (A.image (d i) ∩ B.image (d i)).card) =
      (∑ i ∈ A, (A.image (d i)).card) + ∑ i ∈ A, (B.image (d i)).card := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← hu, image_union, card_union_add_card_inter]
  have ht : 2*(∑ i ∈ A, (univ.image (d i)).card) ≤ A.card * n := by
    simpa only [sum_const, smul_eq_mul, ← mul_sum] using sum_le_sum hpin
  have h1 := rational_sum_on p hp hc A ha hr
  have h2 := basic_count d (bisector_bound p hp hc) A B
  have h3 := overlap_bound hc A B hr ho
  have h4 := congrArg (A.card * ·) hn
  change (∑ i ∈ A, (A.image (d i) ∩ B.image (d i)).card) ≤ 2*B.card at h3
  change A.card^2 + 2*A.card ≤ 2 * (∑ i ∈ A, (A.image (d i)).card) at h1
  linarith only [he, ht, h1, h2, h3, h4]

/-- At least two thirds rational vertices suffice for the conjectured
bound. In fact the successful pin can be taken rational. -/
theorem two_thirds_ccw {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsCcwConvexPolygon p)
    (hfrac : 2*n ≤ 3*(univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card) :
    ∃ i, (∀ j, ∃ r : ℚ, (r : ℝ) = p i j) ∧
      n/2 ≤ {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard := by
  let R := fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j
  let A := univ.filter R
  let B := univ \ A
  have hd : Disjoint A B := sdiff_disjoint.symm
  have hu : A ∪ B = univ := union_sdiff_of_subset (subset_univ A)
  have hn' : n = A.card + B.card := by
    rw [← card_union_of_disjoint hd, hu, card_univ, Fintype.card_fin]
  change 2*n ≤ 3*A.card at hfrac
  have ha : 2 ≤ A.card := by omega
  have hb : 2*B.card ≤ A.card := by omega
  have hr : ∀ i ∈ A, R i := fun _ hi ↦ (mem_filter.mp hi).2
  have ho : ∀ i ∈ B, ¬R i := fun i hi h ↦
    (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, h⟩)
  by_contra! h
  have hpin (i : Fin n) (hi : i ∈ A) :
      2 * (univ.image (fun j ↦ dist (p i) (p j))).card ≤ n := by
    have hh := h i (hr i hi)
    have hl := diagonal_count p hp i
    omega
  have hbad := rational_obstruction p hp hc A B hd hu ha hr ho hpin
  nlinarith only [hbad, hb, ha, Nat.mul_le_mul_right B.card hb]

/-- The orientation-free version of the two-thirds theorem. -/
theorem two_thirds {n : ℕ} (hn : 3 ≤ n) (p : Fin n → ℝ²)
    (hp : Function.Injective p) (hc : IsConvexPolygon p)
    (hfrac : 2*n ≤ 3*(univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j)).card) :
    ∃ i, (∀ j, ∃ r : ℚ, (r : ℝ) = p i j) ∧
      n/2 ≤ {r : ℝ | ∃ j : Fin n, j ≠ i ∧ r = dist (p i) (p j)}.ncard := by
  have : NeZero n := ⟨by omega⟩
  rcases hc with hc | hc
  · exact two_thirds_ccw hn p hp hc hfrac
  · let R := fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = p i j
    have he : (univ.filter (fun i ↦ R (-i))).card = (univ.filter R).card := by
      rw [card_filter, card_filter]
      exact Equiv.sum_comp (Equiv.neg (Fin n)) (fun i ↦ if R i then 1 else 0)
    have hf : 2*n ≤ 3*(univ.filter (fun i ↦ R (-i))).card := by rw [he]; exact hfrac
    obtain ⟨i, hi, ht⟩ := two_thirds_ccw hn (fun j ↦ p (-j)) (hp.comp neg_injective) hc hf
    refine ⟨-i, hi, ht.trans ?_⟩
    apply Set.ncard_le_ncard
    · rintro _ ⟨j, hj, rfl⟩
      exact ⟨-j, neg_injective.ne hj, rfl⟩
    · exact (Set.finite_range (fun j ↦ dist (p (-i)) (p j))).subset
        (by rintro _ ⟨j, _, rfl⟩; exact ⟨j, rfl⟩)

/-- If q preserves all the equalities seen at the pins of p, then
the number of distances at each pin can only decrease. -/
theorem tie_count {ι : Type} (S : Finset ι) (f g : ι → ℝ)
    (h : ∀ x y, f x = f y → g x = g y) : (S.image g).card ≤ (S.image f).card := by
  let F := fun r ↦ if e : ∃ i, f i = r then g e.choose else 0
  refine le_trans (card_le_card (t := (S.image f).image F) ?_) card_image_le
  intro r hr
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hr
  refine mem_image.mpr ⟨f x, mem_image_of_mem _ hx, ?_⟩
  have he : ∃ i, f i = f x := ⟨x, rfl⟩
  simp only [F, dif_pos he]
  exact h _ _ he.choose_spec

/-- Every realization preserving the ties in a counterexample must
also avoid a rational vertex set of density two thirds. This applies
in particular after every orientation-preserving similarity. -/
theorem few_rational {n : ℕ} (hn : 3 ≤ n) (p q : Fin n → ℝ²)
    (hq : Function.Injective q) (hc : IsCcwConvexPolygon q)
    (he : ∀ i x y, dist (p i) (p x) = dist (p i) (p y) →
      dist (q i) (q x) = dist (q i) (q y))
    (hpin : ∀ i, 2 * (univ.image (fun j ↦ dist (p i) (p j))).card ≤ n) :
    3 * (univ.filter (fun i ↦ ∀ j, ∃ r : ℚ, (r : ℝ) = q i j)).card < 2*n := by
  by_contra! hf
  obtain ⟨i, _, ht⟩ := two_thirds_ccw hn q hq hc hf
  have h1 := diagonal_count q hq i
  have h2 := tie_count univ (fun j ↦ dist (p i) (p j)) (fun j ↦ dist (q i) (q j)) (he i)
  have h3 := hpin i
  omega

theorem main : H1 → H2 → OMA.R_Erdos982_erdos_982_R1_H2_R1.H2 := by
  intro h1 h2 m hm hz p hp hc ho htrip
  by_contra! he
  have he' := Bool.eq_true_of_not_eq_false he
  let d := fun i j ↦ dist (p i) (p j)
  have hpin (i : Fin (2*m)) : (univ.image (d i)).card ≤ m := by
    have hk := OMA.R_Erdos982_erdos_982_R1_H2_R1.hK_of_genA he' i
    apply (diagonal_count p hp i).le.trans
    omega
  have hs : 2 * (∑ i, (univ.image (d i)).card) ≤ (univ : Finset (Fin (2*m))).card^2 := by
    have h := sum_le_sum (s := univ) fun i _ ↦ hpin i
    simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at h ⊢
    linarith
  have hq := h1 p hp hc
  obtain ⟨S, _, hi, hv, hh⟩ := mixed_core d hq univ univ_nonempty hs
  have allcuts := fun (A B : Finset (Fin (2*m))) (hd : Disjoint A B) (hu : A ∪ B = univ) ↦
    balanced_cut d hq hd hu hs
  simp only [card_univ, Fintype.card_fin] at allcuts
  have hf : ∀ i, 2 * (univ.image (d i)).card ≤ 2*m :=
    fun i ↦ Nat.mul_le_mul_left _ (hpin i)
  obtain ⟨i, hi⟩ := h2 m hm p hp hc ho htrip allcuts ⟨S, hi, hv, hh⟩
    (fun q hq hcc heq ↦ few_rational (by omega) p q hq hcc heq hf)
  exact (hpin i).not_gt hi

end OMA.R_Erdos982_erdos_982_R1_H2_R1_H2_R1
