import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Sylvester rank defects of three colored point sets

At a point `p`, take the product over a color class of the linear forms
`(q₀ - p₀) X - (q₁ - p₁)`. Every line through `p` meeting the other two
colors gives a common projective root of their two products. A vertical line
kills the top coefficient of each product in its nominal degree. Double
counting retains the full quadratic incidence bound in each color.

`H1` is the projective evaluation bound for a Sylvester matrix. `H2` asks
for bounded-degree curve capture from three families of explicit matrices,
with both the pointwise and total rank defect available for each color.
Three anchor-generated points on each line force both opposite colors to
be generated when the center is outside the generated set. At a generated
center, one of the two opposite colors must be generated on each line.

The affine-span uniqueness lemma is from @DPS0340's
anchor reduction. The direction products specialize the classical Rédei
polynomial, as in Daniele Dona, *Number of Directions Determined by a Set in Fq²
and Growth in Aff(Fq)*, §2. For the Sylvester multiplication map see Doug
Ierardi and Dexter Kozen, *Parallel Resultant Computation*, §20.2.1.
-/

-- Credit: @UlteriorAI

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical BigOperators

private lemma delta_ne {p q : ℝ²} (hne : p ≠ q) : q 0 - p 0 ≠ 0 ∨ q 1 - p 1 ≠ 0 := by
  by_contra! h
  exact hne (OMA.R_Erdos101_erdos_101_R1.coordinates_eq
    (sub_eq_zero.mp h.1).symm (sub_eq_zero.mp h.2).symm)

/-- Evaluations at common projective roots annihilate the Sylvester columns.
The size condition makes those evaluations independent on forms of degree `m+n-1`. -/
def H1 : Prop :=
  ∀ (m n : ℕ) (f g : Polynomial ℝ) (S : Finset (Option ℝ)),
    f.natDegree ≤ m → g.natDegree ≤ n → S.card ≤ m + n →
    (∀ t : ℝ, some t ∈ S → f.eval t = 0 ∧ g.eval t = 0) →
    (none ∈ S → f.coeff m = 0 ∧ g.coeff n = 0) →
    S.card ≤ m + n - (f.sylvester g m n).rank

/-- Inverse problem for the rank defects of the three cyclic pairs of direction products. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ ρ : ℝ, 0 < ρ → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W B G U V Z : Finset ℝ², N ≤ W.card → NonCollinearFor 5 (W : Set ℝ²) →
    B ⊆ W → (B.card : ℝ)^2 ≤ (C : ℝ) * W.card → G ⊆ W \ B →
    (∀ p ∈ G, ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
      line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    U ⊆ W \ B → V ⊆ W \ B → Z ⊆ W \ B → Disjoint U V → Disjoint U Z → Disjoint V Z →
    let D (p : ℝ²) (T : Finset ℝ²) : Polynomial ℝ :=
      ∏ q ∈ T, (Polynomial.C (q 0 - p 0) * Polynomial.X - Polynomial.C (q 1 - p 1))
    let k (Y T : Finset ℝ²) (p : ℝ²) :=
      Y.card + T.card - ((D p Y).sylvester (D p T) Y.card T.card).rank
    let bound (Y T : Finset ℝ²) (p : ℝ²) := min (k Y T p)
      (if p ∈ G then k (Y ∩ G) T p + k Y (T ∩ G) p else k (Y ∩ G) (T ∩ G) p)
    let rich (X Y T : Finset ℝ²) : Prop :=
      (∀ p ∈ X, ρ * W.card ≤ (bound Y T p : ℝ)) ∧
      ρ * (W.card : ℝ) ^ 2 ≤ ((∑ p ∈ X, bound Y T p : ℕ) : ℝ)
    rich U V Z → rich V Z U → rich Z U V →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * W.card ≤ (W.filter (fun p => eval (fun i => p i) F = 0)).card

/-- The projective slope labels the spanned line through its center. -/
lemma same_direction_iff_mem_line {p q r : ℝ²} (hpq : p ≠ q) (hpr : p ≠ r) :
    let dir (x : ℝ²) : Option ℝ := if x 0 - p 0 = 0 then none else some ((x 1 - p 1) / (x 0 - p 0))
    dir q = dir r ↔ r ∈ line[ℝ, p, q] := by
  have param : r ∈ line[ℝ, p, q] ↔ ∃ t : ℝ, ∀ i, r i - p i = t * (q i - p i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      linear_combination -(ht i)
  rw [param]
  dsimp only
  by_cases hq : q 0 - p 0 = 0
  · have hy := (delta_ne hpq).resolve_left (not_not.mpr hq)
    by_cases hr : r 0 - p 0 = 0
    · simp only [if_pos hq, if_pos hr, true_iff]
      refine ⟨(r 1 - p 1) / (q 1 - p 1), ?_⟩
      intro i
      fin_cases i
      · change r 0 - p 0 = _ * (q 0 - p 0)
        rwa [hq, mul_zero]
      · exact (div_mul_cancel₀ _ hy).symm
    · simp only [if_pos hq, if_neg hr, reduceCtorEq, false_iff]
      rintro ⟨t, ht⟩
      exact hr (by simpa [hq] using ht 0)
  · by_cases hr : r 0 - p 0 = 0
    · have hy := (delta_ne hpr).resolve_left (not_not.mpr hr)
      simp only [if_neg hq, if_pos hr, reduceCtorEq, false_iff]
      rintro ⟨t, ht⟩
      have ht0 : t = 0 := (mul_eq_zero.mp ((ht 0).symm.trans hr)).resolve_right hq
      exact hy (by simpa [ht0] using ht 1)
    · simp only [if_neg hq, if_neg hr, Option.some.injEq, div_eq_div_iff hq hr]
      constructor
      · intro h
        refine ⟨(r 0 - p 0) / (q 0 - p 0), ?_⟩
        intro i
        fin_cases i
        · exact (div_mul_cancel₀ _ hq).symm
        · dsimp
          field_simp [hq]
          linarith only [h]
      · rintro ⟨t, ht⟩
        rw [ht 0, ht 1]
        ring

/-- Distinct members of a pencil give distinct directions common to both colors. -/
lemma pencil_directions (p : ℝ²) (Y Z : Finset ℝ²) (hpY : p ∉ Y) (hpZ : p ∉ Z)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (span : ∀ L ∈ A, ∃ a b : ℝ², L = line[ℝ, a, b])
    (meet : ∀ L ∈ A, (Y.filter (fun q => q ∈ L)).Nonempty ∧ (Z.filter (fun q => q ∈ L)).Nonempty) :
    let dir (x : ℝ²) : Option ℝ := if x 0 - p 0 = 0 then none else some ((x 1 - p 1) / (x 0 - p 0))
    (A.filter (fun L => p ∈ L)).card ≤ (Y.image dir ∩ Z.image dir).card := by
  intro dir
  let pencil := A.filter (fun L => p ∈ L)
  have witness (L : {L // L ∈ pencil}) : ∃ q ∈ Y, q ∈ L.val :=
    Finset.filter_nonempty_iff.mp (meet L.val (Finset.mem_filter.mp L.property).1).1
  let q (L : {L // L ∈ pencil}) := (witness L).choose
  have hq (L : {L // L ∈ pencil}) : q L ∈ Y ∧ q L ∈ L.val := (witness L).choose_spec
  have hp (L : {L // L ∈ pencil}) : p ∈ L.val := (Finset.mem_filter.mp L.property).2
  have hline (L : {L // L ∈ pencil}) : line[ℝ, p, q L] = L.val :=
    OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.line_eq_of_span
      (span L.val (Finset.mem_filter.mp L.property).1) (hp L) (hq L).2 (fun e => hpY (e ▸ (hq L).1))
  let code (L : {L // L ∈ pencil}) := dir (q L)
  have hmem (L : {L // L ∈ pencil}) : code L ∈ Y.image dir ∩ Z.image dir := by
    obtain ⟨r, hrZ, hrL⟩ := Finset.filter_nonempty_iff.mp (meet L.val (Finset.mem_filter.mp L.property).1).2
    have e : dir (q L) = dir r := (same_direction_iff_mem_line (p := p) (q := q L) (r := r)
      (fun e => hpY (e ▸ (hq L).1)) (fun e => hpZ (e ▸ hrZ))).mpr ((hline L).symm ▸ hrL)
    exact Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem dir (hq L).1,
      Finset.mem_image.mpr ⟨r, hrZ, e.symm⟩⟩
  have hinj : Function.Injective code := by
    intro L M e
    have hm : q M ∈ line[ℝ, p, q L] := (same_direction_iff_mem_line (p := p) (q := q L) (r := q M)
      (fun e => hpY (e ▸ (hq L).1)) (fun e => hpY (e ▸ (hq M).1))).mp e
    rw [hline L] at hm
    apply Subtype.ext
    exact (OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3.line_eq_of_span
      (span L.val (Finset.mem_filter.mp L.property).1) (hp L) hm
      (fun e => hpY (e ▸ (hq M).1))).symm.trans (hline M)
  simpa using Finset.card_le_card_of_injOn (s := pencil.attach) code
    (fun L _ => hmem L) hinj.injOn

/-- Ordinary slopes give roots, and the vertical direction kills the nominal top coefficient. -/
lemma direction_product {ι : Type*} (T : Finset ι) (u v : ι → ℝ) :
    let dir (i : ι) : Option ℝ := if u i = 0 then none else some (v i / u i)
    let f : Polynomial ℝ := ∏ i ∈ T, (Polynomial.C (u i) * Polynomial.X - Polynomial.C (v i))
    f.natDegree ≤ T.card ∧ (∀ t : ℝ, some t ∈ T.image dir → f.eval t = 0) ∧
      (none ∈ T.image dir → f.coeff T.card = 0) := by
  intro dir f
  let factor (i : ι) : Polynomial ℝ := Polynomial.C (u i) * Polynomial.X - Polynomial.C (v i)
  have deg (i : ι) : (factor i).natDegree ≤ 1 := by
    dsimp only [factor]
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le
    · simp
  refine ⟨(Polynomial.natDegree_prod_le T factor).trans ?_, ?_, ?_⟩
  · simpa using Finset.sum_le_sum (s := T) (fun i _ => deg i)
  · intro t ht
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ht
    by_cases hz : u i = 0
    · simp [dir, hz] at he
    · have et : v i / u i = t := by simpa [dir, hz] using he
      rw [show f = ∏ j ∈ T, factor j from rfl, Polynomial.eval_prod]
      apply Finset.prod_eq_zero hi
      simp only [factor, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rw [← et, mul_comm, div_mul_cancel₀ _ hz, sub_self]
  · intro ht
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp ht
    have hz : u i = 0 := by by_contra h; simp [dir, h] at he
    have hc := Polynomial.coeff_prod_of_natDegree_le T factor 1 (fun j _ => deg j)
    rw [Nat.mul_one] at hc
    change (∏ j ∈ T, factor j).coeff T.card = 0
    rw [hc]
    apply Finset.prod_eq_zero hi
    simp [factor, hz]

private lemma pencil_rank_bound (rankBound : H1) (p : ℝ²) (Y Z : Finset ℝ²) (hpY : p ∉ Y) (hpZ : p ∉ Z)
    (A : Finset (AffineSubspace ℝ ℝ²))
    (span : ∀ L ∈ A, ∃ a b : ℝ², L = line[ℝ, a, b])
    (meet : ∀ L ∈ A, (Y.filter (fun q => q ∈ L)).Nonempty ∧ (Z.filter (fun q => q ∈ L)).Nonempty) :
    let D (T : Finset ℝ²) : Polynomial ℝ :=
      ∏ q ∈ T, (Polynomial.C (q 0 - p 0) * Polynomial.X - Polynomial.C (q 1 - p 1))
    (A.filter (fun L => p ∈ L)).card ≤ Y.card + Z.card - ((D Y).sylvester (D Z) Y.card Z.card).rank := by
  intro D
  let u (q : ℝ²) := q 0 - p 0
  let v (q : ℝ²) := q 1 - p 1
  let dir (q : ℝ²) : Option ℝ := if u q = 0 then none else some (v q / u q)
  let S := Y.image dir ∩ Z.image dir
  have hY := direction_product Y u v
  have hZ := direction_product Z u v
  have hcard : S.card ≤ Y.card := (Finset.card_le_card Finset.inter_subset_left).trans Finset.card_image_le
  exact (pencil_directions p Y Z hpY hpZ A span meet).trans (rankBound Y.card Z.card (D Y) (D Z) S
    hY.1 hZ.1 (by omega) (fun t ht => ⟨hY.2.1 t (Finset.mem_inter.mp ht).1,
      hZ.2.1 t (Finset.mem_inter.mp ht).2⟩) (fun ht => ⟨hY.2.2 (Finset.mem_inter.mp ht).1,
      hZ.2.2 (Finset.mem_inter.mp ht).2⟩))

/-- Three generated points on a line leave room for at most one other point of `W`. -/
private lemma outside_unique {W G : Finset ℝ²} (hGW : G ⊆ W) (cap : NonCollinearFor 5 (W : Set ℝ²))
    {L : AffineSubspace ℝ ℝ²} {a b c : ℝ²} (ha : a ∈ G) (hb : b ∈ G) (hc : c ∈ G)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hL : L = line[ℝ, a, b]) (hcL : c ∈ L)
    {x y : ℝ²} (hx : x ∈ W) (hxL : x ∈ L) (hxG : x ∉ G)
    (hy : y ∈ W) (hyL : y ∈ L) (hyG : y ∉ G) : x = y := by
  by_contra hxy
  let K : Finset ℝ² := {x, y, c, a, b}
  have sep {u v : ℝ²} (hu : u ∉ G) (hv : v ∈ G) : u ≠ v := fun e => hu (e ▸ hv)
  have hcard : K.card = 5 := by
    simp [K, hxy, sep hxG ha, sep hxG hb, sep hxG hc, sep hyG ha, sep hyG hb,
      sep hyG hc, hac.symm, hbc.symm, hab]
  apply cap (K : Set ℝ²) _ K.finite_toSet (by simpa using hcard)
  · simpa [K] using collinear_insert_insert_insert_of_mem_affineSpan_pair
      (hL ▸ hxL) (hL ▸ hyL) (hL ▸ hcL)
  · intro z hz
    change z ∈ K at hz
    simp only [K, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [hx, hy, hGW hc, hGW ha, hGW hb]

/-- Restrict both colors away from the generated centers. At a generated center,
cover the pencil by the two choices of a generated opposite color. -/
private lemma restricted_pencil (rankBound : H1) {W G Y Z : Finset ℝ²} (p : ℝ²)
    (hp : p ∈ W) (hpY : p ∉ Y) (hpZ : p ∉ Z) (hYW : Y ⊆ W) (hZW : Z ⊆ W) (hd : Disjoint Y Z)
    (A : Finset (AffineSubspace ℝ ℝ²)) (span : ∀ L ∈ A, ∃ a b : ℝ², L = line[ℝ, a, b])
    (meet : ∀ L ∈ A, (Y.filter (fun q => q ∈ L)).Nonempty ∧ (Z.filter (fun q => q ∈ L)).Nonempty)
    (one : ∀ L ∈ A, ∀ x ∈ W, x ∈ L → x ∉ G → ∀ y ∈ W, y ∈ L → y ∉ G → x = y) :
    let D (T : Finset ℝ²) : Polynomial ℝ :=
      ∏ q ∈ T, (Polynomial.C (q 0 - p 0) * Polynomial.X - Polynomial.C (q 1 - p 1))
    let k (S T : Finset ℝ²) := S.card + T.card - ((D S).sylvester (D T) S.card T.card).rank
    (A.filter (fun L => p ∈ L)).card ≤
      if p ∈ G then k (Y ∩ G) Z + k Y (Z ∩ G) else k (Y ∩ G) (Z ∩ G) := by
  intro D k
  let P := A.filter (fun L => p ∈ L)
  let hits (T : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) := (T.filter (fun q => q ∈ L)).Nonempty
  have estimate (S T : Finset ℝ²) (hs : S ⊆ Y) (ht : T ⊆ Z)
      (A' : Finset (AffineSubspace ℝ ℝ²)) (hA' : A' ⊆ P)
      (h : ∀ L ∈ A', hits S L ∧ hits T L) : A'.card ≤ k S T := by
    have eq : A'.filter (fun L => p ∈ L) = A' :=
      Finset.filter_true_of_mem (fun L hL => (Finset.mem_filter.mp (hA' hL)).2)
    simpa only [eq] using pencil_rank_bound rankBound p S T (fun e => hpY (hs e)) (fun e => hpZ (ht e))
      A' (fun L hL => span L (Finset.mem_filter.mp (hA' hL)).1) h
  have hitG {T : Finset ℝ²} {q : ℝ²} {L : AffineSubspace ℝ ℝ²} (hq : q ∈ T) (hg : q ∈ G)
      (hl : q ∈ L) : hits (T ∩ G) L := Finset.filter_nonempty_iff.mpr ⟨q, Finset.mem_inter.mpr ⟨hq, hg⟩, hl⟩
  split_ifs with hpg
  · let P₁ := P.filter (hits (Y ∩ G))
    let P₂ := P.filter (hits (Z ∩ G))
    have cover : P ⊆ P₁ ∪ P₂ := by
      intro L hL
      have hA := (Finset.mem_filter.mp hL).1
      obtain ⟨y, hy, hyL⟩ := Finset.filter_nonempty_iff.mp (meet L hA).1
      obtain ⟨z, hz, hzL⟩ := Finset.filter_nonempty_iff.mp (meet L hA).2
      by_cases hyG : y ∈ G
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hL, hitG hy hyG hyL⟩)
      · have hzG : z ∈ G := by
          by_contra hzG
          exact Finset.disjoint_left.mp hd hy ((one L hA y (hYW hy) hyL hyG z (hZW hz) hzL hzG) ▸ hz)
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hL, hitG hz hzG hzL⟩)
    have first := estimate (Y ∩ G) Z Finset.inter_subset_left (by rfl) P₁ (Finset.filter_subset ..)
      (fun L hL => ⟨(Finset.mem_filter.mp hL).2, (meet L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).2⟩)
    have second := estimate Y (Z ∩ G) (by rfl) Finset.inter_subset_left P₂ (Finset.filter_subset ..)
      (fun L hL => ⟨(meet L (Finset.mem_filter.mp (Finset.mem_filter.mp hL).1).1).1, (Finset.mem_filter.mp hL).2⟩)
    exact (Finset.card_le_card cover).trans ((Finset.card_union_le ..).trans (Nat.add_le_add first second))
  · apply estimate _ _ Finset.inter_subset_left Finset.inter_subset_left P (by rfl)
    intro L hL
    obtain ⟨hA, hpL⟩ := Finset.mem_filter.mp hL
    obtain ⟨y, hy, hyL⟩ := Finset.filter_nonempty_iff.mp (meet L hA).1
    obtain ⟨z, hz, hzL⟩ := Finset.filter_nonempty_iff.mp (meet L hA).2
    have gen {T : Finset ℝ²} (hT : T ⊆ W) (hpT : p ∉ T) {q : ℝ²} (hq : q ∈ T) (hqL : q ∈ L) : q ∈ G := by
      by_contra hqG
      exact hpT ((one L hA p hp hpL hpg q (hT hq) hqL hqG) ▸ hq)
    exact ⟨hitG hy (gen hYW hpY hy hyL) hyL, hitG hz (gen hZW hpZ hz hzL) hzL⟩

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2.H2 := by
  intro rankBound inverse C ρ hρ
  obtain ⟨d, c, hc, N, capture⟩ := inverse C ρ hρ
  refine ⟨d, c, hc, N, ?_⟩
  intro W B U V Z hN hcap _ hB hBC hU hV hZ hdUV hdUZ hdVZ A hsize hmeet hdeg hanchors
  let generated (p : ℝ²) := ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
    line[ℝ, a, b] ≠ line[ℝ, c, d] ∧ p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]
  let G := (W \ B).filter generated
  have hG : G ⊆ W \ B := Finset.filter_subset ..
  have one (L) (hL : L ∈ A) : ∀ x ∈ W, x ∈ L → x ∉ G → ∀ y ∈ W, y ∈ L → y ∉ G → x = y := by
    obtain ⟨_, p, hp, q, hq, r, hr, hpq, hpr, hqr, he, hrL, a₁, b₁, c₁, d₁, a₂, b₂, c₂, d₂,
      a₃, b₃, c₃, d₃, anchors, _, hn₁, hpa, hpc, hn₂, hqa, hqc, hn₃, hra, hrc⟩ := hanchors L hL
    have gp : p ∈ G := Finset.mem_filter.mpr ⟨hp, a₁, anchors (by simp), b₁, anchors (by simp),
      c₁, anchors (by simp), d₁, anchors (by simp), hn₁, hpa, hpc⟩
    have gq : q ∈ G := Finset.mem_filter.mpr ⟨hq, a₂, anchors (by simp), b₂, anchors (by simp),
      c₂, anchors (by simp), d₂, anchors (by simp), hn₂, hqa, hqc⟩
    have gr : r ∈ G := Finset.mem_filter.mpr ⟨hr, a₃, anchors (by simp), b₃, anchors (by simp),
      c₃, anchors (by simp), d₃, anchors (by simp), hn₃, hra, hrc⟩
    intro x hx hxL hxG y hy hyL hyG
    exact outside_unique (hG.trans Finset.sdiff_subset) hcap gp gq gr hpq hpr hqr he hrL hx hxL hxG hy hyL hyG
  have span (L) (hL : L ∈ A) : ∃ a b : ℝ², L = line[ℝ, a, b] := by
    obtain ⟨_, a, _, b, _, _, _, _, _, _, hab, _⟩ := hanchors L hL
    exact ⟨a, b, hab⟩
  let D (p : ℝ²) (T : Finset ℝ²) : Polynomial ℝ :=
    ∏ q ∈ T, (Polynomial.C (q 0 - p 0) * Polynomial.X - Polynomial.C (q 1 - p 1))
  let k (Y T : Finset ℝ²) (p : ℝ²) := Y.card + T.card - ((D p Y).sylvester (D p T) Y.card T.card).rank
  let bound (Y T : Finset ℝ²) (p : ℝ²) := min (k Y T p)
    (if p ∈ G then k (Y ∩ G) T p + k Y (T ∩ G) p else k (Y ∩ G) (T ∩ G) p)
  have wall : U ∪ V ∪ Z ⊆ W :=
    (Finset.union_subset (Finset.union_subset hU hV) hZ).trans Finset.sdiff_subset
  have bounds (X Y T : Finset ℝ²) (dXY : Disjoint X Y) (dXT : Disjoint X T) (dYT : Disjoint Y T)
      (yW : Y ⊆ W \ B) (tW : T ⊆ W \ B)
      (hX : X ⊆ U ∪ V ∪ Z)
      (hits : ∀ L ∈ A, (X.filter (fun p => p ∈ L)).Nonempty ∧ (Y.filter (fun p => p ∈ L)).Nonempty ∧
        (T.filter (fun p => p ∈ L)).Nonempty) :
      (∀ p ∈ X, ρ * W.card ≤ (bound Y T p : ℝ)) ∧ ρ * (W.card : ℝ)^2 ≤ ((∑ p ∈ X, bound Y T p : ℕ) : ℝ) := by
    have mono (p) (hp : p ∈ X) : (A.filter (fun L => p ∈ L)).card ≤ bound Y T p := by
      apply le_min
      · exact pencil_rank_bound rankBound p Y T (Finset.disjoint_left.mp dXY hp) (Finset.disjoint_left.mp dXT hp)
          A span (fun L hL => (hits L hL).2)
      · exact restricted_pencil rankBound p (wall (hX hp)) (Finset.disjoint_left.mp dXY hp)
          (Finset.disjoint_left.mp dXT hp) (yW.trans Finset.sdiff_subset) (tW.trans Finset.sdiff_subset)
          dYT A span (fun L hL => (hits L hL).2) one
    refine ⟨fun p hp => (hdeg p (hX hp)).trans (by exact_mod_cast mono p hp), hsize.trans ?_⟩
    have count : A.card ≤ ∑ p ∈ X, bound Y T p := calc
      A.card = ∑ L ∈ A, 1 := by simp
      _ ≤ ∑ L ∈ A, (X.filter (fun p => p ∈ L)).card :=
        Finset.sum_le_sum (fun L hL => Finset.card_pos.mpr (hits L hL).1)
      _ = ∑ p ∈ X, (A.filter (fun L => p ∈ L)).card :=
        Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := A) (t := X) (fun L p => p ∈ L)
      _ ≤ _ := Finset.sum_le_sum mono
    exact_mod_cast count
  apply capture W B G U V Z hN hcap hB hBC hG (fun _ hp => (Finset.mem_filter.mp hp).2)
    hU hV hZ hdUV hdUZ hdVZ
  · exact bounds U V Z hdUV hdUZ hdVZ hV hZ (Finset.subset_union_left.trans Finset.subset_union_left) hmeet
  · exact bounds V Z U hdVZ hdUV.symm hdUZ.symm hZ hU (Finset.subset_union_right.trans Finset.subset_union_left)
      (fun L hL => ⟨(hmeet L hL).2.1, (hmeet L hL).2.2, (hmeet L hL).1⟩)
  · exact bounds Z U V hdUZ.symm hdVZ.symm hdUV hU hV Finset.subset_union_right
      (fun L hL => ⟨(hmeet L hL).2.2, (hmeet L hL).1, (hmeet L hL).2.1⟩)

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R3_H2_R2_H3_R2_H2_R1
