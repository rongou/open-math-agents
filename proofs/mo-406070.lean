import OMAStatements.S_mo_406070
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-
Crux in each universe u. CenteredPlaneCover means every point has a common open
neighborhood with a point of a plane curve of one of the two forms
x(2(y² - 1) - sx) = t or x² = (1 - y²)² - sy⁴, for some s,t in K.
The maps of the two neighborhoods to Spec K agree. At every K-point of
each such plane curve there are centered coordinates U,V with an explicit
equation aU + bV + cU² + dUV + eV² + lUV² + mV³ + nV⁴ = 0, where
a ≠ 0 or b ≠ 0 or d² - 4ce ≠ 0. This last condition has been checked below
for every geometric fiber, including st = 1.

    ∀ (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
      (X : Scheme.{u}) (p : X ⟶ Spec (CommRingCat.of K)), IsProper p → CenteredPlaneCover p →
      AlgebraicGeometry.IsReduced X ∧
        (∀ Z ∈ irreducibleComponents X, topologicalKrullDim (↥Z) = 1) ∧
        ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) ∨ IsOrdinaryDoublePoint p x

The counterexample uses the opposite small resolutions at the two
nodes of the family x₀² = (z² - 1)² - st, compactified as a double
cover of the projective z-line over ℚ[s,t].
Write u₀ = z² - 1 + x₀ and v₀ = z² - 1 - x₀. The two centers
have ideals (s,u₀) and (s,v₀), and the involution negates both x₀ and z.
Take e to be the generic point of C and x, y to be the generic points
of the exceptional projective lines. Take K to be the constant subfield.

Put d = 2(z² - 1). On the finite z-chart of the double cover the equations
are u₀v₀ = st and u₀ + v₀ = d. The chart at infinity has w = 1/z and
x₁ = w²x₀ satisfying x₁² = (1 - w²)² - st w⁴. Each chart is a monic
quadratic cover of an affine chart of the projective line. The nodes of
the total space are n₊ = (s,t,u₀,v₀,z-1) and n₋ = (s,t,u₀,v₀,z+1).
Resolve n₊ over the complement of n₋ with incidence equations
s b = u₀ a and v₀ b = t a in the projective coordinates [a:b].
Resolve n₋ over the complement of n₊ by exchanging u₀ and v₀.
Glue over the common open where the resolutions are isomorphisms, and
include the infinity chart. The involution exchanges the two resolutions
and keeps [a:b] in these presentations.

Each incidence model is closed in the relative projective line, giving
properness locally on the double cover. In the a = 1 chart at n₊ the
map to the base is t = b(d - sb) and the ring is a localization of
ℚ[s,b,z]. The b = 1 chart has s = a(d - ta). Each relation has a unit
leading coefficient for the monomial bz² or az² in graded lexicographic order, so the chart is flat over the base by monic division.
The model at n₋ has the same equations with the exchanged coordinates.
If st ≠ 0, the quartic fibers are smooth except when st = 1,
where the equation x₀² = z²(z² - 2) gives a node at the origin.
If st = 0 away from s = t = 0, the double cover has the usual two nodes.
Over s = t = 0, the resolution charts have equations bd = 0 or ad = 0.
These give ordinary crossing nodes at the two endpoints of each
exceptional line. The cover at infinity is smooth near w = 0.
At an unresolved node of a geometric fiber, the two completed local
coordinates are u₀ and v₀. Their map from x₀ and z minus the node's
z-coordinate has invertible linear part since the derivative of
2(z² - 1) is nonzero there. The completed equation is u₀v₀ = 0.
In an incidence chart at the central fiber, d is a unit times z minus
the corresponding root, so the local equation is a product of the two
coordinates before completion as well.

For the residue assertion, work in the common rational function field
ℚ(s,u₀,z). The two stalks are localizations of ℚ[s,b,z] and ℚ[s,c,z]
at (s,z-1) and (s,z+1), with u₀ = sb and u₀ = d + sc respectively.
Here c is the negative of the affine projective coordinate at n₋.
Represent a common element by a relatively prime fraction p/q in
ℚ[s,u₀,z]. After the two substitutions, remove the maximal powers of s
from the two denominators. Off s = 0 the substitutions are isomorphisms,
so only powers of s can cancel between the numerator and denominator.
Consequently each remaining denominator is nonzero in its local residue
field. Specializing z = 1 or z = -1 erases d, so the substituted
polynomials coincide there. Nonvanishing of the normalized denominators
at their respective points forces the two powers of s to agree, say n.
For either p or q, the coefficient of s^i for i < n must be divisible
both by u₀^(n-i) and by (u₀-d)^(n-i). The powers are relatively prime,
so after setting z = 1 this coefficient is divisible by u₀^(2(n-i)).
After u₀ = sb, it contributes only powers above s^n. Thus the coefficient
of s^n after specialization is constant in b for both p and q, which
gives the required constant residue.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u v

open OMA.S_mo_406070 Polynomial

private lemma map_X_pow_add_dvd_of_two_powers_dvd
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing K]
    (e : R →+* K) {d : R} (hd : d ≠ 0) (he : e d = 0)
    {p : R[X]} {m n : ℕ}
    (hm : X ^ m ∣ p) (hn : (X - C d) ^ n ∣ p) :
    X ^ (m + n) ∣ p.map e := by
  have hrel : IsRelPrime (X : R[X]) (X - C d) := by
    apply Polynomial.prime_X.irreducible.isRelPrime_iff_not_dvd.mpr
    simpa [Polynomial.X_dvd_iff] using hd
  have hprod : (X : R[X]) ^ m * (X - C d) ^ n ∣ p :=
    hrel.pow.mul_dvd hm hn
  simpa [map_pow, map_mul, he, pow_add] using _root_.map_dvd (Polynomial.mapRingHom e) hprod

private lemma coeff_coeff_swap {R : Type*} [CommSemiring R]
    (p : R[X][X]) (i j : ℕ) :
    ((Bivariate.swap p).coeff j).coeff i = (p.coeff i).coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial n a =>
    rw [Bivariate.swap_monomial]
    rw [coeff_mul_C, coeff_map, C_mul_X_pow_eq_monomial]
    by_cases h : n = i <;> simp [coeff_monomial, h]

private noncomputable def scale {R : Type*} [CommSemiring R] (p : R[X][X]) : R[X][X] :=
  (Bivariate.swap p).comp (C X * X)

private lemma coeff_coeff_scale {R : Type*} [CommSemiring R]
    (p : R[X][X]) (j i : ℕ) :
    ((scale p).coeff j).coeff i =
      if j ≤ i then (p.coeff (i - j)).coeff j else 0 := by
  rw [scale, comp_C_mul_X_coeff, coeff_mul_X_pow']
  split_ifs with h
  · exact coeff_coeff_swap p _ _
  · rfl

private lemma coeff_eq_zero_of_scale_dvd {R : Type*} [CommSemiring R]
    {p : R[X][X]} {n i j : ℕ}
    (h : C (X ^ n : R[X]) ∣ scale p) (hij : i + j < n) :
    (p.coeff i).coeff j = 0 := by
  have hj := ((C_dvd_iff_dvd_coeff _ _).mp h) j
  have hc := (X_pow_dvd_iff.mp hj) (i+j) hij
  rwa [coeff_coeff_scale, if_pos (by omega), show i + j - j = i by omega] at hc

private noncomputable def shift {R : Type*} [CommSemiring R]
    (d : R) (p : R[X][X]) : R[X][X] :=
  p.map (compRingHom (X + C d))

private lemma X_sub_C_pow_dvd_of_scale_shift_dvd
    {R : Type*} [CommRing R] {p : R[X][X]} {d : R} {n i : ℕ}
    (h : C (X ^ n : R[X]) ∣ scale (shift d p)) :
    (X - C d) ^ (n - i) ∣ p.coeff i := by
  have hshift : X ^ (n - i) ∣ (shift d p).coeff i := by
    apply X_pow_dvd_iff.mpr
    intro j hj
    exact coeff_eq_zero_of_scale_dvd h (by omega)
  rw [shift, coeff_map] at hshift
  have hback := _root_.map_dvd (compRingHom (X - C d)) hshift
  rw [map_pow] at hback
  change ((X : R[X]).comp (X - C d)) ^ (n - i) ∣
    ((p.coeff i).comp (X + C d)).comp (X - C d) at hback
  have hcomp : (X + C d).comp (X - C d) = X := by
    change (compRingHom (X - C d)) (X + C d) = X
    rw [map_add]
    change (X : R[X]).comp (X - C d) + (C d).comp (X - C d) = X
    rw [X_comp, C_comp, sub_add_cancel]
  simpa only [X_comp, comp_assoc, hcomp, comp_X] using hback

private lemma scaled_specialized_coeff_eq_C
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing K]
    (e : R →+* K) {d : R} (hd : d ≠ 0) (he : e d = 0)
    {p : R[X][X]} {n : ℕ}
    (hp : C (X ^ n : R[X]) ∣ scale p)
    (hq : C (X ^ n : R[X]) ∣ scale (shift d p)) :
    (Bivariate.swap ((scale p).map (mapRingHom e))).coeff n =
      C (e ((p.coeff n).coeff 0)) := by
  ext j
  rw [coeff_coeff_swap (p := (scale p).map (mapRingHom e)), coeff_map]
  change (((scale p).coeff j).map e).coeff n = _
  rw [coeff_map, coeff_coeff_scale, coeff_C]
  by_cases hj : j ≤ n
  · rw [if_pos hj]
    by_cases h0 : j = 0
    · subst j
      simp
    · rw [if_neg h0]
      let i := n - j
      have hi : n - i = j := by dsimp [i]; omega
      have hfirst : X ^ (n - i) ∣ p.coeff i := by
        apply X_pow_dvd_iff.mpr
        intro m hm
        exact coeff_eq_zero_of_scale_dvd hp (by omega)
      have hsecond := X_sub_C_pow_dvd_of_scale_shift_dvd (i := i) hq
      have hb := map_X_pow_add_dvd_of_two_powers_dvd e hd he hfirst hsecond
      rw [hi] at hb
      have hz := (X_pow_dvd_iff.mp hb) j (by omega)
      simpa only [i, coeff_map] using hz
  · rw [if_neg hj, map_zero, if_neg (by omega)]

private lemma scale_map_shift {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) {d : R} (he : e d = 0) (p : R[X][X]) :
    (scale (shift d p)).map (mapRingHom e) = (scale p).map (mapRingHom e) := by
  ext j i
  rw [coeff_map, coeff_map]
  change (((scale (shift d p)).coeff j).map e).coeff i =
    (((scale p).coeff j).map e).coeff i
  rw [coeff_map, coeff_map, coeff_coeff_scale, coeff_coeff_scale]
  split_ifs
  · rw [shift, coeff_map]
    change e ((((p.coeff (i - j)).comp (X + C d))).coeff j) = _
    rw [← coeff_map, map_comp, Polynomial.map_add, map_X, map_C, he, C_0, add_zero,
      comp_X, coeff_map]
  · rfl

private noncomputable def chartResidue {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) : R[X][X] →+* K[X] :=
  mapRingHom (e.comp (evalRingHom (0 : R)))

private lemma chartResidue_coeff {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) (q : R[X][X]) (j : ℕ) :
    (chartResidue e q).coeff j = e ((q.coeff j).coeff 0) := by
  change (q.map (e.comp (evalRingHom (0 : R)))).coeff j = _
  rw [coeff_map]
  change e ((q.coeff j).eval 0) = _
  rw [← coeff_zero_eq_eval_zero]

private lemma swapped_scaled_factor_coeff {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) (q : R[X][X]) (m n : ℕ) :
    (Bivariate.swap ((((C X : R[X][X]) ^ m) * q).map (mapRingHom e))).coeff n =
      if m ≤ n then (Bivariate.swap (q.map (mapRingHom e))).coeff (n - m) else 0 := by
  ext j
  rw [coeff_coeff_swap (p := (_ * q).map (mapRingHom e)), coeff_map]
  change (((((C X : R[X][X]) ^ m) * q).coeff j).map e).coeff n = _
  rw [coeff_map, ← C_pow, coeff_C_mul, mul_comm (X ^ m), coeff_mul_X_pow']
  split_ifs with h
  · rw [coeff_coeff_swap (p := q.map (mapRingHom e)), coeff_map]
    exact (coeff_map e (n - m)).symm
  · rw [map_zero, coeff_zero]

private lemma swapped_factor_residue {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) (q : R[X][X]) (n : ℕ) :
    (Bivariate.swap ((((C X : R[X][X]) ^ n) * q).map (mapRingHom e))).coeff n =
      chartResidue e q := by
  rw [swapped_scaled_factor_coeff, if_pos le_rfl, Nat.sub_self]
  ext j
  rw [coeff_coeff_swap (p := q.map (mapRingHom e)), coeff_map, chartResidue_coeff]
  exact coeff_map e 0

private lemma equal_orders_of_nonzero_residues {R K : Type*}
    [CommSemiring R] [CommSemiring K]
    (e₁ e₂ : R →+* K) {d : R} (he₁ : e₁ d = 0) (he₂ : e₂ d = 0)
    {p a b : R[X][X]} {m n : ℕ}
    (hp : scale p = (C X) ^ m * a) (hq : scale (shift d p) = (C X) ^ n * b)
    (ha : chartResidue e₁ a ≠ 0) (hb : chartResidue e₂ b ≠ 0) : m = n := by
  apply le_antisymm
  · by_contra! h
    apply hb
    rw [← swapped_factor_residue _ _ n, ← hq, scale_map_shift e₂ he₂, hp,
      swapped_scaled_factor_coeff, if_neg (by omega)]
  · by_contra! h
    apply ha
    rw [← swapped_factor_residue _ _ m, ← hp, ← scale_map_shift e₁ he₁ p, hq,
      swapped_scaled_factor_coeff, if_neg (by omega)]

private lemma chartResidue_eq_C_of_factor
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [CommRing K]
    (e : R →+* K) {d : R} (hd : d ≠ 0) (he : e d = 0)
    {p p₀ : R[X][X]} {n : ℕ}
    (hp : scale p = (C X) ^ n * p₀)
    (hq : (C X) ^ n ∣ scale (shift d p)) :
    chartResidue e p₀ = C (e ((p.coeff n).coeff 0)) := by
  rw [← swapped_factor_residue e p₀ n, ← hp]
  apply scaled_specialized_coeff_eq_C e hd he
  · rw [C_pow, hp]
    exact dvd_mul_right _ _
  · rwa [C_pow]

private lemma ratio_residue_eq_const_mul
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
    (e₁ e₂ : R →+* K) {d : R} (hd : d ≠ 0) (he₁ : e₁ d = 0) (he₂ : e₂ d = 0)
    {p q p₀ q₀ q₁ num den : R[X][X]} {m n : ℕ}
    (hp : scale p = (C X) ^ m * p₀) (hq : scale q = (C X) ^ m * q₀)
    (hp' : (C X) ^ n ∣ scale (shift d p))
    (hq' : scale (shift d q) = (C X) ^ n * q₁)
    (h₀ : chartResidue e₁ q₀ ≠ 0) (h₁ : chartResidue e₂ q₁ ≠ 0)
    (hcross : num * scale q = den * scale p) :
    ∃ c : K, chartResidue e₁ num = C c * chartResidue e₁ den := by
  have hmn := equal_orders_of_nonzero_residues e₁ e₂ he₁ he₂ hq hq' h₀ h₁
  subst n
  have hP := chartResidue_eq_C_of_factor e₁ hd he₁ hp hp'
  have hQ := chartResidue_eq_C_of_factor e₁ hd he₁ hq
    (show (C X) ^ m ∣ scale (shift d q) from ⟨q₁, hq'⟩)
  rw [hQ] at h₀
  have hne : e₁ ((q.coeff m).coeff 0) ≠ 0 := fun h => h₀ (by rw [h, map_zero])
  rw [hp, hq, mul_left_comm num, mul_left_comm den] at hcross
  have hcancel := mul_left_cancel₀ (pow_ne_zero m (C_ne_zero.mpr X_ne_zero)) hcross
  have hres := congrArg (chartResidue e₁) hcancel
  change chartResidue e₁ (num * q₀) = chartResidue e₁ (den * p₀) at hres
  rw [map_mul, map_mul, hP, hQ] at hres
  refine ⟨e₁ ((p.coeff m).coeff 0) / e₁ ((q.coeff m).coeff 0),
    mul_right_cancel₀ (C_ne_zero.mpr hne) ?_⟩
  rw [hres, mul_right_comm (C _), ← map_mul, div_mul_cancel₀ _ hne, mul_comm]

private noncomputable def scaleHom {R : Type*} [CommSemiring R] :
    R[X][X] →+* R[X][X] :=
  (compRingHom (C X * X)).comp Bivariate.swap.toRingHom

private lemma scaleHom_injective {R : Type*} [CommSemiring R] :
    Function.Injective (scaleHom (R := R)) := by
  intro p q h
  ext i j
  have he := congrArg (fun a : R[X][X] => (a.coeff j).coeff (i + j)) h
  change ((scale p).coeff j).coeff (i + j) = ((scale q).coeff j).coeff (i + j) at he
  simpa only [coeff_coeff_scale, if_pos (show j ≤ i + j by omega),
    Nat.add_sub_cancel] using he

private lemma scaleHom_X {R : Type*} [CommSemiring R] :
    scaleHom (X : R[X][X]) = C X := by
  have h := Bivariate.swap_swap_apply (C (X : R[X]))
  rw [Bivariate.swap_X] at h
  change (Bivariate.swap (X : R[X][X])).comp (C X * X) = C X
  rw [h, C_comp]

private lemma scaleHom_C_X {R : Type*} [CommSemiring R] :
    scaleHom (C X : R[X][X]) = C X * X := by
  change (Bivariate.swap (C X : R[X][X])).comp (C X * X) = _
  rw [Bivariate.swap_X, X_comp]

private lemma scaleHom_map_C {R : Type*} [CommSemiring R] (p : R[X]) :
    scaleHom (p.map C) = C p := by
  change (Bivariate.swap (p.map C)).comp (C X * X) = _
  rw [Bivariate.swap_map_C, C_comp]

private lemma exists_scaled_multiple {R : Type*} [CommSemiring R] (p : R[X][X]) :
    ∃ (n : ℕ) (q : R[X][X]), scaleHom q = p * (C X) ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨n, a, ha⟩ := hp
    obtain ⟨m, b, hb⟩ := hq
    refine ⟨n + m, a * X ^ m + b * X ^ n, ?_⟩
    simp only [map_add, map_mul, map_pow, ha, hb, scaleHom_X, pow_add]
    ring
  | monomial j a =>
    refine ⟨j, C (X ^ j) * a.map C, ?_⟩
    simp only [C_pow, map_mul, map_pow, scaleHom_C_X, scaleHom_map_C, mul_pow]
    rw [← C_mul_X_pow_eq_monomial]
    ring
private lemma common_divisor_dvd_power
    {A B : Type*} [CommRing A] [DecompositionMonoid A] [CommRing B]
    (ι : A →+* B) (hinj : Function.Injective ι) {s : A} {t : B} (hst : ι s = t)
    (hclear : ∀ b : B, ∃ (n : ℕ) (a : A), ι a = b * t ^ n)
    {p q : A} (hpq : IsRelPrime p q) {b : B} (hp : b ∣ ι p) (hq : b ∣ ι q) :
    ∃ n : ℕ, b ∣ t ^ n := by
  obtain ⟨n, a, ha⟩ := hclear b
  have haux {w : A} (hd : b ∣ ι w) : ∃ k : ℕ, a ∣ w * s ^ k := by
    obtain ⟨c, hc⟩ := hd
    obtain ⟨l, c', hc'⟩ := hclear c
    refine ⟨n + l, c', hinj ?_⟩
    simp only [map_mul, map_pow, hc, hst, ha, hc', pow_add]
    ring
  obtain ⟨k, hk⟩ := haux hp
  obtain ⟨l, hl⟩ := haux hq
  obtain ⟨p', s', hp', hs', he⟩ := exists_dvd_and_dvd_of_dvd_mul hk
  have hp'q : p' ∣ q * s ^ l := (show p' ∣ a from ⟨s', he⟩).trans hl
  have hp's : p' ∣ s ^ l := (hpq.of_dvd_left hp').dvd_of_dvd_mul_left hp'q
  have has : a ∣ s ^ (l + k) := by
    rw [pow_add, he]
    exact mul_dvd_mul hp's hs'
  have hbs := _root_.map_dvd ι has
  rw [ha, map_pow, hst] at hbs
  exact ⟨l + k, (dvd_mul_right b _).trans hbs⟩

private lemma normalized_denominator_of_clear
    {A B : Type*} [CommRing A] [DecompositionMonoid A]
    [CommRing B] [IsDomain B] [DecompositionMonoid B]
    (ι : A →+* B) (hinj : Function.Injective ι) {s : A} {t : B} (hst : ι s = t)
    (hclear : ∀ b : B, ∃ (n : ℕ) (a : A), ι a = b * t ^ n)
    (ht : Prime t) {p q : A} (hpq : IsRelPrime p q)
    {num den q₀ : B} {n : ℕ}
    (hq : ι q = t ^ n * q₀) (hq₀ : ¬t ∣ q₀)
    (hden : ¬t ∣ den) (he : num * ι q = den * ι p) :
    t ^ n ∣ ι p ∧ q₀ ∣ den := by
  have hdiv : t ^ n ∣ ι q := ⟨q₀, hq⟩
  constructor
  · apply ht.pow_dvd_of_dvd_mul_left n hden
    rw [← he, mul_comm]
    exact dvd_mul_of_dvd_left hdiv _
  have hdq : q₀ ∣ ι q := by rw [hq]; exact dvd_mul_left _ _
  have hcop : IsRelPrime q₀ (ι p) := by
    intro b hx hy
    obtain ⟨k, hk⟩ := common_divisor_dvd_power ι hinj hst hclear hpq hy (hx.trans hdq)
    have hrel : IsRelPrime q₀ (t ^ k) :=
      (ht.irreducible.isRelPrime_iff_not_dvd.mpr hq₀).symm.pow_right
    exact hrel hx hk
  apply hcop.dvd_of_dvd_mul_right
  rw [← he, hq, ← mul_assoc]
  exact dvd_mul_left _ _

private noncomputable def shiftHom {R : Type*} [CommSemiring R] (d : R) :
    R[X][X] →+* R[X][X] :=
  mapRingHom (compRingHom (X + C d))

private lemma shiftHom_leftInverse {R : Type*} [CommRing R] (d : R) :
    Function.LeftInverse (shiftHom (-d)) (shiftHom d) := by
  intro p
  apply Polynomial.ext
  intro n
  change ((p.map (compRingHom (X + C d))).map
    (compRingHom (X + C (-d)))).coeff n = p.coeff n
  rw [coeff_map, coeff_map]
  change ((p.coeff n).comp (X + C d)).comp (X + C (-d)) = p.coeff n
  rw [comp_assoc]
  simp [add_assoc]

private lemma scale_shift_injective {R : Type*} [CommRing R] (d : R) :
    Function.Injective ((scaleHom (R := R)).comp (shiftHom d)) :=
  scaleHom_injective.comp (shiftHom_leftInverse d).injective

private lemma exists_shifted_scaled_multiple {R : Type*} [CommRing R]
    (d : R) (p : R[X][X]) :
    ∃ (n : ℕ) (q : R[X][X]), (scaleHom.comp (shiftHom d)) q = p * (C X) ^ n := by
  obtain ⟨n, a, ha⟩ := exists_scaled_multiple p
  refine ⟨n, shiftHom (-d) a, ?_⟩
  change scaleHom (shiftHom d (shiftHom (-d) a)) = _
  have h := shiftHom_leftInverse (-d) a
  rw [neg_neg] at h
  rwa [h]

private lemma scale_shift_X {R : Type*} [CommSemiring R] (d : R) :
    (scaleHom.comp (shiftHom d)) X = C (X : R[X]) := by
  change scaleHom (X.map (compRingHom (X + C d))) = _
  rw [map_X, scaleHom_X]

private lemma scale_factor {R : Type*} [CommRing R] [IsDomain R]
    {q : R[X][X]} (hq : q ≠ 0) :
    ∃ (n : ℕ) (a : R[X][X]), q = (C X) ^ n * a ∧ ¬ C X ∣ a := by
  have hs : Bivariate.swap q ≠ 0 := by
    intro h
    apply hq
    apply Bivariate.swap.injective
    rw [map_zero]
    exact h
  obtain ⟨a, ha, hd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    (Bivariate.swap q) hs (0 : R[X])
  refine ⟨rootMultiplicity 0 (Bivariate.swap q), Bivariate.swap a, ?_, ?_⟩
  · have hswap := Bivariate.swap_swap_apply (C (X : R[X]))
    rw [Bivariate.swap_X] at hswap
    rw [C_0, sub_zero] at ha
    have hh := congrArg (fun r : R[X][X] => Bivariate.swap r) ha
    rw [Bivariate.swap_swap_apply, map_mul, map_pow, hswap] at hh
    exact hh
  · intro hab
    apply hd
    rw [C_0, sub_zero]
    obtain ⟨b, hb⟩ := hab
    refine ⟨Bivariate.swap b, ?_⟩
    have hh := congrArg (fun r : R[X][X] => Bivariate.swap r) hb
    rw [Bivariate.swap_swap_apply, map_mul, Bivariate.swap_X] at hh
    exact hh

private lemma not_C_X_dvd_of_residue_ne_zero
    {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) {a : R[X][X]} (ha : chartResidue e a ≠ 0) :
    ¬ (C (X : R[X])) ∣ a := by
  rintro ⟨p, rfl⟩
  apply ha
  rw [map_mul]
  have hz : chartResidue e (C (X : R[X])) = 0 := by
    change (C (X : R[X])).map (e.comp (evalRingHom (0 : R))) = 0
    rw [map_C]
    change C (e ((X : R[X]).eval 0)) = 0
    simp
  rw [hz, zero_mul]

private lemma chartResidue_ne_zero_of_dvd
    {R K : Type*} [CommSemiring R] [CommSemiring K]
    (e : R →+* K) {a b : R[X][X]} (hab : a ∣ b)
    (hb : chartResidue e b ≠ 0) : chartResidue e a ≠ 0 := by
  obtain ⟨m, rfl⟩ := hab
  intro h
  exact hb (by rw [map_mul, h, zero_mul])

set_option maxHeartbeats 2000000 in
private lemma opposite_resolutions_polynomial_residue
    {R K : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] [Field K]
    (e₁ e₂ : R →+* K) {d : R} (hd : d ≠ 0) (he₁ : e₁ d = 0) (he₂ : e₂ d = 0)
    {p q num₁ den₁ num₂ den₂ : R[X][X]}
    (hpq : IsRelPrime p q) (hq : q ≠ 0)
    (h₁ : chartResidue e₁ den₁ ≠ 0) (h₂ : chartResidue e₂ den₂ ≠ 0)
    (heq₁ : num₁ * scale q = den₁ * scale p)
    (heq₂ : num₂ * scale (shift d q) = den₂ * scale (shift d p)) :
    ∃ c : K, chartResidue e₁ num₁ = C c * chartResidue e₁ den₁ := by
  have hq₁ : scale q ≠ 0 := fun h => hq (scaleHom_injective
    (show scaleHom q = scaleHom 0 by rw [map_zero]; exact h))
  have hq₂ : scale (shift d q) ≠ 0 := fun h => hq (scale_shift_injective d
    (show (scaleHom.comp (shiftHom d)) q = (scaleHom.comp (shiftHom d)) 0 by
      rw [map_zero]; exact h))
  obtain ⟨m, a, ha, ha'⟩ := scale_factor hq₁
  obtain ⟨n, b, hb, hb'⟩ := scale_factor hq₂
  have ht : Prime (C (X : R[X])) := prime_C_iff.mpr prime_X
  let i₁ : R[X][X] →+* R[X][X] := scaleHom
  let i₂ : R[X][X] →+* R[X][X] := scaleHom.comp (shiftHom d)
  obtain ⟨⟨a', hpa⟩, had⟩ := normalized_denominator_of_clear i₁
    scaleHom_injective (s := X) (t := C X) scaleHom_X exists_scaled_multiple ht hpq ha ha'
    (not_C_X_dvd_of_residue_ne_zero e₁ h₁) heq₁
  obtain ⟨hpb, hbd⟩ := normalized_denominator_of_clear i₂ (s := X) (t := C X)
    (scale_shift_injective d) (scale_shift_X d) (exists_shifted_scaled_multiple d)
    ht hpq hb hb' (not_C_X_dvd_of_residue_ne_zero e₂ h₂) heq₂
  exact ratio_residue_eq_const_mul e₁ e₂ hd he₁ he₂ hpa ha hpb hb
    (chartResidue_ne_zero_of_dvd e₁ had h₁) (chartResidue_ne_zero_of_dvd e₂ hbd h₂)
    heq₁

set_option maxHeartbeats 800000 in
private lemma opposite_resolutions_fraction_residue
    {R K L : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field K] [Field L] [Algebra R[X][X] L] [IsFractionRing R[X][X] L]
    (e₁ e₂ : R →+* K) {d : R} (hd : d ≠ 0) (he₁ : e₁ d = 0) (he₂ : e₂ d = 0)
    (j₁ j₂ : R[X][X] →+* L) (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (h₁ : j₁.comp scaleHom = algebraMap R[X][X] L)
    (h₂ : j₂.comp (scaleHom.comp (shiftHom d)) = algebraMap R[X][X] L)
    {num₁ den₁ num₂ den₂ : R[X][X]}
    (hn₁ : chartResidue e₁ den₁ ≠ 0) (hn₂ : chartResidue e₂ den₂ ≠ 0)
    (heq : j₁ num₁ / j₁ den₁ = j₂ num₂ / j₂ den₂) :
    ∃ c : K, chartResidue e₁ num₁ = C c * chartResidue e₁ den₁ := by
  let B := R[X][X]
  obtain ⟨p, q, hpq, hp⟩ := IsFractionRing.exists_reduced_fraction B
    (j₁ num₁ / j₁ den₁)
  rw [IsFractionRing.mk'_eq_div] at hp
  have hq := mem_nonZeroDivisors_iff_ne_zero.mp q.property
  have hc (j : B →+* L) (inj : Function.Injective j)
      (ι : B →+* B) (hι : j.comp ι = algebraMap B L)
      (n a : B) (ha : a ≠ 0) (h : j n / j a = j₁ num₁ / j₁ den₁) :
      n * ι q = a * ι p := by
    apply inj
    simp only [map_mul]
    have hh (c : B) : j (ι c) = algebraMap B L c := DFunLike.congr_fun hι c
    rw [hh, hh]
    have hja : j a ≠ 0 := fun h => ha (inj (h.trans (map_zero j).symm))
    rw [← hp, div_eq_div_iff hja
      (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.property)] at h
    exact h.trans (mul_comm _ _)
  exact opposite_resolutions_polynomial_residue e₁ e₂ hd he₁ he₂ hpq hq hn₁ hn₂
    (hc j₁ hj₁ scaleHom h₁ _ _ (fun h => hn₁ (by rw [h, map_zero])) rfl)
    (hc j₂ hj₂ (scaleHom.comp (shiftHom d)) h₂ _ _
      (fun h => hn₂ (by rw [h, map_zero])) heq.symm)

private lemma lift_mk'_div {B T L : Type*} [CommRing B] [CommRing T] [Field L]
    {M : Submonoid B} [Algebra B T] [IsLocalization M T] {g : B →+* L}
    (hg : ∀ y : M, IsUnit (g y)) (a : B) (b : M) :
    IsLocalization.lift (S := T) hg (IsLocalization.mk' T a b) = g a / g b := by
  apply (IsLocalization.lift_mk'_spec hg _ _ _).mpr
  rw [mul_comm, div_mul_cancel₀ _ (hg b).ne_zero]

private noncomputable abbrev chartPrime {R K : Type*} [CommRing R] [Field K] (e : R →+* K) :=
  RingHom.ker (chartResidue e)

private instance {R K : Type*} [CommRing R] [Field K] (e : R →+* K) :
    (chartPrime e).IsPrime := RingHom.ker_isPrime _

private lemma chartDen_ne_zero {R K : Type*} [CommRing R] [Field K]
    (e : R →+* K) (b : (chartPrime e).primeCompl) : chartResidue e b ≠ 0 := by
  exact b.property

private noncomputable def chartResidueMap
    {R K T : Type*} [CommRing R] [Field K] [CommRing T]
    (e : R →+* K) [Algebra R[X][X] T] [IsLocalization.AtPrime T (chartPrime e)] :
    T →+* FractionRing K[X] :=
  IsLocalization.lift (g := (algebraMap K[X] (FractionRing K[X])).comp (chartResidue e))
    (fun b => isUnit_iff_ne_zero.mpr
      (fun h => chartDen_ne_zero e b
        (IsFractionRing.injective K[X] _ (h.trans (map_zero _).symm))))

private noncomputable def chartGenericMap
    {R K T L : Type*} [CommRing R] [Field K] [CommRing T] [Field L]
    (e : R →+* K) [Algebra R[X][X] T] [IsLocalization.AtPrime T (chartPrime e)]
    (j : R[X][X] →+* L) (hj : Function.Injective j) : T →+* L :=
  IsLocalization.lift (g := j) (fun (b : (chartPrime e).primeCompl) =>
    isUnit_iff_ne_zero.mpr (fun h => chartDen_ne_zero e b
      (by rw [hj (h.trans (map_zero j).symm), map_zero])))

private lemma chartResidueMap_witness
    {R K T : Type*} [CommRing R] [Field K] [CommRing T]
    (e : R →+* K) [Algebra R[X][X] T] [IsLocalization.AtPrime T (chartPrime e)] :
    ∃ a : T, chartResidueMap e a ∉ (algebraMap K (FractionRing K[X])).fieldRange := by
  refine ⟨algebraMap R[X][X] T X, ?_⟩
  rintro ⟨c, hc⟩
  change algebraMap K (FractionRing K[X]) c =
    chartResidueMap e (algebraMap R[X][X] T X) at hc
  rw [chartResidueMap, IsLocalization.lift_eq] at hc
  have heval : chartResidue e X = X := map_X _
  change algebraMap K (FractionRing K[X]) c =
    algebraMap K[X] (FractionRing K[X]) (chartResidue e X) at hc
  rw [heval, IsScalarTower.algebraMap_apply K K[X] (FractionRing K[X])] at hc
  have he := IsFractionRing.injective K[X] _ hc
  change C c = X at he
  exact X_ne_C c he.symm

set_option maxHeartbeats 2000000 in
private lemma opposite_resolutions_local_residue
    {R K L T₁ T₂ : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    [Field K] [Field L] [Algebra R[X][X] L] [IsFractionRing R[X][X] L]
    (e₁ e₂ : R →+* K) {d : R} (hd : d ≠ 0) (he₁ : e₁ d = 0) (he₂ : e₂ d = 0)
    [CommRing T₁] [Algebra R[X][X] T₁] [IsLocalization.AtPrime T₁ (chartPrime e₁)]
    [CommRing T₂] [Algebra R[X][X] T₂] [IsLocalization.AtPrime T₂ (chartPrime e₂)]
    (j₁ j₂ : R[X][X] →+* L) (hj₁ : Function.Injective j₁) (hj₂ : Function.Injective j₂)
    (h₁ : j₁.comp scaleHom = algebraMap R[X][X] L)
    (h₂ : j₂.comp (scaleHom.comp (shiftHom d)) = algebraMap R[X][X] L)
    (a : T₁) (b : T₂) (heq : chartGenericMap e₁ j₁ hj₁ a = chartGenericMap e₂ j₂ hj₂ b) :
    chartResidueMap e₁ a ∈ (algebraMap K (FractionRing K[X])).fieldRange := by
  obtain ⟨⟨na, da⟩, rfl⟩ := IsLocalization.mk'_surjective (chartPrime e₁).primeCompl a
  obtain ⟨⟨nb, db⟩, rfl⟩ := IsLocalization.mk'_surjective (chartPrime e₂).primeCompl b
  simp only [chartGenericMap, lift_mk'_div] at heq
  obtain ⟨c, hc⟩ := opposite_resolutions_fraction_residue e₁ e₂ hd he₁ he₂
    j₁ j₂ hj₁ hj₂ h₁ h₂ (chartDen_ne_zero e₁ da) (chartDen_ne_zero e₂ db) heq
  refine ⟨c, ?_⟩
  rw [chartResidueMap, lift_mk'_div]
  change _ = algebraMap K[X] (FractionRing K[X]) (chartResidue e₁ na) /
    algebraMap K[X] (FractionRing K[X]) (chartResidue e₁ da)
  have hda : algebraMap K[X] (FractionRing K[X]) (chartResidue e₁ da) ≠ 0 :=
    fun h => chartDen_ne_zero e₁ da
      (IsFractionRing.injective K[X] _ (h.trans (map_zero _).symm))
  rw [hc, map_mul, mul_div_cancel_right₀ _ hda]
  exact IsScalarTower.algebraMap_apply K K[X] (FractionRing K[X]) c


private lemma exists_common_affine_of_quotient
    {G : Type v} [Group G] {C Q : Scheme.{u}}
    {ρ : G →* Aut C} {q : C ⟶ Q}
    (hq : IsGoodCategoricalQuotient ρ q) (g : G) (x : C) :
    ∃ U : C.Opens, IsAffineOpen U ∧ x ∈ U ∧ (ρ g).hom x ∈ U := by
  have he : q ((ρ g).hom x) = q x := by
    simpa only [Scheme.Hom.comp_apply] using
      congrArg (fun h : C ⟶ Q => h x) (hq.1 g)
  obtain ⟨V, hV, hx, _⟩ := exists_isAffineOpen_mem_and_subset
    (show q x ∈ (⊤ : Q.Opens) from Set.mem_univ _)
  letI : IsIntegralHom q := hq.2.2.1
  refine ⟨q ⁻¹ᵁ V, hV.preimage q, hx, ?_⟩
  rw [Scheme.Hom.mem_preimage, he]
  exact hx

private lemma no_common_affine_of_residue
    {X : Scheme.{u}} {e x y : X} (hex : e ⤳ x) (hey : e ⤳ y)
    {L : Type u} [Field L] (φ : X.presheaf.stalk x →+* L)
    (K : Subfield L) (hK : ∃ a, φ a ∉ K)
    (hres : ∀ (a : X.presheaf.stalk x) (b : X.presheaf.stalk y),
      X.presheaf.stalkSpecializes hex a = X.presheaf.stalkSpecializes hey b →
      φ a ∈ K)
    (U : X.Opens) (hU : IsAffineOpen U) (hx : x ∈ U) : y ∉ U := by
  intro hy
  let xU : U := ⟨x, hx⟩
  letI := X.presheaf.algebra_section_stalk xU
  letI := hU.isLocalization_stalk xU
  have hg (a : Γ(X, U)) : φ (X.presheaf.germ U x hx a) ∈ K := by
    apply hres _ (X.presheaf.germ U y hy a)
    change ((X.presheaf.germ U x hx ≫ X.presheaf.stalkSpecializes hex) a) =
      ((X.presheaf.germ U y hy ≫ X.presheaf.stalkSpecializes hey) a)
    rw [TopCat.Presheaf.germ_stalkSpecializes, TopCat.Presheaf.germ_stalkSpecializes]
  obtain ⟨z, hz⟩ := hK
  apply hz
  obtain ⟨⟨num, den⟩, heq⟩ := IsLocalization.surj (hU.primeIdealOf xU).asIdeal.primeCompl z
  have hu := IsLocalization.map_units (X.presheaf.stalk x) den
  have hne := (hu.map φ).ne_zero
  have hmul := congrArg φ heq
  rw [map_mul] at hmul
  rw [eq_div_of_mul_eq hne hmul]
  exact K.div_mem (hg num) (hg den.val)

private noncomputable def chartPoint {R K : Type u} [CommRing R] [Field K]
    (e : R →+* K) : Spec (CommRingCat.of R[X][X]) :=
  ⟨chartPrime e, inferInstance⟩

private noncomputable abbrev chartStalk {R K : Type u} [CommRing R] [Field K]
    (e : R →+* K) := (Spec (CommRingCat.of R[X][X])).presheaf.stalk (chartPoint e)

private noncomputable instance {R K : Type u} [CommRing R] [Field K] (e : R →+* K) :
    Algebra R[X][X] (chartStalk e) :=
  StructureSheaf.stalkAlgebra R[X][X] (chartPoint e)

private instance {R K : Type u} [CommRing R] [Field K] (e : R →+* K) :
    IsLocalization.AtPrime (chartStalk e) (chartPrime e) :=
  StructureSheaf.IsLocalization.to_stalk R[X][X] (chartPoint e)

private lemma chartSpecializes {R K L : Type u} [CommRing R] [Field K] [Field L]
    (e : R →+* K) (j : R[X][X] →+* L) (hj : Function.Injective j) :
    Spec.map (CommRingCat.ofHom j) (IsLocalRing.closedPoint L) ⤳ chartPoint e := by
  apply (PrimeSpectrum.le_iff_specializes _ _).mp
  intro r hr
  change ¬ IsUnit (j r) at hr
  have hz : j r = 0 := by
    by_contra hn
    exact hr (isUnit_iff_ne_zero.mpr hn)
  change r ∈ chartPrime e
  rw [hj (hz.trans (map_zero j).symm)]
  exact Ideal.zero_mem _

private lemma chartGenericMap_eq
    {R K L : Type u} [CommRing R] [Field K] [Field L]
    (e : R →+* K) (j : R[X][X] →+* L) (hj : Function.Injective j) :
    (chartGenericMap e j hj : chartStalk e →+* L) =
      ((Spec (CommRingCat.of R[X][X])).presheaf.stalkSpecializes (chartSpecializes e j hj) ≫
        Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom j))).hom := by
  apply IsLocalization.ringHom_ext (chartPrime e).primeCompl
  apply RingHom.ext
  intro r
  simp only [RingHom.comp_apply, chartGenericMap, IsLocalization.lift_eq]
  let X := Spec (CommRingCat.of R[X][X])
  have h : (Scheme.ΓSpecIso (CommRingCat.of R[X][X])).inv ≫
      X.presheaf.germ ⊤ (chartPoint e) trivial ≫
      X.presheaf.stalkSpecializes (chartSpecializes e j hj) ≫
      Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom j)) = CommRingCat.ofHom j := by
    let g := Spec.map (CommRingCat.ofHom j)
    have hg := TopCat.Presheaf.germ_stalkSpecializes X.presheaf (U := ⊤)
      (show chartPoint e ∈ (⊤ : X.Opens) from trivial) (chartSpecializes e j hj)
    calc
      _ = (Scheme.ΓSpecIso (CommRingCat.of R[X][X])).inv ≫
          (X.presheaf.germ ⊤ (chartPoint e) trivial ≫
            X.presheaf.stalkSpecializes (chartSpecializes e j hj)) ≫
          Scheme.stalkClosedPointTo g := by dsimp only [g]; simp only [Category.assoc]
      _ = (Scheme.ΓSpecIso (CommRingCat.of R[X][X])).inv ≫
          X.presheaf.germ ⊤ (g (IsLocalRing.closedPoint L)) trivial ≫
          Scheme.stalkClosedPointTo g :=
        congrArg (fun f => (Scheme.ΓSpecIso (CommRingCat.of R[X][X])).inv ≫
          f ≫ Scheme.stalkClosedPointTo g) hg
      _ = _ := by
        dsimp only [X, g]
        rw [Scheme.germ_stalkClosedPointTo_Spec, Iso.inv_hom_id_assoc]
  exact congrArg (fun f : CommRingCat.of R[X][X] ⟶ CommRingCat.of L => f r) h.symm

private lemma chartStalk_compat
    {R K L : Type u} [CommRing R] [Field K] [Field L] {C : Scheme.{u}}
    (e : R →+* K) (j : R[X][X] →+* L) (hj : Function.Injective j)
    (U : (Spec (CommRingCat.of R[X][X])).Opens) (hp : chartPoint e ∈ U)
    (i : U.toScheme ⟶ C) [IsOpenImmersion i]
    (t : Spec (CommRingCat.of L) ⟶ U.toScheme) (ht : t ≫ U.ι = Spec.map (CommRingCat.ofHom j))
    (g : Spec (CommRingCat.of L) ⟶ C) (hg : t ≫ i = g) :
    ∃ (h : g (IsLocalRing.closedPoint L) ⤳ i ⟨chartPoint e, hp⟩)
      (α : C.presheaf.stalk (i ⟨chartPoint e, hp⟩) ≃+* chartStalk e),
      ∀ a, chartGenericMap e j hj (α a) =
        Scheme.stalkClosedPointTo g (C.presheaf.stalkSpecializes h a) := by
  subst g
  let p : U := ⟨chartPoint e, hp⟩
  let z := t (IsLocalRing.closedPoint L)
  have ht' : U.ι z = Spec.map (CommRingCat.ofHom j) (IsLocalRing.closedPoint L) :=
    congrArg (fun m : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R[X][X]) =>
      m (IsLocalRing.closedPoint L)) ht
  have hs₀ : U.ι z ⤳ U.ι p := by rw [ht']; exact chartSpecializes e j hj
  have hs : z ⤳ p := U.ι.isOpenEmbedding.isInducing.specializes_iff.mp hs₀
  letI : IsIso (i.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion i from inferInstance)).2 p
  letI : IsIso (U.ι.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion U.ι from inferInstance)).2 p
  let E : C.presheaf.stalk (i p) ≅ chartStalk e :=
    asIso (i.stalkMap p) ≪≫ (asIso (U.ι.stalkMap p)).symm
  refine ⟨hs.map i.continuous, E.commRingCatIsoToRingEquiv, fun a => ?_⟩
  let b := (asIso (U.ι.stalkMap p)).inv (i.stalkMap p a)
  have hb : U.ι.stalkMap p b = i.stalkMap p a :=
    congrArg (fun f : U.toScheme.presheaf.stalk p ⟶ U.toScheme.presheaf.stalk p =>
      f (i.stalkMap p a)) (asIso (U.ι.stalkMap p)).inv_hom_id
  have hleft (g : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of R[X][X]))
      (hg : t ≫ U.ι = g) (hs' : g (IsLocalRing.closedPoint L) ⤳ chartPoint e) :
      ((Spec (CommRingCat.of R[X][X])).presheaf.stalkSpecializes hs' ≫
        Scheme.stalkClosedPointTo g) b =
      Scheme.stalkClosedPointTo t (U.toScheme.presheaf.stalkSpecializes hs (U.ι.stalkMap p b)) := by
    subst g
    rw [Scheme.stalkClosedPointTo_comp]
    exact congrArg (fun c => Scheme.stalkClosedPointTo t c)
      (U.ι.stalkSpecializes_stalkMap_apply _ _ hs b)
  change chartGenericMap (T := chartStalk e) e j hj b = _
  rw [chartGenericMap_eq]
  change ((Spec (CommRingCat.of R[X][X])).presheaf.stalkSpecializes (chartSpecializes e j hj) ≫
    Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom j))) b = _
  rw [hleft _ ht _, hb]
  change _ = (C.presheaf.stalkSpecializes _ ≫ Scheme.stalkClosedPointTo (t ≫ i)) a
  rw [Scheme.stalkClosedPointTo_comp]
  exact congrArg (fun c => Scheme.stalkClosedPointTo t c)
    (i.stalkSpecializes_stalkMap_apply _ _ hs a).symm

section

variable {R : Type*} [CommRing R] [IsDomain R]

private abbrev ResolutionField (R : Type*) [CommRing R] := FractionRing R[X][X]

private noncomputable def functionMap (d : R) : R[X][X] →+* ResolutionField R :=
  let a := algebraMap R[X][X] (ResolutionField R)
  eval₂RingHom (eval₂RingHom (a.comp (C.comp C)) (a X))
    ((a (C X) - a (C (C d))) / a X)

private lemma functionMap_C (d : R) (p : R[X]) :
    functionMap d (C p) =
      eval₂RingHom ((algebraMap R[X][X] (ResolutionField R)).comp (C.comp C))
        (algebraMap R[X][X] (ResolutionField R) X) p := by
  exact eval₂_C _ _

private lemma functionMap_X (d : R) :
    functionMap d X =
      (algebraMap R[X][X] (ResolutionField R) (C X) -
        algebraMap R[X][X] (ResolutionField R) (C (C d))) /
          algebraMap R[X][X] (ResolutionField R) X := by
  exact eval₂_X _ _

private lemma functionMap_comp (d : R) :
    (functionMap d).comp (scaleHom.comp (shiftHom d)) =
      algebraMap R[X][X] (ResolutionField R) := by
  let T := scaleHom.comp (shiftHom d)
  have hC (r : R) : T (C (C r)) = C (C r) := by
    change scaleHom ((C (C r)).map (compRingHom (X + C d))) = _
    rw [map_C]
    change scaleHom (C ((C r).comp (X + C d))) = _
    rw [C_comp, ← map_C C, scaleHom_map_C, map_C]
  have hCX : T (C X) = C X * X + C (C d) := by
    change scaleHom ((C X).map (compRingHom (X + C d))) = _
    rw [map_C]
    change scaleHom (C (X.comp (X + C d))) = _
    rw [X_comp, map_add, map_add, scaleHom_C_X, ← map_C C, scaleHom_map_C, map_C]
  apply Polynomial.ringHom_ext'
  · apply Polynomial.ringHom_ext
    · change ∀ r : R, functionMap d (T (C (C r))) =
        algebraMap R[X][X] (ResolutionField R) (C (C r))
      intro r
      rw [hC, functionMap_C, coe_eval₂RingHom, eval₂_C]
      rfl
    · change functionMap d (T (C X)) = algebraMap R[X][X] (ResolutionField R) (C X)
      rw [hCX, map_add, map_mul, functionMap_C, coe_eval₂RingHom, eval₂_X,
        functionMap_X, functionMap_C, coe_eval₂RingHom, eval₂_C]
      change algebraMap R[X][X] (ResolutionField R) X *
        ((algebraMap R[X][X] (ResolutionField R) (C X) -
          algebraMap R[X][X] (ResolutionField R) (C (C d))) /
            algebraMap R[X][X] (ResolutionField R) X) +
        algebraMap R[X][X] (ResolutionField R) (C (C d)) = _
      have h : algebraMap R[X][X] (ResolutionField R) X ≠ 0 :=
        fun hz => X_ne_zero ((IsFractionRing.injective R[X][X] (ResolutionField R))
          (hz.trans (map_zero _).symm))
      rw [mul_comm, div_mul_cancel₀ _ h, sub_add_cancel]
  · rw [RingHom.comp_apply, scale_shift_X, functionMap_C, coe_eval₂RingHom, eval₂_X]

private lemma functionMap_injective (d : R) : Function.Injective (functionMap d) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨n, q, hq⟩ := exists_shifted_scaled_multiple d p
  have he := congrArg (functionMap d) hq
  change ((functionMap d).comp (scaleHom.comp (shiftHom d))) q =
    functionMap d (p * C X ^ n) at he
  rw [functionMap_comp, map_mul, hp, zero_mul] at he
  have hz : q = 0 :=
    (IsFractionRing.injective R[X][X] _).eq_iff.mp (he.trans (map_zero _).symm)
  rw [hz, map_zero, eq_comm, mul_eq_zero] at hq
  exact hq.resolve_right (pow_ne_zero _ (C_ne_zero.mpr X_ne_zero))

private lemma functionMap_zero_comp :
    (functionMap (0 : R)).comp scaleHom = algebraMap R[X][X] (ResolutionField R) := by
  have h : shiftHom (0 : R) = RingHom.id _ := by
    have hh : compRingHom (X + C (0 : R)) = RingHom.id R[X] := by
      apply RingHom.ext
      intro p
      change p.comp (X + C 0) = p
      simp
    rw [shiftHom, hh, Polynomial.mapRingHom_id]
  simpa only [h, RingHom.comp_id] using functionMap_comp (0 : R)

end

private abbrev Ground := ULift.{u} ℚ
private instance : CharZero Ground.{u} where
  cast_injective m n h := by
    have he := congrArg (ULift.ringEquiv : Ground.{u} ≃+* ℚ) h
    simpa only [map_natCast, Nat.cast_inj] using he

private abbrev Coord := Ground.{u}[X]

private noncomputable def branchDifference : Coord.{u} := C 2 * (X ^ 2 - 1)

private lemma branchDifference_ne : branchDifference.{u} ≠ 0 := by
  unfold branchDifference
  apply mul_ne_zero
  · apply C_ne_zero.mpr
    intro h
    have he : (2 : ℚ) = 0 := congrArg (ULift.ringEquiv : Ground.{u} ≃+* ℚ) h
    exact (by norm_num : (2 : ℚ) ≠ 0) he
  · intro h
    have e := congrArg (fun p : Coord.{u} => p.coeff 2) h
    simp only [coeff_sub, coeff_X_pow_self, coeff_one, if_neg (by decide : (2 : ℕ) ≠ 0),
      sub_zero, coeff_zero] at e
    exact one_ne_zero e

private def evalPos : Coord.{u} →+* Ground.{u} := evalRingHom 1
private def evalNeg : Coord.{u} →+* Ground.{u} := evalRingHom (-1)

private lemma evalPos_branchDifference : evalPos branchDifference.{u} = 0 := by
  simp [branchDifference, evalPos]

private lemma evalNeg_branchDifference : evalNeg branchDifference.{u} = 0 := by
  simp [branchDifference, evalNeg]

private noncomputable abbrev resolutionChartSpec (R : Type u) [CommRing R] : Scheme.{u} :=
  Spec (CommRingCat.of R[X][X])


noncomputable section

variable {A : Type u} [CommRing A]

private def negateCoordinate : A[X] →+* A[X] := compRingHom (-X)

private lemma negateCoordinate_involutive : Function.Involutive (negateCoordinate (A := A)) := by
  intro p
  change (p.comp (-X)).comp (-X) = p
  rw [comp_assoc, neg_comp, X_comp, neg_neg, comp_X]

def finiteCoverRhs (s t : A) : A[X] := (X ^ 2 - 1) ^ 2 - C (s * t)

def infinityCoverRhs (s t : A) : A[X] := (1 - X ^ 2) ^ 2 - C (s * t) * X ^ 4

lemma finiteCoverRhs_even (s t : A) :
    negateCoordinate (finiteCoverRhs s t) = finiteCoverRhs s t := by
  change (finiteCoverRhs s t).comp (-X) = _
  simp [finiteCoverRhs, sub_comp, pow_comp, X_comp, even_two.neg_pow]

lemma infinityCoverRhs_even (s t : A) :
    negateCoordinate (infinityCoverRhs s t) = infinityCoverRhs s t := by
  change (infinityCoverRhs s t).comp (-X) = _
  have h : Even (4 : ℕ) := ⟨2, rfl⟩
  simp [infinityCoverRhs, sub_comp, mul_comp, pow_comp, X_comp, even_two.neg_pow, h.neg_pow]

private def coverPolynomial (q : A[X]) : A[X][X] := X ^ 2 - C q

private lemma eval_coverPolynomial {T : Type*} [CommRing T] (q : A[X])
    (i : A[X] →+* T) (x : T) : (coverPolynomial q).eval₂ i x = x ^ 2 - i q := by
  unfold coverPolynomial
  rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C]

abbrev CoverChart (q : A[X]) := AdjoinRoot (coverPolynomial q)

def coverNegate (q : A[X]) (hq : negateCoordinate q = q) : CoverChart q →+* CoverChart q :=
  let P := coverPolynomial q
  AdjoinRoot.lift ((AdjoinRoot.of P).comp negateCoordinate) (-AdjoinRoot.root P) (by
    have h := AdjoinRoot.eval₂_root P
    change (coverPolynomial q).eval₂ ((AdjoinRoot.of P).comp negateCoordinate) (-AdjoinRoot.root P) = 0
    rw [eval_coverPolynomial] at h ⊢
    simpa only [RingHom.comp_apply, hq, even_two.neg_pow] using h)

lemma coverNegate_root (q : A[X]) (hq : negateCoordinate q = q) :
    coverNegate q hq (AdjoinRoot.root (coverPolynomial q)) = -AdjoinRoot.root (coverPolynomial q) :=
  by
    unfold coverNegate
    exact AdjoinRoot.lift_root _

lemma coverNegate_of (q : A[X]) (hq : negateCoordinate q = q) (r : A[X]) :
    coverNegate q hq (AdjoinRoot.of (coverPolynomial q) r) =
      AdjoinRoot.of (coverPolynomial q) (negateCoordinate r) :=
  by
    unfold coverNegate
    exact AdjoinRoot.lift_of _

lemma coverNegate_involutive (q : A[X]) (hq : negateCoordinate q = q) :
    Function.Involutive (coverNegate q hq) := by
  have h : (coverNegate q hq).comp (coverNegate q hq) = RingHom.id (CoverChart q) := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro r
      simp only [RingHom.comp_apply, coverNegate_of, RingHom.id_apply]
      rw [negateCoordinate_involutive]
    · simp only [RingHom.comp_apply, coverNegate_root, map_neg, neg_neg, RingHom.id_apply]
  intro r
  exact congrArg (fun f : CoverChart q →+* CoverChart q => f r) h

def coverNegateEquiv (q : A[X]) (hq : negateCoordinate q = q) : CoverChart q ≃+* CoverChart q :=
  RingEquiv.ofBijective (coverNegate q hq)
    ⟨(coverNegate_involutive q hq).injective, (coverNegate_involutive q hq).surjective⟩

lemma coverPolynomial_monic [Nontrivial A] (q : A[X]) : (coverPolynomial q).Monic := by
  unfold coverPolynomial
  rw [sub_eq_add_neg]
  apply monic_X_pow_add
  have h : (C q).degree ≤ 0 := degree_C_le
  simpa using h.trans_lt (by norm_num : (0 : WithBot ℕ) < 2)

lemma coverChart_finite [Nontrivial A] (q : A[X]) : Module.Finite A[X] (CoverChart q) :=
  (coverPolynomial_monic q).finite_adjoinRoot

section

variable {k : Type u} [Field k]

private abbrev BaseRing (k : Type u) [Field k] : Type u := k[X][X]
private abbrev ChartRing (k : Type u) [Field k] : Type u := k[X][X][X]
private abbrev finiteChartRhs (k : Type u) [Field k] : (BaseRing k)[X] :=
  finiteCoverRhs (A := BaseRing k) (C X) X
private abbrev DoubleRing (k : Type u) [Field k] : Type u := CoverChart (A := BaseRing k) (finiteChartRhs k)

private def liftBase {T : Type u} [CommRing T]
    (g : k →+* T) (s t : T) : BaseRing k →+* T :=
  eval₂RingHom (eval₂RingHom g s) t

private lemma liftBase_s {T : Type u} [CommRing T]
    (g : k →+* T) (s t : T) : liftBase g s t (C X) = s := by
  simp [liftBase]

private lemma liftBase_t {T : Type u} [CommRing T]
    (g : k →+* T) (s t : T) : liftBase g s t X = t :=
  eval₂_X _ _

private def liftDouble {T : Type u} [CommRing T]
    (g : k →+* T) (s t z x : T)
    (h : x ^ 2 = (z ^ 2 - 1) ^ 2 - s * t) : DoubleRing k →+* T :=
  AdjoinRoot.lift (eval₂RingHom (liftBase g s t) z) x (by
    rw [eval_coverPolynomial]
    change x ^ 2 - ((X ^ 2 - 1) ^ 2 - C ((C X : BaseRing k) * X)).eval₂
      (liftBase g s t) z = 0
    simp only [coe_eval₂RingHom, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one,
      eval₂_C, eval₂_mul, map_mul, liftBase_s, liftBase_t, h, sub_self])

private lemma liftDouble_root {T : Type u} [CommRing T]
    (g : k →+* T) (s t z x : T)
    (h : x ^ 2 = (z ^ 2 - 1) ^ 2 - s * t) :
    liftDouble g s t z x h (AdjoinRoot.root (coverPolynomial (finiteChartRhs k))) = x := by
  unfold liftDouble
  exact AdjoinRoot.lift_root _

private lemma liftDouble_of {T : Type u} [CommRing T]
    (g : k →+* T) (s t z x : T)
    (h : x ^ 2 = (z ^ 2 - 1) ^ 2 - s * t) (p : (BaseRing k)[X]) :
    liftDouble g s t z x h (AdjoinRoot.of (coverPolynomial (finiteChartRhs k)) p) =
      p.eval₂ (liftBase g s t) z := by
  unfold liftDouble
  exact AdjoinRoot.lift_of _

local instance : CommRing (ChartRing k) :=
  @Polynomial.commRing k[X][X] (@Polynomial.commRing k[X] Polynomial.commRing)

private abbrev chartGround : k →+* ChartRing k := C.comp (C.comp C)
private abbrev chartZ : ChartRing k := C (C X)
private abbrev chartS : ChartRing k := C X
private abbrev chartB : ChartRing k := X
private abbrev chartD : ChartRing k := chartZ ^ 2 - 1

private def positiveMap : DoubleRing k →+* ChartRing k :=
  liftDouble chartGround chartS (chartB * (2 * chartD - chartS * chartB))
    chartZ (chartS * chartB - chartD) (by ring)

private def negativeMap : DoubleRing k →+* ChartRing k :=
  liftDouble chartGround chartS (-chartB * (2 * chartD + chartS * chartB))
    chartZ (chartS * chartB + chartD) (by ring)

end
end

open CategoryTheory.Limits CategoryTheory.Limits.WidePushoutShape Topology
noncomputable section

variable {D : Type u} [CommRing D]

private abbrev ratioIdeal (a b c d : D) : Ideal D[X] :=
  Ideal.span {C a * X - C b, C c * X - C d}

private abbrev RatioRing (a b c d : D) := D[X] ⧸ ratioIdeal a b c d

private def ratioBase (a b c d : D) : D →+* RatioRing a b c d :=
  (Ideal.Quotient.mk _).comp C

private def ratio (a b c d : D) : RatioRing a b c d :=
  Ideal.Quotient.mk _ X

private lemma ratio_eq_left (a b c d : D) :
    ratioBase a b c d a * ratio a b c d = ratioBase a b c d b := by
  apply sub_eq_zero.mp
  rw [ratioBase, ratio, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private lemma ratio_eq_right (a b c d : D) :
    ratioBase a b c d c * ratio a b c d = ratioBase a b c d d := by
  apply sub_eq_zero.mp
  rw [ratioBase, ratio, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

variable {T : Type u} [CommRing T]

private def ratioLift (a b c d : D) (f : D →+* T) (x : T)
    (h₁ : f a * x = f b) (h₂ : f c * x = f d) : RatioRing a b c d →+* T :=
  Ideal.Quotient.lift _ (eval₂RingHom f x) <| by
    have h : ratioIdeal a b c d ≤ RingHom.ker (eval₂RingHom f x) := by
      rw [ratioIdeal, Ideal.span_le]
      intro p hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl <;>
        simp [RingHom.mem_ker, h₁, h₂]
    exact fun p hp => h hp

private lemma ratioLift_base (a b c d : D) (f : D →+* T) (x : T)
    (h₁ : f a * x = f b) (h₂ : f c * x = f d) (s : D) :
    ratioLift a b c d f x h₁ h₂ (ratioBase a b c d s) = f s := by
  unfold ratioLift ratioBase
  exact eval₂_C _ _

private lemma ratioLift_ratio (a b c d : D) (f : D →+* T) (x : T)
    (h₁ : f a * x = f b) (h₂ : f c * x = f d) :
    ratioLift a b c d f x h₁ h₂ (ratio a b c d) = x := by
  unfold ratioLift ratio
  exact eval₂_X _ _

private lemma ratioHom_ext {a b c d : D} {f g : RatioRing a b c d →+* T}
    (hb : ∀ s, f (ratioBase a b c d s) = g (ratioBase a b c d s))
    (hx : f (ratio a b c d) = g (ratio a b c d)) :
    f = g := by
  have h : f.comp (Ideal.Quotient.mk _) = g.comp (Ideal.Quotient.mk _) := by
    apply Polynomial.ringHom_ext
    · exact hb
    · exact hx
  apply RingHom.ext
  intro t
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective t
  exact RingHom.congr_fun h p

private abbrev RatioOverlap (a b c d : D) :=
  Localization.Away (ratio a b c d)

private abbrev ratioLoc (a b c d : D) :
    RatioRing a b c d →+* RatioOverlap a b c d := algebraMap _ _

private def ratioInv (a b c d : D) : RatioOverlap a b c d :=
  IsLocalization.Away.invSelf (ratio a b c d)

private lemma ratio_mul_inv (a b c d : D) :
    ratioLoc a b c d (ratio a b c d) * ratioInv a b c d = 1 :=
  IsLocalization.Away.mul_invSelf _

private def ratioReverse (a b c d : D) : RatioRing b a d c →+* RatioOverlap a b c d :=
  ratioLift b a d c ((ratioLoc a b c d).comp (ratioBase a b c d)) (ratioInv a b c d)
    (by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← ratio_eq_left a b c d, map_mul,
        mul_assoc, ratio_mul_inv, mul_one])
    (by
      rw [RingHom.comp_apply, RingHom.comp_apply, ← ratio_eq_right a b c d, map_mul,
        mul_assoc, ratio_mul_inv, mul_one])

private lemma ratioReverse_ratio (a b c d : D) :
    ratioReverse a b c d (ratio b a d c) = ratioInv a b c d := by
  unfold ratioReverse
  exact ratioLift_ratio _ _ _ _ _ _ _ _

private lemma ratioReverse_base (a b c d s : D) :
    ratioReverse a b c d (ratioBase b a d c s) = ratioLoc a b c d (ratioBase a b c d s) := by
  unfold ratioReverse
  exact ratioLift_base _ _ _ _ _ _ _ _ _

private def ratioTransition (a b c d : D) : RatioOverlap b a d c →+* RatioOverlap a b c d :=
  IsLocalization.Away.lift (ratio b a d c) (g := ratioReverse a b c d) (by
    rw [ratioReverse_ratio]
    exact isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans (ratio_mul_inv a b c d)⟩)

private lemma ratioTransition_apply (a b c d : D) (r : RatioRing b a d c) :
    ratioTransition a b c d (ratioLoc b a d c r) = ratioReverse a b c d r := by
  unfold ratioTransition
  exact IsLocalization.Away.lift_eq _ _ _

private lemma ratioTransition_inv (a b c d : D) :
    ratioTransition a b c d (ratioInv b a d c) = ratioLoc a b c d (ratio a b c d) := by
  have h := congrArg (ratioTransition a b c d) (ratio_mul_inv b a d c)
  rw [map_mul, map_one, ratioTransition_apply, ratioReverse_ratio] at h
  calc
    _ = (ratioLoc a b c d (ratio a b c d) * ratioInv a b c d) *
        ratioTransition a b c d (ratioInv b a d c) := by rw [ratio_mul_inv, one_mul]
    _ = _ := by rw [mul_assoc, h, mul_one]

private lemma ratioTransition_double (a b c d : D) :
    (ratioTransition a b c d).comp (ratioTransition b a d c) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (ratio a b c d))
  apply ratioHom_ext
  · intro s
    simp only [RingHom.comp_apply, RingHom.id_apply, ratioTransition_apply, ratioReverse_base]
  · simp only [RingHom.comp_apply, RingHom.id_apply, ratioTransition_apply, ratioReverse_ratio,
      ratioTransition_inv]

private def ratioTransitionEquiv (a b c d : D) :
    RatioOverlap b a d c ≃+* RatioOverlap a b c d :=
  { ratioTransition a b c d with
    invFun := ratioTransition b a d c
    left_inv := RingHom.congr_fun (ratioTransition_double b a d c)
    right_inv := RingHom.congr_fun (ratioTransition_double a b c d) }

private abbrev ratioSpec (a b c d : D) : Scheme.{u} :=
  Spec (CommRingCat.of (RatioRing a b c d))

private abbrev overlapSpec (a b c d : D) : Scheme.{u} :=
  Spec (CommRingCat.of (RatioOverlap a b c d))

private abbrev overlapIn (a b c d : D) : overlapSpec a b c d ⟶ ratioSpec a b c d :=
  Spec.map (CommRingCat.ofHom (ratioLoc a b c d))

private instance (a b c d : D) : IsOpenImmersion (overlapIn a b c d) :=
  Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (RatioRing a b c d))
    (ratio a b c d)

private def overlapSwap (a b c d : D) : overlapSpec a b c d ≅ overlapSpec b a d c :=
  Scheme.Spec.mapIso (ratioTransitionEquiv a b c d).toCommRingCatIso.op

private abbrev ratioPairChart (a b c d : D) : Bool → Scheme.{u}
  | false => ratioSpec a b c d
  | true => ratioSpec b a d c

private def ratioPairOverlap (a b c d : D) :
    (k : Bool) → overlapSpec a b c d ⟶ ratioPairChart a b c d k
  | false => overlapIn a b c d
  | true => (overlapSwap a b c d).hom ≫ overlapIn b a d c

private abbrev ratioDiagram (a b c d : D) :=
  wideSpan (overlapSpec a b c d) (ratioPairChart a b c d) (ratioPairOverlap a b c d)

private instance (a b c d : D) {j k : WidePushoutShape Bool} (f : j ⟶ k) :
    IsOpenImmersion ((ratioDiagram a b c d).map f) := by
  change WidePushoutShape.Hom j k at f
  cases f with
  | id j =>
    change IsOpenImmersion (𝟙 ((ratioDiagram a b c d).obj j))
    infer_instance
  | init k =>
    change IsOpenImmersion (ratioPairOverlap a b c d k)
    cases k
    · exact inferInstanceAs (IsOpenImmersion (overlapIn a b c d))
    · change IsOpenImmersion ((overlapSwap a b c d).hom ≫ overlapIn b a d c)
      infer_instance

private abbrev ratioScheme (a b c d : D) : Scheme.{u} := colimit (ratioDiagram a b c d)

private def ratioIncl (a b c d : D) (k : Bool) :
    ratioPairChart a b c d k ⟶ ratioScheme a b c d :=
  colimit.ι (ratioDiagram a b c d) (some k)

private instance (a b c d : D) (k : Bool) : IsOpenImmersion (ratioIncl a b c d k) :=
  (Scheme.IsLocallyDirected.openCover (ratioDiagram a b c d)).map_prop (some k)

private lemma ratioIncl_glue (a b c d : D) :
    overlapIn a b c d ≫ ratioIncl a b c d false =
      (overlapSwap a b c d).hom ≫ overlapIn b a d c ≫ ratioIncl a b c d true := by
  rw [← Category.assoc]
  exact (colimit.w (ratioDiagram a b c d) (Hom.init false)).trans
    (colimit.w (ratioDiagram a b c d) (Hom.init true)).symm

private lemma ratioIncl_covers (a b c d : D) (x : ratioScheme a b c d) :
    ∃ k y, ratioIncl a b c d k y = x := by
  obtain ⟨j, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (ratioDiagram a b c d) x
  cases j with
  | some k => exact ⟨k, y, hy⟩
  | none =>
    refine ⟨false, overlapIn a b c d y, ?_⟩
    change (ratioPairOverlap a b c d false ≫ ratioIncl a b c d false) y = x
    exact (congrArg (fun f : overlapSpec a b c d ⟶ ratioScheme a b c d => f y)
      (colimit.w (ratioDiagram a b c d) (Hom.init false))).trans hy

private def ratioChartToBase (a b c d : D) :
    ratioSpec a b c d ⟶ Spec (CommRingCat.of D) :=
  Spec.map (CommRingCat.ofHom (ratioBase a b c d))

private lemma ratioBase_overlap (a b c d : D) :
    overlapIn a b c d ≫ ratioChartToBase a b c d =
      (overlapSwap a b c d).hom ≫ overlapIn b a d c ≫ ratioChartToBase b a d c := by
  have h : ((ratioLoc a b c d).comp (ratioBase a b c d)) =
      (ratioTransition a b c d).comp ((ratioLoc b a d c).comp (ratioBase b a d c)) := by
    apply RingHom.ext
    intro x
    simp only [RingHom.comp_apply, ratioTransition_apply, ratioReverse_base]
  change Spec.map (CommRingCat.ofHom (ratioLoc a b c d)) ≫
      Spec.map (CommRingCat.ofHom (ratioBase a b c d)) =
    Spec.map (CommRingCat.ofHom (ratioTransition a b c d)) ≫
      Spec.map (CommRingCat.ofHom (ratioLoc b a d c)) ≫
      Spec.map (CommRingCat.ofHom (ratioBase b a d c))
  rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) h

private def ratioToBase (a b c d : D) :
    ratioScheme a b c d ⟶ Spec (CommRingCat.of D) :=
  colimit.desc (ratioDiagram a b c d)
    (mkCocone (overlapIn a b c d ≫ ratioChartToBase a b c d)
      (fun k => match k with
        | false => ratioChartToBase a b c d
        | true => ratioChartToBase b a d c)
      (fun k => by
        cases k
        · rfl
        · exact (Category.assoc _ _ _).trans (ratioBase_overlap a b c d).symm))

private lemma ratioIncl_toBase_false (a b c d : D) :
    ratioIncl a b c d false ≫ ratioToBase a b c d = ratioChartToBase a b c d :=
  colimit.ι_desc _ _

private lemma ratioIncl_toBase_true (a b c d : D) :
    ratioIncl a b c d true ≫ ratioToBase a b c d = ratioChartToBase b a d c :=
  colimit.ι_desc _ _

private def ratioToAwayLeft (a b c d : D) (h : a * d = b * c) :
    RatioRing a b c d →+* Localization.Away a :=
  let j : D →+* Localization.Away a := algebraMap _ _
  let v : Localization.Away a := IsLocalization.Away.invSelf a
  have hv : j a * v = 1 := IsLocalization.Away.mul_invSelf a
  ratioLift a b c d j (j b * v)
    (by calc
      j a * (j b * v) = j b * (j a * v) := by ac_rfl
      _ = j b := by rw [hv, mul_one])
    (by calc
      j c * (j b * v) = j (b * c) * v := by rw [map_mul]; ac_rfl
      _ = j d := by rw [← h, map_mul]; calc
        j a * j d * v = j d * (j a * v) := by ac_rfl
        _ = j d := by rw [hv, mul_one])

private def ratioAwayLeft (a b c d : D) (h : a * d = b * c) :
    Localization.Away (ratioBase a b c d a) →+* Localization.Away a :=
  IsLocalization.Away.lift _ (g := ratioToAwayLeft a b c d h) <| by
    unfold ratioToAwayLeft
    rw [ratioLift_base]
    exact IsLocalization.Away.algebraMap_isUnit a

private def awayToRatioLeft (a b c d : D) :
    Localization.Away a →+* Localization.Away (ratioBase a b c d a) :=
  IsLocalization.Away.lift _ (g := (algebraMap _ _).comp (ratioBase a b c d)) <| by
    change IsUnit (algebraMap _ (Localization.Away (ratioBase a b c d a)) (ratioBase a b c d a))
    exact IsLocalization.Away.algebraMap_isUnit (ratioBase a b c d a)

private lemma ratioAwayLeft_apply (a b c d : D) (h : a * d = b * c) (y : RatioRing a b c d) :
    ratioAwayLeft a b c d h (algebraMap _ _ y) = ratioToAwayLeft a b c d h y := by
  unfold ratioAwayLeft
  exact IsLocalization.Away.lift_eq _ _ _

private lemma awayToRatioLeft_apply (a b c d y : D) :
    awayToRatioLeft a b c d (algebraMap _ _ y) = algebraMap _ _ (ratioBase a b c d y) := by
  unfold awayToRatioLeft
  exact IsLocalization.Away.lift_eq _ _ _

private def ratioAwayLeftEquiv (a b c d : D) (h : a * d = b * c) :
    Localization.Away (ratioBase a b c d a) ≃+* Localization.Away a := by
  let j : RatioRing a b c d →+* Localization.Away (ratioBase a b c d a) := algebraMap _ _
  have hright : (ratioAwayLeft a b c d h).comp (awayToRatioLeft a b c d) =
      RingHom.id (Localization.Away a) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro y
    simp only [RingHom.comp_apply, awayToRatioLeft_apply, ratioAwayLeft_apply, RingHom.id_apply]
    unfold ratioToAwayLeft
    rw [ratioLift_base]
  have hleft : (awayToRatioLeft a b c d).comp (ratioAwayLeft a b c d h) =
      RingHom.id (Localization.Away (ratioBase a b c d a)) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (ratioBase a b c d a))
    apply ratioHom_ext
    · intro y
      simp only [RingHom.comp_apply, ratioAwayLeft_apply, RingHom.id_apply]
      unfold ratioToAwayLeft
      rw [ratioLift_base, awayToRatioLeft_apply]
    · simp only [RingHom.comp_apply, ratioAwayLeft_apply, RingHom.id_apply]
      unfold ratioToAwayLeft
      rw [ratioLift_ratio, map_mul, awayToRatioLeft_apply]
      have hunit : IsUnit (j (ratioBase a b c d a)) :=
        IsLocalization.Away.algebraMap_isUnit (ratioBase a b c d a)
      apply hunit.mul_right_inj.mp
      have hi := congrArg (awayToRatioLeft a b c d)
        (IsLocalization.Away.mul_invSelf (S := Localization.Away a) a)
      rw [map_mul, awayToRatioLeft_apply, map_one] at hi
      change j (ratioBase a b c d a) *
        (j (ratioBase a b c d b) * awayToRatioLeft a b c d (IsLocalization.Away.invSelf a)) =
        j (ratioBase a b c d a) * j (ratio a b c d)
      rw [mul_left_comm, hi, mul_one, ← map_mul, ratio_eq_left]
  exact { ratioAwayLeft a b c d h with
    invFun := awayToRatioLeft a b c d
    left_inv := RingHom.congr_fun hleft
    right_inv := RingHom.congr_fun hright }

private lemma ringOrInverse {O K : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [Algebra O K] [IsFractionRing O K] (x : K) :
    (∃ y : O, algebraMap O K y = x) ∨
      (x ≠ 0 ∧ ∃ y : O, algebraMap O K y = x⁻¹) := by
  have inj := IsFractionRing.injective O K
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective O x
  have hb' : algebraMap O K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  rcases ValuationRing.dvd_total b a with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · left
    exact ⟨z, by rw [map_mul, mul_comm, mul_div_cancel_right₀ _ hb']⟩
  · right
    rw [map_mul] at hb'
    have ha : algebraMap O K a ≠ 0 := (mul_ne_zero_iff.mp hb').1
    refine ⟨div_ne_zero ha (by rwa [map_mul]), z, ?_⟩
    rw [map_mul, inv_div, mul_comm, mul_div_cancel_right₀ _ ha]

private lemma ratioLift_fraction {O K : Type u} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] (a b c d : D)
    (r : RatioRing a b c d →+* K) (s : D →+* O)
    (hr : ∀ y, r (ratioBase a b c d y) = algebraMap O K (s y))
    (x : O) (hx : algebraMap O K x = r (ratio a b c d)) :
    ∃ p : RatioRing a b c d →+* O, p.comp (ratioBase a b c d) = s ∧
      (algebraMap O K).comp p = r := by
  have h₁ : s a * x = s b := IsFractionRing.injective O K (by
    rw [map_mul, hx, ← hr, ← hr, ← map_mul, ratio_eq_left])
  have h₂ : s c * x = s d := IsFractionRing.injective O K (by
    rw [map_mul, hx, ← hr, ← hr, ← map_mul, ratio_eq_right])
  let p := ratioLift a b c d s x h₁ h₂
  refine ⟨p, ?_, ?_⟩
  · apply RingHom.ext
    intro y
    exact ratioLift_base a b c d s x h₁ h₂ y
  · apply ratioHom_ext
    · intro y
      change algebraMap O K (p (ratioBase a b c d y)) = _
      rw [show p (ratioBase a b c d y) = s y from ratioLift_base a b c d s x h₁ h₂ y, hr]
    · change algebraMap O K (p (ratio a b c d)) = _
      rw [show p (ratio a b c d) = x from ratioLift_ratio a b c d s x h₁ h₂, hx]

private lemma ratioFraction_reverse {K : Type u} [Field K] (a b c d : D)
    {Z : Scheme.{u}} (i : ratioSpec a b c d ⟶ Z) (j : ratioSpec b a d c ⟶ Z)
    (hij : overlapIn a b c d ≫ i = (overlapSwap a b c d).hom ≫ overlapIn b a d c ≫ j)
    (r : RatioRing a b c d →+* K) (hr : r (ratio a b c d) ≠ 0) :
    ∃ r' : RatioRing b a d c →+* K,
      (∀ y, r' (ratioBase b a d c y) = r (ratioBase a b c d y)) ∧
      r' (ratio b a d c) = (r (ratio a b c d))⁻¹ ∧
      Spec.map (CommRingCat.ofHom r) ≫ i = Spec.map (CommRingCat.ofHom r') ≫ j := by
  let p : RatioOverlap a b c d →+* K :=
    IsLocalization.Away.lift _ (g := r) (isUnit_iff_ne_zero.mpr hr)
  have hp (y : RatioRing a b c d) : p (ratioLoc a b c d y) = r y :=
    IsLocalization.Away.lift_eq _ _ y
  refine ⟨p.comp (ratioReverse a b c d), ?_, ?_, ?_⟩
  · intro y
    simp only [RingHom.comp_apply, ratioReverse_base, hp]
  · simp only [RingHom.comp_apply, ratioReverse_ratio]
    have he := congrArg p (ratio_mul_inv a b c d)
    rw [map_mul, map_one, hp] at he
    exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using he)
  · have h₁ : p.comp (ratioLoc a b c d) = r := RingHom.ext hp
    have h₂ : (ratioTransition a b c d).comp (ratioLoc b a d c) =
        ratioReverse a b c d := RingHom.ext (ratioTransition_apply a b c d)
    rw [← h₁, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hij]
    change Spec.map (CommRingCat.ofHom p) ≫
      Spec.map (CommRingCat.ofHom (ratioTransition a b c d)) ≫
      Spec.map (CommRingCat.ofHom (ratioLoc b a d c)) ≫ j = _
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, RingHom.comp_assoc, h₂]

private lemma ratioIncl_glue_rev (a b c d : D) :
    overlapIn b a d c ≫ ratioIncl a b c d true =
      (overlapSwap b a d c).hom ≫ overlapIn a b c d ≫ ratioIncl a b c d false := by
  rw [ratioIncl_glue]
  change _ = (overlapSwap a b c d).inv ≫ (overlapSwap a b c d).hom ≫ _
  rw [Iso.inv_hom_id_assoc]

private lemma ratioValuative_exists_aux (a b c d : D) {Z : Scheme.{u}}
    (f : Z ⟶ Spec (CommRingCat.of D)) (P : ValuativeCommSq f)
    (i : ratioSpec a b c d ⟶ Z) (j : ratioSpec b a d c ⟶ Z)
    (hi : i ≫ f = ratioChartToBase a b c d) (hj : j ≫ f = ratioChartToBase b a d c)
    (hij : overlapIn a b c d ≫ i = (overlapSwap a b c d).hom ≫ overlapIn b a d c ≫ j)
    (r : Spec (CommRingCat.of P.K) ⟶ ratioSpec a b c d) (hr : r ≫ i = P.i₁) :
    P.commSq.HasLift := by
  let r₀ := (Spec.preimage r).hom
  let s := (Spec.preimage P.i₂).hom
  have hbase : ∀ y, r₀ (ratioBase a b c d y) = algebraMap P.R P.K (s y) := by
    have h : CommRingCat.ofHom (r₀.comp (ratioBase a b c d)) =
        CommRingCat.ofHom ((algebraMap P.R P.K).comp s) := by
      apply Spec.map_injective
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp]
      change Spec.map (Spec.preimage r) ≫ ratioChartToBase a b c d =
        Spec.map (CommRingCat.ofHom (algebraMap P.R P.K)) ≫ Spec.map (Spec.preimage P.i₂)
      rw [Spec.map_preimage, Spec.map_preimage, ← hi, ← Category.assoc, hr]
      exact P.commSq.w
    exact fun y => RingHom.congr_fun (congrArg CommRingCat.Hom.hom h) y
  have finish {a b c d : D} (k : ratioSpec a b c d ⟶ Z)
      (hk : k ≫ f = ratioChartToBase a b c d)
      (r' : RatioRing a b c d →+* P.K)
      (hkr : Spec.map (CommRingCat.ofHom r') ≫ k = P.i₁)
      (hb : ∀ y, r' (ratioBase a b c d y) = algebraMap P.R P.K (s y)) (x : P.R)
      (hx : algebraMap P.R P.K x = r' (ratio a b c d)) : P.commSq.HasLift := by
    obtain ⟨p, hps, hpr⟩ := ratioLift_fraction a b c d r' s hb x hx
    have hp₁ : Spec.map (CommRingCat.ofHom (algebraMap P.R P.K)) ≫
        Spec.map (CommRingCat.ofHom p) = Spec.map (CommRingCat.ofHom r') := by
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hpr]
    have hp₂ : Spec.map (CommRingCat.ofHom p) ≫ ratioChartToBase a b c d = P.i₂ := by
      change Spec.map (CommRingCat.ofHom p) ≫ Spec.map (CommRingCat.ofHom (ratioBase a b c d)) = _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hps]
      exact Spec.map_preimage _
    refine ⟨⟨Spec.map (CommRingCat.ofHom p) ≫ k, ?_, ?_⟩⟩
    · rw [← Category.assoc, hp₁, hkr]
    · rw [Category.assoc, hk, hp₂]
  have hr₀ : Spec.map (CommRingCat.ofHom r₀) ≫ i = P.i₁ := by
    change Spec.map (Spec.preimage r) ≫ i = P.i₁
    rw [Spec.map_preimage, hr]
  rcases ringOrInverse (O := P.R) (r₀ (ratio a b c d)) with ⟨x, hx⟩ | ⟨hn, x, hx⟩
  · exact finish i hi r₀ hr₀ hbase x hx
  · obtain ⟨r', hb, hx', he⟩ := ratioFraction_reverse a b c d i j hij r₀ hn
    exact finish j hj r' (he.symm.trans hr₀) (fun y => (hb y).trans (hbase y)) x (hx.trans hx'.symm)

private lemma localSpec_range {R : Type u} [CommRing R] [IsLocalRing R] {Z : Scheme.{u}}
    (f : Spec (CommRingCat.of R) ⟶ Z) {V : Z.Opens}
    (h : f (IsLocalRing.closedPoint R) ∈ V) :
    Set.range f ⊆ V := by
  rintro _ ⟨y, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint y).map f.continuous).mem_open V.2 h

private lemma ratioValuative_exists (a b c d : D) :
    ValuativeCriterion.Existence (ratioToBase a b c d) := by
  intro P
  obtain ⟨k, y, hy⟩ := ratioIncl_covers a b c d (P.i₁ (IsLocalRing.closedPoint P.K))
  have hr : Set.range P.i₁ ⊆ (ratioIncl a b c d k).opensRange := localSpec_range P.i₁ ⟨y, hy⟩
  let i₁ := IsOpenImmersion.lift (ratioIncl a b c d k) P.i₁ hr
  have hi₁ : i₁ ≫ ratioIncl a b c d k = P.i₁ := IsOpenImmersion.lift_fac _ _ _
  cases k
  · exact ratioValuative_exists_aux a b c d _ P _ _ (ratioIncl_toBase_false a b c d)
      (ratioIncl_toBase_true a b c d) (ratioIncl_glue a b c d) i₁ hi₁
  · exact ratioValuative_exists_aux b a d c _ P _ _ (ratioIncl_toBase_true a b c d)
      (ratioIncl_toBase_false a b c d) (ratioIncl_glue_rev a b c d) i₁ hi₁

private lemma ratioChart_intersection (a b c d : D) (x : ratioSpec a b c d)
    (y : ratioSpec b a d c)
    (h : ratioIncl a b c d false x = ratioIncl a b c d true y) :
    ∃ z : overlapSpec a b c d, overlapIn a b c d z = x ∧
      overlapIn b a d c ((overlapSwap a b c d).hom z) = y := by
  obtain ⟨j, p, q, z, hz, hz'⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (ratioDiagram a b c d)
    (i := some false) (j := some true) (xi := x) (xj := y)).mp h
  cases j with
  | none =>
    change WidePushoutShape.Hom none (some false) at p
    change WidePushoutShape.Hom none (some true) at q
    cases p
    cases q
    exact ⟨z, hz, hz'⟩
  | some j =>
    change WidePushoutShape.Hom (some j) (some false) at p
    cases p
    change WidePushoutShape.Hom (some false) (some true) at q
    cases q

private lemma ratioChart_overlapUnit {O : Type u} [CommRing O] (a b c d : D)
    (p : RatioRing a b c d →+* O) (hp : IsUnit (p (ratio a b c d))) :
    ∃ g : Spec (CommRingCat.of O) ⟶ overlapSpec a b c d,
      g ≫ overlapIn a b c d = Spec.map (CommRingCat.ofHom p) := by
  let q : RatioOverlap a b c d →+* O := IsLocalization.Away.lift _ (g := p) hp
  have hq : q.comp (ratioLoc a b c d) = p :=
    RingHom.ext (IsLocalization.Away.lift_eq _ hp)
  refine ⟨Spec.map (CommRingCat.ofHom q), ?_⟩
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hq]

private lemma ratioChart_overlap_exists {K : Type u} [Field K] (a b c d : D)
    (p : RatioRing a b c d →+* K) (q : RatioRing b a d c →+* K)
    (h : Spec.map (CommRingCat.ofHom p) ≫ ratioIncl a b c d false =
      Spec.map (CommRingCat.ofHom q) ≫ ratioIncl a b c d true) :
    p (ratio a b c d) * q (ratio b a d c) = 1 := by
  let x := IsLocalRing.closedPoint K
  obtain ⟨z, hz, _⟩ := ratioChart_intersection a b c d
    (Spec.map (CommRingCat.ofHom p) x) (Spec.map (CommRingCat.ofHom q) x)
    (congrArg (fun f : Spec (CommRingCat.of K) ⟶ ratioScheme a b c d => f x) h)
  have hn : p (ratio a b c d) ≠ 0 := by
    have hm : Spec.map (CommRingCat.ofHom p) x ∈
        (overlapIn a b c d).opensRange := ⟨z, hz⟩
    change Spec.map (CommRingCat.ofHom p) x ∈
      (Spec.map (CommRingCat.ofHom (algebraMap (RatioRing a b c d)
        (Localization.Away (ratio a b c d))))).opensRange at hm
    rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (RatioRing a b c d))
      (ratio a b c d)] at hm
    change p (ratio a b c d) ∉ IsLocalRing.maximalIdeal K at hm
    exact (IsLocalRing.notMem_maximalIdeal.mp hm).ne_zero
  obtain ⟨r, _, hr, he⟩ := ratioFraction_reverse a b c d
    (ratioIncl a b c d false) (ratioIncl a b c d true) (ratioIncl_glue a b c d) p hn
  have hq : q = r := by
    have hh := (cancel_mono (ratioIncl a b c d true)).mp (h.symm.trans he)
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hh)
  rw [hq, hr, mul_inv_cancel₀ hn]

private lemma ratio_same_chart {O K : Type u} [CommRing O] [IsDomain O] [Field K]
    [Algebra O K] [IsFractionRing O K] (a b c d : D) {Z : Scheme.{u}}
    (i : ratioSpec a b c d ⟶ Z) [Mono i]
    (p q : Spec (CommRingCat.of O) ⟶ ratioSpec a b c d)
    (h : Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ p ≫ i =
      Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ q ≫ i) : p = q := by
  rw [← Category.assoc, ← Category.assoc, cancel_mono] at h
  rw [← Spec.map_preimage p, ← Spec.map_preimage q] at h ⊢
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have he := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact IsFractionRing.injective O K (RingHom.congr_fun he x)

private lemma ratioValuative_unique (a b c d : D) :
    ValuativeCriterion.Uniqueness (ratioToBase a b c d) := by
  intro P
  constructor
  intro L₁ L₂
  have factor (g : Spec (CommRingCat.of P.R) ⟶ ratioScheme a b c d) :
      ∃ (k : Bool) (p : Spec (CommRingCat.of P.R) ⟶ ratioPairChart a b c d k),
        p ≫ ratioIncl a b c d k = g := by
    obtain ⟨k, y, hy⟩ := ratioIncl_covers a b c d (g (IsLocalRing.closedPoint P.R))
    have hg : Set.range g ⊆ (ratioIncl a b c d k).opensRange := localSpec_range g ⟨y, hy⟩
    exact ⟨k, IsOpenImmersion.lift _ _ hg, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨k, p, hp⟩ := factor L₁.l
  obtain ⟨k', q, hq⟩ := factor L₂.l
  have h := L₁.fac_left.trans L₂.fac_left.symm
  rw [← hp, ← hq] at h
  have opposite (p : Spec (CommRingCat.of P.R) ⟶ ratioSpec a b c d)
      (q : Spec (CommRingCat.of P.R) ⟶ ratioSpec b a d c)
      (h' : Spec.map (CommRingCat.ofHom (algebraMap P.R P.K)) ≫ p ≫ ratioIncl a b c d false =
        Spec.map (CommRingCat.ofHom (algebraMap P.R P.K)) ≫ q ≫ ratioIncl a b c d true) :
      p ≫ ratioIncl a b c d false = q ≫ ratioIncl a b c d true := by
    let A := algebraMap P.R P.K
    let p₀ := (Spec.preimage p).hom
    let q₀ := (Spec.preimage q).hom
    have h'₁ : Spec.map (CommRingCat.ofHom (A.comp p₀)) ≫ ratioIncl a b c d false =
        Spec.map (CommRingCat.ofHom (A.comp q₀)) ≫ ratioIncl a b c d true := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        Category.assoc, Category.assoc]
      change Spec.map (CommRingCat.ofHom A) ≫ Spec.map (Spec.preimage p) ≫ ratioIncl a b c d false =
        Spec.map (CommRingCat.ofHom A) ≫ Spec.map (Spec.preimage q) ≫ ratioIncl a b c d true
      rwa [Spec.map_preimage, Spec.map_preimage]
    have hu : p₀ (ratio a b c d) * q₀ (ratio b a d c) = 1 := by
      apply IsFractionRing.injective P.R P.K
      rw [map_mul, map_one]
      exact ratioChart_overlap_exists a b c d (A.comp p₀) (A.comp q₀) h'₁
    obtain ⟨v, hv⟩ := ratioChart_overlapUnit b a d c q₀
      (isUnit_iff_exists_inv.mpr ⟨_, (mul_comm _ _).trans hu⟩)
    change v ≫ overlapIn b a d c = Spec.map (Spec.preimage q) at hv
    rw [Spec.map_preimage] at hv
    let w := v ≫ (overlapSwap b a d c).hom ≫ overlapIn a b c d
    have hw : w ≫ ratioIncl a b c d false = q ≫ ratioIncl a b c d true := by
      change (v ≫ (overlapSwap b a d c).hom ≫ overlapIn a b c d) ≫ ratioIncl a b c d false = _
      calc
        _ = v ≫ ((overlapSwap b a d c).hom ≫ overlapIn a b c d ≫ ratioIncl a b c d false) := by
          simp only [Category.assoc]
        _ = q ≫ ratioIncl a b c d true := by
          rw [← ratioIncl_glue_rev, ← Category.assoc, hv]
    rw [← hw] at h' ⊢
    rw [ratio_same_chart a b c d (ratioIncl a b c d false) p w h']
  apply CommSq.LiftStruct.ext
  rw [← hp, ← hq]
  cases k <;> cases k'
  · rw [ratio_same_chart a b c d (ratioIncl a b c d false) p q h]
  · exact opposite p q h
  · exact (opposite q p h.symm).symm
  · rw [ratio_same_chart b a d c (ratioIncl a b c d true) p q h]

private lemma ratioChart_range_inter (a b c d : D) :
    Set.range (ratioIncl a b c d false) ∩ Set.range (ratioIncl a b c d true) =
      Set.range (overlapIn a b c d ≫ ratioIncl a b c d false) := by
  ext x
  constructor
  · rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    obtain ⟨w, hw, _⟩ := ratioChart_intersection a b c d y z (hy.trans hz.symm)
    exact ⟨w, (congrArg (ratioIncl a b c d false) hw).trans hy⟩
  · rintro ⟨y, rfl⟩
    refine ⟨⟨overlapIn a b c d y, rfl⟩, ?_⟩
    rw [ratioIncl_glue]
    exact ⟨overlapIn b a d c ((overlapSwap a b c d).hom y), rfl⟩

private def ratioCover (a b c d : D) : (ratioScheme a b c d).OpenCover :=
  Scheme.Cover.mkOfCovers Bool (ratioPairChart a b c d) (ratioIncl a b c d)
    (ratioIncl_covers a b c d) (fun _ => inferInstance)

private lemma ratioCompact (a b c d : D) : CompactSpace (ratioScheme a b c d) := by
  refine ⟨?_⟩
  have h : (Set.univ : Set (ratioScheme a b c d)) =
      Set.range (ratioIncl a b c d false) ∪ Set.range (ratioIncl a b c d true) := by
    ext x
    constructor
    · intro _
      obtain ⟨k, y, rfl⟩ := ratioIncl_covers a b c d x
      cases k
      · exact Or.inl ⟨y, rfl⟩
      · exact Or.inr ⟨y, rfl⟩
    · simp
  rw [h]
  exact (isCompact_range (ratioIncl a b c d false).continuous).union
    (isCompact_range (ratioIncl a b c d true).continuous)

private lemma ratioQuasiSeparated (a b c d : D) : QuasiSeparatedSpace (ratioScheme a b c d) := by
  letI h (k : Bool) : IsAffine ((ratioCover a b c d).X k) := by
    change IsAffine (ratioPairChart a b c d k)
    cases k <;> infer_instance
  apply Scheme.quasiSeparatedSpace_of_isOpenCover _ (ratioCover a b c d).isOpenCover_opensRange
  · intro k
    exact @isAffineOpen_opensRange _ _ (h k) ((ratioCover a b c d).f k) ((ratioCover a b c d).map_prop k)
  · intro k l
    change IsCompact (Set.range (ratioIncl a b c d k) ∩ Set.range (ratioIncl a b c d l))
    cases k <;> cases l
    · rw [Set.inter_self]
      exact isCompact_range (ratioIncl a b c d false).continuous
    · rw [ratioChart_range_inter]
      exact isCompact_range (overlapIn a b c d ≫ ratioIncl a b c d false).continuous
    · rw [Set.inter_comm, ratioChart_range_inter]
      exact isCompact_range (overlapIn a b c d ≫ ratioIncl a b c d false).continuous
    · rw [Set.inter_self]
      exact isCompact_range (ratioIncl a b c d true).continuous

private lemma ratioChartFiniteType (a b c d : D) : LocallyOfFiniteType (ratioChartToBase a b c d) := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  change RingHom.FiniteType (algebraMap D (RatioRing a b c d))
  rw [RingHom.finiteType_algebraMap]
  exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ D _) Ideal.Quotient.mk_surjective

private lemma ratioProper (a b c d : D) : IsProper (ratioToBase a b c d) := by
  letI := ratioCompact a b c d
  letI := ratioQuasiSeparated a b c d
  letI : QuasiCompact (ratioToBase a b c d) := (quasiCompact_iff_compactSpace _).mpr inferInstance
  letI : LocallyOfFiniteType (ratioToBase a b c d) := by
    letI h (k : (ratioCover a b c d).I₀) : IsAffine ((ratioCover a b c d).X k) := by
      change Bool at k
      change IsAffine (ratioPairChart a b c d k)
      cases k <;> infer_instance
    refine HasRingHomProperty.of_source_openCover (P := @LocallyOfFiniteType)
      (f := ratioToBase a b c d) (ratioCover a b c d) ?_
    intro k
    apply HasRingHomProperty.appTop (P := @LocallyOfFiniteType)
    change LocallyOfFiniteType (ratioIncl a b c d k ≫ ratioToBase a b c d)
    cases k
    · rw [ratioIncl_toBase_false]
      exact ratioChartFiniteType a b c d
    · rw [ratioIncl_toBase_true]
      exact ratioChartFiniteType b a d c
  exact IsProper.of_valuativeCriterion _ (ValuativeCriterion.iff.mpr
    ⟨ratioValuative_exists a b c d, ratioValuative_unique a b c d⟩)

end

noncomputable section
variable {D : Type u} [CommRing D]

set_option maxHeartbeats 900000 in
private def ratioAwayEquiv {a b c d e f : D}
    (F : RatioRing a b c d →+* Localization.Away e)
    (hF : ∀ z, F (ratioBase a b c d z) = algebraMap _ _ z)
    (he : ratioBase a b c d e * ratio a b c d = ratioBase a b c d f) :
    Localization.Away (ratioBase a b c d e) ≃+* Localization.Away e := by
  let A := RatioRing a b c d
  let j : D →+* A := ratioBase a b c d
  let L := Localization.Away (j e)
  let l : A →+* L := algebraMap A L
  let k : D →+* Localization.Away e := algebraMap _ _
  have hunit : IsUnit (l (j e)) := IsLocalization.Away.algebraMap_isUnit (j e)
  have hk : IsUnit (F (j e)) := (hF e).symm ▸ IsLocalization.Away.algebraMap_isUnit e
  let F' : L →+* Localization.Away e := IsLocalization.Away.lift _ (g := F) hk
  let J : Localization.Away e →+* L := IsLocalization.Away.lift _ (g := l.comp j) hunit
  have hF' (z : A) : F' (l z) = F z := IsLocalization.Away.lift_eq (j e) hk z
  have hJ (z : D) : J (k z) = l (j z) := IsLocalization.Away.lift_eq e (S := Localization.Away e) hunit z
  have h₁ : F'.comp J = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers e)
    apply RingHom.ext
    intro z
    change F' (J (k z)) = k z
    rw [hJ, hF', hF]
  have h₂ : J.comp F' = RingHom.id _ := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (j e))
    apply ratioHom_ext
    · intro z
      change J (F' (l (j z))) = l (j z)
      rw [hF', hF, hJ]
    · change J (F' (l (ratio a b c d))) = l (ratio a b c d)
      rw [hF']
      apply hunit.mul_right_inj.mp
      rw [← hJ e, ← map_mul]
      have hmul : k e * F (ratio a b c d) = k f := by
        rw [← hF e, ← map_mul, he, hF]
      rw [hmul, hJ f, hJ e, ← map_mul, he]
  exact { F' with
    invFun := J
    left_inv := RingHom.congr_fun h₂
    right_inv := RingHom.congr_fun h₁ }

private abbrev awaySpec (x : D) := Spec (CommRingCat.of (Localization.Away x))
private abbrev awayIn (x : D) : awaySpec x ⟶ Spec (CommRingCat.of D) :=
  Spec.map (CommRingCat.ofHom (algebraMap D (Localization.Away x)))

private abbrev ratioAwayIn (a b c d e : D) :
    awaySpec (ratioBase a b c d e) ⟶ ratioSpec a b c d :=
  awayIn (ratioBase a b c d e)

private lemma ratio_left_range (a b c d : D) {e f : D}
    (he' : ratioBase b a d c f * ratio b a d c = ratioBase b a d c e) :
    (ratioToBase a b c d) ⁻¹ᵁ (awayIn e).opensRange =
      (ratioAwayIn a b c d e ≫ ratioIncl a b c d false).opensRange := by
  let j := ratioAwayIn a b c d e
  have hj : j.opensRange = PrimeSpectrum.basicOpen (ratioBase a b c d e) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (RatioRing a b c d))
      (ratioBase a b c d e)
  rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of D) e]
  ext x
  constructor
  · intro hx
    obtain ⟨k, y, rfl⟩ := ratioIncl_covers a b c d x
    cases k
    · have hy : y ∈ j.opensRange := by
        rw [hj]
        change e ∉ (((ratioIncl a b c d false ≫ ratioToBase a b c d) y).asIdeal) at hx
        rw [ratioIncl_toBase_false] at hx
        exact hx
      obtain ⟨w, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
      exact ⟨w, rfl⟩
    · have hy : ratioBase b a d c e ∉ y.asIdeal := by
        change e ∉ (((ratioIncl a b c d true ≫ ratioToBase a b c d) y).asIdeal) at hx
        rw [ratioIncl_toBase_true] at hx
        exact hx
      have hy' : ratio b a d c ∉ y.asIdeal := fun h =>
        hy (he' ▸ Ideal.mul_mem_left _ _ h)
      have hm : y ∈ (overlapIn b a d c).opensRange := by
        rw [Scheme.Hom.opensRange_localizationAway
          (R := CommRingCat.of (RatioRing b a d c)) (ratio b a d c)]
        exact hy'
      obtain ⟨v, rfl⟩ := Scheme.Hom.mem_opensRange.mp hm
      let w := (overlapSwap a b c d).inv v
      have hw : ratioIncl a b c d false (overlapIn a b c d w) =
          ratioIncl a b c d true (overlapIn b a d c v) := by
        change (overlapIn a b c d ≫ ratioIncl a b c d false) w = _
        rw [ratioIncl_glue]
        change ratioIncl a b c d true (overlapIn b a d c
          (((overlapSwap a b c d).inv ≫ (overlapSwap a b c d).hom) v)) = _
        simp
      rw [← hw] at hx ⊢
      have hz : overlapIn a b c d w ∈ j.opensRange := by
        rw [hj]
        change e ∉ (((ratioIncl a b c d false ≫ ratioToBase a b c d)
          (overlapIn a b c d w)).asIdeal) at hx
        rw [ratioIncl_toBase_false] at hx
        exact hx
      obtain ⟨v', hv'⟩ := Scheme.Hom.mem_opensRange.mp hz
      exact ⟨v', congrArg (ratioIncl a b c d false) hv'⟩
  · rintro ⟨y, rfl⟩
    change (j ≫ ratioIncl a b c d false ≫ ratioToBase a b c d) y ∈ PrimeSpectrum.basicOpen e
    rw [ratioIncl_toBase_false]
    change (ratioChartToBase a b c d (j y)) ∈ PrimeSpectrum.basicOpen e
    change ratioBase a b c d e ∉ (j y).asIdeal
    have hm : j y ∈ j.opensRange := ⟨y, rfl⟩
    rwa [hj] at hm

private lemma spec_away_triangle {R A K L : Type u} [CommRing R] [CommRing A]
    [CommRing K] [CommRing L] (j : R →+* A) (l : A →+* L) (k : R →+* K)
    (E : L ≃+* K) (hE : ∀ z, E (l (j z)) = k z) :
    Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom j) =
      (Scheme.Spec.mapIso E.toCommRingCatIso.op).inv ≫ Spec.map (CommRingCat.ofHom k) := by
  change Spec.map (CommRingCat.ofHom l) ≫ Spec.map (CommRingCat.ofHom j) =
    Spec.map (CommRingCat.ofHom E.symm.toRingHom) ≫ Spec.map (CommRingCat.ofHom k)
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext z
  exact E.injective ((hE z).trans (E.apply_symm_apply (k z)).symm)

private lemma ratioAwayEquiv_base (a b c d : D) {e f : D}
    (F : RatioRing a b c d →+* Localization.Away e)
    (hF : ∀ z, F (ratioBase a b c d z) = algebraMap _ _ z)
    (he : ratioBase a b c d e * ratio a b c d = ratioBase a b c d f) (z : D) :
    ratioAwayEquiv F hF he (algebraMap _ _ (ratioBase a b c d z)) = algebraMap _ _ z := by
  change IsLocalization.Away.lift (ratioBase a b c d e) (g := F)
    ((hF e).symm ▸ IsLocalization.Away.algebraMap_isUnit e)
    (algebraMap _ _ (ratioBase a b c d z)) = _
  rw [IsLocalization.Away.lift_eq, hF]

set_option maxHeartbeats 1400000 in
private lemma ratio_isPullback_away (a b c d : D) {e f : D}
    (F : RatioRing a b c d →+* Localization.Away e)
    (hF : ∀ z, F (ratioBase a b c d z) = algebraMap _ _ z)
    (he : ratioBase a b c d e * ratio a b c d = ratioBase a b c d f)
    (he' : ratioBase b a d c f * ratio b a d c = ratioBase b a d c e) :
    ∃ (g : awaySpec (ratioBase a b c d e) ⟶ awaySpec e), IsIso g ∧
      IsPullback g (ratioAwayIn a b c d e ≫ ratioIncl a b c d false)
        (awayIn e) (ratioToBase a b c d) := by
  let E : Localization.Away (ratioBase a b c d e) ≃+* Localization.Away e :=
    ratioAwayEquiv F hF he
  let g : awaySpec (ratioBase a b c d e) ⟶ awaySpec e :=
    (Scheme.Spec.mapIso E.toCommRingCatIso.op).inv
  have hRange := ratio_left_range a b c d he'
  have htri : ratioAwayIn a b c d e ≫ ratioChartToBase a b c d = g ≫ awayIn e :=
    spec_away_triangle (ratioBase a b c d) (algebraMap _ _) (algebraMap _ _) E
      (ratioAwayEquiv_base a b c d F hF he)
  refine ⟨g, inferInstance, IsOpenImmersion.isPullback _ _ _ _ ?_ hRange⟩
  rw [Category.assoc, ratioIncl_toBase_false]
  exact htri


private lemma ratio_right_range (a b c d : D) {e f : D}
    (he' : ratioBase a b c d f * ratio a b c d = ratioBase a b c d e) :
    (ratioToBase a b c d) ⁻¹ᵁ (awayIn e).opensRange =
      (ratioAwayIn b a d c e ≫ ratioIncl a b c d true).opensRange := by
  let j := ratioAwayIn b a d c e
  have hj : j.opensRange = PrimeSpectrum.basicOpen (ratioBase b a d c e) :=
    Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (RatioRing b a d c))
      (ratioBase b a d c e)
  rw [Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of D) e]
  ext x
  constructor
  · intro hx
    obtain ⟨k, y, rfl⟩ := ratioIncl_covers a b c d x
    cases k
    · have hy : ratioBase a b c d e ∉ y.asIdeal := by
        change e ∉ (((ratioIncl a b c d false ≫ ratioToBase a b c d) y).asIdeal) at hx
        rw [ratioIncl_toBase_false] at hx
        exact hx
      have hy' : ratio a b c d ∉ y.asIdeal := fun h =>
        hy (he' ▸ Ideal.mul_mem_left _ _ h)
      have hm : y ∈ (overlapIn a b c d).opensRange := by
        rw [Scheme.Hom.opensRange_localizationAway
          (R := CommRingCat.of (RatioRing a b c d)) (ratio a b c d)]
        exact hy'
      obtain ⟨v, rfl⟩ := Scheme.Hom.mem_opensRange.mp hm
      let w := (overlapSwap b a d c).inv v
      have hw : ratioIncl a b c d true (overlapIn b a d c w) =
          ratioIncl a b c d false (overlapIn a b c d v) := by
        change (overlapIn b a d c ≫ ratioIncl a b c d true) w = _
        rw [ratioIncl_glue_rev]
        change ratioIncl a b c d false (overlapIn a b c d
          (((overlapSwap b a d c).inv ≫ (overlapSwap b a d c).hom) v)) = _
        simp
      rw [← hw] at hx ⊢
      have hz : overlapIn b a d c w ∈ j.opensRange := by
        rw [hj]
        change e ∉ (((ratioIncl a b c d true ≫ ratioToBase a b c d)
          (overlapIn b a d c w)).asIdeal) at hx
        rw [ratioIncl_toBase_true] at hx
        exact hx
      obtain ⟨v', hv'⟩ := Scheme.Hom.mem_opensRange.mp hz
      exact ⟨v', congrArg (ratioIncl a b c d true) hv'⟩
    · have hy : y ∈ j.opensRange := by
        rw [hj]
        change e ∉ (((ratioIncl a b c d true ≫ ratioToBase a b c d) y).asIdeal) at hx
        rw [ratioIncl_toBase_true] at hx
        exact hx
      obtain ⟨w, rfl⟩ := Scheme.Hom.mem_opensRange.mp hy
      exact ⟨w, rfl⟩
  · rintro ⟨y, rfl⟩
    change (j ≫ ratioIncl a b c d true ≫ ratioToBase a b c d) y ∈ PrimeSpectrum.basicOpen e
    rw [ratioIncl_toBase_true]
    change (ratioChartToBase b a d c (j y)) ∈ PrimeSpectrum.basicOpen e
    change ratioBase b a d c e ∉ (j y).asIdeal
    have hm : j y ∈ j.opensRange := ⟨y, rfl⟩
    rwa [hj] at hm

set_option maxHeartbeats 1400000 in
private lemma ratio_isPullback_away_right (a b c d : D) {e f : D}
    (F : RatioRing b a d c →+* Localization.Away e)
    (hF : ∀ z, F (ratioBase b a d c z) = algebraMap _ _ z)
    (he : ratioBase b a d c e * ratio b a d c = ratioBase b a d c f)
    (he' : ratioBase a b c d f * ratio a b c d = ratioBase a b c d e) :
    ∃ (g : awaySpec (ratioBase b a d c e) ⟶ awaySpec e), IsIso g ∧
      IsPullback g (ratioAwayIn b a d c e ≫ ratioIncl a b c d true)
        (awayIn e) (ratioToBase a b c d) := by
  let E : Localization.Away (ratioBase b a d c e) ≃+* Localization.Away e :=
    ratioAwayEquiv F hF he
  let g : awaySpec (ratioBase b a d c e) ⟶ awaySpec e :=
    (Scheme.Spec.mapIso E.toCommRingCatIso.op).inv
  have hRange := ratio_right_range a b c d he'
  have htri : ratioAwayIn b a d c e ≫ ratioChartToBase b a d c = g ≫ awayIn e :=
    spec_away_triangle (ratioBase b a d c) (algebraMap _ _) (algebraMap _ _) E
      (ratioAwayEquiv_base b a d c F hF he)
  refine ⟨g, inferInstance, IsOpenImmersion.isPullback _ _ _ _ ?_ hRange⟩
  rw [Category.assoc, ratioIncl_toBase_true]
  exact htri


private lemma isIso_pullback_of_localIso {X Y Z A B : Scheme.{u}}
    {p : X ⟶ Y} {i : Z ⟶ Y} {g : A ⟶ Z} {j : A ⟶ X}
    (h : IsPullback g j i p) [IsIso g] {k : B ⟶ Z} {T : Scheme.{u}}
    {f : T ⟶ B} {l : T ⟶ X} (h' : IsPullback f l (k ≫ i) p) :
    IsIso f := by
  have ht : IsPullback (pullback.snd g k) (pullback.fst g k ≫ j) (k ≫ i) p :=
    (IsPullback.of_hasPullback g k).flip.paste_vert h
  rw [← ht.isoIsPullback_inv_fst _ _ h']
  infer_instance

private lemma isIso_restrict_of_two {X Y : Scheme.{u}} (p : X ⟶ Y) (U : Y.Opens)
    {V : Bool → Scheme.{u}} (i : ∀ k, V k ⟶ Y) [∀ k, IsOpenImmersion (i k)]
    (hU : ∀ y ∈ U, ∃ k, y ∈ (i k).opensRange)
    (h : ∀ k, ∃ (A : Scheme.{u}) (g : A ⟶ V k) (j : A ⟶ X),
      IsIso g ∧ IsPullback g j (i k) p) :
    IsIso (p ∣_ U) := by
  change (MorphismProperty.isomorphisms _) _
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro y
  obtain ⟨k, hk⟩ := hU y.val y.property
  let J := U.ι ⁻¹ᵁ (i k).opensRange
  refine ⟨J, hk, ?_⟩
  let j := J.ι ≫ U.ι
  have hj : Set.range j ⊆ Set.range (i k) := by
    rintro _ ⟨x, rfl⟩
    exact x.property
  let K := IsOpenImmersion.lift (i k) j hj
  have hK : K ≫ i k = j := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨A, g, h', hg, hpb⟩ := h k
  letI : IsIso g := hg
  have hp := (isPullback_morphismRestrict (p ∣_ U) J).paste_vert
    (isPullback_morphismRestrict p U)
  change IsIso _
  have hp' : IsPullback (p ∣_ U ∣_ J) _ j p := hp
  rw [← hK] at hp'
  exact isIso_pullback_of_localIso hpb hp'

end

noncomputable section
section
variable {k : Type u} [Field k]
local instance : CommRing (ChartRing k) :=
  @Polynomial.commRing k[X][X] (@Polynomial.commRing k[X] Polynomial.commRing)

private abbrev doubleBase {k : Type u} [Field k] : (BaseRing k)[X] →+* DoubleRing k :=
  AdjoinRoot.of (coverPolynomial (finiteChartRhs k))

private abbrev doubleGround {k : Type u} [Field k] : k →+* DoubleRing k :=
  doubleBase.comp (C.comp (C.comp C))

private abbrev doubleS {k : Type u} [Field k] : DoubleRing k :=
  doubleBase (C (C X))

private abbrev doubleT {k : Type u} [Field k] : DoubleRing k :=
  doubleBase (C X)

private abbrev doubleZ {k : Type u} [Field k] : DoubleRing k := doubleBase X

private abbrev doubleX {k : Type u} [Field k] : DoubleRing k :=
  AdjoinRoot.root (coverPolynomial (finiteChartRhs k))

private abbrev doubleD {k : Type u} [Field k] : DoubleRing k := doubleZ ^ 2 - 1

private abbrev doubleU {k : Type u} [Field k] : DoubleRing k := doubleD + doubleX
private abbrev doubleV {k : Type u} [Field k] : DoubleRing k := doubleD - doubleX

private lemma doubleHom_ext {T : Type u} [CommRing T] {f g : DoubleRing k →+* T}
    (hK : ∀ a, f (doubleGround a) = g (doubleGround a))
    (hS : f doubleS = g doubleS) (hT : f doubleT = g doubleT)
    (hZ : f doubleZ = g doubleZ) (hX : f doubleX = g doubleX) : f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · have h : (f.comp doubleBase).comp C = (g.comp doubleBase).comp C := by
        apply Polynomial.ringHom_ext
        · have h : ((f.comp doubleBase).comp C).comp C =
              ((g.comp doubleBase).comp C).comp C := Polynomial.ringHom_ext hK hS
          exact RingHom.congr_fun h
        · exact hT
      exact RingHom.congr_fun h
    · exact hZ
  · exact hX

private lemma positiveMap_s : positiveMap (k := k) doubleS = chartS := by
  unfold positiveMap
  rw [liftDouble_of, eval₂_C, liftBase_s]

private lemma positiveMap_t : positiveMap (k := k) doubleT =
    chartB * (2 * chartD - chartS * chartB) := by
  unfold positiveMap
  rw [liftDouble_of, eval₂_C, liftBase_t]

private lemma positiveMap_z : positiveMap (k := k) doubleZ = chartZ := by
  unfold positiveMap
  rw [liftDouble_of, eval₂_X]

private lemma positiveMap_x : positiveMap (k := k) doubleX = chartS * chartB - chartD := by
  unfold positiveMap
  rw [liftDouble_root]

private lemma positiveMap_ground (a : k) : positiveMap (doubleGround a) = chartGround a := by
  unfold positiveMap
  change liftDouble _ _ _ _ _ _ (doubleBase (C (C (C a)))) = chartGround a
  rw [liftDouble_of, eval₂_C]
  exact (eval₂_C _ _).trans (eval₂_C _ _)

private abbrev PositiveIncidence (k : Type u) [Field k] :=
  RatioRing (D := DoubleRing k) doubleS doubleU doubleV doubleT

private abbrev positiveBase (k : Type u) [Field k] :
    DoubleRing k →+* PositiveIncidence k := ratioBase _ _ _ _

private abbrev positiveRatio (k : Type u) [Field k] : PositiveIncidence k := ratio _ _ _ _

private def positiveToChart : PositiveIncidence k →+* ChartRing k :=
  ratioLift _ _ _ _ positiveMap chartB
    (by
      change positiveMap doubleS * chartB = positiveMap (doubleD + doubleX)
      simp only [map_add, map_sub, map_pow, map_one, positiveMap_s, positiveMap_z, positiveMap_x]
      ring)
    (by
      change positiveMap (doubleD - doubleX) * chartB = positiveMap doubleT
      simp only [map_sub, map_pow, map_one, positiveMap_z, positiveMap_x, positiveMap_t]
      ring)

private lemma positiveToChart_base (p : DoubleRing k) :
    positiveToChart (positiveBase k p) = positiveMap p := by
  unfold positiveToChart
  exact ratioLift_base _ _ _ _ _ _ _ _ _

private lemma positiveToChart_ratio : positiveToChart (positiveRatio k) = chartB := by
  unfold positiveToChart
  exact ratioLift_ratio _ _ _ _ _ _ _ _

private def chartToPositive : ChartRing k →+* PositiveIncidence k :=
  eval₂RingHom
    (eval₂RingHom (eval₂RingHom ((positiveBase k).comp doubleGround) (positiveBase k doubleZ))
      (positiveBase k doubleS)) (positiveRatio k)

private lemma chartToPositive_b : chartToPositive (k := k) chartB = positiveRatio k :=
  eval₂_X _ _

private lemma chartToPositive_s : chartToPositive (k := k) chartS = positiveBase k doubleS :=
  (eval₂_C _ _).trans (eval₂_X _ _)

private lemma chartToPositive_z : chartToPositive (k := k) chartZ = positiveBase k doubleZ :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_X _ _))

private lemma chartToPositive_ground (a : k) :
    chartToPositive (chartGround a) = positiveBase k (doubleGround a) :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_C _ _))

private lemma chartToPositive_d : chartToPositive (k := k) chartD = positiveBase k doubleD := by
  change chartToPositive (chartZ ^ 2 - 1) = positiveBase k (doubleZ ^ 2 - 1)
  rw [map_sub, map_pow, map_one, chartToPositive_z, map_sub, map_pow, map_one]

private lemma positive_inverse_on_base :
    chartToPositive.comp positiveMap = positiveBase k := by
  apply doubleHom_ext
  · intro a
    change chartToPositive (positiveMap (doubleGround a)) = positiveBase k (doubleGround a)
    rw [positiveMap_ground, chartToPositive_ground]
  · simp only [RingHom.comp_apply, positiveMap_s, chartToPositive_s]
  · change chartToPositive (positiveMap doubleT) = positiveBase k doubleT
    rw [positiveMap_t, map_mul, map_sub, map_mul, map_mul, map_ofNat, chartToPositive_b,
      chartToPositive_s, chartToPositive_d]
    have h₁ : positiveBase k doubleS * positiveRatio k = positiveBase k doubleU :=
      ratio_eq_left doubleS doubleU doubleV doubleT
    have h₂ : positiveBase k doubleV * positiveRatio k = positiveBase k doubleT :=
      ratio_eq_right doubleS doubleU doubleV doubleT
    rw [h₁, ← h₂]
    change _ = positiveBase k (doubleD - doubleX) * positiveRatio k
    simp only [map_sub, map_add, map_pow, map_one]
    ring
  · simp only [RingHom.comp_apply, positiveMap_z, chartToPositive_z]
  · change chartToPositive (positiveMap doubleX) = positiveBase k doubleX
    rw [positiveMap_x, map_sub, map_mul, chartToPositive_s, chartToPositive_b,
      chartToPositive_d]
    have h₁ : positiveBase k doubleS * positiveRatio k = positiveBase k doubleU :=
      ratio_eq_left doubleS doubleU doubleV doubleT
    rw [h₁]
    change positiveBase k (doubleD + doubleX) - positiveBase k doubleD = _
    rw [map_add, add_sub_cancel_left]

private lemma positive_left_inverse :
    chartToPositive.comp positiveToChart = RingHom.id (PositiveIncidence k) := by
  apply ratioHom_ext
  · intro p
    simpa only [RingHom.comp_apply, RingHom.id_apply, positiveToChart_base] using
      RingHom.congr_fun (positive_inverse_on_base (k := k)) p
  · simp only [RingHom.comp_apply, RingHom.id_apply, positiveToChart_ratio, chartToPositive_b]

private lemma positive_right_inverse :
    positiveToChart.comp chartToPositive = RingHom.id (ChartRing k) := by
  apply Polynomial.ringHom_ext
  · have h : (positiveToChart.comp chartToPositive).comp C =
        (RingHom.id (ChartRing k)).comp C := by
      apply Polynomial.ringHom_ext
      · have h : ((positiveToChart.comp chartToPositive).comp C).comp C =
            ((RingHom.id (ChartRing k)).comp C).comp C := by
          apply Polynomial.ringHom_ext
          · intro a
            change positiveToChart (chartToPositive (chartGround a)) = chartGround a
            rw [chartToPositive_ground, positiveToChart_base, positiveMap_ground]
          · change positiveToChart (chartToPositive chartZ) = chartZ
            rw [chartToPositive_z, positiveToChart_base, positiveMap_z]
        exact RingHom.congr_fun h
      · change positiveToChart (chartToPositive chartS) = chartS
        rw [chartToPositive_s, positiveToChart_base, positiveMap_s]
    exact RingHom.congr_fun h
  · change positiveToChart (chartToPositive chartB) = chartB
    rw [chartToPositive_b, positiveToChart_ratio]

private def positiveChartEquiv : PositiveIncidence k ≃+* ChartRing k :=
  { positiveToChart with
    invFun := chartToPositive
    left_inv := RingHom.congr_fun positive_left_inverse
    right_inv := RingHom.congr_fun positive_right_inverse }


end

section
variable {k : Type u} [Field k] [CharZero k]

private abbrev DoubleSpec (k : Type u) [Field k] := Spec (CommRingCat.of (DoubleRing k))

private lemma ground_two_unit : IsUnit (2 : k) := by
  exact isUnit_iff_ne_zero.mpr (by norm_num)

private lemma double_two_unit : IsUnit (2 : (DoubleRing k)) := by
  simpa only [map_ofNat] using (ground_two_unit (k := k)).map doubleGround

set_option maxHeartbeats 1000000 in
private lemma double_square : (doubleX : DoubleRing k) ^ 2 = doubleD ^ 2 - doubleS * doubleT := by
  have h := AdjoinRoot.eval₂_root (coverPolynomial (finiteChartRhs k))
  rw [eval_coverPolynomial] at h
  change (doubleX : DoubleRing k) ^ 2 -
    doubleBase ((X ^ 2 - 1) ^ 2 - C ((C X : BaseRing k) * X)) = 0 at h
  let j : (BaseRing k)[X] →+* DoubleRing k := doubleBase
  have he : (doubleX : DoubleRing k) ^ 2 = j ((X ^ 2 - 1) ^ 2 - C ((C X : BaseRing k) * X)) :=
    sub_eq_zero.mp h
  have hj : j (C ((C X : BaseRing k) * X)) = doubleS * doubleT := by
    rw [map_mul C, map_mul j]
  rwa [map_sub j, map_pow j, map_sub j, map_pow j, map_one j, hj] at he

private lemma double_det : (doubleS : DoubleRing k) * doubleT = doubleU * doubleV := by
  unfold doubleU doubleV
  linear_combination (double_square (k := k))

private abbrev DoubleResolution (k : Type u) [Field k] := ratioScheme (doubleS (k := k)) doubleU doubleV doubleT

private abbrev doubleResolution : (DoubleResolution k) ⟶ (DoubleSpec k) :=
  ratioToBase doubleS doubleU doubleV doubleT

private def ratioToAwayLower {D : Type u} [CommRing D] (a b c d : D) (h : a * d = b * c) :
    RatioRing a b c d →+* Localization.Away c :=
  let j : D →+* Localization.Away c := algebraMap _ _
  let v : Localization.Away c := IsLocalization.Away.invSelf c
  have hv : j c * v = 1 := IsLocalization.Away.mul_invSelf c
  ratioLift a b c d j (j d * v)
    (by calc
      j a * (j d * v) = j (a * d) * v := by rw [map_mul, mul_assoc]
      _ = j b := by rw [h, map_mul, mul_assoc, hv, mul_one])
    (by calc
      j c * (j d * v) = j d * (j c * v) := by ac_rfl
      _ = j d := by rw [hv, mul_one])

private lemma doubleResolution_local (U : (DoubleSpec k).Opens)
    (h : ∀ x ∈ U, doubleU ∉ x.asIdeal ∨ doubleV ∉ x.asIdeal) :
    IsIso (doubleResolution ∣_ U) := by
  let r : Bool → (DoubleRing k) := fun k => if k then doubleU else doubleV
  let i (b : Bool) := awayIn (r b)
  letI (b : Bool) : IsOpenImmersion (i b) :=
    Scheme.isOpenImmersion_SpecMap_localizationAway (R := CommRingCat.of (DoubleRing k)) (r b)
  apply isIso_restrict_of_two doubleResolution U i
  · intro x hx
    rcases h x hx with h₁ | h₂
    · refine ⟨true, ?_⟩
      rw [show (i true).opensRange = PrimeSpectrum.basicOpen doubleU from
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (DoubleRing k)) doubleU]
      exact h₁
    · refine ⟨false, ?_⟩
      rw [show (i false).opensRange = PrimeSpectrum.basicOpen doubleV from
        Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (DoubleRing k)) doubleV]
      exact h₂
  · intro b
    cases b
    · let F := ratioToAwayLower (doubleS (k := k)) doubleU doubleV doubleT double_det
      have hf z : F (positiveBase k z) = algebraMap _ _ z := by
        unfold F ratioToAwayLower
        exact ratioLift_base _ _ _ _ _ _ _ _ _
      obtain ⟨g, hg, hp⟩ := ratio_isPullback_away doubleS doubleU doubleV doubleT F hf
        (ratio_eq_right doubleS doubleU doubleV doubleT)
        (ratio_eq_right doubleU doubleS doubleT doubleV)
      exact ⟨_, g, _, hg, hp⟩
    · let det' : (doubleU : DoubleRing k) * doubleV = doubleS * doubleT := double_det.symm
      let F := ratioToAwayLeft doubleU doubleS doubleT doubleV det'
      have hf z : F (ratioBase doubleU doubleS doubleT doubleV z) = algebraMap _ _ z := by
        unfold F ratioToAwayLeft
        exact ratioLift_base _ _ _ _ _ _ _ _ _
      obtain ⟨g, hg, hp⟩ := ratio_isPullback_away_right doubleS doubleU doubleV doubleT F hf
        (ratio_eq_left doubleU doubleS doubleT doubleV)
        (ratio_eq_left doubleS doubleU doubleV doubleT)
      exact ⟨_, g, _, hg, hp⟩

private abbrev nodeNeighborhood : Bool → (DoubleSpec k).Opens
  | false => PrimeSpectrum.basicOpen (doubleZ + 1)
  | true => PrimeSpectrum.basicOpen (doubleZ - 1)

private lemma nodeNeighborhood_cover : ⨆ b, (nodeNeighborhood (k := k)) b = ⊤ := by
  apply top_unique
  intro x _
  rw [TopologicalSpace.Opens.mem_iSup]
  by_cases hp : doubleZ + 1 ∈ x.asIdeal
  · refine ⟨true, ?_⟩
    intro hn
    have ht : (2 : (DoubleRing k)) ∈ x.asIdeal := by
      convert x.asIdeal.sub_mem hp hn using 1 <;> ring
    exact x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem ht double_two_unit)
  · exact ⟨false, hp⟩

private lemma doubleD_not_mem (x : (DoubleSpec k))
    (h : x ∈ (nodeNeighborhood (k := k)) false ⊓ (nodeNeighborhood (k := k)) true) :
    doubleD ∉ x.asIdeal := by
  have e : (doubleD : DoubleRing k) = (doubleZ + 1) * (doubleZ - 1) := by
    unfold doubleD
    ring
  rw [e]
  intro hm
  rcases x.isPrime.mem_or_mem hm with hp | hn
  · exact h.1 hp
  · exact h.2 hn

private lemma doubleU_or_doubleV (x : (DoubleSpec k)) (h : doubleD ∉ x.asIdeal) :
    doubleU ∉ x.asIdeal ∨ doubleV ∉ x.asIdeal := by
  by_contra! he
  apply h
  have ht : 2 * doubleD ∈ x.asIdeal := by
    convert x.asIdeal.add_mem he.1 he.2 using 1 <;> unfold doubleU doubleV <;> ring
  exact (x.isPrime.mem_or_mem ht).resolve_left (fun h₂ => x.isPrime.ne_top (x.asIdeal.eq_top_of_isUnit_mem h₂ double_two_unit))

private abbrev doubleNegate : (DoubleRing k) →+* (DoubleRing k) :=
  coverNegate (finiteChartRhs k) (finiteCoverRhs_even _ _)

private lemma doubleNegate_squared : (doubleNegate (k := k)).comp (doubleNegate (k := k)) = RingHom.id _ :=
  RingHom.ext (coverNegate_involutive _ _)

private lemma doubleNegate_z : (doubleNegate (k := k)) doubleZ = -doubleZ := by
  change coverNegate _ _ (AdjoinRoot.of _ X) = -AdjoinRoot.of _ X
  rw [coverNegate_of]
  change AdjoinRoot.of (coverPolynomial (finiteChartRhs k)) (X.comp (-X)) = _
  rw [X_comp, map_neg]

private lemma doubleNegate_ground (a : k) : (doubleNegate (k := k)) (doubleGround a) = doubleGround a := by
  change coverNegate _ _ (AdjoinRoot.of _ (C (C (C a)))) = _
  rw [coverNegate_of]
  change AdjoinRoot.of _ ((C (C (C a))).comp (-X)) = AdjoinRoot.of _ (C (C (C a)))
  rw [C_comp]

private abbrev doubleSwitch : (DoubleSpec k) ⟶ (DoubleSpec k) :=
  Spec.map (CommRingCat.ofHom (doubleNegate (k := k)))

private lemma doubleSwitch_square : (doubleSwitch (k := k)) ≫ (doubleSwitch (k := k)) = 𝟙 _ := by
  change Spec.map (CommRingCat.ofHom (doubleNegate (k := k))) ≫ Spec.map (CommRingCat.ofHom (doubleNegate (k := k))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, doubleNegate_squared]
  exact Scheme.Spec.map_id _

private instance doubleSwitch_iso : IsIso (doubleSwitch (k := k)) :=
  ⟨⟨(doubleSwitch (k := k)), doubleSwitch_square, doubleSwitch_square⟩⟩

private lemma nodeNeighborhood_switch (b : Bool) :
    (doubleSwitch (k := k)) ⁻¹ᵁ (nodeNeighborhood (k := k)) b = (nodeNeighborhood (k := k)) (!b) := by
  ext x
  cases b
  · change (doubleNegate (k := k)) (doubleZ + 1) ∉ x.asIdeal ↔ doubleZ - 1 ∉ x.asIdeal
    rw [map_add, doubleNegate_z, map_one, show -doubleZ + 1 = -(doubleZ - 1) by ring]
    exact not_congr (x.asIdeal.neg_mem_iff)
  · change (doubleNegate (k := k)) (doubleZ - 1) ∉ x.asIdeal ↔ doubleZ + 1 ∉ x.asIdeal
    rw [map_sub, doubleNegate_z, map_one, show -doubleZ - 1 = -(doubleZ + 1) by ring]
    exact not_congr (x.asIdeal.neg_mem_iff)

end

end


noncomputable section

section ChartAction

variable {k : Type u} [Field k] [CharZero k]

local instance : CommRing (ChartRing k) :=
  @Polynomial.commRing k[X][X] (@Polynomial.commRing k[X] Polynomial.commRing)

private def chartFlip : ChartRing k →+* ChartRing k :=
  eval₂RingHom
    (eval₂RingHom (eval₂RingHom chartGround (-chartZ)) chartS)
    (-chartB)

private lemma chartFlip_b : chartFlip (k := k) chartB = -chartB := eval₂_X _ _
private lemma chartFlip_s : chartFlip (k := k) chartS = chartS := (eval₂_C _ _).trans (eval₂_X _ _)
private lemma chartFlip_z : chartFlip (k := k) chartZ = -chartZ :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_X _ _))
private lemma chartFlip_C (a : k) : chartFlip (chartGround a) = chartGround a :=
  (eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_C _ _))

private lemma chartHom_ext {L : Type u} [CommRing L] {f g : ChartRing k →+* L}
    (hC : ∀ a, f (chartGround a) = g (chartGround a))
    (hz : f chartZ = g chartZ) (hs : f chartS = g chartS) (hb : f chartB = g chartB) :
    f = g := by
  apply Polynomial.ringHom_ext
  · have h : f.comp C = g.comp C := by
      apply Polynomial.ringHom_ext
      · have h : (f.comp C).comp C = (g.comp C).comp C := by
          apply Polynomial.ringHom_ext hC hz
        exact RingHom.congr_fun h
      · exact hs
    exact RingHom.congr_fun h
  · exact hb

private lemma chartFlip_squared : (chartFlip (k := k)).comp chartFlip = RingHom.id _ := by
  apply chartHom_ext
  · intro a
    change chartFlip (chartFlip (chartGround a)) = chartGround a
    rw [chartFlip_C, chartFlip_C]
  · simp only [RingHom.comp_apply, chartFlip_z, map_neg, neg_neg, RingHom.id_apply]
  · simp only [RingHom.comp_apply, chartFlip_s, RingHom.id_apply]
  · simp only [RingHom.comp_apply, chartFlip_b, map_neg, neg_neg, RingHom.id_apply]

private def chartFlipEquiv : ChartRing k ≃+* ChartRing k :=
  { chartFlip with
    invFun := chartFlip
    left_inv := RingHom.congr_fun chartFlip_squared
    right_inv := RingHom.congr_fun chartFlip_squared }

private lemma chartFlip_d : chartFlip (k := k) chartD = chartD := by
  change chartFlip (chartZ ^ 2 - 1) = chartZ ^ 2 - 1
  rw [map_sub, map_pow, map_one, chartFlip_z, even_two.neg_pow]

private lemma doubleNegate_s : doubleNegate (k := k) doubleS = doubleS := by
  change coverNegate _ _ (AdjoinRoot.of _ (C (C X))) = _
  rw [coverNegate_of]
  change AdjoinRoot.of _ ((C (C X)).comp (-X)) = AdjoinRoot.of _ (C (C X))
  rw [C_comp]

private lemma doubleNegate_t : doubleNegate (k := k) doubleT = doubleT := by
  change coverNegate _ _ (AdjoinRoot.of _ (C X)) = _
  rw [coverNegate_of]
  change AdjoinRoot.of _ ((C X).comp (-X)) = AdjoinRoot.of _ (C X)
  rw [C_comp]

private lemma doubleNegate_x : doubleNegate (k := k) doubleX = -doubleX := coverNegate_root _ _

private lemma negativeMap_on_ground (a : k) : negativeMap (doubleGround a) = chartGround a :=
  (liftDouble_of _ _ _ _ _ _ _).trans ((eval₂_C _ _).trans ((eval₂_C _ _).trans (eval₂_C _ _)))

private lemma negativeMap_on_s : negativeMap (k := k) doubleS = chartS :=
  (liftDouble_of _ _ _ _ _ _ _).trans ((eval₂_C _ _).trans (liftBase_s _ _ _))

private lemma negativeMap_on_t : negativeMap (k := k) doubleT =
    -chartB * (2 * chartD + chartS * chartB) :=
  (liftDouble_of _ _ _ _ _ _ _).trans ((eval₂_C _ _).trans (liftBase_t _ _ _))

private lemma negativeMap_on_z : negativeMap (k := k) doubleZ = chartZ :=
  (liftDouble_of _ _ _ _ _ _ _).trans (eval₂_X _ _)

private lemma negativeMap_on_x : negativeMap (k := k) doubleX = chartS * chartB + chartD :=
  liftDouble_root _ _ _ _ _ _

private lemma negativeMap_eq : negativeMap (k := k) = chartFlip.comp (positiveMap.comp doubleNegate) := by
  apply doubleHom_ext
  · intro a
    change negativeMap (doubleGround a) = chartFlip (positiveMap (doubleNegate (doubleGround a)))
    rw [negativeMap_on_ground, doubleNegate_ground, positiveMap_ground, chartFlip_C]
  · simp only [RingHom.comp_apply, negativeMap_on_s, doubleNegate_s, positiveMap_s, chartFlip_s]
  · simp only [RingHom.comp_apply, negativeMap_on_t, doubleNegate_t, positiveMap_t, map_mul,
      map_sub, map_ofNat, chartFlip_b, chartFlip_s, chartFlip_d, mul_neg, sub_neg_eq_add, map_pow, map_one, chartFlip_z, even_two.neg_pow]
  · simp only [RingHom.comp_apply, negativeMap_on_z, doubleNegate_z, map_neg, positiveMap_z,
      chartFlip_z, neg_neg]
  · simp only [RingHom.comp_apply, negativeMap_on_x, doubleNegate_x, map_neg, positiveMap_x,
      map_mul, map_sub, chartFlip_s, chartFlip_b, chartFlip_d, map_pow, map_one, chartFlip_z, even_two.neg_pow]
    ring

end ChartAction

end

noncomputable section
namespace TwoGlue
variable {W : Scheme.{u}} {Y : Bool → Scheme.{u}} (i : ∀ k, W ⟶ Y k)
  [∀ k, IsOpenImmersion (i k)]

abbrev diagram := wideSpan W Y i

instance {a b : WidePushoutShape Bool} (f : a ⟶ b) :
    IsOpenImmersion ((diagram i).map f) := by
  change WidePushoutShape.Hom a b at f
  cases f with
  | id a =>
    change IsOpenImmersion (𝟙 ((diagram i).obj a))
    infer_instance
  | init b => exact ‹∀ k, IsOpenImmersion (i k)› b

abbrev glued : Scheme.{u} := colimit (diagram i)

def incl (b : Bool) : Y b ⟶ glued i := colimit.ι (diagram i) (some b)

instance (b : Bool) : IsOpenImmersion (incl i b) :=
  (Scheme.IsLocallyDirected.openCover (diagram i)).map_prop (some b)

def center : W ⟶ glued i := colimit.ι (diagram i) none

lemma incl_center (b : Bool) : i b ≫ incl i b = center i :=
  colimit.w (diagram i) (Hom.init b)

lemma hom_ext {X : Scheme.{u}} {f g : glued i ⟶ X}
    (h : ∀ b, incl i b ≫ f = incl i b ≫ g) : f = g := by
  apply colimit.hom_ext
  intro j
  cases j with
  | none =>
    change center i ≫ f = center i ≫ g
    rw [← incl_center i false, Category.assoc, Category.assoc, h false]
  | some b => exact h b

def desc {X : Scheme.{u}} (f : ∀ k, Y k ⟶ X)
    (hf : i false ≫ f false = i true ≫ f true) : glued i ⟶ X :=
  colimit.desc (diagram i) (mkCocone (i false ≫ f false) f (by
    intro j
    cases j
    · rfl
    · exact hf.symm))

lemma incl_desc {X : Scheme.{u}} (f : ∀ k, Y k ⟶ X)
    (hf : i false ≫ f false = i true ≫ f true) (b : Bool) :
    incl i b ≫ desc i f hf = f b := colimit.ι_desc _ _

lemma covers (x : glued i) : ∃ b y, incl i b y = x := by
  obtain ⟨j, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (diagram i) x
  cases j with
  | some b => exact ⟨b, y, hy⟩
  | none =>
    refine ⟨false, i false y, ?_⟩
    change (i false ≫ incl i false) y = x
    rw [incl_center]
    exact hy

lemma mem_other (b : Bool) (y : Y b) (h : y ∈ (i b).opensRange) :
    incl i b y ∈ (incl i (!b)).opensRange := by
  obtain ⟨w, rfl⟩ := Scheme.Hom.mem_opensRange.mp h
  refine ⟨i (!b) w, ?_⟩
  change (i (!b) ≫ incl i (!b)) w = (i b ≫ incl i b) w
  rw [incl_center, incl_center]

lemma mem_other_iff (b : Bool) (y : Y b) :
    incl i b y ∈ (incl i (!b)).opensRange ↔ y ∈ (i b).opensRange := by
  refine ⟨?_, mem_other i b y⟩
  rintro ⟨y', h⟩
  obtain ⟨j, a, a', w, hw, _⟩ :=
    (Scheme.IsLocallyDirected.ι_eq_ι_iff (diagram i)
      (i := some b) (j := some (!b)) (xi := y) (xj := y')).mp h.symm
  cases j with
  | none =>
    change WidePushoutShape.Hom none (some b) at a
    cases a
    exact ⟨w, hw⟩
  | some j =>
    change WidePushoutShape.Hom (some j) (some b) at a
    cases a
    change WidePushoutShape.Hom (some b) (some (!b)) at a'
    cases b <;> cases a'

abbrev cover : (glued i).OpenCover :=
  Scheme.Cover.mkOfCovers Bool Y (incl i) (covers i) (fun _ => inferInstance)

lemma localAtSource (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtSource P]
    {X : Scheme.{u}} (f : ∀ k, Y k ⟶ X) (hf : i false ≫ f false = i true ≫ f true)
    (h : ∀ k, P (f k)) : P (desc i f hf) := by
  apply IsZariskiLocalAtSource.of_openCover (cover i)
  intro k
  change Bool at k
  change P (incl i k ≫ desc i f hf)
  simpa only [incl_desc i f hf k] using h k

lemma restrictPullback {X : Scheme.{u}} (U : Bool → X.Opens)
    (f : ∀ b, Y b ⟶ X) (hf : i false ≫ f false = i true ≫ f true)
    (p : ∀ b, Y b ⟶ (U b).toScheme) (hp : ∀ b, f b = p b ≫ (U b).ι)
    (hinter : ∀ b y, f (!b) y ∈ U b → y ∈ (i (!b)).opensRange) (b : Bool) :
    IsPullback (p b) (incl i b) (U b).ι (desc i f hf) := by
  apply IsOpenImmersion.isPullback
  · exact (incl_desc i f hf b).trans (hp b)
  · rw [Scheme.Opens.opensRange_ι]
    ext x
    constructor
    · intro hx
      obtain ⟨j, y, rfl⟩ := covers i x
      by_cases h : j = b
      · subst j
        exact ⟨y, rfl⟩
      have hb : j = !b := by cases j <;> cases b <;> simp_all
      subst j
      have he : desc i f hf (incl i (!b) y) = f (!b) y :=
        congrArg (fun g : Y (!b) ⟶ X => g y) (incl_desc i f hf (!b))
      change desc i f hf (incl i (!b) y) ∈ U b at hx
      rw [he] at hx
      cases b
      · exact mem_other i true y (hinter false y hx)
      · exact mem_other i false y (hinter true y hx)
    · rintro ⟨y, rfl⟩
      change (incl i b ≫ desc i f hf) y ∈ U b
      rw [incl_desc, hp]
      exact (p b y).property

lemma localAtTarget (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    {X : Scheme.{u}} (U : Bool → X.Opens) (hU : ⨆ b, U b = ⊤)
    (f : ∀ b, Y b ⟶ X) (hf : i false ≫ f false = i true ≫ f true)
    (p : ∀ b, Y b ⟶ (U b).toScheme) (hp : ∀ b, f b = p b ≫ (U b).ι)
    (hinter : ∀ b y, f (!b) y ∈ U b → y ∈ (i (!b)).opensRange)
    (h : ∀ b, P (p b)) : P (desc i f hf) := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top U hU
  intro b
  have hpb := restrictPullback i U f hf p hp hinter b
  have hpb' := isPullback_morphismRestrict (desc i f hf) (U b)
  let e := hpb.isoIsPullback _ _ hpb'
  have he : e.inv ≫ p b = desc i f hf ∣_ U b := hpb.isoIsPullback_inv_fst _ _ hpb'
  rw [← he]
  exact (P.cancel_left_of_respectsIso _ _).mpr (h b)

end TwoGlue

namespace TwoGlue

variable {X : Scheme.{u}} {Y : Bool → Scheme.{u}} (U : Bool → X.Opens)
  (p : ∀ k, Y k ⟶ (U k).toScheme)

abbrev meet : X.Opens := U false ⊓ U true

def meetIn (k : Bool) : (meet U).toScheme ⟶ (U k).toScheme :=
  X.homOfLE (by cases k; exact inf_le_left; exact inf_le_right)

lemma meetIn_comp (k : Bool) : meetIn U k ≫ (U k).ι = (meet U).ι := by
  simp [meetIn]

instance meetIn_open (k : Bool) : IsOpenImmersion (meetIn U k) := by
  unfold meetIn
  infer_instance

variable [∀ k, IsIso (pullback.snd (p k) (meetIn U k))]

def overOverlap (k : Bool) : (meet U).toScheme ⟶ Y k :=
  inv (pullback.snd (p k) (meetIn U k)) ≫ pullback.fst (p k) (meetIn U k)

instance overOverlap_open (k : Bool) : IsOpenImmersion (overOverlap U p k) := by
  unfold overOverlap
  infer_instance

lemma overOverlap_comp (k : Bool) : overOverlap U p k ≫ p k = meetIn U k := by
  simp only [overOverlap, Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]

lemma overOverlap_comp_ι (k : Bool) :
    overOverlap U p k ≫ p k ≫ (U k).ι = (meet U).ι := by
  rw [← Category.assoc, overOverlap_comp, meetIn_comp]

private lemma overOverlap_range (k : Bool) (y : Y k) (h : (p k ≫ (U k).ι) y ∈ meet U) :
    y ∈ (overOverlap U p k).opensRange := by
  let x : (meet U).toScheme := ⟨(p k ≫ (U k).ι) y, h⟩
  have hx : meetIn U k x = p k y := by
    apply (U k).ι.injective
    exact congrArg (fun m : (meet U).toScheme ⟶ X => m x) (meetIn_comp U k)
  obtain ⟨z, hz₁, hz₂⟩ := Scheme.Pullback.exists_preimage_pullback y x hx.symm
  refine ⟨x, ?_⟩
  change pullback.fst (p k) (meetIn U k) (inv (pullback.snd (p k) (meetIn U k)) x) = y
  rw [← hz₂]
  have e : inv (pullback.snd (p k) (meetIn U k)) (pullback.snd (p k) (meetIn U k) z) = z :=
    congrArg (fun m : pullback (p k) (meetIn U k) ⟶ _ => m z) (IsIso.hom_inv_id _)
  rw [e, hz₁]

abbrev overGlued := glued (overOverlap U p)

def overDesc : overGlued U p ⟶ X :=
  desc (overOverlap U p) (fun k => p k ≫ (U k).ι)
    ((overOverlap_comp_ι U p false).trans (overOverlap_comp_ι U p true).symm)

lemma overDesc_incl (k : Bool) : incl (overOverlap U p) k ≫ overDesc U p = p k ≫ (U k).ι :=
  incl_desc _ _ _ k

lemma overDesc_pullback (k : Bool) :
    IsPullback (p k) (incl (overOverlap U p) k) (U k).ι (overDesc U p) := by
  apply restrictPullback
  · intro b
    rfl
  · intro b y hy
    apply overOverlap_range
    cases b
    · exact ⟨hy, (p true y).property⟩
    · exact ⟨(p false y).property, hy⟩

lemma overDesc_local (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P]
    (hU : ⨆ k, U k = ⊤) (h : ∀ k, P (p k)) : P (overDesc U p) := by
  apply IsZariskiLocalAtTarget.of_iSup_eq_top U hU
  intro k
  have hp := overDesc_pullback U p k
  have hr := isPullback_morphismRestrict (overDesc U p) (U k)
  rw [← hp.isoIsPullback_inv_fst _ _ hr]
  exact (P.cancel_left_of_respectsIso _ _).mpr (h k)

lemma overOverlap_unique {T : Scheme.{u}} (k : Bool) (a : T ⟶ Y k) (l : T ⟶ (meet U).toScheme)
    (h : a ≫ p k ≫ (U k).ι = l ≫ (meet U).ι) : a = l ≫ overOverlap U p k := by
  have e : a ≫ p k = l ≫ meetIn U k := by
    apply (cancel_mono (U k).ι).mp
    rw [Category.assoc, Category.assoc, meetIn_comp]
    exact h
  have hLift : pullback.lift a l e = l ≫ inv (pullback.snd (p k) (meetIn U k)) := by
    apply (cancel_mono (pullback.snd (p k) (meetIn U k))).mp
    rw [pullback.lift_snd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [overOverlap, ← Category.assoc, ← hLift, pullback.lift_fst]

def liftedMap (s : X ⟶ X) (j : Bool → Bool) (a : ∀ k, Y k ⟶ Y (j k))
    (ha : ∀ k, a k ≫ p (j k) ≫ (U (j k)).ι = p k ≫ (U k).ι ≫ s)
    (w : (meet U).toScheme ⟶ (meet U).toScheme) (hw : w ≫ (meet U).ι = (meet U).ι ≫ s) :
    overGlued U p ⟶ overGlued U p := by
  refine desc (overOverlap U p) (fun k => a k ≫ incl (overOverlap U p) (j k)) ?_
  have he (k : Bool) : overOverlap U p k ≫ a k = w ≫ overOverlap U p (j k) := by
    apply overOverlap_unique
    calc
      (overOverlap U p k ≫ a k) ≫ p (j k) ≫ (U (j k)).ι =
          overOverlap U p k ≫ (p k ≫ (U k).ι) ≫ s := by simp only [Category.assoc, ha]
      _ = w ≫ (meet U).ι := by rw [← Category.assoc, overOverlap_comp_ι, hw]
  change (overOverlap U p false ≫ a false ≫ incl (overOverlap U p) (j false)) =
    (overOverlap U p true ≫ a true ≫ incl (overOverlap U p) (j true))
  rw [← Category.assoc, ← Category.assoc, he, he, Category.assoc, Category.assoc,
    incl_center, incl_center]

lemma liftedMap_incl (s : X ⟶ X) (j : Bool → Bool) (a : ∀ k, Y k ⟶ Y (j k))
    (ha : ∀ k, a k ≫ p (j k) ≫ (U (j k)).ι = p k ≫ (U k).ι ≫ s)
    (w : (meet U).toScheme ⟶ (meet U).toScheme) (hw : w ≫ (meet U).ι = (meet U).ι ≫ s)
    (k : Bool) :
    incl (overOverlap U p) k ≫ liftedMap U p s j a ha w hw =
      a k ≫ incl (overOverlap U p) (j k) := incl_desc _ _ _ k

lemma liftedMap_over (s : X ⟶ X) (j : Bool → Bool) (a : ∀ k, Y k ⟶ Y (j k))
    (ha : ∀ k, a k ≫ p (j k) ≫ (U (j k)).ι = p k ≫ (U k).ι ≫ s)
    (w : (meet U).toScheme ⟶ (meet U).toScheme) (hw : w ≫ (meet U).ι = (meet U).ι ≫ s) :
    liftedMap U p s j a ha w hw ≫ overDesc U p = overDesc U p ≫ s := by
  apply hom_ext
  intro k
  rw [← Category.assoc, ← Category.assoc, liftedMap_incl, Category.assoc, overDesc_incl,
    overDesc_incl]
  exact ha k

end TwoGlue

namespace TwoGlue

section Switch

variable {R X : Scheme.{u}} (p : R ⟶ X) (s : X ⟶ X)
    (hs : s ≫ s = 𝟙 X) (U : X.Opens)

def exchangedOpens : Bool → X.Opens
  | false => U
  | true => s ⁻¹ᵁ U

include hs in
lemma exchanged_preimage (k : Bool) :
    s ⁻¹ᵁ exchangedOpens s U k = exchangedOpens s U (!k) := by
  cases k
  · rfl
  · change s ⁻¹ᵁ (s ⁻¹ᵁ U) = U
    rw [← Scheme.Hom.comp_preimage, hs, Scheme.Hom.id_preimage]

include hs in
lemma exchanged_meet_preimage :
    s ⁻¹ᵁ meet (exchangedOpens s U) = meet (exchangedOpens s U) := by
  change s ⁻¹ᵁ (exchangedOpens s U false ⊓ exchangedOpens s U true) = _
  rw [Scheme.Hom.preimage_inf, exchanged_preimage s hs U false, exchanged_preimage s hs U true, inf_comm]
  rfl

abbrev switched (k : Bool) : X ⟶ X := if k then s else 𝟙 X

include hs in
lemma switched_sq (k : Bool) : switched s k ≫ switched s k = 𝟙 X := by
  cases k
  · exact Category.id_comp _
  · exact hs

include hs in
lemma switched_preimage (k : Bool) :
    (p ≫ switched s k) ⁻¹ᵁ exchangedOpens s U k = p ⁻¹ᵁ U := by
  cases k
  · change (p ≫ 𝟙 X) ⁻¹ᵁ U = p ⁻¹ᵁ U
    rw [Category.comp_id]
  · rw [Scheme.Hom.comp_preimage, show switched s true = s from rfl,
      exchanged_preimage s hs U true]
    rfl

def exchangePiece (k : Bool) : (p ⁻¹ᵁ U).toScheme ⟶ (exchangedOpens s U k).toScheme :=
  IsOpenImmersion.lift (exchangedOpens s U k).ι ((p ⁻¹ᵁ U).ι ≫ p ≫ switched s k) (by
    rintro _ ⟨x, rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    rw [Scheme.Opens.opensRange_ι]
    have hmem := congrArg (fun V : R.Opens => (x.val : R) ∈ V)
      (switched_preimage p s hs U k)
    exact hmem.mpr x.property)

lemma exchangePiece_fac (k : Bool) :
    exchangePiece p s hs U k ≫ (exchangedOpens s U k).ι = (p ⁻¹ᵁ U).ι ≫ p ≫ switched s k :=
  IsOpenImmersion.lift_fac _ _ _

lemma exchangePiece_pb (k : Bool) :
    IsPullback (exchangePiece p s hs U k) (p ⁻¹ᵁ U).ι (exchangedOpens s U k).ι (p ≫ switched s k) := by
  apply IsOpenImmersion.isPullback _ _ _ _ (exchangePiece_fac p s hs U k).symm
  rw [Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι, switched_preimage p s hs U k]

lemma exchangePiece_property (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.RespectsIso] (h : P p) (k : Bool) :
    P (exchangePiece p s hs U k) := by
  letI : IsIso (switched s k) := ⟨⟨switched s k, switched_sq s hs k, switched_sq s hs k⟩⟩
  apply P.of_isPullback (exchangePiece_pb p s hs U k).flip
  exact (P.cancel_right_of_respectsIso _ _).mpr h

def exchangeMeetMap : (meet (exchangedOpens s U)).toScheme ⟶ (meet (exchangedOpens s U)).toScheme :=
  IsOpenImmersion.lift (meet (exchangedOpens s U)).ι ((meet (exchangedOpens s U)).ι ≫ s) (by
    rintro _ ⟨x, rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    rw [Scheme.Opens.opensRange_ι]
    have hmem := congrArg (fun V : X.Opens => (x.val : X) ∈ V)
      (exchanged_meet_preimage s hs U)
    exact hmem.mpr x.property)

lemma exchangeMeetMap_fac :
    exchangeMeetMap s hs U ≫ (meet (exchangedOpens s U)).ι = (meet (exchangedOpens s U)).ι ≫ s :=
  IsOpenImmersion.lift_fac _ _ _

lemma exchangeMeetMap_sq :
    exchangeMeetMap s hs U ≫ exchangeMeetMap s hs U = 𝟙 _ := by
  apply (cancel_mono (meet (exchangedOpens s U)).ι).mp
  rw [Category.assoc, exchangeMeetMap_fac, ← Category.assoc, exchangeMeetMap_fac,
    Category.assoc, hs, Category.comp_id, Category.id_comp]

lemma exchange_snd_iso
    (h : IsIso (p ∣_ meet (exchangedOpens s U))) (k : Bool) :
    IsIso (pullback.snd (exchangePiece p s hs U k) (meetIn (exchangedOpens s U) k)) := by
  let W := meet (exchangedOpens s U)
  let t := (pullback.snd (exchangePiece p s hs U k) (meetIn (exchangedOpens s U) k))
  let l := (pullback.fst (exchangePiece p s hs U k) (meetIn (exchangedOpens s U) k)) ≫ (p ⁻¹ᵁ U).ι
  have hp : IsPullback t l W.ι (p ≫ switched s k) := by
    have q := (IsPullback.of_hasPullback (exchangePiece p s hs U k)
      (meetIn (exchangedOpens s U) k)).flip.paste_vert (exchangePiece_pb p s hs U k)
    rw [meetIn_comp] at q
    exact q
  let w : W.toScheme ⟶ W.toScheme := if k then exchangeMeetMap s hs U else 𝟙 _
  have hw : w ≫ W.ι = W.ι ≫ switched s k := by
    cases k
    · change 𝟙 _ ≫ W.ι = W.ι ≫ 𝟙 _
      simp
    · exact exchangeMeetMap_fac s hs U
  have hw' : w ≫ w = 𝟙 _ := by
    cases k
    · exact Category.id_comp _
    · exact exchangeMeetMap_sq s hs U
  letI : IsIso w := ⟨⟨w, hw', hw'⟩⟩
  have hp' : IsPullback (t ≫ w) l W.ι p := by
    apply IsOpenImmersion.isPullback _ _ _ _
    · change l ≫ p = (t ≫ w) ≫ W.ι
      calc
        l ≫ p = (l ≫ (p ≫ switched s k)) ≫ switched s k := by
          simp only [Category.assoc, switched_sq s hs, Category.comp_id]
        _ = (t ≫ w) ≫ W.ι := by
          have he : l ≫ (p ≫ switched s k) = t ≫ W.ι := hp.w.symm
          rw [he, Category.assoc, Category.assoc, hw]
    · have he : switched s k ⁻¹ᵁ W = W := by
        cases k
        · exact Scheme.Hom.id_preimage _
        · exact exchanged_meet_preimage s hs U
      rw [Scheme.Opens.opensRange_ι, ← he, ← Scheme.Hom.comp_preimage]
      apply TopologicalSpace.Opens.ext
      change (↑((p ≫ switched s k) ⁻¹ᵁ W) : Set R) = Set.range l
      rw [← hp.flip.isoPullback_hom_fst, ← Scheme.Hom.coe_opensRange,
        Scheme.Hom.opensRange_comp_of_isIso, Scheme.Hom.opensRange_pullbackFst,
        Scheme.Opens.opensRange_ι]
  letI : IsIso (p ∣_ W) := h
  have ht : IsIso (t ≫ w) := by
    rw [← (isPullback_morphismRestrict p W).isoIsPullback_inv_fst _ _ hp']
    infer_instance
  letI := ht
  exact IsIso.of_isIso_comp_right t w

end Switch

end TwoGlue

namespace TwoGlue

section

variable {R X : Scheme.{u}} (p : R ⟶ X) (s : X ⟶ X)
    (hs : s ≫ s = 𝟙 X) (U : X.Opens)
    [h : IsIso (p ∣_ meet (exchangedOpens s U))]

private local instance :
    ∀ k : Bool, IsIso (pullback.snd (exchangePiece p s hs U k) (meetIn (exchangedOpens s U) k)) :=
  exchange_snd_iso p s hs U h

abbrev exchangeScheme : Scheme.{u} :=
  overGlued (exchangedOpens s U) (exchangePiece p s hs U)

abbrev exchangeToBase : exchangeScheme p s hs U ⟶ X :=
  overDesc (exchangedOpens s U) (exchangePiece p s hs U)

abbrev exchangeIncl (k : Bool) : (p ⁻¹ᵁ U).toScheme ⟶ exchangeScheme p s hs U :=
  incl (overOverlap (exchangedOpens s U) (exchangePiece p s hs U)) k

lemma exchangeToBase_incl (k : Bool) :
    exchangeIncl p s hs U k ≫ exchangeToBase p s hs U =
      (p ⁻¹ᵁ U).ι ≫ p ≫ switched s k :=
  (overDesc_incl _ _ k).trans (exchangePiece_fac p s hs U k)

lemma exchangeToBase_property (P : MorphismProperty Scheme.{u}) [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    (hU : ⨆ b, exchangedOpens s U b = ⊤) (hP : P p) :
    P (exchangeToBase p s hs U) :=
  overDesc_local _ _ P hU (exchangePiece_property p s hs U P hP)

private lemma exchangeAction_fac (k : Bool) :
    𝟙 (p ⁻¹ᵁ U).toScheme ≫ exchangePiece p s hs U (!k) ≫ (exchangedOpens s U (!k)).ι =
      exchangePiece p s hs U k ≫ (exchangedOpens s U k).ι ≫ s := by
  rw [Category.id_comp, ← Category.assoc, exchangePiece_fac, exchangePiece_fac]
  cases k
  · simp [switched]
  · simp [switched, Category.assoc, hs]

def exchangeAction : exchangeScheme p s hs U ⟶ exchangeScheme p s hs U :=
  liftedMap (exchangedOpens s U) (exchangePiece p s hs U) s Bool.not (fun _ => 𝟙 _)
    (exchangeAction_fac p s hs U) (exchangeMeetMap s hs U) (exchangeMeetMap_fac s hs U)

lemma exchangeAction_incl (k : Bool) :
    exchangeIncl p s hs U k ≫ exchangeAction p s hs U = exchangeIncl p s hs U (!k) := by
  exact (liftedMap_incl _ _ _ _ _ _ _ _ k).trans (Category.id_comp _)

lemma exchangeAction_square :
    exchangeAction p s hs U ≫ exchangeAction p s hs U = 𝟙 _ := by
  apply hom_ext
  intro k
  change exchangeIncl p s hs U k ≫ _ = exchangeIncl p s hs U k ≫ _
  rw [← Category.assoc, exchangeAction_incl, exchangeAction_incl, Category.comp_id]
  cases k <;> rfl

lemma exchangeAction_over :
    exchangeAction p s hs U ≫ exchangeToBase p s hs U = exchangeToBase p s hs U ≫ s :=
  liftedMap_over _ _ _ _ _ _ _ _

end

end TwoGlue

end

noncomputable section

namespace TwoGlue

variable {R X T : Scheme.{u}} (p : R ⟶ X) (s : X ⟶ X)
    (hs : s ≫ s = 𝟙 X) (U : X.Opens)
    [h : IsIso (p ∣_ meet (exchangedOpens s U))]

lemma exchange_same {Z : Scheme.{u}} (a b : Z ⟶ (p ⁻¹ᵁ U).toScheme)
    (e : a ≫ (p ⁻¹ᵁ U).ι ≫ p = b ≫ (p ⁻¹ᵁ U).ι ≫ p ≫ s) :
    a ≫ exchangeIncl p s hs U false = b ≫ exchangeIncl p s hs U true := by
  let V := exchangedOpens s U
  let P := exchangePiece p s hs U
  letI hpb : ∀ k, IsIso (pullback.snd (P k) (meetIn V k)) :=
    exchange_snd_iso p s hs U h
  have ef : a ≫ P false ≫ (V false).ι = b ≫ P true ≫ (V true).ι := by
    unfold P V
    rw [exchangePiece_fac, exchangePiece_fac]
    simpa only [switched, Bool.false_eq_true, ↓reduceIte, Category.comp_id] using e
  let f := a ≫ P false ≫ (V false).ι
  have hsub : Set.range f ⊆ Set.range (meet V).ι := by
    rintro _ ⟨z, rfl⟩
    apply Scheme.Hom.mem_opensRange.mp
    rw [Scheme.Opens.opensRange_ι]
    refine ⟨(P false (a z)).property, ?_⟩
    unfold f
    rw [ef]
    exact (P true (b z)).property
  let l := IsOpenImmersion.lift (meet V).ι f hsub
  have he : f = l ≫ (meet V).ι := (IsOpenImmersion.lift_fac _ _ _).symm
  have h₁ := overOverlap_unique V P false a l he
  have h₂ := overOverlap_unique V P true b l (ef.symm.trans he)
  change a ≫ incl (overOverlap V P) false = b ≫ incl (overOverlap V P) true
  rw [h₁, h₂, Category.assoc, Category.assoc, incl_center, incl_center]

lemma exchange_charts {L : Type u} [Field L] (j : T ⟶ R) [IsOpenImmersion j]
    (d : T ⟶ T) [IsIso d] (x y : T)
    (hx : p (j x) ∈ U) (hd : d y = x)
    (g₁ g₂ : Spec (CommRingCat.of L) ⟶ T)
    (h₁ : g₁ (IsLocalRing.closedPoint L) ⤳ x)
    (h₂ : g₂ (IsLocalRing.closedPoint L) ⤳ y)
    (hg : g₁ ≫ j ≫ p = g₂ ≫ d ≫ j ≫ p ≫ s) :
    ∃ (U₁ U₂ : T.Opens) (hp₁ : x ∈ U₁) (hp₂ : y ∈ U₂)
      (i₁ : U₁.toScheme ⟶ exchangeScheme p s hs U)
      (i₂ : U₂.toScheme ⟶ exchangeScheme p s hs U)
      (_ : IsOpenImmersion i₁) (_ : IsOpenImmersion i₂)
      (t₁ : Spec (CommRingCat.of L) ⟶ U₁.toScheme)
      (t₂ : Spec (CommRingCat.of L) ⟶ U₂.toScheme),
      exchangeAction p s hs U (i₁ ⟨x, hp₁⟩) = i₂ ⟨y, hp₂⟩ ∧
      t₁ ≫ U₁.ι = g₁ ∧ t₂ ≫ U₂.ι = g₂ ∧ t₁ ≫ i₁ = t₂ ≫ i₂ := by
  let V := p ⁻¹ᵁ U
  let A := j ⁻¹ᵁ V
  let B := (d ≫ j) ⁻¹ᵁ V
  have hx' : x ∈ A := hx
  have hy' : y ∈ B := by
    change j (d y) ∈ V
    rw [hd]
    exact hx
  have ha : Set.range g₁ ⊆ Set.range A.ι := by
    rw [← Scheme.Hom.coe_opensRange A.ι, Scheme.Opens.opensRange_ι]
    exact localSpec_range g₁ (h₁.mem_open A.2 hx')
  have hb : Set.range g₂ ⊆ Set.range B.ι := by
    rw [← Scheme.Hom.coe_opensRange B.ι, Scheme.Opens.opensRange_ι]
    exact localSpec_range g₂ (h₂.mem_open B.2 hy')
  let a := IsOpenImmersion.lift A.ι g₁ ha
  let b := IsOpenImmersion.lift B.ι g₂ hb
  have ea : a ≫ A.ι = g₁ := IsOpenImmersion.lift_fac _ _ _
  have eb : b ≫ B.ι = g₂ := IsOpenImmersion.lift_fac _ _ _
  let l := j ∣_ V
  let r := (d ≫ j) ∣_ V
  have el : l ≫ V.ι = A.ι ≫ j := (isPullback_morphismRestrict j V).w
  have er : r ≫ V.ι = B.ι ≫ d ≫ j := (isPullback_morphismRestrict (d ≫ j) V).w
  let n := exchangeIncl p s hs U
  letI (k : Bool) : IsOpenImmersion (n k) := inferInstanceAs (IsOpenImmersion (incl _ k))
  refine ⟨A, B, hx', hy', l ≫ n false, r ≫ n true, inferInstance, inferInstance, a, b,
    ?_, ea, eb, ?_⟩
  · have hxy : l ⟨x, hx'⟩ = r ⟨y, hy'⟩ := by
      apply V.ι.injective
      change (l ≫ V.ι) ⟨x, hx'⟩ = (r ≫ V.ι) ⟨y, hy'⟩
      rw [el, er]
      exact congrArg j hd.symm
    change (n false ≫ exchangeAction p s hs U) (l ⟨x, hx'⟩) = n true (r ⟨y, hy'⟩)
    unfold n
    rw [exchangeAction_incl, hxy]
    rfl
  · rw [← Category.assoc, ← Category.assoc]
    apply exchange_same
    change (a ≫ l) ≫ V.ι ≫ p = (b ≫ r) ≫ V.ι ≫ p ≫ s
    rw [Category.assoc, Category.assoc, ← Category.assoc l, ← Category.assoc r, el, er]
    simp only [Category.assoc, ← Category.assoc a A.ι, ← Category.assoc b B.ι, ea, eb]
    exact hg

end TwoGlue

end

noncomputable section
section
variable {k : Type u} [Field k] [CharZero k]

local instance : CommRing (ChartRing k) :=
  @Polynomial.commRing k[X][X] (@Polynomial.commRing k[X] Polynomial.commRing)

private lemma chartResidual_z (a : k) :
    chartResidue (evalRingHom a) chartZ = C a := by
  simp [chartResidue, chartZ]

private lemma chartResidual_s (a : k) :
    chartResidue (evalRingHom a) chartS = 0 := by
  simp [chartResidue, chartS]

private lemma chartResidual_b (a : k) :
    chartResidue (evalRingHom a) chartB = X := by
  simp [chartResidue, chartB]

private lemma chartResidual_ground (a c : k) :
    chartResidue (evalRingHom a) (chartGround c) = C c := by
  simp [chartResidue, chartGround]

private lemma chartFlip_eval :
    (chartResidue (evalRingHom (-1 : k))).comp chartFlip =
      negateCoordinate.comp (chartResidue (evalRingHom (1 : k))) := by
  apply chartHom_ext
  · intro a
    rw [RingHom.comp_apply, chartFlip_C, chartResidual_ground, RingHom.comp_apply,
      chartResidual_ground]
    exact (C_comp).symm
  · rw [RingHom.comp_apply, chartFlip_z, map_neg, chartResidual_z, RingHom.comp_apply,
      chartResidual_z, map_neg, neg_neg]
    exact (C_comp).symm
  · rw [RingHom.comp_apply, chartFlip_s, chartResidual_s, RingHom.comp_apply,
      chartResidual_s, map_zero]
  · rw [RingHom.comp_apply, chartFlip_b, map_neg, chartResidual_b, RingHom.comp_apply,
      chartResidual_b]
    exact (X_comp).symm

private abbrev chartFlipSpec : resolutionChartSpec k[X] ⟶ resolutionChartSpec k[X] :=
  Spec.map (CommRingCat.ofHom (chartFlip (k := k)))

private instance : IsIso (chartFlipSpec (k := k)) :=
  inferInstanceAs (IsIso (Scheme.Spec.mapIso (chartFlipEquiv (k := k)).toCommRingCatIso.op).hom)

private lemma chartFlipSpec_point :
    chartFlipSpec (chartPoint (evalRingHom (-1 : k))) = chartPoint (evalRingHom (1 : k)) := by
  apply PrimeSpectrum.ext
  ext r
  change ((chartResidue (evalRingHom (-1 : k))).comp chartFlip) r = 0 ↔
    chartResidue (evalRingHom (1 : k)) r = 0
  rw [chartFlip_eval, RingHom.comp_apply]
  exact map_eq_zero_iff _ (negateCoordinate_involutive.injective)

private abbrev positiveIn : resolutionChartSpec k[X] ⟶ DoubleResolution k :=
  (Scheme.Spec.mapIso (positiveChartEquiv (k := k)).toCommRingCatIso.op).hom ≫
    ratioIncl doubleS doubleU doubleV doubleT false

private instance : IsOpenImmersion (positiveIn (k := k)) := by
  unfold positiveIn
  infer_instance

private lemma positiveIn_comp :
    positiveIn (k := k) ≫ doubleResolution = Spec.map (CommRingCat.ofHom positiveMap) := by
  unfold positiveIn doubleResolution
  rw [Category.assoc, ratioIncl_toBase_false]
  change Spec.map (CommRingCat.ofHom (positiveToChart (k := k))) ≫
      Spec.map (CommRingCat.ofHom (positiveBase k)) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show positiveToChart.comp (positiveBase k) =
    positiveMap from RingHom.ext positiveToChart_base]

private lemma negativeIn_comp :
    chartFlipSpec (k := k) ≫ positiveIn ≫ doubleResolution ≫ doubleSwitch =
      Spec.map (CommRingCat.ofHom negativeMap) := by
  rw [← Category.assoc positiveIn, positiveIn_comp]
  unfold chartFlipSpec doubleSwitch
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    ← negativeMap_eq]

private lemma positiveIn_point :
    doubleResolution (positiveIn (chartPoint (evalRingHom (1 : k)))) ∈ nodeNeighborhood false := by
  change (positiveIn ≫ doubleResolution) (chartPoint (evalRingHom (1 : k))) ∈ _
  rw [positiveIn_comp]
  change ¬ chartResidue (evalRingHom (1 : k)) (positiveMap (doubleZ + 1)) = 0
  rw [map_add, map_one, positiveMap_z, map_add, map_one, chartResidual_z, map_one]
  norm_num

private abbrev fieldInc : k[X][X][X] →+* ResolutionField k[X] := algebraMap _ _
private abbrev delta (k : Type u) [Field k] : k[X] := C 2 * (X ^ 2 - 1)

private lemma functionMap_s (d : k[X]) :
    functionMap d chartS = fieldInc X := by
  rw [chartS, functionMap_C, coe_eval₂RingHom, eval₂_X]

private lemma functionMap_z (d : k[X]) :
    functionMap d chartZ = fieldInc (C (C X)) := by
  rw [chartZ, functionMap_C, coe_eval₂RingHom, eval₂_C]
  rfl

private lemma functionMap_ground (d : k[X]) (a : k) :
    functionMap d (chartGround a) = fieldInc (C (C (C a))) := by
  change functionMap d (C (C (C a))) = _
  rw [functionMap_C, coe_eval₂RingHom, eval₂_C]
  rfl

private lemma functionMap_d (d : k[X]) :
    functionMap d chartD = fieldInc (C (C (X ^ 2 - 1))) := by
  rw [chartD, map_sub, map_one, map_pow, functionMap_z, map_sub C, map_one C, map_pow C,
    map_sub C, map_one C, map_pow C, map_sub, map_one, map_pow]

private lemma functionMap_sb (d : k[X]) :
    functionMap d chartS * functionMap d chartB = fieldInc (C X) - fieldInc (C (C d)) := by
  rw [functionMap_s, chartB, functionMap_X, mul_comm, div_mul_cancel₀]
  intro hz
  exact X_ne_zero ((IsFractionRing.injective k[X][X][X] (ResolutionField k[X]))
    (hz.trans (map_zero _).symm))

private lemma functionMap_pair :
    (functionMap (0 : k[X])).comp positiveMap = (functionMap (delta k)).comp negativeMap := by
  have hz : fieldInc (k := k) X ≠ 0 := fun hz => X_ne_zero
    ((IsFractionRing.injective k[X][X][X] (ResolutionField k[X])) (hz.trans (map_zero _).symm))
  have he : fieldInc (C (C (delta k))) = 2 * fieldInc (C (C (X ^ 2 - 1))) := by
    simp only [delta, map_mul, map_ofNat]
  let f := (functionMap (0 : k[X])).comp positiveMap
  let g := (functionMap (delta k)).comp negativeMap
  have hs : f doubleS = g doubleS := by
    rw [show f doubleS = functionMap (0 : k[X]) (positiveMap doubleS) from rfl,
      show g doubleS = functionMap (delta k) (negativeMap doubleS) from rfl,
      positiveMap_s, negativeMap_on_s, functionMap_s, functionMap_s]
  have hZ : f doubleZ = g doubleZ := by
    change functionMap (0 : k[X]) (positiveMap doubleZ) = functionMap (delta k) (negativeMap doubleZ)
    rw [positiveMap_z, negativeMap_on_z, functionMap_z, functionMap_z]
  have hX : f doubleX = g doubleX := by
    change functionMap (0 : k[X]) (positiveMap doubleX) = functionMap (delta k) (negativeMap doubleX)
    rw [positiveMap_x, negativeMap_on_x, map_add, map_sub, map_mul, map_mul, functionMap_sb,
      functionMap_sb, functionMap_d, functionMap_d, he, map_zero, map_zero, map_zero]
    ring
  refine doubleHom_ext (f := f) (g := g) ?_ hs ?_ hZ hX
  · intro a
    change functionMap (0 : k[X]) (positiveMap (doubleGround a)) =
      functionMap (delta k) (negativeMap (doubleGround a))
    rw [positiveMap_ground, negativeMap_on_ground, functionMap_ground, functionMap_ground]
  · have hn : f doubleS ≠ 0 := by
      change functionMap (0 : k[X]) (positiveMap doubleS) ≠ 0
      rwa [positiveMap_s, functionMap_s]
    apply mul_left_cancel₀ hn
    rw [← map_mul f, hs, ← map_mul g, double_det]
    simp only [doubleU, doubleV, doubleD, map_mul, map_add, map_sub, map_one, map_pow, hZ, hX]

private lemma functionMap_spec_pair :
    Spec.map (CommRingCat.ofHom (functionMap (0 : k[X]))) ≫ positiveIn ≫ doubleResolution =
    Spec.map (CommRingCat.ofHom (functionMap (delta k))) ≫
      chartFlipSpec ≫ positiveIn ≫ doubleResolution ≫ doubleSwitch := by
  rw [positiveIn_comp, negativeIn_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, functionMap_pair]

end
end

noncomputable section
namespace TwoGlue

variable {R X : Scheme.{u}} (p : R ⟶ X) (s : X ⟶ X)
  (hs : s ≫ s = 𝟙 X) (U : X.Opens)
  [h : IsIso (p ∣_ meet (exchangedOpens s U))]

lemma exchange_iso (V : X.Opens) (hle : V ≤ meet (exchangedOpens s U)) :
    IsIso (exchangeToBase p s hs U ∣_ V) := by
  let W := exchangedOpens s U
  let P := exchangePiece p s hs U
  letI hpb : ∀ k, IsIso (pullback.snd (P k) (meetIn W k)) :=
    exchange_snd_iso p s hs U h
  have hp := (IsPullback.of_hasPullback (P false) (meetIn W false)).flip.paste_vert
    (overDesc_pullback W P false)
  rw [meetIn_comp] at hp
  have ht := isPullback_morphismRestrict (exchangeToBase p s hs U) V
  have he : X.homOfLE hle ≫ (meet W).ι = V.ι := X.homOfLE_ι hle
  rw [← he] at ht
  exact isIso_pullback_of_localIso hp ht

end TwoGlue

section
open TwoGlue
variable {k : Type u} [Field k] [CharZero k]

private abbrev nodeOpen : (DoubleSpec k).Opens := nodeNeighborhood false

private lemma nodeExchanged :
    exchangedOpens doubleSwitch (nodeOpen (k := k)) = nodeNeighborhood := by
  funext b
  cases b
  · rfl
  · exact nodeNeighborhood_switch false

private instance nodeIntersection :
    IsIso (doubleResolution ∣_ meet (exchangedOpens doubleSwitch (nodeOpen (k := k)))) := by
  rw [nodeExchanged]
  apply doubleResolution_local
  exact fun x hx => doubleU_or_doubleV x (doubleD_not_mem x hx)

private abbrev FinResolved (k : Type u) [Field k] [CharZero k] :=
  exchangeScheme doubleResolution doubleSwitch doubleSwitch_square (nodeOpen (k := k))

private abbrev finiteBlow : FinResolved k ⟶ DoubleSpec k :=
  exchangeToBase doubleResolution doubleSwitch doubleSwitch_square nodeOpen

private abbrev finiteAction : FinResolved k ⟶ FinResolved k :=
  exchangeAction doubleResolution doubleSwitch doubleSwitch_square nodeOpen

private lemma finiteBlow_proper : IsProper (finiteBlow (k := k)) := by
  apply exchangeToBase_property _ _ _ _ (@IsProper : MorphismProperty Scheme.{u})
  · rw [nodeExchanged]
    exact nodeNeighborhood_cover
  · exact ratioProper _ _ _ _

private lemma finiteBlow_iso (V : (DoubleSpec k).Opens) (h : ∀ x ∈ V, doubleD ∉ x.asIdeal) :
    IsIso (finiteBlow ∣_ V) := by
  apply exchange_iso
  rw [nodeExchanged]
  intro x hx
  have he : (doubleD : DoubleRing k) = (doubleZ + 1) * (doubleZ - 1) := by
    unfold doubleD
    ring
  have hn := h x hx
  rw [he] at hn
  exact ⟨fun hp => hn (x.asIdeal.mul_mem_right _ hp), fun hp => hn (x.asIdeal.mul_mem_left _ hp)⟩

private lemma finiteAction_square : finiteAction (k := k) ≫ finiteAction = 𝟙 _ :=
  exchangeAction_square _ _ _ _

private lemma finiteAction_over : finiteAction (k := k) ≫ finiteBlow = finiteBlow ≫ doubleSwitch :=
  exchangeAction_over _ _ _ _

private lemma finiteBlow_charts :
    ∃ (U₁ U₂ : (resolutionChartSpec k[X]).Opens)
      (hp₁ : chartPoint (evalRingHom (1 : k)) ∈ U₁) (hp₂ : chartPoint (evalRingHom (-1 : k)) ∈ U₂)
      (i₁ : U₁.toScheme ⟶ FinResolved k) (i₂ : U₂.toScheme ⟶ FinResolved k)
      (_ : IsOpenImmersion i₁) (_ : IsOpenImmersion i₂)
      (t₁ : Spec (CommRingCat.of (ResolutionField k[X])) ⟶ U₁.toScheme)
      (t₂ : Spec (CommRingCat.of (ResolutionField k[X])) ⟶ U₂.toScheme),
      finiteAction (i₁ ⟨_, hp₁⟩) = i₂ ⟨_, hp₂⟩ ∧
      t₁ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (functionMap (0 : k[X]))) ∧
      t₂ ≫ U₂.ι = Spec.map (CommRingCat.ofHom (functionMap (delta k))) ∧ t₁ ≫ i₁ = t₂ ≫ i₂ := by
  exact exchange_charts doubleResolution doubleSwitch doubleSwitch_square nodeOpen
    positiveIn chartFlipSpec _ _ positiveIn_point chartFlipSpec_point
    _ _ (chartSpecializes _ _ (functionMap_injective _))
    (chartSpecializes _ _ (functionMap_injective _)) functionMap_spec_pair

end
end

noncomputable section
namespace TwoGlue

section
variable {Z W : Scheme.{u}} {Y : Bool → Scheme.{u}} (i : ∀ b, W ⟶ Y b)
  [∀ b, IsOpenImmersion (i b)]

def sideMap (a : ∀ b, Y b ⟶ Y b) (w : W ⟶ W)
    (h : ∀ b, i b ≫ a b = w ≫ i b) : glued i ⟶ glued i :=
  desc i (fun b => a b ≫ incl i b) (by
    rw [← Category.assoc, ← Category.assoc, h, h, Category.assoc, Category.assoc,
      incl_center, incl_center])

lemma sideMap_incl (a : ∀ b, Y b ⟶ Y b) (w : W ⟶ W)
    (h : ∀ b, i b ≫ a b = w ≫ i b) (b : Bool) :
    incl i b ≫ sideMap i a w h = a b ≫ incl i b := incl_desc _ _ _ _

lemma sideMap_sq (a : ∀ b, Y b ⟶ Y b) (w : W ⟶ W)
    (h : ∀ b, i b ≫ a b = w ≫ i b) (ha : ∀ b, a b ≫ a b = 𝟙 _) :
    sideMap i a w h ≫ sideMap i a w h = 𝟙 _ := by
  apply hom_ext
  intro b
  rw [← Category.assoc, sideMap_incl, Category.assoc, sideMap_incl, ← Category.assoc,
    ha, Category.id_comp, Category.comp_id]

end

section
variable {R X Z : Scheme.{u}} (p : R ⟶ X) (j : X ⟶ Z) [IsOpenImmersion j] (V : Z.Opens)
    [h : IsIso (p ∣_ j ⁻¹ᵁ V)]

abbrev parts : Bool → Scheme.{u}
  | false => R
  | true => V.toScheme

abbrev window := p ⁻¹ᵁ (j ⁻¹ᵁ V)

abbrev windowMap : (window p j V).toScheme ⟶ V.toScheme :=
  (p ∣_ j ⁻¹ᵁ V) ≫ (j ∣_ V)

lemma windowMap_ι : windowMap p j V ≫ V.ι = (window p j V).ι ≫ p ≫ j := by
  unfold windowMap window
  rw [Category.assoc, (isPullback_morphismRestrict j V).w, ← Category.assoc,
    (isPullback_morphismRestrict p (j ⁻¹ᵁ V)).w, Category.assoc]

def patchOverlap : ∀ b, (window p j V).toScheme ⟶ parts (R := R) V b
  | false => (window p j V).ι
  | true => windowMap p j V

instance patchOverlap_open (b : Bool) : IsOpenImmersion (patchOverlap p j V b) := by
  cases b
  · exact inferInstanceAs (IsOpenImmersion (window p j V).ι)
  · exact inferInstanceAs (IsOpenImmersion ((p ∣_ j ⁻¹ᵁ V) ≫ (j ∣_ V)))

def patchTo : ∀ b, parts (R := R) V b ⟶ Z
  | false => p ≫ j
  | true => V.ι

lemma patchAgree :
    patchOverlap p j V false ≫ patchTo p j V false =
      patchOverlap p j V true ≫ patchTo p j V true := (windowMap_ι p j V).symm

abbrev patched := glued (patchOverlap p j V)

abbrev patchMap : patched p j V ⟶ Z :=
  desc (patchOverlap p j V) (patchTo p j V) (patchAgree p j V)

abbrev patchMain : R ⟶ patched p j V := incl (patchOverlap p j V) false
abbrev patchExtra : V.toScheme ⟶ patched p j V := incl (patchOverlap p j V) true

lemma patchMain_fac : patchMain p j V ≫ patchMap p j V = p ≫ j :=
  incl_desc _ _ _ false

lemma patchExtra_fac : patchExtra p j V ≫ patchMap p j V = V.ι :=
  incl_desc _ _ _ true

lemma patchProper (hc : ∀ z : Z, z ∈ j.opensRange ∨ z ∈ V) (hp : IsProper p) :
    IsProper (patchMap p j V) := by
  let U : Bool → Z.Opens := fun b => if b then V else j.opensRange
  have hu : ⨆ b, U b = ⊤ := by
    apply top_unique
    intro z _
    rw [TopologicalSpace.Opens.mem_iSup]
    exact (hc z).elim (fun hz => ⟨false, hz⟩) (fun hz => ⟨true, hz⟩)
  let q : ∀ b, parts (R := R) V b ⟶ (U b).toScheme := fun b => match b with
    | false => p ≫ j.isoOpensRange.hom
    | true => 𝟙 _
  refine localAtTarget (patchOverlap p j V) (@IsProper : MorphismProperty Scheme.{u})
    U hu (patchTo p j V) (patchAgree p j V) q ?_ ?_ ?_
  · intro b
    cases b
    · change p ≫ j = (p ≫ j.isoOpensRange.hom) ≫ j.opensRange.ι
      rw [Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    · exact (Category.id_comp V.ι).symm
  · intro b y hy
    cases b
    · change y ∈ (windowMap p j V).opensRange
      unfold windowMap
      rw [Scheme.Hom.opensRange_comp_of_isIso]
      change V.ι y ∈ j.opensRange at hy
      obtain ⟨x, hx⟩ := Scheme.Hom.mem_opensRange.mp hy
      have hx' : x ∈ j ⁻¹ᵁ V := by
        change j x ∈ V
        rw [hx]
        exact y.property
      refine ⟨⟨x, hx'⟩, ?_⟩
      apply V.ι.injective
      change ((j ∣_ V) ≫ V.ι) ⟨x, hx'⟩ = _
      rw [(isPullback_morphismRestrict j V).w]
      exact hx
    · exact ⟨⟨y, hy⟩, rfl⟩
  · intro b
    cases b
    · exact inferInstanceAs (IsProper (p ≫ j.isoOpensRange.hom))
    · exact inferInstanceAs (IsProper (𝟙 V.toScheme))

lemma patchAction (a : R ⟶ R) (b : V.toScheme ⟶ V.toScheme) (s : Z ⟶ Z)
    (ha : a ≫ a = 𝟙 _) (hb : b ≫ b = 𝟙 _) (ea : a ≫ p ≫ j = p ≫ j ≫ s)
    (eb : b ≫ V.ι = V.ι ≫ s) :
    ∃ τ : patched p j V ⟶ patched p j V, τ ≫ τ = 𝟙 _ ∧
      τ ≫ patchMap p j V = patchMap p j V ≫ s ∧
      patchMain p j V ≫ τ = a ≫ patchMain p j V := by
  let W := window p j V
  have e : (W.ι ≫ a) ≫ p ≫ j = (windowMap p j V ≫ b) ≫ V.ι := by
    rw [Category.assoc, ea, Category.assoc, eb, ← Category.assoc (windowMap p j V),
      windowMap_ι, Category.assoc, Category.assoc]
  have hsub : Set.range (W.ι ≫ a) ⊆ Set.range W.ι := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨_, ?_⟩, rfl⟩
    change ((W.ι ≫ a) ≫ p ≫ j) x ∈ V
    rw [e]
    exact ((windowMap p j V ≫ b) x).property
  let w := IsOpenImmersion.lift W.ι (W.ι ≫ a) hsub
  have ew : w ≫ W.ι = W.ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  let u : ∀ k, parts (R := R) V k ⟶ parts (R := R) V k := fun k => match k with
    | false => a
    | true => b
  have he : ∀ k, patchOverlap p j V k ≫ u k = w ≫ patchOverlap p j V k := by
    intro k
    cases k
    · exact ew.symm
    · change windowMap p j V ≫ b = w ≫ windowMap p j V
      apply (cancel_mono V.ι).mp
      rw [← e, Category.assoc w, windowMap_ι, ← Category.assoc w, ew]
  refine ⟨sideMap _ u w he, sideMap_sq _ _ _ _ (fun k => by cases k; exact ha; exact hb),
    ?_, sideMap_incl _ _ _ _ false⟩
  apply hom_ext
  intro k
  unfold patchMap
  rw [← Category.assoc, ← Category.assoc, sideMap_incl, Category.assoc, incl_desc]
  cases k
  · exact ea.trans (Category.assoc p j s).symm
  · exact eb

end
end TwoGlue
end

noncomputable section
section CompactChart

variable {A : Type u} [CommRing A]

private abbrev coverZ (q : A[X]) : CoverChart q := AdjoinRoot.of (coverPolynomial q) X
private abbrev coverX (q : A[X]) : CoverChart q := AdjoinRoot.root (coverPolynomial q)
private abbrev coverC (q : A[X]) : A →+* CoverChart q := (AdjoinRoot.of (coverPolynomial q)).comp C

private abbrev CoverAway (q : A[X]) := Localization.Away (coverZ q)
private abbrev coverLoc (q : A[X]) : CoverChart q →+* CoverAway q := algebraMap _ _
private abbrev coverAwayZ (q : A[X]) : CoverAway q := coverLoc q (coverZ q)
private abbrev coverAwayX (q : A[X]) : CoverAway q := coverLoc q (coverX q)
private abbrev coverAwayInv (q : A[X]) : CoverAway q := IsLocalization.Away.invSelf (coverZ q)

private lemma coverAway_mul_inv (q : A[X]) : coverAwayZ q * coverAwayInv q = 1 :=
  IsLocalization.Away.mul_invSelf (coverZ q)

private lemma coverAway_inv_unit (q : A[X]) : IsUnit (coverAwayInv q) :=
  ⟨⟨coverAwayInv q, coverAwayZ q, (mul_comm _ _).trans (coverAway_mul_inv q),
    coverAway_mul_inv q⟩, rfl⟩

private lemma coverHom_ext {q : A[X]} {T : Type u} [CommRing T]
    {f g : CoverChart q →+* T} (hC : ∀ a, f (coverC q a) = g (coverC q a))
    (hZ : f (coverZ q) = g (coverZ q)) (hX : f (coverX q) = g (coverX q)) :
    f = g := by
  apply AdjoinRoot.ringHom_ext
  · apply Polynomial.ringHom_ext
    · exact hC
    · exact hZ
  · exact hX

private lemma coverAway_square (q : A[X]) : coverAwayX q ^ 2 =
    q.eval₂ ((coverLoc q).comp (coverC q)) (coverAwayZ q) := by
  have h := AdjoinRoot.eval₂_root (coverPolynomial q)
  rw [eval_coverPolynomial] at h
  have e := congrArg (coverLoc q) (sub_eq_zero.mp h)
  rw [map_pow] at e
  convert e using 1
  have he : (coverLoc q).comp (AdjoinRoot.of (coverPolynomial q)) =
      eval₂RingHom ((coverLoc q).comp (coverC q)) (coverAwayZ q) := by
    apply Polynomial.ringHom_ext
    · intro a
      change ((coverLoc q).comp (coverC q)) a = (C a).eval₂ _ _
      rw [eval₂_C]
    · change coverAwayZ q = (X : A[X]).eval₂ _ _
      rw [eval₂_X]
  exact (RingHom.congr_fun he q).symm

private abbrev finiteQ (m : A) : A[X] := (X ^ 2 - 1) ^ 2 - C m
private abbrev infinityQ (m : A) := infinityCoverRhs m 1

private lemma finiteToInfinity_check (m : A) :
    (coverAwayX (infinityQ m) * coverAwayInv (infinityQ m) ^ 2) ^ 2 =
      (finiteQ m).eval₂ ((coverLoc (infinityQ m)).comp (coverC (infinityQ m)))
        (coverAwayInv (infinityQ m)) := by
  let q := infinityQ m
  let z := coverAwayZ q
  let w := coverAwayInv q
  let c := (coverLoc q).comp (coverC q)
  have hz : z * w = 1 := coverAway_mul_inv q
  have hx := coverAway_square q
  have h₁ : z ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, hz, one_pow]
  have h₂ : z ^ 4 * w ^ 4 = 1 := by rw [← mul_pow, hz, one_pow]
  have hx' : coverAwayX q ^ 2 = (1 - z ^ 2) ^ 2 - c m * z ^ 4 := by
    change coverAwayX q ^ 2 = (infinityCoverRhs m 1).eval₂ c z at hx
    simpa only [infinityCoverRhs, mul_one, eval₂_sub,
      eval₂_pow, eval₂_one, eval₂_X, eval₂_mul, eval₂_C] using hx
  change (coverAwayX q * w ^ 2) ^ 2 = _
  rw [mul_pow, ← pow_mul, hx']
  simp only [finiteQ, eval₂_sub,
    eval₂_pow, eval₂_one, eval₂_X, eval₂_C]
  linear_combination (-2 * w ^ 2) * h₁ + (1 - c m) * h₂

private lemma infinityToFinite_check (m : A) :
    (coverAwayX (finiteQ m) * coverAwayInv (finiteQ m) ^ 2) ^ 2 =
      (infinityQ m).eval₂ ((coverLoc (finiteQ m)).comp (coverC (finiteQ m)))
        (coverAwayInv (finiteQ m)) := by
  let q := finiteQ m
  let z := coverAwayZ q
  let w := coverAwayInv q
  let c := (coverLoc q).comp (coverC q)
  have hz : z * w = 1 := coverAway_mul_inv q
  have hx := coverAway_square q
  have h₁ : z ^ 2 * w ^ 2 = 1 := by rw [← mul_pow, hz, one_pow]
  have h₂ : z ^ 4 * w ^ 4 = 1 := by rw [← mul_pow, hz, one_pow]
  have hx' : coverAwayX q ^ 2 = (z ^ 2 - 1) ^ 2 - c m := by
    change coverAwayX q ^ 2 = (finiteQ m).eval₂ c z at hx
    simpa only [finiteQ, eval₂_sub,
      eval₂_pow, eval₂_one, eval₂_X, eval₂_C] using hx
  change (coverAwayX q * w ^ 2) ^ 2 = _
  rw [mul_pow, ← pow_mul, hx']
  simp only [infinityQ, infinityCoverRhs, mul_one, eval₂_sub,
    eval₂_pow, eval₂_one, eval₂_X, eval₂_mul, eval₂_C]
  linear_combination (-2 * w ^ 2) * h₁ + h₂

private abbrev CoverCompatible (q r : A[X]) :=
  (coverAwayX r * coverAwayInv r ^ 2) ^ 2 =
    q.eval₂ ((coverLoc r).comp (coverC r)) (coverAwayInv r)

private def coverReverse (q r : A[X]) (h : CoverCompatible q r) :
    CoverChart q →+* CoverAway r :=
  AdjoinRoot.lift (eval₂RingHom ((coverLoc r).comp (coverC r)) (coverAwayInv r))
    (coverAwayX r * coverAwayInv r ^ 2) (by rw [eval_coverPolynomial, h, coe_eval₂RingHom, sub_self])

private lemma coverReverse_Z (q r : A[X]) (h : CoverCompatible q r) : coverReverse q r h (coverZ q) = coverAwayInv r :=
  (AdjoinRoot.lift_of _).trans (eval₂_X _ _)

private lemma coverReverse_X (q r : A[X]) (h : CoverCompatible q r) :
    coverReverse q r h (coverX q) = coverAwayX r * coverAwayInv r ^ 2 :=
  AdjoinRoot.lift_root _

private lemma coverReverse_C (q r : A[X]) (h : CoverCompatible q r) (a : A) :
    coverReverse q r h (coverC q a) = coverLoc r (coverC r a) :=
  (AdjoinRoot.lift_of _).trans (eval₂_C _ _)

private def coverTransition (q r : A[X]) (h : CoverCompatible q r) : CoverAway q →+* CoverAway r :=
  IsLocalization.Away.lift (coverZ q)
    (g := coverReverse q r h) ((coverReverse_Z q r h).symm ▸ coverAway_inv_unit r)

private lemma coverTransition_loc (q r : A[X]) (h : CoverCompatible q r) (v : CoverChart q) :
    coverTransition q r h (coverLoc q v) = coverReverse q r h v :=
  IsLocalization.Away.lift_eq _ _ _

private lemma coverTransition_inv (q r : A[X]) (h : CoverCompatible q r) :
    coverTransition q r h (coverAwayInv q) = coverAwayZ r := by
  have e := congrArg (coverTransition q r h) (coverAway_mul_inv q)
  rw [map_mul, map_one, coverTransition_loc, coverReverse_Z] at e
  apply (coverAway_inv_unit r).mul_right_inj.mp
  rw [e, mul_comm, coverAway_mul_inv]

private lemma coverTransition_double (q r : A[X]) (h : CoverCompatible q r) (h' : CoverCompatible r q) :
    (coverTransition r q h').comp (coverTransition q r h) = RingHom.id _ := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (coverZ q))
  apply coverHom_ext
  · intro a
    change coverTransition r q h' (coverTransition q r h (coverLoc q (coverC q a))) = _
    rw [coverTransition_loc, coverReverse_C, coverTransition_loc, coverReverse_C]
    rfl
  · change coverTransition r q h' (coverTransition q r h (coverAwayZ q)) = coverAwayZ q
    rw [coverTransition_loc, coverReverse_Z, coverTransition_inv]
  · change coverTransition r q h' (coverTransition q r h (coverAwayX q)) = coverAwayX q
    rw [coverTransition_loc, coverReverse_X, map_mul, map_pow, coverTransition_inv,
      coverTransition_loc, coverReverse_X, mul_assoc, ← mul_pow, mul_comm (coverAwayInv q),
      coverAway_mul_inv, one_pow, mul_one]

private def coverTransitionEquiv (q r : A[X])
    (h : CoverCompatible q r) (h' : CoverCompatible r q) : CoverAway q ≃+* CoverAway r :=
  { coverTransition q r h with
    invFun := coverTransition r q h'
    left_inv := RingHom.congr_fun (coverTransition_double q r h h')
    right_inv := RingHom.congr_fun (coverTransition_double r q h' h) }

private def compactTransition (m : A) : CoverAway (finiteQ m) ≃+* CoverAway (infinityQ m) :=
  coverTransitionEquiv _ _ (finiteToInfinity_check m) (infinityToFinite_check m)

end CompactChart

end

noncomputable section
section CompactScheme

open CategoryTheory.Limits Topology

variable {A : Type u} [CommRing A]

private abbrev compactQ (m : A) : Bool → A[X]
  | false => finiteQ m
  | true => infinityQ m

private abbrev compactChart (m : A) (k : Bool) :=
  Spec (CommRingCat.of (CoverChart (compactQ m k)))

private abbrev compactCommon (m : A) := Spec (CommRingCat.of (CoverAway (finiteQ m)))

private abbrev coverOverlapIn (q : A[X]) : Spec (CommRingCat.of (CoverAway q)) ⟶
    Spec (CommRingCat.of (CoverChart q)) := Spec.map (CommRingCat.ofHom (coverLoc q))

private def compactOverlap (m : A) (b : Bool) : compactCommon m ⟶ compactChart m b :=
  match b with
  | false => coverOverlapIn (finiteQ m)
  | true => (Scheme.Spec.mapIso (compactTransition m).toCommRingCatIso.op).inv ≫
      coverOverlapIn (infinityQ m)

private instance compactOverlap_open (m : A) (b : Bool) : IsOpenImmersion (compactOverlap m b) := by
  cases b
  · unfold compactOverlap
    infer_instance
  · unfold compactOverlap
    infer_instance

private lemma iso_comp_coverOverlap_range (q : A[X]) {Y : Scheme.{u}}
    (e : Y ≅ Spec (CommRingCat.of (CoverAway q))) :
    (e.hom ≫ coverOverlapIn q).opensRange = PrimeSpectrum.basicOpen (coverZ q) :=
  (Scheme.Hom.opensRange_comp_of_isIso e.hom (coverOverlapIn q)).trans
    (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (CoverChart q)) (coverZ q))

private lemma compactOverlap_range (m : A) (b : Bool) :
    (compactOverlap m b).opensRange = PrimeSpectrum.basicOpen (coverZ (compactQ m b)) := by
  cases b
  · exact Scheme.Hom.opensRange_localizationAway
      (R := CommRingCat.of (CoverChart (finiteQ m))) (coverZ (finiteQ m))
  · exact iso_comp_coverOverlap_range (infinityQ m)
      (Scheme.Spec.mapIso (compactTransition m).toCommRingCatIso.op).symm

private abbrev compactCoverScheme (m : A) := TwoGlue.glued (compactOverlap m)

private abbrev ratioZero (A : Type u) [CommRing A] := RatioRing (0 : A) 0 0 0

private def ratioZeroMap : ratioZero A →+* A[X] :=
  ratioLift 0 0 0 0 C X (by simp) (by simp)

private lemma ratioZeroMap_base (a : A) :
    ratioZeroMap (ratioBase (0 : A) 0 0 0 a) = C a :=
  ratioLift_base _ _ _ _ _ _ _ _ _

private lemma ratioZeroMap_ratio : ratioZeroMap (ratio (0 : A) 0 0 0) = X :=
  ratioLift_ratio _ _ _ _ _ _ _ _

private def ratioZeroEquiv : ratioZero A ≃+* A[X] := by
  let j : A[X] →+* ratioZero A :=
    eval₂RingHom (ratioBase 0 0 0 0) (ratio 0 0 0 0)
  have h₁ : j.comp ratioZeroMap = RingHom.id _ := by
    apply ratioHom_ext
    · intro a
      change j (ratioZeroMap (ratioBase 0 0 0 0 a)) = _
      rw [ratioZeroMap_base]
      exact eval₂_C _ _
    · change j (ratioZeroMap (ratio (0 : A) 0 0 0)) = _
      rw [ratioZeroMap_ratio]
      exact eval₂_X _ _
  have h₂ : ratioZeroMap.comp j = RingHom.id _ := by
    apply Polynomial.ringHom_ext
    · intro a
      change ratioZeroMap ((C a).eval₂ _ _) = _
      rw [eval₂_C, ratioZeroMap_base]
      rfl
    · change ratioZeroMap ((X : A[X]).eval₂ _ _) = _
      rw [eval₂_X, ratioZeroMap_ratio]
      rfl
  exact { ratioZeroMap with
    invFun := j
    left_inv := RingHom.congr_fun h₁
    right_inv := RingHom.congr_fun h₂ }

private abbrev compactLine (A : Type u) [CommRing A] := ratioScheme (0 : A) 0 0 0

private abbrev compactChartToLineRing (q : A[X]) : ratioZero A →+* CoverChart q :=
  (AdjoinRoot.of _).comp ratioZeroMap

private abbrev compactChartToLine (m : A) (k : Bool) :
    compactChart m k ⟶ ratioPairChart (0 : A) 0 0 0 k :=
  match k with
  | false => Spec.map (CommRingCat.ofHom (compactChartToLineRing (finiteQ m)))
  | true => Spec.map (CommRingCat.ofHom (compactChartToLineRing (infinityQ m)))

private def compactToLinePiece (m : A) (k : Bool) : compactChart m k ⟶ compactLine A :=
  compactChartToLine m k ≫ ratioIncl 0 0 0 0 k

private def compactAwayRing (q : A[X]) : RatioOverlap (0 : A) 0 0 0 →+* CoverAway q :=
  IsLocalization.Away.lift (ratio (0 : A) 0 0 0) (g := (coverLoc q).comp (compactChartToLineRing q))
    (by
      change IsUnit (coverLoc q ((AdjoinRoot.of _) (ratioZeroMap (ratio 0 0 0 0))))
      rw [ratioZeroMap_ratio]
      exact IsLocalization.Away.algebraMap_isUnit (coverZ q))

private lemma compactAwayRing_loc (q : A[X]) (y : ratioZero A) :
    compactAwayRing q (ratioLoc (0 : A) 0 0 0 y) =
      coverLoc q (compactChartToLineRing q y) :=
  IsLocalization.Away.lift_eq _ _ _

private lemma compactAwayRing_inv (q : A[X]) :
    compactAwayRing q (ratioInv (0 : A) 0 0 0) = coverAwayInv q := by
  have e := congrArg (compactAwayRing q) (ratio_mul_inv (0 : A) 0 0 0)
  rw [map_mul, map_one, compactAwayRing_loc] at e
  change coverLoc q ((AdjoinRoot.of _) (ratioZeroMap (ratio 0 0 0 0))) * _ = 1 at e
  rw [ratioZeroMap_ratio] at e
  apply (IsLocalization.Away.algebraMap_isUnit (S := CoverAway q) (coverZ q)).mul_right_inj.mp
  rw [e, coverAway_mul_inv]

private lemma compactLine_overlap_ring (m : A) :
    ((compactTransition m).symm.toRingHom.comp (coverLoc (infinityQ m))).comp
        (compactChartToLineRing (infinityQ m)) =
      ((compactAwayRing (finiteQ m)).comp (ratioReverse (0 : A) 0 0 0)) := by
  apply ratioHom_ext
  · intro a
    change coverTransition _ _ (infinityToFinite_check m)
      (coverLoc (infinityQ m) ((AdjoinRoot.of _) (ratioZeroMap (ratioBase 0 0 0 0 a)))) =
        compactAwayRing (finiteQ m) (ratioReverse 0 0 0 0 (ratioBase 0 0 0 0 a))
    rw [ratioZeroMap_base]
    change coverTransition _ _ (infinityToFinite_check m)
      (coverLoc (infinityQ m) (coverC (infinityQ m) a)) = _
    rw [coverTransition_loc, coverReverse_C, ratioReverse_base, compactAwayRing_loc]
    change _ = coverLoc (finiteQ m) ((AdjoinRoot.of _) (ratioZeroMap (ratioBase 0 0 0 0 a)))
    rw [ratioZeroMap_base]
    rfl
  · simp only [RingHom.comp_apply, ratioReverse_ratio, compactAwayRing_inv]
    change coverTransition _ _ (infinityToFinite_check m)
      (coverLoc (infinityQ m) ((AdjoinRoot.of _) (ratioZeroMap (ratio 0 0 0 0)))) = _
    rw [ratioZeroMap_ratio, coverTransition_loc, coverReverse_Z]

set_option maxHeartbeats 1400000 in
private lemma compactToLine_overlap (m : A) :
    compactOverlap m false ≫ compactToLinePiece m false =
      compactOverlap m true ≫ compactToLinePiece m true := by
  let l : compactCommon m ⟶ overlapSpec (0 : A) 0 0 0 :=
    Spec.map (CommRingCat.ofHom (compactAwayRing (finiteQ m)))
  have hl : compactOverlap m false ≫ compactChartToLine m false = l ≫ overlapIn 0 0 0 0 := by
    change Spec.map (CommRingCat.ofHom (coverLoc (finiteQ m))) ≫
      Spec.map (CommRingCat.ofHom (compactChartToLineRing (finiteQ m))) =
      Spec.map (CommRingCat.ofHom (compactAwayRing (finiteQ m))) ≫
        Spec.map (CommRingCat.ofHom (ratioLoc (0 : A) 0 0 0))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (fun x => (compactAwayRing_loc (finiteQ m) x).symm)
  have hr : compactOverlap m true ≫ compactChartToLine m true =
      l ≫ (overlapSwap (0 : A) 0 0 0).hom ≫ overlapIn 0 0 0 0 := by
    change (Spec.map (CommRingCat.ofHom (compactTransition m).symm.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (coverLoc (infinityQ m)))) ≫
        Spec.map (CommRingCat.ofHom (compactChartToLineRing (infinityQ m))) =
      Spec.map (CommRingCat.ofHom (compactAwayRing (finiteQ m))) ≫
        Spec.map (CommRingCat.ofHom (ratioTransition (0 : A) 0 0 0)) ≫
          Spec.map (CommRingCat.ofHom (ratioLoc (0 : A) 0 0 0))
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    simp only [← CommRingCat.ofHom_comp]
    congr 2
    rw [compactLine_overlap_ring]
    congr 1
    exact RingHom.ext (fun x => (ratioTransition_apply (0 : A) 0 0 0 x).symm)
  unfold compactToLinePiece
  rw [← Category.assoc, ← Category.assoc, hl, hr, Category.assoc, Category.assoc,
    Category.assoc, ratioIncl_glue]

private def compactToLine (m : A) : compactCoverScheme m ⟶ compactLine A :=
  TwoGlue.desc (compactOverlap m) (compactToLinePiece m) (compactToLine_overlap m)

private lemma compactChart_finite [Nontrivial A] (q : A[X]) :
    IsFinite (Spec.map (CommRingCat.ofHom (compactChartToLineRing q))) := by
  apply (IsFinite.SpecMap_iff _).mpr
  change RingHom.Finite ((AdjoinRoot.of (coverPolynomial q)).comp ratioZeroMap)
  have hf : RingHom.Finite (AdjoinRoot.of (coverPolynomial q)) := by
    letI := coverChart_finite q
    exact RingHom.finite_algebraMap.mpr inferInstance
  exact hf.comp (RingHom.Finite.of_surjective _ (ratioZeroEquiv (A := A)).surjective)

private lemma compactToLinePiece_other (m : A) (k : Bool) (y : compactChart m (!k))
    (hy : compactToLinePiece m (!k) y ∈ (ratioIncl (0 : A) 0 0 0 k).opensRange) :
    y ∈ (compactOverlap m (!k)).opensRange := by
  rw [compactOverlap_range]
  obtain ⟨z, hz⟩ := Scheme.Hom.mem_opensRange.mp hy
  cases k
  · have h : ratioIncl (0 : A) 0 0 0 false z =
        ratioIncl (0 : A) 0 0 0 true (compactChartToLine m true y) := hz
    obtain ⟨l, _, hl⟩ := ratioChart_intersection (0 : A) 0 0 0 z _ h
    have hot : compactChartToLine m true y ∈ (overlapIn (0 : A) 0 0 0).opensRange :=
      ⟨_, hl⟩
    rw [show (overlapIn (0 : A) 0 0 0).opensRange = PrimeSpectrum.basicOpen (ratio (0 : A) 0 0 0) from
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (ratioZero A)) (ratio (0 : A) 0 0 0)] at hot
    change (AdjoinRoot.of (coverPolynomial (infinityQ m))) (ratioZeroMap (ratio (0 : A) 0 0 0)) ∉ y.asIdeal at hot
    rwa [ratioZeroMap_ratio] at hot
  · have h : ratioIncl (0 : A) 0 0 0 false (compactChartToLine m false y) =
        ratioIncl (0 : A) 0 0 0 true z := hz.symm
    obtain ⟨l, hl, _⟩ := ratioChart_intersection (0 : A) 0 0 0 _ z h
    have hot : compactChartToLine m false y ∈ (overlapIn (0 : A) 0 0 0).opensRange :=
      ⟨l, hl⟩
    rw [show (overlapIn (0 : A) 0 0 0).opensRange = PrimeSpectrum.basicOpen (ratio (0 : A) 0 0 0) from
      Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of (ratioZero A)) (ratio (0 : A) 0 0 0)] at hot
    change (AdjoinRoot.of (coverPolynomial (finiteQ m))) (ratioZeroMap (ratio (0 : A) 0 0 0)) ∉ y.asIdeal at hot
    rwa [ratioZeroMap_ratio] at hot

private lemma compactToLine_proper [Nontrivial A] (m : A) : IsProper (compactToLine m) := by
  let j (k : Bool) := ratioIncl (0 : A) 0 0 0 k
  let U (k : Bool) := (j k).opensRange
  let p (k : Bool) := compactChartToLine m k ≫ (j k).isoOpensRange.hom
  have hp (k : Bool) : compactToLinePiece m k = p k ≫ (U k).ι := by
    simp only [p, U, Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
    rfl
  have hU : ⨆ k, U k = ⊤ := (ratioCover (0 : A) 0 0 0).iSup_opensRange
  refine TwoGlue.localAtTarget (compactOverlap m) (@IsProper : MorphismProperty Scheme.{u}) U hU _
    (compactToLine_overlap m) p hp (compactToLinePiece_other m) ?_
  intro k
  unfold p
  apply (MorphismProperty.cancel_right_of_respectsIso (P := @IsProper) _ _).mpr
  cases k
  · letI := compactChart_finite (finiteQ m)
    exact inferInstanceAs (IsProper (Spec.map (CommRingCat.ofHom (compactChartToLineRing (finiteQ m)))))
  · letI := compactChart_finite (infinityQ m)
    exact inferInstanceAs (IsProper (Spec.map (CommRingCat.ofHom (compactChartToLineRing (infinityQ m)))))

private abbrev compactStructure (m : A) : compactCoverScheme m ⟶ Spec (CommRingCat.of A) :=
  compactToLine m ≫ ratioToBase (0 : A) 0 0 0

private lemma compactStructure_proper [Nontrivial A] (m : A) :
    IsProper (compactStructure m) := by
  letI := compactToLine_proper m
  letI := ratioProper (0 : A) 0 0 0
  unfold compactStructure
  infer_instance

end CompactScheme

end

noncomputable section

section
variable {A : Type u} [CommRing A]

private lemma finiteQEven (m : A) : negateCoordinate (finiteQ m) = finiteQ m := by
  change ((X ^ 2 - 1) ^ 2 - C m).comp (-X) = _
  simp [finiteQ, sub_comp, pow_comp, X_comp, even_two.neg_pow]

private lemma compactEven (m : A) (b : Bool) :
    negateCoordinate (compactQ m b) = compactQ m b := by
  cases b
  · exact finiteQEven m
  · exact infinityCoverRhs_even m 1

private lemma negateCoverZ (q : A[X]) (e : negateCoordinate q = q) :
    coverNegate q e (coverZ q) = -coverZ q := by
  rw [coverZ, coverNegate_of]
  change AdjoinRoot.of (coverPolynomial q) (X.comp (-X)) = _
  rw [X_comp, map_neg]

private lemma negateCoverC (q : A[X]) (e : negateCoordinate q = q) (x : A) :
    coverNegate q e (coverC q x) = coverC q x := by
  change coverNegate q e (AdjoinRoot.of _ (C x)) = _
  rw [coverNegate_of]
  change AdjoinRoot.of (coverPolynomial q) ((C x).comp (-X)) = _
  rw [C_comp]
  rfl

private lemma negateCoverZ_unit (q : A[X]) (e : negateCoordinate q = q) :
    IsUnit (((coverLoc q).comp (coverNegate q e)) (coverZ q)) := by
  rw [RingHom.comp_apply, negateCoverZ, map_neg]
  exact (IsLocalization.Away.algebraMap_isUnit (S := CoverAway q) (coverZ q)).neg

private def coverNegAway (q : A[X]) (e : negateCoordinate q = q) : CoverAway q →+* CoverAway q :=
  IsLocalization.Away.lift _ (g := (coverLoc q).comp (coverNegate q e)) (negateCoverZ_unit q e)

private lemma coverNegAway_loc (q : A[X]) (e : negateCoordinate q = q) (x : CoverChart q) :
    coverNegAway q e (coverLoc q x) = coverLoc q (coverNegate q e x) :=
  IsLocalization.Away.lift_eq _ _ _

private lemma coverNegAway_inv (q : A[X]) (e : negateCoordinate q = q) :
    coverNegAway q e (coverAwayInv q) = -coverAwayInv q := by
  have he := congrArg (coverNegAway q e) (coverAway_mul_inv q)
  rw [map_mul, map_one, coverNegAway_loc, negateCoverZ, map_neg] at he
  apply (negateCoverZ_unit q e).mul_right_inj.mp
  rw [RingHom.comp_apply, negateCoverZ, map_neg, he, neg_mul_neg, coverAway_mul_inv]

private lemma coverNeg_comm (q r : A[X]) (eq : negateCoordinate q = q)
    (er : negateCoordinate r = r) (h : CoverCompatible q r) :
    (coverTransition q r h).comp ((coverLoc q).comp (coverNegate q eq)) =
    (coverNegAway r er).comp ((coverTransition q r h).comp (coverLoc q)) := by
  apply coverHom_ext
  · intro x
    change coverTransition q r h (coverLoc q (coverNegate q eq (coverC q x))) =
      coverNegAway r er (coverTransition q r h (coverLoc q (coverC q x)))
    rw [negateCoverC, coverTransition_loc, coverReverse_C, coverNegAway_loc, negateCoverC]
  · simp only [RingHom.comp_apply, negateCoverZ, map_neg, coverTransition_loc,
      coverReverse_Z, coverNegAway_inv]
  · change coverTransition q r h (coverLoc q (coverNegate q eq (coverX q))) =
      coverNegAway r er (coverTransition q r h (coverLoc q (coverX q)))
    rw [show coverNegate q eq (coverX q) = -coverX q from coverNegate_root _ _,
      map_neg, map_neg, coverTransition_loc, coverReverse_X, map_mul, map_pow, coverNegAway_inv,
      even_two.neg_pow, coverNegAway_loc, coverNegate_root, map_neg, neg_mul]

private abbrev coverSwitch (m : A) (b : Bool) : compactChart m b ⟶ compactChart m b :=
  Spec.map (CommRingCat.ofHom (coverNegate _ (compactEven m b)))

private abbrev overlapSwitch (m : A) : compactCommon m ⟶ compactCommon m :=
  Spec.map (CommRingCat.ofHom (coverNegAway _ (finiteQEven m)))

private lemma coverSwitch_square (m : A) (b : Bool) :
    coverSwitch m b ≫ coverSwitch m b = 𝟙 _ := by
  unfold coverSwitch
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show
    (coverNegate _ (compactEven m b)).comp (coverNegate _ (compactEven m b)) =
      RingHom.id _ from RingHom.ext (coverNegate_involutive _ _)]
  exact Scheme.Spec.map_id _

set_option maxHeartbeats 1000000 in
private lemma coverSwitch_overlap (m : A) (b : Bool) :
    compactOverlap m b ≫ coverSwitch m b = overlapSwitch m ≫ compactOverlap m b := by
  cases b
  · change Spec.map (CommRingCat.ofHom (coverLoc (finiteQ m))) ≫
      Spec.map (CommRingCat.ofHom (coverNegate _ (finiteQEven m))) =
      Spec.map (CommRingCat.ofHom (coverNegAway _ (finiteQEven m))) ≫
        Spec.map (CommRingCat.ofHom (coverLoc (finiteQ m)))
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext (fun x => (coverNegAway_loc _ _ x).symm)
  · let t := coverTransition _ _ (infinityToFinite_check m)
    change (Spec.map (CommRingCat.ofHom t) ≫
        Spec.map (CommRingCat.ofHom (coverLoc (infinityQ m)))) ≫
        Spec.map (CommRingCat.ofHom (coverNegate _ (infinityCoverRhs_even m 1))) =
      Spec.map (CommRingCat.ofHom (coverNegAway _ (finiteQEven m))) ≫
        Spec.map (CommRingCat.ofHom t) ≫ Spec.map (CommRingCat.ofHom (coverLoc (infinityQ m)))
    rw [Category.assoc, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    simp only [← CommRingCat.ofHom_comp]
    exact congrArg (fun f : CoverChart (infinityQ m) →+* CoverAway (finiteQ m) =>
      Spec.map (CommRingCat.ofHom f)) (coverNeg_comm _ _ (infinityCoverRhs_even m 1)
        (finiteQEven m) (infinityToFinite_check m))

private abbrev compactSwitch (m : A) : compactCoverScheme m ⟶ compactCoverScheme m :=
  TwoGlue.sideMap (compactOverlap m) (coverSwitch m) (overlapSwitch m) (coverSwitch_overlap m)

private abbrev chartIn (m : A) (b : Bool) : compactChart m b ⟶ compactCoverScheme m :=
  TwoGlue.incl (compactOverlap m) b

private lemma compactSwitch_in (m : A) (b : Bool) :
    chartIn m b ≫ compactSwitch m = coverSwitch m b ≫ chartIn m b :=
  TwoGlue.sideMap_incl _ _ _ _ _

private lemma compactSwitch_square (m : A) :
    compactSwitch m ≫ compactSwitch m = 𝟙 _ :=
  TwoGlue.sideMap_sq _ _ _ _ (coverSwitch_square m)

private lemma compactChart_comp (q : A[X]) :
    Spec.map (CommRingCat.ofHom (compactChartToLineRing q)) ≫
      ratioChartToBase (0 : A) 0 0 0 = Spec.map (CommRingCat.ofHom (coverC q)) := by
  unfold ratioChartToBase
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  apply RingHom.ext
  intro a
  change AdjoinRoot.of _ (ratioZeroMap (ratioBase (0 : A) 0 0 0 a)) = _
  rw [ratioZeroMap_base]
  rfl

private lemma compactStructure_in (m : A) (b : Bool) :
    chartIn m b ≫ compactStructure m = Spec.map (CommRingCat.ofHom (coverC (compactQ m b))) := by
  unfold chartIn compactStructure compactToLine
  rw [← Category.assoc, TwoGlue.incl_desc, compactToLinePiece, Category.assoc]
  cases b
  · rw [ratioIncl_toBase_false]
    exact compactChart_comp (finiteQ m)
  · rw [ratioIncl_toBase_true]
    exact compactChart_comp (infinityQ m)

private lemma compactSwitch_over (m : A) :
    compactSwitch m ≫ compactStructure m = compactStructure m := by
  apply TwoGlue.hom_ext
  intro b
  change chartIn m b ≫ _ = chartIn m b ≫ _
  rw [← Category.assoc, compactSwitch_in, Category.assoc, compactStructure_in]
  unfold coverSwitch
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, show
    (coverNegate _ (compactEven m b)).comp (coverC _) = coverC _ from
      RingHom.ext (negateCoverC _ (compactEven m b))]

end
end

noncomputable section

section
variable {A : Type u} [CommRing A]

private abbrev infinityWindow (m : A) : (compactChart m true).Opens :=
  PrimeSpectrum.basicOpen (coverZ (infinityQ m) ^ 2 - 1) ⊓
  PrimeSpectrum.basicOpen (coverX (infinityQ m))

private abbrev infinityIncl (m : A) : (infinityWindow m).toScheme ⟶ compactCoverScheme m :=
  (infinityWindow m).ι ≫ chartIn m true

private abbrev infinityOpen (m : A) : (compactCoverScheme m).Opens :=
  (infinityIncl m).opensRange

private lemma infinity_eq (m : A) :
    coverX (infinityQ m) ^ 2 =
      (1 - coverZ (infinityQ m) ^ 2) ^ 2 -
        coverC (infinityQ m) m * coverZ (infinityQ m) ^ 4 := by
  have h := AdjoinRoot.eval₂_root (coverPolynomial (infinityQ m))
  rw [eval_coverPolynomial] at h
  let j := AdjoinRoot.of (coverPolynomial (infinityQ m))
  have e : coverX (infinityQ m) ^ 2 = j ((1 - X ^ 2) ^ 2 - C (m * 1) * X ^ 4) :=
    sub_eq_zero.mp h
  rw [mul_one, map_sub j, map_pow j, map_sub j, map_one j, map_pow j, map_mul j, map_pow j] at e
  exact e

private lemma infinity_mem (m : A) (x : compactChart m true)
    (h : coverZ (infinityQ m) ∈ x.asIdeal) : x ∈ infinityWindow m := by
  let I := x.asIdeal
  have h2 := I.pow_mem_of_mem h 2 (by decide)
  have h4 := I.pow_mem_of_mem h 4 (by decide)
  have hn : (1 : CoverChart (infinityQ m)) ∉ I := fun h₁ =>
    x.isPrime.ne_top (I.eq_top_of_isUnit_mem h₁ isUnit_one)
  have hd : coverZ (infinityQ m) ^ 2 - 1 ∉ I := by
    intro e
    apply hn
    simpa only [sub_sub_cancel] using I.sub_mem h2 e
  refine ⟨hd, ?_⟩
  intro he
  have hx := I.pow_mem_of_mem he 2 (by decide)
  rw [infinity_eq] at hx
  have hm : (1 - coverZ (infinityQ m) ^ 2) ^ 2 ∈ I :=
    (I.sub_mem_iff_left (I.mul_mem_left _ h4)).mp hx
  have h' := x.isPrime.mem_of_pow_mem _ hm
  exact hn ((I.sub_mem_iff_left h2).mp h')

private lemma compactCover_union (m : A) (z : compactCoverScheme m) :
    z ∈ (chartIn m false).opensRange ∨ z ∈ infinityOpen m := by
  obtain ⟨b, y, rfl⟩ := TwoGlue.covers (compactOverlap m) z
  cases b
  · exact Or.inl ⟨y, rfl⟩
  · by_cases h : coverZ (infinityQ m) ∈ y.asIdeal
    · exact Or.inr ⟨⟨y, infinity_mem m y h⟩, rfl⟩
    · left
      apply TwoGlue.mem_other (compactOverlap m) true
      rw [compactOverlap_range]
      exact h

private lemma compactCover_meet (m : A) (x : compactChart m false)
    (hx : chartIn m false x ∈ infinityOpen m) :
    coverZ (finiteQ m) ^ 2 - 1 ∉ x.asIdeal := by
  obtain ⟨y, hy⟩ := Scheme.Hom.mem_opensRange.mp hx
  have h : chartIn m false x ∈ (chartIn m true).opensRange := ⟨y.val, hy⟩
  obtain ⟨w, hw⟩ := Scheme.Hom.mem_opensRange.mp
    ((TwoGlue.mem_other_iff (compactOverlap m) false x).mp h)
  have hw' : compactOverlap m true w = y.val := by
    apply (chartIn m true).injective
    change (compactOverlap m true ≫ TwoGlue.incl (compactOverlap m) true) w = _
    rw [TwoGlue.incl_center, ← TwoGlue.incl_center (compactOverlap m) false,
      Scheme.Hom.comp_apply, hw]
    exact hy.symm
  have hn : coverZ (infinityQ m) ^ 2 - 1 ∉ (compactOverlap m true w).asIdeal := by
    rw [hw']
    exact y.property.1
  let q := finiteQ m
  let r := infinityQ m
  change coverTransition r q (infinityToFinite_check m) (coverLoc r (coverZ r ^ 2 - 1)) ∉ w.asIdeal at hn
  rw [map_sub, map_one, map_pow, map_sub, map_one, map_pow, coverTransition_loc, coverReverse_Z] at hn
  intro ht
  rw [← hw] at ht
  change coverLoc q (coverZ q ^ 2 - 1) ∈ w.asIdeal at ht
  rw [map_sub, map_one, map_pow] at ht
  apply hn
  have hz : (coverAwayZ q) ^ 2 * (coverAwayInv q) ^ 2 = 1 := by
    rw [← mul_pow, coverAway_mul_inv, one_pow]
  have eq : coverAwayInv q ^ 2 - 1 =
      -(coverAwayInv q ^ 2) * (coverAwayZ q ^ 2 - 1) := by linear_combination hz
  rw [eq]
  exact w.asIdeal.mul_mem_left _ ht

private lemma compactSwitch_infinity (m : A) (x : compactCoverScheme m) (hx : x ∈ infinityOpen m) :
    compactSwitch m x ∈ infinityOpen m := by
  obtain ⟨y, rfl⟩ := Scheme.Hom.mem_opensRange.mp hx
  change (chartIn m true ≫ compactSwitch m) y.val ∈ _
  rw [compactSwitch_in]
  have h : coverSwitch m true y.val ∈ infinityWindow m := by
    constructor
    · change coverNegate _ (infinityCoverRhs_even m 1) (coverZ (infinityQ m) ^ 2 - 1) ∉ y.val.asIdeal
      rw [map_sub, map_one, map_pow, negateCoverZ, even_two.neg_pow]
      exact y.property.1
    · change coverNegate _ (infinityCoverRhs_even m 1) (coverX (infinityQ m)) ∉ y.val.asIdeal
      rw [coverNegate_root]
      exact (not_congr y.val.asIdeal.neg_mem_iff).mpr y.property.2
  exact ⟨⟨_, h⟩, rfl⟩

private lemma infinityAction (m : A) :
    ∃ b : (infinityOpen m).toScheme ⟶ (infinityOpen m).toScheme,
      b ≫ b = 𝟙 _ ∧ b ≫ (infinityOpen m).ι = (infinityOpen m).ι ≫ compactSwitch m := by
  let V := infinityOpen m
  have hsub : Set.range (V.ι ≫ compactSwitch m) ⊆ Set.range V.ι := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, compactSwitch_infinity m x.val x.property⟩, rfl⟩
  let b := IsOpenImmersion.lift V.ι (V.ι ≫ compactSwitch m) hsub
  have e : b ≫ V.ι = V.ι ≫ compactSwitch m := IsOpenImmersion.lift_fac _ _ _
  refine ⟨b, ?_, e⟩
  apply (cancel_mono V.ι).mp
  rw [Category.assoc, e, ← Category.assoc, e, Category.assoc, compactSwitch_square,
    Category.comp_id, Category.id_comp]

end
end

noncomputable section
open TwoGlue
section
variable {k : Type u} [Field k] [CharZero k]

private abbrev productParam (k : Type u) [Field k] : BaseRing k := C X * X
private abbrev baseSpec (k : Type u) [Field k] : Scheme.{u} := Spec (CommRingCat.of (BaseRing k))

private abbrev finiteIncl : DoubleSpec k ⟶ compactCoverScheme (productParam k) :=
  chartIn (productParam k) false

private instance : IsOpenImmersion (finiteIncl (k := k)) :=
  inferInstanceAs (IsOpenImmersion (chartIn (productParam k) false))

private instance infinityOverlapIso :
    IsIso (finiteBlow ∣_ (finiteIncl (k := k) ⁻¹ᵁ infinityOpen (productParam k))) :=
  finiteBlow_iso _ (compactCover_meet (productParam k))

private abbrev TotalCurve (k : Type u) [Field k] [CharZero k] :=
  patched finiteBlow finiteIncl (infinityOpen (productParam k))

private abbrev contraction : TotalCurve k ⟶ compactCoverScheme (productParam k) :=
  patchMap finiteBlow finiteIncl (infinityOpen (productParam k))

private abbrev family : TotalCurve k ⟶ baseSpec k :=
  contraction ≫ compactStructure (productParam k)

private abbrev finitePart : FinResolved k ⟶ TotalCurve k :=
  patchMain finiteBlow finiteIncl (infinityOpen (productParam k))

private instance : IsOpenImmersion (finitePart (k := k)) :=
  inferInstanceAs (IsOpenImmersion
    (incl (patchOverlap finiteBlow finiteIncl (infinityOpen (productParam k))) false))

private lemma family_proper : IsProper (family (k := k)) := by
  letI : IsProper (contraction (k := k)) :=
    patchProper _ _ _ (compactCover_union (productParam k)) finiteBlow_proper
  letI := compactStructure_proper (productParam k)
  unfold family
  infer_instance

private lemma family_fp : LocallyOfFinitePresentation (family (k := k)) := by
  letI := family_proper (k := k)
  rw [LocallyOfFinitePresentation.iff_locallyOfFiniteType]
  infer_instance

private lemma base_two_unit (s : baseSpec k) :
    IsUnit (2 : (baseSpec k).presheaf.stalk s) := by
  let φ : k →+* (baseSpec k).presheaf.stalk s :=
    (((Scheme.ΓSpecIso (CommRingCat.of (BaseRing k))).inv ≫
      (baseSpec k).presheaf.germ ⊤ s (by simp)).hom).comp (C.comp C)
  simpa only [map_ofNat] using (ground_two_unit (k := k)).map φ

private lemma family_action :
    ∃ τ : Aut (TotalCurve k), τ * τ = 1 ∧ τ.hom ≫ family = family ∧
      finitePart ≫ τ.hom = finiteAction ≫ finitePart := by
  let m := productParam k
  obtain ⟨b, hb, eb⟩ := infinityAction m
  have hmain : finiteAction ≫ finiteBlow ≫ finiteIncl =
      finiteBlow ≫ finiteIncl ≫ compactSwitch m := by
    rw [← Category.assoc, finiteAction_over, Category.assoc]
    exact congrArg (fun f => finiteBlow ≫ f) (compactSwitch_in m false).symm
  obtain ⟨a, ha, ea, hpart⟩ := patchAction finiteBlow finiteIncl (infinityOpen m)
    finiteAction b (compactSwitch m) finiteAction_square hb hmain eb
  let τ : Aut (TotalCurve k) := ⟨a, a, ha, ha⟩
  refine ⟨τ, ?_, ?_, hpart⟩
  · apply Iso.ext
    exact ha
  · change a ≫ contraction ≫ compactStructure m = contraction ≫ compactStructure m
    change a ≫ contraction = contraction ≫ compactSwitch m at ea
    rw [← Category.assoc, ea, Category.assoc, compactSwitch_over]

end
end



noncomputable section
namespace Nodal
open MvPolynomial

variable {σ : Type v} {R : Type u} [CommRing R] [Nontrivial R]

private def reducedMonomials (m : MonomialOrder σ) (b : MvPolynomial σ R) :
    Set (σ →₀ ℕ) := {d | ¬ m.degree b ≤ d}

private def principalNormalForm (m : MonomialOrder σ) (b : MvPolynomial σ R)
    (hb : IsUnit (m.leadingCoeff b)) :
    restrictSupport R (reducedMonomials m b) ≃ₗ[R] (MvPolynomial σ R ⧸ Ideal.span {b}) := by
  let q : MvPolynomial σ R →ₐ[R] MvPolynomial σ R ⧸ Ideal.span {b} := Ideal.Quotient.mkₐ R _
  let f := q.toLinearMap.comp (restrictSupport R (reducedMonomials m b)).subtype
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · apply (LinearMap.ker_eq_bot).mp
    apply eq_bot_iff.mpr
    intro p hp
    change Ideal.Quotient.mk (Ideal.span {b}) (p : MvPolynomial σ R) = 0 at hp
    have hp' := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hp)
    obtain ⟨g, hg⟩ := hp'
    by_contra hn
    have hpn : (p : MvPolynomial σ R) ≠ 0 := fun h => hn (by simpa using Subtype.ext h)
    have hgn : g ≠ 0 := fun h => hpn (by rw [hg, h, mul_zero])
    have hd := m.degree_mul_of_left_mem_nonZeroDivisors hb.mem_nonZeroDivisors hgn
    have hm : m.degree (p : MvPolynomial σ R) ∈ (p : MvPolynomial σ R).support :=
      m.degree_mem_support hpn
    have hi := p.property hm
    change ¬ m.degree b ≤ m.degree (p : MvPolynomial σ R) at hi
    rw [hg, hd] at hi
    exact hi le_self_add
  · intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨g, r, h, _, hr⟩ := m.div_single hb p
    refine ⟨⟨r, hr⟩, ?_⟩
    change Ideal.Quotient.mk (Ideal.span {b}) r = Ideal.Quotient.mk (Ideal.span {b}) p
    have hz : Ideal.Quotient.mk (Ideal.span {b}) b = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    rw [h, map_add, map_mul, hz, mul_zero, zero_add]

private lemma principalPolynomialFree (m : MonomialOrder σ) (b : MvPolynomial σ R)
    (hb : IsUnit (m.leadingCoeff b)) : Module.Free R (MvPolynomial σ R ⧸ Ideal.span {b}) :=
  Module.Free.of_basis ((basisRestrictSupport R (reducedMonomials m b)).map (principalNormalForm m b hb))

private abbrev incidenceExponent : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 2

private def incidencePolynomial (s t : R) : MvPolynomial (Fin 2) R :=
  monomial incidenceExponent 2 +
    (monomial (Finsupp.single 0 2) (-s) + monomial (Finsupp.single 0 1) (-2) + MvPolynomial.C (-t))

private lemma incidencePolynomial_lead (s t : R) (h2 : IsUnit (2 : R)) :
    MonomialOrder.degLex.leadingCoeff (incidencePolynomial s t) = 2 := by
  let b : MvPolynomial (Fin 2) R := monomial incidenceExponent 2
  let r : MvPolynomial (Fin 2) R :=
    monomial (Finsupp.single 0 2) (-s) + monomial (Finsupp.single 0 1) (-2) + MvPolynomial.C (-t)
  have hd : r.totalDegree ≤ 2 := calc
    _ ≤ max (max (monomial (Finsupp.single 0 2) (-s) : MvPolynomial (Fin 2) R).totalDegree
        (monomial (Finsupp.single 0 1) (-2) : MvPolynomial (Fin 2) R).totalDegree) 0 := by
      exact (totalDegree_add _ _).trans (max_le_max (totalDegree_add _ _) (by simp))
    _ ≤ 2 := by
      apply max_le
      · apply max_le
        · simpa using totalDegree_monomial_le (Finsupp.single (0 : Fin 2) 2) (-s)
        · exact (totalDegree_monomial_le (Finsupp.single (0 : Fin 2) 1) (-2 : R)).trans (by simp)
      · decide
  have hb : b.totalDegree = 3 := by
    rw [totalDegree_monomial _ h2.ne_zero]
    change Finsupp.degree incidenceExponent = 3
    simp only [incidenceExponent, map_add, Finsupp.degree_single]
  have hbr : MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree r) <
      MonomialOrder.degLex.toSyn (MonomialOrder.degLex.degree b) := by
    apply MonomialOrder.degLex_lt_iff.mpr
    apply Finsupp.DegLex.lt_iff.mpr
    left
    simp only [ofDegLex_toDegLex, MvPolynomial.degree_degLexDegree]
    omega
  change MonomialOrder.degLex.leadingCoeff (b + r) = 2
  rw [MonomialOrder.leadingCoeff_add_of_lt hbr]
  classical
  have hdeg : MonomialOrder.degLex.degree b = incidenceExponent := by
    change MonomialOrder.degLex.degree (monomial incidenceExponent (2 : R)) = incidenceExponent
    rw [MonomialOrder.degree_monomial, if_neg h2.ne_zero]
  rw [MonomialOrder.leadingCoeff, hdeg]
  change coeff incidenceExponent (monomial incidenceExponent (2 : R)) = 2
  rw [MvPolynomial.coeff_monomial, if_pos rfl]

private lemma incidencePolynomial_free (s t : R) (h2 : IsUnit (2 : R)) :
    Module.Free R (MvPolynomial (Fin 2) R ⧸ Ideal.span {incidencePolynomial s t}) := by
  apply principalPolynomialFree MonomialOrder.degLex
  rwa [incidencePolynomial_lead s t h2]

omit [Nontrivial R] in
private lemma incidencePolynomial_equation (s t : R) :
    incidencePolynomial s t =
      MvPolynomial.X 0 * (MvPolynomial.C (2 : R) * (MvPolynomial.X 1 ^ 2 - 1) - MvPolynomial.C s * MvPolynomial.X 0) - MvPolynomial.C t := by
  have hb : (monomial incidenceExponent (2 : R) : MvPolynomial (Fin 2) R) =
      MvPolynomial.C (2 : R) * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, MvPolynomial.C_mul_monomial, mul_one]
  have hs : (monomial (Finsupp.single 0 2) (-s) : MvPolynomial (Fin 2) R) =
      MvPolynomial.C (-s) * MvPolynomial.X 0 ^ 2 := MvPolynomial.C_mul_X_pow_eq_monomial.symm
  have ht : (monomial (Finsupp.single 0 1) (-2 : R) : MvPolynomial (Fin 2) R) =
      MvPolynomial.C (-2 : R) * MvPolynomial.X 0 := MvPolynomial.C_mul_X_eq_monomial.symm
  rw [incidencePolynomial, hb, hs, ht, map_neg, map_neg, map_neg]
  ring

variable {A B T : Type u} [CommRing A] [CommRing B] [CommRing T]

structure Model (s t : A) (f : A →+* B) (b z : B) : Prop where
  relation : b * (2 * (z ^ 2 - 1) - f s * b) = f t
  unique : ∀ {L : Type u} [CommRing L] {g h : B →+* L},
    (∀ a, g (f a) = h (f a)) → g b = h b → g z = h z → g = h
  exists_lift : ∀ {L : Type u} [CommRing L] (g : A →+* L) (x y : L),
    x * (2 * (y ^ 2 - 1) - g s * x) = g t →
      ∃ l : B →+* L, (∀ a, l (f a) = g a) ∧ l b = x ∧ l z = y

abbrev Plane (s t : A) := MvPolynomial (Fin 2) A ⧸ Ideal.span {incidencePolynomial s t}

abbrev planeMap (s t : A) : MvPolynomial (Fin 2) A →+* Plane s t :=
  Ideal.Quotient.mk _

abbrev planeB (s t : A) : Plane s t := planeMap s t (MvPolynomial.X 0)
abbrev planeZ (s t : A) : Plane s t := planeMap s t (MvPolynomial.X 1)
abbrev planeBase (s t : A) : A →+* Plane s t := (planeMap s t).comp (MvPolynomial.C : A →+* MvPolynomial (Fin 2) A)

lemma planeRelation (s t : A) : planeB s t *
    (2 * (planeZ s t ^ 2 - 1) - planeBase s t s * planeB s t) = planeBase s t t := by
  have h : planeMap s t (incidencePolynomial s t) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have hh := (congrArg (planeMap s t) (incidencePolynomial_equation s t).symm).trans h
  rw [map_sub, sub_eq_zero] at hh
  simp only [map_mul, map_sub, map_pow, map_one, map_ofNat] at hh
  exact hh

lemma planeModel (s t : A) : Model s t (planeBase s t) (planeB s t) (planeZ s t) := by
  refine ⟨planeRelation s t, ?_, ?_⟩
  · intro L _ g h hA hb hz
    have he : g.comp (planeMap s t) = h.comp (planeMap s t) := by
      apply MvPolynomial.ringHom_ext
      · exact hA
      · intro i
        fin_cases i
        · exact hb
        · exact hz
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact RingHom.congr_fun he p
  · intro L _ g x y he
    let r := MvPolynomial.eval₂Hom g ![x,y]
    have h : Ideal.span {incidencePolynomial s t} ≤ RingHom.ker r := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, incidencePolynomial_equation]
      simp [r, map_ofNat, he]
    refine ⟨Ideal.Quotient.lift _ r h, ?_, ?_, ?_⟩
    · intro a
      change r (MvPolynomial.C a) = g a
      simp [r]
    · change r (MvPolynomial.X 0) = x
      simp [r]
    · change r (MvPolynomial.X 1) = y
      simp [r]

lemma Model.equiv {s t : A} {f : A →+* B} {x y : B} (h : Model s t f x y)
    {g : A →+* T} {b z : T} (k : Model s t g b z) :
    ∃ e : B ≃+* T, (∀ a, e (f a) = g a) ∧ e x = b ∧ e y = z := by
  obtain ⟨l, hl, h₁, h₂⟩ := h.exists_lift g b z k.relation
  obtain ⟨r, hr, h₃, h₄⟩ := k.exists_lift f x y h.relation
  have hrl : r.comp l = RingHom.id _ := by
    refine h.unique (fun a => ?_) ?_ ?_
    · rw [RingHom.comp_apply, hl, hr, RingHom.id_apply]
    · rw [RingHom.comp_apply, h₁, h₃, RingHom.id_apply]
    · rw [RingHom.comp_apply, h₂, h₄, RingHom.id_apply]
  have hlr : l.comp r = RingHom.id _ := by
    refine k.unique (fun a => ?_) ?_ ?_
    · rw [RingHom.comp_apply, hr, hl, RingHom.id_apply]
    · rw [RingHom.comp_apply, h₃, h₁, RingHom.id_apply]
    · rw [RingHom.comp_apply, h₄, h₂, RingHom.id_apply]
  let e : B ≃+* T := { l with
    invFun := r
    left_inv := fun a => RingHom.congr_fun hrl a
    right_inv := fun a => RingHom.congr_fun hlr a }
  exact ⟨e, hl, h₁, h₂⟩


lemma Model.flat [Nontrivial A] {s t : A} {f : A →+* B} {x y : B} (h : Model s t f x y)
    (h2 : IsUnit (2 : A)) : f.Flat := by
  obtain ⟨e, he, _, _⟩ := (planeModel s t).equiv h
  have hf : (planeBase s t).Flat := by
    letI := incidencePolynomial_free s t h2
    change (algebraMap A (Plane s t)).Flat
    exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free
  have he' : e.toRingHom.comp (planeBase s t) = f := RingHom.ext he
  rw [← he']
  exact hf.comp (RingHom.Flat.of_bijective e.bijective)

end Nodal
end

noncomputable section
section
variable {k : Type u} [Field k]

private abbrev doubleC : BaseRing k →+* DoubleRing k := doubleBase.comp C

private lemma doubleLift {T : Type u} [CommRing T] (g : BaseRing k →+* T) (z x : T)
    (h : x ^ 2 = (z ^ 2 - 1) ^ 2 - g (C X) * g X) :
    ∃ l : DoubleRing k →+* T, (∀ a, l (doubleC a) = g a) ∧ l doubleZ = z ∧ l doubleX = x := by
  have hq : (coverPolynomial (finiteChartRhs k)).eval₂ (eval₂RingHom g z) x = 0 := by
    rw [eval_coverPolynomial]
    change x ^ 2 - ((X ^ 2 - 1) ^ 2 - C ((C X : BaseRing k) * X)).eval₂ g z = 0
    simp only [eval₂_sub, eval₂_pow, eval₂_X, eval₂_one, eval₂_C, eval₂_mul, map_mul, h, sub_self]
  refine ⟨AdjoinRoot.lift (eval₂RingHom g z) x hq, ?_, ?_, AdjoinRoot.lift_root _⟩
  · intro a
    exact (AdjoinRoot.lift_of hq).trans (eval₂_C _ _)
  · exact (AdjoinRoot.lift_of hq).trans (eval₂_X _ _)

private lemma doubleExtBase {T : Type u} [CommRing T] {f g : DoubleRing k →+* T}
    (hA : ∀ a, f (doubleC a) = g (doubleC a))
    (hz : f doubleZ = g doubleZ) (hx : f doubleX = g doubleX) : f = g :=
  doubleHom_ext (fun a => hA (C (C a))) (hA (C X)) (hA X) hz hx

set_option maxHeartbeats 1200000 in
private lemma firstModel :
    Nodal.Model (C X : BaseRing k) X
      ((ratioBase doubleS doubleU doubleV doubleT).comp doubleC)
      (ratio doubleS doubleU doubleV doubleT)
      (ratioBase doubleS doubleU doubleV doubleT doubleZ) := by
  let r := ratioBase (doubleS : DoubleRing k) doubleU doubleV doubleT
  let b := ratio (doubleS : DoubleRing k) doubleU doubleV doubleT
  have hx : r doubleX = r doubleS * b - (r doubleZ ^ 2 - 1) := by
    have h : r doubleS * b = r (doubleD + doubleX) := ratio_eq_left _ _ _ _
    rw [doubleD, map_add r, map_sub r, map_pow r, map_one r] at h
    linear_combination -h
  refine ⟨?_, ?_, ?_⟩
  · change b * (2 * (r doubleZ ^ 2 - 1) - r doubleS * b) = r doubleT
    have h : r (doubleD - doubleX) * b = r doubleT := ratio_eq_right _ _ _ _
    rw [doubleD, map_sub r, map_sub r, map_pow r, map_one r, hx] at h
    linear_combination h
  · intro L _ g h hA hb hz
    change g b = h b at hb
    change g (r doubleZ) = h (r doubleZ) at hz
    have hs : g (r doubleS) = h (r doubleS) := hA (C X)
    have hg : g.comp r = h.comp r := by
      refine doubleExtBase hA hz ?_
      change g (r doubleX) = h (r doubleX)
      rw [hx, map_sub g, map_sub h, map_mul g, map_mul h, map_sub g, map_sub h,
        map_pow g, map_pow h, map_one g, map_one h, hs, hb, hz]
    exact ratioHom_ext (RingHom.congr_fun hg) hb
  · intro L _ g x y he
    obtain ⟨l, hl, hz, hx'⟩ := doubleLift g y (g (C X) * x - (y ^ 2 - 1)) (by
      rw [← he]
      ring)
    have hs : l doubleS = g (C X) := hl (C X)
    have ht : l doubleT = g X := hl X
    have hu : l doubleS * x = l doubleU := by
      rw [doubleU, doubleD, map_add l, map_sub l, map_pow l, map_one l, hs, hz, hx']
      ring
    have hv : l doubleV * x = l doubleT := by
      rw [doubleV, doubleD, map_sub l, map_sub l, map_pow l, map_one l, ht, hz, hx', ← he]
      ring
    refine ⟨ratioLift _ _ _ _ l x hu hv, ?_, ratioLift_ratio _ _ _ _ _ _ _ _, ?_⟩
    · intro a
      rw [RingHom.comp_apply, ratioLift_base]
      exact hl a
    · rw [ratioLift_base]
      exact hz
set_option maxHeartbeats 1200000 in
private lemma secondModel :
    Nodal.Model (X : BaseRing k) (C X)
      ((ratioBase doubleU doubleS doubleT doubleV).comp doubleC)
      (ratio doubleU doubleS doubleT doubleV)
      (ratioBase doubleU doubleS doubleT doubleV doubleZ) := by
  let r := ratioBase (doubleU : DoubleRing k) doubleS doubleT doubleV
  let b := ratio (doubleU : DoubleRing k) doubleS doubleT doubleV
  have hx : r doubleX = (r doubleZ ^ 2 - 1) - r doubleT * b := by
    have h : r doubleT * b = r (doubleD - doubleX) := ratio_eq_right _ _ _ _
    rw [doubleD, map_sub r, map_sub r, map_pow r, map_one r] at h
    linear_combination h
  refine ⟨?_, ?_, ?_⟩
  · change b * (2 * (r doubleZ ^ 2 - 1) - r doubleT * b) = r doubleS
    have h : r (doubleD + doubleX) * b = r doubleS := ratio_eq_left _ _ _ _
    rw [doubleD, map_add r, map_sub r, map_pow r, map_one r, hx] at h
    linear_combination h
  · intro L _ g h hA hb hz
    change g b = h b at hb
    change g (r doubleZ) = h (r doubleZ) at hz
    have hs : g (r doubleT) = h (r doubleT) := hA X
    have hg : g.comp r = h.comp r := by
      refine doubleExtBase hA hz ?_
      change g (r doubleX) = h (r doubleX)
      rw [hx, map_sub g, map_sub h, map_mul g, map_mul h, map_sub g, map_sub h,
        map_pow g, map_pow h, map_one g, map_one h, hs, hb, hz]
    exact ratioHom_ext (RingHom.congr_fun hg) hb
  · intro L _ g x y he
    obtain ⟨l, hl, hz, hx'⟩ := doubleLift g y ((y ^ 2 - 1) - g X * x) (by
      rw [← he]
      ring)
    have hs : l doubleS = g (C X) := hl (C X)
    have ht : l doubleT = g X := hl X
    have hu : l doubleU * x = l doubleS := by
      rw [doubleU, doubleD, map_add l, map_sub l, map_pow l, map_one l, hs, hz, hx', ← he]
      ring
    have hv : l doubleT * x = l doubleV := by
      rw [doubleV, doubleD, map_sub l, map_sub l, map_pow l, map_one l, ht, hz, hx']
      ring
    refine ⟨ratioLift _ _ _ _ l x hu hv, ?_, ratioLift_ratio _ _ _ _ _ _ _ _, ?_⟩
    · intro a
      rw [RingHom.comp_apply, ratioLift_base]
      exact hl a
    · rw [ratioLift_base]
      exact hz

end
end

noncomputable section
namespace Nodal

structure LocalRule {S : Scheme.{u}} (P : ∀ {X : Scheme.{u}}, (X ⟶ S) → Prop) : Prop where
  restrict : ∀ {X Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i] (f : X ⟶ S),
    P f → P (i ≫ f)
  glue : ∀ {X : Scheme.{u}} (f : X ⟶ S) (𝒰 : X.OpenCover.{0}),
    (∀ i, P (𝒰.f i ≫ f)) → P f

lemma flatRule (S : Scheme.{u}) : LocalRule (S := S) (fun {_} f => Flat f) := by
  constructor
  · intro X Y i hi f hf
    exact Flat.comp _ _
  · intro X f 𝒰 h
    rw [Flat.iff_flat_stalkMap]
    intro x
    obtain ⟨i, y, rfl⟩ := 𝒰.exists_eq x
    have he := (Flat.iff_flat_stalkMap _).mp (h i) y
    let a := (𝒰.f i).stalkMap y
    have heq : (𝒰.f i ≫ f).stalkMap y ≫ inv a = f.stalkMap (𝒰.f i y) := by
      exact ((Iso.comp_inv_eq (asIso a)).mpr (Scheme.Hom.stalkMap_comp (𝒰.f i) f y))
    rw [← heq]
    exact he.comp (g := (inv a).hom)
      (RingHom.Flat.of_bijective (ConcreteCategory.bijective_of_isIso (inv a)))

end Nodal
end

noncomputable section
open TwoGlue Nodal

section
variable {R X Z S : Scheme.{u}} {P : ∀ {Y : Scheme.{u}}, (Y ⟶ S) → Prop}

private lemma exchange_rule (r : LocalRule P) (p : R ⟶ X) (s : X ⟶ X)
    (hs : s ≫ s = 𝟙 X) (U : X.Opens) [h : IsIso (p ∣_ meet (exchangedOpens s U))]
    (f : X ⟶ S) (hf : s ≫ f = f) (hp : P (p ≫ f)) :
    P (exchangeToBase p s hs U ≫ f) := by
  let W := exchangedOpens s U
  let Y := exchangePiece p s hs U
  letI hpb : ∀ k, IsIso (pullback.snd (Y k) (meetIn W k)) :=
    exchange_snd_iso p s hs U h
  apply r.glue _ (cover (overOverlap W Y))
  intro k
  change Bool at k
  change P (exchangeIncl p s hs U k ≫ exchangeToBase p s hs U ≫ f)
  have e : switched s k ≫ f = f := by
    cases k
    · exact Category.id_comp _
    · exact hf
  rw [← Category.assoc, exchangeToBase_incl, Category.assoc, Category.assoc, e]
  exact r.restrict _ _ hp

private lemma patch_rule (r : LocalRule P) (p : R ⟶ X) (j : X ⟶ Z) [IsOpenImmersion j]
    (V : Z.Opens) [h : IsIso (p ∣_ j ⁻¹ᵁ V)] (f : Z ⟶ S)
    (hp : P (p ≫ j ≫ f)) (hv : P (V.ι ≫ f)) : P (patchMap p j V ≫ f) := by
  apply r.glue _ (cover (patchOverlap p j V))
  intro k
  change Bool at k
  cases k
  · change P (patchMain p j V ≫ patchMap p j V ≫ f)
    rw [← Category.assoc, patchMain_fac, Category.assoc]
    exact hp
  · change P (patchExtra p j V ≫ patchMap p j V ≫ f)
    rw [← Category.assoc, patchExtra_fac]
    exact hv

private lemma range_rule (r : LocalRule P) (i : X ⟶ Z) [IsOpenImmersion i] (f : Z ⟶ S)
    (h : P (i ≫ f)) : P (i.opensRange.ι ≫ f) := by
  have ha := r.restrict i.isoOpensRange.inv _ h
  have e : i.isoOpensRange.inv ≫ i = i.opensRange.ι := by
    apply (Iso.inv_comp_eq _).mpr
    exact i.isoOpensRange_hom_ι.symm
  rw [← Category.assoc, e] at ha
  exact ha

end

section
variable {k : Type u} [Field k] [CharZero k]

private abbrev doubleStructure : DoubleSpec k ⟶ baseSpec k :=
  Spec.map (CommRingCat.ofHom doubleC)

private lemma doubleStructure_in :
    finiteIncl (k := k) ≫ compactStructure (productParam k) = doubleStructure :=
  compactStructure_in (productParam k) false

private lemma doubleStructure_switch :
    doubleSwitch (k := k) ≫ doubleStructure = doubleStructure := by
  rw [← doubleStructure_in, ← Category.assoc]
  change (coverSwitch (productParam k) false ≫ chartIn (productParam k) false) ≫ _ = _
  rw [← compactSwitch_in, Category.assoc, compactSwitch_over]
  rfl

private abbrev infinityStructure (m : BaseRing k) :
    (infinityWindow m).toScheme ⟶ baseSpec k :=
  (infinityWindow m).ι ≫ Spec.map (CommRingCat.ofHom (coverC (infinityQ m)))

set_option maxHeartbeats 1200000 in
private lemma family_rule {P : ∀ {Y : Scheme.{u}}, (Y ⟶ baseSpec k) → Prop}
    (r : LocalRule P)
    (h : ∀ {B : Type u} [CommRing B] (s t : BaseRing k) (f : BaseRing k →+* B) (b z : B),
      Model s t f b z → P (Spec.map (CommRingCat.ofHom f)))
    (hInf : P (infinityStructure (productParam k))) : P (family (k := k)) := by
  let m := productParam k
  apply patch_rule r finiteBlow finiteIncl (infinityOpen m) (compactStructure m)
  · rw [doubleStructure_in]
    apply exchange_rule r doubleResolution doubleSwitch doubleSwitch_square nodeOpen _
      doubleStructure_switch
    apply r.glue _ (ratioCover doubleS doubleU doubleV doubleT)
    intro j
    change Bool at j
    change P (ratioIncl doubleS doubleU doubleV doubleT j ≫
      ratioToBase doubleS doubleU doubleV doubleT ≫ doubleStructure)
    rw [← Category.assoc]
    cases j
    · rw [ratioIncl_toBase_false]
      unfold ratioChartToBase doubleStructure
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact h _ _ _ _ _ firstModel
    · rw [ratioIncl_toBase_true]
      unfold ratioChartToBase doubleStructure
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      exact h _ _ _ _ _ secondModel
  · apply range_rule r (infinityIncl m)
    rw [infinityIncl, Category.assoc, compactStructure_in]
    exact hInf

private lemma coverC_flat {A : Type u} [CommRing A] [Nontrivial A] (q : A[X]) :
    (coverC q).Flat := by
  letI := (coverPolynomial_monic q).free_adjoinRoot
  have hc : (C : A →+* A[X]).Flat := by
    rw [← Polynomial.algebraMap_eq, RingHom.flat_algebraMap_iff]
    exact Module.Flat.of_free
  have hh : (AdjoinRoot.of (coverPolynomial q)).Flat := by
    change (algebraMap A[X] (AdjoinRoot (coverPolynomial q))).Flat
    exact RingHom.flat_algebraMap_iff.mpr Module.Flat.of_free
  exact hc.comp hh

private lemma family_flat : Flat (family (k := k)) := by
  refine family_rule (flatRule (baseSpec k)) ?_ ?_
  · intro B _ s t f b z h
    apply Flat.SpecMap_iff.mpr
    apply h.flat
    simpa only [map_ofNat] using (ground_two_unit (k := k)).map
      (C.comp C : k →+* BaseRing k)
  · apply (flatRule (baseSpec k)).restrict
    exact Flat.SpecMap_iff.mpr (coverC_flat _)

end
end

noncomputable section
namespace Nodal
variable {S T : Scheme.{u}} {P : ∀ {X : Scheme.{u}}, (X ⟶ T) → Prop}

lemma LocalRule.descend (r : LocalRule P) {X Y : Scheme.{u}} {f : X ⟶ S} {q : T ⟶ S}
    {a : Y ⟶ X} {b : Y ⟶ T} (hp : IsPullback a b f q) (hb : P b) :
    P (pullback.snd f q) := by
  rw [← hp.isoPullback_inv_snd]
  exact r.restrict _ _ hb

lemma LocalRule.changeBase (r : LocalRule P) (q : T ⟶ S) :
    LocalRule (S := S) (fun {_} f => P (pullback.snd f q)) := by
  constructor
  · intro X Y i hi f hf
    have hp := (IsPullback.of_hasPullback i (pullback.fst f q)).paste_vert
      (IsPullback.of_hasPullback f q)
    exact r.descend hp (r.restrict _ _ hf)
  · intro X f 𝒰 h
    apply r.glue _ (𝒰.pullback₁ (pullback.fst f q))
    intro j
    have hp := (IsPullback.of_hasPullback (pullback.fst f q) (𝒰.f j)).flip.paste_vert
      (IsPullback.of_hasPullback f q)
    have hh := r.restrict hp.isoPullback.hom _ (h j)
    rw [hp.isoPullback_hom_snd] at hh
    exact hh

end Nodal
end

noncomputable section
namespace Nodal
variable {A B T K : Type u} [CommRing A] [CommRing B] [CommRing T] [CommRing K]

def Equation (i : Bool) (s t x y : A) : Prop :=
  if i then x ^ 2 = (1 - y ^ 2) ^ 2 - s * y ^ 4
  else x * (2 * (y ^ 2 - 1) - s * x) = t

lemma Equation.map {i : Bool} {s t x y : A} (e : Equation i s t x y) (f : A →+* B) :
    Equation i (f s) (f t) (f x) (f y) := by
  cases i
  · change x * (2 * (y ^ 2 - 1) - s * x) = t at e
    change f x * (2 * (f y ^ 2 - 1) - f s * f x) = f t
    simpa only [map_mul, map_sub, map_pow, map_one, map_ofNat] using congrArg f e
  · change x ^ 2 = (1 - y ^ 2) ^ 2 - s * y ^ 4 at e
    change f x ^ 2 = (1 - f y ^ 2) ^ 2 - f s * f y ^ 4
    simpa only [map_mul, map_sub, map_pow, map_one] using congrArg f e

structure Presentation (i : Bool) (s t : A) (f : A →+* B) (b z : B) : Prop where
  relation : Equation i (f s) (f t) b z
  unique : ∀ {L : Type u} [CommRing L] {g h : B →+* L},
    (∀ a, g (f a) = h (f a)) → g b = h b → g z = h z → g = h
  exists_lift : ∀ {L : Type u} [CommRing L] (g : A →+* L) (x y : L),
    Equation i (g s) (g t) x y →
      ∃ l : B →+* L, (∀ a, l (f a) = g a) ∧ l b = x ∧ l z = y

lemma Model.present {s t : A} {f : A →+* B} {b z : B} (h : Model s t f b z) :
    Presentation false s t f b z :=
  ⟨h.relation, h.unique, h.exists_lift⟩

end Nodal
end

noncomputable section
namespace Nodal
variable {A B K : Type u} [CommRing A] [CommRing B] [CommRing K]

lemma Presentation.push {i : Bool} {s t : A} {f : A →+* B} {b z : B}
    (h : Presentation i s t f b z) (g : A →+* K) :
    let F := CommRingCat.ofHom f
    let G := CommRingCat.ofHom g
    let j := (pushout.inl F G).hom
    let k := (pushout.inr F G).hom
    Presentation i (g s) (g t) k (j b) (j z) := by
  intro F G j k
  have hc (a : A) : j (f a) = k (g a) :=
    DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (pushout.condition (f := F) (g := G))) a
  constructor
  · rw [← hc, ← hc]
    exact h.relation.map j
  · intro L _ p q hK hb hz
    have hh : p.comp j = q.comp j := by
      apply h.unique _ hb hz
      intro a
      rw [RingHom.comp_apply, RingHom.comp_apply, hc]
      exact hK _
    suffices CommRingCat.ofHom p = CommRingCat.ofHom q from
      congrArg CommRingCat.Hom.hom this
    apply pushout.hom_ext
    · exact congrArg CommRingCat.ofHom hh
    · exact congrArg CommRingCat.ofHom (show p.comp k = q.comp k from RingHom.ext hK)
  · intro L _ p x y he
    obtain ⟨l, hl, hx, hy⟩ := h.exists_lift (p.comp g) x y he
    have e : F ≫ CommRingCat.ofHom l = G ≫ CommRingCat.ofHom p :=
      congrArg CommRingCat.ofHom (show l.comp f = p.comp g from RingHom.ext hl)
    let d := pushout.desc (CommRingCat.ofHom l) (CommRingCat.ofHom p) e
    have hd (a : B) : d.hom (j a) = l a :=
      DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
        (show pushout.inl F G ≫ d = CommRingCat.ofHom l from pushout.inl_desc _ _ e)) a
    refine ⟨d.hom, ?_, (hd b).trans hx, (hd z).trans hy⟩
    intro a
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
      (show pushout.inr F G ≫ d = CommRingCat.ofHom p from pushout.inr_desc _ _ e)) a

end Nodal
end

noncomputable section
namespace Nodal
variable {A K : Type u} [CommRing A] [Field K]

def PlaneCover {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∀ x : X, ∃ (B : Type u) (_ : CommRing B) (i : Bool) (s t : K) (f : K →+* B) (b z : B)
    (Y : Scheme.{u}) (e : Y ⟶ X) (j : Y ⟶ Spec (CommRingCat.of B)),
    Presentation i s t f b z ∧ IsOpenImmersion e ∧ IsOpenImmersion j ∧
      x ∈ Set.range e ∧ e ≫ p = j ≫ Spec.map (CommRingCat.ofHom f)

lemma planeCover_rule : LocalRule (S := Spec (CommRingCat.of K)) PlaneCover := by
  constructor
  · intro X Y a ha f hf y
    obtain ⟨B, hB, i, s, t, g, b, z, Z, e, j, hm, he, hj, ⟨w, hw⟩, h⟩ := hf (a y)
    obtain ⟨r, hr, _⟩ := Scheme.Pullback.exists_preimage_pullback y w hw.symm
    refine ⟨B, hB, i, s, t, g, b, z, pullback a e, pullback.fst a e, pullback.snd a e ≫ j,
      hm, inferInstance, inferInstance, ⟨r, hr⟩, ?_⟩
    rw [← Category.assoc, pullback.condition, Category.assoc, h, Category.assoc]
  · intro X f 𝒰 h x
    obtain ⟨n, y, rfl⟩ := 𝒰.exists_eq x
    obtain ⟨B, hB, i, s, t, g, b, z, Z, e, j, hm, he, hj, ⟨w, rfl⟩, heq⟩ := h n y
    refine ⟨B, hB, i, s, t, g, b, z, Z, e ≫ 𝒰.f n, j,
      hm, inferInstance, hj, ⟨w, rfl⟩, ?_⟩
    rw [Category.assoc]
    exact heq

lemma Presentation.cover {B : Type u} [CommRing B] {i : Bool} {s t : K}
    {f : K →+* B} {b z : B} (h : Presentation i s t f b z) :
    PlaneCover (Spec.map (CommRingCat.ofHom f)) := by
  intro x
  exact ⟨B, inferInstance, i, s, t, f, b, z, _, 𝟙 _, 𝟙 _,
    h, inferInstance, inferInstance, ⟨x, rfl⟩, rfl⟩

lemma Presentation.fiber {B : Type u} [CommRing B] {i : Bool} {s t : A}
    {f : A →+* B} {b z : B} (h : Presentation i s t f b z) (g : A →+* K) :
    PlaneCover (pullback.snd (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g))) := by
  apply planeCover_rule.descend (isPullback_SpecMap_pushout _ _)
  exact (h.push g).cover

end Nodal
end

noncomputable section
open Nodal
section
variable {A : Type u} [CommRing A]

private lemma infinityPresentation (m : A) :
    Presentation true m 0 (coverC (infinityQ m)) (coverX (infinityQ m)) (coverZ (infinityQ m)) := by
  refine ⟨infinity_eq m, ?_, ?_⟩
  · intro L _ g h hc hx hz
    exact coverHom_ext hc hz hx
  · intro L _ g x y he
    change x ^ 2 = (1 - y ^ 2) ^ 2 - g m * y ^ 4 at he
    have h : (coverPolynomial (infinityQ m)).eval₂ (eval₂RingHom g y) x = 0 := by
      rw [eval_coverPolynomial]
      change x ^ 2 - ((1 - X ^ 2) ^ 2 - C (m * 1) * X ^ 4).eval₂ g y = 0
      simp only [mul_one, eval₂_sub, eval₂_pow, eval₂_one, eval₂_X, eval₂_mul, eval₂_C,
        he, sub_self]
    refine ⟨AdjoinRoot.lift (eval₂RingHom g y) x h, ?_, AdjoinRoot.lift_root _, ?_⟩
    · intro a
      exact (AdjoinRoot.lift_of h).trans (eval₂_C _ _)
    · exact (AdjoinRoot.lift_of h).trans (eval₂_X _ _)

end
end

noncomputable section
namespace Nodal
variable {K : Type u} [Field K] [CharZero K]

def OrdinaryExpansion (i : Bool) (s t : K) : Prop :=
  ∀ x y : K, Equation i s t x y →
    ∃ a b c d e l m n : K,
      (a ≠ 0 ∨ b ≠ 0 ∨ d ^ 2 - 4 * c * e ≠ 0) ∧
      ∀ {R : Type u} [CommRing R] (r : K →+* R) (u v : R),
        Equation i (r s) (r t) (r x + u) (r y + v) ↔
          r a * u + r b * v + r c * u ^ 2 + r d * u * v + r e * v ^ 2 +
            r l * u * v ^ 2 + r m * v ^ 3 + r n * v ^ 4 = 0

private lemma first_jet (s x y : K)
    (ha : 2 * (y ^ 2 - 1) - 2 * s * x = 0) (hb : 4 * x * y = 0) :
    (4 * y) ^ 2 - 4 * (-s) * (2 * x) ≠ 0 := by
  rcases mul_eq_zero.mp hb with h | h
  · have hx := (mul_eq_zero.mp h).resolve_left (by norm_num)
    rw [hx] at ha ⊢
    have hy : y ^ 2 = 1 := by linear_combination ha / 2
    rw [mul_pow, hy]
    norm_num
  · rw [h] at ha ⊢
    have hs : s * x = -1 := by linear_combination -ha / 2
    have h' : (4 * (0 : K)) ^ 2 - 4 * (-s) * (2 * x) = -8 := by
      linear_combination 8 * hs
    rw [h']
    norm_num

private lemma infinity_jet (s x y : K)
    (he : x ^ 2 = (1 - y ^ 2) ^ 2 - s * y ^ 4)
    (ha : 2 * x = 0) (hb : 4 * y + 4 * (s - 1) * y ^ 3 = 0) :
    (0 : K) ^ 2 - 4 * 1 * (2 + 6 * (s - 1) * y ^ 2) ≠ 0 := by
  have hx := (mul_eq_zero.mp ha).resolve_left (by norm_num)
  have hy : y ≠ 0 := by
    intro h
    rw [hx, h] at he
    norm_num at he
  have h₁ : y * (1 + (s - 1) * y ^ 2) = 0 := by linear_combination hb / 4
  have h₂ := (mul_eq_zero.mp h₁).resolve_left hy
  have h₃ : (0 : K) ^ 2 - 4 * 1 * (2 + 6 * (s - 1) * y ^ 2) = 16 := by
    linear_combination -24 * h₂
  rw [h₃]
  norm_num

set_option maxHeartbeats 900000 in
lemma ordinaryExpansion (i : Bool) (s t : K) : OrdinaryExpansion i s t := by
  intro x y he
  cases i
  · refine ⟨2 * (y ^ 2 - 1) - 2 * s * x, 4 * x * y, -s, 4 * y, 2 * x, 2, 0, 0, ?_, ?_⟩
    · exact or_iff_not_imp_left.mpr fun ha => or_iff_not_imp_left.mpr fun hb =>
        first_jet s x y (not_not.mp ha) (not_not.mp hb)
    · intro R _ r u v
      have h : r x * (2 * (r y ^ 2 - 1) - r s * r x) = r t := he.map r
      change (r x + u) * (2 * ((r y + v) ^ 2 - 1) - r s * (r x + u)) = r t ↔ _
      rw [← sub_eq_zero, ← h]
      simp only [map_mul, map_sub, map_pow, map_neg, map_one, map_ofNat, map_zero]
      ring_nf
  · refine ⟨2 * x, 4 * y + 4 * (s - 1) * y ^ 3, 1, 0, 2 + 6 * (s - 1) * y ^ 2,
      0, 4 * (s - 1) * y, s - 1, ?_, ?_⟩
    · exact or_iff_not_imp_left.mpr fun ha => or_iff_not_imp_left.mpr fun hb =>
        infinity_jet s x y he (not_not.mp ha) (not_not.mp hb)
    · intro R _ r u v
      have h : r x ^ 2 = (1 - r y ^ 2) ^ 2 - r s * r y ^ 4 := he.map r
      change (r x + u) ^ 2 = (1 - (r y + v) ^ 2) ^ 2 - r s * (r y + v) ^ 4 ↔ _
      rw [← sub_eq_zero]
      simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat, map_zero]
      apply iff_of_eq
      apply congrArg (fun w : R => w = 0)
      linear_combination h

end Nodal
end

noncomputable section
namespace Nodal
variable {K B : Type u} [Field K] [CommRing B]

def Centered (f : K →+* B) : Prop :=
  ∀ (q : B →+* K), (∀ k, q (f k) = k) →
    ∃ (U V : B) (a b c d e l m n : K),
      q U = 0 ∧ q V = 0 ∧ (a ≠ 0 ∨ b ≠ 0 ∨ d ^ 2 - 4 * c * e ≠ 0) ∧
      ∀ {R : Type u} [CommRing R] (r : K →+* R) (u v : R),
        let E :=
          r a * u + r b * v + r c * u ^ 2 + r d * u * v + r e * v ^ 2 +
            r l * u * v ^ 2 + r m * v ^ 3 + r n * v ^ 4 = 0
        (∀ g : B →+* R, (∀ k, g (f k) = r k) → g U = u → g V = v → E) ∧
          (E → ∃! g : B →+* R, (∀ k, g (f k) = r k) ∧ g U = u ∧ g V = v)

lemma Presentation.centered [CharZero K] {i : Bool} {s t : K} {f : K →+* B} {X Y : B}
    (h : Presentation i s t f X Y) : Centered f := by
  intro q hq
  have he := h.relation.map q
  rw [hq, hq] at he
  obtain ⟨a, b, c, d, e, l, m, n, hd, hh⟩ := ordinaryExpansion i s t _ _ he
  refine ⟨X - f (q X), Y - f (q Y), a, b, c, d, e, l, m, n, ?_, ?_, hd, ?_⟩
  · rw [map_sub, hq, sub_self]
  · rw [map_sub, hq, sub_self]
  intro R _ r u v
  dsimp only
  rw [← hh r u v]
  have recover (g : B →+* R) (hg : ∀ k, g (f k) = r k) (z : B) (w : R)
      (hz : g (z - f (q z)) = w) : g z = r (q z) + w := by
    rw [map_sub, hg] at hz
    rw [← hz]
    ring
  constructor
  · intro g hg hX hY
    have eg := h.relation.map g
    rw [hg, hg, recover g hg X u hX, recover g hg Y v hY] at eg
    exact eg
  · intro hxy
    obtain ⟨g, hg, hX, hY⟩ := h.exists_lift r _ _ hxy
    refine ⟨g, ⟨hg, ?_, ?_⟩, ?_⟩
    · rw [map_sub, hg, hX, add_sub_cancel_left]
    · rw [map_sub, hg, hY, add_sub_cancel_left]
    · rintro j ⟨hj, hu, hv⟩
      exact h.unique (fun k => (hj k).trans (hg k).symm)
        ((recover j hj X u hu).trans hX.symm) ((recover j hj Y v hv).trans hY.symm)

end Nodal
end

/-
Local geometry of the geometric fibers.

At a closed point, the residue homomorphism to K gives a presentation
with that point at the origin. The ideal of the two variables has height
two. The equation is nonzero, so the principal ideal theorem and the
strictness of comap for a quotient give height one on the curve.

The completion at the origin is K⟦x,y⟧ modulo the same equation. The
comparison uses compatible maps at every power of the maximal ideal and
exactness of completion for the principal quotient. Each comparison
preserves the K-algebra structures, including the one on the scheme stalk.

When a linear term is present, the equation can replace a variable as
a formal coordinate. Otherwise it has the form cx² + D(y)xy + H(y)y².
The discriminant is a unit, and Hensel lifting gives a square root.
Factoring gives two generators of the maximal ideal whose product
generates the equation ideal. Substitution is surjective by completeness
and injective by the ascending chain condition on kernels.

Both types of completed rings are reduced. This descends to the local
rings and hence to the scheme. Closed points have coheight one and all
other points have coheight zero. Reducedness then makes the latter stalks
fields and rules out components consisting of a single closed point.
-/

noncomputable section
namespace Nodal
variable {K B : Type u} [Field K] [CommRing B]

def originForm (a b c d e l m n : K) : MvPolynomial (Fin 2) K :=
  let x := MvPolynomial.X (R := K) (0 : Fin 2)
  let y := MvPolynomial.X (R := K) (1 : Fin 2)
  let j : K →+* MvPolynomial (Fin 2) K := MvPolynomial.C
  j a * x + j b * y + j c * x ^ 2 + j d * x * y + j e * y ^ 2 +
    j l * x * y ^ 2 + j m * y ^ 3 + j n * y ^ 4

abbrev originRing (a b c d e l m n : K) :=
  MvPolynomial (Fin 2) K ⧸ Ideal.span {originForm a b c d e l m n}

lemma originForm_eval {R : Type u} [CommRing R] (a b c d e l m n : K) (r : K →+* R)
    (x y : R) :
    MvPolynomial.eval₂Hom r ![x,y] (originForm a b c d e l m n) =
      r a * x + r b * y + r c * x ^ 2 + r d * x * y + r e * y ^ 2 +
        r l * x * y ^ 2 + r m * y ^ 3 + r n * y ^ 4 := by
  simp [originForm]

set_option maxHeartbeats 1000000 in
lemma Centered.origin_equiv {f : K →+* B} (h : Centered f) (q : B →+* K)
    (hq : ∀ k, q (f k) = k) :
    ∃ (a b c d e l m n : K) (E : originRing a b c d e l m n ≃+* B),
      (a ≠ 0 ∨ b ≠ 0 ∨ d ^ 2 - 4 * c * e ≠ 0) ∧
      (∀ k, E (Ideal.Quotient.mk _ (MvPolynomial.C k)) = f k) ∧
      ∀ p, q (E (Ideal.Quotient.mk _ p)) = MvPolynomial.constantCoeff p := by
  obtain ⟨U, V, a, b, c, d, e, l, m, n, hU, hV, hd, hh⟩ := h q hq
  let F := originForm a b c d e l m n
  let D := originRing a b c d e l m n
  let j : MvPolynomial (Fin 2) K →+* D := Ideal.Quotient.mk _
  let i : K →+* D := j.comp MvPolynomial.C
  let u := j (MvPolynomial.X 0)
  let v := j (MvPolynomial.X 1)
  let ev := MvPolynomial.eval₂Hom f ![U,V]
  have hmem : Ideal.span {F} ≤ RingHom.ker ev := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
    change MvPolynomial.eval₂Hom f ![U,V] (originForm a b c d e l m n) = 0
    rw [originForm_eval]
    exact (hh f U V).1 (RingHom.id _) (fun k => rfl) rfl rfl
  let L : D →+* B := Ideal.Quotient.lift _ ev hmem
  have hL (p) : L (j p) = ev p := rfl
  have hLi (k) : L (i k) = f k := MvPolynomial.eval₂Hom_C _ _ _
  have hLu : L u = U := by change ev (MvPolynomial.X 0) = U; simp [ev]
  have hLv : L v = V := by change ev (MvPolynomial.X 1) = V; simp [ev]
  have hj : j F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp [F]))
  have he : i a * u + i b * v + i c * u ^ 2 + i d * u * v + i e * v ^ 2 +
      i l * u * v ^ 2 + i m * v ^ 3 + i n * v ^ 4 = 0 := by
    simp only [F, originForm, map_add, map_mul, map_pow] at hj
    exact hj
  obtain ⟨R, ⟨hRi,hRu,hRv⟩, _⟩ := (hh i u v).2 he
  have hLR : L.comp R = RingHom.id _ := by
    have rel := (hh f U V).1 (RingHom.id _) (fun _ => rfl) rfl rfl
    refine ((hh f U V).2 rel).unique ⟨?_, ?_, ?_⟩ ⟨fun _ => rfl, rfl, rfl⟩
    · intro k
      rw [RingHom.comp_apply, hRi, hLi]
    · rw [RingHom.comp_apply, hRu, hLu]
    · rw [RingHom.comp_apply, hRv, hLv]
  have hRL : R.comp L = RingHom.id _ := by
    have h : (R.comp L).comp j = j := by
      apply MvPolynomial.ringHom_ext
      · intro k
        change R (L (i k)) = i k
        rw [hLi,hRi]
      · intro a'
        fin_cases a'
        · change R (L u) = u
          rw [hLu,hRu]
        · change R (L v) = v
          rw [hLv,hRv]
    apply RingHom.ext
    intro y
    obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact RingHom.congr_fun h p
  let E : D ≃+* B := { L with
    invFun := R
    left_inv := fun x => RingHom.congr_fun hRL x
    right_inv := fun x => RingHom.congr_fun hLR x }
  refine ⟨a,b,c,d,e,l,m,n,E,hd,hLi,?_⟩
  have h : q.comp ev = MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro k
      simp [ev,hq]
    · intro a'
      fin_cases a' <;> simp [ev,hU,hV]
  exact RingHom.congr_fun h

end Nodal
end

noncomputable section
namespace Nodal
variable {K : Type u} [Field K] [CharZero K]

lemma originForm_ne_zero (a b c d e l m n : K)
    (hd : a ≠ 0 ∨ b ≠ 0 ∨ d ^ 2 - 4 * c * e ≠ 0) :
    originForm a b c d e l m n ≠ 0 := by
  intro hz
  have h (x y : K) :
      a * x + b * y + c * x ^ 2 + d * x * y + e * y ^ 2 +
        l * x * y ^ 2 + m * y ^ 3 + n * y ^ 4 = 0 := by
    have he := originForm_eval a b c d e l m n (RingHom.id K) x y
    rw [hz, map_zero] at he
    exact he.symm
  have ha : a = 0 := by linear_combination (h 1 0 - h (-1) 0) / 2
  have hb : b = 0 := by
    linear_combination (8 * (h 0 1 - h 0 (-1)) - h 0 2 + h 0 (-2)) / 12
  have hc : c = 0 := by linear_combination (h 1 0 + h (-1) 0) / 2
  have hd' : d = 0 := by
    linear_combination (h 1 1 - h 1 (-1) - h (-1) 1 + h (-1) (-1)) / 4
  simp [ha,hb,hc,hd'] at hd

end Nodal
end

noncomputable section
open AdicCompletion

variable {K R S : Type u} [CommRing K] [CommRing R] [CommRing S]
variable [Algebra K R] [Algebra K S]

private lemma completionCompatible (I : Ideal R) (J : Ideal S)
    (e : ∀ n : ℕ, R ⧸ I ^ n →ₐ[K] S ⧸ J ^ n)
    (he : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).comp (e n) =
        (e m).comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle))) :
    ∀ {m n : ℕ} (hmn : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hmn)).comp
        ((e n).comp ((AdicCompletion.evalₐ I n).restrictScalars K)) =
      (e m).comp ((AdicCompletion.evalₐ I m).restrictScalars K) := by
  intro m n hmn
  rw [← AlgHom.comp_assoc, he hmn, AlgHom.comp_assoc]
  congr 1
  apply AlgHom.ext
  intro x
  change Ideal.Quotient.factorPow I hmn (AdicCompletion.evalₐ I n x) =
    AdicCompletion.evalₐ I m x
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
  have hr' : AdicCompletion.evalₐ I n (AdicCompletion.of I R r) =
      AdicCompletion.evalₐ I n x := (AdicCompletion.evalₐ_of I n r).trans hr
  have hn : AdicCompletion.eval I R n (AdicCompletion.of I R r) =
      AdicCompletion.eval I R n x := by
    simpa only [AdicCompletion.factor_evalₐ_eq_eval] using
      congrArg (Ideal.Quotient.factor (show I ^ n ≤ I ^ n • (⊤ : Ideal R) by simp)) hr'
  have h₃ : AdicCompletion.eval I R m (AdicCompletion.of I R r) =
      AdicCompletion.eval I R m x := by
    simpa only [AdicCompletion.eval_apply, AdicCompletion.transitionMap_comp_eval_apply] using
      congrArg (AdicCompletion.transitionMap I R hmn) hn
  let hle : I ^ m • (⊤ : Ideal R) ≤ I ^ m := by simp
  have h₄ : Ideal.Quotient.mk (I ^ m) r = AdicCompletion.evalₐ I m x :=
    (AdicCompletion.evalₐ_of I m r).symm.trans
      ((AdicCompletion.factor_eval_eq_evalₐ I (AdicCompletion.of I R r) hle).symm.trans
        ((congrArg (Ideal.Quotient.factor hle) h₃).trans
          (AdicCompletion.factor_eval_eq_evalₐ I x hle)))
  rw [← hr, ← h₄]
  rfl

private def completionMapOfQuotients (I : Ideal R) (J : Ideal S)
    (e : ∀ n : ℕ, R ⧸ I ^ n →ₐ[K] S ⧸ J ^ n)
    (he : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).comp (e n) =
        (e m).comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle))) :
    AdicCompletion I R →ₐ[K] AdicCompletion J S :=
  AdicCompletion.liftAlgHom J
    (fun n => (e n).comp ((AdicCompletion.evalₐ I n).restrictScalars K)) (completionCompatible I J e he)

private lemma completionMapOfQuotients_eval (I : Ideal R) (J : Ideal S)
    (e : ∀ n : ℕ, R ⧸ I ^ n →ₐ[K] S ⧸ J ^ n)
    (he : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).comp (e n) =
        (e m).comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)))
    (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (completionMapOfQuotients I J e he x) =
      e n (AdicCompletion.evalₐ I n x) := by
  unfold completionMapOfQuotients
  exact AdicCompletion.evalₐ_liftAlgHom J _ (completionCompatible I J e he) n x

private def completionEquivOfQuotients (I : Ideal R) (J : Ideal S)
    (e : ∀ n : ℕ, (R ⧸ I ^ n) ≃ₐ[K] (S ⧸ J ^ n))
    (he : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).comp (e n).toAlgHom =
        (e m).toAlgHom.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle))) :
    AdicCompletion I R ≃ₐ[K] AdicCompletion J S := by
  have hsymm : ∀ {m n : ℕ} (hle : m ≤ n),
      (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)).comp (e n).symm.toAlgHom =
        (e m).symm.toAlgHom.comp (Ideal.Quotient.factorₐ K (Ideal.pow_le_pow_right hle)) := by
    intro m n hmn
    ext x
    apply (e m).injective
    simpa using (DFunLike.congr_fun (he hmn) ((e n).symm x)).symm
  refine AlgEquiv.ofAlgHom (completionMapOfQuotients I J (fun n => (e n).toAlgHom) he)
    (completionMapOfQuotients J I (fun n => (e n).symm.toAlgHom) hsymm) ?_ ?_
  all_goals
    apply AlgHom.ext
    intro x
    apply AdicCompletion.ext_evalₐ
    intro n
    simp only [AlgHom.comp_apply, AlgHom.id_apply, completionMapOfQuotients_eval,
      AlgEquiv.coe_algHom, AlgEquiv.apply_symm_apply, AlgEquiv.symm_apply_apply]

private def completionAtMaximal (p : Ideal R) [p.IsMaximal] :
    AdicCompletion p R ≃ₐ[K]
      AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime p)) (Localization.AtPrime p) := by
  refine completionEquivOfQuotients _ _
    (fun n => (IsLocalization.AtPrime.equivQuotMaximalIdealPow p (Localization.AtPrime p) n).restrictScalars K) ?_
  intro m n hmn
  apply AlgHom.ext
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

section

variable [Algebra R S] [IsScalarTower K R S]

private lemma completionAlgStageIdeal (I : Ideal R) (n : ℕ) :
    (I ^ n • (⊤ : Submodule R S)) = ((I.map (algebraMap R S)) ^ n).restrictScalars R := by
  rw [Ideal.smul_top_eq_map, Ideal.map_pow]

private def completionAlgStage (I : Ideal R) (n : ℕ) :
    S ⧸ (I ^ n • (⊤ : Submodule R S)) →ₗ[R]
      (S ⧸ ((I.map (algebraMap R S)) ^ n)) :=
  Submodule.liftQ _ ((Ideal.Quotient.mkₐ R _).toLinearMap) (by
    rw [completionAlgStageIdeal]
    intro x hx
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hx)

private lemma completionAlgStage_injective (I : Ideal R) (n : ℕ) :
    Function.Injective (completionAlgStage (S := S) I n) := by
  rw [← LinearMap.ker_eq_bot]
  apply eq_bot_iff.mpr
  intro x hx
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  change Ideal.Quotient.mk _ a = 0 at hx
  change Submodule.Quotient.mk a = 0
  rw [Submodule.Quotient.mk_eq_zero, completionAlgStageIdeal]
  exact Ideal.Quotient.eq_zero_iff_mem.mp hx

private def completionAlgHom (I : Ideal R) :
    AdicCompletion I R →ₐ[K] AdicCompletion (I.map (algebraMap R S)) S :=
  completionMapOfQuotients I _ (fun n => Ideal.quotientMapₐ _ ((Algebra.ofId R S).restrictScalars K)
    (by
      intro a ha
      change algebraMap R S a ∈ (I.map (algebraMap R S)) ^ n
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ha))
    (by
      intro m n h
      apply AlgHom.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      rfl)

private lemma completionAlgHom_eval (I : Ideal R) (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ _ n (completionAlgHom (K := K) (S := S) I x) =
      completionAlgStage I n ((AdicCompletion.map I (Algebra.linearMap R S) x).val n) := by
  rw [completionAlgHom]
  erw [completionMapOfQuotients_eval]
  swap
  · intro m n h
    apply AlgHom.ext
    intro z
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rfl
  induction x using AdicCompletion.induction_on I R with
  | _ a =>
    rw [AdicCompletion.evalₐ_mk, AdicCompletion.map_mk]
    rfl

private lemma completionAlgHom_ker (I : Ideal R) (x : AdicCompletion I R) :
    completionAlgHom (K := K) (S := S) I x = 0 ↔
      AdicCompletion.map I (Algebra.linearMap R S) x = 0 := by
  constructor
  · intro h
    apply AdicCompletion.ext
    intro n
    apply completionAlgStage_injective I n
    rw [← completionAlgHom_eval (K := K), h, _root_.map_zero]
    change _ = completionAlgStage I n 0
    rw [_root_.map_zero]
  · intro h
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [completionAlgHom_eval, h, _root_.map_zero]
    change completionAlgStage I n 0 = _
    rw [_root_.map_zero]

private lemma completionStagePreimage (I : Ideal R) (x : AdicCompletion (I.map (algebraMap R S)) S) :
    ∃ y : AdicCompletion I S,
      ∀ n, completionAlgStage I n (y.val n) = AdicCompletion.evalₐ _ n x := by
  apply AdicCompletion.induction_on (I.map (algebraMap R S)) S x
  intro a
  refine ⟨AdicCompletion.mk I S
    (AdicCauchySequence.mk I S a (fun n => by
      have h := a.property (Nat.le_succ n)
      rw [SModEq.sub_mem, completionAlgStageIdeal, Submodule.restrictScalars_mem]
      simpa only [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] using h)), ?_⟩
  intro n
  rw [AdicCompletion.evalₐ_mk]
  rfl

private lemma completionAlgHom_surjective (I : Ideal R)
    (hf : Function.Surjective (algebraMap R S)) :
    Function.Surjective (completionAlgHom (K := K) (S := S) I) := by
  intro y
  obtain ⟨z, hz⟩ := completionStagePreimage I y
  obtain ⟨x, hx⟩ := AdicCompletion.map_surjective I (f := Algebra.linearMap R S) hf z
  refine ⟨x, AdicCompletion.ext_evalₐ fun n => ?_⟩
  rw [completionAlgHom_eval, hx, hz]

end

private lemma completion_mulLeft (I : Ideal R) (a : R) (x : AdicCompletion I R) :
    AdicCompletion.map I (LinearMap.mulLeft R a) x = algebraMap R (AdicCompletion I R) a * x := by
  induction x using AdicCompletion.induction_on I R with
  | _ b =>
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [AdicCompletion.map_mk, AdicCompletion.evalₐ_mk, map_mul, AdicCompletion.algebraMap_apply,
      AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_mk]
    rfl

private def completionPrincipalQuotient (I : Ideal R) [IsNoetherianRing R]
    [IsDomain R] (a : R) (ha : a ≠ 0) :
    (AdicCompletion I R ⧸ Ideal.span {algebraMap R (AdicCompletion I R) a}) ≃ₐ[K]
      AdicCompletion (I.map (Ideal.Quotient.mk (Ideal.span {a}))) (R ⧸ Ideal.span {a}) := by
  let T := R ⧸ Ideal.span {a}
  let f : R →ₗ[R] R := LinearMap.mulLeft R a
  let g : R →ₗ[R] T := Algebra.linearMap R T
  have hf : Function.Injective f := mul_right_injective₀ ha
  have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
  have he : Function.Exact f g := fun x => by
    change Ideal.Quotient.mk _ x = 0 ↔ ∃ y, a * y = x
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact exists_congr (fun _ => eq_comm)
  let q := completionAlgHom (K := K) (S := T) I
  have hker : RingHom.ker q = Ideal.span {algebraMap R (AdicCompletion I R) a} := by
    ext x
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change q x = 0 ↔ algebraMap R (AdicCompletion I R) a ∣ x
    rw [completionAlgHom_ker (K := K)]
    change AdicCompletion.map I g x = 0 ↔ _
    rw [AdicCompletion.map_exact (I := I) hf he hg x]
    exact exists_congr (fun y => by
      change AdicCompletion.map I (LinearMap.mulLeft R a) y = x ↔
        x = algebraMap R (AdicCompletion I R) a * y
      rw [completion_mulLeft, eq_comm])
  exact (Ideal.quotientEquivAlgOfEq K hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective
      (completionAlgHom_surjective (K := K) (S := T) I Ideal.Quotient.mk_surjective))

end

noncomputable section
namespace Nodal
variable {K : Type u} [Field K]

abbrev formalPlane (P : MvPolynomial (Fin 2) K) :=
  MvPowerSeries (Fin 2) K ⧸ Ideal.span {(P : MvPowerSeries (Fin 2) K)}

def completePlane (P : MvPolynomial (Fin 2) K) (hp : P ≠ 0) :
    AdicCompletion ((MvPolynomial.idealOfVars (Fin 2) K).map
      (Ideal.Quotient.mk (Ideal.span {P}))) (MvPolynomial (Fin 2) K ⧸ Ideal.span {P}) ≃ₐ[K]
      formalPlane P := by
  let R := MvPolynomial (Fin 2) K
  let I := MvPolynomial.idealOfVars (Fin 2) K
  let A := AdicCompletion I R
  let e : MvPowerSeries (Fin 2) K ≃ₐ[K] A :=
    (MvPowerSeries.toAdicCompletionAlgEquiv (Fin 2) K).restrictScalars K
  have he : e (P : MvPowerSeries (Fin 2) K) = algebraMap R A P :=
    MvPowerSeries.toAdicCompletion_coe P
  have hI : Ideal.span {algebraMap R A P} =
      (Ideal.span {(P : MvPowerSeries (Fin 2) K)}).map (e : _ →+* _) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {algebraMap R A P} = Ideal.span {e _}
    rw [he]
  exact (completionPrincipalQuotient (K := K) I P hp).symm.trans
    (Ideal.quotientEquivAlg _ _ e hI).symm

end Nodal
end

noncomputable section
namespace Nodal

lemma two_by_two {R : Type u} [CommRing R] (x y a b c d : R)
    (hu : IsUnit (a * d - b * c)) :
    Ideal.span {a * x + b * y, c * x + d * y} = Ideal.span {x, y} := by
  let I : Ideal R := Ideal.span {a * x + b * y, c * x + d * y}
  let J : Ideal R := Ideal.span {x,y}
  have h₁ : a * x + b * y ∈ I := Ideal.subset_span (by simp)
  have h₂ : c * x + d * y ∈ I := Ideal.subset_span (by simp)
  have hx : x ∈ J := Ideal.subset_span (by simp)
  have hy : y ∈ J := Ideal.subset_span (by simp)
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (rfl | h)
    · exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_left _ hy)
    · rcases h with rfl
      exact J.add_mem (J.mul_mem_left _ hx) (J.mul_mem_left _ hy)
  · rw [Ideal.span_le]
    intro z hz
    rcases hz with h | h
    · rw [show z = x from h]
      change x ∈ I
      obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
      have eq : x = r * (d * (a * x + b * y) - b * (c * x + d * y)) := by
        linear_combination -x * hr
      rw [eq]
      exact I.mul_mem_left r (I.sub_mem (I.mul_mem_left d h₁) (I.mul_mem_left b h₂))
    · rw [show z = y from h]
      change y ∈ I
      obtain ⟨r,hr⟩ := isUnit_iff_exists_inv.mp hu
      have eq : y = r * (a * (c * x + d * y) - c * (a * x + b * y)) := by
        linear_combination -y * hr
      rw [eq]
      exact I.mul_mem_left r (I.sub_mem (I.mul_mem_left a h₂) (I.mul_mem_left c h₁))
end Nodal
end

noncomputable section
namespace Nodal

lemma quadratic_split {R : Type u} [CommRing R] (x y c d e : R)
    (h2 : IsUnit (2 : R)) (hc : c = 0 ∨ IsUnit c)
    (hd : IsUnit (d ^ 2 - 4 * c * e)) (hs : ∃ r : R, r ^ 2 = d ^ 2 - 4 * c * e) :
    ∃ z w : R, Ideal.span {z,w} = Ideal.span {x,y} ∧
      Ideal.span {z * w} = Ideal.span {c * x ^ 2 + d * x * y + e * y ^ 2} := by
  rcases hc with hc | hc
  · subst c
    simp only [mul_zero, zero_mul, sub_zero] at hd
    have hu : IsUnit d := by simpa only [sq, IsUnit.mul_iff, and_self] using hd
    refine ⟨d * x + e * y, 0 * x + 1 * y, two_by_two _ _ _ _ _ _ (by simpa using hu), ?_⟩
    congr 1
    ring_nf
  obtain ⟨r,hr⟩ := hs
  have hu : IsUnit r := by
    rw [← hr, sq, IsUnit.mul_iff] at hd
    exact hd.1
  have h4 : IsUnit (4 * c) := by
    rw [show (4 : R) = 2 * 2 by norm_num]
    exact (h2.mul h2).mul hc
  refine ⟨2 * c * x + (d + r) * y, 2 * c * x + (d - r) * y,
    two_by_two _ _ _ _ _ _ ?_, ?_⟩
  · rw [show 2 * c * (d - r) - (d + r) * (2 * c) = -(4 * c * r) by ring]
    exact (h4.mul hu).neg
  · rw [show (2 * c * x + (d + r) * y) * (2 * c * x + (d - r) * y) =
        4 * c * (c * x ^ 2 + d * x * y + e * y ^ 2) by linear_combination -y ^ 2 * hr]
    exact Ideal.span_singleton_mul_left_unit h4 _
end Nodal
end

noncomputable section
namespace Nodal

private lemma surj_inj {R : Type u} [CommRing R] [IsNoetherianRing R]
    (f : R →+* R) (h : Function.Surjective f) : Function.Injective f := by
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra hn
  let g : Ideal R → Ideal R := Ideal.comap f
  have hg : StrictMono g :=
    (show Monotone g from fun _ _ h => Ideal.comap_mono h).strictMono_of_injective
      (Ideal.comap_injective_of_surjective f h)
  have ht : (⊥ : Ideal R) < g ⊥ := bot_lt_iff_ne_bot.mpr hn
  have hm : StrictMono (fun n : ℕ => g^[n] ⊥) := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [Function.iterate_succ_apply]
    exact hg.iterate n ht
  exact not_strictMono_of_wellFoundedGT _ hm

abbrev PS (K : Type u) [Field K] := MvPowerSeries (Fin 2) K
variable {K : Type u} [Field K]
abbrev xx : PS K := MvPowerSeries.X 0
abbrev yy : PS K := MvPowerSeries.X 1
abbrev cc : PS K →+* K := MvPowerSeries.constantCoeff
abbrev ci : K →+* PS K := MvPowerSeries.C
abbrev mm (K : Type u) [Field K] : Ideal (PS K) := Ideal.span {xx,yy}

lemma mm_complete (K : Type u) [Field K] : IsAdicComplete (mm K) (PS K) := by
  have h : mm K = Ideal.span (Set.range (MvPowerSeries.X (R := K) (σ := Fin 2))) := by
    unfold mm
    congr 1
    ext x
    constructor
    · rintro (h | h)
      · exact ⟨0, h.symm⟩
      · exact ⟨1, (show x = yy from h).symm⟩
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp [xx,yy]
  rw [h]
  infer_instance

lemma mm_iff {x : PS K} : x ∈ mm K ↔ cc x = 0 := by
  constructor
  · intro h
    obtain ⟨a,b,h⟩ := Ideal.mem_span_pair.mp h
    rw [← h]
    simp [cc, xx, yy]
  · intro h
    let a : PS K := fun m => if m 0 = 0 then 0 else x m
    have ha : xx ∣ a := by
      apply MvPowerSeries.X_dvd_iff.mpr
      intro m hm
      change (if m 0 = 0 then 0 else x m) = 0
      exact if_pos hm
    have hb : yy ∣ x - a := by
      apply MvPowerSeries.X_dvd_iff.mpr
      intro m hm
      change x m - (if m 0 = 0 then 0 else x m) = 0
      split_ifs with h₀
      · have hm' : m = 0 := by
          ext i
          fin_cases i
          · exact h₀
          · exact hm
        rw [hm', sub_zero]
        exact h
      · exact sub_self _
    exact (show a + (x - a) = x by ring) ▸
      (mm K).add_mem (Ideal.mem_of_dvd _ ha (Ideal.subset_span (by simp)))
        (Ideal.mem_of_dvd _ hb (Ideal.subset_span (by simp)))

end Nodal
end

noncomputable section
namespace Nodal
variable {K : Type u} [Field K]

lemma coord_change (z w : PS K) (h : Ideal.span {z,w} = mm K) :
    ∃ E : PS K ≃ₐ[K] PS K, E xx = z ∧ E yy = w := by
  letI := mm_complete K
  letI : IsNoetherianRing (PS K) := MvPowerSeries.isNoetherianRing K
  let t : Fin 2 → PS K := ![z,w]
  have ht : MvPowerSeries.HasSubst t := by
    apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro i
    apply mm_iff.mp
    rw [← h]
    fin_cases i <;> apply Ideal.subset_span <;> simp [t]
  let F : PS K →ₐ[K] PS K := MvPowerSeries.substAlgHom ht
  let f := F.toRingHom
  have hx : f xx = z := MvPowerSeries.substAlgHom_X ht 0
  have hy : f yy = w := MvPowerSeries.substAlgHom_X ht 1
  have hf : (mm K).map f = mm K := by
    unfold mm at *
    rw [Ideal.map_span, Set.image_insert_eq, Set.image_singleton, hx, hy, h]
  haveI : IsHausdorff ((mm K).map f) (PS K) := by rw [hf]; infer_instance
  have hs : Function.Surjective f := by
    apply surjective_of_mk_map_comp_surjective (I := mm K)
    intro x
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    refine ⟨ci (cc r), ?_⟩
    rw [RingHom.comp_apply, Ideal.Quotient.eq, hf, mm_iff, map_sub]
    have hc (k : K) : f (ci k) = ci k := F.commutes k
    rw [hc]
    simp [cc, ci]
  exact ⟨AlgEquiv.ofBijective F ⟨surj_inj f hs,hs⟩,hx,hy⟩

lemma sqrt_unit [CharZero K] [IsAlgClosed K] (P : PS K) (h : IsUnit P) :
    ∃ r, r ^ 2 = P := by
  letI := mm_complete K
  letI := IsAdicComplete.henselianRing (PS K) (mm K)
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (cc P) (n := 2) (by decide)
  have hn : z ≠ 0 := by
    intro he
    exact (h.map cc).ne_zero (by rw [← hz,he]; simp)
  let p : Polynomial (PS K) := X ^ 2 - C P
  have he : p.eval (ci z) ∈ mm K := by
    rw [mm_iff]
    simp [p,ci,cc] at hz ⊢
    exact sub_eq_zero.mpr hz
  have hd : IsUnit (p.derivative.eval (ci z)) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simp [p,derivative_X_pow,ci,isUnit_iff_ne_zero,hn]
  obtain ⟨r,hr,_⟩ := HenselianRing.is_henselian (I := mm K) p
    (monic_X_pow_sub_C _ (by decide)) _ he (hd.map _)
  exact ⟨r,by simpa [Polynomial.IsRoot,p,sub_eq_zero] using hr⟩
end Nodal
end

noncomputable section
namespace Nodal
variable {K : Type u} [Field K]

lemma xx_prime : Prime (xx : PS K) := by
  apply (MulEquiv.prime_iff (MvPowerSeries.finSuccEquiv K 1)).mp
  rw [xx, MvPowerSeries.finSuccEquiv_X_zero]
  letI : IsDomain (MvPowerSeries (Fin 1) K) :=
    (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨inferInstance,inferInstance⟩
  exact PowerSeries.X_prime

lemma yy_prime : Prime (yy : PS K) := by
  let e : Equiv.Perm (Fin 2) := Equiv.swap 1 0
  apply (MulEquiv.prime_iff (MvPowerSeries.renameEquiv K e)).mp
  change Prime (MvPowerSeries.rename e (MvPowerSeries.X (R := K) 1))
  rw [MvPowerSeries.rename_X, show e 1 = 0 by simp [e]]
  exact xx_prime

lemma xx_not_dvd_yy : ¬ (xx : PS K) ∣ yy := by
  intro h
  have he := MvPowerSeries.X_dvd_iff.mp h (Finsupp.single (1 : Fin 2) 1) (by simp)
  simp [yy,MvPowerSeries.coeff_X] at he

lemma node_reduced (K : Type u) [Field K] : _root_.IsReduced (NodeAlgebra K) := by
  apply (Ideal.isRadical_iff_quotient_reduced _).mp
  intro x hx
  obtain ⟨n,hn⟩ := hx
  have h : (xx : PS K) * yy ∣ x ^ n := Ideal.mem_span_singleton.mp hn
  have hx₁ := xx_prime.dvd_of_dvd_pow ((dvd_mul_right _ _).trans h)
  have hx₂ := yy_prime.dvd_of_dvd_pow ((dvd_mul_left _ _).trans h)
  obtain ⟨v,hv⟩ := hx₂
  rw [hv] at hx₁ ⊢
  obtain ⟨w,hw⟩ := (xx_prime.dvd_or_dvd hx₁).resolve_left xx_not_dvd_yy
  exact Ideal.mem_span_singleton.mpr ⟨w,by rw [hw]; ring⟩

end Nodal
end

noncomputable section
namespace Nodal
variable {K : Type u} [Field K]

lemma linear_reduced (F : PS K) (z : PS K) (hz : Ideal.span {F,z} = mm K) :
    _root_.IsReduced (PS K ⧸ Ideal.span {F}) := by
  obtain ⟨E,hx,_⟩ := coord_change F z hz
  have hp : Prime F := hx ▸ (MulEquiv.prime_iff E).mpr xx_prime
  letI : (Ideal.span {F}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  infer_instance

lemma formal_geometry [CharZero K] [IsAlgClosed K] (a b c d e l m n : K)
    (hd : a ≠ 0 ∨ b ≠ 0 ∨ d ^ 2 - 4 * c * e ≠ 0) :
    _root_.IsReduced (formalPlane (originForm a b c d e l m n)) ∧
    (a ≠ 0 ∨ b ≠ 0 ∨ Nonempty (formalPlane (originForm a b c d e l m n) ≃ₐ[K] NodeAlgebra K)) := by
  let F := (originForm a b c d e l m n : PS K)
  let D := ci d + ci l * yy
  let H := ci e + ci m * yy + ci n * yy ^ 2
  let A := ci a + ci c * xx + D * yy
  let B := ci b + H * yy
  have hF : F = A * xx + B * yy := by
    simp only [F,originForm,MvPolynomial.coe_add,MvPolynomial.coe_mul,MvPolynomial.coe_pow,
      MvPolynomial.coe_C,MvPolynomial.coe_X,A,B,H,D,ci,xx,yy]
    ring
  by_cases ha : a ≠ 0
  · refine ⟨linear_reduced F yy ?_,Or.inl ha⟩
    have hu : IsUnit A := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [A,xx,yy,ci,ha]
    rw [hF]
    simpa [mm] using (two_by_two xx yy A B 0 1 (by simpa using hu))
  by_cases hb : b ≠ 0
  · refine ⟨linear_reduced F xx ?_,Or.inr (Or.inl hb)⟩
    have hu : IsUnit B := by
      rw [MvPowerSeries.isUnit_iff_constantCoeff]
      simp [B,yy,ci,hb]
    rw [hF]
    simpa [mm] using (two_by_two xx yy A B 1 0 (by simpa using hu))
  have hdisc := (hd.resolve_left ha).resolve_left hb
  have hu : IsUnit (D ^ 2 - 4 * ci c * H) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]
    simpa [D,H,yy,ci,isUnit_iff_ne_zero,map_ofNat] using hdisc
  have hc : ci c = 0 ∨ IsUnit (ci c) := by
    by_cases h : c = 0
    · exact Or.inl (by rw [h,map_zero])
    · exact Or.inr ((isUnit_iff_ne_zero.mpr h).map ci)
  have h2 : IsUnit (2 : PS K) := by
    simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (by norm_num : (2 : K) ≠ 0)).map ci
  obtain ⟨z,w,hzw,hprod⟩ := quadratic_split xx yy (ci c) D H h2 hc hu (sqrt_unit _ hu)
  obtain ⟨E,hx,hy⟩ := coord_change z w hzw
  have he : F = ci c * xx ^ 2 + D * xx * yy + H * yy ^ 2 := by
    rw [hF]
    simp only [A,B,not_not.mp ha,not_not.mp hb,map_zero]
    ring
  have hI : Ideal.span {F} = (Ideal.span {(xx : PS K) * yy}).map (E : PS K →+* PS K) := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {F} = Ideal.span {E (xx * yy)}
    rw [map_mul,hx,hy,hprod,he]
  let e' : NodeAlgebra K ≃ₐ[K] formalPlane (originForm a b c d e l m n) :=
    Ideal.quotientEquivAlg _ _ E hI
  letI := node_reduced K
  exact ⟨isReduced_of_injective e'.symm e'.symm.injective,Or.inr (Or.inr ⟨e'.symm⟩)⟩
end Nodal
end

noncomputable section
namespace Nodal

abbrev MP (K : Type u) [Field K] := MvPolynomial (Fin 2) K
abbrev vx {K : Type u} [Field K] : MP K := MvPolynomial.X 0
abbrev vy {K : Type u} [Field K] : MP K := MvPolynomial.X 1
abbrev vm (K : Type u) [Field K] := MvPolynomial.idealOfVars (Fin 2) K

variable {K B : Type u} [Field K] [CommRing B]

lemma vm_pair : vm K = Ideal.span {vx,vy} := by
  change Ideal.span (Set.range (MvPolynomial.X : Fin 2 → MP K)) = _
  congr 1
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [vx,vy]
  · rintro (h | h)
    · exact ⟨0,h.symm⟩
    · exact ⟨1,(show x = vy from h).symm⟩

lemma vm_iff (p : MP K) : p ∈ vm K ↔ MvPolynomial.constantCoeff p = 0 := by
  rw [← pow_one (vm K), MvPolynomial.mem_pow_idealOfVars_iff']
  constructor
  · exact fun h => h 0 (by simp)
  · intro h d hd
    have hz : d = 0 := by
      rw [← Finsupp.degree_eq_zero_iff]
      exact Nat.lt_one_iff.mp hd
    rw [hz]
    exact h

lemma vm_height (K : Type u) [Field K] : (vm K).height = 2 := by
  have hE : vm K = RingHom.ker (MvPolynomial.constantCoeff : MP K →+* K) :=
    Ideal.ext fun p => vm_iff _
  haveI hp : (vm K).IsPrime := by rw [hE]; exact RingHom.ker_isPrime _
  apply le_antisymm
  · refine (Ideal.height_le_spanFinrank _ hp.ne_top).trans ?_
    rw [vm_pair]
    have hs : ({vx,vy} : Set (MP K)).ncard ≤ 2 := by
      by_cases h : (vx : MP K) = vy
      · simp [h]
      · rw [Set.ncard_pair h]
    exact_mod_cast (Submodule.spanFinrank_span_le_ncard_of_finite (R := MP K)
      (Set.finite_singleton _ |>.insert _)).trans hs
  · let J := Ideal.span {(vx : MP K)}
    have hx : Prime (vx : MP K) := MvPolynomial.X_prime
    haveI : J.IsPrime := (Ideal.span_singleton_prime hx.ne_zero).mpr hx
    have hJ : J < vm K := by
      rw [vm_pair]
      refine lt_of_le_not_ge (by rw [Ideal.span_singleton_le_iff_mem]; exact Ideal.subset_span (by simp)) ?_
      intro h
      have hh := Ideal.mem_span_singleton.mp (h (show (vy : MP K) ∈ Ideal.span {vx,vy}
        from Ideal.subset_span (by simp)))
      exact (by decide : (0 : Fin 2) ≠ 1) (MvPolynomial.X_dvd_X.mp hh)
    have he : J.height = 1 := Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hx.ne_zero) hx.not_unit
    have ht := Ideal.height_add_one_le_of_lt_of_isPrime hJ
    rw [he] at ht
    exact (show (2 : ℕ∞) = 1 + 1 by norm_num).symm.ge.trans ht

lemma closed_height (P : MP K) (hP : P ≠ 0)
    (f : MP K →+* B) (hf : Function.Surjective f) (hk : RingHom.ker f = Ideal.span {P})
    (M : Ideal B) [M.IsMaximal] (hM : M.comap f = vm K) : M.height = 1 := by
  have hm : StrictMono (Ideal.comap f) :=
    (show Monotone (Ideal.comap f) from fun _ _ h => Ideal.comap_mono h).strictMono_of_injective
      (Ideal.comap_injective_of_surjective f hf)
  have htwo : (M.comap f).height = 2 := hM ▸ vm_height K
  have hle : M.height ≤ 1 := by
    apply (Ideal.height_le_iff (n := 1)).mpr
    intro Q hQ hQM
    have hq : Q.height ≤ (↑(0 : ℕ) : ℕ∞) := by
      rw [Ideal.height_le_iff]
      intro T hT hTQ
      have hbot : (⊥ : Ideal (MP K)) < T.comap f := by
        apply bot_lt_iff_ne_bot.mpr
        intro h
        have hp : P ∈ T.comap f := by
          have hp : P ∈ RingHom.ker f := hk.symm ▸ Ideal.subset_span (by simp)
          exact (Ideal.comap_mono (show (⊥ : Ideal B) ≤ T from bot_le) : RingHom.ker f ≤ _) hp
        rw [h] at hp
        exact hP hp
      have ht := Ideal.height_add_one_le_of_lt_of_isPrime hbot
      have hq := Ideal.height_add_one_le_of_lt_of_isPrime (hm hTQ)
      have hh := Ideal.height_add_one_le_of_lt_of_isPrime (hm hQM)
      have h : (⊥ : Ideal (MP K)).height + 1 + 1 + 1 ≤ (M.comap f).height :=
        (add_le_add_left ((add_le_add_left ht 1).trans hq) 1).trans hh
      rw [htwo, Ideal.height_bot] at h
      norm_num at h
    exact lt_of_le_of_lt hq (by simp)
  refine le_antisymm hle ?_
  by_contra! h
  have hz : M.height = 0 := by simpa using h
  have hmem : M.comap f ∈ (RingHom.ker f).minimalPrimes := by
    change M.comap f ∈ (Ideal.comap f ⊥).minimalPrimes
    rw [Ideal.comap_minimalPrimes_eq_of_surjective hf]
    exact ⟨M,Ideal.height_eq_zero_iff.mp hz,rfl⟩
  rw [hk] at hmem
  have hl := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmem
  rw [htwo] at hl
  norm_num at hl

end Nodal
end

noncomputable section
namespace Nodal
variable {K B : Type u} [Field K] [CommRing B]

lemma Presentation.ft {f : K →+* B} {i : Bool} {s t : K} {b z : B}
    (H : Presentation i s t f b z) : f.FiniteType ∧ IsNoetherianRing B := by
  let g : MP K →+* B := MvPolynomial.eval₂Hom f ![b,z]
  have hg (a : K) : g (MvPolynomial.C a) = f a := by simp [g]
  have hb : g vx = b := by simp [g,vx]
  have hz : g vy = z := by simp [g,vy]
  let j := g.rangeRestrict
  let p := g.range.subtype
  let u := j vx
  let v := j vy
  let r : K →+* g.range := j.comp MvPolynomial.C
  have hr (a : K) : p (r a) = f a := hg a
  have eq : Equation i (r s) (r t) u v := by
    have h := H.relation
    cases i
    · change u * (2 * (v ^ 2 - 1) - r s * u) = r t
      apply (show Function.Injective p from Subtype.val_injective)
      simp only [map_mul,map_sub,map_ofNat,map_one,map_pow,hr,show p u = b from hb,show p v = z from hz]
      exact h
    · change u ^ 2 = (1 - v ^ 2) ^ 2 - r s * v ^ 4
      apply (show Function.Injective p from Subtype.val_injective)
      simp only [map_mul,map_sub,map_ofNat,map_one,map_pow,hr,show p u = b from hb,show p v = z from hz]
      exact h
  obtain ⟨l,hl,hu,hv⟩ := H.exists_lift r u v eq
  have hp : p.comp l = RingHom.id B := by
    apply H.unique
    · intro a
      rw [RingHom.comp_apply,hl,hr,RingHom.id_apply]
    · rw [RingHom.comp_apply,hu]
      exact hb
    · rw [RingHom.comp_apply,hv]
      exact hz
  have hs : Function.Surjective g := by
    intro y
    rw [← show p (l y) = y from RingHom.congr_fun hp y]
    exact (l y).property
  refine ⟨?_,isNoetherianRing_of_surjective (MP K) B g hs⟩
  have he : g.comp (algebraMap K (MP K)) = f := RingHom.ext hg
  rw [← he]
  exact (RingHom.FiniteType.of_surjective _ hs).comp (RingHom.finiteType_algebraMap.mpr inferInstance)

lemma rational_point [IsAlgClosed K] (f : K →+* B) (hf : f.FiniteType) (M : Ideal B)
    [M.IsMaximal] : ∃ q : B →+* K, (∀ k, q (f k) = k) ∧ ∀ b, b ∈ M ↔ q b = 0 := by
  letI := Ideal.Quotient.field M
  let r := (Ideal.Quotient.mk M).comp f
  have hft : r.FiniteType :=
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).comp hf
  have hbij := IsAlgClosed.ringHom_bijective_of_isIntegral r
    (RingHom.finite_iff_finiteType_of_isJacobsonRing.mpr hft).to_isIntegral
  let e := RingEquiv.ofBijective r hbij
  refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk M),fun k => e.symm_apply_apply k,fun b => ?_⟩
  change b ∈ M ↔ e.symm (Ideal.Quotient.mk M b) = 0
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

end Nodal
end

noncomputable section
namespace Nodal
open TopologicalSpace

variable {X : Scheme.{u}}

lemma generizations [JacobsonSpace X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → Order.coheight x = 1)
    (x : X) (hx : ¬ IsClosed ({x} : Set X)) : Order.coheight x = 0 := by
  obtain ⟨y,hy,hc⟩ := nonempty_inter_closedPoints (Set.singleton_nonempty x).closure
    isClosed_closure.isLocallyClosed
  have hcy := mem_closedPoints_iff.mp hc
  have lt : y < x := by
    apply lt_of_le_not_ge
    · exact Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
    · intro he
      have hxy : x = y := (Scheme.le_iff_specializes.mp he).mem_closed hcy (Set.mem_singleton y)
      exact hx (hxy.symm ▸ hcy)
  have hh := Order.coheight_add_one_le lt
  rw [h y hcy] at hh
  have h' : Order.coheight x < 1 := by
    by_contra! hpos
    have hbad : (1:ℕ∞) + 1 ≤ 1 := (add_le_add_left hpos 1).trans hh
    norm_num at hbad
  simpa using h'

lemma upper_dim [JacobsonSpace X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → Order.coheight x = 1) :
    topologicalKrullDim X ≤ 1 := by
  let g (Z : IrreducibleCloseds X) := Z.isIrreducible.genericPoint
  have hg (Z : IrreducibleCloseds X) : IsGenericPoint (g Z) (Z : Set X) :=
    Z.isIrreducible.isGenericPoint_genericPoint Z.isClosed
  have hm : StrictMono g := by
    intro Z W hZW
    apply lt_of_le_not_ge
    · exact Scheme.le_iff_specializes.mpr ((hg W).specializes (hZW.le (hg Z).mem))
    · intro he
      apply hZW.not_ge
      change (W : Set X) ⊆ (Z : Set X)
      rw [← (hg W).def]
      exact closure_minimal (Set.singleton_subset_iff.mpr
        ((hg Z).specializes_iff_mem.mp (Scheme.le_iff_specializes.mp he))) Z.isClosed
  refine (Order.krullDim_le_of_strictMono _ hm).trans ?_
  rw [Order.krullDim_eq_iSup_coheight]
  apply iSup_le
  intro x
  by_cases hx : IsClosed ({x} : Set X)
  · simp [h x hx]
  · simp [generizations h x hx]

lemma pure_dim [JacobsonSpace X] [AlgebraicGeometry.IsReduced X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → Order.coheight x = 1)
    (Z : Set X) (hZ : Z ∈ irreducibleComponents X) : topologicalKrullDim (↥Z) = 1 := by
  refine le_antisymm ((topologicalKrullDim_subspace_le X Z).trans (upper_dim h)) ?_
  have hi : IsIrreducible Z := hZ.1
  have hc := isClosed_of_mem_irreducibleComponents Z hZ
  obtain ⟨y,hy,hcy⟩ := nonempty_inter_closedPoints hi.nonempty hc.isLocallyClosed
  have hcy' := mem_closedPoints_iff.mp hcy
  have hn : Z ≠ {y} := by
    rintro rfl
    have hf := isField_stalk_of_closure_mem_irreducibleComponents X y
      (by rw [hcy'.closure_eq]; exact hZ)
    have hzero := ringKrullDim_eq_zero_of_isField hf
    rw [ringKrullDim_stalk_eq_coheight,h y hcy'] at hzero
    simp at hzero
  let z : Z := ⟨y,hy⟩
  have hz : IsClosed ({z} : Set Z) := by
    have he : ({z} : Set Z) = (Subtype.val : Z → X) ⁻¹' ({y} : Set X) := by
      ext a
      exact ⟨fun h => congrArg Subtype.val (show a = z from h), fun h => Subtype.ext h⟩
    rw [he]
    exact hcy'.preimage continuous_subtype_val
  let A : IrreducibleCloseds Z := ⟨{z},isIrreducible_singleton,hz⟩
  letI : IrreducibleSpace Z := isIrreducible_iff_irreducibleSpace.mp hi
  let B : IrreducibleCloseds Z := ⟨Set.univ,IrreducibleSpace.isIrreducible_univ _,isClosed_univ⟩
  apply Order.one_le_krullDim_iff.mpr
  refine ⟨A,B,lt_of_le_not_ge (show ({z} : Set Z) ⊆ Set.univ from Set.subset_univ _) ?_⟩
  intro he
  apply hn
  refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr hy)
  intro x hx
  have heq : (⟨x,hx⟩ : Z) = z := he (Set.mem_univ _)
  exact congrArg Subtype.val heq
end Nodal
end

noncomputable section
namespace Nodal

variable {K R S : Type u} [Field K] [CommRing R] [CommRing S]
variable [Algebra K R] [Algebra K S]

def complete_equiv (I : Ideal R) (J : Ideal S) (E : R ≃ₐ[K] S)
    (h : I.map (E : R →+* S) = J) :
    AdicCompletion I R ≃ₐ[K] AdicCompletion J S := by
  refine completionEquivOfQuotients I J
    (fun n => Ideal.quotientEquivAlg _ _ E (by rw [Ideal.map_pow,h])) ?_
  intro m n hmn
  apply AlgHom.ext
  intro x
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
  rfl

def complete_local_equiv [IsLocalRing R] [IsLocalRing S] (E : R ≃ₐ[K] S) :
    AdicCompletion (IsLocalRing.maximalIdeal R) R ≃ₐ[K]
      AdicCompletion (IsLocalRing.maximalIdeal S) S :=
  complete_equiv _ _ E (IsLocalRing.map_ringEquiv_maximalIdeal E.toRingEquiv)

lemma reduced_of_completion (T : Type u) [CommRing T] [IsLocalRing T] [IsNoetherianRing T]
    (h : _root_.IsReduced (AdicCompletion (IsLocalRing.maximalIdeal T) T)) :
    _root_.IsReduced T := by
  let I := IsLocalRing.maximalIdeal T
  letI : IsHausdorff I T := IsHausdorff.of_le_jacobson I T
    (by rw [IsLocalRing.jacobson_eq_maximalIdeal _ bot_ne_top])
  exact isReduced_of_injective (algebraMap T (AdicCompletion I T)) (AdicCompletion.of_injective I T)

end Nodal
end

noncomputable section
namespace Nodal
variable {K R : Type u} [Field K] [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

lemma smooth_regular (a b c d e l m n : K) (r : MP K →+* R)
    (hm : IsLocalRing.maximalIdeal R = Ideal.span {r vx,r vy})
    (hun : ∀ p, MvPolynomial.constantCoeff p ≠ 0 → IsUnit (r p))
    (hrel : r (originForm a b c d e l m n) = 0) (hdim : ringKrullDim R = 1)
    (hs : a ≠ 0 ∨ b ≠ 0) : IsRegularLocalRing R := by
  let j : K →+* MP K := MvPolynomial.C
  let A := j a + j c * vx + (j d + j l * vy) * vy
  let B := j b + (j e + j m * vy + j n * vy ^ 2) * vy
  have hF : originForm a b c d e l m n = A * vx + B * vy := by
    simp only [originForm,A,B,j,vx,vy]
    ring
  rw [hF,map_add,map_mul,map_mul] at hrel
  have hsingle : ∃ z : R, Ideal.span {r vx,r vy} = Ideal.span {z} := by
    rcases hs with ha | hb
    · have hu : IsUnit (r A) := hun A (by simp [A,vx,vy,j,ha])
      refine ⟨r vy,?_⟩
      rw [← two_by_two (r vx) (r vy) (r A) (r B) 0 1 (by simpa using hu),hrel]
      simp [Ideal.span_insert]
    · have hu : IsUnit (r B) := hun B (by simp [B,vy,j,hb])
      refine ⟨r vx,?_⟩
      rw [← two_by_two (r vx) (r vy) (r A) (r B) 1 0 (by simpa using hu),hrel]
      simp [Ideal.span_insert]
  obtain ⟨z,hz⟩ := hsingle
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hdim,hm,hz]
  have h := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_singleton z)
  rw [Set.ncard_singleton] at h
  exact_mod_cast h

end Nodal
end

noncomputable section
namespace Nodal

variable {K B : Type u} [Field K] [CharZero K] [IsAlgClosed K] [CommRing B]

set_option maxHeartbeats 1500000 in
lemma closed_geometry [Algebra K B] [IsNoetherianRing B]
    (hp : Centered (algebraMap K B)) (hf : (algebraMap K B).FiniteType)
    (M : Ideal B) [M.IsMaximal] :
    M.height = 1 ∧ _root_.IsReduced (Localization.AtPrime M) ∧
      (IsRegularLocalRing (Localization.AtPrime M) ∨
        Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (Localization.AtPrime M))
          (Localization.AtPrime M) ≃ₐ[K] NodeAlgebra K)) := by
  obtain ⟨q,hq,hM⟩ := rational_point _ hf M
  obtain ⟨a,b,c,d,e,l,m,n,E,hd,he,hev⟩ := hp.origin_equiv q hq
  let P := originForm a b c d e l m n
  have hP : P ≠ 0 := originForm_ne_zero _ _ _ _ _ _ _ _ hd
  let D := originRing a b c d e l m n
  let j : MP K →+* D := Ideal.Quotient.mk (Ideal.span {P})
  let g := E.toRingHom.comp j
  have hg : Function.Surjective g := E.surjective.comp Ideal.Quotient.mk_surjective
  have hk : RingHom.ker g = Ideal.span {P} := by
    ext p
    change E (j p) = 0 ↔ _
    rw [map_eq_zero_iff _ E.injective]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hm : M.comap g = vm K := by
    ext p
    change E (Ideal.Quotient.mk _ p) ∈ M ↔ _
    rw [hM,vm_iff,hev]
  have hdim := closed_height P hP g hg hk M hm
  have hmap : (vm K).map g = M := by rw [← hm,Ideal.map_comap_of_surjective _ hg]
  let E' : D ≃ₐ[K] B := AlgEquiv.ofRingEquiv (f := E) he
  have hIJ : ((vm K).map j).map (E' : D →+* B) = M := by
    rw [Ideal.map_map]
    exact hmap
  let T := Localization.AtPrime M
  let e1 := complete_equiv _ _ E' hIJ
  let e2 := completionAtMaximal (K := K) M
  let F : AdicCompletion (IsLocalRing.maximalIdeal T) T ≃ₐ[K] formalPlane P :=
    e2.symm.trans (e1.symm.trans (completePlane P hP))
  obtain ⟨hred,hs⟩ := formal_geometry a b c d e l m n hd
  refine ⟨hdim,reduced_of_completion T (isReduced_of_injective F F.injective),?_⟩
  have hs' : (a ≠ 0 ∨ b ≠ 0) ∨ Nonempty (formalPlane P ≃ₐ[K] NodeAlgebra K) := or_assoc.mpr hs
  rcases hs' with hs | hi
  · left
    let r := (algebraMap B T).comp g
    apply smooth_regular a b c d e l m n r _ _ _ _ hs
    · have h := congrArg (Ideal.map (algebraMap B T)) hmap
      rw [IsLocalization.AtPrime.map_eq_maximalIdeal M T,vm_pair,Ideal.map_map,
        Ideal.map_span,Set.image_insert_eq,Set.image_singleton] at h
      exact h.symm
    · intro p hp
      apply (IsLocalization.AtPrime.isUnit_to_map_iff T M (g p)).mpr
      change p ∉ M.comap g
      rw [hm,vm_iff]
      exact hp
    · have h : g P = 0 := show P ∈ RingHom.ker g from hk.symm ▸ Ideal.subset_span (by simp)
      change (algebraMap B T) (g P) = 0
      rw [h,map_zero]
    · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim,
        ← IsLocalization.height_comap M.primeCompl, IsLocalization.AtPrime.under_maximalIdeal T M,hdim]
      simp
  · exact Or.inr ⟨F.trans (Classical.choice hi)⟩
end Nodal
end

noncomputable section
namespace Nodal
variable {K B : Type u} [Field K] [CommRing B]
variable {X Y : Scheme.{u}}

def specPoint (B : Type u) [CommRing B] (x : Spec (CommRingCat.of B)) : PrimeSpectrum B := x

set_option maxHeartbeats 1500000 in
lemma stalk_comparison [Algebra K B] (p : X ⟶ Spec (CommRingCat.of K))
    (e : Y ⟶ X) (j : Y ⟶ Spec (CommRingCat.of B))
    [IsOpenImmersion e] [IsOpenImmersion j] (y : Y)
    (heq : e ≫ p = j ≫ Spec.map (CommRingCat.ofHom (algebraMap K B))) :
    letI : Algebra K (X.presheaf.stalk (e y)) :=
      (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
        X.presheaf.germ ⊤ (e y) (by simp)).hom).toAlgebra
    Nonempty ((X.presheaf.stalk (e y)) ≃ₐ[K] Localization.AtPrime (specPoint B (j y)).asIdeal) := by
  let f := CommRingCat.ofHom (algebraMap K B)
  let a := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
    X.presheaf.germ ⊤ (e y) (by simp)
  letI : Algebra K (X.presheaf.stalk (e y)) := a.hom.toAlgebra
  let b := (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
    (Spec (CommRingCat.of B)).presheaf.germ ⊤ (j y) (by simp)
  letI : IsIso (e.stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion e from inferInstance)).2 y
  letI : IsIso (j.stalkMap y) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp (show IsOpenImmersion j from inferInstance)).2 y
  let E := asIso (e.stalkMap y) ≪≫ (asIso (j.stalkMap y)).symm ≪≫
    Spec.stalkIso (CommRingCat.of B) (j y)
  have h : a ≫ e.stalkMap y = f ≫ b ≫ j.stalkMap y := by
    have h' := congrArg Scheme.Hom.appTop heq
    rw [Scheme.Hom.comp_appTop,Scheme.Hom.comp_appTop] at h'
    dsimp only [a,b]
    simp only [Category.assoc,Scheme.Hom.germ_stalkMap]
    change (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫ e.appTop ≫
      Y.presheaf.germ ⊤ y trivial = f ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).inv ≫
      j.appTop ≫ Y.presheaf.germ ⊤ y trivial
    rw [← Category.assoc p.appTop,h',Scheme.ΓSpecIso_inv_naturality_assoc,Category.assoc]
  have ha : a ≫ E.hom = f ≫
      CommRingCat.ofHom (algebraMap B (Localization.AtPrime (specPoint B (j y)).asIdeal)) := by
    change a ≫ e.stalkMap y ≫ inv (j.stalkMap y) ≫ (Spec.stalkIso _ (j y)).hom = _
    rw [← Category.assoc,h,Category.assoc,Category.assoc,IsIso.hom_inv_id_assoc]
    dsimp only [b]
    rw [Category.assoc,Spec.germ_stalkMapIso_hom (R := CommRingCat.of B) (j y),
      Iso.inv_hom_id_assoc]
    rfl
  exact ⟨AlgEquiv.ofRingEquiv (R := K) (f := E.commRingCatIsoToRingEquiv)
    (fun k => congrArg (fun m : CommRingCat.of K ⟶ CommRingCat.of
      (Localization.AtPrime (specPoint B (j y)).asIdeal) => m k) ha)⟩
end Nodal
end

noncomputable section
open Nodal

private def CenteredPlaneCover {K : Type u} [Field K] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of K)) : Prop :=
  ∀ x : X, ∃ (B : Type u) (_ : CommRing B) (i : Bool) (s t : K) (f : K →+* B) (b z : B)
    (Y : Scheme.{u}) (e : Y ⟶ X) (j : Y ⟶ Spec (CommRingCat.of B)),
    Presentation i s t f b z ∧ Centered f ∧ IsOpenImmersion e ∧ IsOpenImmersion j ∧
      x ∈ Set.range e ∧ e ≫ p = j ≫ Spec.map (CommRingCat.ofHom f)

private lemma center_plane_cover {K : Type u} [Field K] [CharZero K] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of K)} (h : PlaneCover p) : CenteredPlaneCover p := by
  intro x
  obtain ⟨B, hB, i, s, t, g, b, z, Z, e, j, hm, he, hj, hx, heq⟩ := h x
  exact ⟨B, hB, i, s, t, g, b, z, Z, e, j, hm, hm.centered, he, hj, hx, heq⟩

set_option maxHeartbeats 1500000 in
private lemma chart_point_geometry {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) (hc : CenteredPlaneCover p) (x : X) :
    _root_.IsReduced (X.presheaf.stalk x) ∧
      (IsClosed ({x} : Set X) → Order.coheight x = 1 ∧
        (IsRegularLocalRing (X.presheaf.stalk x) ∨ IsOrdinaryDoublePoint p x)) := by
  obtain ⟨B, hB, i, s, t, f, b, z, Y, e, j, hp, h, he, hj, ⟨y,rfl⟩, heq⟩ := hc x
  obtain ⟨hf, hn⟩ := hp.ft
  letI : Algebra K B := f.toAlgebra
  letI : IsJacobsonRing B := hf.isJacobsonRing
  letI : Algebra K (X.presheaf.stalk (e y)) :=
    (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ p.appTop ≫
      X.presheaf.germ ⊤ (e y) (by simp)).hom).toAlgebra
  let E := Classical.choice (stalk_comparison p e j y heq)
  have H (M : Ideal B) [M.IsMaximal] := closed_geometry (K := K) (B := B) h hf M
  constructor
  · have hr : _root_.IsReduced B :=
      isReduced_ofLocalizationMaximal B (fun M _ => (H M).2.1)
    letI : _root_.IsReduced (Localization.AtPrime (specPoint B (j y)).asIdeal) :=
      isReduced_localizationPreserves (specPoint B (j y)).asIdeal.primeCompl _ hr
    exact isReduced_of_injective E E.injective
  intro hx
  have hy : y ∈ closedPoints Y :=
    preimage_closedPoints_subset e.isOpenEmbedding.injective e.continuous (show e y ∈ closedPoints X from hx)
  have hjy : j y ∈ closedPoints (Spec (CommRingCat.of B)) := by
    change y ∈ j ⁻¹' closedPoints (Spec (CommRingCat.of B))
    rw [j.isOpenEmbedding.preimage_closedPoints]
    exact hy
  letI := (PrimeSpectrum.isClosed_singleton_iff_isMaximal (specPoint B (j y))).mp hjy
  obtain ⟨hdim,_,hs⟩ := H (specPoint B (j y)).asIdeal
  constructor
  · rw [coheight_eq_of_isOpenImmersion e, ← coheight_eq_of_isOpenImmersion j,
      ← idealHeight_eq_coheight (CommRingCat.of B)]
    exact hdim
  rcases hs with hr | hs
  · exact Or.inl (IsRegularLocalRing.of_ringEquiv E.symm.toRingEquiv)
  · exact Or.inr ⟨hx,⟨(complete_local_equiv E).trans (Classical.choice hs)⟩⟩

private lemma plane_fiber_geometry {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {X : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K)) [IsProper p] (hc : CenteredPlaneCover p) :
    AlgebraicGeometry.IsReduced X ∧
      (∀ Z ∈ irreducibleComponents X, topologicalKrullDim (↥Z) = 1) ∧
      ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) ∨ IsOrdinaryDoublePoint p x := by
  letI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  letI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have H := chart_point_geometry p hc
  letI : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => (H x).1
  letI : AlgebraicGeometry.IsReduced X := isReduced_of_isReduced_stalk X
  have hdim : ∀ x : X, IsClosed ({x} : Set X) → Order.coheight x = 1 :=
    fun x hx => ((H x).2 hx).1
  refine ⟨inferInstance,pure_dim hdim,fun x => ?_⟩
  by_cases hx : IsClosed ({x} : Set X)
  · exact ((H x).2 hx).2
  left
  letI : Ring.KrullDimLE 0 (X.presheaf.stalk x) :=
    krullDimLE_of_coheight_le (by simp [generizations hdim x hx])
  have hf : IsField (X.presheaf.stalk x) := Ring.KrullDimLE.isField_of_isReduced
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hf,ringKrullDim_eq_zero_of_isField hf]
  simp

private lemma family_plane_cover {k K : Type u} [Field k] [CharZero k] [Field K]
    (g : BaseRing k →+* K) :
    PlaneCover (pullback.snd family (Spec.map (CommRingCat.ofHom g))) := by
  let r := (planeCover_rule (K := K)).changeBase (Spec.map (CommRingCat.ofHom g))
  refine family_rule r ?_ ?_
  · intro B _ s t f b z h
    exact h.present.fiber g
  · exact r.restrict (infinityWindow (productParam k)).ι _
      ((infinityPresentation (productParam k)).fiber g)

private lemma family_fiber_check :
    ∀ s : baseSpec Ground.{u},
      let X := pullback family (geometricPoint s)
      let p := pullback.snd family (geometricPoint s)
      AlgebraicGeometry.IsReduced X ∧
        (∀ Z ∈ irreducibleComponents X, topologicalKrullDim (↥Z) = 1) ∧
        ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) ∨ IsOrdinaryDoublePoint p x := by
  intro s
  let K := AlgebraicClosure ((baseSpec Ground.{u}).residueField s)
  let g : BaseRing Ground.{u} →+* K := (Spec.preimage (geometricPoint s)).hom
  let a : Ground.{u} →+* K := g.comp (C.comp C)
  letI : CharZero K := ⟨fun m n e => by
    apply Nat.cast_injective (R := Ground.{u})
    apply a.injective
    simpa only [map_natCast] using e⟩
  letI := family_proper (k := Ground.{u})
  refine plane_fiber_geometry (K := K) (pullback.snd family (geometricPoint s)) ?_
  have h := family_plane_cover g
  unfold g at h
  rw [CommRingCat.ofHom_hom, Spec.map_preimage] at h
  exact center_plane_cover h

end

private lemma resolution_charts :
    ∃ (C S : Scheme.{u}) (f : C ⟶ S) (τ : Aut C)
      (U₁ U₂ : (resolutionChartSpec Coord.{u}).Opens)
      (hp₁ : chartPoint evalPos ∈ U₁) (hp₂ : chartPoint evalNeg ∈ U₂)
      (i₁ : U₁.toScheme ⟶ C) (i₂ : U₂.toScheme ⟶ C)
      (_ : IsOpenImmersion i₁) (_ : IsOpenImmersion i₂)
      (t₁ : Spec (CommRingCat.of (ResolutionField Coord.{u})) ⟶ U₁.toScheme)
      (t₂ : Spec (CommRingCat.of (ResolutionField Coord.{u})) ⟶ U₂.toScheme),
      IsPrestableCurve f ∧ τ * τ = 1 ∧ τ.hom ≫ f = f ∧
      τ.hom (i₁ ⟨chartPoint evalPos, hp₁⟩) = i₂ ⟨chartPoint evalNeg, hp₂⟩ ∧
      (∀ s : S, IsUnit (2 : S.presheaf.stalk s)) ∧
      t₁ ≫ U₁.ι = Spec.map (CommRingCat.ofHom (functionMap (0 : Coord.{u}))) ∧
      t₂ ≫ U₂.ι = Spec.map (CommRingCat.ofHom (functionMap branchDifference.{u})) ∧ t₁ ≫ i₁ = t₂ ≫ i₂ := by
  have hflat := family_flat (k := Ground.{u})
  have hfib := family_fiber_check.{u}
  obtain ⟨τ, hτ, hover, hpart⟩ := family_action (k := Ground.{u})
  obtain ⟨U₁, U₂, hp₁, hp₂, i₁, i₂, hi₁, hi₂, t₁, t₂, hx, ht₁, ht₂, hgen⟩ :=
    finiteBlow_charts (k := Ground.{u})
  letI := hi₁
  letI := hi₂
  refine ⟨TotalCurve Ground.{u}, baseSpec Ground.{u}, family, τ, U₁, U₂, hp₁, hp₂,
    i₁ ≫ finitePart, i₂ ≫ finitePart, inferInstance, inferInstance, t₁, t₂,
    ⟨family_proper, hflat, family_fp, hfib⟩, hτ, hover, ?_, base_two_unit, ht₁, ht₂, ?_⟩
  · change (finitePart ≫ τ.hom) (i₁ ⟨_, hp₁⟩) = finitePart (i₂ ⟨_, hp₂⟩)
    rw [hpart, Scheme.Hom.comp_apply, hx]
  · rw [← Category.assoc, ← Category.assoc, hgen]


private lemma opposite_resolutions :
    ∃ (C S : Scheme.{u}) (f : C ⟶ S) (τ : Aut C) (e x y : C)
      (hx : e ⤳ x) (hy : e ⤳ y) (L : Type u) (_ : Field L)
      (φ : C.presheaf.stalk x →+* L) (K : Subfield L),
      IsPrestableCurve f ∧ τ * τ = 1 ∧ τ.hom ≫ f = f ∧ τ.hom x = y ∧
      (∀ s : S, IsUnit (2 : S.presheaf.stalk s)) ∧ (∃ a, φ a ∉ K) ∧
      ∀ (a : C.presheaf.stalk x) (b : C.presheaf.stalk y),
        C.presheaf.stalkSpecializes hx a = C.presheaf.stalkSpecializes hy b → φ a ∈ K := by
  obtain ⟨C, S, f, τ, U₁, U₂, hp₁, hp₂, i₁, i₂, hi₁, hi₂, t₁, t₂, hf, hτ,
    hover, hxy, hu, ht₁, ht₂, hgen⟩ := resolution_charts.{u}
  letI := hi₁
  letI := hi₂
  let g := t₁ ≫ i₁
  let j₁ := functionMap (0 : Coord.{u})
  let j₂ := functionMap branchDifference.{u}
  have hj₁ : Function.Injective j₁ := functionMap_injective _
  have hj₂ : Function.Injective j₂ := functionMap_injective _
  obtain ⟨hx, α₁, hmap₁⟩ := chartStalk_compat evalPos j₁ hj₁ U₁ hp₁ i₁ t₁ ht₁ g rfl
  obtain ⟨hy, α₂, hmap₂⟩ := chartStalk_compat evalNeg j₂ hj₂ U₂ hp₂ i₂ t₂ ht₂ g hgen.symm
  refine ⟨C, S, f, τ, g (IsLocalRing.closedPoint _), _, _, hx, hy, FractionRing Ground.{u}[X],
    inferInstance, (chartResidueMap (T := chartStalk evalPos) evalPos).comp α₁.toRingHom,
    (algebraMap Ground.{u} (FractionRing Ground.{u}[X])).fieldRange,
    hf, hτ, hover, hxy, hu, ?_, ?_⟩
  · obtain ⟨a, ha⟩ := chartResidueMap_witness (T := chartStalk evalPos) evalPos
    refine ⟨α₁.symm a, ?_⟩
    change chartResidueMap evalPos (α₁ (α₁.symm a)) ∉ _
    rwa [RingEquiv.apply_symm_apply]
  · intro a b heq
    exact opposite_resolutions_local_residue evalPos evalNeg branchDifference_ne
      evalPos_branchDifference evalNeg_branchDifference j₁ j₂ hj₁ hj₂
      functionMap_zero_comp (functionMap_comp _) (α₁ a) (α₂ b)
      ((hmap₁ a).trans ((congrArg (Scheme.stalkClosedPointTo g) heq).trans (hmap₂ b).symm))

private abbrev Two := ULift.{v} (Multiplicative (ZMod 2))

private lemma two_cases (g : Two.{v}) : g = 1 ∨ g = ⟨Multiplicative.ofAdd 1⟩ := by
  have hz (z : ZMod 2) : z = 0 ∨ z = 1 := by
    fin_cases z
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hz g.down.toAdd with h | h
  · exact Or.inl (congrArg (fun z => (⟨Multiplicative.ofAdd z⟩ : Two.{v})) h)
  · exact Or.inr (congrArg (fun z => (⟨Multiplicative.ofAdd z⟩ : Two.{v})) h)

private def twoAction {C : Scheme.{u}} (τ : Aut C) (hτ : τ * τ = 1) :
    Two.{v} →* Aut C where
  toFun g := if g = 1 then 1 else τ
  map_one' := if_pos rfl
  map_mul' g h := by
    rcases two_cases g with rfl | rfl <;> rcases two_cases h with rfl | rfl <;>
      simp [hτ, show (⟨Multiplicative.ofAdd 1⟩ : Two.{v}) ≠ 1 by decide,
        show (⟨Multiplicative.ofAdd 1⟩ : Two.{v}) * ⟨Multiplicative.ofAdd 1⟩ = 1 by decide]

private lemma two_generator_ne_one : (⟨Multiplicative.ofAdd 1⟩ : Two.{v}) ≠ 1 := by
  decide

private lemma disproof_aux (h :
    ∀ (G : Type v) [Group G] [Fintype G] (C S : Scheme.{u})
      (f : C ⟶ S), IsPrestableCurve f → ∀ (ρ : G →* Aut C),
      (∀ g : G, (ρ g).hom ≫ f = f) →
      (∀ s : S, IsUnit (Fintype.card G : S.presheaf.stalk s)) →
      ∃ (Q : Scheme.{u}) (q : C ⟶ Q), IsGoodCategoricalQuotient ρ q) : False := by
  obtain ⟨C, S, f, τ, e, x, y, hex, hey, L, hL, φ, K, hf, hτ, hover, hxy, hunit, hK, hres⟩ :=
    opposite_resolutions.{u}
  letI := hL
  let ρ : Two.{v} →* Aut C := twoAction τ hτ
  have hρ : ρ ⟨Multiplicative.ofAdd 1⟩ = τ := by
    change (if (⟨Multiplicative.ofAdd 1⟩ : Two.{v}) = 1 then 1 else τ) = τ
    exact if_neg two_generator_ne_one
  obtain ⟨Q, q, hq⟩ := h _ C S f hf ρ (by
    intro g
    rcases two_cases g with rfl | rfl
    · rw [map_one]
      exact Category.id_comp f
    · simpa only [hρ] using hover) (by
    simp only [Fintype.card_ulift, ZMod.card, Nat.cast_ofNat]
    exact hunit)
  obtain ⟨U, hU, hx, hy⟩ := exists_common_affine_of_quotient hq
    ⟨Multiplicative.ofAdd 1⟩ x
  exact no_common_affine_of_residue hex hey φ K hK hres U hU hx
    (by simpa only [hρ, hxy] using hy)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406070.main) := by
  exact disproof_aux

