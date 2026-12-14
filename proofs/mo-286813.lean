import OMAStatements.S_mo_286813

-- Secant words on cubic hypersurfaces, Left to Solve mo-286813.
-- Credit: @NERV-WMY

namespace CubicCandidate
open MvPolynomial
open OMA.S_mo_286813

noncomputable def curve (K : Type*) [Field K] : MvPolynomial (Fin 3) K :=
  X 0 ^ 3 - X 1 ^ 2 * X 2

def point {K : Type*} [Field K] (a : Option K) : Fin 3 → K :=
  match a with
  | none => ![0, 0, 1]
  | some u => ![u, 1, u ^ 3]

def combine {K : Type*} [Field K] (a b : Option K) : Option K :=
  match a, b with
  | some u, some v => some (-u - v)
  | _, _ => none

def atom (i : Fin 3) : FreeMagma (Fin 3) := FreeMagma.of i

def counterword : FreeMagma (Fin 3) :=
  .mul (.mul (.mul (atom 0) (atom 1)) (.mul (atom 0) (atom 2)))
    (.mul (atom 1) (atom 2))

end CubicCandidate
namespace CubicCandidate

open MvPolynomial

theorem curve_homogeneous (K : Type*) [Field K] : (curve K).IsHomogeneous 3 := by
  unfold curve
  apply IsHomogeneous.sub
  · simpa using (isHomogeneous_X (R := K) (0 : Fin 3)).pow 3
  · simpa using ((isHomogeneous_X (R := K) (1 : Fin 3)).pow 2).mul
        (isHomogeneous_X (R := K) (2 : Fin 3))

theorem curve_nonzero (K : Type*) [Field K] : curve K ≠ 0 := by
  intro h
  have he := congrArg (MvPolynomial.eval (![1, 0, 0] : Fin 3 → K)) h
  simp [curve] at he

theorem point_ne_zero {K : Type*} [Field K] (t : Option K) : point t ≠ 0 := by
  intro h
  cases t with
  | none =>
    have hh := congrFun h (2 : Fin 3)
    simp [point] at hh
  | some t =>
    have hh := congrFun h (1 : Fin 3)
    simp [point] at hh

theorem point_on_curve {K : Type*} [Field K] (t : Option K) :
    eval (point t) (curve K) = 0 := by
  cases t <;> simp [point, curve]

theorem point_representation {K : Type*} [Field K] {x : Fin 3 → K} (hx : x ≠ 0)
    (hf : eval x (curve K) = 0) :
    ∃ t : Option K, ∃ c : K, c ≠ 0 ∧ x = c • point t := by
  have hf' : x 0 ^ 3 = x 1 ^ 2 * x 2 := by
    simpa only [curve, map_sub, map_mul, map_pow, eval_X, sub_eq_zero] using hf
  by_cases hz : x 1 = 0
  · have h0 : x 0 = 0 := by
      by_contra h
      exact (pow_ne_zero 3 h) (by simpa [hz] using hf')
    have h2 : x 2 ≠ 0 := by
      intro he
      apply hx
      funext j
      fin_cases j <;> assumption
    refine ⟨none, x 2, h2, ?_⟩
    funext j
    fin_cases j <;> simp [point, h0, hz]
  · refine ⟨some (x 0 / x 1), x 1, hz, ?_⟩
    funext j
    fin_cases j
    · simp [point, mul_div_cancel₀, hz]
    · simp [point]
    · change x 2 = x 1 * (x 0 / x 1)^3
      rw [div_pow, hf', ← mul_div_assoc, show x 1 * (x 1 ^ 2 * x 2) = x 2 * x 1 ^ 3 by ring,
        mul_div_cancel_right₀ _ (pow_ne_zero 3 hz)]

end CubicCandidate
namespace CubicCandidate

open MvPolynomial OMA.S_mo_286813

variable {K : Type*} [Field K]

private theorem curve_substitution (x y : Fin 3 → K) :
    aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) (curve K) =
      Polynomial.C (x 0 ^ 3 - x 1 ^ 2 * x 2) +
      Polynomial.C (3 * x 0 ^ 2 * y 0 - (x 1 ^ 2 * y 2 + 2 * x 1 * y 1 * x 2)) *
        Polynomial.X ^ 1 +
      Polynomial.C (3 * x 0 * y 0 ^ 2 - (y 1 ^ 2 * x 2 + 2 * x 1 * y 1 * y 2)) *
        Polynomial.X ^ 2 +
      Polynomial.C (y 0 ^ 3 - y 1 ^ 2 * y 2) * Polynomial.X ^ 3 := by
  simp only [curve, map_sub, map_mul, map_pow, aeval_X, map_add, map_ofNat]
  ring

private theorem curve_coeff_one (x y : Fin 3 → K) :
    lineCoeff (curve K) x y 1 =
      3 * x 0 ^ 2 * y 0 - (x 1 ^ 2 * y 2 + 2 * x 1 * y 1 * x 2) := by
  rw [lineCoeff, curve_substitution]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  simp

private theorem curve_coeff_two (x y : Fin 3 → K) :
    lineCoeff (curve K) x y 2 =
      3 * x 0 * y 0 ^ 2 - (y 1 ^ 2 * x 2 + 2 * x 1 * y 1 * y 2) := by
  rw [lineCoeff, curve_substitution]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C]
  simp

theorem chord_same_label (a : Option K) (s t : K) :
    chord (curve K) (some (s • point a)) (some (t • point a)) = none := by
  have h : ∀ i j : Fin 3, (s • point a) i * (t • point a) j =
      (s • point a) j * (t • point a) i := by
    intro i j
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [chord, if_pos (Or.inl h)]

private theorem labels_separated {a b : Option K} (hab : a ≠ b) :
    ¬ ∀ i j, point a i * point b j = point a j * point b i := by
  intro h
  cases a with
  | none =>
    cases b with
    | none => exact hab rfl
    | some v => simpa [point] using h (2 : Fin 3) 1
  | some u =>
    cases b with
    | none => simpa [point] using h (1 : Fin 3) 2
    | some v =>
      have huv : u = v := by simpa [point] using h (0 : Fin 3) 1
      exact hab (congrArg some huv)

private theorem scaled_point_nonzero (a : Option K) {c : K} (hc : c ≠ 0) :
    c • point a ≠ 0 := by
  intro h
  apply hc
  cases a with
  | none => simpa [point] using congrFun h (2 : Fin 3)
  | some u => simpa [point] using congrFun h (1 : Fin 3)

private theorem chord_from_vector {x y z : Fin 3 → K}
    (hxy : ¬ ∀ i j, x i * y j = x j * y i) (hz : z ≠ 0)
    (heq : lineCoeff (curve K) x y 2 • x - lineCoeff (curve K) x y 1 • y = z) :
    chord (curve K) (some x) (some y) = some z := by
  have h : ¬ ((∀ i j, x i * y j = x j * y i) ∨
      (lineCoeff (curve K) x y 1 = 0 ∧ lineCoeff (curve K) x y 2 = 0)) := by
    rintro (hminors | ⟨h₁, h₂⟩)
    · exact hxy hminors
    · exact hz (by simpa [h₁, h₂] using heq.symm)
  simp only [chord, if_neg h, heq]

theorem chord_distinct_label {a b : Option K} (hab : a ≠ b)
    {s t : K} (hs : s ≠ 0) (ht : t ≠ 0) :
    ∃ c : K, c ≠ 0 ∧
      chord (curve K) (some (s • point a)) (some (t • point b)) =
        some (c • point (combine a b)) := by
  have hxy : ¬ ∀ i j : Fin 3, (s • point a) i * (t • point b) j =
      (s • point a) j * (t • point b) i := by
    intro h
    apply labels_separated hab
    intro i j
    apply mul_left_cancel₀ (mul_ne_zero hs ht)
    calc
      s * t * (point a i * point b j) = (s • point a) i * (t • point b) j := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
      _ = (s • point a) j * (t • point b) i := h i j
      _ = s * t * (point a j * point b i) := by
        simp only [Pi.smul_apply, smul_eq_mul]
        ring
  have hst : s ^ 2 * t ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hs) (pow_ne_zero _ ht)
  cases a with
  | none =>
    cases b with
    | none => exact (hab rfl).elim
    | some v =>
      have hc : -(s ^ 2 * t ^ 2) ≠ 0 := neg_ne_zero.mpr hst
      refine ⟨_, hc, chord_from_vector hxy (scaled_point_nonzero _ hc) ?_⟩
      funext i
      fin_cases i <;> simp [curve_coeff_one, curve_coeff_two, point, combine]
      ring
  | some u =>
    cases b with
    | none =>
      refine ⟨_, hst, chord_from_vector hxy (scaled_point_nonzero _ hst) ?_⟩
      funext i
      fin_cases i <;> simp [curve_coeff_one, curve_coeff_two, point, combine]
      ring
    | some v =>
      have huv : u ≠ v := fun e => hab (congrArg some e)
      have hc : s ^ 2 * t ^ 2 * (u - v) ^ 3 ≠ 0 :=
        mul_ne_zero hst (pow_ne_zero _ (sub_ne_zero.mpr huv))
      refine ⟨_, hc, chord_from_vector hxy (scaled_point_nonzero _ hc) ?_⟩
      funext i
      fin_cases i <;> simp [curve_coeff_one, curve_coeff_two, point, combine] <;> ring

end CubicCandidate
namespace CubicCandidate

theorem curve_irreducible (K : Type*) [Field K] : Irreducible (curve K) := by
  let y : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let z : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  let f : Polynomial (MvPolynomial (Fin 2) K) := Polynomial.X ^ 3 - Polynomial.C (y ^ 2 * z)
  have hz : Prime z := by
    have hy : Prime y := by
      let e := MvPolynomial.finSuccEquiv K 1
      apply (MulEquiv.prime_iff e.toRingEquiv).mp
      change Prime (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0))
      rw [MvPolynomial.finSuccEquiv_X_zero]
      exact Polynomial.prime_X
    let swap := MvPolynomial.renameEquiv K (Equiv.swap (1 : Fin 2) 0)
    apply (MulEquiv.prime_iff swap.toRingEquiv).mp
    change Prime (swap z)
    simpa only [swap, z, y, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
      Equiv.swap_apply_left] using hy
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {z}
  have hI : I.IsPrime := Ideal.isPrime_span_singleton_of_prime hz
  have hmonic : f.Monic := Polynomial.monic_X_pow_sub_C _ (by decide)
  have hdegree : f.natDegree = 3 := Polynomial.natDegree_X_pow_sub_C
  have hcoeffZero : f.coeff 0 = -(y ^ 2 * z) := by
    simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      if_neg (by decide : (0 : ℕ) ≠ 3), Polynomial.coeff_C_zero, zero_sub]
  have hdiv : ¬ z ^ 2 ∣ y ^ 2 * z := by
    rintro ⟨g, hg⟩
    have hcancel : y ^ 2 = z * g := by
      apply mul_left_cancel₀ hz.ne_zero
      calc
        z * y ^ 2 = y ^ 2 * z := mul_comm _ _
        _ = z ^ 2 * g := hg
        _ = z * (z * g) := by rw [pow_two, mul_assoc]
    let evaluation : MvPolynomial (Fin 2) K →+* K :=
      MvPolynomial.eval (fun i => if i = 0 then 1 else 0)
    have hbad : (1 : K) = 0 := by
      simpa only [map_pow, map_mul, evaluation, y, z, MvPolynomial.eval_X, ite_true,
        if_neg (by decide : (1 : Fin 2) ≠ 0), one_pow, zero_mul] using congrArg evaluation hcancel
    exact one_ne_zero hbad
  have hf : f.IsEisensteinAt I := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem hI.ne_top ?_ ?_
    · intro n hn
      rw [hdegree] at hn
      by_cases hzero : n = 0
      · subst n
        rw [hcoeffZero]
        exact I.neg_mem (Ideal.mem_span_singleton.mpr ⟨y ^ 2, mul_comm _ _⟩)
      · have hc : f.coeff n = 0 := by
          simp only [f, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
            if_neg (ne_of_lt hn), if_neg hzero, sub_zero]
        rw [hc]
        exact I.zero_mem
    · change f.coeff 0 ∉ (Ideal.span {z}) ^ 2
      rw [hcoeffZero, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
      exact hdiv
  have hirr : Irreducible f := hf.irreducible hI hmonic.isPrimitive (by rw [hdegree]; decide)
  let e := MvPolynomial.finSuccEquiv K 2
  apply (MulEquiv.irreducible_iff e.toRingEquiv).mp
  change Irreducible (e (curve K))
  have h₀ : e (MvPolynomial.X 0) = Polynomial.X := by
    exact MvPolynomial.finSuccEquiv_X_zero
  have h₁ : e (MvPolynomial.X 1) = Polynomial.C y := by
    change MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (0 : Fin 2).succ) = Polynomial.C y
    rw [MvPolynomial.finSuccEquiv_X_succ]
  have h₂ : e (MvPolynomial.X 2) = Polynomial.C z := by
    change MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (1 : Fin 2).succ) = Polynomial.C z
    rw [MvPolynomial.finSuccEquiv_X_succ]
  rw [curve, map_sub, map_pow, map_mul, map_pow, h₀, h₁, h₂, ← map_pow, ← map_mul]
  exact hirr

end CubicCandidate
namespace CubicCandidate

open Classical in
noncomputable def labelChord {K : Type*} [Field K] :
    Option (Option K) → Option (Option K) → Option (Option K)
  | some a, some b => if a = b then none else some (combine a b)
  | _, _ => none

@[simp] theorem labelChord_none_left {K : Type*} [Field K] (b : Option (Option K)) :
    labelChord none b = none := by
  cases b <;> rfl

@[simp] theorem labelChord_none_right {K : Type*} [Field K] (a : Option (Option K)) :
    labelChord a none = none := by
  cases a <;> rfl

noncomputable def evalLabels {K : Type*} [Field K] {r : ℕ} (labels : Fin r → Option K) :
    FreeMagma (Fin r) → Option (Option K)
  | .of i => some (labels i)
  | .mul u v => labelChord (evalLabels labels u) (evalLabels labels v)

private theorem combine_repeated_char_two {K : Type*} [Field K] [CharP K 2]
    (a b c : Option K) (h : combine a b ≠ combine a c) :
    combine (combine a b) (combine a c) = combine b c := by
  cases a with
  | none =>
      exact (h (by cases b <;> cases c <;> rfl)).elim
  | some x =>
      cases b with
      | none => cases c <;> rfl
      | some y =>
          cases c with
          | none => rfl
          | some z =>
              simp only [combine, Option.some.injEq]
              have two_zero : (2 : K) = 0 := CharP.cast_eq_zero K 2
              calc
                -(-x - y) - (-x - z) = (2 : K) * (x + y + z) + (-y - z) := by ring
                _ = -y - z := by rw [two_zero, zero_mul, zero_add]

theorem counterword_char_two {K : Type*} [Field K] [CharP K 2] (labels : Fin 3 → Option K) :
    evalLabels labels counterword = none := by
  classical
  simp only [counterword, atom, evalLabels]
  generalize labels 0 = a
  generalize labels 1 = b
  generalize labels 2 = c
  by_cases hab : a = b
  · simp [labelChord, hab]
  by_cases hac : a = c
  · simp [labelChord, hac]
  by_cases hbc : b = c
  · simp [labelChord, hbc]
  simp only [labelChord, if_neg hab, if_neg hac, if_neg hbc]
  by_cases hmiddle : combine a b = combine a c
  · simp [hmiddle]
  · simp [hmiddle, combine_repeated_char_two a b c hmiddle]

theorem counterword_complex : evalLabels (![some (1 : ℂ), some 2, some 3]) counterword ≠ none := by
  classical
  simp only [counterword, atom, evalLabels]
  change labelChord (labelChord
    (labelChord (some (some (1 : ℂ))) (some (some 2)))
    (labelChord (some (some 1)) (some (some 3))))
    (labelChord (some (some 2)) (some (some 3))) ≠ none
  norm_num [labelChord, combine]
  simp

end CubicCandidate

namespace CubicCandidate

open MvPolynomial
open OMA.S_mo_286813

def realizes {K : Type*} [Field K] (result : Option (Fin 3 → K)) :
    Option (Option K) → Prop
  | none => result = none
  | some a => ∃ c : K, c ≠ 0 ∧ result = some (c • point a)

theorem chord_realizes {K : Type*} [Field K] {a b : Option (Option K)}
    {x y : Option (Fin 3 → K)} (hx : realizes x a) (hy : realizes y b) :
    realizes (chord (curve K) x y) (labelChord a b) := by
  classical
  cases a with
  | none =>
    have e : x = none := hx
    subst x
    rw [labelChord_none_left]
    cases y <;> rfl
  | some a =>
    cases b with
    | none =>
      have e : y = none := hy
      subst y
      rw [labelChord_none_right]
      cases x <;> rfl
    | some b =>
      obtain ⟨s, hs, rfl⟩ := hx
      obtain ⟨t, ht, rfl⟩ := hy
      by_cases h : a = b
      · subst b
        simpa [labelChord, realizes] using chord_same_label a s t
      · simpa only [labelChord, if_neg h, realizes] using chord_distinct_label h hs ht

theorem evalWord_realizes {K : Type*} [Field K] {r : ℕ} {labels : Fin r → Option K}
    {pts : Fin r → Fin 3 → K}
    (h : ∀ i, ∃ c : K, c ≠ 0 ∧ pts i = c • point (labels i))
    (w : FreeMagma (Fin r)) :
    realizes (evalWord (curve K) pts w) (evalLabels labels w) := by
  induction w using FreeMagma.rec with
  | of i =>
    obtain ⟨c, hc, he⟩ := h i
    exact ⟨c, hc, congrArg some he⟩
  | mul u v hu hv => exact chord_realizes hu hv

theorem counterword_defined_over_complex :
    ∃ p : Fin 3 → Fin 3 → ℂ, (∀ i, p i ≠ 0 ∧ eval (p i) (curve ℂ) = 0) ∧
      evalWord (curve ℂ) p counterword ≠ none := by
  let labels : Fin 3 → Option ℂ := ![some 1, some 2, some 3]
  let p : Fin 3 → Fin 3 → ℂ := fun i => point (labels i)
  have hr : realizes (evalWord (curve ℂ) p counterword) (evalLabels labels counterword) :=
    evalWord_realizes (fun i => ⟨1, one_ne_zero, by simp [p]⟩) counterword
  refine ⟨p, fun i => ⟨point_ne_zero _, point_on_curve _⟩, ?_⟩
  intro hnone
  rcases he : evalLabels labels counterword with _ | a
  · exact counterword_complex he
  · rw [he] at hr
    obtain ⟨_, _, hc⟩ := hr
    simp [hnone] at hc

theorem counterword_undefined_in_char_two {K : Type*} [Field K] [CharP K 2]
    (pts : Fin 3 → Fin 3 → K) (hp : ∀ i, pts i ≠ 0 ∧ eval (pts i) (curve K) = 0) :
    evalWord (curve K) pts counterword = none := by
  have hdata (i : Fin 3) := point_representation (hp i).1 (hp i).2
  choose labels c hc hpt using hdata
  have hr := evalWord_realizes (fun i => ⟨c i, hc i, hpt i⟩) counterword
  rw [counterword_char_two labels] at hr
  exact hr

end CubicCandidate

open MvPolynomial OMA.S_mo_286813 CubicCandidate

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286813.main) := by
  intro h
  obtain ⟨p, hp, hdefined⟩ := counterword_defined_over_complex
  have hex : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (n : ℕ)
      (G : MvPolynomial (Fin n) L) (pts : Fin 3 → Fin n → L),
      G ≠ 0 ∧ G.IsHomogeneous 3 ∧
      (∀ i, pts i ≠ 0 ∧ eval (pts i) G = 0) ∧ evalWord G pts counterword ≠ none :=
    ⟨ℂ, inferInstance, inferInstance, 3, curve ℂ, p,
      curve_nonzero ℂ, curve_homogeneous ℂ, hp, hdefined⟩
  let K := AlgebraicClosure (ZMod 2)
  obtain ⟨q, hq, hqdef⟩ := h 3 counterword hex K 3 (curve K)
    (curve_homogeneous K) (curve_irreducible K)
  exact hqdef (counterword_undefined_in_char_two q hq)
