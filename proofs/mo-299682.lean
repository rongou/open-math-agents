import OMAStatements.S_mo_299682

open OMA.S_mo_299682
open Polynomial
open scoped LaurentPolynomial

namespace OMA.HyperellipticEndomorphisms

noncomputable section

private theorem coeff_nat (p : P) (n : ℕ) :
    p.toLaurent.coeff (n : ℤ) = p.coeff n := by
  exact Finsupp.mapDomain_apply Nat.castEmbedding.injective p.toFinsupp.coeff n

private theorem coeff_negative (p : P) (n : ℤ) (hn : n < 0) :
    p.toLaurent.coeff n = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨m, hm⟩
  change (m : ℤ) = n at hm
  omega

private theorem coeff_shift (p : L) (m n : ℤ) :
    (LaurentPolynomial.T m * p).coeff n = p.coeff (n - m) := by
  change (AddMonoidAlgebra.single m 1 * p).coeff n = _
  rw [AddMonoidAlgebra.coeff_single_mul_apply, one_mul]
  congr 1
  omega

private theorem left_right_constant {p : A} {q : B} (e : leftChart p = rightChart q) :
    p = ⟨Polynomial.C (p.re.coeff 0), 0⟩ := by
  have er : p.re.toLaurent = LaurentPolynomial.invert q.re.toLaurent :=
    congrArg QuadraticAlgebra.re e
  have ei : p.im.toLaurent = LaurentPolynomial.T (-3) *
      LaurentPolynomial.invert q.im.toLaurent := by
    simpa [leftChart, rightChart, chartMap, reverseChart] using congrArg QuadraticAlgebra.im e
  apply QuadraticAlgebra.ext
  · ext n
    cases n with
    | zero => simp
    | succ n =>
      have h := congrArg (fun l : L => l.coeff ((n + 1 : ℕ) : ℤ)) er
      rw [coeff_nat, LaurentPolynomial.invert_apply, coeff_negative _ _ (by omega)] at h
      simpa using h
  · ext n
    have h := congrArg (fun l : L => l.coeff (n : ℤ)) ei
    rw [coeff_nat, coeff_shift, LaurentPolynomial.invert_apply,
      coeff_negative _ _ (by omega)] at h
    simpa using h

private theorem right_injective : Function.Injective rightChart := by
  intro p q e
  apply QuadraticAlgebra.ext
  · exact Polynomial.toLaurent_injective (LaurentPolynomial.invert.injective
      (congrArg QuadraticAlgebra.re e))
  · have he : LaurentPolynomial.T (-3) * LaurentPolynomial.invert p.im.toLaurent =
        LaurentPolynomial.T (-3) * LaurentPolynomial.invert q.im.toLaurent :=
      congrArg QuadraticAlgebra.im e
    apply Polynomial.toLaurent_injective
    apply LaurentPolynomial.invert.injective
    have hh := congrArg (fun r : L => LaurentPolynomial.T 3 * r) he
    rw [← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add] at hh
    simpa [LaurentPolynomial.T_zero] using hh

private theorem clear_denominators (p q : L) :
    ∃ (n : ℕ) (a b : P), a.toLaurent = p * LaurentPolynomial.T n ∧
      b.toLaurent = q * LaurentPolynomial.T n := by
  obtain ⟨n, a, ha⟩ := LaurentPolynomial.exists_T_pow p
  obtain ⟨m, b, hb⟩ := LaurentPolynomial.exists_T_pow q
  refine ⟨n + m, a * X ^ m, b * X ^ n, ?_, ?_⟩
  · rw [map_mul, ha, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
    norm_cast
  · rw [map_mul, hb, Polynomial.toLaurent_X_pow, LaurentPolynomial.mul_T_assoc]
    rw [Nat.add_comm n m, Nat.cast_add]

private theorem overlap_left : principalOverlap leftChart (⟨X, 0⟩ : A) := by
  letI : Algebra A Cₒ := leftChart.toRingHom.toAlgebra
  change IsLocalization.Away (⟨X, 0⟩ : A) Cₒ
  have hbase : leftChart (⟨X, 0⟩ : A) = transition 1 := by
    apply QuadraticAlgebra.ext <;> simp [leftChart, chartMap, transition]
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · change IsUnit (leftChart (⟨X, 0⟩ : A))
    rw [hbase]
    exact (LaurentPolynomial.isUnit_T 1).map (algebraMap L Cₒ)
  · intro s
    obtain ⟨n, a, b, ha, hb⟩ := clear_denominators s.re s.im
    refine ⟨n, ⟨a, b⟩, ?_⟩
    change s * leftChart (⟨X, 0⟩ : A) ^ n = leftChart ⟨a, b⟩
    rw [hbase]
    have hp : transition 1 ^ n = transition n := by
      rw [transition, ← QuadraticAlgebra.C_pow, LaurentPolynomial.T_pow]
      simp [transition]
    rw [hp]
    apply QuadraticAlgebra.ext
    · simpa [transition, leftChart, chartMap, QuadraticAlgebra.re_mul] using ha.symm
    · simpa [transition, leftChart, chartMap, QuadraticAlgebra.im_mul] using hb.symm
  · intro a b hab
    have he : leftChart a = leftChart b := hab
    have hr : a.re.toLaurent = b.re.toLaurent := congrArg QuadraticAlgebra.re he
    have hi : a.im.toLaurent = b.im.toLaurent := by
      simpa [leftChart, chartMap] using congrArg QuadraticAlgebra.im he
    refine ⟨0, ?_⟩
    simpa using QuadraticAlgebra.ext (Polynomial.toLaurent_injective hr)
      (Polynomial.toLaurent_injective hi)

private theorem overlap_right : principalOverlap rightChart (⟨X, 0⟩ : B) := by
  letI : Algebra B Cₒ := rightChart.toRingHom.toAlgebra
  change IsLocalization.Away (⟨X, 0⟩ : B) Cₒ
  have hbase : rightChart (⟨X, 0⟩ : B) = transition (-1) := by
    apply QuadraticAlgebra.ext <;> simp [rightChart, chartMap, transition, reverseChart]
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · change IsUnit (rightChart (⟨X, 0⟩ : B))
    rw [hbase]
    exact (LaurentPolynomial.isUnit_T (-1)).map (algebraMap L Cₒ)
  · intro s
    obtain ⟨n, a, b, ha, hb⟩ := clear_denominators (LaurentPolynomial.invert s.re)
      (LaurentPolynomial.invert (LaurentPolynomial.T 3 * s.im))
    have double (p : L) : LaurentPolynomial.invert (LaurentPolynomial.invert p) = p :=
      LaurentPolynomial.involutive_invert p
    have ha' : reverseChart a = s.re * LaurentPolynomial.T (-(n : ℤ)) := by
      change LaurentPolynomial.invert a.toLaurent = _
      rw [ha, map_mul, double, LaurentPolynomial.invert_T]
    have hb' : reverseChart b = LaurentPolynomial.T 3 * s.im *
        LaurentPolynomial.T (-(n : ℤ)) := by
      change LaurentPolynomial.invert b.toLaurent = _
      rw [hb, map_mul, double, LaurentPolynomial.invert_T]
    refine ⟨n, ⟨a, b⟩, ?_⟩
    change s * rightChart (⟨X, 0⟩ : B) ^ n = rightChart ⟨a, b⟩
    rw [hbase]
    have hp : transition (-1) ^ n = transition (-(n : ℤ)) := by
      rw [transition, ← QuadraticAlgebra.C_pow, LaurentPolynomial.T_pow]
      simp [transition]
    rw [hp]
    apply QuadraticAlgebra.ext
    · simpa [transition, rightChart, chartMap, QuadraticAlgebra.re_mul] using ha'.symm
    · simp only [transition, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_C,
        QuadraticAlgebra.im_C, mul_zero, zero_add, add_zero]
      change s.im * LaurentPolynomial.T (-(n : ℤ)) = LaurentPolynomial.T (-3) * reverseChart b
      rw [hb', ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add]
      simp [LaurentPolynomial.T_zero]
  · intro a b hab
    exact ⟨0, by simpa using right_injective hab⟩

private def embed (r : P →ₐ[ℂ] L) : P →+* Cₒ :=
  (algebraMap L Cₒ).comp r.toRingHom

private theorem chart_coordinates (r : P →ₐ[ℂ] L) (n : ℤ) (p q : P) :
    chartLineMap r n (p, q) = embed r p + embed r q * (transition n * odd) := by
  apply QuadraticAlgebra.ext <;>
    simp [chartLineMap, embed, transition, odd, QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul] <;> ring

private theorem transition_add (a b : ℤ) : transition a * transition b = transition (a+b) := by
  rw [transition, transition, transition, ← QuadraticAlgebra.C_mul, ← LaurentPolynomial.T_add]

private theorem trans_zero : transition 0 = 1 := by
  simp [transition, LaurentPolynomial.T_zero, QuadraticAlgebra.C_one]

private theorem local_data (r : P →ₐ[ℂ] L) (n : ℤ) (m : P) (x y u : Cₒ)
    (hx : x = embed r X) (hy : y = transition n * odd)
    (hu : u = transition (n - (if n = 0 then 1 else -1)) * odd)
    (hxu : x * u = y) (hyu : y * u = embed r m) :
    let S := (chartLineMap r n).range
    let T := (chartLineMap r (n - (if n = 0 then 1 else -1))).range
    S ≤ T ∧
    (∀ a ∈ S, ∀ b ∈ T, a * b ∈ T) ∧
    (∀ b, b ∈ T ↔ ∃ a c, a ∈ S ∧ c ∈ S ∧ b = a + c * u) := by
  let k : ℤ := n - (if n = 0 then 1 else -1)
  have Y (p q : P) : chartLineMap r n (p,q) = embed r p + embed r q * y := by
    rw [hy, chart_coordinates]
  have U (p q : P) : chartLineMap r k (p,q) = embed r p + embed r q * u := by
    rw [hu, chart_coordinates]
  have inc : (chartLineMap r n).range ≤ (chartLineMap r k).range := by
    rintro a ⟨⟨p,q⟩,rfl⟩
    refine ⟨(p,q*X), ?_⟩
    rw [Y, U, map_mul, ← hx, mul_assoc, hxu]
  have mul_closed : ∀ a ∈ (chartLineMap r n).range,
      ∀ b ∈ (chartLineMap r k).range, a*b ∈ (chartLineMap r k).range := by
    rintro a ⟨⟨p,q⟩,rfl⟩ b ⟨⟨c,d⟩,rfl⟩
    refine ⟨(p*c + q*d*m, p*d + q*c*X), ?_⟩
    rw [U, Y, U]
    simp only [map_add, map_mul, ← hx]
    calc
      _ = embed r p * embed r c + embed r q * embed r d * (y * u) +
          (embed r p * embed r d + embed r q * embed r c * x) * u := by rw [hyu]
      _ = _ := by rw [add_mul, mul_assoc (embed r q * embed r c) x u, hxu]; ring
  refine ⟨inc, mul_closed, fun b => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨p,q⟩,rfl⟩
    exact ⟨embed r p, embed r q, ⟨(p,0), by simp [Y]⟩,
      ⟨(q,0),by simp [Y]⟩, U p q⟩
  · rintro ⟨a,c,ha,hc,rfl⟩
    exact Submodule.add_mem _ (inc ha) (mul_closed c hc u ⟨(0,1),by simp [U]⟩)

private theorem coord_injective (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (n : ℤ) :
    Function.Injective (chartLineMap r n) := by
  rintro ⟨p,q⟩ ⟨a,b⟩ he
  apply Prod.ext
  · exact hr (congrArg QuadraticAlgebra.re he)
  · apply hr
    have h := congrArg QuadraticAlgebra.im he
    change LaurentPolynomial.T n * r q = LaurentPolynomial.T n * r b at h
    have h' := congrArg (LaurentPolynomial.T (-n) * ·) h
    rw [← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add, neg_add_cancel,
      LaurentPolynomial.T_zero, one_mul, one_mul] at h'
    exact h'

private def modLinear (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (k : ℤ) :
    (P × P) ≃ₗ[ℂ] (chartLineMap r k).range :=
  LinearEquiv.ofInjective _ (coord_injective r hr k)

private def residueCoord (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (k : ℤ) :
    (chartLineMap r k).range →ₗ[ℂ] ℂ :=
  (Polynomial.lcoeff ℂ 0).comp ((LinearMap.snd ℂ P P).comp
    (modLinear r hr k).symm.toLinearMap)

private theorem residue_value (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (k : ℤ) (p q : P) :
    residueCoord r hr k (modLinear r hr k (p,q)) = q.coeff 0 := by
  change ((modLinear r hr k).symm (modLinear r hr k (p,q))).2.coeff 0 = _
  rw [LinearEquiv.symm_apply_apply]

private def branch_data (r : P →ₐ[ℂ] L) (hr : Function.Injective r)
    (n k : ℤ) (m : P) (x y : Cₒ) (hm : m.coeff 0 ≠ 0)
    (inc : ∀ p q, chartLineMap r n (p,q) = chartLineMap r k (p,X*q))
    (hx : ∀ p q, x * chartLineMap r k (p,q) = chartLineMap r k (X*p,X*q))
    (hy : ∀ p q, y * chartLineMap r k (p,q) = chartLineMap r k (m*q,X*p)) :
    BranchQuotient (chartLineMap r n).range (chartLineMap r k).range x y := by
  let e := modLinear r hr k
  have ec (p q : P) : (e (p,q) : Cₒ) = chartLineMap r k (p,q) := rfl
  have sum (p q a b : P) :
      chartLineMap r k (p,q) + chartLineMap r k (a,b) =
        chartLineMap r k (p+a,q+b) := by rw [← map_add]; rfl
  refine ⟨residueCoord r hr k, ?_, ?_, ?_, residueCoord r hr k, ?_, rfl, ?_⟩
  · intro c
    exact ⟨e (0,Polynomial.C c), by simp [e, residue_value]⟩
  · intro v
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    rw [residue_value, ec]
    constructor
    · intro hq
      obtain ⟨a,ha⟩ := Polynomial.X_dvd_iff.mpr hq
      exact ⟨(p,a), by rw [inc, ← ha]⟩
    · rintro ⟨⟨a,b⟩,hh⟩
      rw [inc] at hh
      have hn := congrArg Prod.snd (coord_injective r hr k hh)
      change X*b = q at hn
      rw [← hn]
      simp
  · intro v a ha hmem
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    rcases ha with rfl | rfl
    · have eq : (⟨_,hmem⟩ : (chartLineMap r k).range) = e (X*p,X*q) :=
        Subtype.ext (hx p q)
      rw [eq, residue_value]
      simp
    · have eq : (⟨_,hmem⟩ : (chartLineMap r k).range) = e (m*q,X*p) :=
        Subtype.ext (hy p q)
      rw [eq, residue_value]
      simp
  · intro v
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    rw [residue_value, ec]
    constructor
    · intro hq
      obtain ⟨b,hb⟩ := Polynomial.X_dvd_iff.mpr hq
      let c := Polynomial.C (p.coeff 0 / m.coeff 0)
      have hc : (p - m*c).coeff 0 = 0 := by
        simp [c, Polynomial.coeff_mul]
        field_simp <;> ring
      obtain ⟨a,ha⟩ := Polynomial.X_dvd_iff.mpr hc
      refine ⟨_,_,(e (a,b)).property,(e (0,c)).property,?_⟩
      rw [ec, ec, hx, hy, sum, mul_zero, add_zero, ← hb]
      congr 1
      apply Prod.ext
      · change p = X * a + m * c
        linear_combination ha
      · rfl
    · rintro ⟨a,b,ha,hb,he⟩
      obtain ⟨⟨p₁,q₁⟩,rfl⟩ := ha
      obtain ⟨⟨p₂,q₂⟩,rfl⟩ := hb
      rw [hx, hy, sum] at he
      have hn := congrArg Prod.snd (coord_injective r hr k he)
      change q = X*q₁ + X*p₂ at hn
      rw [hn]
      simp
  · intro v hp
    obtain ⟨⟨p,q⟩,rfl⟩ := e.surjective v
    have he : (⟨deck (e (p,q)),hp⟩ : (chartLineMap r k).range) = e (p,-q) := by
      apply Subtype.ext
      change deck (chartLineMap r k (p,q)) = chartLineMap r k (p,-q)
      apply QuadraticAlgebra.ext <;> simp [deck, chartLineMap]
    rw [he, residue_value, residue_value]
    simp

private theorem embed_left_X : embed Polynomial.toLaurentAlg X = transition 1 := by
  simp [embed, transition]

private theorem embed_right_X : embed reverseChart X = transition (-1) := by
  simp [embed, reverseChart, transition]

private theorem odd_sq : odd * odd = QuadraticAlgebra.C h := by
  apply QuadraticAlgebra.ext <;> simp [odd, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]

private theorem left_xy : transition 1 * (transition (-1) * odd) = odd := by
  rw [← mul_assoc, transition_add, show (1 : ℤ) + -1 = 0 by decide, trans_zero, one_mul]

private theorem right_xy : transition (-1) * (transition (-2) * odd) = transition (-3) * odd := by
  rw [← mul_assoc, transition_add]
  rfl

private theorem left_yu : odd * (transition (-1) * odd) =
    embed Polynomial.toLaurentAlg (X ^ 4 - 1) := by
  rw [mul_left_comm, odd_sq]
  change QuadraticAlgebra.C (LaurentPolynomial.T (-1)) * QuadraticAlgebra.C h = _
  rw [← QuadraticAlgebra.C_mul]
  congr 1
  rw [h, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
  norm_num [LaurentPolynomial.T_zero]

private theorem right_yu : (transition (-3) * odd) * (transition (-2) * odd) =
    embed reverseChart (1 - X ^ 4) := by
  calc
    _ = (transition (-3) * transition (-2)) * (odd * odd) := by ring
    _ = _ := by
      rw [transition_add, odd_sq]
      change QuadraticAlgebra.C (LaurentPolynomial.T (-5)) * QuadraticAlgebra.C h =
        QuadraticAlgebra.C (reverseChart (1-X^4))
      rw [← QuadraticAlgebra.C_mul]
      congr 1
      rw [h, mul_sub, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      norm_num [reverseChart, LaurentPolynomial.T_zero]

private theorem left_m : embed Polynomial.toLaurentAlg (X ^ 4 - 1) =
    QuadraticAlgebra.C (LaurentPolynomial.T 4 - 1) := by
  simp [embed]

private theorem right_m : embed reverseChart (1 - X ^ 4) =
    QuadraticAlgebra.C (1 - LaurentPolynomial.T (-4)) := by
  simp [embed, reverseChart, LaurentPolynomial.T_pow]

private theorem stable_line (r : P →ₐ[ℂ] L) (n : ℤ) (p : Cₒ)
    (hp : p ∈ (chartLineMap r n).range) : deck p ∈ (chartLineMap r n).range := by
  obtain ⟨⟨a,b⟩,rfl⟩ := hp
  refine ⟨(a,-b), ?_⟩
  apply QuadraticAlgebra.ext <;> simp [chartLineMap, deck]

private def build_modification (r : P →ₐ[ℂ] L) (hr : Function.Injective r) (n : ℤ)
    (m : P) (x y u : Cₒ) (hx : x = embed r X)
    (hy : y = transition n * odd)
    (hu : u = transition (n - (if n = 0 then 1 else -1)) * odd)
    (hxu : x*u = y) (hyu : y*u = embed r m) (hm : m.coeff 0 ≠ 0)
    (bez : ∃ a b : P, a * X + b * m = 1) :
    let S := (chartLineMap r n).range
    let T := (chartLineMap r (n - (if n = 0 then 1 else -1))).range
    PProd (S ≤ T ∧ lineChart S T x y (embed r m) u) (BranchQuotient S T x y) := by
  let k : ℤ := n - (if n = 0 then 1 else -1)
  obtain ⟨hi,hc,hs⟩ := local_data r n m x y u hx hy hu hxu hyu
  have Z (p q : P) : chartLineMap r k (p,q) = embed r p + embed r q * u := by
    rw [hu, chart_coordinates]
  have Y (p q : P) : chartLineMap r n (p,q) = embed r p + embed r q * y := by
    rw [hy, chart_coordinates]
  have incl (p q : P) : chartLineMap r n (p,q) = chartLineMap r k (p,X*q) := by
    rw [Y, Z, map_mul, ← hx, mul_comm x, mul_assoc, hxu]
  have timesX (p q : P) : x * chartLineMap r k (p,q) = chartLineMap r k (X*p,X*q) := by
    simp only [Z, map_mul, ← hx]
    ring
  have timesY (p q : P) : y * chartLineMap r k (p,q) = chartLineMap r k (m*q,X*p) := by
    simp only [Z, map_mul, ← hx]
    calc
      _ = y * embed r p + embed r q * (y*u) := by ring
      _ = embed r m * embed r q + embed r p * (x*u) := by rw [hyu,hxu]; ring
      _ = _ := by ring
  refine ⟨⟨hi,hc,hs,hxu,hyu,?_⟩, branch_data r hr n k m x y hm incl timesX timesY⟩
  obtain ⟨a,b,h⟩ := bez
  refine ⟨embed r a,embed r b,⟨(a,0),by simp [Y]⟩,⟨(b,0),by simp [Y]⟩,?_⟩
  rw [hx, ← map_mul, ← map_mul, ← map_add, h, map_one]

private theorem poly_left_inj : Function.Injective (Polynomial.toLaurentAlg (R := ℂ)) :=
  Polynomial.toLaurent_injective

private theorem poly_right_inj : Function.Injective reverseChart :=
  LaurentPolynomial.invert.injective.comp Polynomial.toLaurent_injective

private def modF : Modification lineF true := by
  have hd := build_modification Polynomial.toLaurentAlg poly_left_inj 0 (X^4-1)
    (transition 1) odd (transition (-1) * odd) embed_left_X.symm
    (by rw [trans_zero, one_mul]) rfl left_xy left_yu (by simp)
    ⟨X^3,-1,by ring⟩
  exact ⟨⟨stable_line _ _, stable_line _ _⟩, hd.1.1, le_rfl, rfl,
    left_m ▸ hd.1.2, hd.2⟩

private def modG : Modification lineG false := by
  have hd := build_modification reverseChart poly_right_inj (-3) (1-X^4)
    (transition (-1)) (transition (-3) * odd) (transition (-2) * odd)
    embed_right_X.symm rfl rfl right_xy right_yu (by simp) ⟨X^3,1,by ring⟩
  exact ⟨⟨stable_line _ _, stable_line _ _⟩, le_rfl, hd.1.1, rfl,
    right_m ▸ hd.1.2, hd.2⟩

private theorem scale_ranges (r : P →ₐ[ℂ] L) (a b : ℤ) (u : L) :
    LaurentPolynomial.T a * u ∈
      ((LinearMap.mulLeft ℂ (LaurentPolynomial.T (a+b))).comp r.toLinearMap).range ↔
    u ∈ ((LinearMap.mulLeft ℂ (LaurentPolynomial.T b)).comp r.toLinearMap).range := by
  constructor
  · rintro ⟨p,hp⟩
    refine ⟨p, ?_⟩
    change LaurentPolynomial.T (a+b) * r p = LaurentPolynomial.T a * u at hp
    rw [LaurentPolynomial.T_add, mul_assoc] at hp
    exact mul_left_cancel₀ (LaurentPolynomial.isUnit_T a).ne_zero hp
  · rintro ⟨p,hp⟩
    refine ⟨p,?_⟩
    change LaurentPolynomial.T b * r p = u at hp
    change LaurentPolynomial.T (a+b) * r p = LaurentPolynomial.T a * u
    rw [LaurentPolynomial.T_add, mul_assoc, hp]

private def parScale (i j : Index) : Lˣ :=
  if i = 1 ∧ j = 0 then (LaurentPolynomial.isUnit_T (-1)).unit else 1

private def parIso : ChartIso downParF downParG := by
  let e : EndMatrix L ≃ₗ[L] EndMatrix L :=
    { toFun := fun M i j => (parScale i j : L) * M i j
      invFun := fun M i j => (↑((parScale i j)⁻¹) : L) * M i j
      left_inv := by intro M; funext i j; simp [← mul_assoc]
      right_inv := by intro M; funext i j; simp [← mul_assoc]
      map_add' := by intro a b; funext i j; simp [mul_add]
      map_smul' := by intro c a; funext i j; simp; ring }
  refine ⟨e, ?_, ?_⟩
  · intro v
    simp only [downParF,downParG,downLattice,Submodule.mem_iInf,Submodule.mem_comap]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases hij : i = 1 ∧ j = 0
    · simpa [e,parScale,hij,leftBase] using scale_ranges Polynomial.toLaurentAlg (-1) 1 (v i j)
    · simp [e,parScale,hij]
  · intro v
    simp only [downParF,downParG,downLattice,Submodule.mem_iInf,Submodule.mem_comap]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro j
    by_cases hij : i = 1 ∧ j = 0
    · simpa [e,parScale,hij,rightBase] using scale_ranges reverseChart (-1) 0 (v i j)
    · simp [e,parScale,hij]

private def transport {S : Charted Cₒ Cₒ}
    {U V : Charted Cₒ (EndMatrix Cₒ)} (e : ChartIso U V) :
    testSections S U ≃ₗ[ℂ] testSections S V := by
  let ee := e.overlap.restrictScalars ℂ
  refine
    { toFun := fun M => ⟨ee M, ?_⟩
      invFun := fun M => ⟨ee.symm M, ?_⟩
      left_inv := fun M => Subtype.ext (ee.symm_apply_apply M)
      right_inv := fun M => Subtype.ext (ee.apply_symm_apply M)
      map_add' := fun a b => Subtype.ext (ee.map_add a b)
      map_smul' := fun a b => Subtype.ext (ee.map_smul a b) }
  · refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · change q • e.overlap (M : EndMatrix Cₒ) ∈ V.left
      rw [← map_smul, e.left_iff]
      exact M.property.1 q hq
    · change q • e.overlap (M : EndMatrix Cₒ) ∈ V.right
      rw [← map_smul, e.right_iff]
      exact M.property.2 q hq
  · refine ⟨fun q hq => ?_, fun q hq => ?_⟩
    · change q • e.overlap.symm (M : EndMatrix Cₒ) ∈ U.left
      rw [← e.left_iff, map_smul, LinearEquiv.apply_symm_apply]
      exact M.property.1 q hq
    · change q • e.overlap.symm (M : EndMatrix Cₒ) ∈ U.right
      rw [← e.right_iff, map_smul, LinearEquiv.apply_symm_apply]
      exact M.property.2 q hq

private theorem left_O_chart (p q : P) :
    chartLineMap Polynomial.toLaurentAlg 0 (p,q) = leftChart ⟨p,q⟩ := by
  apply QuadraticAlgebra.ext <;> simp [chartLineMap, leftChart, chartMap, LaurentPolynomial.T_zero]

private theorem right_O_chart (p q : P) :
    chartLineMap reverseChart (-3) (p,q) = rightChart ⟨p,q⟩ := rfl

private theorem right_O_mul {a b : Cₒ} (ha : a ∈ lineO.right) (hb : b ∈ lineO.right) :
    a*b ∈ lineO.right := by
  obtain ⟨⟨p,q⟩,rfl⟩ := ha
  obtain ⟨⟨c,d⟩,rfl⟩ := hb
  rw [right_O_chart, right_O_chart, ← map_mul]
  generalize ((⟨p,q⟩ : B) * ⟨c,d⟩) = v
  exact ⟨(v.re,v.im), by cases v; rfl⟩

private theorem line_one (r : P →ₐ[ℂ] L) (n : ℤ) : (1 : Cₒ) ∈ (chartLineMap r n).range := by
  refine ⟨(1,0), ?_⟩
  apply QuadraticAlgebra.ext <;> simp [chartLineMap, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]

private def elementary : EndMatrix Cₒ := fun i j => if i=0 ∧ j=1 then 1 else 0

private theorem elem_action (q : Cₒ) (v : Index → Cₒ) :
    matAction (q • elementary) v 0 = q * v 1 ∧ matAction (q • elementary) v 1 = 0 := by
  simp [matAction, elementary]

private def nonzeroSec : testSections lineF (endUpper (upper lineF)) := by
  refine ⟨elementary, ?_⟩
  constructor
  · intro q hq v hv
    change v 0 ∈ lineF.left ∧ v 1 ∈ lineO.left at hv
    change matAction (q • elementary) v 0 ∈ lineF.left ∧
      matAction (q • elementary) v 1 ∈ lineO.left
    rw [(elem_action q v).1, (elem_action q v).2, mul_comm]
    exact ⟨modF.local_basis.1 _ hv.2 _ hq, Submodule.zero_mem _⟩
  · intro q hq v hv
    change v 0 ∈ lineO.right ∧ v 1 ∈ lineO.right at hv
    change matAction (q • elementary) v 0 ∈ lineO.right ∧
      matAction (q • elementary) v 1 ∈ lineO.right
    rw [(elem_action q v).1, (elem_action q v).2]
    exact ⟨right_O_mul hq hv.2, Submodule.zero_mem _⟩

private theorem compatible_constant (k : ℤ) (hk : k < 0) (v : Cₒ)
    (hv : v ∈ leftLine 0) (hw : v ∈ rightLine k) :
    ∃ c : ℂ, v = algebraMap ℂ Cₒ c := by
  obtain ⟨⟨p,q⟩,rfl⟩ := hv
  obtain ⟨⟨a,b⟩,he⟩ := hw
  have er : LaurentPolynomial.invert a.toLaurent = p.toLaurent :=
    congrArg QuadraticAlgebra.re he
  have ei : LaurentPolynomial.T k * LaurentPolynomial.invert b.toLaurent = q.toLaurent := by
    have hh := congrArg QuadraticAlgebra.im he
    change LaurentPolynomial.T k * LaurentPolynomial.invert b.toLaurent =
      LaurentPolynomial.T 0 * q.toLaurent at hh
    rw [LaurentPolynomial.T_zero, one_mul] at hh
    exact hh
  have hp : p = Polynomial.C (p.coeff 0) := by
    ext n
    cases n with
    | zero => simp
    | succ n =>
      have h := congrArg (fun l : L => l.coeff ((n + 1 : ℕ) : ℤ)) er
      rw [coeff_nat, LaurentPolynomial.invert_apply, coeff_negative _ _ (by omega)] at h
      simpa using h.symm
  have hq : q = 0 := by
    ext n
    have h := congrArg (fun l : L => l.coeff (n : ℤ)) ei
    rw [coeff_nat, coeff_shift, LaurentPolynomial.invert_apply,
      coeff_negative _ _ (by omega)] at h
    simpa using h.symm
  refine ⟨p.coeff 0, ?_⟩
  nth_rw 1 [hp]
  rw [hq]
  apply QuadraticAlgebra.ext
  · exact Polynomial.toLaurentAlg.commutes _
  · change (chartLineMap Polynomial.toLaurentAlg 0 (Polynomial.C (p.coeff 0),0)).im = 0
    simp [chartLineMap]

private theorem left_test (c : ℂ)
    (hc : (transition (-1) * odd) * algebraMap ℂ Cₒ c ∈ leftLine 0) : c = 0 := by
  obtain ⟨⟨p,q⟩,hh⟩ := hc
  have he : q.toLaurent = LaurentPolynomial.T (-1) * algebraMap ℂ L c := by
    have hsc : algebraMap ℂ Cₒ c = (⟨algebraMap ℂ L c,0⟩ : Cₒ) := rfl
    rw [hsc] at hh
    have he := congrArg QuadraticAlgebra.im hh
    change LaurentPolynomial.T 0 * q.toLaurent =
      ((⟨LaurentPolynomial.T (-1),0⟩ : Cₒ) * ⟨0,1⟩ * ⟨algebraMap ℂ L c,0⟩).im at he
    simpa only [LaurentPolynomial.T_zero, one_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_mul, mul_zero, zero_mul, zero_add, add_zero, mul_one] using he
  have hh := congrArg (fun l : L => l.coeff (-1)) he
  rw [coeff_negative _ _ (by decide), coeff_shift] at hh
  simpa using hh.symm

private theorem zeroSec (M : testSections lineF (endUpper (upper lineG))) : M = 0 := by
  let unitVec (j : Index) : Index → Cₒ := fun a => if a = j then 1 else 0
  have unit_in (j : Index) :
      unitVec j ∈ (upper lineG).left ∧ unitVec j ∈ (upper lineG).right := by
    change (unitVec j 0 ∈ leftLine 0 ∧ unitVec j 1 ∈ leftLine 0) ∧
      (unitVec j 0 ∈ rightLine (-2) ∧ unitVec j 1 ∈ rightLine (-3))
    fin_cases j
    · exact ⟨⟨line_one _ _, Submodule.zero_mem _⟩, ⟨line_one _ _, Submodule.zero_mem _⟩⟩
    · exact ⟨⟨Submodule.zero_mem _, line_one _ _⟩, ⟨Submodule.zero_mem _, line_one _ _⟩⟩
  have eval (q : Cₒ) (i j : Index) :
      matAction (q • (M : EndMatrix Cₒ)) (unitVec j) i = q * (M : EndMatrix Cₒ) i j := by
    fin_cases j <;> simp [matAction, unitVec, Algebra.smul_def]
  have preserve_left (q : Cₒ) (hq : q ∈ lineF.left) (i j : Index) :
      q * (M : EndMatrix Cₒ) i j ∈ leftLine 0 := by
    have hm := M.property.1 q hq (unitVec j) (unit_in j).1
    change (matAction (q • (M : EndMatrix Cₒ)) (unitVec j) 0 ∈ leftLine 0 ∧
      matAction (q • (M : EndMatrix Cₒ)) (unitVec j) 1 ∈ leftLine 0) at hm
    fin_cases i
    · change q * (M : EndMatrix Cₒ) 0 j ∈ leftLine 0
      rw [← eval q 0 j]
      exact hm.1
    · change q * (M : EndMatrix Cₒ) 1 j ∈ leftLine 0
      rw [← eval q 1 j]
      exact hm.2
  have hleft (i j : Index) : (M : EndMatrix Cₒ) i j ∈ leftLine 0 := by
    simpa using preserve_left 1 (line_one _ _) i j
  have hright (j : Index) :
      (M : EndMatrix Cₒ) 0 j ∈ rightLine (-2) ∧
      (M : EndMatrix Cₒ) 1 j ∈ rightLine (-3) := by
    have hm := M.property.2 1 (line_one _ _) (unitVec j) (unit_in j).2
    change (matAction ((1 : Cₒ) • (M : EndMatrix Cₒ)) (unitVec j) 0 ∈ rightLine (-2) ∧
      matAction ((1 : Cₒ) • (M : EndMatrix Cₒ)) (unitVec j) 1 ∈ rightLine (-3)) at hm
    rw [eval, eval, one_mul, one_mul] at hm
    exact hm
  have htest : transition (-1) * odd ∈ lineF.left := by
    refine ⟨(0,1), ?_⟩
    rw [chart_coordinates, map_zero, map_one, zero_add, one_mul]
  apply Subtype.ext
  funext i j
  change (M : EndMatrix Cₒ) i j = 0
  have hh : ∃ c : ℂ, (M : EndMatrix Cₒ) i j = algebraMap ℂ Cₒ c := by
    fin_cases i
    · exact compatible_constant (-2) (by decide) _ (hleft _ _) (hright j).1
    · exact compatible_constant (-3) (by decide) _ (hleft _ _) (hright j).2
  obtain ⟨c,hc⟩ := hh
  have hz := preserve_left _ htest i j
  rw [hc] at hz ⊢
  rw [left_test c hz, map_zero]

private def firstComponent (A B : Submodule ℂ Cₒ) :
    vectorLattice A B →ₗ[ℂ] A where
  toFun v := ⟨v.val 0, v.property.1⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def nontrivialExact {A B C : Submodule ℂ Cₒ} {x y : Cₒ}
    (h : A ≤ B) (q : BranchQuotient A B x y) :
    ExactChart (vectorLattice A C) (vectorLattice B C) ℂ := by
  refine ⟨fun v hv => ⟨h hv.1, hv.2⟩, q.residue.comp (firstComponent B C), ?_, ?_⟩
  · intro v
    change q.residue (firstComponent B C v) = 0 ↔ _
    rw [q.exact]
    constructor
    · intro hv
      exact ⟨⟨v.val,⟨hv,v.property.2⟩⟩,rfl⟩
    · rintro ⟨w,rfl⟩
      exact w.property.1
  · intro c
    obtain ⟨b,hb⟩ := q.onto c
    let v : Index → Cₒ := fun i => if i=0 then b.val else 0
    have hv : v ∈ vectorLattice B C := by
      change v 0 ∈ B ∧ v 1 ∈ C
      exact ⟨by simpa [v] using b.property, by simp [v]⟩
    have h' : firstComponent B C ⟨v,hv⟩ = b := by
      apply Subtype.ext
      change v 0 = b.val
      simp [v]
    exact ⟨⟨v,hv⟩, by change q.residue (firstComponent B C ⟨v,hv⟩) = c; rw [h',hb]⟩

private def trivialExact {V : Type} [AddCommGroup V] [Module ℂ V] (A : Submodule ℂ V) :
    ExactChart A A EmptyFiber := by
  refine ⟨le_rfl, 0, ?_, ?_⟩
  · intro w
    exact ⟨fun _ => ⟨w,rfl⟩, fun _ => rfl⟩
  · intro w
    refine ⟨0, ?_⟩
    ext i
    exact Fin.elim0 i

private theorem nontrivialSign {A B C : Submodule ℂ Cₒ} {x y : Cₒ}
    (h : A ≤ B) (q : BranchQuotient A B x y) (v : vectorLattice B C)
    (hv : deckVector v ∈ vectorLattice B C) :
    (nontrivialExact h q).quotient ⟨deckVector v,hv⟩ =
      -(nontrivialExact h q).quotient v := by
  change q.residue ⟨deck (v.val 0),hv.1⟩ = -q.residue ⟨v.val 0,v.property.1⟩
  rw [← q.fiber_neg]
  exact q.deck_neg (⟨v.val 0,v.property.1⟩ : B) hv.1

private def exactF : GluedExact lineF ℂ EmptyFiber where
  left := nontrivialExact modF.left_inclusion modF.quotient
  right := trivialExact pullback.right
  overlap := trivialExact ⊤
  left_glues _ := rfl
  right_glues _ := rfl
  left_sign := nontrivialSign modF.left_inclusion modF.quotient
  right_sign _ _ := by ext i; exact Fin.elim0 i

private def exactG : GluedExact lineG EmptyFiber ℂ where
  left := trivialExact pullback.left
  right := nontrivialExact modG.right_inclusion modG.quotient
  overlap := trivialExact ⊤
  left_glues _ := rfl
  right_glues _ := rfl
  left_sign _ _ := by ext i; exact Fin.elim0 i
  right_sign := nontrivialSign modG.right_inclusion modG.quotient

private theorem clearsLeft (v : Cₒ) : ∃ n : ℕ, v * transition 1 ^ n ∈ lineO.left := by
  obtain ⟨n,a,b,ha,hb⟩ := clear_denominators v.re v.im
  refine ⟨n,⟨(a,b),?_⟩⟩
  have hp : transition 1 ^ n = transition n := by
    rw [transition, ← QuadraticAlgebra.C_pow, LaurentPolynomial.T_pow]
    simp [transition]
  rw [hp,left_O_chart]
  apply QuadraticAlgebra.ext
  · simpa [transition,leftChart,chartMap,QuadraticAlgebra.re_mul] using ha
  · simpa [transition,leftChart,chartMap,QuadraticAlgebra.im_mul] using hb

private theorem clearsRight (v : Cₒ) : ∃ n : ℕ, v * transition (-1) ^ n ∈ lineO.right := by
  obtain ⟨n,a,b,ha,hb⟩ := clear_denominators (LaurentPolynomial.invert v.re)
    (LaurentPolynomial.invert (LaurentPolynomial.T 3 * v.im))
  have hp : transition (-1) ^ n = transition (-(n : ℤ)) := by
    rw [transition, ← QuadraticAlgebra.C_pow, LaurentPolynomial.T_pow]
    simp [transition]
  have double (p : L) : LaurentPolynomial.invert (LaurentPolynomial.invert p) = p :=
    LaurentPolynomial.involutive_invert p
  have ha' : reverseChart a = v.re * LaurentPolynomial.T (-(n : ℤ)) := by
    change LaurentPolynomial.invert a.toLaurent = _
    rw [ha,map_mul,double,LaurentPolynomial.invert_T]
  have hb' : reverseChart b = LaurentPolynomial.T 3 * v.im *
      LaurentPolynomial.T (-(n : ℤ)) := by
    change LaurentPolynomial.invert b.toLaurent = _
    rw [hb,map_mul,double,LaurentPolynomial.invert_T]
  refine ⟨n,⟨(a,b),?_⟩⟩
  rw [hp,right_O_chart]
  apply QuadraticAlgebra.ext
  · simpa [transition,rightChart,chartMap,QuadraticAlgebra.re_mul] using ha'
  · simp only [transition,QuadraticAlgebra.im_mul,QuadraticAlgebra.re_C,
      QuadraticAlgebra.im_C,mul_zero,zero_add,add_zero]
    change LaurentPolynomial.T (-3) * reverseChart b = v.im * LaurentPolynomial.T (-(n : ℤ))
    rw [hb', ← mul_assoc, ← mul_assoc, ← LaurentPolynomial.T_add]
    simp [LaurentPolynomial.T_zero]

private theorem flag_condition (r : P →ₐ[ℂ] L) (hr : Function.Injective r)
    (a : ℤ) (ha : r X = LaurentPolynomial.T a) (p : P) :
    r p ∈ ((LinearMap.mulLeft ℂ (LaurentPolynomial.T a)).comp r.toLinearMap).range ↔
      p.coeff 0 = 0 := by
  rw [← Polynomial.X_dvd_iff]
  constructor
  · rintro ⟨b,hb⟩
    refine ⟨b, hr ?_⟩
    change LaurentPolynomial.T a * r b = r p at hb
    rw [map_mul,ha,hb]
  · rintro ⟨b,rfl⟩
    refine ⟨b,?_⟩
    change LaurentPolynomial.T a * r b = r (X*b)
    rw [map_mul,ha]

private theorem sec_nonzero : nonzeroSec ≠ 0 := by
  intro h
  have he := congrArg (fun M : testSections lineF (endUpper (upper lineF)) =>
    (M : EndMatrix Cₒ) 0 1) h
  have hn : (1 : Cₒ) = 0 := by simpa [nonzeroSec, elementary] using he
  exact one_ne_zero hn

private theorem not_iso : ¬ Nonempty (ChartIso (endUpper (upper lineF)) (endUpper (upper lineG))) := by
  rintro ⟨e⟩
  have ht := transport (S := lineF) e
  have hz : nonzeroSec = 0 := ht.injective (by rw [zeroSec (ht nonzeroSec), map_zero])
  exact sec_nonzero hz

end

end OMA.HyperellipticEndomorphisms

open OMA.HyperellipticEndomorphisms in
theorem OMA.solution : type_of% @OMA.S_mo_299682.main := by
  have hD : derivative f = 5 * X^4 - 1 := by
    have hc : Polynomial.C (4 : ℂ) = (4 : P) :=
      map_natCast (Polynomial.C : ℂ →+* P) 4
    have hc' : Polynomial.C (5 : ℂ) = (5 : P) :=
      map_natCast (Polynomial.C : ℂ →+* P) 5
    norm_num [f,hc,hc']
  have hf : f.Separable := by
    let a : P := -25 * X^3
    let b : P := -4 + 5 * X^4
    let c : P := Polynomial.C (1/4)
    have hab : a*f + b*derivative f = 4 := by rw [hD,f]; dsimp [a,b]; ring
    have hc : c*4 = 1 := by
      change Polynomial.C (1/4 : ℂ) * Polynomial.C 4 = Polynomial.C 1
      rw [← Polynomial.C_mul]
      norm_num
    refine ⟨c*a,c*b,?_⟩
    calc
      _ = c*(a*f + b*derivative f) := by ring
      _ = 1 := by rw [hab,hc]
  have hg : g.Separable := by
    have he : g = -f := by unfold f g; ring
    obtain ⟨a,b,hab⟩ := hf
    refine ⟨-a,-b,?_⟩
    rw [he, derivative_neg]
    linear_combination hab
  have degree : f.natDegree = 5 := by
    unfold f
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp
  refine ⟨degree, hf, hg, overlap_left, overlap_right, ⟨?_⟩⟩
  refine ⟨lineF,lineG,modF,modG,exactF,exactG,?_,?_,clearsLeft,clearsRight,
    ⟨LinearEquiv.refl _ _,fun _ => Iff.rfl,fun _ => Iff.rfl⟩,parIso,
    flag_condition _ poly_left_inj _ (by simp), flag_condition _ poly_right_inj _ (by simp [reverseChart]),
    transport, ⟨nonzeroSec, sec_nonzero⟩, zeroSec, not_iso⟩
  · intro v
    exact congrFun (congrArg DFunLike.coe (modF.quotient.fiber_neg.symm)) _
  · intro v
    exact congrFun (congrArg DFunLike.coe (modG.quotient.fiber_neg.symm)) _
