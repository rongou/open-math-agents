import OMAStatements.S_mo_365794

-- Crux: put T = ℂ[X], S = T[Y], e0 = eval at Y = 0, and e1 = eval at Y = X².
-- For every a b c d : S, if a² + bc = a, b(a+d) = b, c(a+d) = c,
-- d² + bc = d, e0(c) = 0, and there exists l : T with
-- e1(a)(1+X) + e1(b)X² = l(1+X) and e1(c)(1+X) + e1(d)X² = lX²,
-- then (a,b,c,d) is either (0,0,0,0) or (1,0,0,1).

open CategoryTheory CategoryTheory.Limits
open Polynomial GCDMonoid
open OMA.S_mo_365794
open Opposite TopologicalSpace
open scoped Matrix

namespace OMA.Counterexample365794

noncomputable section

private abbrev T := Polynomial ℂ
private abbrev S := Polynomial T
private abbrev x : T := X

private def e0 : S →+* T := evalRingHom 0
private def e1 : S →+* T := evalRingHom (x ^ 2)

private lemma factor_rank_one {D : Type*} [CommRing D] [IsDomain D]
    [UniqueFactorizationMonoid D] (a b c d : D)
    (ht : a + d = 1) (hd : a * d = b * c) :
    ∃ g k u v : D, a = g * u ∧ b = g * v ∧ c = k * u ∧ d = k * v := by
  by_cases ha : a = 0
  · have h₁ : d = 1 := by simpa [ha] using ht
    have hb : b = 0 ∨ c = 0 := by simpa [ha] using hd.symm
    rcases hb with hb | hc
    · exact ⟨0, 1, c, 1, by simp [ha, hb, h₁]⟩
    · exact ⟨b, 1, 0, 1, by simp [ha, hc, h₁]⟩
  letI := UniqueFactorizationMonoid.toGCDMonoid D
  let u := gcd a c
  obtain ⟨g, hg⟩ : u ∣ a := gcd_dvd_left a c
  obtain ⟨k, hk⟩ : u ∣ c := gcd_dvd_right a c
  have hu : u ≠ 0 := by
    intro h
    exact ha (by simp [hg, h])
  have hg0 : g ≠ 0 := by
    intro h
    exact ha (by simp [hg, h])
  have hrel : IsRelPrime g k := by
    intro p hp hpk
    have hdiv : u * p ∣ u := by
      change u * p ∣ gcd a c
      exact dvd_gcd (hg ▸ mul_dvd_mul_left u hp) (hk ▸ mul_dvd_mul_left u hpk)
    obtain ⟨l, hl⟩ := hdiv
    exact isUnit_iff_dvd_one.mpr ⟨l, mul_left_cancel₀ hu (by linear_combination hl)⟩
  have heq : g * d = b * k := by
    apply mul_left_cancel₀ hu
    rw [hg, hk] at hd
    linear_combination hd
  obtain ⟨v, hv⟩ : g ∣ b := hrel.dvd_of_dvd_mul_right ⟨d, heq.symm⟩
  refine ⟨g, k, u, v, by simpa [mul_comm] using hg, hv,
    by simpa [mul_comm] using hk, ?_⟩
  apply mul_left_cancel₀ hg0
  rw [heq, hv]
  ring

private lemma coeff_one_eq (g : S) :
    (e0 g).coeff 1 = (e1 g).coeff 1 := by
  let J : Ideal T := Ideal.span {x ^ 2}
  let q : T →+* T ⧸ J := Ideal.Quotient.mk J
  have hx : q (x ^ 2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (by simp))
  have hq : q.comp e0 = q.comp e1 := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [e0, e1]
    · simp [e0, e1, hx]
  have hz : q (e0 g - e1 g) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact DFunLike.congr_fun hq g
  obtain ⟨p, hp⟩ : x ^ 2 ∣ e0 g - e1 g :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
  have h := congrArg (fun q : T ↦ q.coeff 1) hp
  simpa [x, Polynomial.coeff_X_pow_mul', sub_eq_zero] using h

private lemma rank_one_obstruction (a b c d : S)
    (ht : a + d = 1) (hd : a * d = b * c)
    (ha : e0 a = 1)
    (hv : e1 a * (1 + x) + e1 b * x ^ 2 = 1 + x)
    (hw : e1 c * (1 + x) + e1 d * x ^ 2 = x ^ 2) : False := by
  obtain ⟨g, k, u, v, rfl, rfl, rfl, rfl⟩ := factor_rank_one a b c d ht hd
  have hg : IsUnit (e0 g) := isUnit_iff_dvd_one.mpr
    ⟨e0 u, by simpa only [map_mul] using ha.symm⟩
  obtain ⟨γ, hγ, hg⟩ := Polynomial.isUnit_iff.mp hg
  let l : T := e1 u * (1 + x) + e1 v * x ^ 2
  have hv₁ : e1 g * l = 1 + x := by
    dsimp [l]
    simp only [map_mul] at hv
    linear_combination hv
  have hv₂ : e1 k * l = x ^ 2 := by
    dsimp [l]
    simp only [map_mul] at hw
    linear_combination hw
  have hl : IsUnit l := isUnit_iff_dvd_one.mpr
    ⟨(1 - x) * e1 g + e1 k, by linear_combination -(1-x) * hv₁ - hv₂⟩
  obtain ⟨δ, hδ, hl⟩ := Polynomial.isUnit_iff.mp hl
  have hzero : (e1 g).coeff 1 = 0 := by
    rw [← coeff_one_eq, ← hg]
    simp
  have h := congrArg (fun q : T ↦ q.coeff 1) hv₁
  rw [← hl, Polynomial.coeff_mul_C, hzero, zero_mul] at h
  norm_num [x, Polynomial.coeff_add, Polynomial.coeff_one] at h

private lemma projector_crux (a b c d : S)
    (haa : a * a + b * c = a) (hab : b * (a + d) = b)
    (hac : c * (a + d) = c) (hdd : d * d + b * c = d)
    (hc : e0 c = 0) (l : T)
    (hv : e1 a * (1 + x) + e1 b * x ^ 2 = l * (1 + x))
    (hw : e1 c * (1 + x) + e1 d * x ^ 2 = l * x ^ 2) :
    (a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) ∨ (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) := by
  by_cases ht : a + d = 1
  · have hd : a * d = b * c := by linear_combination a * ht - haa
    have hli : l * l = l := by
      have h₁ := congrArg e1 haa
      have h₂ := congrArg e1 hab
      simp only [map_add, map_mul] at h₁ h₂
      have hne : 1 + x ≠ 0 := by
        intro h
        have hh := congrArg (eval (0 : ℂ)) h
        simpa [x] using hh
      apply mul_left_cancel₀ hne
      linear_combination (1+x) * h₁ + x^2 * h₂ -
        (e1 a + l - 1) * hv - e1 b * hw
    have hl : l = 0 ∨ l = 1 :=
      (mul_eq_zero.mp (show l * (l - 1) = 0 by linear_combination hli)).imp id sub_eq_zero.mp
    have h₀ : e0 a = 0 ∨ e0 a = 1 := by
      have hh := congrArg e0 haa
      simp [hc] at hh
      exact (mul_eq_zero.mp (show e0 a * (e0 a - 1) = 0 by linear_combination hh)).imp
        id sub_eq_zero.mp
    have horigin (f : S) : (e0 f).eval 0 = (e1 f).eval 0 := by
      have he : (evalRingHom (0 : ℂ)).comp e0 = (evalRingHom (0 : ℂ)).comp e1 := by
        apply Polynomial.ringHom_ext
        · intro t
          simp [e0, e1]
        · simp [e0, e1, x]
      exact DFunLike.congr_fun he f
    have hval : (e1 a).eval 0 = l.eval 0 := by
      simpa only [eval_mul, eval_add, eval_X, eval_pow, eval_one, x,
        zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, mul_one] using congrArg (eval (0 : ℂ)) hv
    rw [← horigin a] at hval
    rcases hl with hl | hl
    · have ha : e0 a = 0 := by
        rcases h₀ with ha | ha
        · exact ha
        · simp [ha, hl] at hval
      exfalso
      apply rank_one_obstruction (1 - a) (-b) (-c) (1 - d)
      · linear_combination -ht
      · linear_combination hd - ht
      · simp [ha]
      · simp [hl] at hv
        simp only [map_sub, map_one, map_neg]
        linear_combination -hv
      · simp [hl] at hw
        simp only [map_sub, map_one, map_neg]
        linear_combination -hw
    · have ha : e0 a = 1 := by
        rcases h₀ with ha | ha
        · simp [ha, hl] at hval
        · exact ha
      exact (rank_one_obstruction a b c d ht hd ha (by simpa [hl] using hv)
        (by simpa [hl] using hw)).elim
  · have hb : b = 0 := (mul_eq_zero.mp (show b * (a + d - 1) = 0 by
      linear_combination hab)).resolve_right (sub_ne_zero.mpr ht)
    have hc' : c = 0 := (mul_eq_zero.mp (show c * (a + d - 1) = 0 by
      linear_combination hac)).resolve_right (sub_ne_zero.mpr ht)
    simp only [hb, hc', mul_zero, add_zero] at haa hdd
    have ha := mul_eq_zero.mp (show a * (a - 1) = 0 by linear_combination haa)
    have hd := mul_eq_zero.mp (show d * (d - 1) = 0 by linear_combination hdd)
    rcases ha.imp id sub_eq_zero.mp with ha | ha <;>
      rcases hd.imp id sub_eq_zero.mp with hd | hd
    · exact Or.inl ⟨ha, hb, hc', hd⟩
    · exact (ht (by simp [ha, hd])).elim
    · exact (ht (by simp [ha, hd])).elim
    · exact Or.inr ⟨ha, hb, hc', hd⟩

private lemma indecomposable_of_endos {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] {M : C} (hn : ¬ IsZero M)
    (h : ∀ p : M ⟶ M, p ≫ p = p → p = 0 ∨ p = 𝟙 M) :
    Indecomposable M := by
  refine ⟨hn, fun Y Z i ↦ ?_⟩
  let p : M ⟶ M := i.hom ≫ biprod.fst ≫ biprod.inl ≫ i.inv
  have hp : p ≫ p = p := by simp [p]
  rcases h p hp with hp | hp
  · left
    apply (IsZero.iff_id_eq_zero Y).mpr
    simpa [p] using congrArg (fun q ↦ biprod.inl ≫ i.inv ≫ q ≫ i.hom ≫ biprod.fst) hp
  · right
    apply (IsZero.iff_id_eq_zero Z).mpr
    simpa [p] using (congrArg
      (fun q ↦ biprod.inr ≫ i.inv ≫ q ≫ i.hom ≫ biprod.snd) hp).symm

private lemma not_indecomposable_of_endo {C : Type*} [Category C] [Preadditive C]
    [HasBinaryBiproducts C] [IsIdempotentComplete C] {M : C}
    (p : M ⟶ M) (hp : p ≫ p = p) (h0 : p ≠ 0) (h1 : p ≠ 𝟙 M) :
    ¬ Indecomposable M := by
  let q : M ⟶ M := 𝟙 M - p
  have hq : q ≫ q = q := by
    simp [q, Preadditive.sub_comp, Preadditive.comp_sub, hp]
  obtain ⟨Y, i, e, hie, hei⟩ := IsIdempotentComplete.idempotents_split M p hp
  obtain ⟨Z, j, f, hjf, hfj⟩ := IsIdempotentComplete.idempotents_split M q hq
  have hif : i ≫ f = 0 := by
    have hpq : p ≫ q = 0 := by simp [q, Preadditive.comp_sub, hp]
    have hip : i ≫ p = i := by rw [← hei, ← Category.assoc, hie, Category.id_comp]
    have hqf : q ≫ f = f := by rw [← hfj, Category.assoc, hjf, Category.comp_id]
    calc
      i ≫ f = (i ≫ p) ≫ (q ≫ f) := by rw [hip, hqf]
      _ = i ≫ (p ≫ q) ≫ f := by simp only [Category.assoc]
      _ = 0 := by rw [hpq, Limits.zero_comp, Limits.comp_zero]
  have hje : j ≫ e = 0 := by
    have hqp : q ≫ p = 0 := by simp [q, Preadditive.sub_comp, hp]
    have hjq : j ≫ q = j := by rw [← hfj, ← Category.assoc, hjf, Category.id_comp]
    have hpe : p ≫ e = e := by rw [← hei, Category.assoc, hie, Category.comp_id]
    calc
      j ≫ e = (j ≫ q) ≫ (p ≫ e) := by rw [hjq, hpe]
      _ = j ≫ (q ≫ p) ≫ e := by simp only [Category.assoc]
      _ = 0 := by rw [hqp, Limits.zero_comp, Limits.comp_zero]
  let iso : M ≅ Y ⊞ Z :=
    { hom := biprod.lift e f
      inv := biprod.desc i j
      hom_inv_id := by rw [biprod.lift_desc, hei, hfj]; simp [q]
      inv_hom_id := by
        apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
          simp [hie, hjf, hif, hje] }
  intro h
  rcases h.2 Y Z iso with hY | hZ
  · apply h0
    rw [← hei, hY.eq_of_src i 0, Limits.comp_zero]
  · apply h1
    have hq0 : q = 0 := by rw [← hfj, hZ.eq_of_src j 0, Limits.comp_zero]
    exact (sub_eq_zero.mp hq0).symm

private abbrev R := PolynomialRing 3
private abbrev I : Ideal R := ⊥
private abbrev Rx : R := MvPolynomial.X 2
private abbrev Ry : R := MvPolynomial.X 1
private abbrev Rz : R := MvPolynomial.X 0
private abbrev y : S := X
private abbrev z : Polynomial S := X

private def rel {D : Type*} [CommRing D] (z s t : D) : Matrix (Fin 2) (Fin 4) D :=
  !![z^2, 0, z*(1+s), z*(1-t); 0, z^2, z*t, z*((1-s)*t)]

private def rel₁ {D : Type*} [CommRing D] (z s t : D) : Matrix (Fin 2) (Fin 4) D :=
  !![z, 0, 1+s, 1-t; 0, z, t, (1-s)*t]

private lemma rel_smul {D : Type*} [CommRing D] (z s t : D) :
    rel z s t = z • rel₁ z s t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rel, rel₁, pow_two]

private lemma map_rel {D E : Type*} [CommRing D] [CommRing E] (f : D →+* E) (z s t : D) :
    (rel z s t).map f = rel (f z) (f s) (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rel]

private lemma map_rel₁ {D E : Type*} [CommRing D] [CommRing E] (f : D →+* E) (z s t : D) :
    (rel₁ z s t).map f = rel₁ (f z) (f s) (f t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rel₁]

private def E₂ : PolynomialRing 2 ≃+* S :=
  (MvPolynomial.finSuccEquiv ℂ 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv)

private def E₃ : (R ⧸ I) ≃+* Polynomial S :=
  (RingEquiv.quotientBot R).trans
    ((MvPolynomial.finSuccEquiv ℂ 2).toRingEquiv.trans (Polynomial.mapEquiv E₂))

private lemma E₃_z : E₃ (Ideal.Quotient.mk I Rz) = z := by
  change Polynomial.map E₂.toRingHom (MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private lemma E₃_y : E₃ (Ideal.Quotient.mk I Ry) = C y := by
  change Polynomial.map E₂.toRingHom (MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (0 : Fin 2).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

private lemma E₃_x : E₃ (Ideal.Quotient.mk I Rx) = C (C x) := by
  change Polynomial.map E₂.toRingHom (MvPolynomial.finSuccEquiv ℂ 2 (MvPolynomial.X (1 : Fin 2).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  change Polynomial.map (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).toRingEquiv.toRingHom
    (MvPolynomial.finSuccEquiv ℂ 1 (MvPolynomial.X (0 : Fin 1).succ)) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  simp [MvPolynomial.uniqueAlgEquiv_apply]

private def A : Matrix (Fin 2) (Fin 4) R := rel Rz Rx Ry
private def Ap : Matrix (Fin 2) (Fin 4) (Polynomial S) := rel z (C (C x)) (C y)

set_option maxHeartbeats 600000 in
private lemma map_A : ((A.map (Ideal.Quotient.mk I)).map E₃.toRingHom) = Ap := by
  have he : rel (E₃ (Ideal.Quotient.mk I Rz)) (E₃ (Ideal.Quotient.mk I Rx))
      (E₃ (Ideal.Quotient.mk I Ry)) = Ap := by
    rw [E₃_z, E₃_x, E₃_y]
    all_goals rfl
  let φ : R →+* Polynomial S := E₃.toRingHom.comp (Ideal.Quotient.mk I)
  change (rel Rz Rx Ry).map φ = Ap
  refine (map_rel (D := R) (E := Polynomial S) φ Rz Rx Ry).trans ?_
  change rel (E₃ (Ideal.Quotient.mk I Rz)) (E₃ (Ideal.Quotient.mk I Rx))
    (E₃ (Ideal.Quotient.mk I Ry)) = Ap
  exact he

set_option maxHeartbeats 600000 in
private lemma reduction_rigidity (F : Matrix (Fin 2) (Fin 2) (Polynomial S))
    (B : Matrix (Fin 4) (Fin 4) (Polynomial S)) (D : Matrix (Fin 4) (Fin 2) (Polynomial S))
    (h₁ : F * Ap = Ap * B) (h₂ : F * F - F = Ap * D) :
    F.map (constantCoeff : Polynomial S →+* S) = 0 ∨
      F.map (constantCoeff : Polynomial S →+* S) = 1 := by
  let F₀ := F.map (constantCoeff : Polynomial S →+* S)
  let B₀ := B.map (constantCoeff : Polynomial S →+* S)
  have hzero : Ap.map (constantCoeff : Polynomial S →+* S) = 0 := by
    rw [Ap, map_rel]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [rel, z]
  have hid : F₀ * F₀ = F₀ := by
    let f : Polynomial S →+* S := constantCoeff
    let fm : Matrix (Fin 2) (Fin 2) (Polynomial S) →+* Matrix (Fin 2) (Fin 2) S := f.mapMatrix
    apply sub_eq_zero.mp
    calc
      F₀ * F₀ - F₀ = fm (F * F) - fm F := by rw [map_mul]; rfl
      _ = fm (F * F - F) := (map_sub fm _ _).symm
      _ = (Ap * D).map f := congrArg fm h₂
      _ = Ap.map f * D.map f := Matrix.map_mul (f := f)
      _ = 0 := by rw [show Ap.map f = 0 from hzero, Matrix.zero_mul]
  have hrel := rel_smul z (C (C x)) (C y)
  have hcancel : F * rel₁ z (C (C x)) (C y) = rel₁ z (C (C x)) (C y) * B := by
    letI : SMulCommClass (Polynomial S) (Polynomial S) (Polynomial S) :=
      ⟨fun a b c ↦ mul_left_comm a b c⟩
    rw [Ap, hrel, Matrix.mul_smul, Matrix.smul_mul] at h₁
    apply Matrix.ext
    intro i j
    apply mul_left_cancel₀ (X_ne_zero : (X : Polynomial S) ≠ 0)
    simpa only [Matrix.smul_apply, smul_eq_mul] using
      congrArg (fun M : Matrix (Fin 2) (Fin 4) (Polynomial S) ↦ M i j) h₁
  have hbase : F₀ * rel₁ 0 (C x) y = rel₁ 0 (C x) y * B₀ := by
    simpa [F₀, B₀, Matrix.map_mul, map_rel₁, z] using
      congrArg (fun M : Matrix (Fin 2) (Fin 4) (Polynomial S) ↦
        M.map (constantCoeff : Polynomial S →+* S)) hcancel
  have hc : e0 (F₀ 1 0) = 0 := by
    simpa [Matrix.mul_apply, rel₁, Fin.sum_univ_two, Fin.sum_univ_succ, e0, y] using
      congrArg (fun M : Matrix (Fin 2) (Fin 4) S ↦ e0 (M 1 3)) hbase
  let l := e1 (B₀ 2 2) + (1-x) * e1 (B₀ 3 2)
  have hv : e1 (F₀ 0 0) * (1 + x) + e1 (F₀ 0 1) * x ^ 2 = l * (1 + x) := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 4) S ↦ e1 (M 0 2)) hbase
    simp [Matrix.mul_apply, rel₁, Fin.sum_univ_two, Fin.sum_univ_succ, e1, y] at hh
    change (F₀ 0 0).eval (x ^ 2) * (1 + x) + (F₀ 0 1).eval (x ^ 2) * x ^ 2 =
      ((B₀ 2 2).eval (x ^ 2) + (1-x) * (B₀ 3 2).eval (x ^ 2)) * (1 + x)
    linear_combination hh
  have hw : e1 (F₀ 1 0) * (1 + x) + e1 (F₀ 1 1) * x ^ 2 = l * x ^ 2 := by
    have hh := congrArg (fun M : Matrix (Fin 2) (Fin 4) S ↦ e1 (M 1 2)) hbase
    simp [Matrix.mul_apply, rel₁, Fin.sum_univ_two, Fin.sum_univ_succ, e1, y] at hh
    change (F₀ 1 0).eval (x ^ 2) * (1 + x) + (F₀ 1 1).eval (x ^ 2) * x ^ 2 =
      ((B₀ 2 2).eval (x ^ 2) + (1-x) * (B₀ 3 2).eval (x ^ 2)) * x ^ 2
    linear_combination hh
  have entry (i j : Fin 2) := congrArg (fun M : Matrix (Fin 2) (Fin 2) S ↦ M i j) hid
  have entry' (i j : Fin 2) :
      F₀ i 0 * F₀ 0 j + F₀ i 1 * F₀ 1 j = F₀ i j := by
    simpa only [Matrix.mul_apply, Fin.sum_univ_two] using entry i j
  rcases projector_crux (F₀ 0 0) (F₀ 0 1) (F₀ 1 0) (F₀ 1 1)
    (entry' 0 0) (by linear_combination entry' 0 1)
    (by linear_combination entry' 1 0) (by linear_combination entry' 1 1)
    hc l hv hw with ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, hc, hd⟩
  · left
    change F₀ = 0
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> assumption
  · right
    change F₀ = 1
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simpa [Matrix.one_apply, ha, hb, hc, hd]

private abbrev K := A.map (Ideal.Quotient.mk I)
private abbrev N := LinearMap.range K.mulVecLin
private abbrev Q := (Fin 2 → R ⧸ I) ⧸ N
private abbrev πq : (Fin 2 → R ⧸ I) →ₗ[R ⧸ I] Q := N.mkQ
private abbrev zq := Ideal.Quotient.mk I Rz
private abbrev κ : R ⧸ I →+* S := constantCoeff.comp E₃.toRingHom

private lemma κz : κ zq = 0 := by
  change constantCoeff (E₃ zq) = 0
  rw [E₃_z]
  simp [z]

private lemma K_eq : K = rel zq (Ideal.Quotient.mk I Rx) (Ideal.Quotient.mk I Ry) :=
  map_rel (Ideal.Quotient.mk I) Rz Rx Ry

private lemma K_red : K.map κ = 0 := by
  rw [K_eq, map_rel κ, κz]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rel]

private lemma matrix_factor {k : ℕ} (L : Matrix (Fin 2) (Fin k) (R ⧸ I))
    (h : ∀ v, πq (L *ᵥ v) = 0) :
    ∃ B : Matrix (Fin 4) (Fin k) (R ⧸ I), L = K * B := by
  have hh (j : Fin k) : ∃ w, K *ᵥ w = L.col j :=
    (Submodule.Quotient.mk_eq_zero N).mp (by
      change πq (L.col j) = 0
      simpa only [Matrix.mulVec_single_one] using (h (Pi.single j 1)))
  choose w hw using hh
  refine ⟨fun i j ↦ w j i, ?_⟩
  apply Matrix.ext
  intro i j
  exact (congrFun (hw j) i).symm

private lemma qrel (v : Fin 4 → R ⧸ I) : πq (K *ᵥ v) = 0 :=
  (Submodule.Quotient.mk_eq_zero N).mpr ⟨v, rfl⟩

private lemma qnil (v : Fin 2 → R ⧸ I) : πq (zq ^ 2 • v) = 0 := by
  have hvec : K *ᵥ ![v 0, v 1, 0, 0] = zq ^ 2 • v := by
    rw [K_eq]
    funext i
    fin_cases i <;> simp [rel, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      Pi.smul_apply, smul_eq_mul]
  rw [← hvec]
  exact qrel _

set_option maxHeartbeats 600000 in
private lemma lift_vanishes (f : Q →ₗ[R ⧸ I] Q)
    (F : Matrix (Fin 2) (Fin 2) (R ⧸ I))
    (hf : ∀ v, πq (F *ᵥ v) = f (πq v))
    (hff : ∀ v, f (f v) = f v)
    (hz : ((F.map E₃).map (constantCoeff : Polynomial S →+* S)) = 0) : f = 0 := by
  have hdiv (i j : Fin 2) : zq ∣ F i j := by
    have hcoe : (E₃ (F i j)).coeff 0 = 0 := by
      exact congrArg (fun M : Matrix (Fin 2) (Fin 2) S ↦ M i j) hz
    obtain ⟨k, hk⟩ := Polynomial.X_dvd_iff.mpr hcoe
    refine ⟨E₃.symm k, E₃.injective ?_⟩
    rw [map_mul, E₃_z, RingEquiv.apply_symm_apply]
    exact hk
  choose g hg using hdiv
  let G : Matrix (Fin 2) (Fin 2) (R ⧸ I) := fun i j ↦ g i j
  have hG : F = zq • G := Matrix.ext hg
  apply LinearMap.ext
  intro u
  obtain ⟨v, rfl⟩ := N.mkQ_surjective u
  change f (πq v) = 0
  have hv : πq (F *ᵥ (F *ᵥ v)) = f (πq v) := by rw [hf, hf, hff]
  rw [← hv]
  letI : SMulCommClass (R ⧸ I) (R ⧸ I) (R ⧸ I) := ⟨fun a b c ↦ mul_left_comm a b c⟩
  rw [hG, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, ← pow_two]
  exact qnil _

set_option maxHeartbeats 600000 in
private lemma algebraic_indecomposable : Indecomposable (algebraicModule I A) := by
  apply indecomposable_of_endos
  · intro hz
    have he := congrArg (fun f : algebraicModule I A ⟶ algebraicModule I A ↦
      f.hom (πq (Pi.single 0 1))) ((IsZero.iff_id_eq_zero _).mp hz)
    have he' : πq (Pi.single 0 1) = 0 := he
    obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero N).mp he'
    change K *ᵥ v = Pi.single 0 1 at hv
    have hv' := κ.map_mulVec K v (0 : Fin 2)
    rw [K_red, Matrix.zero_mulVec, hv, Pi.single_eq_same, map_one] at hv'
    exact one_ne_zero hv'
  · intro f hff
    let g : Q →ₗ[R ⧸ I] Q := f.hom
    have hff' (u : Q) : g (g u) = g u :=
      congrArg (fun e : algebraicModule I A ⟶ algebraicModule I A ↦ e.hom u) hff
    obtain ⟨L, hL⟩ := Module.projective_lifting_property πq (g.comp πq) N.mkQ_surjective
    let F := LinearMap.toMatrix' L
    have hF (v) : πq (F *ᵥ v) = g (πq v) := by
      simpa only [F, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply] using LinearMap.congr_fun hL v
    obtain ⟨B, hB⟩ := matrix_factor (F * K) (by
      intro v
      rw [← Matrix.mulVec_mulVec, hF, qrel, map_zero])
    obtain ⟨D, hD⟩ := matrix_factor (F * F - F) (by
      intro v
      rw [Matrix.sub_mulVec, map_sub, ← Matrix.mulVec_mulVec, hF, hF, hff', sub_self])
    let c := E₃.toRingHom
    have hmap₁ : F.map c * Ap = Ap * B.map c := by
      have hh : (F * K).map c = (K * B).map c := congrArg (fun U ↦ U.map c) hB
      rwa [Matrix.map_mul (f := c), Matrix.map_mul (f := c), show K.map c = Ap from map_A] at hh
    have hmap₂ : F.map c * F.map c - F.map c = Ap * D.map c := by
      have hh := congrArg (RingHom.mapMatrix (m := Fin 2) c) hD
      rw [map_sub, map_mul] at hh
      change F.map c * F.map c - F.map c = (K * D).map c at hh
      rwa [Matrix.map_mul (f := c), show K.map c = Ap from map_A] at hh
    rcases reduction_rigidity (F.map c) (B.map c) (D.map c) hmap₁ hmap₂ with h0 | h1
    · left
      apply ModuleCat.hom_ext
      exact lift_vanishes g F hF hff' h0
    · right
      have hzero := lift_vanishes (LinearMap.id - g) (1 - F)
        (fun v ↦ by
          change πq ((1 - F) *ᵥ v) = πq v - g (πq v)
          rw [Matrix.sub_mulVec, Matrix.one_mulVec, map_sub, hF])
        (fun v ↦ by simp [LinearMap.sub_apply, hff'])
        (by
          let f := (constantCoeff : Polynomial S →+* S).mapMatrix.comp
            (RingHom.mapMatrix (m := Fin 2) c)
          change f (1 - F) = 0
          rw [map_sub, map_one, show f F = 1 from h1, sub_self])
      apply ModuleCat.hom_ext
      exact (sub_eq_zero.mp hzero).symm

private def Entire : Subring ((Fin 3 → ℂ) → ℂ) where
  carrier := { f | ∀ p, AnalyticAt ℂ f p }
  zero_mem' := fun _ ↦ analyticAt_const
  one_mem' := fun _ ↦ analyticAt_const
  neg_mem' hf := fun p ↦ (hf p).neg
  add_mem' hf hg := fun p ↦ (hf p).add (hg p)
  mul_mem' hf hg := fun p ↦ (hf p).mul (hg p)

private abbrev H := ↥Entire

private def evaluateEntire : R →+* H where
  toFun p := ⟨fun a ↦ MvPolynomial.eval a p,
    fun a ↦ AnalyticOnNhd.eval_mvPolynomial p a (Set.mem_univ _)⟩
  map_zero' := Subtype.ext (funext fun a ↦ map_zero (MvPolynomial.eval a))
  map_one' := Subtype.ext (funext fun a ↦ map_one (MvPolynomial.eval a))
  map_add' p q := Subtype.ext (funext fun a ↦ map_add (MvPolynomial.eval a) p q)
  map_mul' p q := Subtype.ext (funext fun a ↦ map_mul (MvPolynomial.eval a) p q)

private def atPoint (p : Fin 3 → ℂ) : H →+* ℂ :=
  (Pi.evalRingHom _ p).comp Entire.subtype

private abbrev ax := evaluateEntire Rx
private abbrev ay := evaluateEntire Ry
private abbrev az := evaluateEntire Rz

private def expRemainder : ℂ → ℂ :=
  dslope (dslope (fun t : ℂ ↦ 1 + t - Complex.exp t) 0) 0

private lemma diff_dslope (f : ℂ → ℂ) (hf : Differentiable ℂ f) :
    Differentiable ℂ (dslope f 0) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (by simp)).mpr
    hf.differentiableOn)

private lemma expRemainder_eq (t : ℂ) :
    t ^ 2 * expRemainder t = 1 + t - Complex.exp t := by
  let f : ℂ → ℂ := fun t ↦ 1 + t - Complex.exp t
  have hf : f 0 = 0 := by simp [f]
  have hfd : HasDerivAt f 0 0 := by
    simpa [f, Pi.sub_def] using (((hasDerivAt_id (0 : ℂ)).const_add (1 : ℂ)).sub
      (Complex.hasDerivAt_exp 0))
  have h₁ : dslope f 0 0 = 0 := by rw [dslope_same, hfd.deriv]
  have ha := sub_smul_dslope_of_zero hf t
  have hb := sub_smul_dslope_of_zero h₁ t
  change t ^ 2 * dslope (dslope f 0) 0 t = f t
  simp only [sub_zero, smul_eq_mul] at ha hb
  rw [pow_two, mul_assoc, hb, ha]

private def hexp : H :=
  ⟨fun t ↦ Complex.exp (ax.val t), fun t ↦ (ax.property t).cexp⟩

private def hinv : H :=
  ⟨fun t ↦ Complex.exp (- ax.val t), fun t ↦ (ax.property t).neg.cexp⟩

private lemma diff_expRemainder : Differentiable ℂ expRemainder := by
  exact diff_dslope _ (diff_dslope _
    (((differentiable_const (c := (1 : ℂ))).add differentiable_id).sub
      Complex.differentiable_exp))

private def hrem : H :=
  ⟨fun t ↦ expRemainder (ax.val t), fun t ↦
    (diff_expRemainder.analyticAt _).fun_comp (ax.property t)⟩

private lemma hrem_eq : ax ^ 2 * hrem = 1 + ax - hexp := by
  exact Subtype.ext (funext fun t ↦ expRemainder_eq (ax.val t))

private lemma hexp_inv : hinv * hexp = 1 := by
  apply Subtype.ext
  funext t
  change Complex.exp (-(ax.val t)) * Complex.exp (ax.val t) = 1
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private abbrev AR := analyticStructureSheaf I
private abbrev U := SheafOfModules.unit AR
private abbrev Free (k : ℕ) := SheafOfModules.free (R := AR) (Fin k)
private abbrev inj {k : ℕ} (i : Fin k) : U ⟶ Free k := SheafOfModules.ιFree i

private def sectionH (f : H) : U.sections :=
  PresheafOfModules.sectionsMk
    (fun V ↦ ⟨fun p ↦ f.val p.val.val, (ambientExtension I).sheafifyOf
      ⟨f.val, fun p ↦ f.property p.val.val, fun _ ↦ rfl⟩⟩)
    (by intros; rfl)

private def scalar : H →+ (U ⟶ U) where
  toFun f := U.unitHomEquiv.symm (sectionH f)
  map_zero' := by
    apply U.unitHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext1 V
    rfl
  map_add' f g := by
    apply U.unitHomEquiv.injective
    rw [Equiv.apply_symm_apply]
    ext1 V
    change (sectionH (f + g)).val V =
      (U.unitHomEquiv.symm (sectionH f) + U.unitHomEquiv.symm (sectionH g)).val.app V
        (1 : AR.obj.obj V)
    apply Subtype.ext
    funext p
    change f.val p.val.val + g.val p.val.val =
      1 * f.val p.val.val + 1 * g.val p.val.val
    simp only [one_mul]

private lemma scalar_app (f : H) (V : (Opens (TopCat.of (ComplexPoints I)))ᵒᵖ)
    (r : AR.obj.obj V) (p : V.unop) :
    ((scalar f).val.app V r).val p = r.val p * f.val p.val.val := rfl

private lemma scalar_one : scalar 1 = 𝟙 U := by
  apply U.unitHomEquiv.injective
  ext1 V
  change ((scalar 1).val.app V (1 : AR.obj.obj V) : AR.obj.obj V) = (1 : AR.obj.obj V)
  apply Subtype.ext
  funext p
  change (1 : ℂ) * 1 = 1
  exact one_mul 1

private lemma scalar_mul (a b : H) : scalar (a * b) = scalar a ≫ scalar b := by
  apply U.unitHomEquiv.injective
  ext1 V
  change ((scalar (a * b)).val.app V (1 : AR.obj.obj V) : AR.obj.obj V) =
    (scalar b).val.app V ((scalar a).val.app V (1 : AR.obj.obj V))
  apply Subtype.ext
  funext p
  change (1 : ℂ) * (a.val p.val.val * b.val p.val.val) =
    (1 * a.val p.val.val) * b.val p.val.val
  exact (mul_assoc _ _ _).symm

private def anMat {m r : ℕ} (M : Matrix (Fin m) (Fin r) H) : Free r ⟶ Free m :=
  (Free m).freeHomEquiv.symm
    (fun j ↦ (Free m).unitHomEquiv (∑ i, scalar (M i j) ≫ inj i))

private lemma anMat_col {m r : ℕ} (M : Matrix (Fin m) (Fin r) H) (j : Fin r) :
    inj j ≫ anMat M = ∑ i, scalar (M i j) ≫ inj i := by
  rw [← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
  simp [anMat]

private lemma free_hom_ext {k : ℕ} {M : SheafOfModules AR} {f g : Free k ⟶ M}
    (h : ∀ i : Fin k, inj i ≫ f = inj i ≫ g) : f = g :=
  Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan _) _ _ h

private lemma anMat_comp {m k r : ℕ} (B : Matrix (Fin k) (Fin r) H)
    (D : Matrix (Fin m) (Fin k) H) :
    anMat B ≫ anMat D = anMat (D * B) := by
  apply free_hom_ext
  intro j
  rw [← Category.assoc, anMat_col, anMat_col, Preadditive.sum_comp]
  calc
    _ = ∑ i : Fin k, ∑ l : Fin m, scalar (D l i * B i j) ≫ inj l := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Category.assoc, anMat_col, Preadditive.comp_sum]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Category.assoc, ← scalar_mul, mul_comm]
    _ = ∑ l : Fin m, ∑ i : Fin k, scalar (D l i * B i j) ≫ inj l := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Matrix.mul_apply, map_sum, Preadditive.sum_comp]

private lemma anMat_A : analyticModule I A = cokernel (anMat (A.map evaluateEntire)) := by
  rfl

private def anP {D : Type*} [CommRing D] (s t h d : D) : Matrix (Fin 2) (Fin 2) D :=
  let u := (1 + (1-s)*h)*(1+s) - h*(1-t)
  !![u*d, -u*d*h; t*d, -t*d*h]

private def anB {D : Type*} [CommRing D] (s t h d : D) : Matrix (Fin 4) (Fin 4) D :=
  let p := anP s t h d
  let q := 1 + (1-s)*h
  let l := d * (1+s-h*t)
  let k := d * (1-t-h*((1-s)*t))
  !![p 0 0, p 0 1, 0, 0; p 1 0, p 1 1, 0, 0; 0, 0, q*l, q*k; 0, 0, -h*l, -h*k]

private lemma anP_rel {D : Type*} [CommRing D] (z s t h d : D) :
    anP s t h d * rel z s t = rel z s t * anB s t h d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, anP, anB, rel] <;> ring

private lemma anP_idem {D : Type*} [CommRing D] (s t h d : D)
    (hu : d * (1+s-s^2*h) = 1) : anP s t h d * anP s t h d = anP s t h d := by
  let u := (1 + (1-s)*h)*(1+s) - h*(1-t)
  have hu' : d*(u-t*h) = 1 := by dsimp [u]; linear_combination hu
  change !![u*d, -u*d*h; t*d, -t*d*h] * !![u*d, -u*d*h; t*d, -t*d*h] = _
  have he : anP s t h d = !![u*d, -u*d*h; t*d, -t*d*h] := rfl
  rw [he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination u*d * hu'
  · linear_combination -u*d*h * hu'
  · linear_combination t*d * hu'
  · linear_combination -t*d*h * hu'

private abbrev Space := TopCat.of (ComplexPoints I)
private def origin : Space := ⟨0, by
  intro p hp
  have h : p = 0 := hp
  simp [h]⟩

local instance (V : Opens Space) : Decidable (origin ∈ V) := Classical.propDecidable _

private def pointRingC : Space.Sheaf CommRingCat :=
  skyscraperSheaf origin (CommRingCat.of ℂ)

private def localEval (V : (Opens Space)ᵒᵖ) (h : origin ∈ V.unop) :
    (analyticRingPresheaf I).obj V ⟶ CommRingCat.of ℂ :=
  CommRingCat.ofHom ((Pi.evalRingHom _ ⟨origin, h⟩).comp (holomorphicSections I V.unop).subtype)

private lemma pointRing_eq {V : (Opens Space)ᵒᵖ} (hv : origin ∈ V.unop) :
    pointRingC.obj.obj V = CommRingCat.of ℂ := if_pos hv

private def pointApp (V : (Opens Space)ᵒᵖ) :
    (analyticRingPresheaf I).obj V ⟶ pointRingC.obj.obj V :=
  if h : origin ∈ V.unop then localEval V h ≫ eqToHom (pointRing_eq h).symm
    else (isTerminalSkyscraperSheafObjObjOfNotMem h).from _

private lemma pointApp_pos {V : (Opens Space)ᵒᵖ} (h : origin ∈ V.unop) :
    pointApp V = localEval V h ≫ eqToHom (pointRing_eq h).symm := dif_pos h

private def pointEvalC :
    analyticRingPresheaf I ⟶ pointRingC.obj where
  app := pointApp
  naturality V W f := by
    by_cases hw : origin ∈ W.unop
    · have hv : origin ∈ V.unop := f.unop.le hw
      have hm : pointRingC.obj.map f = eqToHom ((pointRing_eq hv).trans (pointRing_eq hw).symm) :=
        dif_pos hw
      rw [pointApp_pos hw, pointApp_pos hv, hm, Category.assoc, eqToHom_trans, ← Category.assoc]
      exact congrArg (fun t ↦ t ≫ eqToHom (pointRing_eq hw).symm)
        (show (analyticRingPresheaf I).map f ≫ localEval W hw = localEval V hv from rfl)
    · exact (isTerminalSkyscraperSheafObjObjOfNotMem hw).hom_ext _ _

private abbrev pointRing := (sheafCompose _ (forget₂ CommRingCat RingCat)).obj pointRingC

private def pointEval : AR ⟶ pointRing :=
  (sheafCompose _ (forget₂ CommRingCat RingCat)).map ⟨pointEvalC⟩

private abbrev pointModule : SheafOfModules AR :=
  (SheafOfModules.restrictScalars pointEval).obj (SheafOfModules.unit pointRing)

private def pointMap : U ⟶ pointModule :=
  pointModule.unitHomEquiv.symm (PresheafOfModules.sectionsMk
    (fun V ↦ (1 : pointRing.obj.obj V))
    (fun V W f ↦ (pointRing.obj.map f).hom.map_one))

private lemma pointMap_app (V : (Opens Space)ᵒᵖ) (b : AR.obj.obj V) :
    pointMap.val.app V b = pointEval.hom.app V b := by
  change pointEval.hom.app V b * 1 = pointEval.hom.app V b
  exact mul_one _

private lemma point_comp {f g : H} (h : atPoint 0 f = atPoint 0 g) :
    scalar f ≫ pointMap = scalar g ≫ pointMap := by
  apply pointModule.unitHomEquiv.injective
  ext1 V
  let a : AR.obj.obj V := (scalar f).val.app V (1 : AR.obj.obj V)
  let b : AR.obj.obj V := (scalar g).val.app V (1 : AR.obj.obj V)
  change pointMap.val.app V a = pointMap.val.app V b
  refine (pointMap_app V a).trans (?_ : pointEval.hom.app V a = pointMap.val.app V b)
  refine Eq.trans (?_ : pointEval.hom.app V a = pointEval.hom.app V b) (pointMap_app V b).symm
  by_cases hv : origin ∈ V.unop
  · let fv : (analyticRingPresheaf I).obj V := (scalar f).val.app V (1 : AR.obj.obj V)
    let gv : (analyticRingPresheaf I).obj V := (scalar g).val.app V (1 : AR.obj.obj V)
    change pointApp V fv = pointApp V gv
    have he : localEval V hv fv = localEval V hv gv := by
      change ((scalar f).val.app V (1 : AR.obj.obj V)).val ⟨origin, hv⟩ =
        ((scalar g).val.app V (1 : AR.obj.obj V)).val ⟨origin, hv⟩
      change (1 : ℂ) * atPoint 0 f = 1 * atPoint 0 g
      exact congrArg (fun b : ℂ ↦ 1 * b) h
    rw [pointApp_pos hv]
    exact congrArg (fun b : ℂ ↦ (eqToHom (pointRing_eq hv).symm :
      CommRingCat.of ℂ ⟶ pointRingC.obj.obj V) b) he
  · have hT : IsTerminal (pointRingC.obj.obj V) :=
      isTerminalSkyscraperSheafObjObjOfNotMem hv
    exact @Subsingleton.elim (pointRingC.obj.obj V)
      (CommRingCat.subsingleton_of_isTerminal hT) _ _

private lemma pointMap_ne : pointMap ≠ 0 := by
  intro h
  let V : (Opens Space)ᵒᵖ := op ⊤
  have hv : origin ∈ V.unop := by simp [V]
  have he : (1 : pointRing.obj.obj V) = 0 := by
    have hh := congrArg (fun f : U ⟶ pointModule ↦
      (pointModule.unitHomEquiv f).val V) h
    change (pointModule.unitHomEquiv pointMap).val V =
      (pointModule.unitHomEquiv 0).val V at hh
    rw [pointMap, Equiv.apply_symm_apply] at hh
    exact hh
  have iso : pointRingC.obj.obj V = CommRingCat.of ℂ := if_pos hv
  have hh := congrArg (fun b : pointRingC.obj.obj V ↦ (eqToHom iso) b) he
  exact one_ne_zero (((eqToHom iso : pointRingC.obj.obj V ⟶ CommRingCat.of ℂ).hom.map_one).symm.trans
    (hh.trans (eqToHom iso : pointRingC.obj.obj V ⟶ CommRingCat.of ℂ).hom.map_zero))

private def pointProject (i : Fin 2) : Free 2 ⟶ pointModule :=
  Cofan.IsColimit.desc (SheafOfModules.isColimitFreeCofan _) (fun j ↦
    if j = i then pointMap else 0)

private lemma pointProject_col (i j : Fin 2) :
    inj j ≫ pointProject i = if j = i then pointMap else 0 := by
  exact Cofan.IsColimit.fac (SheafOfModules.isColimitFreeCofan _) _ _

private lemma anMat_point {k : ℕ} (L : Matrix (Fin 2) (Fin k) H) (i : Fin 2) (j : Fin k) :
    inj j ≫ anMat L ≫ pointProject i = scalar (L i j) ≫ pointMap := by
  rw [← Category.assoc, anMat_col, Preadditive.sum_comp]
  have hex (b : Fin 2) : (scalar (L b j) ≫ inj b) ≫ pointProject i =
      scalar (L b j) ≫ (if b = i then pointMap else 0) :=
    (Category.assoc _ _ _).trans (congrArg (fun q ↦ scalar (L b j) ≫ q) (pointProject_col i b))
  calc
    _ = ∑ b : Fin 2, scalar (L b j) ≫ (if b = i then pointMap else 0) :=
      Finset.sum_congr rfl (fun b _ ↦ hex b)
    _ = _ := by
      rw [Finset.sum_eq_single i]
      · exact congrArg (fun q ↦ scalar (L i j) ≫ q) (if_pos rfl)
      · intro b _ hb
        exact (congrArg (fun q ↦ scalar (L b j) ≫ q) (if_neg hb)).trans Limits.comp_zero
      · intro hi
        exact (hi (Finset.mem_univ i)).elim

private lemma atPoint_coord (i : Fin 3) : atPoint 0 (evaluateEntire (MvPolynomial.X i)) = 0 := by
  change MvPolynomial.eval (0 : Fin 3 → ℂ) (MvPolynomial.X i) = _
  simp

private def analyticA := anMat (A.map evaluateEntire)
private def analyticP := anP ax ay hrem hinv

private lemma analyticA_matrix : A.map evaluateEntire = rel az ax ay := map_rel _ .. 

private lemma analyticA_point (i : Fin 2) : analyticA ≫ pointProject i = 0 := by
  apply free_hom_ext
  intro j
  rw [analyticA, anMat_point, Limits.comp_zero]
  have he : atPoint 0 ((A.map evaluateEntire) i j) = atPoint 0 0 := by
    rw [analyticA_matrix, rel_smul]
    change atPoint 0 (az * (rel₁ az ax ay) i j) = _
    rw [map_mul, atPoint_coord, zero_mul, map_zero]
  simpa using point_comp he

set_option maxHeartbeats 600000 in
private lemma analytic_not_indecomposable : ¬ Indecomposable (analyticModule I A) := by
  change ¬ Indecomposable (cokernel analyticA)
  have hP : analyticP * analyticP = analyticP := by
    apply anP_idem
    have he : 1 + ax - ax ^ 2 * hrem = hexp := by rw [hrem_eq]; abel
    rw [he, hexp_inv]
  let b := anMat (anB ax ay hrem hinv)
  have hcomm : analyticA ≫ anMat analyticP = b ≫ analyticA := by
    dsimp only [analyticA, b, analyticP]
    rw [anMat_comp, anMat_comp, analyticA_matrix, anP_rel]
  let p : cokernel analyticA ⟶ cokernel analyticA :=
    cokernel.map analyticA analyticA b (anMat analyticP) hcomm
  have hπ : cokernel.π analyticA ≫ p = anMat analyticP ≫ cokernel.π analyticA := by
    simp [p]
  have hp : p ≫ p = p := by
    apply (cancel_epi (cokernel.π analyticA)).mp
    rw [← Category.assoc, hπ, Category.assoc, hπ, ← Category.assoc, anMat_comp, hP]
  let test (i : Fin 2) := cokernel.desc analyticA (pointProject i) (analyticA_point i)
  have ht (i : Fin 2) : cokernel.π analyticA ≫ test i = pointProject i := by simp [test]
  have hd (i : Fin 2) :
      inj i ≫ cokernel.π analyticA ≫ p ≫ test i = scalar (analyticP i i) ≫ pointMap := by
    rw [← Category.assoc (cokernel.π analyticA), hπ, Category.assoc, ht, anMat_point]
  have h00 : atPoint 0 (analyticP 0 0) = atPoint 0 1 := by
    have hi : atPoint 0 hinv = 1 := by
      change Complex.exp (- MvPolynomial.eval (0 : Fin 3 → ℂ) Rx) = 1
      simp
    simp [analyticP, anP, map_mul, map_add, map_sub, atPoint_coord, hi]
  have h11 : atPoint 0 (analyticP 1 1) = atPoint 0 0 := by
    simp [analyticP, anP, atPoint_coord]
  apply not_indecomposable_of_endo p hp
  · intro hz
    have he := hd 0
    rw [point_comp h00, scalar_one, Category.id_comp, hz] at he
    exact pointMap_ne (by simpa using he.symm)
  · intro hz
    have he := hd 1
    rw [point_comp h11, map_zero, Limits.zero_comp, hz] at he
    have hcol := pointProject_col (1 : Fin 2) 1
    rw [if_pos rfl] at hcol
    exact pointMap_ne (hcol.symm.trans (by simpa only [Category.id_comp, ht] using he))

end

end OMA.Counterexample365794

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365794.main) := by
  intro h
  have ha := h 3 2 4 OMA.Counterexample365794.I OMA.Counterexample365794.A
    Ideal.isPrime_bot OMA.Counterexample365794.algebraic_indecomposable
  exact OMA.Counterexample365794.analytic_not_indecomposable ha
