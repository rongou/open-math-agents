import OMAStatements.S_mo_272700

open OMA.S_mo_272700

namespace OMA.P_mo_272700

universe u

open MvPolynomial

-- Coordinates on P^2 over a commutative ring R
noncomputable abbrev xVar (R : Type u) [CommRing R] : Coordinates 2 R := X (0 : Fin 3)
noncomputable abbrev yVar (R : Type u) [CommRing R] : Coordinates 2 R := X (1 : Fin 3)
noncomputable abbrev zVar (R : Type u) [CommRing R] : Coordinates 2 R := X (2 : Fin 3)

-- Homogeneous evaluation homomorphism at (u, v, 1) into R[T]
noncomputable def ptHom (R : Type u) [CommRing R] (u v : R) :
    Coordinates 2 R →ₐ[R] Polynomial R :=
  MvPolynomial.aeval ![Polynomial.C u * Polynomial.X, Polynomial.C v * Polynomial.X, Polynomial.X]

-- The homogeneous ideal of the three points (0,0,1), (1,0,1), (2,a,1)
noncomputable def ptIdeal (R : Type u) [CommRing R] (a : R) : Ideal (Coordinates 2 R) :=
  RingHom.ker (ptHom R 0 0).toRingHom ⊓
  RingHom.ker (ptHom R 1 0).toRingHom ⊓
  RingHom.ker (ptHom R 2 a).toRingHom

-- Helper: weight 1 and degree on Fin 3 →₀ ℕ
lemma weight_one_eq_sum (s : Fin 3 →₀ ℕ) :
    Finsupp.weight (1 : Fin 3 → ℕ) s = s 0 + s 1 + s 2 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  simp [Fin.sum_univ_three]

lemma degree_eq_sum (s : Fin 3 →₀ ℕ) : s.degree = s 0 + s 1 + s 2 := by
  change (s.sum fun _ c => c) = s 0 + s 1 + s 2
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]

lemma isHomogeneous_component_self {R : Type u} [CommRing R] {f : Coordinates 2 R} {d : ℕ}
    (hf : f.IsHomogeneous d) : homogeneousComponent d f = f := by
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · symm; by_contra hne
    have := hf hne
    rw [degree_eq_sum, ← weight_one_eq_sum] at h
    exact h this

lemma decompose_eq_homogeneousComponent {R : Type u} [CommRing R] (f : Coordinates 2 R) (d : ℕ) :
    (DirectSum.decompose (Grading 2 R) f d : Coordinates 2 R) = homogeneousComponent d f := by
  classical
  have hsum := (DirectSum.sum_support_decompose (Grading 2 R) f).symm
  conv_rhs => rw [hsum, map_sum]
  have hterm : ∀ i ∈ (DirectSum.decompose (Grading 2 R) f).support,
      homogeneousComponent d (DirectSum.decompose (Grading 2 R) f i : Coordinates 2 R) =
        if i = d then (DirectSum.decompose (Grading 2 R) f d : Coordinates 2 R) else 0 := by
    intro i _
    have hi : ((DirectSum.decompose (Grading 2 R) f i : Coordinates 2 R)).IsHomogeneous i :=
      (DirectSum.decompose (Grading 2 R) f i).2
    split_ifs with h
    · subst h; exact isHomogeneous_component_self hi
    · exact homogeneousComponent_eq_zero' d _ fun s hs => by
        have := hi (MvPolynomial.mem_support_iff.mp hs)
        rw [degree_eq_sum, ← weight_one_eq_sum, this]
        exact h
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · simp at hmem
    rw [hmem]
    rfl

-- Helper: ptHom applied to a monomial
lemma ptHom_monomial {R : Type u} [CommRing R] (u v : R) (s : Fin 3 →₀ ℕ) (r : R) :
    ptHom R u v (monomial s r) =
      Polynomial.monomial (s 0 + s 1 + s 2) (r * u ^ s 0 * v ^ s 1) := by
  rw [ptHom, aeval_monomial, Polynomial.algebraMap_eq,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_mul, pow_add]
  ring

-- Helper: ptHom applied to a homogeneous polynomial of degree d
lemma ptHom_of_isHomogeneous {R : Type u} [CommRing R] (u v : R) {f : Coordinates 2 R} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    ptHom R u v f = Polynomial.monomial d (MvPolynomial.eval ![u, v, 1] f) := by
  rw [f.as_sum, map_sum, map_sum]
  have hsum : ∀ s ∈ f.support,
      ptHom R u v (monomial s (coeff s f)) =
        Polynomial.monomial d (MvPolynomial.eval ![u, v, 1] (monomial s (coeff s f))) := by
    intro s hs
    have hdeg : s 0 + s 1 + s 2 = d := by
      rw [← weight_one_eq_sum]; exact hf (MvPolynomial.mem_support_iff.mp hs)
    rw [ptHom_monomial, hdeg, eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, one_pow, mul_one, mul_assoc]
  rw [Finset.sum_congr rfl hsum]
  induction f.support using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp

lemma ptHom_coeff {R : Type u} [CommRing R] (u v : R) (f : Coordinates 2 R) (d : ℕ) :
    (ptHom R u v f).coeff d = MvPolynomial.eval ![u, v, 1] (homogeneousComponent d f) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  rw [map_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (f.totalDegree + 1),
      (ptHom R u v (homogeneousComponent i f)).coeff d =
        if i = d then MvPolynomial.eval ![u, v, 1] (homogeneousComponent d f) else 0 := by
    intro i _
    rw [ptHom_of_isHomogeneous u v (homogeneousComponent_isHomogeneous i f), Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hd
  · rfl
  · symm
    have hgt : f.totalDegree < d := by
      simp only [Finset.mem_range] at hd
      omega
    have hzero : homogeneousComponent d f = 0 := by
      ext s
      rw [coeff_homogeneousComponent, coeff_zero]
      split_ifs with hs
      · by_contra hne
        have hle : s.degree ≤ f.totalDegree :=
          Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ n => n)
            (MvPolynomial.mem_support_iff.mpr hne)
        omega
      · rfl
    rw [hzero, map_zero]

lemma mem_ker_ptHom_iff {R : Type u} [CommRing R] (u v : R) (f : Coordinates 2 R) :
    f ∈ RingHom.ker (ptHom R u v).toRingHom ↔
      ∀ d : ℕ, MvPolynomial.eval ![u, v, 1] (homogeneousComponent d f) = 0 := by
  change ptHom R u v f = 0 ↔ _
  rw [Polynomial.ext_iff]
  simp only [Polynomial.coeff_zero, ptHom_coeff]

lemma ker_ptHom_isHomogeneous {R : Type u} [CommRing R] (u v : R) :
    (RingHom.ker (ptHom R u v).toRingHom).IsHomogeneous (Grading 2 R) := by
  intro d f hf
  rw [mem_ker_ptHom_iff] at hf ⊢
  intro n
  have hcomp : homogeneousComponent n (DirectSum.decompose (Grading 2 R) f d : Coordinates 2 R) =
      if n = d then homogeneousComponent d f else 0 := by
    rw [decompose_eq_homogeneousComponent]
    split_ifs with h
    · subst h
      exact isHomogeneous_component_self (homogeneousComponent_isHomogeneous n f)
    · exact homogeneousComponent_eq_zero' n _ fun s hs => by
        rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hs
        split_ifs at hs with hsd
        · exact hsd.symm ▸ Ne.symm h
        · exact absurd rfl hs
  rw [hcomp]
  split_ifs
  · exact hf d
  · simp

lemma ptIdeal_isHomogeneous (R : Type u) [CommRing R] (a : R) :
    (ptIdeal R a).IsHomogeneous (Grading 2 R) := by
  intro d f hf
  exact ⟨⟨ker_ptHom_isHomogeneous 0 0 d hf.1.1, ker_ptHom_isHomogeneous 1 0 d hf.1.2⟩,
    ker_ptHom_isHomogeneous 2 a d hf.2⟩

lemma mem_ptIdeal_of_isHomogeneous {R : Type u} [CommRing R] {a : R} {f : Coordinates 2 R} {d : ℕ}
    (hf : f.IsHomogeneous d) :
    f ∈ ptIdeal R a ↔
      MvPolynomial.eval ![0, 0, 1] f = 0 ∧
      MvPolynomial.eval ![1, 0, 1] f = 0 ∧
      MvPolynomial.eval ![2, a, 1] f = 0 := by
  simp only [ptIdeal, Ideal.mem_inf, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, ptHom_of_isHomogeneous _ _ hf, Polynomial.monomial_eq_zero_iff]
  tauto

lemma homogeneousComponent_mem_ptIdeal {R : Type u} [CommRing R] {a : R}
    {f : Coordinates 2 R} (hf : f ∈ ptIdeal R a) (d : ℕ) :
    homogeneousComponent d f ∈ ptIdeal R a := by
  rw [mem_ptIdeal_of_isHomogeneous (homogeneousComponent_isHomogeneous d f)]
  exact ⟨(mem_ker_ptHom_iff 0 0 f).mp hf.1.1 d,
         (mem_ker_ptHom_iff 1 0 f).mp hf.1.2 d,
         (mem_ker_ptHom_iff 2 a f).mp hf.2 d⟩

lemma ptIdeal_isSaturated (k : Type u) [Field k] (c : k) :
    IsSaturated (N := 2) (ptIdeal k c) := by
  intro f hf
  obtain ⟨m, hm⟩ := hf 2
  have hker : ∀ u v : k, zVar k ^ m * f ∈ RingHom.ker (ptHom k u v).toRingHom →
      f ∈ RingHom.ker (ptHom k u v).toRingHom := by
    intro u v h
    change ptHom k u v f = 0
    change ptHom k u v (X 2 ^ m * f) = 0 at h
    rw [map_mul, map_pow] at h
    have hz : ptHom k u v (X 2) = Polynomial.X := by simp [ptHom]
    rw [hz] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m Polynomial.X_ne_zero)
  exact ⟨⟨hker 0 0 hm.1.1, hker 1 0 hm.1.2⟩, hker 2 c hm.2⟩

-- Hilbert polynomial of ptIdeal k c is constant 3 (for char k = 0)
lemma ptIdeal_hasHilbertPolynomial (k : Type u) [Field k] [CharZero k] (c : k) :
    HasHilbertPolynomial (N := 2) (ptIdeal k c) (Polynomial.C 3) := by
  use 2
  intro d hd
  rw [Polynomial.eval_C]
  let ev : Grading 2 k d →ₗ[k] (Fin 3 → k) :=
    { toFun := fun f => ![MvPolynomial.eval ![0, 0, 1] f.1,
                          MvPolynomial.eval ![1, 0, 1] f.1,
                          MvPolynomial.eval ![2, c, 1] f.1]
      map_add' := fun f g => by ext i; fin_cases i <;> simp
      map_smul' := fun r f => by ext i; fin_cases i <;> simp }
  let q : Grading 2 k d →ₗ[k] (Coordinates 2 k ⧸ ptIdeal k c) :=
    (Ideal.Quotient.mkₐ k (ptIdeal k c)).toLinearMap.domRestrict (Grading 2 k d)
  have hrange_q : LinearMap.range q =
      (Grading 2 k d).map (Ideal.Quotient.mkₐ k (ptIdeal k c)).toLinearMap := by
    ext x
    simp [q, Submodule.mem_map]
  have hker : LinearMap.ker q = LinearMap.ker ev := by
    ext f
    simp only [LinearMap.mem_ker, q, ev, LinearMap.domRestrict_apply, AlgHom.toLinearMap_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, LinearMap.coe_mk, AddHom.coe_mk]
    rw [mem_ptIdeal_of_isHomogeneous f.2]
    constructor
    · intro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> assumption
    · intro h
      exact ⟨by simpa using congr_fun h 0, by simpa using congr_fun h 1,
        by simpa using congr_fun h 2⟩
  have hsurj : Function.Surjective ev := by
    intro w
    let x := xVar k
    let z := zVar k
    let f : Coordinates 2 k :=
      z ^ (d - 2) * (C (w 0 / 2) * (x - z) * (x - 2 * z) -
        C (w 1) * x * (x - 2 * z) + C (w 2 / 2) * x * (x - z))
    have hx : x.IsHomogeneous 1 := isHomogeneous_X k (0 : Fin 3)
    have hz : z.IsHomogeneous 1 := isHomogeneous_X k (2 : Fin 3)
    have hxz : (x - z).IsHomogeneous 1 := hx.sub hz
    have hx2z : (x - 2 * z).IsHomogeneous 1 := by
      simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2)
    have h1 : (C (w 0 / 2) * (x - z) * (x - 2 * z)).IsHomogeneous 2 := by
      have := (IsHomogeneous.C_mul hxz (w 0 / 2)).mul hx2z
      simpa [mul_assoc] using this
    have h2 : (C (w 1) * x * (x - 2 * z)).IsHomogeneous 2 := by
      have := (IsHomogeneous.C_mul hx (w 1)).mul hx2z
      simpa [mul_assoc] using this
    have h3 : (C (w 2 / 2) * x * (x - z)).IsHomogeneous 2 := by
      have := (IsHomogeneous.C_mul hx (w 2 / 2)).mul hxz
      simpa [mul_assoc] using this
    have hf : f.IsHomogeneous d := by
      have hzd : (z ^ (d - 2)).IsHomogeneous (d - 2) := by simpa using hz.pow (d - 2)
      have hprod := hzd.mul ((h1.sub h2).add h3)
      have hadd : d - 2 + 2 = d := Nat.sub_add_cancel hd
      rwa [hadd] at hprod
    refine ⟨⟨f, hf⟩, ?_⟩
    ext i
    fin_cases i <;> simp [ev, f, x, z, xVar, zVar] <;> ring
  have heq : LinearMap.range q ≃ₗ[k] (Fin 3 → k) :=
    (LinearMap.quotKerEquivRange q).symm.trans
      ((Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective ev hsurj))
  rw [← hrange_q, heq.finrank_eq, Module.finrank_fin_fun]
  norm_num

noncomputable def mkHilbertPoint (k : Type u) [Field k] [CharZero k] (c : k) :
    HilbertPoint 2 k (Polynomial.C 3) where
  ideal := ptIdeal k c
  homogeneous := ptIdeal_isHomogeneous k c
  saturated := ptIdeal_isSaturated k c
  hilbertPolynomial := ptIdeal_hasHilbertPolynomial k c

-- Helper: chart map for chartIdeal
noncomputable def chartHom {A : Type u} [CommRing A] (i : Fin 3) :
    Coordinates 2 A →+* MvPolynomial {j : Fin 3 // j ≠ i} A :=
  MvPolynomial.eval₂Hom MvPolynomial.C
    (fun j => if h : j = i then 1 else MvPolynomial.X ⟨j, h⟩)

lemma chartIdeal_eq_map {A : Type u} [CommRing A] (I : Ideal (Coordinates 2 A)) (i : Fin 3) :
    chartIdeal (N := 2) I i = I.map (chartHom i) := rfl

lemma chartHom_comp_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (i : Fin 3) :
    (chartHom i).comp (MvPolynomial.map φ) =
      (MvPolynomial.map φ).comp (chartHom i) := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [chartHom]
  · intro j
    simp only [RingHom.comp_apply, MvPolynomial.map_X, chartHom, eval₂Hom_X']
    split_ifs <;> simp

lemma chartIdeal_map {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    (I : Ideal (Coordinates 2 A)) (i : Fin 3) :
    chartIdeal (N := 2) (I.map (MvPolynomial.map φ)) i =
      (chartIdeal (N := 2) I i).map (MvPolynomial.map φ) := by
  simp only [chartIdeal_eq_map, Ideal.map_map, chartHom_comp_map]

-- Explicit chart ideals over any k-algebra R (where char k = 0)
section Charts

variable {k R : Type u} [Field k] [CharZero k] [CommRing R] [Algebra k R]

-- Chart i = 2 (z = 1)
noncomputable abbrev x2 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 2} R :=
  X ⟨0, by decide⟩
noncomputable abbrev y2 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 2} R :=
  X ⟨1, by decide⟩

noncomputable def chart2Gen1 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 2} R :=
  x2 R * (x2 R - 1) * (x2 R - 2)

noncomputable def chart2Gen2 (k R : Type u) [Field k] [CommRing R] [Algebra k R] (a : R) :
    MvPolynomial {j : Fin 3 // j ≠ 2} R :=
  y2 R - C (algebraMap k R (2⁻¹ : k) * a) * x2 R * (x2 R - 1)

noncomputable def chart2Eval (R : Type u) [CommRing R] (a : R) :
    MvPolynomial {j : Fin 3 // j ≠ 2} R →ₐ[R] (Fin 3 → R) :=
  MvPolynomial.aeval fun j =>
    match j.1 with
    | 0 => ![0, 1, 2]
    | 1 => ![0, 0, a]
    | 2 => 0

lemma chart2Eval_comp_chartHom (a : R) (f : Coordinates 2 R) (hf : f ∈ ptIdeal R a) :
    chart2Eval R a (chartHom 2 f) = 0 := by
  rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hfd : homogeneousComponent d f ∈ ptIdeal R a := homogeneousComponent_mem_ptIdeal hf d
  rw [mem_ptIdeal_of_isHomogeneous (homogeneousComponent_isHomogeneous d f)] at hfd
  have hev : ∀ (idx : Fin 3),
      chart2Eval R a (chartHom 2 (homogeneousComponent d f)) idx =
        MvPolynomial.eval (![![0, 0, 1], ![1, 0, 1], ![2, a, 1]] idx)
          (homogeneousComponent d f) := by
    intro idx
    have hcomp : ((Pi.evalAlgHom R (fun _ : Fin 3 => R) idx).toRingHom.comp
        (chart2Eval R a).toRingHom).comp (chartHom 2) =
        MvPolynomial.eval (![![0, 0, 1], ![1, 0, 1], ![2, a, 1]] idx) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [chartHom, chart2Eval]
      · intro j; fin_cases j <;> fin_cases idx <;> simp [chartHom, chart2Eval]
    exact RingHom.congr_fun hcomp (homogeneousComponent d f)
  ext idx
  rw [hev idx]
  fin_cases idx
  · exact hfd.1
  · exact hfd.2.1
  · exact hfd.2.2

lemma chartIdeal_two_eq (a : R) :
    chartIdeal (N := 2) (ptIdeal R a) 2 = Ideal.span {chart2Gen1 R, chart2Gen2 k R a} := by
  let I₂ : Ideal (MvPolynomial {j : Fin 3 // j ≠ 2} R) :=
    Ideal.span {chart2Gen1 R, chart2Gen2 k R a}
  apply le_antisymm
  · rw [chartIdeal_eq_map, Ideal.map_le_iff_le_comap]
    intro f hf
    have hev : chart2Eval R a (chartHom 2 f) = 0 := chart2Eval_comp_chartHom a f hf
    change chartHom 2 f ∈ I₂
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    let Q := MvPolynomial {j : Fin 3 // j ≠ 2} R ⧸ I₂
    let mk := Ideal.Quotient.mkₐ R I₂
    let half : R := algebraMap k R (2⁻¹ : k)
    have h2half : (2 : R) * half = 1 := by
      have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
      rw [this, ← map_mul]
      norm_num
    have hsub_y : mk (y2 R) = algebraMap R Q (half * a) * mk (x2 R) * (mk (x2 R) - 1) := by
      have hmem : chart2Gen2 k R a ∈ I₂ := Ideal.subset_span (by simp)
      have h0 : mk (chart2Gen2 k R a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simp only [chart2Gen2, map_sub, map_mul, map_one, MvPolynomial.C_eq_algebraMap,
        AlgHom.commutes] at h0
      rw [← map_mul] at h0
      exact sub_eq_zero.mp h0
    let sub : MvPolynomial {j : Fin 3 // j ≠ 2} R →ₐ[R] Polynomial R :=
      MvPolynomial.aeval fun j =>
        match j.1 with
        | 0 => Polynomial.X
        | 1 => Polynomial.C (half * a) * Polynomial.X * (Polynomial.X - 1)
        | 2 => 0
    have hmk_sub : ∀ g, mk g = Polynomial.aeval (mk (x2 R)) (sub g) := by
      have h1 : mk = (Polynomial.aeval (mk (x2 R))).comp sub := by
        apply MvPolynomial.algHom_ext
        intro j
        rcases j with ⟨j, hj⟩
        fin_cases j
        · simp [sub, x2]
        · simp [sub, hsub_y, half]; rfl
        · exact absurd rfl hj
      intro g
      exact AlgHom.congr_fun h1 g
    let p : Polynomial R := sub (chartHom 2 f)
    have hp_eval : ∀ r : R, Polynomial.eval r p =
        MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
          match j.1 with | 0 => r | 1 => half * a * r * (r - 1) | 2 => 0) (chartHom 2 f) := by
      intro r
      have hcomp : (Polynomial.evalRingHom r).comp sub.toRingHom =
          MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
            match j.1 with | 0 => r | 1 => half * a * r * (r - 1) | 2 => 0) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [sub]
        · intro j; rcases j with ⟨j, hj⟩; fin_cases j <;> simp [sub]
      exact RingHom.congr_fun hcomp (chartHom 2 f)
    have hev_idx : ∀ (idx : Fin 3), (chart2Eval R a (chartHom 2 f)) idx =
        MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
          match j.1 with | 0 => ![0, 1, 2] idx | 1 => ![0, 0, a] idx | 2 => 0) (chartHom 2 f) := by
      intro idx
      have hc : (Pi.evalAlgHom R (fun _ : Fin 3 => R) idx).toRingHom.comp (chart2Eval R a).toRingHom =
          MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
            match j.1 with | 0 => ![0, 1, 2] idx | 1 => ![0, 0, a] idx | 2 => 0) := by
        apply MvPolynomial.ringHom_ext
        · intro c; simp [chart2Eval]
        · intro j; rcases j with ⟨j, hj⟩; fin_cases j
          · simp [chart2Eval]
          · simp [chart2Eval]
          · exact absurd rfl hj
      exact RingHom.congr_fun hc (chartHom 2 f)
    have hp0 : p.IsRoot 0 := by
      change Polynomial.eval 0 p = 0
      rw [hp_eval]
      have h0 := hev_idx 0 ▸ congr_fun hev 0
      simpa using h0
    have hp1 : p.IsRoot 1 := by
      change Polynomial.eval 1 p = 0
      rw [hp_eval]
      have h1 := hev_idx 1 ▸ congr_fun hev 1
      simpa using h1
    have hp2 : p.IsRoot 2 := by
      change Polynomial.eval 2 p = 0
      rw [hp_eval]
      have hcalc : half * a * 2 * (2 - 1 : R) = a := by
        calc half * a * 2 * (2 - 1 : R) = (2 * half) * a := by ring
          _ = 1 * a := by rw [h2half]
          _ = a := one_mul a
      have h2 := hev_idx 2 ▸ congr_fun hev 2
      simpa [hcalc] using h2
    obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
    have hq1_root : q1.IsRoot 1 := by
      have h := hp1
      rw [Polynomial.IsRoot, hq1, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h
      simpa using h
    obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
    have hq2_root : q2.IsRoot 2 := by
      have h := hp2
      rw [Polynomial.IsRoot, hq1, hq2, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C] at h
      have h' : (2 : R) * q2.eval 2 = 0 := by
        calc (2 : R) * q2.eval 2 = (2 - 0) * ((2 - 1) * q2.eval 2) := by ring
          _ = 0 := h
      calc q2.eval 2 = 1 * q2.eval 2 := (one_mul _).symm
        _ = (half * 2) * q2.eval 2 := by rw [mul_comm half 2, h2half]
        _ = half * (2 * q2.eval 2) := by ring
        _ = 0 := by rw [h', mul_zero]
    obtain ⟨q3, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_root
    have hp_fac : p = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * q3 := by
      rw [hq1, hq2, hq3]
      simp only [map_zero, sub_zero, map_one, map_ofNat]
      ring
    change mk (chartHom 2 f) = 0
    rw [hmk_sub]
    change Polynomial.aeval (mk (x2 R)) p = 0
    rw [hp_fac]
    have hgen1 : mk (x2 R) * (mk (x2 R) - 1) * (mk (x2 R) - 2) = 0 := by
      have hmem : chart2Gen1 R ∈ I₂ := Ideal.subset_span (by simp)
      have h0 : mk (chart2Gen1 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      simpa [chart2Gen1, map_ofNat] using h0
    simp [hgen1, map_ofNat]
  · rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · let f1 : Coordinates 2 R := xVar R * (xVar R - zVar R) * (xVar R - 2 * zVar R)
      have hf1_hom : f1.IsHomogeneous 3 := by
        have hx : (xVar R).IsHomogeneous 1 := isHomogeneous_X R 0
        have hz : (zVar R).IsHomogeneous 1 := isHomogeneous_X R 2
        have h1 : (xVar R - zVar R).IsHomogeneous 1 := hx.sub hz
        have h2 : (xVar R - 2 * zVar R).IsHomogeneous 1 := by
          simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2)
        simpa [f1, mul_assoc] using (hx.mul h1).mul h2
      have hf1_mem : f1 ∈ ptIdeal R a := by
        rw [mem_ptIdeal_of_isHomogeneous hf1_hom]
        simp [f1, xVar, zVar]
      have hf1_img : chartHom 2 f1 = chart2Gen1 R := by
        simp [f1, chartHom, chart2Gen1, x2, xVar, zVar, map_ofNat]
      rw [← hf1_img]
      exact Ideal.mem_map_of_mem _ hf1_mem
    · let half : R := algebraMap k R (2⁻¹ : k)
      have h2half : (2 : R) * half = 1 := by
        have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
        rw [this, ← map_mul]; norm_num
      let f2 : Coordinates 2 R := yVar R * zVar R - C (half * a) * xVar R * (xVar R - zVar R)
      have hf2_hom : f2.IsHomogeneous 2 := by
        have hx : (xVar R).IsHomogeneous 1 := isHomogeneous_X R 0
        have hy : (yVar R).IsHomogeneous 1 := isHomogeneous_X R 1
        have hz : (zVar R).IsHomogeneous 1 := isHomogeneous_X R 2
        have h1 : (yVar R * zVar R).IsHomogeneous 2 := hy.mul hz
        have h2 : (C (half * a) * xVar R * (xVar R - zVar R)).IsHomogeneous 2 := by
          simpa [mul_assoc] using (IsHomogeneous.C_mul hx (half * a)).mul (hx.sub hz)
        exact h1.sub h2
      have hf2_mem : f2 ∈ ptIdeal R a := by
        rw [mem_ptIdeal_of_isHomogeneous hf2_hom]
        refine ⟨by simp [f2, xVar, yVar, zVar], by simp [f2, xVar, yVar, zVar], ?_⟩
        simp only [f2, xVar, yVar, zVar, map_sub, map_mul, eval_X, eval_C,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons]
        calc a * 1 - half * a * 2 * (2 - 1) = a - (2 * half) * a := by ring
          _ = a - 1 * a := by rw [h2half]
          _ = 0 := by ring
      have hf2_img : chartHom 2 f2 = chart2Gen2 k R a := by
        simp [f2, chartHom, chart2Gen2, x2, y2, xVar, yVar, zVar, half]
      rw [← hf2_img]
      exact Ideal.mem_map_of_mem _ hf2_mem

noncomputable def chart2Equiv (a : R) :
    (MvPolynomial {j : Fin 3 // j ≠ 2} R ⧸ chartIdeal (N := 2) (ptIdeal R a) 2) ≃ₐ[R]
      (Fin 3 → R) := by
  have hker : RingHom.ker (chart2Eval R a).toRingHom = chartIdeal (N := 2) (ptIdeal R a) 2 := by
    apply le_antisymm
    · rw [chartIdeal_two_eq (k := k) a]
      intro g hg
      have hmem : g ∈ Ideal.span {chart2Gen1 R, chart2Gen2 k R a} := by
        -- Use same reduction as chartIdeal_two_eq via homogenization? No, directly!
        -- Wait: chart2Eval R a g = 0 means g vanishes at (0,0), (1,0), (2,a)
        -- Homogenize g to degree d to get f in ptIdeal R a with chartHom 2 f = g!
        -- Even simpler: repeat the 5-line polynomial division!
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        let I₂ : Ideal (MvPolynomial {j : Fin 3 // j ≠ 2} R) :=
          Ideal.span {chart2Gen1 R, chart2Gen2 k R a}
        let mk := Ideal.Quotient.mkₐ R I₂
        let half : R := algebraMap k R (2⁻¹ : k)
        have h2half : (2 : R) * half = 1 := by
          have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
          rw [this, ← map_mul]; norm_num
        have hsub_y : mk (y2 R) = algebraMap R (MvPolynomial {j : Fin 3 // j ≠ 2} R ⧸ I₂) (half * a) *
            mk (x2 R) * (mk (x2 R) - 1) := by
          have hmem : chart2Gen2 k R a ∈ I₂ := Ideal.subset_span (by simp)
          have h0 : mk (chart2Gen2 k R a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          simp only [chart2Gen2, map_sub, map_mul, map_one, MvPolynomial.C_eq_algebraMap,
            AlgHom.commutes] at h0
          rw [← map_mul] at h0
          exact sub_eq_zero.mp h0
        let sub : MvPolynomial {j : Fin 3 // j ≠ 2} R →ₐ[R] Polynomial R :=
          MvPolynomial.aeval fun j =>
            match j.1 with
            | 0 => Polynomial.X
            | 1 => Polynomial.C (half * a) * Polynomial.X * (Polynomial.X - 1)
            | 2 => 0
        have hmk_sub : mk g = Polynomial.aeval (mk (x2 R)) (sub g) := by
          have h1 : mk = (Polynomial.aeval (mk (x2 R))).comp sub := by
            apply MvPolynomial.algHom_ext
            intro j; rcases j with ⟨j, hj⟩; fin_cases j
            · simp [sub, x2]
            · simp [sub, hsub_y, half]
            · exact absurd rfl hj
          exact AlgHom.congr_fun h1 g
        let p : Polynomial R := sub g
        have hp_eval : ∀ r : R, Polynomial.eval r p =
            MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
              match j.1 with | 0 => r | 1 => half * a * r * (r - 1) | 2 => 0) g := by
          intro r
          have hcomp : (Polynomial.evalRingHom r).comp sub.toRingHom =
              MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
                match j.1 with | 0 => r | 1 => half * a * r * (r - 1) | 2 => 0) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [sub]
            · intro j; rcases j with ⟨j, hj⟩; fin_cases j <;> simp [sub]
          exact RingHom.congr_fun hcomp g
        have hev : chart2Eval R a g = 0 := hg
        have hev_idx : ∀ (idx : Fin 3), (chart2Eval R a g) idx =
            MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
              match j.1 with | 0 => ![0, 1, 2] idx | 1 => ![0, 0, a] idx | 2 => 0) g := by
          intro idx
          have hc : (Pi.evalAlgHom R (fun _ : Fin 3 => R) idx).toRingHom.comp (chart2Eval R a).toRingHom =
              MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 2} =>
                match j.1 with | 0 => ![0, 1, 2] idx | 1 => ![0, 0, a] idx | 2 => 0) := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [chart2Eval]
            · intro j; rcases j with ⟨j, hj⟩; fin_cases j
              · simp [chart2Eval]
              · simp [chart2Eval]
              · exact absurd rfl hj
          exact RingHom.congr_fun hc g
        have hp0 : p.IsRoot 0 := by
          change Polynomial.eval 0 p = 0; rw [hp_eval]
          simpa using hev_idx 0 ▸ congr_fun hev 0
        have hp1 : p.IsRoot 1 := by
          change Polynomial.eval 1 p = 0; rw [hp_eval]
          simpa using hev_idx 1 ▸ congr_fun hev 1
        have hp2 : p.IsRoot 2 := by
          change Polynomial.eval 2 p = 0; rw [hp_eval]
          have hcalc : half * a * 2 * (2 - 1 : R) = a := by
            calc half * a * 2 * (2 - 1 : R) = (2 * half) * a := by ring
              _ = 1 * a := by rw [h2half]
              _ = a := one_mul a
          simpa [hcalc] using hev_idx 2 ▸ congr_fun hev 2
        obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
        have hq1_root : q1.IsRoot 1 := by
          have h := hp1
          rw [Polynomial.IsRoot, hq1, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at h
          simpa using h
        obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
        have hq2_root : q2.IsRoot 2 := by
          have h := hp2
          rw [Polynomial.IsRoot, hq1, hq2, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_C] at h
          have h' : (2 : R) * q2.eval 2 = 0 := by
            calc (2 : R) * q2.eval 2 = (2 - 0) * ((2 - 1) * q2.eval 2) := by ring
              _ = 0 := h
          calc q2.eval 2 = 1 * q2.eval 2 := (one_mul _).symm
            _ = (half * 2) * q2.eval 2 := by rw [mul_comm half 2, h2half]
            _ = half * (2 * q2.eval 2) := by ring
            _ = 0 := by rw [h', mul_zero]
        obtain ⟨q3, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_root
        have hp_fac : p = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * q3 := by
          rw [hq1, hq2, hq3]; simp only [map_zero, sub_zero, map_one, map_ofNat]; ring
        change mk g = 0
        rw [hmk_sub]
        change Polynomial.aeval (mk (x2 R)) p = 0
        rw [hp_fac]
        have hgen1 : mk (x2 R) * (mk (x2 R) - 1) * (mk (x2 R) - 2) = 0 := by
          have hmem : chart2Gen1 R ∈ I₂ := Ideal.subset_span (by simp)
          have h0 : mk (chart2Gen1 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
          simpa [chart2Gen1, map_ofNat] using h0
        simp [hgen1, map_ofNat]
      exact hmem
    · rw [chartIdeal_eq_map, Ideal.map_le_iff_le_comap]
      intro f hf
      exact chart2Eval_comp_chartHom a f hf
  have hsurj : Function.Surjective (chart2Eval R a) := by
    intro w
    let half : R := algebraMap k R (2⁻¹ : k)
    have h2half : (2 : R) * half = 1 := by
      have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
      rw [this, ← map_mul]; norm_num
    refine ⟨C (half * w 0) * (x2 R - 1) * (x2 R - C 2) -
      C (w 1) * x2 R * (x2 R - C 2) + C (half * w 2) * x2 R * (x2 R - 1), ?_⟩
    have hC : ∀ (r : R) (i : Fin 3), chart2Eval R a (C r) i = r := fun r i => by
      rw [chart2Eval, aeval_C]; rfl
    have h0 : chart2Eval R a (x2 R) 0 = 0 := by rw [chart2Eval, x2, aeval_X]; rfl
    have h1 : chart2Eval R a (x2 R) 1 = 1 := by rw [chart2Eval, x2, aeval_X]; rfl
    have h2 : chart2Eval R a (x2 R) 2 = 2 := by rw [chart2Eval, x2, aeval_X]; rfl
    ext i
    fin_cases i
    · change chart2Eval R a _ 0 = w 0
      simp only [map_add, map_sub, map_mul, map_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.one_apply, hC, h0]
      calc half * w 0 * (0 - 1) * (0 - 2) - w 1 * 0 * (0 - 2) + half * w 2 * 0 * (0 - 1)
          = (2 * half) * w 0 := by ring
        _ = 1 * w 0 := by rw [h2half]
        _ = w 0 := one_mul _
    · change chart2Eval R a _ 1 = w 1
      simp only [map_add, map_sub, map_mul, map_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.one_apply, hC, h1]
      ring
    · change chart2Eval R a _ 2 = w 2
      simp only [map_add, map_sub, map_mul, map_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.one_apply, hC, h2]
      calc half * w 0 * (2 - 1) * (2 - 2) - w 1 * 2 * (2 - 2) + half * w 2 * 2 * (2 - 1)
          = (2 * half) * w 2 := by ring
        _ = 1 * w 2 := by rw [h2half]
        _ = w 2 := one_mul _
  exact (Ideal.quotientEquivAlgOfEq R hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

-- Chart i = 0 (x = 1)
noncomputable abbrev y0 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 0} R :=
  X ⟨1, by decide⟩
noncomputable abbrev z0 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 0} R :=
  X ⟨2, by decide⟩

noncomputable def chart0Gen1 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 0} R :=
  (z0 R - 1) * (2 * z0 R - 1)

noncomputable def chart0Gen2 (R : Type u) [CommRing R] (a : R) :
    MvPolynomial {j : Fin 3 // j ≠ 0} R :=
  y0 R - C a * (1 - z0 R)

noncomputable def chart0Eval (k R : Type u) [Field k] [CommRing R] [Algebra k R] (a : R) :
    MvPolynomial {j : Fin 3 // j ≠ 0} R →ₐ[R] (Fin 2 → R) :=
  MvPolynomial.aeval fun j =>
    match j.1 with
    | 0 => 0
    | 1 => ![0, algebraMap k R (2⁻¹ : k) * a]
    | 2 => ![1, algebraMap k R (2⁻¹ : k)]

lemma chart0Eval_comp_chartHom (a : R) (f : Coordinates 2 R) (hf : f ∈ ptIdeal R a) :
    chart0Eval k R a (chartHom 0 f) = 0 := by
  let half : R := algebraMap k R (2⁻¹ : k)
  have h2half : (2 : R) * half = 1 := by
    have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
    rw [this, ← map_mul]; norm_num
  rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hfd : homogeneousComponent d f ∈ ptIdeal R a := homogeneousComponent_mem_ptIdeal hf d
  have hhom := homogeneousComponent_isHomogeneous d f
  rw [mem_ptIdeal_of_isHomogeneous hhom] at hfd
  ext idx
  fin_cases idx
  · have hcomp : ((Pi.evalAlgHom R (fun _ : Fin 2 => R) 0).toRingHom.comp
        (chart0Eval k R a).toRingHom).comp (chartHom 0) =
        MvPolynomial.eval ![1, 0, 1] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [chartHom, chart0Eval]
      · intro j; fin_cases j <;> simp [chartHom, chart0Eval]
    have heq := RingHom.congr_fun hcomp (homogeneousComponent d f)
    simpa [hfd.2.1] using heq
  · have hcomp : ((Pi.evalAlgHom R (fun _ : Fin 2 => R) 1).toRingHom.comp
        (chart0Eval k R a).toRingHom).comp (chartHom 0) =
        MvPolynomial.eval ![1, half * a, half] := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [chartHom, chart0Eval, half]
      · intro j; fin_cases j <;> simp [chartHom, chart0Eval, half]
    have heq : (chart0Eval k R a) ((chartHom 0) ((homogeneousComponent d) f)) 1 =
        (eval ![1, half * a, half]) ((homogeneousComponent d) f) :=
      RingHom.congr_fun hcomp (homogeneousComponent d f)
    have hvec : (![1, half * a, half] : Fin 3 → R) = half • ![2, a, 1] := by
      ext j; fin_cases j
      · simp [mul_comm half 2, h2half]
      · simp
      · simp
    have hsmul : MvPolynomial.eval (half • ![2, a, 1]) (homogeneousComponent d f) =
        half ^ d * MvPolynomial.eval ![2, a, 1] (homogeneousComponent d f) := by
      rw [(homogeneousComponent d f).as_sum, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hdeg : s 0 + s 1 + s 2 = d := by
        rw [← weight_one_eq_sum]; exact hhom (MvPolynomial.mem_support_iff.mp hs)
      rw [eval_monomial, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← hdeg, pow_add]
      ring
    change (chart0Eval k R a) ((chartHom 0) ((homogeneousComponent d) f)) 1 = 0
    rw [heq, hvec, hsmul, hfd.2.2, mul_zero]

lemma chart0_ker_le_span (a : R) {g : MvPolynomial {j : Fin 3 // j ≠ 0} R}
    (hg : chart0Eval k R a g = 0) :
    g ∈ Ideal.span {chart0Gen1 R, chart0Gen2 R a} := by
  let I₀ : Ideal (MvPolynomial {j : Fin 3 // j ≠ 0} R) :=
    Ideal.span {chart0Gen1 R, chart0Gen2 R a}
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  let mk := Ideal.Quotient.mkₐ R I₀
  let half : R := algebraMap k R (2⁻¹ : k)
  have h2half : (2 : R) * half = 1 := by
    have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
    rw [this, ← map_mul]; norm_num
  have hsub_y : mk (y0 R) = algebraMap R (MvPolynomial {j : Fin 3 // j ≠ 0} R ⧸ I₀) a * (1 - mk (z0 R)) := by
    have hmem : chart0Gen2 R a ∈ I₀ := Ideal.subset_span (by simp)
    have h0 : mk (chart0Gen2 R a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [chart0Gen2, map_sub, map_mul, map_one] at h0
    exact sub_eq_zero.mp h0
  let sub : MvPolynomial {j : Fin 3 // j ≠ 0} R →ₐ[R] Polynomial R :=
    MvPolynomial.aeval fun j =>
      match j.1 with
      | 0 => 0
      | 1 => Polynomial.C a * (1 - Polynomial.X)
      | 2 => Polynomial.X
  have hmk_sub : mk g = Polynomial.aeval (mk (z0 R)) (sub g) := by
    have h1 : mk = (Polynomial.aeval (mk (z0 R))).comp sub := by
      apply MvPolynomial.algHom_ext
      intro j; rcases j with ⟨j, hj⟩; fin_cases j
      · exact absurd rfl hj
      · simp [sub, hsub_y]
      · simp [sub, z0]
    exact AlgHom.congr_fun h1 g
  let p : Polynomial R := sub g
  have hp_eval : ∀ r : R, Polynomial.eval r p =
      MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 0} =>
        match j.1 with | 0 => 0 | 1 => a * (1 - r) | 2 => r) g := by
    intro r
    have hcomp : (Polynomial.evalRingHom r).comp sub.toRingHom =
        MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 0} =>
          match j.1 with | 0 => 0 | 1 => a * (1 - r) | 2 => r) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [sub]
      · intro j; rcases j with ⟨j, hj⟩; fin_cases j
        · exact absurd rfl hj
        · simp [sub]
        · simp [sub]
    exact RingHom.congr_fun hcomp g
  have hev_idx : ∀ (idx : Fin 2), (chart0Eval k R a g) idx =
      MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 0} =>
        match j.1 with | 0 => 0 | 1 => ![0, half * a] idx | 2 => ![1, half] idx) g := by
    intro idx
    have hc : (Pi.evalAlgHom R (fun _ : Fin 2 => R) idx).toRingHom.comp (chart0Eval k R a).toRingHom =
        MvPolynomial.eval (fun j : {j : Fin 3 // j ≠ 0} =>
          match j.1 with | 0 => 0 | 1 => ![0, half * a] idx | 2 => ![1, half] idx) := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [chart0Eval]
      · intro j; rcases j with ⟨j, hj⟩; fin_cases j
        · exact absurd rfl hj
        · simp [chart0Eval, half]
        · simp [chart0Eval, half]
    exact RingHom.congr_fun hc g
  have hp1 : p.IsRoot 1 := by
    change Polynomial.eval 1 p = 0; rw [hp_eval]
    simpa using hev_idx 0 ▸ congr_fun hg 0
  have hp_half : p.IsRoot half := by
    change Polynomial.eval half p = 0; rw [hp_eval]
    have hcalc : a * (1 - half) = half * a := by
      calc a * (1 - half) = a * (2 * half - half) := by rw [h2half]
        _ = half * a := by ring
    simpa [hcalc] using hev_idx 1 ▸ congr_fun hg 1
  obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hp1
  have hq1_root : q1.IsRoot half := by
    have h := hp_half
    rw [Polynomial.IsRoot, hq1, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at h
    have hsub : (half - 1 : R) = -half := by
      calc half - 1 = half - 2 * half := by rw [h2half]
        _ = -half := by ring
    rw [hsub, neg_mul, neg_eq_zero] at h
    calc q1.eval half = 1 * q1.eval half := (one_mul _).symm
      _ = (2 * half) * q1.eval half := by rw [h2half]
      _ = 2 * (half * q1.eval half) := by ring
      _ = 0 := by rw [h, mul_zero]
  obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
  have hp_fac : p = (Polynomial.X - 1) * (2 * Polynomial.X - 1) * (Polynomial.C half * q2) := by
    rw [hq1, hq2]
    have hC2 : Polynomial.C half * (2 * Polynomial.X - 1) = Polynomial.X - Polynomial.C half := by
      have h2C : (2 : Polynomial R) = Polynomial.C 2 := (map_ofNat Polynomial.C 2).symm
      rw [h2C, mul_sub, mul_one, ← mul_assoc, ← map_mul, mul_comm half 2, h2half, map_one, one_mul]
    calc (Polynomial.X - Polynomial.C 1) * ((Polynomial.X - Polynomial.C half) * q2)
        = (Polynomial.X - 1) * ((Polynomial.C half * (2 * Polynomial.X - 1)) * q2) := by
            rw [map_one, hC2]
      _ = (Polynomial.X - 1) * (2 * Polynomial.X - 1) * (Polynomial.C half * q2) := by ring
  change mk g = 0
  rw [hmk_sub]
  change Polynomial.aeval (mk (z0 R)) p = 0
  rw [hp_fac]
  have hgen1 : (mk (z0 R) - 1) * (2 * mk (z0 R) - 1) = 0 := by
    have hmem : chart0Gen1 R ∈ I₀ := Ideal.subset_span (by simp)
    have h0 : mk (chart0Gen1 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simpa [chart0Gen1, map_ofNat] using h0
  simp [hgen1, map_ofNat]

lemma chartIdeal_zero_eq (k : Type u) [Field k] [CharZero k] [Algebra k R] (a : R) :
    chartIdeal (N := 2) (ptIdeal R a) 0 = Ideal.span {chart0Gen1 R, chart0Gen2 R a} := by
  apply le_antisymm
  · rw [chartIdeal_eq_map, Ideal.map_le_iff_le_comap]
    intro f hf
    exact chart0_ker_le_span (k := k) a (chart0Eval_comp_chartHom (k := k) a f hf)
  · rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · let f1 : Coordinates 2 R := xVar R * (zVar R - xVar R) * (2 * zVar R - xVar R)
      have hf1_hom : f1.IsHomogeneous 3 := by
        have hx : (xVar R).IsHomogeneous 1 := isHomogeneous_X R 0
        have hz : (zVar R).IsHomogeneous 1 := isHomogeneous_X R 2
        have h1 : (zVar R - xVar R).IsHomogeneous 1 := hz.sub hx
        have h2 : (2 * zVar R - xVar R).IsHomogeneous 1 := by
          simpa [map_ofNat] using (IsHomogeneous.C_mul hz 2).sub hx
        simpa [f1, mul_assoc] using (hx.mul h1).mul h2
      have hf1_mem : f1 ∈ ptIdeal R a := by
        rw [mem_ptIdeal_of_isHomogeneous hf1_hom]
        simp [f1, xVar, zVar]
      have hf1_img : chartHom 0 f1 = chart0Gen1 R := by
        simp [f1, chartHom, chart0Gen1, z0, xVar, zVar, map_ofNat]
      rw [← hf1_img]
      exact Ideal.mem_map_of_mem _ hf1_mem
    · let f2 : Coordinates 2 R := xVar R * (yVar R - C a * (xVar R - zVar R))
      have hf2_hom : f2.IsHomogeneous 2 := by
        have hx : (xVar R).IsHomogeneous 1 := isHomogeneous_X R 0
        have hy : (yVar R).IsHomogeneous 1 := isHomogeneous_X R 1
        have hz : (zVar R).IsHomogeneous 1 := isHomogeneous_X R 2
        have h1 : (yVar R - C a * (xVar R - zVar R)).IsHomogeneous 1 :=
          hy.sub (IsHomogeneous.C_mul (hx.sub hz) a)
        exact hx.mul h1
      have hf2_mem : f2 ∈ ptIdeal R a := by
        rw [mem_ptIdeal_of_isHomogeneous hf2_hom]
        refine ⟨by simp [f2, xVar, yVar, zVar], by simp [f2, xVar, yVar, zVar], ?_⟩
        simp [f2, xVar, yVar, zVar]; ring
      have hf2_img : chartHom 0 f2 = chart0Gen2 R a := by
        simp [f2, chartHom, chart0Gen2, y0, z0, xVar, yVar, zVar]
      rw [← hf2_img]
      exact Ideal.mem_map_of_mem _ hf2_mem

noncomputable def chart0Equiv (a : R) :
    (MvPolynomial {j : Fin 3 // j ≠ 0} R ⧸ chartIdeal (N := 2) (ptIdeal R a) 0) ≃ₐ[R]
      (Fin 2 → R) := by
  have hker : RingHom.ker (chart0Eval k R a).toRingHom = chartIdeal (N := 2) (ptIdeal R a) 0 := by
    apply le_antisymm
    · rw [chartIdeal_zero_eq k a]
      intro g hg
      exact chart0_ker_le_span (k := k) a hg
    · rw [chartIdeal_eq_map, Ideal.map_le_iff_le_comap]
      intro f hf
      exact chart0Eval_comp_chartHom (k := k) a f hf
  have hsurj : Function.Surjective (chart0Eval k R a) := by
    intro w
    let half : R := algebraMap k R (2⁻¹ : k)
    have h2half : (2 : R) * half = 1 := by
      have : (2 : R) = algebraMap k R 2 := by rw [map_ofNat]
      rw [this, ← map_mul]; norm_num
    refine ⟨C (w 0) * (C 2 * z0 R - 1) + C (w 1) * (C 2 - C 2 * z0 R), ?_⟩
    have hC : ∀ (r : R) (i : Fin 2), chart0Eval k R a (C r) i = r := fun r i => by
      rw [chart0Eval, aeval_C]; rfl
    have h0 : chart0Eval k R a (z0 R) 0 = 1 := by rw [chart0Eval, z0, aeval_X]; rfl
    have h1 : chart0Eval k R a (z0 R) 1 = half := by rw [chart0Eval, z0, aeval_X]; rfl
    ext i
    fin_cases i
    · change chart0Eval k R a _ 0 = w 0
      simp only [map_add, map_sub, map_mul, map_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.one_apply, hC, h0]
      ring
    · change chart0Eval k R a _ 1 = w 1
      simp only [map_add, map_sub, map_mul, map_one, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.one_apply, hC, h1]
      calc w 0 * (2 * half - 1) + w 1 * (2 - 2 * half)
          = w 0 * (1 - 1) + w 1 * (2 - 1) := by rw [h2half]
        _ = w 1 := by ring
  exact (Ideal.quotientEquivAlgOfEq R hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

-- Chart i = 1 (y = 1)
noncomputable abbrev x1 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 1} R :=
  X ⟨0, by decide⟩
noncomputable abbrev z1 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 1} R :=
  X ⟨2, by decide⟩

noncomputable def chart1Gen1 (R : Type u) [CommRing R] : MvPolynomial {j : Fin 3 // j ≠ 1} R :=
  x1 R - 2 * z1 R

noncomputable def chart1Gen2 (R : Type u) [CommRing R] (a : R) :
    MvPolynomial {j : Fin 3 // j ≠ 1} R :=
  C a * z1 R - 1

lemma chartIdeal_one_eq (a : R) :
    chartIdeal (N := 2) (ptIdeal R a) 1 = Ideal.span {chart1Gen1 R, chart1Gen2 R a} := by
  let I₁ : Ideal (MvPolynomial {j : Fin 3 // j ≠ 1} R) :=
    Ideal.span {chart1Gen1 R, chart1Gen2 R a}
  apply le_antisymm
  · rw [chartIdeal_eq_map, Ideal.map_le_iff_le_comap]
    intro f hf
    change chartHom 1 f ∈ I₁
    rw [← MvPolynomial.sum_homogeneousComponent f, map_sum]
    apply Ideal.sum_mem
    intro d _
    have hfd : homogeneousComponent d f ∈ ptIdeal R a := homogeneousComponent_mem_ptIdeal hf d
    have hhom := homogeneousComponent_isHomogeneous d f
    rw [mem_ptIdeal_of_isHomogeneous hhom] at hfd
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    let Q := MvPolynomial {j : Fin 3 // j ≠ 1} R ⧸ I₁
    let mk := Ideal.Quotient.mkₐ R I₁
    have hx_eq : mk (x1 R) = 2 * mk (z1 R) := by
      have h0 : mk (chart1Gen1 R) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      simp only [chart1Gen1, map_sub, map_mul, map_ofNat] at h0
      exact sub_eq_zero.mp h0
    have haz_eq : algebraMap R Q a * mk (z1 R) = 1 := by
      have h0 : mk (chart1Gen2 R a) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
      simp only [chart1Gen2, map_sub, map_mul, map_one] at h0
      exact sub_eq_zero.mp h0
    have hcomp : mk.toRingHom.comp (chartHom 1) =
        (MvPolynomial.aeval (mk (z1 R) • ![2, algebraMap R Q a, 1])).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [chartHom]; rfl
      · intro j
        fin_cases j
        · simp [chartHom, hx_eq]; ring
        · simp [chartHom]; rw [mul_comm, haz_eq]
        · simp [chartHom, z1]
    have h1 := RingHom.congr_fun hcomp (homogeneousComponent d f)
    change mk.toRingHom (chartHom 1 (homogeneousComponent d f)) = 0
    rw [RingHom.comp_apply] at h1
    rw [h1]
    have hsmul : MvPolynomial.aeval (mk (z1 R) • ![2, algebraMap R Q a, 1]) (homogeneousComponent d f) =
        mk (z1 R) ^ d * MvPolynomial.aeval ![2, algebraMap R Q a, 1] (homogeneousComponent d f) := by
      rw [(homogeneousComponent d f).as_sum, map_sum, map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s hs
      have hdeg : s 0 + s 1 + s 2 = d := by
        rw [← weight_one_eq_sum]; exact hhom (MvPolynomial.mem_support_iff.mp hs)
      rw [aeval_monomial, aeval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← hdeg, pow_add]
      ring
    have hmap : MvPolynomial.aeval ![2, algebraMap R Q a, 1] (homogeneousComponent d f) =
        algebraMap R Q (MvPolynomial.eval ![2, a, 1] (homogeneousComponent d f)) := by
      have hc : (MvPolynomial.aeval ![2, algebraMap R Q a, 1]).toRingHom =
          (algebraMap R Q).comp (MvPolynomial.eval ![2, a, 1]) := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp
        · intro j; fin_cases j <;> simp [map_ofNat]
      exact RingHom.congr_fun hc (homogeneousComponent d f)
    change MvPolynomial.aeval _ _ = 0
    rw [hsmul, hmap, hfd.2.2, map_zero, mul_zero]
  · rw [Ideal.span_le]
    intro g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
    rcases hg with rfl | rfl
    · let f1 : Coordinates 2 R := yVar R * (xVar R - 2 * zVar R)
      have hf1_hom : f1.IsHomogeneous 2 := by
        have hx : (xVar R).IsHomogeneous 1 := isHomogeneous_X R 0
        have hy : (yVar R).IsHomogeneous 1 := isHomogeneous_X R 1
        have hz : (zVar R).IsHomogeneous 1 := isHomogeneous_X R 2
        have h1 : (xVar R - 2 * zVar R).IsHomogeneous 1 := by
          simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2)
        exact hy.mul h1
      have hf1_mem : f1 ∈ ptIdeal R a := by
        rw [mem_ptIdeal_of_isHomogeneous hf1_hom]
        simp [f1, xVar, yVar, zVar]
      have hf1_img : chartHom 1 f1 = chart1Gen1 R := by
        simp [f1, chartHom, chart1Gen1, x1, z1, xVar, yVar, zVar, map_ofNat]
      rw [← hf1_img]
      exact Ideal.mem_map_of_mem _ hf1_mem
    · let f2 : Coordinates 2 R := yVar R * (C a * zVar R - yVar R)
      have hf2_hom : f2.IsHomogeneous 2 := by
        have hy : (yVar R).IsHomogeneous 1 := isHomogeneous_X R 1
        have hz : (zVar R).IsHomogeneous 1 := isHomogeneous_X R 2
        exact hy.mul ((IsHomogeneous.C_mul hz a).sub hy)
      have hf2_mem : f2 ∈ ptIdeal R a := by
        rw [mem_ptIdeal_of_isHomogeneous hf2_hom]
        simp [f2, yVar, zVar]
      have hf2_img : chartHom 1 f2 = chart1Gen2 R a := by
        simp [f2, chartHom, chart1Gen2, z1, yVar, zVar]
      rw [← hf2_img]
      exact Ideal.mem_map_of_mem _ hf2_mem

end Charts

-- Flatness of chart 1 over A = Polynomial k with a = Polynomial.X
lemma chart1_isLocalization_away (k : Type u) [Field k] [CharZero k] :
    let A := Polynomial k
    let t : A := Polynomial.X
    IsLocalization.Away t
      (MvPolynomial {j : Fin 3 // j ≠ 1} A ⧸ chartIdeal (N := 2) (ptIdeal A t) 1) := by
  intro A t
  let I₁ := chartIdeal (N := 2) (ptIdeal A t) 1
  let Q := MvPolynomial {j : Fin 3 // j ≠ 1} A ⧸ I₁
  let mk := Ideal.Quotient.mkₐ A I₁
  have hI₁ : I₁ = Ideal.span {chart1Gen1 A, chart1Gen2 A t} := chartIdeal_one_eq t
  have hx_eq : mk (x1 A) = 2 * mk (z1 A) := by
    have hmem : chart1Gen1 A ∈ I₁ := hI₁ ▸ Ideal.subset_span (by simp)
    have h0 : mk (chart1Gen1 A) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [chart1Gen1, map_sub, map_mul, map_ofNat] at h0
    exact sub_eq_zero.mp h0
  have htz : algebraMap A Q t * mk (z1 A) = 1 := by
    have hmem : chart1Gen2 A t ∈ I₁ := hI₁ ▸ Ideal.subset_span (by simp)
    have h0 : mk (chart1Gen2 A t) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    simp only [chart1Gen2, map_sub, map_mul, map_one] at h0
    exact sub_eq_zero.mp h0
  apply IsLocalization.Away.mk
  · exact isUnit_iff_exists_inv.mpr ⟨mk (z1 A), htz⟩
  · intro q
    obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective q
    change ∃ (n : ℕ) (r : A), mk g * (algebraMap A Q t) ^ n = algebraMap A Q r
    induction g using MvPolynomial.induction_on with
    | C r =>
      exact ⟨0, r, by simp; rfl⟩
    | add p q ihp ihq =>
      obtain ⟨n1, r1, h1⟩ := ihp
      obtain ⟨n2, r2, h2⟩ := ihq
      refine ⟨n1 + n2, r1 * t ^ n2 + r2 * t ^ n1, ?_⟩
      rw [map_add, add_mul, pow_add, ← mul_assoc, h1, map_add, map_mul, map_mul,
        map_pow, map_pow]
      have h2' : mk q * (algebraMap A Q t ^ n1 * algebraMap A Q t ^ n2) =
          algebraMap A Q r2 * algebraMap A Q t ^ n1 := by
        calc mk q * (algebraMap A Q t ^ n1 * algebraMap A Q t ^ n2)
            = (mk q * algebraMap A Q t ^ n2) * algebraMap A Q t ^ n1 := by ring
          _ = algebraMap A Q r2 * algebraMap A Q t ^ n1 := by rw [h2]
      rw [h2']
    | mul_X p j ihp =>
      obtain ⟨n, r, hr⟩ := ihp
      rcases j with ⟨j, hj⟩
      fin_cases j
      · refine ⟨n + 1, 2 * r, ?_⟩
        rw [map_mul]
        change mk p * mk (x1 A) * algebraMap A Q t ^ (n + 1) = algebraMap A Q (2 * r)
        rw [hx_eq, pow_succ, map_mul, map_ofNat]
        calc mk p * (2 * mk (z1 A)) * (algebraMap A Q t ^ n * algebraMap A Q t)
            = 2 * (mk p * algebraMap A Q t ^ n) * (algebraMap A Q t * mk (z1 A)) := by ring
          _ = 2 * algebraMap A Q r * 1 := by rw [hr, htz]
          _ = 2 * algebraMap A Q r := mul_one _
      · exact absurd rfl hj
      · refine ⟨n + 1, r, ?_⟩
        rw [map_mul]
        change mk p * mk (z1 A) * algebraMap A Q t ^ (n + 1) = algebraMap A Q r
        rw [pow_succ]
        calc mk p * mk (z1 A) * (algebraMap A Q t ^ n * algebraMap A Q t)
            = (mk p * algebraMap A Q t ^ n) * (algebraMap A Q t * mk (z1 A)) := by ring
          _ = algebraMap A Q r * 1 := by rw [hr, htz]
          _ = algebraMap A Q r := mul_one _
  · intro r s hrs
    -- Map Q into Localization.Away t to show r = s
    let L := Localization.Away t
    let tinv : L := IsLocalization.Away.invSelf t
    have htinv : algebraMap A L t * tinv = 1 := by
      have h := IsLocalization.mk'_spec' L (1 : A) (⟨t, ⟨1, pow_one t⟩⟩ : Submonoid.powers t)
      simpa [tinv, IsLocalization.Away.invSelf, mul_comm] using h
    let φ : MvPolynomial {j : Fin 3 // j ≠ 1} A →ₐ[A] L :=
      MvPolynomial.aeval fun j =>
        match j.1 with
        | 0 => 2 * tinv
        | 1 => 0
        | 2 => tinv
    have hI₁_le : I₁ ≤ RingHom.ker φ.toRingHom := by
      rw [hI₁, Ideal.span_le]
      intro g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl
      · change φ (chart1Gen1 A) = 0
        simp [chart1Gen1, φ, x1, z1, map_ofNat]
      · change φ (chart1Gen2 A t) = 0
        simp [chart1Gen2, φ, z1, htinv]
    let ψ : Q →ₐ[A] L := Ideal.Quotient.liftₐ I₁ φ (fun g hg => hI₁_le hg)
    have hψ : algebraMap A L r = algebraMap A L s := by
      have h1 : ψ (algebraMap A Q r) = ψ (algebraMap A Q s) := congr_arg ψ hrs
      rwa [AlgHom.commutes, AlgHom.commutes] at h1
    obtain ⟨⟨c, n, hc⟩, heq⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers t) L).mp hψ
    exact ⟨n, by dsimp only at hc; rw [hc]; exact heq⟩

-- The flat family over A = Polynomial k
noncomputable def threePointFamily (k : Type u) [Field k] [CharZero k] :
    HilbertFamily 2 k (Polynomial k) (Polynomial.C 3) where
  finiteType := inferInstance
  ideal := ptIdeal (Polynomial k) Polynomial.X
  homogeneous := ptIdeal_isHomogeneous (Polynomial k) Polynomial.X
  flat := by
    intro i
    fin_cases i
    · dsimp
      exact Module.Flat.of_linearEquiv (chart0Equiv (k := k) (R := Polynomial k) Polynomial.X).toLinearEquiv
    · dsimp
      have := chart1_isLocalization_away k
      exact IsLocalization.flat _ (Submonoid.powers (Polynomial.X : Polynomial k))
    · dsimp
      exact Module.Flat.of_linearEquiv (chart2Equiv (k := k) (R := Polynomial k) Polynomial.X).toLinearEquiv
  fiber := fun p => mkHilbertPoint k (p Polynomial.X)
  fiber_eq := by
    intro p i
    change chartIdeal (N := 2) (ptIdeal k (p Polynomial.X)) i =
      chartIdeal (N := 2) ((ptIdeal (Polynomial k) Polynomial.X).map (MvPolynomial.map p.toRingHom)) i
    rw [chartIdeal_map]
    fin_cases i
    · dsimp
      rw [chartIdeal_zero_eq k (p Polynomial.X),
          chartIdeal_zero_eq k (Polynomial.X : Polynomial k), Ideal.map_span]
      congr 1
      ext g
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨chart0Gen1 (Polynomial k), Or.inl rfl, by simp [chart0Gen1, z0]⟩
        · exact ⟨chart0Gen2 (Polynomial k) Polynomial.X, Or.inr rfl, by simp [chart0Gen2, y0, z0]⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · left; simp [chart0Gen1, z0]
        · right; simp [chart0Gen2, y0, z0]
    · dsimp
      rw [chartIdeal_one_eq (p Polynomial.X),
          chartIdeal_one_eq (Polynomial.X : Polynomial k), Ideal.map_span]
      congr 1
      ext g
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨chart1Gen1 (Polynomial k), Or.inl rfl, by simp [chart1Gen1, x1, z1]⟩
        · exact ⟨chart1Gen2 (Polynomial k) Polynomial.X, Or.inr rfl, by simp [chart1Gen2, z1]⟩
      · rintro ⟨_, rfl | rfl, rfl⟩
        · left; simp [chart1Gen1, x1, z1]
        · right; simp [chart1Gen2, z1]
    · dsimp
      rw [chartIdeal_two_eq (k := k) (p Polynomial.X),
          chartIdeal_two_eq (k := k) (Polynomial.X : Polynomial k), Ideal.map_span]
      congr 1
      ext g
      simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hp_inv : p (Polynomial.C (2⁻¹ : k)) = 2⁻¹ := p.commutes (2⁻¹ : k)
      constructor
      · rintro (rfl | rfl)
        · exact ⟨chart2Gen1 (Polynomial k), Or.inl rfl, by simp [chart2Gen1, x2, map_ofNat]⟩
        · refine ⟨chart2Gen2 k (Polynomial k) Polynomial.X, Or.inr rfl, ?_⟩
          simp [chart2Gen2, x2, y2, hp_inv]
      · rintro ⟨_, rfl | rfl, rfl⟩
        · left; simp [chart2Gen1, x2, map_ofNat]
        · right; simp [chart2Gen2, x2, y2, hp_inv]

-- Smoothness of X = mkHilbertPoint k 0
lemma smooth_fin_fun (k : Type u) [Field k] (n : ℕ) : Algebra.Smooth k (Fin n → k) := by
  have : Algebra.FinitePresentation k (Fin n → k) :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  exact ⟨inferInstance, inferInstance⟩

lemma mkHilbertPoint_zero_isSmooth (k : Type u) [Field k] [CharZero k] :
    IsSmooth (mkHilbertPoint k 0) := by
  intro i
  fin_cases i
  · dsimp
    have := smooth_fin_fun k 2
    exact Algebra.Smooth.of_equiv (chart0Equiv (k := k) (R := k) 0).symm
  · dsimp
    have htop : chartIdeal (N := 2) (ptIdeal k 0) 1 = ⊤ := by
      rw [chartIdeal_one_eq (0 : k), Ideal.eq_top_iff_one]
      have hmem : chart1Gen2 k 0 ∈ Ideal.span {chart1Gen1 k, chart1Gen2 k 0} :=
        Ideal.subset_span (by simp)
      have hneg : (-1 : MvPolynomial {j : Fin 3 // j ≠ 1} k) ∈
          Ideal.span {chart1Gen1 k, chart1Gen2 k 0} := by
        simpa [chart1Gen2] using hmem
      simpa using Submodule.neg_mem _ hneg
    have : Subsingleton (MvPolynomial {j : Fin 3 // j ≠ 1} k ⧸
        chartIdeal (N := 2) (ptIdeal k 0) 1) := by
      rw [htop]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    change Algebra.Smooth k (MvPolynomial {j : Fin 3 // j ≠ 1} k ⧸
        chartIdeal (N := 2) (ptIdeal k 0) 1)
    infer_instance
  · dsimp
    have := smooth_fin_fun k 3
    exact Algebra.Smooth.of_equiv (chart2Equiv (k := k) (R := k) 0).symm

-- Complete intersection of X = mkHilbertPoint k 0
set_option maxHeartbeats 800000 in
lemma mkHilbertPoint_zero_isCI (k : Type u) [Field k] [CharZero k] :
    IsCompleteIntersection (mkHilbertPoint k 0) := by
  let f1 : Coordinates 2 k := yVar k
  let f2 : Coordinates 2 k := xVar k * (xVar k - zVar k) * (xVar k - 2 * zVar k)
  refine ⟨[f1, f2], ?_, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨1, by omega, isHomogeneous_X k 1⟩
    · refine ⟨3, by omega, ?_⟩
      have hx : (xVar k).IsHomogeneous 1 := isHomogeneous_X k 0
      have hz : (zVar k).IsHomogeneous 1 := isHomogeneous_X k 2
      have h1 : (xVar k - zVar k).IsHomogeneous 1 := hx.sub hz
      have h2 : (xVar k - 2 * zVar k).IsHomogeneous 1 := by
        simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2)
      simpa [f2, mul_assoc] using (hx.mul h1).mul h2
  · constructor
    · constructor
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      interval_cases i
      · -- i = 0: f1 = yVar k is regular on Coordinates 2 k ⧸ ⊥
        have htake0 : (Ideal.ofList (List.take 0 [f1, f2]) •
            (⊤ : Submodule (Coordinates 2 k) (Coordinates 2 k))) = ⊥ := by
          simp [smul_eq_mul]
        rw [htake0]
        simp only [List.getElem_cons_zero]
        intro a b hab
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        dsimp only at hab
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul] at hab
        rw [Submodule.Quotient.eq, Submodule.mem_bot] at hab ⊢
        simp only [smul_eq_mul, ← mul_sub] at hab
        exact (mul_eq_zero.mp hab).resolve_left (MvPolynomial.X_ne_zero 1)
      · -- i = 1: f2 is regular on Coordinates 2 k ⧸ Ideal.span {f1}
        have htake1 : (Ideal.ofList (List.take 1 [f1, f2]) •
            (⊤ : Submodule (Coordinates 2 k) (Coordinates 2 k))) = Ideal.span {f1} := by
          simp [smul_eq_mul, Ideal.mul_top]
        rw [htake1]
        simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        intro a b hab
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
        dsimp only at hab
        rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul] at hab
        rw [Submodule.Quotient.eq] at hab ⊢
        simp only [smul_eq_mul, ← mul_sub] at hab
        -- Map by X 1 ↦ 0 to MvPolynomial (Fin 2) k
        let π : Coordinates 2 k →ₐ[k] MvPolynomial (Fin 2) k :=
          MvPolynomial.aeval ![X 0, 0, X 1]
        have hkerπ : RingHom.ker π.toRingHom = Ideal.span {f1} := by
          apply le_antisymm
          · intro g hg
            rw [Ideal.mem_span_singleton]
            let ι : MvPolynomial (Fin 2) k →ₐ[k] Coordinates 2 k :=
              MvPolynomial.aeval ![X 0, X 2]
            have hdiff : ∀ h : Coordinates 2 k, f1 ∣ h - ι (π h) := by
              intro h
              induction h using MvPolynomial.induction_on with
              | C r => simp [π, ι]
              | add p q ihp ihq =>
                rw [map_add, map_add]
                have : p + q - (ι (π p) + ι (π q)) = (p - ι (π p)) + (q - ι (π q)) := by ring
                rw [this]
                exact dvd_add ihp ihq
              | mul_X p j ihp =>
                fin_cases j
                · change f1 ∣ p * X 0 - ι (π (p * X 0))
                  have h0 : ι (π (p * X 0)) = ι (π p) * X 0 := by simp [π, ι]
                  rw [h0]
                  have : p * X 0 - ι (π p) * X 0 = (p - ι (π p)) * X 0 := by ring
                  rw [this]; exact dvd_mul_of_dvd_left ihp _
                · change f1 ∣ p * X 1 - ι (π (p * X 1))
                  have h1 : ι (π (p * X 1)) = 0 := by simp [π, ι]
                  rw [h1, sub_zero]
                  exact dvd_mul_left f1 p
                · change f1 ∣ p * X 2 - ι (π (p * X 2))
                  have h2 : ι (π (p * X 2)) = ι (π p) * X 2 := by simp [π, ι]
                  rw [h2]
                  have : p * X 2 - ι (π p) * X 2 = (p - ι (π p)) * X 2 := by ring
                  rw [this]; exact dvd_mul_of_dvd_left ihp _
            have hg0 : π g = 0 := hg
            simpa [hg0] using hdiff g
          · rw [Ideal.span_le, Set.singleton_subset_iff]
            change π (X 1) = 0
            simp [π]
        rw [← hkerπ] at hab ⊢
        change π (f2 * (a - b)) = 0 at hab
        change π (a - b) = 0
        rw [map_mul] at hab
        have hf2_ne : π f2 ≠ 0 := by
          intro h0
          have hev := congr_arg (MvPolynomial.eval ![3, 1]) h0
          simp [π, f2, xVar, zVar, map_ofNat] at hev
          norm_num at hev
        exact (mul_eq_zero.mp hab).resolve_left hf2_ne
    · -- top_ne_smul: (0,0,1) vanishes on f1 and f2
      intro htop
      have h1 : (1 : Coordinates 2 k) ∈
          Ideal.ofList [f1, f2] • (⊤ : Submodule (Coordinates 2 k) (Coordinates 2 k)) := by
        rw [← htop]; trivial
      rw [smul_eq_mul, Ideal.mul_top] at h1
      have hle : Ideal.ofList [f1, f2] ≤ RingHom.ker (MvPolynomial.eval ![0, 0, 1]) := by
        rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, sup_le_iff,
          Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
        exact ⟨by simp [f1, yVar], by simp [f2, xVar, zVar]⟩
      have h0 : MvPolynomial.eval ![0, 0, 1] (1 : Coordinates 2 k) = 0 := hle h1
      simp at h0
  · -- ptIdeal k 0 = Ideal.ofList [f1, f2]
    apply le_antisymm
    · intro g hg
      rw [← MvPolynomial.sum_homogeneousComponent g]
      apply Ideal.sum_mem
      intro d _
      have hgd : homogeneousComponent d g ∈ ptIdeal k 0 := homogeneousComponent_mem_ptIdeal hg d
      have hhom := homogeneousComponent_isHomogeneous d g
      rw [mem_ptIdeal_of_isHomogeneous hhom] at hgd
      let h := homogeneousComponent d g
      -- Eliminate y = X 1 using f1
      let π : Coordinates 2 k →ₐ[k] Coordinates 2 k := MvPolynomial.aeval ![X 0, 0, X 2]
      have hdiff : h - π h ∈ Ideal.ofList [f1, f2] := by
        have hdvd : f1 ∣ h - π h := by
          induction h using MvPolynomial.induction_on with
          | C r => simp [π]
          | add p q ihp ihq =>
            rw [map_add]
            have : p + q - (π p + π q) = (p - π p) + (q - π q) := by ring
            rw [this]; exact dvd_add ihp ihq
          | mul_X p j ihp =>
            fin_cases j
            · change f1 ∣ p * X 0 - π (p * X 0)
              have h0 : π (p * X 0) = π p * X 0 := by simp [π]
              rw [h0]
              have : p * X 0 - π p * X 0 = (p - π p) * X 0 := by ring
              rw [this]; exact dvd_mul_of_dvd_left ihp _
            · change f1 ∣ p * X 1 - π (p * X 1)
              have h1 : π (p * X 1) = 0 := by simp [π]
              rw [h1, sub_zero]
              exact dvd_mul_left f1 p
            · change f1 ∣ p * X 2 - π (p * X 2)
              have h2 : π (p * X 2) = π p * X 2 := by simp [π]
              rw [h2]
              have : p * X 2 - π p * X 2 = (p - π p) * X 2 := by ring
              rw [this]; exact dvd_mul_of_dvd_left ihp _
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, Ideal.ofList_cons]
        exact Ideal.mem_sup_left (Ideal.mem_span_singleton.mpr ⟨q, rfl⟩)
      have hπ_mem : π h ∈ Ideal.ofList [f1, f2] := by
        -- Dehomogenize π h to k[T]
        let dehom : Coordinates 2 k →ₐ[k] Polynomial k := MvPolynomial.aeval ![Polynomial.X, 0, 1]
        let p : Polynomial k := dehom (π h)
        have hp_eval : ∀ r : k, p.eval r = MvPolynomial.eval ![r, 0, 1] h := by
          intro r
          have hc : (Polynomial.evalRingHom r).comp (dehom.comp π).toRingHom =
              MvPolynomial.eval ![r, 0, 1] := by
            apply MvPolynomial.ringHom_ext
            · intro c; simp [dehom, π]
            · intro j; fin_cases j <;> simp [dehom, π]
          exact RingHom.congr_fun hc h
        have hp0 : p.IsRoot 0 := by change p.eval 0 = 0; rw [hp_eval]; exact hgd.1
        have hp1 : p.IsRoot 1 := by change p.eval 1 = 0; rw [hp_eval]; exact hgd.2.1
        have hp2 : p.IsRoot 2 := by change p.eval 2 = 0; rw [hp_eval]; exact hgd.2.2
        obtain ⟨q1, hq1⟩ := Polynomial.dvd_iff_isRoot.mpr hp0
        have hq1_root : q1.IsRoot 1 := by
          have := hp1
          rw [Polynomial.IsRoot, hq1, Polynomial.eval_mul, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_C] at this
          simpa using this
        obtain ⟨q2, hq2⟩ := Polynomial.dvd_iff_isRoot.mpr hq1_root
        have hq2_root : q2.IsRoot 2 := by
          have := hp2
          rw [Polynomial.IsRoot, hq1, hq2, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_sub, Polynomial.eval_sub, Polynomial.eval_X,
            Polynomial.eval_C, Polynomial.eval_C] at this
          have h' : (2 : k) * q2.eval 2 = 0 := by
            calc (2 : k) * q2.eval 2 = (2 - 0) * ((2 - 1) * q2.eval 2) := by ring
              _ = 0 := this
          exact (mul_eq_zero.mp h').resolve_left (by norm_num)
        obtain ⟨q3, hq3⟩ := Polynomial.dvd_iff_isRoot.mpr hq2_root
        have hp_fac : p = Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) * q3 := by
          rw [hq1, hq2, hq3]; simp only [map_zero, sub_zero, map_one, map_ofNat]; ring
        -- Check degree of p is ≤ d
        have hp_deg : ∀ n, d < n → p.coeff n = 0 := by
          intro n hn
          have hdehom_mon : ∀ s ∈ h.support,
              (dehom (π (monomial s (coeff s h)))).coeff n = 0 := by
            intro s hs
            have hsdeg : s 0 + s 1 + s 2 = d := by
              rw [← weight_one_eq_sum]; exact hhom (MvPolynomial.mem_support_iff.mp hs)
            simp only [π, dehom, aeval_monomial, algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            by_cases hs1 : s 1 = 0
            · have hne : n ≠ s 0 := by omega
              simp [Fin.prod_univ_three, hs1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            · simp [Fin.prod_univ_three, zero_pow hs1]
          change (dehom (π h)).coeff n = 0
          rw [h.as_sum, map_sum, map_sum, Polynomial.finsetSum_coeff]
          exact Finset.sum_eq_zero hdehom_mon
        -- If q3 = 0 then π h = 0; else d ≥ 3 and q3.natDegree ≤ d - 3
        have hπ_eq_sum : π h = ∑ i ∈ Finset.range (d + 1),
            C (p.coeff i) * (X 0 : Coordinates 2 k) ^ i * (X 2 : Coordinates 2 k) ^ (d - i) := by
          -- Both sides only involve X 0, X 2, are homogeneous of degree d, and have same dehom
          have hπ_mon : ∀ s ∈ h.support,
              π (monomial s (coeff s h)) =
                if s 1 = 0 then C (coeff s h) * X 0 ^ s 0 * X 2 ^ (d - s 0) else 0 := by
            intro s hs
            have hsdeg : s 0 + s 1 + s 2 = d := by
              rw [← weight_one_eq_sum]; exact hhom (MvPolynomial.mem_support_iff.mp hs)
            simp only [π, aeval_monomial, algebraMap_eq,
              Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
            split_ifs with hs1
            · have hs2 : s 2 = d - s 0 := by omega
              simp [Fin.prod_univ_three, hs1, hs2, mul_assoc]
            · simp [Fin.prod_univ_three, zero_pow hs1]
          have hπ_coeff : ∀ i ≤ d, p.coeff i =
              ∑ s ∈ h.support, if s 1 = 0 ∧ s 0 = i then coeff s h else 0 := by
            intro i _
            change (dehom (π h)).coeff i = _
            conv_lhs => rw [h.as_sum]
            rw [map_sum, map_sum, Polynomial.finsetSum_coeff]
            apply Finset.sum_congr rfl
            intro s hs
            rw [hπ_mon s hs]
            split_ifs with h1 h2 h2
            · simp [dehom, h2.2]
            · have hne : i ≠ s 0 := fun heq => h2 ⟨h1, heq.symm⟩
              simp [dehom, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
            · exact absurd h2.1 h1
            · simp
          conv_lhs => rw [h.as_sum, map_sum, Finset.sum_congr rfl hπ_mon]
          have hswap : ∑ i ∈ Finset.range (d + 1), C (p.coeff i) * (X 0 : Coordinates 2 k) ^ i * (X 2 : Coordinates 2 k) ^ (d - i) =
              ∑ s ∈ h.support, ∑ i ∈ Finset.range (d + 1),
                (if s 1 = 0 ∧ s 0 = i then C (coeff s h) * (X 0 : Coordinates 2 k) ^ i * (X 2 : Coordinates 2 k) ^ (d - i) else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro i hi
            rw [hπ_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), map_sum,
              Finset.sum_mul, Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro s _
            split_ifs <;> simp
          rw [hswap]
          apply Finset.sum_congr rfl
          intro s hs
          have hsdeg : s 0 + s 1 + s 2 = d := by
            rw [← weight_one_eq_sum]; exact hhom (MvPolynomial.mem_support_iff.mp hs)
          by_cases hs1 : s 1 = 0
          · simp only [hs1, true_and, if_true]
            rw [Finset.sum_ite_eq]
            have hmem : s 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
            simp [hmem]
          · simp [hs1]
        by_cases hq3_zero : q3 = 0
        · have hp_zero : p = 0 := by rw [hp_fac, hq3_zero, mul_zero]
          rw [hπ_eq_sum]
          simp [hp_zero]
        · have hcub_monic : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) :
              Polynomial k).Monic := by
            exact (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C 1)).mul
              (Polynomial.monic_X_sub_C 2)
          have hcub_deg : (Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 2) :
              Polynomial k).natDegree = 3 := by
            have h1_eq : (Polynomial.X - 1 : Polynomial k) = Polynomial.X - Polynomial.C 1 := by simp
            have h2_eq : (Polynomial.X - 2 : Polynomial k) = Polynomial.X - Polynomial.C 2 := by
              rw [map_ofNat]
            have h1 : (Polynomial.X * (Polynomial.X - 1) : Polynomial k).natDegree = 2 := by
              rw [h1_eq, Polynomial.Monic.natDegree_mul' Polynomial.monic_X (Polynomial.X_sub_C_ne_zero (1 : k)),
                Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
            have h2 : (Polynomial.X * (Polynomial.X - 1) : Polynomial k).Monic :=
              Polynomial.monic_X.mul (Polynomial.monic_X_sub_C (1 : k))
            rw [h2_eq, Polynomial.Monic.natDegree_mul' h2 (Polynomial.X_sub_C_ne_zero (2 : k)),
              h1, Polynomial.natDegree_X_sub_C]
          have hp_ndeg : p.natDegree = 3 + q3.natDegree := by
            rw [hp_fac, Polynomial.Monic.natDegree_mul' hcub_monic hq3_zero, hcub_deg]
          have hp_le : p.natDegree ≤ d := by
            by_contra hgt
            push Not at hgt
            have hlc : p.coeff p.natDegree = 0 := hp_deg p.natDegree hgt
            exact Polynomial.leadingCoeff_ne_zero.mpr (by
              intro hp0
              rw [hp_fac] at hp0
              exact hq3_zero ((mul_eq_zero.mp hp0).resolve_left hcub_monic.ne_zero)) hlc
          have hd3 : 3 ≤ d := by omega
          -- Homogenize q3 to degree d - 3
          let H : Coordinates 2 k :=
            ∑ j ∈ Finset.range (d - 3 + 1), C (q3.coeff j) * X 0 ^ j * X 2 ^ (d - 3 - j)
          have hπ_eq_f2H : π h = f2 * H := by
            -- Both are homogeneous of degree d in X 0, X 2 with the same dehom!
            have hdehom_f2H : dehom (f2 * H) = p := by
              rw [hp_fac, map_mul]
              congr 1
              · simp [f2, dehom, xVar, zVar]
              · simp [H, dehom]
                exact (Polynomial.as_sum_range_C_mul_X_pow' q3 (n := d - 3 + 1) (by omega)).symm
            have hπ_f2H : π (f2 * H) = f2 * H := by
              simp [f2, H, π, xVar, zVar, map_ofNat]
            have hf2H_hom : (f2 * H).IsHomogeneous d := by
              have hx : (xVar k).IsHomogeneous 1 := isHomogeneous_X k 0
              have hz : (zVar k).IsHomogeneous 1 := isHomogeneous_X k 2
              have hf2_hom : f2.IsHomogeneous 3 := by
                have h1 : (xVar k - zVar k).IsHomogeneous 1 := hx.sub hz
                have h2 : (xVar k - 2 * zVar k).IsHomogeneous 1 := by
                  simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2)
                simpa [f2, mul_assoc] using (hx.mul h1).mul h2
              have hH_hom : H.IsHomogeneous (d - 3) := by
                apply IsHomogeneous.sum
                intro j hj
                have hjle : j ≤ d - 3 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                have h1 : (C (q3.coeff j) * X 0 ^ j : Coordinates 2 k).IsHomogeneous j := by
                  simpa using IsHomogeneous.C_mul (hx.pow j) (q3.coeff j)
                have h2 : (X 2 ^ (d - 3 - j) : Coordinates 2 k).IsHomogeneous (d - 3 - j) := by
                  simpa using hz.pow (d - 3 - j)
                have hprod := h1.mul h2
                rwa [Nat.add_sub_of_le hjle] at hprod
              have := hf2_hom.mul hH_hom
              rwa [Nat.add_sub_of_le hd3] at this
            -- Apply the same reconstruction lemma to f2 * H
            have hf2H_eq_sum : f2 * H = ∑ i ∈ Finset.range (d + 1),
                C ((dehom (f2 * H)).coeff i) * X 0 ^ i * X 2 ^ (d - i) := by
              -- Use hπ_f2H and hf2H_hom
              let u := f2 * H
              have hu_mon : ∀ s ∈ u.support,
                  π (monomial s (coeff s u)) =
                    if s 1 = 0 then C (coeff s u) * X 0 ^ s 0 * X 2 ^ (d - s 0) else 0 := by
                intro s hs
                have hsdeg : s 0 + s 1 + s 2 = d := by
                  rw [← weight_one_eq_sum]; exact hf2H_hom (MvPolynomial.mem_support_iff.mp hs)
                simp only [π, aeval_monomial, algebraMap_eq,
                  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
                split_ifs with hs1
                · have hs2 : s 2 = d - s 0 := by omega
                  simp [Fin.prod_univ_three, hs1, hs2, mul_assoc]
                · simp [Fin.prod_univ_three, zero_pow hs1]
              have hu_coeff : ∀ i ≤ d, (dehom (π u)).coeff i =
                  ∑ s ∈ u.support, if s 1 = 0 ∧ s 0 = i then coeff s u else 0 := by
                intro i _
                conv_lhs => rw [u.as_sum]
                rw [map_sum, map_sum, Polynomial.finsetSum_coeff]
                apply Finset.sum_congr rfl
                intro s hs
                rw [hu_mon s hs]
                split_ifs with h1 h2 h2
                · simp [dehom, h2.2]
                · have hne : i ≠ s 0 := fun heq => h2 ⟨h1, heq.symm⟩
                  simp [dehom, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hne]
                · exact absurd h2.1 h1
                · simp
              rw [← hπ_f2H]
              change π u = ∑ i ∈ Finset.range (d + 1), C ((dehom (π u)).coeff i) * (X 0 : Coordinates 2 k) ^ i * (X 2 : Coordinates 2 k) ^ (d - i)
              conv_lhs => rw [u.as_sum, map_sum, Finset.sum_congr rfl hu_mon]
              have hswap : ∑ i ∈ Finset.range (d + 1), C ((dehom (π u)).coeff i) * (X 0 : Coordinates 2 k) ^ i * (X 2 : Coordinates 2 k) ^ (d - i) =
                  ∑ s ∈ u.support, ∑ i ∈ Finset.range (d + 1),
                    (if s 1 = 0 ∧ s 0 = i then C (coeff s u) * (X 0 : Coordinates 2 k) ^ i * (X 2 : Coordinates 2 k) ^ (d - i) else 0) := by
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl
                intro i hi
                rw [hu_coeff i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)), map_sum,
                  Finset.sum_mul, Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro s _
                split_ifs <;> simp
              rw [hswap]
              apply Finset.sum_congr rfl
              intro s hs
              have hsdeg : s 0 + s 1 + s 2 = d := by
                rw [← weight_one_eq_sum]; exact hf2H_hom (MvPolynomial.mem_support_iff.mp hs)
              by_cases hs1 : s 1 = 0
              · simp only [hs1, true_and, if_true]
                rw [Finset.sum_ite_eq]
                have hmem : s 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (by omega)
                simp [hmem]
              · simp [hs1]
            rw [hπ_eq_sum, hf2H_eq_sum, hdehom_f2H]
          rw [hπ_eq_f2H, Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
          exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨H, rfl⟩)
      have hadd := Ideal.add_mem _ hdiff hπ_mem
      simpa using hadd
    · rw [Ideal.ofList_cons, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq, sup_le_iff,
        Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
      refine ⟨?_, ?_⟩
      · change f1 ∈ ptIdeal k 0
        rw [mem_ptIdeal_of_isHomogeneous (isHomogeneous_X k 1)]
        simp
      · have hx : (xVar k).IsHomogeneous 1 := isHomogeneous_X k 0
        have hz : (zVar k).IsHomogeneous 1 := isHomogeneous_X k 2
        have hf2_hom : f2.IsHomogeneous 3 := by
          have h1 : (xVar k - zVar k).IsHomogeneous 1 := hx.sub hz
          have h2 : (xVar k - 2 * zVar k).IsHomogeneous 1 := by
            simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2)
          simpa [f2, mul_assoc] using (hx.mul h1).mul h2
        change f2 ∈ ptIdeal k 0
        rw [mem_ptIdeal_of_isHomogeneous hf2_hom]
        simp [f2, xVar, zVar]

-- Part 3: Y = mkHilbertPoint k 1 is NOT a complete intersection

-- Helper: finrank of Grading 2 k n is (n + 2) * (n + 1) / 2
lemma finrank_grading_two (k : Type u) [Field k] (n : ℕ) :
    2 * Module.finrank k (Grading 2 k n) = (n + 2) * (n + 1) := by
  let mkS (a b : ℕ) : Fin 3 →₀ ℕ :=
    Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 (n - a - b)
  let S : Finset (Fin 3 →₀ ℕ) :=
    (Finset.range (n + 1)).biUnion fun a =>
      (Finset.range (n - a + 1)).map
        ⟨fun b => mkS a b, by
          intro b1 b2 h
          have h1 := DFunLike.congr_fun h 1
          simpa [mkS] using h1⟩
  have hS_mem : ∀ s : Fin 3 →₀ ℕ, s ∈ S ↔ s 0 + s 1 + s 2 = n := by
    intro s
    simp only [S, Finset.mem_biUnion, Finset.mem_range, Finset.mem_map]
    constructor
    · rintro ⟨a, ha, b, hb, rfl⟩
      simp [mkS]
      omega
    · intro hsum
      refine ⟨s 0, by omega, s 1, by omega, ?_⟩
      ext j
      fin_cases j <;> (simp [mkS]; try omega)
  -- Basis of Grading 2 k n indexed by S
  let b : S → Grading 2 k n := fun s =>
    ⟨monomial s.1 1, by
      apply isHomogeneous_monomial (1 : k)
      rw [degree_eq_sum]
      exact (hS_mem s.1).mp s.2⟩
  have hb_li : LinearIndependent k b := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    have hcoeff := congr_arg (fun f : Grading 2 k n => coeff s.1 f.1) hg
    simp only [ZeroMemClass.coe_zero, coeff_zero, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      coeff_sum, coeff_smul, smul_eq_mul, b, coeff_monomial] at hcoeff
    rw [Finset.sum_eq_single s] at hcoeff
    · simpa using hcoeff
    · intro t _ hts
      have hne : t.1 ≠ s.1 := fun h => hts (Subtype.ext h)
      simp [hne]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hb_span : ⊤ ≤ Submodule.span k (Set.range b) := by
    intro f _
    have hf : f = ∑ s : S, coeff s.1 f.1 • b s := by
      apply Subtype.ext
      ext t
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, coeff_sum, coeff_smul,
        smul_eq_mul, b, coeff_monomial]
      by_cases ht : t ∈ S
      · rw [Finset.sum_eq_single ⟨t, ht⟩]
        · simp
        · intro s _ hst
          have hne : s.1 ≠ t := fun h => hst (Subtype.ext h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · by_contra hne
          have hdeg : t 0 + t 1 + t 2 = n := by
            rw [← weight_one_eq_sum]; exact f.2 hne
          exact ht ((hS_mem t).mpr hdeg)
        · intro s _
          have hne : s.1 ≠ t := fun h => ht (h ▸ s.2)
          simp [hne]
    rw [hf]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  let basis := Module.Basis.mk hb_li hb_span
  rw [Module.finrank_eq_card_basis basis, Fintype.card_coe]
  -- Compute 2 * S.card = (n + 2) * (n + 1)
  have hcard : S.card = ∑ a ∈ Finset.range (n + 1), (n - a + 1) := by
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro a _
      rw [Finset.card_map, Finset.card_range]
    · intro a1 _ a2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro s hs1 hs2
      simp only [Finset.mem_map, Finset.mem_range] at hs1 hs2
      obtain ⟨b1, _, rfl⟩ := hs1
      obtain ⟨b2, _, hbeq⟩ := hs2
      have h0 := DFunLike.congr_fun hbeq 0
      simp [mkS] at h0
      exact hne h0.symm
  rw [hcard]
  have hsum : ∀ m, 2 * ∑ a ∈ Finset.range (m + 1), (m - a + 1) = (m + 2) * (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ']
      have hsub : ∀ a ∈ Finset.range (k + 1), k + 1 - (a + 1) + 1 = k - a + 1 := fun a _ => by omega
      rw [Finset.sum_congr rfl hsub, mul_add, ih]
      simp only [Nat.sub_zero]
      ring
  exact hsum n

-- Hilbert function step for adding one homogeneous regular element
lemma finrank_quot_step (k : Type u) [Field k]
    (I : Ideal (Coordinates 2 k)) (hI : I.IsHomogeneous (Grading 2 k))
    (f : Coordinates 2 k) (d : ℕ) (hf : f.IsHomogeneous d)
    (hreg : IsSMulRegular (Coordinates 2 k ⧸ I) f) (n : ℕ) (hn : d ≤ n) :
    Module.finrank k ((Grading 2 k n).map (Ideal.Quotient.mkₐ k (I ⊔ Ideal.span {f})).toLinearMap) +
      Module.finrank k ((Grading 2 k (n - d)).map (Ideal.Quotient.mkₐ k I).toLinearMap) =
      Module.finrank k ((Grading 2 k n).map (Ideal.Quotient.mkₐ k I).toLinearMap) := by
  let M_n := (Grading 2 k n).map (Ideal.Quotient.mkₐ k I).toLinearMap
  let M_nd := (Grading 2 k (n - d)).map (Ideal.Quotient.mkₐ k I).toLinearMap
  let N_n := (Grading 2 k n).map (Ideal.Quotient.mkₐ k (I ⊔ Ideal.span {f})).toLinearMap
  have hfd_grading : ∀ m, Module.Finite k (Grading 2 k m) := by
    intro m
    have hpos : 0 < Module.finrank k (Grading 2 k m) := by
      have h1 := finrank_grading_two k m
      have h2 : 2 ≤ (m + 2) * (m + 1) := by nlinarith
      omega
    exact Module.finite_of_finrank_pos hpos
  have : Module.Finite k M_n := Module.Finite.map _ _
  have : Module.Finite k M_nd := Module.Finite.map _ _
  -- Quotient map π : M_n →ₗ[k] N_n
  let qI : Coordinates 2 k ⧸ I →ₐ[k] Coordinates 2 k ⧸ (I ⊔ Ideal.span {f}) :=
    Ideal.Quotient.factorₐ k (le_sup_left : I ≤ I ⊔ Ideal.span {f})
  have hπ_maps : ∀ x ∈ M_n, qI x ∈ N_n := by
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨g, hg, rfl⟩
  let π : M_n →ₗ[k] N_n :=
    { toFun := fun x => ⟨qI x.1, hπ_maps x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (map_add qI x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul qI r x.1) }
  have hπ_surj : Function.Surjective π := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨Ideal.Quotient.mkₐ k I g, ⟨g, hg, rfl⟩⟩, rfl⟩
  -- Multiplication map μ : M_nd →ₗ[k] M_n
  have hμ_maps : ∀ x ∈ M_nd, f • x ∈ M_n := by
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨f * g, ?_, ?_⟩
    · have hprod := hf.mul hg
      rwa [Nat.add_sub_of_le hn] at hprod
    · rfl
  let μ : M_nd →ₗ[k] M_n :=
    { toFun := fun x => ⟨f • x.1, hμ_maps x.1 x.2⟩
      map_add' := fun x y => Subtype.ext (smul_add f x.1 y.1)
      map_smul' := fun r x => Subtype.ext (smul_comm f r x.1) }
  have hμ_inj : Function.Injective μ := by
    intro x y hxy
    exact Subtype.ext (hreg (congr_arg Subtype.val hxy))
  have hker_eq_range : LinearMap.ker π = LinearMap.range μ := by
    ext ⟨x, hx⟩
    simp only [LinearMap.mem_ker, LinearMap.mem_range, Subtype.ext_iff, ZeroMemClass.coe_zero]
    constructor
    · intro hqx
      obtain ⟨g, hg, rfl⟩ := hx
      change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) g = 0 at hqx
      rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup] at hqx
      obtain ⟨u, hu, v, hv, huv⟩ := hqx
      rw [Ideal.mem_span_singleton] at hv
      obtain ⟨w, rfl⟩ := hv
      -- Take degree n homogeneous component of u + f * w = g
      have hgn : homogeneousComponent n g = g := isHomogeneous_component_self hg
      have hdec : (DirectSum.decompose (Grading 2 k) u n : Coordinates 2 k) =
          homogeneousComponent n u := by
        classical
        have hsum := (DirectSum.sum_support_decompose (Grading 2 k) u).symm
        conv_rhs => rw [hsum, map_sum]
        have hterm : ∀ i ∈ (DirectSum.decompose (Grading 2 k) u).support,
            homogeneousComponent n (DirectSum.decompose (Grading 2 k) u i : Coordinates 2 k) =
              if i = n then (DirectSum.decompose (Grading 2 k) u n : Coordinates 2 k) else 0 := by
          intro i _
          have hi : ((DirectSum.decompose (Grading 2 k) u i : Coordinates 2 k)).IsHomogeneous i :=
            (DirectSum.decompose (Grading 2 k) u i).2
          split_ifs with h
          · subst h; exact isHomogeneous_component_self hi
          · exact homogeneousComponent_eq_zero' n _ fun s hs => by
              have := hi (MvPolynomial.mem_support_iff.mp hs)
              rw [degree_eq_sum, ← weight_one_eq_sum, this]
              exact h
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · simp at hmem
          rw [hmem]
          rfl
      have hun : homogeneousComponent n u ∈ I := hdec ▸ hI n hu
      have hfw : homogeneousComponent n (f * w) = f * homogeneousComponent (n - d) w := by
        conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent w]
        rw [Finset.mul_sum, map_sum]
        have hterm : ∀ j ∈ Finset.range (w.totalDegree + 1),
            homogeneousComponent n (f * homogeneousComponent j w) =
              if j = n - d then f * homogeneousComponent (n - d) w else 0 := by
          intro j _
          have hprod := hf.mul (homogeneousComponent_isHomogeneous j w)
          split_ifs with hj
          · subst hj
            rw [Nat.add_sub_of_le hn] at hprod
            exact isHomogeneous_component_self hprod
          · exact homogeneousComponent_eq_zero' n _ fun s hs => by
              have := hprod (MvPolynomial.mem_support_iff.mp hs)
              rw [degree_eq_sum, ← weight_one_eq_sum, this]
              omega
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
        split_ifs with hmem
        · rfl
        · symm
          have hgt : w.totalDegree < n - d := by
            simp only [Finset.mem_range] at hmem; omega
          have h0 : homogeneousComponent (n - d) w = 0 := by
            ext s
            rw [coeff_homogeneousComponent, coeff_zero]
            split_ifs with hs
            · by_contra hne
              have hle : s.degree ≤ w.totalDegree :=
                Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum fun _ m => m)
                  (MvPolynomial.mem_support_iff.mpr hne)
              omega
            · rfl
          rw [h0, mul_zero]
      have hg_eq : g = homogeneousComponent n u + f * homogeneousComponent (n - d) w := by
        rw [← hgn, ← huv, map_add, hfw]
      refine ⟨⟨Ideal.Quotient.mkₐ k I (homogeneousComponent (n - d) w),
        ⟨homogeneousComponent (n - d) w, homogeneousComponent_isHomogeneous (n - d) w, rfl⟩⟩, ?_⟩
      change f • Ideal.Quotient.mk I (homogeneousComponent (n - d) w) = Ideal.Quotient.mk I g
      rw [hg_eq, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hun, zero_add, map_mul]
      rfl
    · rintro ⟨⟨y, hy⟩, hyx⟩
      obtain ⟨w, hw, rfl⟩ := hy
      change f • Ideal.Quotient.mk I w = x at hyx
      change qI x = 0
      rw [← hyx]
      change Ideal.Quotient.mk (I ⊔ Ideal.span {f}) (f * w) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton.mpr ⟨w, rfl⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hker_eq_range,
    LinearMap.finrank_range_of_inj hμ_inj] at hrn
  exact hrn

set_option maxHeartbeats 800000 in
lemma mkHilbertPoint_one_not_isCI (k : Type u) [Field k] [CharZero k] :
    ¬ IsCompleteIntersection (mkHilbertPoint k 1) := by
  classical
  rintro ⟨L, hdeg, hreg, hid⟩
  change ptIdeal k 1 = Ideal.ofList L at hid
  -- Step 1: Every f in L has degree ≥ 2
  have hdeg2 : ∀ f ∈ L, ∃ d, 2 ≤ d ∧ f.IsHomogeneous d := by
    intro f hf
    obtain ⟨d, hdpos, hfhom⟩ := hdeg f hf
    refine ⟨d, ?_, hfhom⟩
    by_contra hlt
    have hd1 : d = 1 := by omega
    subst hd1
    have hfmem : f ∈ ptIdeal k 1 := by
      rw [hid]
      exact Ideal.subset_span hf
    rw [mem_ptIdeal_of_isHomogeneous hfhom] at hfmem
    -- f is homogeneous of degree 1, so f = a X 0 + b X 1 + c X 2
    have hf0 : f = 0 := by
      ext s
      rw [coeff_zero]
      by_contra hne
      have hsdeg : s 0 + s 1 + s 2 = 1 := by
        rw [← weight_one_eq_sum]; exact hfhom hne
      -- Compute f as linear combination of X 0, X 1, X 2
      have hlin : f = C (coeff (Finsupp.single 0 1) f) * X 0 +
          C (coeff (Finsupp.single 1 1) f) * X 1 +
          C (coeff (Finsupp.single 2 1) f) * X 2 := by
        ext t
        by_cases ht : t 0 + t 1 + t 2 = 1
        · have ht_cases : t = Finsupp.single 0 1 ∨ t = Finsupp.single 1 1 ∨ t = Finsupp.single 2 1 := by
            have h0 : t 0 ≤ 1 := by omega
            have h1 : t 1 ≤ 1 := by omega
            have h2 : t 2 ≤ 1 := by omega
            interval_cases ht0 : t 0 <;> interval_cases ht1 : t 1
            · right; right; ext j; fin_cases j <;> (simp [ht0, ht1]; try omega)
            · right; left; ext j; fin_cases j <;> (simp [ht0, ht1]; try omega)
            · left; ext j; fin_cases j <;> (simp [ht0, ht1]; try omega)
            · omega
          rcases ht_cases with rfl | rfl | rfl <;>
            simp [coeff_C_mul, coeff_X, Finsupp.single_eq_single_iff]
        · have hft : coeff t f = 0 := by
            by_contra h
            have := hfhom h
            rw [weight_one_eq_sum] at this
            exact ht this
          have hne0 : t ≠ Finsupp.single 0 1 := fun h => ht (by rw [h]; simp)
          have hne1 : t ≠ Finsupp.single 1 1 := fun h => ht (by rw [h]; simp)
          have hne2 : t ≠ Finsupp.single 2 1 := fun h => ht (by rw [h]; simp)
          simp [hft, coeff_C_mul, coeff_X, hne0.symm, hne1.symm, hne2.symm]
      have h001 := hfmem.1
      have h101 := hfmem.2.1
      have h211 := hfmem.2.2
      rw [hlin] at h001 h101 h211
      simp at h001 h101 h211
      have hc2 : coeff (Finsupp.single 2 1) f = 0 := h001
      have hc0 : coeff (Finsupp.single 0 1) f = 0 := by rw [hc2, add_zero] at h101; exact h101
      have hc1 : coeff (Finsupp.single 1 1) f = 0 := by rw [hc0, hc2] at h211; simpa using h211
      rw [hc0, hc1, hc2] at hlin
      simp only [map_zero, zero_mul, add_zero] at hlin
      exact hne (by rw [hlin, coeff_zero])
    -- But 0 cannot be in a regular sequence!
    obtain ⟨i, hi, hfi⟩ := List.getElem_of_mem hf
    have hreg_i := hreg.regular_mod_prev i hi
    have hsmul_i : (Ideal.ofList (L.take i) •
        (⊤ : Submodule (Coordinates 2 k) (Coordinates 2 k))) = Ideal.ofList (L.take i) := by
      rw [smul_eq_mul, Ideal.mul_top]
    rw [hfi, hf0, hsmul_i] at hreg_i
    have htop_ne : Ideal.ofList (L.take i) ≠ ⊤ := by
      intro heq
      apply hreg.top_ne_smul
      rw [smul_eq_mul, Ideal.mul_top]
      apply le_antisymm _ le_top
      rw [← heq, Ideal.ofList, Ideal.ofList]
      exact Ideal.span_mono (fun x hx => List.mem_of_mem_take hx)
    have h10 : Ideal.Quotient.mk (Ideal.ofList (L.take i)) (1 : Coordinates 2 k) ≠
        Ideal.Quotient.mk (Ideal.ofList (L.take i)) 0 := by
      intro heq
      rw [Ideal.Quotient.eq, sub_zero] at heq
      exact htop_ne ((Ideal.eq_top_iff_one _).mpr heq)
    exact h10 (hreg_i (by simp))
  -- Step 2: Every degree-2 element of ptIdeal k 1 is in Submodule.span k (L.toFinset)
  have hdeg2_span : ∀ g ∈ ptIdeal k 1, g.IsHomogeneous 2 →
      g ∈ Submodule.span k (L.toFinset : Set (Coordinates 2 k)) := by
    intro g hg hghom
    rw [hid, Ideal.ofList, Ideal.span, Submodule.mem_span_set] at hg
    obtain ⟨c, hc_supp, hc⟩ := hg
    -- Take degree-2 homogeneous component of ∑ f ∈ c.support, c f * f = g
    have hcomp : g = ∑ f ∈ c.support,
        homogeneousComponent 2 (c f * f) := by
      rw [← isHomogeneous_component_self hghom, ← hc, Finsupp.sum, map_sum]
      rfl
    rw [hcomp]
    apply Submodule.sum_mem
    intro f hf_supp
    have hfL : f ∈ L := hc_supp hf_supp
    obtain ⟨d, hd2, hfhom⟩ := hdeg2 f hfL
    have hterm : homogeneousComponent 2 (c f * f) =
        if d = 2 then coeff 0 (c f) • f else 0 := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent (c f)]
      rw [Finset.sum_mul, map_sum]
      have h1 : ∀ j ∈ Finset.range ((c f).totalDegree + 1),
          homogeneousComponent 2 (homogeneousComponent j (c f) * f) =
            if j = 0 ∧ d = 2 then homogeneousComponent 0 (c f) * f else 0 := by
        intro j _
        have hprod := (homogeneousComponent_isHomogeneous j (c f)).mul hfhom
        split_ifs with h
        · obtain ⟨rfl, rfl⟩ := h
          exact isHomogeneous_component_self (by simpa using hprod)
        · exact homogeneousComponent_eq_zero' 2 _ fun s hs => by
            have := hprod (MvPolynomial.mem_support_iff.mp hs)
            rw [degree_eq_sum, ← weight_one_eq_sum, this]
            omega
      rw [Finset.sum_congr rfl h1]
      split_ifs with hd
      · subst hd
        simp only [and_true]
        rw [Finset.sum_ite_eq']
        have h0mem : 0 ∈ Finset.range ((c f).totalDegree + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
        simp only [h0mem, if_true]
        have hc0 : homogeneousComponent 0 (c f) = C (coeff 0 (c f)) := by
          ext s
          rw [coeff_homogeneousComponent, coeff_C]
          split_ifs with h1 h2 h2
          · subst h2; rfl
          · exfalso; apply h2; ext j
            rw [degree_eq_sum] at h1
            fin_cases j <;> simp <;> omega
          · exfalso; exact h1 (by subst h2; simp)
          · rfl
        rw [hc0, C_mul']
      · simp [hd]
    rw [hterm]
    split_ifs
    · exact Submodule.smul_mem _ _ (Submodule.subset_span (List.mem_toFinset.mpr hfL))
    · exact Submodule.zero_mem _
  -- Step 3: Three linearly independent degree-2 elements in ptIdeal k 1 imply L.length ≥ 3
  let q1 : Coordinates 2 k := yVar k * (xVar k - 2 * zVar k)
  let q2 : Coordinates 2 k := yVar k * (yVar k - zVar k)
  let q3 : Coordinates 2 k := xVar k * (xVar k - zVar k) - 2 * yVar k * zVar k
  have hq_mem : ∀ i : Fin 3, (![q1, q2, q3] i) ∈
      Submodule.span k (L.toFinset : Set (Coordinates 2 k)) := by
    intro i
    have hx : (xVar k).IsHomogeneous 1 := isHomogeneous_X k 0
    have hy : (yVar k).IsHomogeneous 1 := isHomogeneous_X k 1
    have hz : (zVar k).IsHomogeneous 1 := isHomogeneous_X k 2
    have hq1_hom : q1.IsHomogeneous 2 :=
      hy.mul (by simpa [map_ofNat] using hx.sub (IsHomogeneous.C_mul hz 2))
    have hq2_hom : q2.IsHomogeneous 2 := hy.mul (hy.sub hz)
    have hq3_hom : q3.IsHomogeneous 2 :=
      (hx.mul (hx.sub hz)).sub
        (by simpa [mul_assoc, map_ofNat] using (IsHomogeneous.C_mul hy 2).mul hz)
    fin_cases i
    · dsimp
      apply hdeg2_span q1 _ hq1_hom
      rw [mem_ptIdeal_of_isHomogeneous hq1_hom]
      simp [q1, xVar, yVar, zVar]
    · dsimp
      apply hdeg2_span q2 _ hq2_hom
      rw [mem_ptIdeal_of_isHomogeneous hq2_hom]
      simp [q2, yVar, zVar]
    · dsimp
      apply hdeg2_span q3 _ hq3_hom
      rw [mem_ptIdeal_of_isHomogeneous hq3_hom]
      refine ⟨by simp [q3, xVar, yVar, zVar], by simp [q3, xVar, yVar, zVar], ?_⟩
      simp [q3, xVar, yVar, zVar]
      norm_num
  have hq_li : LinearIndependent k (![q1, q2, q3] : Fin 3 → Coordinates 2 k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hcoeff : ∀ s : Fin 3 →₀ ℕ,
        g 0 * coeff s q1 + g 1 * coeff s q2 + g 2 * coeff s q3 = 0 := by
      intro s
      have := congr_arg (coeff s) hg
      simpa [Fin.sum_univ_three, coeff_sum, coeff_smul, smul_eq_mul] using this
    let m01 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
    let m12 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
    let m02 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
    let m11 : Fin 3 →₀ ℕ := Finsupp.single 1 2
    let m00 : Fin 3 →₀ ℕ := Finsupp.single 0 2
    have hq1_eq : q1 = monomial m01 (1 : k) - monomial m12 (2 : k) := by
      simp only [q1, xVar, yVar, zVar, mul_sub, X, m01, m12]
      rw [monomial_mul, add_comm (Finsupp.single (1 : Fin 3) 1), one_mul]
      congr 1
      have h2 : (2 : Coordinates 2 k) = monomial 0 (2 : k) := by
        rw [monomial_zero']; exact (map_ofNat C 2).symm
      rw [h2, monomial_mul, monomial_mul]
      simp
    have hq2_eq : q2 = monomial m11 (1 : k) - monomial m12 (1 : k) := by
      simp only [q2, yVar, zVar, mul_sub, X, m11, m12]
      rw [monomial_mul, monomial_mul, ← Finsupp.single_add, one_mul]
    have hq3_eq : q3 = monomial m00 (1 : k) - monomial m02 (1 : k) - monomial m12 (2 : k) := by
      simp only [q3, xVar, yVar, zVar, mul_sub, X, m00, m02, m12]
      rw [monomial_mul, monomial_mul, ← Finsupp.single_add, one_mul]
      congr 1
      have h2 : (2 : Coordinates 2 k) = monomial 0 (2 : k) := by
        rw [monomial_zero']; exact (map_ofNat C 2).symm
      rw [h2, monomial_mul, monomial_mul]
      simp
    have hne : m01 ≠ m12 ∧ m01 ≠ m11 ∧ m01 ≠ m00 ∧ m01 ≠ m02 ∧
        m11 ≠ m12 ∧ m11 ≠ m00 ∧ m11 ≠ m02 ∧
        m00 ≠ m12 ∧ m00 ≠ m02 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
      · have := DFunLike.congr_fun h 0; simp [m01, m12] at this
      · have := DFunLike.congr_fun h 0; simp [m01, m11] at this
      · have := DFunLike.congr_fun h 1; simp [m01, m00] at this
      · have := DFunLike.congr_fun h 1; simp [m01, m02] at this
      · have := DFunLike.congr_fun h 2; simp [m11, m12] at this
      · have := DFunLike.congr_fun h 0; simp [m11, m00] at this
      · have := DFunLike.congr_fun h 0; simp [m11, m02] at this
      · have := DFunLike.congr_fun h 1; simp [m00, m12] at this
      · have := DFunLike.congr_fun h 2; simp [m00, m02] at this
    fin_cases i
    · have := hcoeff m01
      simp only [hq1_eq, hq2_eq, hq3_eq, coeff_sub, coeff_monomial, if_true,
        hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm, if_false,
        sub_zero, mul_one, mul_zero, add_zero] at this
      exact this
    · have := hcoeff m11
      simp only [hq1_eq, hq2_eq, hq3_eq, coeff_sub, coeff_monomial, if_true,
        hne.2.1, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.1.symm, if_false,
        sub_zero, mul_one, mul_zero, zero_add, add_zero] at this
      exact this
    · have := hcoeff m00
      simp only [hq1_eq, hq2_eq, hq3_eq, coeff_sub, coeff_monomial, if_true,
        hne.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1.symm, hne.2.2.2.2.2.2.2.2.symm, if_false,
        sub_zero, mul_one, mul_zero, zero_add] at this
      exact this
  have hlen3 : 3 ≤ L.length := by
    let S := Submodule.span k (L.toFinset : Set (Coordinates 2 k))
    let qS : Fin 3 → S := fun i => ⟨![q1, q2, q3] i, hq_mem i⟩
    have hqS_li : LinearIndependent k qS := by
      have : (Submodule.subtype S) ∘ qS = ![q1, q2, q3] := rfl
      exact LinearIndependent.of_comp S.subtype (by rwa [this])
    have hfin1 : 3 ≤ Module.finrank k S := by
      have : Module.Finite k S := Module.Finite.span_of_finite k L.toFinset.finite_toSet
      simpa using hqS_li.fintype_card_le_finrank
    have hfin2 : Module.finrank k S ≤ L.toFinset.card := by
      simpa using finrank_span_le_card (R := k) (L.toFinset : Set (Coordinates 2 k))
    have hfin3 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    omega
  -- Step 4: Since L.length ≥ 3, the Hilbert function vanishes for large n, contradicting P = 3
  obtain ⟨d0, hd0_pos, hf0_hom⟩ := hdeg L[0] (List.getElem_mem (by omega))
  obtain ⟨d1, hd1_pos, hf1_hom⟩ := hdeg L[1] (List.getElem_mem (by omega))
  obtain ⟨d2, hd2_pos, hf2_hom⟩ := hdeg L[2] (List.getElem_mem (by omega))
  let I0 : Ideal (Coordinates 2 k) := Ideal.ofList (L.take 0)
  let I1 : Ideal (Coordinates 2 k) := Ideal.ofList (L.take 1)
  let I2 : Ideal (Coordinates 2 k) := Ideal.ofList (L.take 2)
  let I3 : Ideal (Coordinates 2 k) := Ideal.ofList (L.take 3)
  let h : Ideal (Coordinates 2 k) → ℕ → ℕ := fun I n =>
    Module.finrank k ((Grading 2 k n).map (Ideal.Quotient.mkₐ k I).toLinearMap)
  have hI0_bot : I0 = ⊥ := by simp [I0]
  have hI1_eq : I1 = I0 ⊔ Ideal.span {L[0]} := by
    have : L.take 1 = [L[0]] := by
      cases L with
      | nil => simp at hlen3
      | cons a t => simp
    simp [I1, I0, this]
  have hI2_eq : I2 = I1 ⊔ Ideal.span {L[1]} := by
    have htake : L.take 2 = L.take 1 ++ [L[1]] := List.take_succ_eq_append_getElem (by omega)
    change Ideal.ofList (L.take 2) = Ideal.ofList (L.take 1) ⊔ Ideal.span {L[1]}
    rw [htake, Ideal.ofList_append, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
  have hI3_eq : I3 = I2 ⊔ Ideal.span {L[2]} := by
    have htake : L.take 3 = L.take 2 ++ [L[2]] := List.take_succ_eq_append_getElem (by omega)
    change Ideal.ofList (L.take 3) = Ideal.ofList (L.take 2) ⊔ Ideal.span {L[2]}
    rw [htake, Ideal.ofList_append, Ideal.ofList_cons, Ideal.ofList_nil, sup_bot_eq]
  have hI_hom : ∀ j ≤ L.length, (Ideal.ofList (L.take j)).IsHomogeneous (Grading 2 k) := by
    intro j _
    rw [Ideal.ofList]
    apply Ideal.homogeneous_span (Grading 2 k)
    intro f hf
    obtain ⟨d, _, hfh⟩ := hdeg f (List.mem_of_mem_take hf)
    exact ⟨d, hfh⟩
  have hreg_of : ∀ i (hi : i < L.length),
      IsSMulRegular (Coordinates 2 k ⧸ Ideal.ofList (L.take i)) L[i] := by
    intro i hi
    have h := hreg.regular_mod_prev i hi
    have hsmul : (Ideal.ofList (L.take i) • (⊤ : Submodule (Coordinates 2 k) (Coordinates 2 k))) =
        Ideal.ofList (L.take i) := by rw [smul_eq_mul, Ideal.mul_top]
    rwa [hsmul] at h
  have hh0 : ∀ n, 2 * h I0 n = (n + 2) * (n + 1) := by
    intro n
    have hinj : Function.Injective (Ideal.Quotient.mkₐ k I0).toLinearMap := by
      rw [hI0_bot]
      intro a b hab
      change Ideal.Quotient.mk ⊥ a = Ideal.Quotient.mk ⊥ b at hab
      rw [Ideal.Quotient.eq, Ideal.mem_bot] at hab
      exact sub_eq_zero.mp hab
    have hfin : h I0 n = Module.finrank k (Grading 2 k n) :=
      (Submodule.equivMapOfInjective (Ideal.Quotient.mkₐ k I0).toLinearMap hinj (Grading 2 k n)).finrank_eq.symm
    rw [hfin, finrank_grading_two]
  have hstep1 : ∀ n, d0 ≤ n → h I1 n + h I0 (n - d0) = h I0 n := by
    intro n hn
    rw [hI1_eq]
    exact finrank_quot_step k I0 (hI_hom 0 (by omega)) L[0] d0 hf0_hom (hreg_of 0 (by omega)) n hn
  have hstep2 : ∀ n, d1 ≤ n → h I2 n + h I1 (n - d1) = h I1 n := by
    intro n hn
    rw [hI2_eq]
    exact finrank_quot_step k I1 (hI_hom 1 (by omega)) L[1] d1 hf1_hom (hreg_of 1 (by omega)) n hn
  have hstep3 : ∀ n, d2 ≤ n → h I3 n + h I2 (n - d2) = h I2 n := by
    intro n hn
    rw [hI3_eq]
    exact finrank_quot_step k I2 (hI_hom 2 (by omega)) L[2] d2 hf2_hom (hreg_of 2 (by omega)) n hn
  -- Compute in ℤ to avoid Nat subtraction issues
  have hZ0 : ∀ n, (2 : ℤ) * h I0 n = (n + 2) * (n + 1) := by
    intro n; exact_mod_cast hh0 n
  have hZ1 : ∀ n, d0 ≤ n → (2 : ℤ) * h I1 n = (d0 : ℤ) * (2 * n + 3 - d0) := by
    intro n hn
    have hs : (h I1 n : ℤ) + h I0 (n - d0) = h I0 n := by exact_mod_cast hstep1 n hn
    have h1 := hZ0 n
    have h2 := hZ0 (n - d0)
    have hsub : ((n - d0 : ℕ) : ℤ) = (n : ℤ) - d0 := Nat.cast_sub hn
    rw [hsub] at h2
    linarith
  have hZ2 : ∀ n, d0 + d1 ≤ n → (2 : ℤ) * h I2 n = 2 * d0 * d1 := by
    intro n hn
    have hs : (h I2 n : ℤ) + h I1 (n - d1) = h I1 n := by exact_mod_cast hstep2 n (by omega)
    have h1 := hZ1 n (by omega)
    have h2 := hZ1 (n - d1) (by omega)
    have hsub : ((n - d1 : ℕ) : ℤ) = (n : ℤ) - d1 := Nat.cast_sub (by omega)
    rw [hsub] at h2
    linarith
  have hZ3 : ∀ n, d0 + d1 + d2 ≤ n → h I3 n = 0 := by
    intro n hn
    have hs : (h I3 n : ℤ) + h I2 (n - d2) = h I2 n := by exact_mod_cast hstep3 n (by omega)
    have h1 := hZ2 n (by omega)
    have h2 := hZ2 (n - d2) (by omega)
    have hzero : (h I3 n : ℤ) = 0 := by linarith
    exact_mod_cast hzero
  -- Compare with HasHilbertPolynomial (ptIdeal k 1) (Polynomial.C 3)
  obtain ⟨bound, hbound⟩ := ptIdeal_hasHilbertPolynomial k 1
  let n := max bound (d0 + d1 + d2)
  have hn_bound : bound ≤ n := le_max_left _ _
  have hn_deg : d0 + d1 + d2 ≤ n := le_max_right _ _
  have h3 : (h (ptIdeal k 1) n : ℚ) = 3 := by
    simpa [h] using hbound n hn_bound
  have hI3_le : I3 ≤ ptIdeal k 1 := by
    change Ideal.ofList (L.take 3) ≤ ptIdeal k 1
    rw [hid, Ideal.ofList, Ideal.ofList]
    exact Ideal.span_mono (fun x hx => List.mem_of_mem_take hx)
  have hle : h (ptIdeal k 1) n ≤ h I3 n := by
    let q : Coordinates 2 k ⧸ I3 →ₐ[k] Coordinates 2 k ⧸ ptIdeal k 1 :=
      Ideal.Quotient.factorₐ k hI3_le
    let f_surj : ((Grading 2 k n).map (Ideal.Quotient.mkₐ k I3).toLinearMap) →ₗ[k]
        ((Grading 2 k n).map (Ideal.Quotient.mkₐ k (ptIdeal k 1)).toLinearMap) :=
      { toFun := fun x => ⟨q x.1, by obtain ⟨g, hg, hgx⟩ := x.2; exact ⟨g, hg, by rw [← hgx]; rfl⟩⟩
        map_add' := fun x y => Subtype.ext (map_add q x.1 y.1)
        map_smul' := fun r x => Subtype.ext (map_smul q r x.1) }
    have hsurj : Function.Surjective f_surj := by
      rintro ⟨_, g, hg, rfl⟩
      exact ⟨⟨Ideal.Quotient.mkₐ k I3 g, ⟨g, hg, rfl⟩⟩, rfl⟩
    have : Module.Finite k (Grading 2 k n) :=
      Module.finite_of_finrank_pos (by
        have h1 := finrank_grading_two k n
        have h2 : 2 ≤ (n + 2) * (n + 1) := by nlinarith
        omega)
    have : Module.Finite k ((Grading 2 k n).map (Ideal.Quotient.mkₐ k I3).toLinearMap) :=
      Module.Finite.map _ _
    exact LinearMap.finrank_le_finrank_of_surjective hsurj
  have hzero : h (ptIdeal k 1) n = 0 := Nat.le_zero.mp (hle.trans (hZ3 n hn_deg).le)
  rw [hzero] at h3
  norm_num at h3

-- Part 4: Irreducibility of (Polynomial k →ₐ[k] k)
lemma rationalPoints_isIrreducible (k : Type u) [Field k] [IsAlgClosed k] :
    IsIrreducible (Set.univ : Set (Polynomial k →ₐ[k] k)) := by
  classical
  refine ⟨⟨Polynomial.aeval 0, trivial⟩, ?_⟩
  intro U V hU hV ⟨p, _, hpU⟩ ⟨q, _, hqV⟩
  -- Unpack induced topology from PrimeSpectrum (Polynomial k)
  rw [isOpen_induced_iff] at hU hV
  obtain ⟨U', hU', rfl⟩ := hU
  obtain ⟨V', hV', rfl⟩ := hV
  let f : (Polynomial k →ₐ[k] k) → PrimeSpectrum (Polynomial k) :=
    fun r => PrimeSpectrum.comap r.toRingHom ⟨⊥, Ideal.isPrime_bot⟩
  have hbasis := PrimeSpectrum.isTopologicalBasis_basic_opens (R := Polynomial k)
  obtain ⟨_, ⟨g1, rfl⟩, hp1, h1U⟩ := hbasis.isOpen_iff.mp hU' (f p) hpU
  obtain ⟨_, ⟨g2, rfl⟩, hq2, h2V⟩ := hbasis.isOpen_iff.mp hV' (f q) hqV
  have hg1_ne : g1 ≠ 0 := by
    intro h0; rw [h0] at hp1
    exact hp1 (Ideal.zero_mem _)
  have hg2_ne : g2 ≠ 0 := by
    intro h0; rw [h0] at hq2
    exact hq2 (Ideal.zero_mem _)
  have hg12_ne : g1 * g2 ≠ 0 := mul_ne_zero hg1_ne hg2_ne
  -- k is infinite, so there exists c : k with (g1 * g2).eval c ≠ 0
  have hfin : Set.Finite {c : k | (g1 * g2).IsRoot c} := by
    have : {c : k | (g1 * g2).IsRoot c} ⊆ ((g1 * g2).roots.toFinset : Set k) := by
      intro c hc
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg12_ne).mpr hc))
    exact (g1 * g2).roots.toFinset.finite_toSet.subset this
  obtain ⟨c, hc⟩ := (Set.infinite_univ.sdiff hfin).nonempty
  have hne : (g1 * g2).eval c ≠ 0 := hc.2
  rw [Polynomial.eval_mul] at hne
  let r : Polynomial k →ₐ[k] k := Polynomial.aeval c
  refine ⟨r, trivial, h1U ?_, h2V ?_⟩
  · change g1 ∉ (f r).asIdeal
    simp only [f, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_bot,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, r, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id]
    exact left_ne_zero_of_mul hne
  · change g2 ∉ (f r).asIdeal
    simp only [f, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.mem_bot,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, r, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map,
      Algebra.algebraMap_self, Polynomial.map_id]
    exact right_ne_zero_of_mul hne

end OMA.P_mo_272700

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_272700.main) := by
  intro hmain
  let k := AlgebraicClosure (ULift.{_} ℚ)
  have : CharZero (ULift.{_} ℚ) := ⟨fun m n h => by
    have := congr_arg ULift.down h
    exact Nat.cast_injective this⟩
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap (ULift ℚ) k).injective
  let F := OMA.P_mo_272700.threePointFamily k
  have hcont : Continuous F.fiber := by
    rw [continuous_def]
    intro U hU
    exact hU (Polynomial k) F
  have hirr : IsIrreducible (Set.range F.fiber) := by
    rw [← Set.image_univ]
    exact (OMA.P_mo_272700.rationalPoints_isIrreducible k).image F.fiber hcont.continuousOn
  obtain ⟨H, hH, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hirr
  let p0 : Polynomial k →ₐ[k] k := Polynomial.aeval 0
  let p1 : Polynomial k →ₐ[k] k := Polynomial.aeval 1
  have hX_eq : F.fiber p0 = OMA.P_mo_272700.mkHilbertPoint k 0 := by
    simp [F, OMA.P_mo_272700.threePointFamily, p0]
  have hY_eq : F.fiber p1 = OMA.P_mo_272700.mkHilbertPoint k 1 := by
    simp [F, OMA.P_mo_272700.threePointFamily, p1]
  have hX_mem : OMA.P_mo_272700.mkHilbertPoint k 0 ∈ H := hsub ⟨p0, hX_eq⟩
  have hY_mem : OMA.P_mo_272700.mkHilbertPoint k 1 ∈ H := hsub ⟨p1, hY_eq⟩
  have hY_ci := hmain 2 k (Polynomial.C 3) (OMA.P_mo_272700.mkHilbertPoint k 0)
    (OMA.P_mo_272700.mkHilbertPoint_zero_isSmooth k)
    (OMA.P_mo_272700.mkHilbertPoint_zero_isCI k)
    H hH hX_mem (OMA.P_mo_272700.mkHilbertPoint k 1) hY_mem
  exact OMA.P_mo_272700.mkHilbertPoint_one_not_isCI k hY_ci
