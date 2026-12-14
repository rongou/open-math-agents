import OMAStatements.S_mo_464499

-- Crux: for every positive natural number n and every permutation f of Cylinder n,
-- if f and its inverse are polynomial, if for every t in Torus and p in Cylinder n
-- the equality f (scale n t p) = scale n t (f p) holds, and if f fixes both
-- (0, 0, 0, 0) and (0, 0, 1, 0), then there exists t in Torus with f = scale n t.

open OMA.S_mo_464499
open MvPolynomial Filter Set
open scoped Topology

namespace OMA.Mo464499

private def point {n : ℕ} (x y z w : ℂ) (h : x ^ n * y = z * (z - 1)) :
    Cylinder n := ⟨(x,y,z,w), h⟩

private abbrev cx {n : ℕ} (p : Cylinder n) := p.val.1
private abbrev cy {n : ℕ} (p : Cylinder n) := p.val.2.1
private abbrev cz {n : ℕ} (p : Cylinder n) := p.val.2.2.1
private abbrev cw {n : ℕ} (p : Cylinder n) := p.val.2.2.2

private theorem equation {n : ℕ} (p : Cylinder n) :
    cx p ^ n * cy p = cz p * (cz p - 1) := p.property

private theorem point_ext {n : ℕ} {p q : Cylinder n}
    (hx : cx p = cx q) (hy : cy p = cy q) (hz : cz p = cz q) (hw : cw p = cw q) :
    p = q := Subtype.ext (Prod.ext hx (Prod.ext hy (Prod.ext hz hw)))

private def origin {n : ℕ} (hn : n ≠ 0) (b : Bool) : Cylinder n :=
  point 0 0 (if b then 1 else 0) 0 (by cases b <;> simp [hn])

private def seed (n : ℕ) (z : ℂ) : Cylinder n :=
  point 1 (z * (z - 1)) z 1 (by simp)

private noncomputable def scalePoint {n : ℕ} (t : Torus) (p : Cylinder n) : Cylinder n :=
  point ((t.1 : ℂ) * cx p) ((↑(t.1⁻¹) : ℂ) ^ n * cy p) (cz p) ((t.2 : ℂ) * cw p) (by
    rw [mul_pow, mul_mul_mul_comm, ← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one,
      one_pow, one_mul, equation])

private theorem scalePoint_one {n : ℕ} (p : Cylinder n) :
    scalePoint 1 p = p := by
  apply point_ext <;> simp [scalePoint, point]

private theorem scalePoint_mul {n : ℕ} (a b : Torus) (p : Cylinder n) :
    scalePoint (a * b) p = scalePoint a (scalePoint b p) := by
  apply point_ext
  · change ((a.1 : ℂ) * (b.1 : ℂ)) * cx p = _
    exact mul_assoc _ _ _
  · change (↑((a.1 * b.1)⁻¹) : ℂ) ^ n * cy p =
      (↑(a.1⁻¹) : ℂ) ^ n * ((↑(b.1⁻¹) : ℂ) ^ n * cy p)
    rw [mul_inv, Units.val_mul, mul_pow, mul_assoc]
  · rfl
  · change ((a.2 : ℂ) * (b.2 : ℂ)) * cw p = _
    exact mul_assoc _ _ _

private noncomputable def scale (n : ℕ) : Torus →* Equiv.Perm (Cylinder n) where
  toFun t :=
    { toFun := scalePoint t
      invFun := scalePoint t⁻¹
      left_inv := fun p => by rw [← scalePoint_mul, inv_mul_cancel, scalePoint_one]
      right_inv := fun p => by rw [← scalePoint_mul, mul_inv_cancel, scalePoint_one] }
  map_one' := Equiv.ext scalePoint_one
  map_mul' a b := Equiv.ext (scalePoint_mul a b)

private theorem scale_injective (n : ℕ) : Function.Injective (scale n) := by
  intro a b h
  have e := Equiv.congr_fun h (seed n 0)
  apply Prod.ext
  · apply Units.ext
    simpa [scale, scalePoint, seed, point, cx] using congrArg cx e
  · apply Units.ext
    simpa [scale, scalePoint, seed, point, cw] using congrArg cw e

private theorem scale_polynomial (n : ℕ) :
    PolynomialFamily torusCoords (fun t => scale n t) := by
  refine ⟨![X (Sum.inl 0) * X (Sum.inr 0), X (Sum.inl 1) ^ n * X (Sum.inr 1),
    X (Sum.inr 2), X (Sum.inl 2) * X (Sum.inr 3)], ?_⟩
  intro t p i
  fin_cases i <;> simp [scale, scalePoint, point, torusCoords, coords]

private theorem scale_origin {n : ℕ} (hn : n ≠ 0) (t : Torus) (b : Bool) :
    scale n t (origin hn b) = origin hn b := by
  apply point_ext <;> simp [scale, scalePoint, origin, point, cx, cy, cz, cw]

private theorem hypersurface (p : Ambient) :
    F 1 p ↔ MvPolynomial.eval (coords p) hypersurfacePolynomial = 0 := by
  simp [F, hypersurfacePolynomial, coords, sub_eq_zero]

private theorem smooth (p : Cylinder 1) : smoothEquation p := by
  by_cases hx : cx p = 0
  · by_cases hy : cy p = 0
    · have hz : cz p = 0 ∨ cz p = 1 := by
        have e := equation p
        rw [hx, pow_one, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero] at e
        exact e
      refine ⟨2, ?_⟩
      rcases hz with hz | hz <;>
        simp [hypersurfacePolynomial, pderiv_X, coords,
          show p.val.2.2.1 = _ from hz]
    · refine ⟨0, ?_⟩
      have h01 : (0 : Fin 4) ≠ 1 := by decide
      have h02 : (0 : Fin 4) ≠ 2 := by decide
      simpa [hypersurfacePolynomial, pderiv_mul, pderiv_X, h01, h02, coords] using hy
  · refine ⟨1, ?_⟩
    have h10 : (1 : Fin 4) ≠ 0 := by decide
    have h12 : (1 : Fin 4) ≠ 2 := by decide
    simpa [hypersurfacePolynomial, pderiv_mul, pderiv_X, h10, h12, coords] using hx

private theorem coords_continuous {n : ℕ} (i : Fin 4) :
    Continuous (fun p : Cylinder n => coords p.val i) := by
  fin_cases i <;> simp [coords] <;> fun_prop

private theorem poly_continuous {n m : ℕ} {f : Cylinder n → Cylinder m} (h : PolyMap f)
    (i : Fin 4) : Continuous (fun p => coords (f p).val i) := by
  obtain ⟨P, hP⟩ := h
  simp_rw [hP]
  exact (MvPolynomial.continuous_eval (P i)).comp (continuous_pi fun j => coords_continuous j)

private theorem eq_on_open {n : ℕ} (hn : n ≠ 0) {f g : Cylinder n → ℂ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ p : Cylinder n, cx p ≠ 0 → cw p ≠ 0 → f p = g p)
    (p : Cylinder n) : f p = g p := by
  let W (u : ℂ) := if cw p = 0 then u else cw p
  have hW : Continuous W := by unfold W; split <;> fun_prop
  have hW0 : W 0 = cw p := by unfold W; split <;> simp_all
  have hWne (u : ℂ) (hu : u ≠ 0) : W u ≠ 0 := by unfold W; split <;> assumption
  by_cases hx : cx p = 0
  · have hz : cz p = 0 ∨ cz p = 1 := by
      have e := equation p
      rw [hx, zero_pow hn, zero_mul, eq_comm, mul_eq_zero, sub_eq_zero] at e
      exact e
    let Z (u : ℂ) := cz p + (2 * cz p - 1) * u ^ n * cy p
    let Y (u : ℂ) := cy p + u ^ n * cy p ^ 2
    have he (u : ℂ) : u ^ n * Y u = Z u * (Z u - 1) := by
      rcases hz with hz | hz <;> simp only [Y, Z, hz] <;> ring
    let c (u : ℂ) := point u (Y u) (Z u) (W u) (he u)
    have hc : Continuous c := by
      unfold c point
      apply Continuous.subtype_mk
      unfold Y Z
      fun_prop
    have hc0 : c 0 = p := by
      apply point_ext
      · exact hx.symm
      · change Y 0 = _
        simp [Y, zero_pow hn]
      · change Z 0 = _
        simp [Z, zero_pow hn]
      · exact hW0
    have ht : Tendsto c (𝓝[≠] (0 : ℂ)) (𝓝 p) := hc0 ▸ hc.continuousAt.continuousWithinAt
    apply (isClosed_eq hf hg).mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with u hu
    exact h (c u) hu (hWne u hu)
  · let c (u : ℂ) := point (cx p) (cy p) (cz p) (W u) (equation p)
    have hc : Continuous c := by
      unfold c point
      apply Continuous.subtype_mk
      fun_prop
    have hc0 : c 0 = p := point_ext rfl rfl rfl hW0
    have ht : Tendsto c (𝓝[≠] (0 : ℂ)) (𝓝 p) := hc0 ▸ hc.continuousAt.continuousWithinAt
    apply (isClosed_eq hf hg).mem_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin (a := (0 : ℂ)) (s := ({0} : Set ℂ)ᶜ)] with u hu
    exact h (c u) hx (hWne u hu)

private theorem eval_substitute {I : Type} {R : Type} [CommSemiring R]
    (e : R →+* ℂ) (v : I → R) (P : MvPolynomial I ℂ) (c : ℂ →+* R)
    (hc : e.comp c = RingHom.id ℂ) :
    e (MvPolynomial.eval₂ c v P) = MvPolynomial.eval (fun i => e (v i)) P := by
  rw [MvPolynomial.eval₂_comp_left, hc]
  rfl

private theorem seed_poly {n : ℕ} {f : Cylinder n → Cylinder n} (hf : PolyMap f)
    (i : Fin 4) : ∃ P : Polynomial ℂ, ∀ z : ℂ,
    (Polynomial.eval z P) = coords (f (seed n z)).val i := by
  obtain ⟨Q, hQ⟩ := hf
  let v : Fin 4 → Polynomial ℂ := ![1, Polynomial.X * (Polynomial.X - 1), Polynomial.X, 1]
  refine ⟨MvPolynomial.eval₂ Polynomial.C v (Q i), ?_⟩
  intro z
  change Polynomial.evalRingHom z (MvPolynomial.eval₂ Polynomial.C v (Q i)) = _
  rw [hQ, eval_substitute (Polynomial.evalRingHom z) v (Q i) Polynomial.C (by ext a; simp)]
  have hv : (fun j => Polynomial.evalRingHom z (v j)) = coords (seed n z).val := by
    funext j
    fin_cases j <;> simp [v, seed, point, coords, Polynomial.evalRingHom]
  rw [hv]

private theorem scale_seed {n : ℕ} (p : Cylinder n) (hx : cx p ≠ 0) (hw : cw p ≠ 0) :
    scale n (Units.mk0 (cx p) hx, Units.mk0 (cw p) hw) (seed n (cz p)) = p := by
  apply point_ext
  · change cx p * 1 = cx p
    exact mul_one _
  · change (↑((Units.mk0 (cx p) hx)⁻¹) : ℂ) ^ n * (cz p * (cz p - 1)) = cy p
    rw [← equation p, ← mul_assoc, ← mul_pow]
    change ((↑((Units.mk0 (cx p) hx)⁻¹) : ℂ) * ↑(Units.mk0 (cx p) hx)) ^ n * cy p = cy p
    simp [hx]
  · rfl
  · change cw p * 1 = cw p
    exact mul_one _

private theorem commuting_coordinates {n : ℕ} (hn : n ≠ 0) (f : Equiv.Perm (Cylinder n))
    (hf : PolyMap f)
    (hcomm : ∀ (t : Torus) (p : Cylinder n), f (scale n t p) = scale n t (f p)) :
    ∃ U Z W : Polynomial ℂ, ∀ p : Cylinder n,
      cx (f p) = cx p * U.eval (cz p) ∧ cz (f p) = Z.eval (cz p) ∧
      cw (f p) = cw p * W.eval (cz p) := by
  obtain ⟨U, hU⟩ := seed_poly hf 0
  obtain ⟨Z, hZ⟩ := seed_poly hf 2
  obtain ⟨W, hW⟩ := seed_poly hf 3
  have hc : Continuous (fun p : Cylinder n => cz p) := coords_continuous 2
  have hx : Continuous (fun p : Cylinder n => cx p) := coords_continuous 0
  have hw : Continuous (fun p : Cylinder n => cw p) := coords_continuous 3
  have hop (p : Cylinder n) (hp : cx p ≠ 0) (hq : cw p ≠ 0) :
      f p = scale n (Units.mk0 (cx p) hp, Units.mk0 (cw p) hq) (f (seed n (cz p))) := by
    rw [← hcomm, scale_seed]
  refine ⟨U, Z, W, fun p => ⟨?_, ?_, ?_⟩⟩
  · apply eq_on_open hn (poly_continuous hf 0) (hx.mul (U.continuous.comp hc)) _ p
    intro q hp hq
    change cx (f q) = cx q * U.eval (cz q)
    rw [hU, hop q hp hq]
    rfl
  · apply eq_on_open hn (poly_continuous hf 2) (Z.continuous.comp hc) _ p
    intro q hp hq
    change cz (f q) = Z.eval (cz q)
    rw [hZ, hop q hp hq]
    rfl
  · apply eq_on_open hn (poly_continuous hf 3) (hw.mul (W.continuous.comp hc)) _ p
    intro q hp hq
    change cw (f q) = cw q * W.eval (cz q)
    rw [hW, hop q hp hq]
    rfl

private theorem poly_constant_of_mul_eq_one {P Q : Polynomial ℂ} (h : P * Q = 1) :
    ∃ a : ℂ, a ≠ 0 ∧ P = Polynomial.C a := by
  have hP : P ≠ 0 := by rintro rfl; simp at h
  have hQ : Q ≠ 0 := by rintro rfl; simp at h
  have hdeg := congrArg Polynomial.natDegree h
  rw [Polynomial.natDegree_mul hP hQ, Polynomial.natDegree_one] at hdeg
  obtain ⟨a, ha⟩ := Polynomial.natDegree_eq_zero.mp (Nat.add_eq_zero_iff.mp hdeg).1
  exact ⟨a, fun e => hP (by simp [← ha, e]), ha.symm⟩

private theorem centralizer {n : ℕ} (hn : n ≠ 0) (f : Equiv.Perm (Cylinder n))
    (hf : PolyMap f) (hg : PolyMap f.symm)
    (hcomm : ∀ (t : Torus) (p : Cylinder n), f (scale n t p) = scale n t (f p))
    (hfix : ∀ b : Bool, f (origin hn b) = origin hn b) :
    ∃ t : Torus, f = scale n t := by
  have hgcomm (t : Torus) (p : Cylinder n) :
      f.symm (scale n t p) = scale n t (f.symm p) := by
    apply f.injective
    rw [f.apply_symm_apply, hcomm, f.apply_symm_apply]
  obtain ⟨U, Z, W, h⟩ := commuting_coordinates hn f hf hcomm
  obtain ⟨U', Z', W', h'⟩ := commuting_coordinates hn f.symm hg hgcomm
  have eZ : Z'.comp Z = Polynomial.X := by
    apply Polynomial.funext
    intro z
    have e := (h' (f (seed n z))).2.1
    rw [f.symm_apply_apply, (h (seed n z)).2.1] at e
    change z = Z'.eval (Z.eval z) at e
    simpa [Polynomial.eval_comp] using e.symm
  have eU : U * U'.comp Z = 1 := by
    apply Polynomial.funext
    intro z
    have e := (h' (f (seed n z))).1
    rw [f.symm_apply_apply, (h (seed n z)).1, (h (seed n z)).2.1] at e
    change 1 = 1 * U.eval z * U'.eval (Z.eval z) at e
    simpa [Polynomial.eval_comp] using e.symm
  have eW : W * W'.comp Z = 1 := by
    apply Polynomial.funext
    intro z
    have e := (h' (f (seed n z))).2.2
    rw [f.symm_apply_apply, (h (seed n z)).2.2, (h (seed n z)).2.1] at e
    change 1 = 1 * W.eval z * W'.eval (Z.eval z) at e
    simpa [Polynomial.eval_comp] using e.symm
  obtain ⟨a, ha, rfl⟩ := poly_constant_of_mul_eq_one eU
  obtain ⟨b, hb, rfl⟩ := poly_constant_of_mul_eq_one eW
  have Zzero : Z.eval 0 = 0 := by
    have e := (h (origin hn false)).2.1
    rw [hfix] at e
    exact e.symm
  have Zone : Z.eval 1 = 1 := by
    have e := (h (origin hn true)).2.1
    rw [hfix] at e
    exact e.symm
  have hdegree := congrArg Polynomial.natDegree eZ
  rw [Polynomial.natDegree_comp, Polynomial.natDegree_X] at hdegree
  have hdeg : Z.natDegree = 1 := by
    have hd : Z.natDegree ∣ 1 := ⟨_, hdegree.symm.trans (Nat.mul_comm _ _)⟩
    simpa using hd
  have hZne : Z ≠ 0 := by rintro rfl; simp at hdeg
  have Zlinear := Polynomial.eq_X_add_C_of_degree_eq_one
    (p := Z) (by rw [Polynomial.degree_eq_natDegree hZne, hdeg]; rfl)
  have Zidentity (z : ℂ) : Z.eval z = z := by
    have h0 := congrArg (Polynomial.eval 0) Zlinear
    have h1 := congrArg (Polynomial.eval 1) Zlinear
    simp [Zzero] at h0
    simp [Zone, ← h0] at h1
    conv_lhs => rw [Zlinear]
    simp [← h0, ← h1]
  let t : Torus := (Units.mk0 a ha, Units.mk0 b hb)
  refine ⟨t, Equiv.ext fun p => ?_⟩
  have hx (q : Cylinder n) : cx (f q) = cx (scale n t q) := by
    rw [(h q).1, Polynomial.eval_C]
    exact mul_comm _ _
  have hz (q : Cylinder n) : cz (f q) = cz (scale n t q) := by
    rw [(h q).2.1, Zidentity]
    rfl
  have hw (q : Cylinder n) : cw (f q) = cw (scale n t q) := by
    rw [(h q).2.2, Polynomial.eval_C]
    exact mul_comm _ _
  apply point_ext (hx p) ?_ (hz p) (hw p)
  have hc : Continuous (fun q : Cylinder n => cy (scale n t q)) := by
    change Continuous (fun q : Cylinder n => (↑(t.1⁻¹) : ℂ) ^ n * cy q)
    exact continuous_const.mul (coords_continuous 1)
  apply eq_on_open hn (poly_continuous hf 1) hc _ p
  intro q hp _
  change cy (f q) = cy (scale n t q)
  have hne : cx (scale n t q) ≠ 0 := mul_ne_zero ha hp
  apply mul_left_cancel₀ (pow_ne_zero n hne)
  calc
    cx (scale n t q) ^ n * cy (f q) = cz (f q) * (cz (f q) - 1) := by
      rw [← hx q, equation]
    _ = cx (scale n t q) ^ n * cy (scale n t q) := by rw [hz q, equation]

private theorem irreducible : irreducibleCylinderOne := by
  refine ⟨⟨seed 1 0⟩, ?_⟩
  intro P Q hPQ
  let v : Fin 4 → Poly4 := ![X 0, X 1 * (X 0 * X 1 - 1), X 0 * X 1, X 3]
  let H : Poly4 →+* Poly4 := MvPolynomial.eval₂Hom C v
  let chart (a : Fin 4 → ℂ) : Cylinder 1 :=
    point (a 0) (a 1 * (a 0 * a 1 - 1)) (a 0 * a 1) (a 3) (by simp [mul_assoc])
  have heval (a : Fin 4 → ℂ) (R : Poly4) :
      eval a (H R) = eval (coords (chart a).val) R := by
    change eval a (MvPolynomial.eval₂ C v R) = _
    rw [eval_substitute (eval a) v R C (by ext c; simp)]
    have hv : (fun i => eval a (v i)) = coords (chart a).val := by
      funext i
      fin_cases i <;> simp [v, chart, point, coords]
    rw [hv]
  have hprod : H P * H Q = 0 := by
    apply MvPolynomial.funext
    intro a
    simpa only [map_mul, map_zero, heval] using hPQ (chart a)
  have hvanish (R : Poly4) (hR : H R = 0) (p : Cylinder 1) :
      eval (coords p.val) R = 0 := by
    have hc : Continuous (fun q : Cylinder 1 => eval (coords q.val) R) :=
      (MvPolynomial.continuous_eval R).comp (continuous_pi fun i => coords_continuous i)
    apply eq_on_open (by decide) hc continuous_const _ p
    intro q hx _
    let a : Fin 4 → ℂ := ![cx q, cz q / cx q, 0, cw q]
    have he : cx q * (cz q / cx q) = cz q := by field_simp
    have hchart : chart a = q := by
      apply point_ext
      · rfl
      · change (cz q / cx q) * (cx q * (cz q / cx q) - 1) = cy q
        rw [he]
        apply mul_left_cancel₀ hx
        rw [← mul_assoc, he, ← equation q, pow_one]
      · exact he
      · rfl
    rw [← hchart, ← heval, hR, map_zero]
  exact (mul_eq_zero.mp hprod).imp (hvanish P) (hvanish Q)

private theorem family_slice {G I : Type} {n m : ℕ} {ι : G → I → ℂ}
    {A : G → Cylinder n → Cylinder m} (hA : PolynomialFamily ι A) (t : G) :
    PolyMap (A t) := by
  obtain ⟨P, hP⟩ := hA
  let v : I ⊕ Fin 4 → Poly4 := Sum.elim (C ∘ ι t) X
  refine ⟨fun i => MvPolynomial.eval₂ C v (P i), fun p i => ?_⟩
  rw [hP, eval_substitute (eval (coords p.val)) v (P i) C (by ext c; simp)]
  have hv : (fun j => eval (coords p.val) (v j)) = Sum.elim (ι t) (coords p.val) := by
    funext j
    cases j <;> simp [v]
  rw [hv]

private theorem family_sandwich {G I : Type} {n m k l : ℕ} {ι : G → I → ℂ}
    {A : G → Cylinder n → Cylinder m} {pre : Cylinder k → Cylinder n}
    {post : Cylinder m → Cylinder l}
    (hA : PolynomialFamily ι A) (hpre : PolyMap pre) (hpost : PolyMap post) :
    PolynomialFamily ι (fun t p => post (A t (pre p))) := by
  obtain ⟨P, hP⟩ := hA
  obtain ⟨S, hS⟩ := hpre
  obtain ⟨Q, hQ⟩ := hpost
  let v : I ⊕ Fin 4 → MvPolynomial (I ⊕ Fin 4) ℂ :=
    Sum.elim (X ∘ Sum.inl) (MvPolynomial.rename Sum.inr ∘ S)
  let T (i : Fin 4) := MvPolynomial.eval₂ C v (P i)
  refine ⟨fun i => MvPolynomial.eval₂ C T (Q i), fun t p i => ?_⟩
  let e := eval (Sum.elim (ι t) (coords p.val))
  have he : e.comp C = RingHom.id ℂ := by ext c; simp [e]
  have hv : (fun j => e (v j)) = Sum.elim (ι t) (coords (pre p).val) := by
    funext j
    cases j with
    | inl j => simp [v, e]
    | inr j => simp [v, e, hS, MvPolynomial.eval_rename]
  have hT : (fun j => e (T j)) = coords (A t (pre p)).val := by
    funext j
    change e (MvPolynomial.eval₂ C v (P j)) = _
    rw [eval_substitute e v (P j) C he, hv, hP]
  change _ = e (MvPolynomial.eval₂ C T (Q i))
  rw [hQ, eval_substitute e T (Q i) C he, hT]

private noncomputable def transport {n m : ℕ} (e : Cylinder n ≃ Cylinder m) :
    Equiv.Perm (Cylinder n) →* Equiv.Perm (Cylinder m) where
  toFun f := e.symm.trans (f.trans e)
  map_one' := Equiv.ext (fun p => e.apply_symm_apply p)
  map_mul' f g := Equiv.ext fun p => by
    rw [Equiv.Perm.mul_apply]
    change e (f (g (e.symm p))) = e (f (e.symm (e (g (e.symm p)))))
    rw [e.symm_apply_apply]

private theorem transport_apply {n m : ℕ} (e : Cylinder n ≃ Cylinder m)
    (f : Equiv.Perm (Cylinder n)) (p : Cylinder m) :
    transport e f p = e (f (e.symm p)) := rfl

private theorem transport_injective {n m : ℕ} (e : Cylinder n ≃ Cylinder m) :
    Function.Injective (transport e) := by
  intro a b hab
  apply Equiv.ext
  intro p
  have h := Equiv.congr_fun hab (e p)
  simp only [transport_apply, e.symm_apply_apply] at h
  exact e.injective h

private theorem transport_inverse {n m : ℕ} (e : Cylinder n ≃ Cylinder m)
    (f : Equiv.Perm (Cylinder n)) : transport e.symm (transport e f) = f := by
  apply Equiv.ext
  intro p
  simp [transport_apply]

private theorem poly_map_continuous {n m : ℕ} {f : Cylinder n → Cylinder m} (h : PolyMap f) :
    Continuous f := by
  change Continuous (fun p => (⟨(cx (f p), cy (f p), cz (f p), cw (f p)),
    equation (f p)⟩ : Cylinder m))
  exact ((poly_continuous h 0).prodMk ((poly_continuous h 1).prodMk
    ((poly_continuous h 2).prodMk (poly_continuous h 3)))).subtype_mk _

private def liftShift (p : Cylinder 1) : ℂ := cx p * cw p - (2 * cz p - 1) * cy p

private def forward (p : Cylinder 1) : Cylinder 2 :=
  point (cx p) ((2 * cz p - 1) * cw p - 4 * cy p ^ 2 + liftShift p ^ 2)
    (cz p + cx p * liftShift p) (-liftShift p) (by
      unfold liftShift
      linear_combination (1 - 4 * cx p * cy p) * equation p)

private def backward (p : Cylinder 2) : Cylinder 1 :=
  point (cx p) (cx p * cy p + (2 * cz p - 1) * cw p + cx p * cw p ^ 2)
    (cz p + cx p * cw p)
    ((2 * cz p - 1) * cy p + 3 * (2 * cz p - 1) * cw p ^ 2 +
      6 * cx p * cw p * cy p + 2 * cx p * cw p ^ 3) (by
        linear_combination equation p)

private theorem forward_poly : PolyMap forward := by
  let h : Poly4 := X 0 * X 3 - (2 * X 2 - 1) * X 1
  refine ⟨![X 0, (2 * X 2 - 1) * X 3 - 4 * X 1 ^ 2 + h ^ 2,
    X 2 + X 0 * h, -h], fun p i => ?_⟩
  fin_cases i <;> simp [h, forward, liftShift, point, coords, cx, cy, cz, cw, map_ofNat]

private theorem backward_poly : PolyMap backward := by
  refine ⟨![X 0, X 0 * X 1 + (2 * X 2 - 1) * X 3 + X 0 * X 3 ^ 2,
    X 2 + X 0 * X 3, (2 * X 2 - 1) * X 1 + 3 * (2 * X 2 - 1) * X 3 ^ 2 +
      6 * X 0 * X 3 * X 1 + 2 * X 0 * X 3 ^ 3], fun p i => ?_⟩
  fin_cases i <;> simp [backward, point, coords, cx, cy, cz, cw, map_ofNat]

private theorem backward_shift (p : Cylinder 2) : liftShift (backward p) = -cw p := by
  simp only [liftShift, backward, point, cx, cy, cz, cw]
  linear_combination 4 * cw p * equation p

private theorem cy_eq_of_xz {n : ℕ} {p q : Cylinder n} (hx : cx p = cx q)
    (hz : cz p = cz q) (hne : cx q ≠ 0) : cy p = cy q := by
  apply mul_left_cancel₀ (pow_ne_zero n hne)
  calc
    cx q ^ n * cy p = cz p * (cz p - 1) := by rw [← hx, equation]
    _ = cx q ^ n * cy q := by rw [hz, equation]

private theorem backward_forward (p : Cylinder 1) : backward (forward p) = p := by
  have hx (q : Cylinder 1) : cx (backward (forward q)) = cx q := rfl
  have hz (q : Cylinder 1) : cz (backward (forward q)) = cz q := by
    change cz q + cx q * liftShift q + cx q * (-liftShift q) = cz q
    ring
  have hc := (poly_map_continuous backward_poly).comp (poly_map_continuous forward_poly)
  have hy (q : Cylinder 1) : cy (backward (forward q)) = cy q := by
    apply eq_on_open (by decide) ((coords_continuous 1).comp hc) (coords_continuous 1) _ q
    intro r hr _
    exact cy_eq_of_xz (hx r) (hz r) hr
  refine point_ext (hx p) (hy p) (hz p) ?_
  apply eq_on_open (by decide) ((coords_continuous 3).comp hc) (coords_continuous 3) _ p
  intro q hq _
  change cw (backward (forward q)) = cw q
  have e := backward_shift (forward q)
  change cx q * cw (backward (forward q)) -
    (2 * cz (backward (forward q)) - 1) * cy (backward (forward q)) = -(-liftShift q) at e
  rw [hz, hy, neg_neg, liftShift] at e
  exact mul_left_cancel₀ hq (sub_left_inj.mp e)

private theorem forward_backward (p : Cylinder 2) : forward (backward p) = p := by
  have hx (q : Cylinder 2) : cx (forward (backward q)) = cx q := rfl
  have hz (q : Cylinder 2) : cz (forward (backward q)) = cz q := by
    change cz q + cx q * cw q + cx q * liftShift (backward q) = cz q
    rw [backward_shift]
    ring
  have hw : cw (forward (backward p)) = cw p := by
    change -liftShift (backward p) = cw p
    rw [backward_shift, neg_neg]
  refine point_ext (hx p) ?_ (hz p) hw
  have hc := (poly_map_continuous forward_poly).comp (poly_map_continuous backward_poly)
  apply eq_on_open (by decide) ((coords_continuous 1).comp hc) (coords_continuous 1) _ p
  intro q hq _
  exact cy_eq_of_xz (hx q) (hz q) hq

private def cylinderEquiv : Cylinder 1 ≃ Cylinder 2 where
  toFun := forward
  invFun := backward
  left_inv := backward_forward
  right_inv := forward_backward

private noncomputable def negUnit : ℂˣ := Units.mk0 (-1) (by norm_num)

private noncomputable def sign (b : Bool) : ℂˣ := if b then negUnit else 1

private theorem sign_injective : Function.Injective sign := by
  intro a b e
  cases a <;> cases b
  · rfl
  · have h : (1 : ℂ) = -1 := congrArg Units.val e
    norm_num at h
  · have h : (-1 : ℂ) = 1 := congrArg Units.val e
    norm_num at h
  · rfl

private theorem sign_sq (b : Bool) : sign b * sign b = 1 := by
  apply Units.ext
  cases b <;> norm_num [sign, negUnit]

private theorem eq_sign_of_sq (u : ℂˣ) (hu : u * u = 1) : ∃ b : Bool, u = sign b := by
  have e : (u : ℂ) * (u : ℂ) = 1 := congrArg Units.val hu
  have h : ((u : ℂ) - 1) * ((u : ℂ) + 1) = 0 := by linear_combination e
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨false, Units.ext (sub_eq_zero.mp h)⟩
  · refine ⟨true, Units.ext ?_⟩
    change (u : ℂ) = -1
    linear_combination h

private noncomputable def signPair (b : Bool × Bool) : Torus := (sign b.1, sign b.2)

private theorem eq_signPair_of_sq (t : Torus) (ht : t * t = 1) :
    ∃ b : Bool × Bool, t = signPair b := by
  obtain ⟨b, hb⟩ := eq_sign_of_sq t.1 (congrArg Prod.fst ht)
  obtain ⟨c, hc⟩ := eq_sign_of_sq t.2 (congrArg Prod.snd ht)
  exact ⟨(b,c), Prod.ext hb hc⟩

private noncomputable def signTriple (b : Bool × Bool × Bool) : LargerTorus :=
  (sign b.1, signPair b.2)

private theorem signTriple_injective : Function.Injective signTriple := by
  intro a b e
  exact Prod.ext (sign_injective (congrArg Prod.fst e))
    (Prod.ext (sign_injective (congrArg (fun s : LargerTorus => s.2.1) e))
      (sign_injective (congrArg (fun s : LargerTorus => s.2.2) e)))

private theorem signTriple_sq (b : Bool × Bool × Bool) :
    signTriple b * signTriple b = 1 :=
  Prod.ext (sign_sq _) (Prod.ext (sign_sq _) (sign_sq _))

private noncomputable def quarter (b : Bool) : ℂˣ :=
  if b then Units.mk0 Complex.I Complex.I_ne_zero else 1

private theorem quarter_sq (b : Bool) : quarter b * quarter b = sign b := by
  apply Units.ext
  cases b <;> simp [quarter, sign, negUnit, Complex.I_mul_I]

private theorem coordinate_zero {a b : ℂ} (ha : a ≠ 1) (h : a * b = b) : b = 0 := by
  have e : (a - 1) * b = 0 := by linear_combination h
  exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr ha)

private theorem eq_origin_of_zero {n : ℕ} (hn : n ≠ 0) (p : Cylinder n)
    (hx : cx p = 0) (hy : cy p = 0) (hw : cw p = 0) :
    ∃ b : Bool, p = origin hn b := by
  have hz := equation p
  rw [hy, mul_zero, eq_comm, mul_eq_zero, sub_eq_zero] at hz
  rcases hz with h | h
  · exact ⟨false, point_ext hx hy h hw⟩
  · exact ⟨true, point_ext hx hy h hw⟩

private theorem fixed_eq_origin {n : ℕ} (hn : n ≠ 0) (hn12 : n = 1 ∨ n = 2)
    (p : Cylinder n) (hf : ∀ t : Torus, scale n t p = p) :
    ∃ b : Bool, p = origin hn b := by
  let u : ℂˣ := Units.mk0 2 (by norm_num)
  have h := hf (u,u)
  have ex : (2 : ℂ) * cx p = cx p := congrArg cx h
  have ey : ((2 : ℂ)⁻¹) ^ n * cy p = cy p := by
    have e : (↑(u⁻¹) : ℂ) ^ n * cy p = cy p := congrArg cy h
    rw [Units.val_inv_eq_inv_val] at e
    exact e
  have ew : (2 : ℂ) * cw p = cw p := congrArg cw h
  have h2 : (2 : ℂ) ≠ 1 := by norm_num
  have h2n : ((2 : ℂ)⁻¹) ^ n ≠ 1 := by
    rcases hn12 with rfl | rfl <;> norm_num
  exact eq_origin_of_zero hn p (coordinate_zero h2 ex) (coordinate_zero h2n ey)
    (coordinate_zero h2 ew)

private theorem perm_square_fixes_pair {α : Type} (e : Equiv.Perm α) (p q : α)
    (hp : e p = p ∨ e p = q) (hq : e q = p ∨ e q = q) :
    e (e p) = p ∧ e (e q) = q := by
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have he : p = q := e.injective (hp.trans hq.symm)
    simp [← he, hp]
  · simp [hp, hq]
  · simp [hp, hq]
  · have he : p = q := e.injective (hp.trans hq.symm)
    simp [he, hq]

private theorem scale_maximal_aux {n : ℕ} (hn12 : n = 1 ∨ n = 2)
    (i : Torus →* LargerTorus) (B : LargerTorus →* Equiv.Perm (Cylinder n))
    (hB : Function.Injective B) (hpoly : PolynomialFamily largerCoords (fun s => B s))
    (heq : B.comp i = scale n) : False := by
  have hn : n ≠ 0 := by rcases hn12 with rfl | rfl <;> decide
  have hcomm (s : LargerTorus) (t : Torus) (p : Cylinder n) :
      B s (scale n t p) = scale n t (B s p) := by
    rw [← heq]
    change B s (B (i t) p) = B (i t) (B s p)
    rw [← Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply, ← map_mul, ← map_mul, mul_comm s]
  have hits (s : LargerTorus) (b : Bool) :
      B s (origin hn b) = origin hn false ∨ B s (origin hn b) = origin hn true := by
    obtain ⟨c, hc⟩ := fixed_eq_origin hn hn12 (B s (origin hn b)) (fun t => by
      rw [← hcomm s, scale_origin])
    cases c
    · exact Or.inl hc
    · exact Or.inr hc
  have hfix (b : Bool × Bool × Bool) (c : Bool) :
      B (signTriple b) (origin hn c) = origin hn c := by
    let r : LargerTorus := (quarter b.1, quarter b.2.1, quarter b.2.2)
    have hr : r * r = signTriple b :=
      Prod.ext (quarter_sq _) (Prod.ext (quarter_sq _) (quarter_sq _))
    rw [← hr, map_mul, Equiv.Perm.mul_apply]
    have hf := perm_square_fixes_pair (B r) _ _ (hits r false) (hits r true)
    cases c
    · exact hf.1
    · exact hf.2
  have hsign (b : Bool × Bool × Bool) :
      ∃ c : Bool × Bool, B (signTriple b) = scale n (signPair c) := by
    let s := signTriple b
    have hInv : PolyMap ((B s).symm : Cylinder n → Cylinder n) := by
      have e : B s⁻¹ = (B s).symm := map_inv B s
      rw [← e]
      exact family_slice hpoly s⁻¹
    obtain ⟨t, ht⟩ := centralizer hn (B s) (family_slice hpoly s) hInv (hcomm s) (hfix b)
    have hs : s * s = 1 := signTriple_sq b
    have ht2 : t * t = 1 := scale_injective n (by
      rw [map_mul, ← ht, ← map_mul, hs, map_one, map_one])
    obtain ⟨c, rfl⟩ := eq_signPair_of_sq t ht2
    exact ⟨c, ht⟩
  choose k hk using hsign
  have hinj : Function.Injective k := by
    intro a b h
    apply signTriple_injective
    apply hB
    rw [hk a, hk b, h]
  have hcard := Fintype.card_le_of_injective k hinj
  norm_num [Fintype.card_prod] at hcard

private theorem first_maximal : IsMaximal (scale 1) := by
  rintro ⟨i, B, _, hB, hp, he⟩
  exact scale_maximal_aux (Or.inl rfl) i B hB hp he

private noncomputable def second : Torus →* Equiv.Perm (Cylinder 1) :=
  (transport cylinderEquiv.symm).comp (scale 2)

private theorem second_injective : Function.Injective second :=
  (transport_injective cylinderEquiv.symm).comp (scale_injective 2)

private theorem second_polynomial : PolynomialFamily torusCoords (fun t => second t) :=
  family_sandwich (scale_polynomial 2) forward_poly backward_poly

private theorem second_maximal : IsMaximal second := by
  rintro ⟨i, B, _, hB, hp, he⟩
  apply scale_maximal_aux (Or.inr rfl) i ((transport cylinderEquiv).comp B)
    ((transport_injective cylinderEquiv).comp hB) (family_sandwich hp backward_poly forward_poly)
  apply MonoidHom.ext
  intro t
  change transport cylinderEquiv (B (i t)) = scale 2 t
  have h := DFunLike.congr_fun he t
  change B (i t) = transport cylinderEquiv.symm (scale 2 t) at h
  rw [h]
  exact transport_inverse cylinderEquiv.symm _

private noncomputable def diagonal : Torus := (negUnit, negUnit)

private theorem diagonal_sq : diagonal * diagonal = 1 :=
  Prod.ext (sign_sq true) (sign_sq true)

private theorem diagonal_fixed (p : Cylinder 1) (hp : scale 1 diagonal p = p) :
    ∃ b : Bool, p = origin (by decide : 1 ≠ 0) b := by
  have hx : (-1 : ℂ) * cx p = cx p := congrArg cx hp
  have hw : (-1 : ℂ) * cw p = cw p := congrArg cw hp
  have hy : (-1 : ℂ) * cy p = cy p := by
    have e : (↑(negUnit⁻¹) : ℂ) ^ 1 * cy p = cy p := congrArg cy hp
    simpa [negUnit] using e
  have hne : (-1 : ℂ) ≠ 1 := by norm_num
  exact eq_origin_of_zero (by decide) p (coordinate_zero hne hx) (coordinate_zero hne hy)
    (coordinate_zero hne hw)

private def marked (j : Fin 3) : Cylinder 2 :=
  point 0 (j.val : ℂ) 0 0 (by simp)

private theorem marked_injective : Function.Injective marked := by
  intro a b h
  have e : (a.val : ℂ) = (b.val : ℂ) := congrArg cy h
  apply Fin.ext
  exact_mod_cast e

private theorem marked_fixed {t : Torus} (ht : t * t = 1) (j : Fin 3) :
    scale 2 t (marked j) = marked j := by
  have e : t.1 * t.1 = 1 := congrArg Prod.fst ht
  have e' : t.1⁻¹ * t.1⁻¹ = 1 := by rw [← mul_inv, e, inv_one]
  have hc : (↑(t.1⁻¹) : ℂ) ^ 2 = 1 := by
    rw [pow_two]
    exact congrArg Units.val e'
  apply point_ext
  · change (t.1 : ℂ) * 0 = 0
    exact mul_zero _
  · change (↑(t.1⁻¹) : ℂ) ^ 2 * (j.val : ℂ) = (j.val : ℂ)
    rw [hc, one_mul]
  · rfl
  · change (t.2 : ℂ) * 0 = 0
    exact mul_zero _

private theorem not_conjugate : ¬ IsConjugate (scale 1) second := by
  rintro ⟨f, r, _, _, h⟩
  let g := f.trans cylinderEquiv
  have ht : r diagonal * r diagonal = 1 := by
    rw [← map_mul, diagonal_sq, map_one]
  have intertwine (p : Cylinder 1) :
      g (scale 1 diagonal p) = scale 2 (r diagonal) (g p) := by
    change cylinderEquiv (f (scale 1 diagonal p)) =
      scale 2 (r diagonal) (cylinderEquiv (f p))
    rw [h]
    change cylinderEquiv (transport cylinderEquiv.symm (scale 2 (r diagonal)) (f p)) = _
    rw [transport_apply]
    exact cylinderEquiv.apply_symm_apply _
  have hpre (j : Fin 3) :
      scale 1 diagonal (g.symm (marked j)) = g.symm (marked j) := by
    apply g.injective
    rw [intertwine, g.apply_symm_apply, marked_fixed ht]
  choose k hk using fun j : Fin 3 => diagonal_fixed _ (hpre j)
  have hinj : Function.Injective k := by
    intro a b e
    apply marked_injective
    apply g.symm.injective
    rw [hk a, hk b, e]
  have hcard := Fintype.card_le_of_injective k hinj
  norm_num at hcard

end OMA.Mo464499

theorem OMA.solution : type_of% @OMA.S_mo_464499.main := by
  refine ⟨OMA.Mo464499.hypersurface, OMA.Mo464499.irreducible, OMA.Mo464499.smooth, ?_⟩
  exact ⟨OMA.Mo464499.scale 1, OMA.Mo464499.second,
    OMA.Mo464499.scale_injective 1, OMA.Mo464499.second_injective,
    OMA.Mo464499.scale_polynomial 1, OMA.Mo464499.second_polynomial,
    OMA.Mo464499.first_maximal, OMA.Mo464499.second_maximal, OMA.Mo464499.not_conjugate⟩
