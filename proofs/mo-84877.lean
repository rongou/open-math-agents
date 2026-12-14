import OMAStatements.S_mo_84877

open OMA.S_mo_84877

noncomputable section

-- With z and w the two complex coordinates, the map is
-- (z cubed, w times (normSq z + phase)).
private def cubicCoordinates {R : Type*} [CommRing R]
    (a b c d h k : R) : Fin 4 → R :=
  let t := a ^ 2 + b ^ 2
  ![a ^ 3 - 3 * a * b ^ 2, 3 * a ^ 2 * b - b ^ 3,
    c * (t + h) - d * k, d * (t + h) + c * k]

private noncomputable def cubicValue (q : Quaternion ℝ) : Quaternion ℝ :=
  let v := cubicCoordinates q.re q.imI q.imJ q.imK (1 / 2 : ℝ) (Real.sqrt 3 / 2)
  ⟨v 0, v 1, v 2, v 3⟩

private theorem cubicNorm (q : Sphere) : ‖cubicValue q.val‖ = 1 := by
  obtain ⟨⟨a, b, c, d⟩, hq⟩ := q
  let x : Quaternion ℝ := ⟨a, b, c, d⟩
  have hx : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self x
    rw [Quaternion.normSq_def'] at h
    change ‖x‖ = 1 at hq
    rw [hq, one_mul] at h
    exact h
  let t := a ^ 2 + b ^ 2
  have hcd : c ^ 2 + d ^ 2 = 1 - t := by dsimp [t]; linarith
  have hk : (Real.sqrt 3 / 2) ^ 2 = (3 : ℝ) / 4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hn : Quaternion.normSq (cubicValue x) = 1 := calc
    _ = t ^ 3 + (c ^ 2 + d ^ 2) * ((t + 1 / 2) ^ 2 + (Real.sqrt 3 / 2) ^ 2) := by
      rw [Quaternion.normSq_def']
      simp [cubicValue, cubicCoordinates, x, t]
      <;> ring
    _ = 1 := by rw [hcd, hk]; ring
  rw [Quaternion.normSq_eq_norm_mul_self] at hn
  change ‖cubicValue x‖ = 1
  nlinarith [norm_nonneg (cubicValue x)]

private noncomputable def cubicMap (q : Sphere) : Sphere :=
  ⟨cubicValue q.val, cubicNorm q⟩

private theorem cubicPolynomial : IsPolynomial cubicMap := by
  let X : Fin 4 → MvPolynomial (Fin 4) ℝ := MvPolynomial.X
  refine ⟨cubicCoordinates (X 0) (X 1) (X 2) (X 3)
    (MvPolynomial.C (1 / 2 : ℝ)) (MvPolynomial.C (Real.sqrt 3 / 2)), ?_⟩
  intro q i
  fin_cases i <;> simp [coordinates, cubicMap, cubicValue, cubicCoordinates, X]

private structure SqBlock (R : Type*) where
  a : R
  b : R
  c : R
  d : R

private theorem SqBlock.ext {R : Type*} {x y : SqBlock R} (ha : x.a = y.a)
    (hb : x.b = y.b) (hc : x.c = y.c) (hd : x.d = y.d) : x = y := by
  cases x
  cases y
  simp_all

private abbrev Block := SqBlock ℂ


private def SqBlock.det {R : Type*} [CommRing R] (m : SqBlock R) := m.a * m.d - m.b * m.c

private def SqBlock.adj {R : Type*} [CommRing R] (m : SqBlock R) : SqBlock R := ⟨m.d, -m.b, -m.c, m.a⟩

private def SqBlock.mul {R : Type*} [CommRing R] (m n : SqBlock R) : SqBlock R :=
  ⟨m.a * n.a + m.b * n.c, m.a * n.b + m.b * n.d,
   m.c * n.a + m.d * n.c, m.c * n.b + m.d * n.d⟩

private def nullBlock (s t : ℂ) : Block := ⟨1, t, s, s * t⟩

private def splitCubic (k : ℂ) (m : Block) : Block :=
  ⟨m.a ^ 3, m.b * (m.a * m.d + k * m.det),
   m.c * (m.a * m.d + (star k) * m.det), m.d ^ 3⟩

private theorem nullCubic (k s t : ℂ) : splitCubic k (nullBlock s t) =
    ⟨1, s * t ^ 2, s ^ 2 * t, s ^ 3 * t ^ 3⟩ := by
  unfold splitCubic nullBlock SqBlock.det
  congr 1 <;> ring

-- The first column of the cubic on the null chart cannot lie in the image
-- of a fixed invertible matrix times the input, or times its adjugate.
private theorem cubicImageObstruction (m : Block) (hm : m.det ≠ 0) :
    ¬ ((∀ s t : ℂ, (m.a + m.b * s) * (s ^ 2 * t) = m.c + m.d * s) ∨
       (∀ s t : ℂ, (m.b - m.a * t) * (s ^ 2 * t) = m.d - m.c * t)) := by
  intro h
  apply hm
  unfold SqBlock.det
  rcases h with h | h
  · have h₀ := h 1 0
    have h₁ := h 1 1
    norm_num at h₀ h₁
    linear_combination -(m.a * h₀) - m.c * h₁ + m.c * h₀
  · have h₀ := h 0 1
    have h₁ := h 1 1
    norm_num at h₀ h₁
    linear_combination -(m.a * h₀) - m.c * h₁ + m.c * h₀

private def spin (q : Quaternion ℝ) : Block :=
  ⟨⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩, ⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩⟩

private noncomputable def phase : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩

private theorem spinUnit (q : Sphere) : (spin q.val).det = 1 := by
  have h := Quaternion.normSq_eq_norm_mul_self q.val
  rw [Quaternion.normSq_def', q.property, one_mul] at h
  apply Complex.ext <;> simp [SqBlock.det, spin, Complex.mul_re, Complex.mul_im]
  · linarith
  · ring

private theorem spinCubic (q : Sphere) :
    splitCubic phase (spin q.val) = spin (cubicMap q).val := by
  unfold splitCubic
  rw [spinUnit]
  simp only [mul_one]
  congr 1 <;> apply Complex.ext <;>
    simp [spin, phase, cubicMap, cubicValue, cubicCoordinates, pow_succ,
      Complex.mul_re, Complex.mul_im] <;> ring <;> simp

open scoped RealInnerProductSpace

private noncomputable def direction (x : Quaternion ℝ) : Sphere :=
  open Classical in
  if h : x = 0 then ⟨1, norm_one⟩ else
    ⟨‖x‖⁻¹ • x, by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg x),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩

private theorem direction_scale (r : ℝ) (hr : 0 < r) (u : Sphere) :
    direction (r • u.val) = u := by
  have hn : ‖r • u.val‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, u.property, mul_one]
  have h : r • u.val ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne hr.ne')
  apply Subtype.ext
  unfold direction
  rw [dif_neg h]
  change ‖r • u.val‖⁻¹ • (r • u.val) = u.val
  rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

private theorem radial_recover (x : Quaternion ℝ) : ‖x‖ • (direction x).val = x := by
  by_cases h : x = 0
  · simp [h]
  · unfold direction
    rw [dif_neg h]
    change ‖x‖ • (‖x‖⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr h), one_smul]

private theorem sphereInner (e : Sphere ≃ᵢ Sphere) (x y : Sphere) :
    ⟪(e x).val, (e y).val⟫ = ⟪x.val, y.val⟫ := by
  have hd := e.dist_eq x y
  change dist (e x).val (e y).val = dist x.val y.val at hd
  simp only [dist_eq_norm] at hd
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,
    hd, (e x).property, (e y).property, x.property, y.property]

private noncomputable def radial (e : Sphere ≃ᵢ Sphere) (x : Quaternion ℝ) :=
  ‖x‖ • (e (direction x)).val

private theorem radial_unit (e : Sphere ≃ᵢ Sphere) (x : Sphere) :
    radial e x.val = (e x).val := by
  have h := direction_scale 1 zero_lt_one x
  simp only [one_smul] at h
  simp [radial, x.property, h]

private theorem radial_norm (e : Sphere ≃ᵢ Sphere) (x : Quaternion ℝ) :
    ‖radial e x‖ = ‖x‖ := by
  simp [radial, norm_smul, (e (direction x)).property]

private theorem radial_inner (e : Sphere ≃ᵢ Sphere) (x y : Quaternion ℝ) :
    ⟪radial e x, radial e y⟫ = ⟪x, y⟫ := by
  calc
    _ = ⟪‖x‖ • (direction x).val, ‖y‖ • (direction y).val⟫ := by
      simp only [radial, real_inner_smul_left, real_inner_smul_right, sphereInner]
    _ = _ := by rw [radial_recover, radial_recover]

private theorem radial_iso (e : Sphere ≃ᵢ Sphere) : Isometry (radial e) := by
  apply isometry_iff_dist_eq.mpr
  intro x y
  simp only [dist_eq_norm]
  have h : ‖radial e x - radial e y‖ ^ 2 = ‖x - y‖ ^ 2 := by
    simp only [norm_sub_sq_real, radial_norm, radial_inner]
  nlinarith [norm_nonneg (radial e x - radial e y), norm_nonneg (x - y)]

private theorem radial_onto (e : Sphere ≃ᵢ Sphere) : Function.Surjective (radial e) := by
  intro y
  by_cases hy : y = 0
  · exact ⟨0, by simp [radial, hy]⟩
  let u := e.symm (direction y)
  refine ⟨‖y‖ • u.val, ?_⟩
  have hr := norm_pos_iff.mpr hy
  rw [radial, direction_scale _ hr, norm_smul, Real.norm_eq_abs,
    abs_of_pos hr, u.property, mul_one]
  simpa [u] using radial_recover y

private noncomputable def extendSphere (e : Sphere ≃ᵢ Sphere) :
    Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ :=
  (show Quaternion ℝ ≃ᵢ Quaternion ℝ from
    { Equiv.ofBijective (radial e) ⟨(radial_iso e).injective, radial_onto e⟩ with
      isometry_toFun := radial_iso e }
    ).toRealLinearIsometryEquivOfMapZero (by change radial e 0 = 0; simp [radial])

private inductive Letter where
  | fixed (c : Quaternion ℝ)
  | forward
  | backward

private def Letter.value : Letter → Quaternion ℝ → Quaternion ℝ
  | .fixed c, _ => c
  | .forward, x => x
  | .backward, x => star x

private def wordValue (w : List Letter) (x : Quaternion ℝ) : Quaternion ℝ :=
  (w.map (fun s => s.value x)).prod

private def Letter.dual : Letter → Letter
  | .fixed c => .fixed (star c)
  | .forward => .backward
  | .backward => .forward

private def dualWord (w : List Letter) := (w.map Letter.dual).reverse

private theorem evalDual (w : List Letter) (x : Quaternion ℝ) :
    wordValue (dualWord w) x = star (wordValue w x) := by
  induction w with
  | nil => simp [wordValue, dualWord]
  | cons s w ih =>
    simp only [dualWord, List.map_cons, List.reverse_cons, wordValue,
      List.map_append, List.prod_append, List.prod_cons,
      star_mul] at ih ⊢
    rw [ih]
    cases s <;> simp [Letter.dual, Letter.value]

private def substLetter (w : List Letter) : Letter → List Letter
  | .fixed c => [.fixed c]
  | .forward => w
  | .backward => dualWord w

private theorem evalSubst (v w : List Letter) (x : Quaternion ℝ) :
    wordValue (v.flatMap (substLetter w)) x = wordValue v (wordValue w x) := by
  induction v with
  | nil => rfl
  | cons s v ih =>
    have h : wordValue (substLetter w s) x = s.value (wordValue w x) := by
      cases s with
      | fixed c => simp [substLetter, Letter.value, wordValue]
      | forward => rfl
      | backward => exact evalDual w x
    change _ = s.value (wordValue w x) * wordValue v (wordValue w x)
    rw [List.flatMap_cons]
    simpa only [wordValue, List.map_append, List.prod_append] using congrArg₂ (· * ·) h ih

private def HasWord (f : Sphere → Sphere) :=
  ∃ w : List Letter, ∀ x : Sphere, wordValue w x.val = (f x).val

private theorem generatedHasWord
    (isoWord : ∀ e : Sphere ≃ᵢ Sphere, HasWord e)
    {f : Sphere → Sphere} (hf : Generated f) : HasWord f := by
  induction hf with
  | constant c => exact ⟨[.fixed c.val], fun x => by simp [wordValue, Letter.value]⟩
  | identity => exact ⟨[.forward], fun x => by simp [wordValue, Letter.value]⟩
  | isometry e => exact isoWord e
  | conjugation _ ih =>
    obtain ⟨w, hw⟩ := ih
    exact ⟨dualWord w, fun x => by rw [evalDual, hw]; rfl⟩
  | composition _ _ ih₁ ih₂ =>
    obtain ⟨v, hv⟩ := ih₁
    obtain ⟨w, hw⟩ := ih₂
    exact ⟨v.flatMap (substLetter w), fun x => by rw [evalSubst, hw, hv]; rfl⟩
  | product _ _ ih₁ ih₂ =>
    obtain ⟨v, hv⟩ := ih₁
    obtain ⟨w, hw⟩ := ih₂
    exact ⟨v ++ w, fun x => by
      change wordValue (v ++ w) _ = _ * _
      simpa only [wordValue, List.map_append, List.prod_append] using
        congrArg₂ (· * ·) (hv x) (hw x)⟩

-- Hyperplane reflection in quaternion coordinates is a word in conjugation
-- and two constants. Cartan–Dieudonné then covers every linear isometry.
private theorem reflectionWord (v : Quaternion ℝ) :
    ∃ w : List Letter, ∀ x, wordValue w x = (Submodule.reflection (ℝ ∙ v)ᗮ) x := by
  by_cases hv : v = 0
  · subst v
    exact ⟨[.forward], fun x => by simp [wordValue, Letter.value]; exact (Submodule.reflection_mem_subspace_eq_self (Submodule.mem_top)).symm⟩
  let r := (‖v‖ ^ 2)⁻¹
  refine ⟨[.fixed ((-r) • v), .backward, .fixed v], ?_⟩
  intro x
  simp only [wordValue, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one, Letter.value, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  have hn := Quaternion.normSq_eq_norm_mul_self v
  rw [Quaternion.normSq_def'] at hn
  have hnorm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  apply Quaternion.ext <;>
    simp [r, Quaternion.inner_def, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, two_smul] <;>
    field_simp
  · linear_combination x.re * hn
  · linear_combination x.imI * hn
  · linear_combination x.imJ * hn
  · linear_combination x.imK * hn

private theorem linearHasWord (e : Quaternion ℝ ≃ₗᵢ[ℝ] Quaternion ℝ) :
    ∃ w : List Letter, ∀ x, wordValue w x = e x := by
  obtain ⟨l, hl, he⟩ := e.reflections_generate_dim
  rw [he]
  clear he hl e
  induction l with
  | nil => exact ⟨[.forward], fun x => by simp [wordValue, Letter.value]⟩
  | cons v l ih =>
    obtain ⟨u, hu⟩ := reflectionWord v
    obtain ⟨w, hw⟩ := ih
    exact ⟨u.flatMap (substLetter w), fun x => by
      rw [evalSubst, hw, hu]
      rfl⟩

private theorem isometryHasWord (e : Sphere ≃ᵢ Sphere) : HasWord e := by
  obtain ⟨w, hw⟩ := linearHasWord (extendSphere e)
  exact ⟨w, fun x => (hw x.val).trans (radial_unit e x)⟩

private def SqBlock.map {R S : Type*} (f : R → S) (m : SqBlock R) : SqBlock S :=
  ⟨f m.a, f m.b, f m.c, f m.d⟩

private def SqBlock.scale {R : Type*} [CommRing R] (r : R) (m : SqBlock R) : SqBlock R :=
  ⟨r * m.a, r * m.b, r * m.c, r * m.d⟩

private def identityBlock {R : Type*} [CommRing R] : SqBlock R := ⟨1, 0, 0, 1⟩

private theorem blockAssoc {R : Type*} [CommRing R] (u v w : SqBlock R) :
    (u.mul v).mul w = u.mul (v.mul w) := by
  apply SqBlock.ext <;> simp [SqBlock.mul] <;> ring

private theorem blockOne {R : Type*} [CommRing R] (u : SqBlock R) :
    identityBlock.mul u = u := by apply SqBlock.ext <;> simp [identityBlock, SqBlock.mul]

private theorem blockDetMul {R : Type*} [CommRing R] (u v : SqBlock R) :
    (u.mul v).det = u.det * v.det := by simp [SqBlock.det, SqBlock.mul]; ring

private theorem spinMul (x y : Quaternion ℝ) : spin (x * y) = (spin x).mul (spin y) := by
  apply SqBlock.ext <;> apply Complex.ext <;> simp [spin, SqBlock.mul, Quaternion.re_mul,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Complex.mul_re, Complex.mul_im] <;> ring

private theorem spinStar (x : Quaternion ℝ) : spin (star x) = (spin x).adj := by
  apply SqBlock.ext <;> apply Complex.ext <;> simp [spin, SqBlock.adj]

private def signedBlock {R : Type*} [CommRing R] (b : Bool) (x : SqBlock R) :=
  if b then x.adj else x

private inductive Chain where
  | last (m : Block)
  | step (m : Block) (b : Bool) (w : Chain)

private def Chain.value {R : Type*} [CommRing R] (h : ℂ →+* R) (x : SqBlock R) :
    Chain → SqBlock R
  | .last m => m.map h
  | .step m b w => (m.map h).mul ((signedBlock b x).mul (w.value h x))

private def Chain.pref (c : Block) : Chain → Chain
  | .last m => .last (c.mul m)
  | .step m b w => .step (c.mul m) b w

private theorem mapMulBlock {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (a b : SqBlock R) : (a.mul b).map f = (a.map f).mul (b.map f) := by
  apply SqBlock.ext <;> simp [SqBlock.mul, SqBlock.map]

private theorem prefValue {R : Type*} [CommRing R] (h : ℂ →+* R) (x : SqBlock R)
    (c : Block) (w : Chain) : (w.pref c).value h x = (c.map h).mul (w.value h x) := by
  cases w <;> simp [Chain.pref, Chain.value, mapMulBlock, blockAssoc]

private def chainOf : List Letter → Chain
  | [] => .last identityBlock
  | .fixed c :: w => (chainOf w).pref (spin c)
  | .forward :: w => .step identityBlock false (chainOf w)
  | .backward :: w => .step identityBlock true (chainOf w)

private theorem chainSpin (w : List Letter) (x : Quaternion ℝ) :
    (chainOf w).value (RingHom.id ℂ) (spin x) = spin (wordValue w x) := by
  have hid (u : Block) : u.map id = u := rfl
  induction w with
  | nil => apply SqBlock.ext <;> apply Complex.ext <;> norm_num [chainOf, Chain.value, identityBlock, spin, wordValue, SqBlock.map] <;> rfl
  | cons s w ih =>
    change _ = spin (s.value x * wordValue w x)
    cases s <;>
      simp [chainOf, Chain.value, prefValue, hid, blockOne, ih, Letter.value,
        signedBlock, spinMul, spinStar]

private def Chain.len : Chain → ℕ
  | .last _ => 0
  | .step _ _ w => w.len + 1

private theorem prefLen (w : Chain) (k : Block) : (w.pref k).len = w.len := by
  cases w <;> rfl

private theorem mapChain {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (h : ℂ →+* R) (x : SqBlock R) (w : Chain) :
    (w.value h x).map f = w.value (f.comp h) (x.map f) := by
  induction w with
  | last m => rfl
  | step m b w ih =>
    have hsign : (signedBlock b x).map f = signedBlock b (x.map f) := by
      cases b <;> apply SqBlock.ext <;> simp [signedBlock, SqBlock.adj, SqBlock.map]
    simp only [Chain.value, mapMulBlock, ih, hsign]
    rfl

private abbrev Surf := MvPolynomial (Fin 2) ℂ
private abbrev sc : ℂ →+* Surf := MvPolynomial.C
private abbrev sVar : Surf := MvPolynomial.X 0
private abbrev tVar : Surf := MvPolynomial.X 1
private def chart : SqBlock Surf := ⟨1, tVar, sVar, sVar * tVar⟩

private def onChart (s t : ℂ) : Surf →+* ℂ := MvPolynomial.eval ![s, t]

private def col₀ (b : Bool) : Surf := if b then -tVar else 1
private def col₁ (b : Bool) : Surf := if b then 1 else sVar
private def row₀ (b : Bool) : Surf := if b then -sVar else 1
private def row₁ (b : Bool) : Surf := if b then 1 else tVar

private def topEntry (m : Block) (b : Bool) :=
  sc m.a * col₀ b + sc m.b * col₁ b
private def botEntry (m : Block) (b : Bool) :=
  sc m.c * col₀ b + sc m.d * col₁ b
-- On the rank-one chart each signed matrix is a column times a row.
-- This scalar joins the row of one factor to the column of the next.
private def crossing (b : Bool) (m : Block) (c : Bool) :=
  row₀ b * topEntry m c + row₁ b * botEntry m c
private def scalarBlock (z : ℂ) : Block := ⟨z, 0, 0, z⟩

private theorem crossingZero (b c : Bool) (m : Block) (hm : m.det ≠ 0)
    (h : crossing b m c = 0) : c = !b ∧ m = scalarBlock m.a := by
  have ev (u v : ℂ) := congrArg (onChart u v) h
  have h₀ := ev 0 0
  have h₁ := ev 0 1
  have h₂ := ev 1 0
  have h₃ := ev 1 1
  have h₄ := ev (-1) (-1)
  cases b <;> cases c <;>
    simp [crossing, row₀, row₁, col₀, col₁, topEntry, botEntry, onChart] at h₀ h₁ h₂ h₃ h₄
  · exact False.elim (hm (by simp [SqBlock.det, h₀, show m.b = 0 by linear_combination h₂ - h₀]))
  · refine ⟨rfl, ?_⟩
    apply SqBlock.ext <;> simp only [scalarBlock]
    all_goals first | rfl | linear_combination h₀ |
      linear_combination (2 * h₀ - h₁ - h₄) / 2 |
      linear_combination (h₁ - h₄) / 2
  · refine ⟨rfl, ?_⟩
    apply SqBlock.ext <;> simp only [scalarBlock]
    all_goals first | rfl | linear_combination h₀ |
      linear_combination (2 * h₀ - h₂ - h₄) / 2 |
      linear_combination (h₂ - h₄) / 2
  · exact False.elim (hm (by simp [SqBlock.det, h₀, show m.b = 0 by linear_combination h₀ - h₂]))

private theorem chartStep (m : Block) (b : Bool) (w : Chain) :
    let k := row₀ b * (w.value sc chart).a + row₁ b * (w.value sc chart).c
    ((Chain.step m b w).value sc chart).a = topEntry m b * k ∧
    ((Chain.step m b w).value sc chart).c = botEntry m b * k := by
  cases b <;> constructor <;>
    simp [Chain.value, chart, signedBlock, SqBlock.mul, SqBlock.adj, SqBlock.map,
      topEntry, botEntry, row₀, row₁, col₀, col₁] <;> ring

private def SameOnSphere (u v : Chain) := ∀ q : Sphere,
  u.value (RingHom.id ℂ) (spin q.val) = v.value (RingHom.id ℂ) (spin q.val)

private def MinimalChain (w : Chain) := ∀ v : Chain, SameOnSphere w v → w.len ≤ v.len

private theorem minimalTail {m b w} (h : MinimalChain (.step m b w)) : MinimalChain w := by
  intro v hv
  have hlen := h (.step m b v) (fun q => by simp only [Chain.value, hv q])
  simpa only [Chain.len, Nat.add_le_add_iff_right] using hlen

private def atIdentity (w : Chain) := w.value (RingHom.id ℂ) identityBlock

private theorem detAtStep (m : Block) (b : Bool) (w : Chain) :
    (atIdentity (.step m b w)).det = m.det * (atIdentity w).det := by
  change ((m.map _).mul ((signedBlock b identityBlock).mul _)).det = _
  rw [blockDetMul, blockDetMul]
  have hd : (signedBlock b (identityBlock : Block)).det = 1 := by cases b <;> norm_num [signedBlock, identityBlock, SqBlock.det, SqBlock.adj]
  rw [hd, one_mul]
  rfl

private theorem betweenCancel (b : Bool) (q : Sphere) (z : ℂ) :
    ((signedBlock b (spin q.val)).mul (scalarBlock z)).mul
      (signedBlock (!b) (spin q.val)) = scalarBlock z := by
  have h := spinUnit q
  generalize spin q.val = m at h ⊢
  unfold SqBlock.det at h
  cases b <;> apply SqBlock.ext <;> simp [signedBlock, scalarBlock, SqBlock.mul, SqBlock.adj] <;>
    first | linear_combination z * h | ring

private theorem minimalCrossing {m b n c w}
    (h : MinimalChain (.step m b (.step n c w))) (hn : n.det ≠ 0) :
    crossing b n c ≠ 0 := by
  intro hz
  obtain ⟨rfl, hs⟩ := crossingZero b c n hn hz
  have he : SameOnSphere (.step m b (.step n (!b) w)) (w.pref (m.mul (scalarBlock n.a))) := by
    intro q
    simp only [Chain.value, prefValue]
    change m.mul ((signedBlock b (spin q.val)).mul (n.mul
      ((signedBlock (!b) (spin q.val)).mul _))) = (m.mul (scalarBlock n.a)).mul _
    rw [hs]
    simp only [← blockAssoc]
    have hh := betweenCancel b q n.a
    calc
      _ = (m.mul (((signedBlock b (spin q.val)).mul (scalarBlock n.a)).mul
        (signedBlock (!b) (spin q.val)))).mul (w.value (RingHom.id ℂ) (spin q.val)) := by simp only [blockAssoc]
      _ = _ := by rw [hh]; rfl
  have hlen := h _ he
  simp [Chain.len, prefLen] at hlen

private theorem endFactor {m : Block} (hm : m.det ≠ 0) (b : Bool) :
    row₀ b * sc m.a + row₁ b * sc m.c ≠ 0 := by
  intro hz
  have h₀ := congrArg (onChart 0 0) hz
  have h₁ := congrArg (onChart 1 1) hz
  apply hm
  cases b <;> simp [onChart, row₀, row₁] at h₀ h₁ <;> unfold SqBlock.det <;>
    simp_all

private def rowTail (b : Bool) (w : Chain) :=
  row₀ b * (w.value sc chart).a + row₁ b * (w.value sc chart).c

private theorem rowTailNe (m : Block) (b : Bool) (w : Chain)
    (h : MinimalChain (.step m b w)) (hd : (atIdentity w).det ≠ 0) :
    rowTail b w ≠ 0 := by
  induction w generalizing m b with
  | last n => exact endFactor hd b
  | step n c w ih =>
    rw [detAtStep, mul_ne_zero_iff] at hd
    have hc := minimalCrossing h hd.1
    have ht := ih n c (minimalTail h) hd.2
    have hr : rowTail b (.step n c w) = crossing b n c * rowTail c w := by
      obtain ⟨ha, hb⟩ := chartStep n c w
      unfold rowTail crossing
      rw [ha, hb]
      ring
    rw [hr]
    exact mul_ne_zero hc ht

private def genCubic {R : Type*} [CommRing R] (k l : R) (m : SqBlock R) : SqBlock R :=
  ⟨m.a ^ 3, m.b * (m.a * m.d + k * m.det),
    m.c * (m.a * m.d + l * m.det), m.d ^ 3⟩

private theorem genCubicMap {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (k l : R) (m : SqBlock R) :
    (genCubic k l m).map f = genCubic (f k) (f l) (m.map f) := by
  apply SqBlock.ext <;> simp [genCubic, SqBlock.det, SqBlock.map]

private theorem genCubicScale {R : Type*} [CommRing R] (k l r : R) (m : SqBlock R) :
    genCubic k l (SqBlock.scale r m) = SqBlock.scale (r ^ 3) (genCubic k l m) := by
  apply SqBlock.ext <;> simp [genCubic, SqBlock.scale, SqBlock.det] <;> ring

private theorem chainScale {R : Type*} [CommRing R] (f : ℂ →+* R) (r : R)
    (m : SqBlock R) (w : Chain) :
    w.value f (SqBlock.scale r m) = SqBlock.scale (r ^ w.len) (w.value f m) := by
  induction w with
  | last n => apply SqBlock.ext <;> simp [Chain.value, Chain.len, SqBlock.scale]
  | step n b w ih =>
    simp only [Chain.value, ih, Chain.len, pow_succ]
    cases b <;> apply SqBlock.ext <;>
      simp [signedBlock, SqBlock.scale, SqBlock.mul, SqBlock.adj] <;> ring

private theorem spinScale (r : ℝ) (x : Quaternion ℝ) :
    spin (r • x) = SqBlock.scale (r : ℂ) (spin x) := by
  apply SqBlock.ext <;> apply Complex.ext <;> simp [spin, SqBlock.scale, Complex.mul_re, Complex.mul_im]

private def RepresentsCubic (w : Chain) := ∀ q : Sphere,
  w.value (RingHom.id ℂ) (spin q.val) = spin (cubicMap q).val

private theorem realColumn (w : Chain) (hw : RepresentsCubic w) (x : Quaternion ℝ) :
    let a := w.value (RingHom.id ℂ) (spin x)
    let b := genCubic phase (star phase) (spin x)
    a.c * b.a = a.a * b.c := by
  dsimp only
  have hx : spin x = SqBlock.scale (‖x‖ : ℂ) (spin (direction x).val) := by
    rw [← spinScale, radial_recover]
  rw [hx, chainScale, genCubicScale, hw (direction x), ← spinCubic]
  change (_ * (splitCubic _ _).c) * (_ * (splitCubic _ _).a) =
    (_ * (splitCubic _ _).a) * (_ * (splitCubic _ _).c)
  ring

private abbrev CoordRing := MvPolynomial (Fin 4) ℂ
private abbrev cc : ℂ →+* CoordRing := MvPolynomial.C

private def genericInput : SqBlock CoordRing :=
  let x : Fin 4 → CoordRing := MvPolynomial.X
  ⟨x 0 + cc Complex.I * x 1, x 2 + cc Complex.I * x 3,
   -x 2 + cc Complex.I * x 3, x 0 - cc Complex.I * x 1⟩

private def liftInput (x : Fin 4 → ℝ) : Quaternion ℝ := ⟨x 0, x 1, x 2, x 3⟩

private theorem evalInput (x : Fin 4 → ℝ) :
    genericInput.map (MvPolynomial.eval (fun i => (x i : ℂ))) = spin (liftInput x) := by
  apply SqBlock.ext <;> apply Complex.ext <;>
    simp [genericInput, SqBlock.map, spin, liftInput, Complex.mul_re, Complex.mul_im]

-- Homogeneity gives the column identity on real quaternion coordinates.
-- Polynomial identity on their Cartesian product extends it to complex inputs.
private theorem polynomialColumn (w : Chain) (hw : RepresentsCubic w) :
    let a := w.value cc genericInput
    let b := genCubic (cc phase) (cc (star phase)) genericInput
    a.c * b.a = a.a * b.c := by
  dsimp only
  apply MvPolynomial.funext_set (fun _ => Set.range ((↑) : ℝ → ℂ))
    (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  have hr (i : Fin 4) : ∃ r : ℝ, (r : ℂ) = x i := hx i (Set.mem_univ i)
  choose y hy using hr
  have hxy : x = fun i => (y i : ℂ) := funext fun i => (hy i).symm
  subst x
  let ev := MvPolynomial.eval (fun i => (y i : ℂ))
  have hc : ev.comp cc = RingHom.id ℂ := by ext z; simp [ev]
  have ha := mapChain ev cc genericInput w
  have hb := genCubicMap ev (cc phase) (cc (star phase)) genericInput
  rw [hc, evalInput] at ha
  rw [evalInput] at hb
  simp only [map_mul]
  change ((w.value cc genericInput).map ev).c * ((genCubic _ _ genericInput).map ev).a =
    ((w.value cc genericInput).map ev).a * ((genCubic _ _ genericInput).map ev).c
  rw [ha, hb]
  simpa [ev] using realColumn w hw (liftInput y)

private def halfC : Surf := sc ((1 : ℂ) / 2)
private def imagHalf : Surf := sc (-Complex.I / 2)

private def chartCoords : Fin 4 → Surf :=
  ![halfC * (1 + sVar * tVar), imagHalf * (1 - sVar * tVar),
    halfC * (tVar - sVar), imagHalf * (tVar + sVar)]

private def specialize : CoordRing →+* Surf := MvPolynomial.eval₂Hom sc chartCoords

private theorem specializeInput : genericInput.map specialize = chart := by
  have hi : sc Complex.I * imagHalf = halfC := by
    unfold imagHalf halfC
    rw [← map_mul]
    congr 1
    rw [mul_div_assoc', mul_neg, Complex.I_mul_I]
    ring
  have hh : 2 * halfC = 1 := by
    change (2 : Surf) * sc _ = 1
    simpa only [map_mul, map_ofNat, map_one] using congrArg sc (show (2 : ℂ) * (1 / 2) = 1 by norm_num)
  apply SqBlock.ext <;>
    simp [SqBlock.map, genericInput, specialize, chartCoords, chart, ← mul_assoc, hi] <;>
    first | linear_combination hh | linear_combination tVar * hh |
      linear_combination sVar * hh | linear_combination sVar * tVar * hh

private theorem chartColumn (w : Chain) (hw : RepresentsCubic w) :
    (w.value sc chart).c = (w.value sc chart).a * (sVar ^ 2 * tVar) := by
  have h := congrArg specialize (polynomialColumn w hw)
  simp only [map_mul] at h
  change ((w.value cc genericInput).map specialize).c *
    ((genCubic _ _ genericInput).map specialize).a =
    ((w.value cc genericInput).map specialize).a *
    ((genCubic _ _ genericInput).map specialize).c at h
  rw [mapChain, genCubicMap, specializeInput] at h
  have hc : specialize.comp cc = sc := by ext z; simp [specialize]
  rw [hc] at h
  have hd : chart.det = 0 := by simp [chart, SqBlock.det, mul_comm]
  simp only [genCubic, hd, mul_zero, add_zero] at h
  simpa [chart, pow_two, mul_assoc] using h

private theorem atIdNonzero (w : Chain) (hw : RepresentsCubic w) :
    (atIdentity w).det ≠ 0 := by
  let oneQ : Sphere := ⟨1, norm_one⟩
  have h₁ : spin oneQ.val = identityBlock := by
    apply SqBlock.ext <;> apply Complex.ext <;> norm_num [spin, oneQ, identityBlock] <;> rfl
  have h := hw oneQ
  rw [h₁] at h
  change (w.value _ _).det ≠ 0
  rw [h, spinUnit]
  exact one_ne_zero

private theorem constantImpossible (m : Block) (hd : m.det ≠ 0)
    (hc : sc m.c = sc m.a * (sVar ^ 2 * tVar)) : False := by
  have h₀ := congrArg (onChart 0 0) hc
  have h₁ := congrArg (onChart 1 1) hc
  simp [onChart] at h₀ h₁
  exact hd (by simp [SqBlock.det, ← h₁, h₀])

private theorem stepImpossible (m : Block) (b : Bool) (w : Chain)
    (h : MinimalChain (.step m b w)) (hw : RepresentsCubic (.step m b w)) : False := by
  have hd := atIdNonzero _ hw
  rw [detAtStep, mul_ne_zero_iff] at hd
  have hk := rowTailNe m b w h hd.2
  obtain ⟨ha, hc⟩ := chartStep m b w
  have he := chartColumn _ hw
  rw [ha, hc] at he
  have hprod : botEntry m b * rowTail b w =
      (topEntry m b * (sVar ^ 2 * tVar)) * rowTail b w := by
    dsimp [rowTail]
    rw [mul_right_comm]
    exact he
  have hcoeff := mul_right_cancel₀ hk hprod
  apply cubicImageObstruction m hd.1
  cases b
  · left
    intro s t
    simpa [onChart, botEntry, topEntry, col₀, col₁] using
      (congrArg (onChart s t) hcoeff).symm
  · right
    intro s t
    simpa [onChart, botEntry, topEntry, col₀, col₁, sub_eq_add_neg, add_comm] using
      (congrArg (onChart s t) hcoeff).symm

private theorem cubicNotGenerated : ¬ Generated cubicMap := by
  intro hg
  classical
  obtain ⟨w, hw⟩ := generatedHasWord isometryHasWord hg
  have hex : ∃ n, ∃ v : Chain, v.len = n ∧ RepresentsCubic v := by
    refine ⟨_, chainOf w, rfl, fun q => ?_⟩
    rw [chainSpin, hw]
  obtain ⟨v, hv, hc⟩ := Nat.find_spec hex
  have hmin : MinimalChain v := by
    intro u hu
    rw [hv]
    exact Nat.find_min' hex ⟨u, rfl, fun q => (hu q).symm.trans (hc q)⟩
  cases v with
  | last m => exact constantImpossible m (atIdNonzero _ hc) (chartColumn _ hc)
  | step m b tail => exact stepImpossible m b tail hmin hc

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84877.main) := by
  intro h
  exact cubicNotGenerated (h cubicMap cubicPolynomial)
