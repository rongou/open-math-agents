import OMAStatements.S_mo_185541

open OMA.S_mo_185541

namespace MO185541Proof

abbrev C1 := CliffordAlgebra negSq

def e1 : C1 := CliffordAlgebra.ι negSq 1

lemma e1_sq : e1 * e1 = -1 := by
  have h := CliffordAlgebra.ι_sq_scalar negSq (1 : ℚ)
  rw [e1, h]
  have h1 : negSq (1 : ℚ) = -1 := by simp [negSq, QuadraticMap.sq]
  rw [h1, map_neg, map_one]

lemma ι_eq (q : ℚ) : CliffordAlgebra.ι negSq q = algebraMap ℚ C1 q * e1 := by
  have h : q = q • (1 : ℚ) := by simp
  conv_lhs => rw [h]
  rw [LinearMap.map_smul, Algebra.smul_def]
  rfl

/-- Algebra map `C1 →ₐ[ℚ] ℂ` sending `e1 ↦ I`. -/
noncomputable def toComplex : C1 →ₐ[ℚ] ℂ :=
  CliffordAlgebra.lift negSq ⟨
    { toFun := fun q => (q : ℂ) * Complex.I
      map_add' := fun x y => by push_cast; ring
      map_smul' := fun r x => by simp [Algebra.smul_def]; ring },
    fun q => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, negSq,
        Algebra.algebraMap_eq_smul_one, Rat.smul_def]
      change ((q : ℂ) * Complex.I) * ((q : ℂ) * Complex.I) = (-(q * q) : ℚ) • (1 : ℂ)
      rw [Rat.smul_def]
      push_cast
      ring_nf
      simp [Complex.I_sq]
  ⟩

lemma toComplex_e1 : toComplex e1 = Complex.I := by
  simp [toComplex, e1]

lemma C1_span (x : C1) : ∃ a b : ℚ, x = algebraMap ℚ C1 a + algebraMap ℚ C1 b * e1 := by
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    exact ⟨r, 0, by simp⟩
  | ι m =>
    exact ⟨0, m, by simp [ι_eq]⟩
  | mul x y hx hy =>
    rcases hx with ⟨a, b, rfl⟩
    rcases hy with ⟨c, d, rfl⟩
    refine ⟨a * c - b * d, a * d + b * c, ?_⟩
    have hcomm : ∀ r : ℚ, e1 * algebraMap ℚ C1 r = algebraMap ℚ C1 r * e1 :=
      fun r => (Algebra.commutes r e1).symm
    have h1 : (algebraMap ℚ C1 a + algebraMap ℚ C1 b * e1) *
        (algebraMap ℚ C1 c + algebraMap ℚ C1 d * e1) =
        algebraMap ℚ C1 a * algebraMap ℚ C1 c +
        algebraMap ℚ C1 a * (algebraMap ℚ C1 d * e1) +
        algebraMap ℚ C1 b * (e1 * algebraMap ℚ C1 c) +
        algebraMap ℚ C1 b * (e1 * algebraMap ℚ C1 d) * e1 := by
      noncomm_ring
    rw [h1, hcomm c, hcomm d]
    have h2 : algebraMap ℚ C1 b * (algebraMap ℚ C1 d * e1) * e1 =
        algebraMap ℚ C1 b * algebraMap ℚ C1 d * (e1 * e1) := by
      noncomm_ring
    rw [h2, e1_sq]
    simp only [map_sub, map_add, map_mul]
    noncomm_ring
  | add x y hx hy =>
    rcases hx with ⟨a, b, rfl⟩
    rcases hy with ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    simp only [map_add]
    noncomm_ring

lemma toComplex_injective : Function.Injective toComplex := by
  intro x y hxy
  rcases C1_span x with ⟨a, b, rfl⟩
  rcases C1_span y with ⟨c, d, rfl⟩
  simp only [map_add, map_mul, AlgHom.commutes, toComplex_e1] at hxy
  have hre := congr_arg Complex.re hxy
  have him := congr_arg Complex.im hxy
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, mul_zero, mul_one,
    eq_ratCast, Complex.ratCast_re, Complex.ratCast_im, sub_zero, add_zero, zero_add] at hre him
  have hac : a = c := by exact_mod_cast hre
  have hbd : b = d := by exact_mod_cast him
  subst hac; subst hbd; rfl

/-- Embed `GaussianInt` (`ℤ[i]`) into `C1`. -/
def fromGauss (z : GaussianInt) : C1 :=
  algebraMap ℚ C1 (z.re : ℚ) + algebraMap ℚ C1 (z.im : ℚ) * e1

lemma toComplex_fromGauss (z : GaussianInt) :
    toComplex (fromGauss z) = (z.re : ℂ) + (z.im : ℂ) * Complex.I := by
  simp [fromGauss, toComplex_e1]

lemma fromGauss_injective : Function.Injective fromGauss := by
  intro x y h
  have h' := congr_arg toComplex h
  rw [toComplex_fromGauss, toComplex_fromGauss] at h'
  have hre := congr_arg Complex.re h'
  have him := congr_arg Complex.im h'
  simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.add_im, Complex.mul_im, mul_zero, mul_one,
    Complex.intCast_re, Complex.intCast_im, sub_zero, add_zero, zero_add] at hre him
  have hx : x.re = y.re := by exact_mod_cast hre
  have hy : x.im = y.im := by exact_mod_cast him
  ext <;> assumption

def fromGaussHom : GaussianInt →+* C1 where
  toFun := fromGauss
  map_one' := by
    apply toComplex_injective
    simp [toComplex_fromGauss]
  map_mul' x y := by
    apply toComplex_injective
    simp only [map_mul, toComplex_fromGauss]
    have hre : (x * y).re = x.re * y.re - x.im * y.im := by simp [sub_eq_add_neg]
    have him : (x * y).im = x.re * y.im + x.im * y.re := by simp
    rw [hre, him]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  map_zero' := by
    apply toComplex_injective
    simp [toComplex_fromGauss]
  map_add' x y := by
    apply toComplex_injective
    simp only [map_add, toComplex_fromGauss]
    have hre : (x + y).re = x.re + y.re := rfl
    have him : (x + y).im = x.im + y.im := rfl
    rw [hre, him]
    push_cast
    ring

/-- The maximal order `ℤ[i]` inside `C1`. -/
def Omax : Subring C1 := fromGaussHom.range

/-- The subring `ℤ[2i]` inside `GaussianInt`. -/
def R2 : Subring GaussianInt where
  carrier := {z : GaussianInt | Even z.im}
  mul_mem' {a b} ha hb := by
    rcases ha with ⟨k, hk⟩
    rcases hb with ⟨m, hm⟩
    exact ⟨a.re * m + k * b.re, by
      have him : (a * b).im = a.re * b.im + a.im * b.re := by simp
      rw [him, hk, hm]; ring⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' {a b} ha hb := by
    rcases ha with ⟨k, hk⟩
    rcases hb with ⟨m, hm⟩
    exact ⟨k + m, by
      have him : (a + b).im = a.im + b.im := rfl
      rw [him, hk, hm]; ring⟩
  zero_mem' := ⟨0, by simp⟩
  neg_mem' {a} ha := by
    rcases ha with ⟨k, hk⟩
    exact ⟨-k, by
      have him : (-a).im = -a.im := rfl
      rw [him, hk]; ring⟩

/-- The non-maximal order `ℤ[2i]` inside `C1`. -/
def O2 : Subring C1 := R2.map fromGaussHom

lemma O2_lt_Omax : O2 < Omax := by
  refine lt_of_le_of_ne ?_ ?_
  · rintro _ ⟨z, -, rfl⟩
    exact ⟨z, rfl⟩
  · intro heq
    have hi : fromGaussHom ⟨0, 1⟩ ∈ Omax := ⟨⟨0, 1⟩, rfl⟩
    rw [← heq] at hi
    rcases hi with ⟨z, hz, hzeq⟩
    have h1 := fromGauss_injective hzeq
    rw [h1] at hz
    rcases hz with ⟨k, hk⟩
    simp at hk
    omega

lemma O2_isZOrder : IsZOrder O2 := by
  classical
  constructor
  · rw [Module.finite_def]
    let g1 : O2 := ⟨fromGaussHom ⟨1, 0⟩, ⟨⟨1, 0⟩, ⟨0, by simp⟩, rfl⟩⟩
    let g2 : O2 := ⟨fromGaussHom ⟨0, 2⟩, ⟨⟨0, 2⟩, ⟨1, by simp⟩, rfl⟩⟩
    refine ⟨{g1, g2}, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    rcases hx with ⟨z, ⟨k, hk⟩, rfl⟩
    have hz : z = z.re • (⟨1, 0⟩ : GaussianInt) + k • (⟨0, 2⟩ : GaussianInt) := by
      ext
      · simp
      · simp [hk]; ring
    have hx_eq : (⟨fromGaussHom z, ⟨z, ⟨k, hk⟩, rfl⟩⟩ : O2) = z.re • g1 + k • g2 := by
      apply Subtype.ext
      change fromGaussHom z = z.re • fromGaussHom ⟨1, 0⟩ + k • fromGaussHom ⟨0, 2⟩
      conv_lhs => rw [hz]
      rw [map_add, map_zsmul, map_zsmul]
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [eq_top_iff]
    intro x _
    rcases C1_span x with ⟨a, b, rfl⟩
    have h1 : (1 : C1) ∈ O2 := O2.one_mem
    have h2 : algebraMap ℚ C1 2 * e1 ∈ O2 := by
      refine ⟨⟨0, 2⟩, ⟨1, by simp⟩, ?_⟩
      simp [fromGaussHom, fromGauss]
    have ha : algebraMap ℚ C1 a = a • (1 : C1) := by
      rw [Algebra.smul_def, mul_one]
    have hb : algebraMap ℚ C1 b * e1 = (b / 2) • (algebraMap ℚ C1 2 * e1) := by
      rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
      congr 1
      ring
    rw [ha, hb]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span h1))
      (Submodule.smul_mem _ _ (Submodule.subset_span h2))

lemma Omax_isZOrder : IsZOrder Omax := by
  classical
  constructor
  · rw [Module.finite_def]
    let g1 : Omax := ⟨fromGaussHom ⟨1, 0⟩, ⟨⟨1, 0⟩, rfl⟩⟩
    let g2 : Omax := ⟨fromGaussHom ⟨0, 1⟩, ⟨⟨0, 1⟩, rfl⟩⟩
    refine ⟨{g1, g2}, ?_⟩
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ -
    rcases hx with ⟨z, rfl⟩
    have hz : z = z.re • (⟨1, 0⟩ : GaussianInt) + z.im • (⟨0, 1⟩ : GaussianInt) := by
      ext <;> simp
    have hx_eq : (⟨fromGaussHom z, ⟨z, rfl⟩⟩ : Omax) = z.re • g1 + z.im • g2 := by
      apply Subtype.ext
      change fromGaussHom z = z.re • fromGaussHom ⟨1, 0⟩ + z.im • fromGaussHom ⟨0, 1⟩
      conv_lhs => rw [hz]
      rw [map_add, map_zsmul, map_zsmul]
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [eq_top_iff]
    intro x _
    exact Submodule.span_mono (le_of_lt O2_lt_Omax) (O2_isZOrder.2 ▸ Submodule.mem_top)

/-- Ring equivalence `R2 ≃+* O2`. -/
noncomputable def equivR2O2 : R2 ≃+* O2 :=
  RingEquiv.ofBijective
    ({ toFun := fun x => ⟨fromGaussHom x.1, ⟨x.1, x.2, rfl⟩⟩
       map_one' := by ext; exact map_one fromGaussHom
       map_mul' := fun x y => by ext; exact map_mul fromGaussHom x.1 y.1
       map_zero' := by ext; exact map_zero fromGaussHom
       map_add' := fun x y => by ext; exact map_add fromGaussHom x.1 y.1 } : R2 →+* O2)
    ⟨fun x y h => Subtype.ext (fromGauss_injective (congr_arg Subtype.val h)),
     fun ⟨y, hy⟩ => by
      rcases hy with ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩⟩

/-- Key lemma: every invertible ideal of `R2 = ℤ[2i]` is principal. -/
lemma R2_class_number_one :
    ∀ I : Ideal R2, (∃ (J : Ideal R2) (d : R2), d ≠ 0 ∧ I * J = Ideal.span {d}) →
      ∃ a : R2, I = Ideal.span {a} := by
  intro I ⟨J, d, hd0, hIJ⟩
  let f : R2 →+* GaussianInt := R2.subtype
  let IS : Ideal GaussianInt := Ideal.map f I
  let JS : Ideal GaussianInt := Ideal.map f J
  obtain ⟨α, hα⟩ := IsPrincipalIdealRing.principal IS
  obtain ⟨β, hβ⟩ := IsPrincipalIdealRing.principal JS
  change IS = Ideal.span {α} at hα
  change JS = Ideal.span {β} at hβ
  have hISJS : IS * JS = Ideal.span {d.1} := by
    rw [← Ideal.map_mul, hIJ, Ideal.map_span, Set.image_singleton]
    rfl
  have hαβ_span : Ideal.span {α * β} = Ideal.span {d.1} := by
    rw [← Ideal.span_singleton_mul_span_singleton, ← hα, ← hβ, hISJS]
  have hd1_ne : d.1 ≠ 0 := fun h => hd0 (Subtype.ext h)
  have hassoc : Associated (α * β) d.1 := Ideal.span_singleton_eq_span_singleton.mp hαβ_span
  rcases hassoc with ⟨u, hu⟩
  let α' : GaussianInt := α * u
  have hα' : IS = Ideal.span {α'} := by
    rw [hα, Ideal.span_singleton_eq_span_singleton]
    exact ⟨u, rfl⟩
  have hα'β : α' * β = d.1 := by
    change α * ↑u * β = d.1
    rw [mul_right_comm, hu]
  have hα'_ne : α' ≠ 0 := by
    intro h; rw [h, zero_mul] at hα'β; exact hd1_ne hα'β.symm
  have hβ_ne : β ≠ 0 := by
    intro h; rw [h, mul_zero] at hα'β; exact hd1_ne hα'β.symm
  have hkey : ∀ (K : Ideal R2) (γ : GaussianInt), γ ≠ 0 →
      Ideal.map f K = Ideal.span {γ} →
      (∃ x ∈ K, x.1 = γ) ∨ (∃ x ∈ K, x.1 = ⟨0, 1⟩ * γ) := by
    intro K γ hγ hK
    have hmem : γ ∈ Ideal.map f K := by rw [hK]; exact Ideal.subset_span rfl
    have hsplit : ∀ z ∈ Ideal.map f K, ∃ x ∈ K, ∃ y ∈ K, z = x.1 + ⟨0, 1⟩ * y.1 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem w hw =>
        rcases hw with ⟨x, hx, rfl⟩
        exact ⟨x, hx, 0, K.zero_mem, by simp [f]⟩
      | zero =>
        exact ⟨0, K.zero_mem, 0, K.zero_mem, by simp⟩
      | add w₁ w₂ _ _ ih₁ ih₂ =>
        rcases ih₁ with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
        rcases ih₂ with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
        refine ⟨x₁ + x₂, K.add_mem hx₁ hx₂, y₁ + y₂, K.add_mem hy₁ hy₂, ?_⟩
        simp only [Subring.coe_add]; ring
      | smul c w _ ih =>
        rcases ih with ⟨x, hx, y, hy, rfl⟩
        let c0 : R2 := ⟨⟨c.re, 0⟩, ⟨0, by simp⟩⟩
        let c1 : R2 := ⟨⟨c.im, 0⟩, ⟨0, by simp⟩⟩
        refine ⟨c0 * x - c1 * y, K.sub_mem (K.mul_mem_left c0 hx) (K.mul_mem_left c1 hy),
                c0 * y + c1 * x, K.add_mem (K.mul_mem_left c0 hy) (K.mul_mem_left c1 hx), ?_⟩
        ext <;> simp [c0, c1] <;> ring
    rcases hsplit γ hmem with ⟨x, hx, y, hy, hγxy⟩
    let twoR : R2 := ⟨⟨2, 0⟩, ⟨0, by simp⟩⟩
    let twoiR : R2 := ⟨⟨0, 2⟩, ⟨1, by simp⟩⟩
    have h2γ : (twoR * x + twoiR * y).1 = ⟨2, 0⟩ * γ := by
      rw [hγxy]; ext <;> simp [twoR, twoiR] <;> ring
    have h2iγ : (twoiR * x - twoR * y).1 = ⟨0, 2⟩ * γ := by
      rw [hγxy]; ext <;> simp [twoR, twoiR] <;> ring
    have h2γ_mem : twoR * x + twoiR * y ∈ K :=
      K.add_mem (K.mul_mem_left twoR hx) (K.mul_mem_left twoiR hy)
    have h2iγ_mem : twoiR * x - twoR * y ∈ K :=
      K.sub_mem (K.mul_mem_left twoiR hx) (K.mul_mem_left twoR hy)
    have hx_div : ∃ a : GaussianInt, x.1 = γ * a := by
      have : x.1 ∈ Ideal.span {γ} := hK ▸ Ideal.mem_map_of_mem f hx
      exact Ideal.mem_span_singleton.mp this
    have hy_div : ∃ b : GaussianInt, y.1 = γ * b := by
      have : y.1 ∈ Ideal.span {γ} := hK ▸ Ideal.mem_map_of_mem f hy
      exact Ideal.mem_span_singleton.mp this
    rcases hx_div with ⟨a, ha⟩
    rcases hy_div with ⟨b, hb⟩
    have hab : a + ⟨0, 1⟩ * b = 1 := by
      have h1 : γ * (a + ⟨0, 1⟩ * b) = γ * 1 := by
        rw [mul_one, mul_add, ← ha, mul_left_comm, ← hb, ← hγxy]
      exact mul_left_cancel₀ hγ h1
    have hab_re : a.re - b.im = 1 := by
      have := congr_arg Zsqrtd.re hab
      simp at this
      omega
    have hab_im : a.im + b.re = 0 := by
      have := congr_arg Zsqrtd.im hab
      simp at this
      omega
    by_cases ha0 : Even a.re <;> by_cases ha1 : Even a.im
    · rcases ha1 with ⟨k, hk⟩
      have hb0 : b.re = -2 * k := by omega
      rcases ha0 with ⟨m, hm⟩
      have hb1 : b.im = 2 * m - 1 := by omega
      right
      let z : R2 := y - (⟨⟨-k, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoR * x + twoiR * y) -
                        (⟨⟨m - 1, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoiR * x - twoR * y)
      refine ⟨z, K.sub_mem (K.sub_mem hy (K.mul_mem_left _ h2γ_mem)) (K.mul_mem_left _ h2iγ_mem), ?_⟩
      change y.1 - ⟨-k, 0⟩ * (twoR * x + twoiR * y).1 - ⟨m - 1, 0⟩ * (twoiR * x - twoR * y).1 =
        ⟨0, 1⟩ * γ
      rw [hb, h2γ, h2iγ]
      have hb_eq : b = ⟨-k, 0⟩ * ⟨2, 0⟩ + ⟨m - 1, 0⟩ * ⟨0, 2⟩ + ⟨0, 1⟩ := by
        ext <;> simp [hb0, hb1] <;> ring
      rw [hb_eq]; ring
    · rcases ha0 with ⟨k, hk⟩
      have ha1' : ∃ m, a.im = 2 * m + 1 := Int.not_even_iff_odd.mp ha1
      rcases ha1' with ⟨m, hm⟩
      right
      let z : R2 := x - (⟨⟨k, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoR * x + twoiR * y) -
                        (⟨⟨m, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoiR * x - twoR * y)
      refine ⟨z, K.sub_mem (K.sub_mem hx (K.mul_mem_left _ h2γ_mem)) (K.mul_mem_left _ h2iγ_mem), ?_⟩
      change x.1 - ⟨k, 0⟩ * (twoR * x + twoiR * y).1 - ⟨m, 0⟩ * (twoiR * x - twoR * y).1 =
        ⟨0, 1⟩ * γ
      rw [ha, h2γ, h2iγ]
      have ha_eq : a = ⟨k, 0⟩ * ⟨2, 0⟩ + ⟨m, 0⟩ * ⟨0, 2⟩ + ⟨0, 1⟩ := by
        ext <;> simp [hk, hm] <;> ring
      rw [ha_eq]; ring
    · have ha0' : ∃ k, a.re = 2 * k + 1 := Int.not_even_iff_odd.mp ha0
      rcases ha0' with ⟨k, hk⟩
      rcases ha1 with ⟨m, hm⟩
      left
      let z : R2 := x - (⟨⟨k, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoR * x + twoiR * y) -
                        (⟨⟨m, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoiR * x - twoR * y)
      refine ⟨z, K.sub_mem (K.sub_mem hx (K.mul_mem_left _ h2γ_mem)) (K.mul_mem_left _ h2iγ_mem), ?_⟩
      change x.1 - ⟨k, 0⟩ * (twoR * x + twoiR * y).1 - ⟨m, 0⟩ * (twoiR * x - twoR * y).1 = γ
      rw [ha, h2γ, h2iγ]
      have ha_eq : a = ⟨k, 0⟩ * ⟨2, 0⟩ + ⟨m, 0⟩ * ⟨0, 2⟩ + 1 := by
        ext <;> simp [hk, hm] <;> ring
      rw [ha_eq]; ring
    · have ha0' : ∃ k, a.re = 2 * k + 1 := Int.not_even_iff_odd.mp ha0
      have ha1' : ∃ m, a.im = 2 * m + 1 := Int.not_even_iff_odd.mp ha1
      rcases ha0' with ⟨k, hk⟩
      rcases ha1' with ⟨m, hm⟩
      have hb0 : b.re = -2 * m - 1 := by omega
      have hb1 : b.im = 2 * k := by omega
      left
      let z : R2 := y - (⟨⟨-m - 1, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoR * x + twoiR * y) -
                        (⟨⟨k, 0⟩, ⟨0, by simp⟩⟩ : R2) * (twoiR * x - twoR * y)
      refine ⟨z, K.sub_mem (K.sub_mem hy (K.mul_mem_left _ h2γ_mem)) (K.mul_mem_left _ h2iγ_mem), ?_⟩
      change y.1 - ⟨-m - 1, 0⟩ * (twoR * x + twoiR * y).1 - ⟨k, 0⟩ * (twoiR * x - twoR * y).1 = γ
      rw [hb, h2γ, h2iγ]
      have hb_eq : b = ⟨-m - 1, 0⟩ * ⟨2, 0⟩ + ⟨k, 0⟩ * ⟨0, 2⟩ + 1 := by
        ext <;> simp [hb0, hb1] <;> ring
      rw [hb_eq]; ring
  have hI_key := hkey I α' hα'_ne hα'
  have hJ_key := hkey J β hβ_ne hβ
  have finish : ∀ (a : R2) (b : R2), a ∈ I → b ∈ J →
      (a.1 * b.1 = d.1 ∨ a.1 * b.1 = -d.1) → ∃ g : R2, I = Ideal.span {g} := by
    intro a b haI hbJ hab
    refine ⟨a, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI))⟩
    intro z hzI
    have hzb : z * b ∈ I * J := Ideal.mul_mem_mul hzI hbJ
    rw [hIJ, Ideal.mem_span_singleton] at hzb
    rcases hzb with ⟨r, hr⟩
    have hr1 : z.1 * b.1 = d.1 * r.1 := congr_arg Subtype.val hr
    have hb1_ne : b.1 ≠ 0 := by
      intro hb0
      rw [hb0, mul_zero] at hab
      rcases hab with h | h
      · exact hd1_ne h.symm
      · exact hd1_ne (neg_eq_zero.mp h.symm)
    rw [Ideal.mem_span_singleton]
    rcases hab with h | h
    · refine ⟨r, Subtype.ext ?_⟩
      apply mul_right_cancel₀ hb1_ne
      rw [Subring.coe_mul, mul_right_comm, h, hr1]
    · refine ⟨-r, Subtype.ext ?_⟩
      apply mul_right_cancel₀ hb1_ne
      calc z.1 * b.1 = d.1 * r.1 := hr1
        _ = -(a.1 * b.1) * r.1 := by rw [h, neg_neg]
        _ = (a * -r).1 * b.1 := by simp only [Subring.coe_mul, Subring.coe_neg]; ring
  have no_i : ∀ (a : R2) (b : R2), a ∈ I → b ∈ J → a.1 * b.1 = ⟨0, 1⟩ * d.1 → False := by
    intro a b haI hbJ hab
    have hab_mem : a * b ∈ I * J := Ideal.mul_mem_mul haI hbJ
    rw [hIJ, Ideal.mem_span_singleton] at hab_mem
    rcases hab_mem with ⟨r, hr⟩
    have hr1 : a.1 * b.1 = d.1 * r.1 := congr_arg Subtype.val hr
    have hri : r.1 = ⟨0, 1⟩ := by
      apply mul_left_cancel₀ hd1_ne
      rw [← hr1, hab, mul_comm]
    have hrev := r.2
    rw [hri] at hrev
    rcases hrev with ⟨k, hk⟩
    simp at hk
    omega
  rcases hI_key with ⟨a, haI, ha1⟩ | ⟨a, haI, ha1⟩ <;>
  rcases hJ_key with ⟨b, hbJ, hb1⟩ | ⟨b, hbJ, hb1⟩
  · exact finish a b haI hbJ (Or.inl (by rw [ha1, hb1, hα'β]))
  · exfalso
    exact no_i a b haI hbJ (by rw [ha1, hb1]; rw [← hα'β]; ring)
  · exfalso
    exact no_i a b haI hbJ (by rw [ha1, hb1]; rw [← hα'β]; ring)
  · refine finish a b haI hbJ (Or.inr ?_)
    rw [ha1, hb1]
    have hi2 : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by ext <;> simp
    calc (⟨0, 1⟩ * α') * (⟨0, 1⟩ * β) = (⟨0, 1⟩ * ⟨0, 1⟩) * (α' * β) := by ring
      _ = -1 * d.1 := by rw [hi2, hα'β]
      _ = -d.1 := by ring

lemma O2_hasClassNumberOne : HasClassNumberOne O2 := by
  intro I ⟨J, d, hd0, hIJ⟩
  let e := equivR2O2
  let I' : Ideal R2 := Ideal.map e.symm.toRingHom I
  let J' : Ideal R2 := Ideal.map e.symm.toRingHom J
  let d' : R2 := e.symm d
  have hd'0 : d' ≠ 0 := by
    intro h
    apply hd0
    have := congr_arg e h
    simpa [d'] using this
  have hIJ' : I' * J' = Ideal.span {d'} := by
    rw [← Ideal.map_mul, hIJ, Ideal.map_span, Set.image_singleton]
    rfl
  obtain ⟨a', ha'⟩ := R2_class_number_one I' ⟨J', d', hd'0, hIJ'⟩
  refine ⟨e a', ?_⟩
  have hI_back : Ideal.map e.toRingHom I' = I := by
    simp only [I', Ideal.map_map]
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id O2 := by
      ext x; simp
    rw [hcomp, Ideal.map_id]
  rw [← hI_back, ha', Ideal.map_span, Set.image_singleton]
  rfl

end MO185541Proof

theorem OMA.solution : type_of% @OMA.S_mo_185541.main := by
  exact ⟨MO185541Proof.O2, MO185541Proof.O2_isZOrder,
    MO185541Proof.O2_hasClassNumberOne, MO185541Proof.Omax,
    MO185541Proof.Omax_isZOrder, MO185541Proof.O2_lt_Omax⟩
