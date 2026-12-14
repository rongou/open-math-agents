import OMAStatements.S_mo_373039

namespace QuadraticIdealProof

open OMA.S_mo_373039
open scoped TensorProduct

private abbrev R := ℤ√(-5)

private def generator : R := ⟨1, 1⟩
private def conjugate : R := ⟨1, -1⟩

private def I : Ideal R := Ideal.span ({(2 : R), generator} : Set R)

private theorem two_mem_I : (2 : R) ∈ I :=
  Ideal.subset_span (Set.mem_insert _ _)

private theorem generator_mem_I : generator ∈ I :=
  Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem mem_I {x : R} : x ∈ I ↔ ∃ a b : R, a * 2 + b * generator = x :=
  Ideal.mem_span_pair

private theorem one_not_mem_I : (1 : R) ∉ I := by
  intro h
  obtain ⟨a, b, hab⟩ := mem_I.mp h
  have hre := congrArg Zsqrtd.re hab
  have him := congrArg Zsqrtd.im hab
  change a.re * 2 + (-5) * a.im * 0 + (b.re * 1 + (-5) * b.im * 1) = 1 at hre
  change a.re * 0 + a.im * 2 + (b.re * 1 + b.im * 1) = 0 at him
  have hodd : 2 * (a.re - a.im - 3 * b.im) = 1 := by linarith only [hre, him]
  omega

private theorem norm_dvd {a x : R} (h : a ∣ x) : a.norm ∣ x.norm := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨b.norm, Zsqrtd.norm_mul a b⟩

private theorem norm_ne_two (a : R) : a.norm ≠ 2 := by
  intro h
  rw [Zsqrtd.norm_def] at h
  have him : a.im = 0 := by
    by_contra hne
    have hor : a.im ≤ -1 ∨ 1 ≤ a.im := by omega
    rcases hor with hneg | hpos
    · nlinarith only [h, hneg, sq_nonneg a.re, sq_nonneg (a.im + 1)]
    · nlinarith only [h, hpos, sq_nonneg a.re, sq_nonneg (a.im - 1)]
  rw [him] at h
  have hre : a.re * a.re = 2 := by nlinarith only [h]
  have hlo : -1 ≤ a.re := by
    by_contra hn
    have hneg : a.re ≤ -2 := by omega
    nlinarith only [hre, hneg, sq_nonneg (a.re + 2)]
  have hhi : a.re ≤ 1 := by
    by_contra hn
    have hpos : 2 ≤ a.re := by omega
    nlinarith only [hre, hpos, sq_nonneg (a.re - 2)]
  have hor : a.re = -1 ∨ a.re = 0 ∨ a.re = 1 := by omega
  rcases hor with he | he | he <;> norm_num [he] at hre

private theorem I_ne_span_singleton (a : R) : I ≠ Ideal.span ({a} : Set R) := by
  intro h
  have hd₂ : a ∣ (2 : R) := Ideal.mem_span_singleton.mp (h ▸ two_mem_I)
  have hdg : a ∣ generator := Ideal.mem_span_singleton.mp (h ▸ generator_mem_I)
  have hfour : a.norm ∣ (4 : ℤ) := by
    simpa only [show (2 : R).norm = 4 by decide] using norm_dvd hd₂
  have hsix : a.norm ∣ (6 : ℤ) := by
    simpa only [show generator.norm = 6 by decide] using norm_dvd hdg
  have htwo : a.norm ∣ (2 : ℤ) := by
    change a.norm ∣ (6 : ℤ) - 4
    exact dvd_sub hsix hfour
  have hnonneg := Zsqrtd.norm_nonneg (by decide : (-5 : ℤ) ≤ 0) a
  have hle := Int.le_of_dvd (by decide : (0 : ℤ) < 2) htwo
  have hne : a.norm ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff] at htwo
    omega
  have hone : a.norm = 1 := by
    have hnot := norm_ne_two a
    omega
  have hu : IsUnit a := (Zsqrtd.norm_eq_one_iff' (by decide : (-5 : ℤ) ≤ 0) a).mp hone
  have hmem : a ∈ I := h.symm ▸ Ideal.mem_span_singleton_self a
  exact one_not_mem_I ((Ideal.eq_top_iff_one I).mp (Ideal.eq_top_of_isUnit_mem I hmem hu))

private theorem ideal_smul_swap {A : Type*} [CommRing A] {J : Ideal A}
    (f : Module.Dual A J) (x y : J) : f x • y = f y • x := by
  have hxy : (x : A) • y = (y : A) • x := Subtype.ext (mul_comm (x : A) (y : A))
  have hmul : (x : A) * f y = (y : A) * f x := by
    simpa only [map_smul, smul_eq_mul] using congrArg (fun z : J => f z) hxy
  apply Subtype.ext
  change f x * (y : A) = f y * (x : A)
  rw [mul_comm (f x), mul_comm (f y), hmul]

private theorem dual_smul_swap {A : Type*} [CommRing A] {J : Ideal A}
    (f g : Module.Dual A J) (x : J) : f x • g = g x • f := by
  apply LinearMap.ext
  intro y
  change f x * g y = g x * f y
  rw [mul_comm (g x)]
  simpa only [map_smul, smul_eq_mul] using
    congrArg (fun z : J => g z) (ideal_smul_swap f x y)

private theorem invertible_of_dual_pair {A : Type*} [CommRing A] {J : Ideal A}
    (u v : J) (f g : Module.Dual A J) (h : f u + g v = 1) : Module.Invertible A J := by
  let t : Module.Dual A J ⊗[A] J := (f ⊗ₜ[A] u) + (g ⊗ₜ[A] v)
  let c := contractLeft A J
  let s : A →ₗ[A] Module.Dual A J ⊗[A] J := LinearMap.toSpanSingleton A _ t
  have hct : c t = 1 := by
    simpa only [c, t, map_add, contractLeft_apply] using h
  have hsplit (x : J) : f x • u + g x • v = x := by
    rw [ideal_smul_swap f x u, ideal_smul_swap g x v, ← add_smul, h, one_smul]
  have hsc : s.comp c = LinearMap.id := by
    apply TensorProduct.ext'
    intro k x
    change contractLeft A J (k ⊗ₜ[A] x) • t = k ⊗ₜ[A] x
    rw [contractLeft_apply]
    calc
      k x • t = ((k x • f) ⊗ₜ[A] u) + ((k x • g) ⊗ₜ[A] v) := by
        simp only [t, smul_add, TensorProduct.smul_tmul']
      _ = ((f x • k) ⊗ₜ[A] u) + ((g x • k) ⊗ₜ[A] v) := by
        rw [dual_smul_swap k f x, dual_smul_swap k g x]
      _ = k ⊗ₜ[A] (f x • u + g x • v) := by
        simp only [TensorProduct.smul_tmul, TensorProduct.tmul_add]
      _ = k ⊗ₜ[A] x := by rw [hsplit x]
  have hs : Function.LeftInverse s c := fun z => DFunLike.congr_fun hsc z
  refine ⟨⟨hs.injective, ?_⟩⟩
  intro a
  refine ⟨a • t, ?_⟩
  change c (a • t) = a
  rw [map_smul, hct, smul_eq_mul, mul_one]

private theorem two_mul_injective : Function.Injective (fun x : R => 2 * x) := by
  intro x y h
  exact Zsqrtd.eq_of_smul_eq_smul_left (d := -5) (a := 2) (by decide) h

private theorem conjugate_mul_generator : conjugate * generator = (2 : R) * 3 := by decide

private theorem exists_half (x : I) : ∃ y : R, 2 * y = conjugate * (x : R) := by
  obtain ⟨a, b, hab⟩ := mem_I.mp x.property
  refine ⟨a * conjugate + b * 3, ?_⟩
  rw [← hab, mul_add conjugate, mul_left_comm conjugate a, mul_left_comm conjugate b,
    conjugate_mul_generator]
  ring

private noncomputable def half (x : I) : R := (exists_half x).choose

private theorem two_mul_half (x : I) : 2 * half x = conjugate * (x : R) :=
  (exists_half x).choose_spec

private noncomputable def halfLinear : Module.Dual R I where
  toFun := half
  map_add' x y := by
    apply two_mul_injective
    change (2 : R) * half (x + y) = 2 * (half x + half y)
    calc
      _ = conjugate * ((x : R) + (y : R)) := two_mul_half (x + y)
      _ = _ := by rw [mul_add conjugate, mul_add (2 : R), two_mul_half x, two_mul_half y]
  map_smul' r x := by
    apply two_mul_injective
    change (2 : R) * half (r • x) = 2 * (r * half x)
    calc
      _ = conjugate * (r * (x : R)) := two_mul_half (r • x)
      _ = r * (conjugate * (x : R)) := mul_left_comm _ _ _
      _ = _ := by rw [mul_left_comm (2 : R) r, two_mul_half x]

private theorem I_invertible : Module.Invertible R I := by
  let u : I := ⟨2, two_mem_I⟩
  let v : I := ⟨generator, generator_mem_I⟩
  apply invertible_of_dual_pair u v (-Submodule.subtype I) halfLinear
  have hv : half v = 3 := by
    apply two_mul_injective
    exact (two_mul_half v).trans conjugate_mul_generator
  change -(2 : R) + half v = 1
  calc
    -(2 : R) + half v = -(2 : R) + 3 := congrArg (fun r : R => -(2 : R) + r) hv
    _ = 1 := by decide

private def coefficients (m : ℕ) (i : Fin (m + 2)) : R :=
  if i.val = 0 then 2 else if i.val = 1 then generator else 0

private theorem coefficients_span (m : ℕ) : Ideal.span (Set.range (coefficients m)) = I := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    unfold coefficients
    split
    · exact two_mem_I
    · split
      · exact generator_mem_I
      · exact I.zero_mem
  · change Ideal.span ({(2 : R), generator} : Set R) ≤ _
    apply Ideal.span_le.mpr
    intro x hx
    rcases Set.mem_insert_iff.mp hx with hx | hx
    · subst x
      exact Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩
    · have he : x = generator := Set.mem_singleton_iff.mp hx
      subst x
      exact Ideal.subset_span ⟨⟨1, by omega⟩, rfl⟩

theorem main_proof : ∀ m : ℕ, ∃ K : Submodule (ℤ√(-5)) (Fin (m + 2) → ℤ√(-5)),
    Module.Invertible (ℤ√(-5)) ((Fin (m + 2) → ℤ√(-5)) ⧸ K) ∧
    ∀ a : Fin (m + 2) → ℤ√(-5), Ideal.span (Set.range a) = ⊤ →
      K ≠ LinearMap.ker (Fintype.linearCombination (ℤ√(-5)) a) := by
  intro m
  let f := Fintype.linearCombination R (coefficients m)
  have hf : LinearMap.range f = I := by
    change LinearMap.range (Fintype.linearCombination R (coefficients m)) = I
    rw [Fintype.range_linearCombination]
    exact coefficients_span m
  let e₁ : ((Fin (m + 2) → R) ⧸ LinearMap.ker f) ≃ₗ[R] I :=
    f.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hf)
  refine ⟨LinearMap.ker f, ?_, ?_⟩
  · letI : Module.Invertible R I := I_invertible
    exact Module.Invertible.congr e₁.symm
  · intro a ha hker
    have hs : Function.Surjective (Fintype.linearCombination R a) := by
      rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
      exact ha
    change LinearMap.ker f = LinearMap.ker (Fintype.linearCombination R a) at hker
    let e₂ : ((Fin (m + 2) → R) ⧸ LinearMap.ker f) ≃ₗ[R] R :=
      (Submodule.quotEquivOfEq _ _ hker).trans (LinearMap.quotKerEquivOfSurjective _ hs)
    let e : R ≃ₗ[R] I := e₂.symm.trans e₁
    have he : Function.Surjective e.toLinearMap := e.surjective
    exact I_ne_span_singleton (e 1 : R) (Submodule.eq_span_singleton_of_surjective he)

end QuadraticIdealProof

theorem OMA.solution : type_of% @OMA.S_mo_373039.main := QuadraticIdealProof.main_proof
