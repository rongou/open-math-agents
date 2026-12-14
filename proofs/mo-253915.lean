import OMAStatements.S_mo_253915

open CategoryTheory AlgebraicGeometry WithConv
open scoped CategoryTheory.MonObj TensorProduct

universe w

section
variable (K : Type w) [Field K]

private abbrev M := Multiplicative (K × K)
private abbrev A := MonoidAlgebra K (M K)
private abbrev B := TrivSqZeroExt K (K × K)
private abbrev T := B K ⊗[K] B K

private def charB : M K →* B K where
  toFun x := 1 + TrivSqZeroExt.inr x.toAdd
  map_one' := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_add, add_mul]

private noncomputable def q : A K →ₐ[K] B K := MonoidAlgebra.lift K (B K) (M K) (charB K)

private lemma groupLike {D : Type w} [CommRing D] [Algebra K D]
    (f g : WithConv (A K →ₐ[K] D)) (m : M K) :
    (f * g).ofConv (MonoidAlgebra.of K (M K) m) =
      f.ofConv (MonoidAlgebra.of K (M K) m) * g.ofConv (MonoidAlgebra.of K (M K) m) := by
  simp [AlgHom.convMul_apply, MonoidAlgebra.of]

private lemma groupLikePow {D : Type w} [CommRing D] [Algebra K D]
    (f : WithConv (A K →ₐ[K] D)) (m : M K) (n : ℕ) :
    (f ^ n).ofConv (MonoidAlgebra.of K (M K) m) = f.ofConv (MonoidAlgebra.of K (M K) m) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, groupLike, ih, pow_succ]

private def scale (n : ℕ) : B K →ₐ[K] B K := TrivSqZeroExt.map ((n : K) • LinearMap.id)

private def u : B K := TrivSqZeroExt.inr (1, 0)
private def v : B K := TrivSqZeroExt.inr (0, 1)

private noncomputable def px : B K →ₐ[K] T K :=
  Algebra.TensorProduct.includeLeft.comp
    (TrivSqZeroExt.map ((LinearMap.inl K K K).comp (LinearMap.fst K K K)))

private noncomputable def py : B K →ₐ[K] T K :=
  Algebra.TensorProduct.includeRight.comp
    (TrivSqZeroExt.map ((LinearMap.inr K K K).comp (LinearMap.snd K K K)))

private noncomputable abbrev base := Spec (CommRingCat.of K)

private noncomputable abbrev specOver (C : Type w) [CommRing C] [Algebra K C] : Over (base K) :=
  (Spec (CommRingCat.of C)).asOver (base K)

private noncomputable def sp {C D : Type w} [CommRing C] [CommRing D]
    [Algebra K C] [Algebra K D] (g : C →ₐ[K] D) : specOver K D ⟶ specOver K C :=
  (Spec.map (CommRingCat.ofHom g.toRingHom)).asOver (base K)

private lemma sp_comp {C D V : Type w} [CommRing C] [CommRing D] [CommRing V]
    [Algebra K C] [Algebra K D] [Algebra K V] (g : C →ₐ[K] D) (h : D →ₐ[K] V) :
    sp K (h.comp g) = sp K h ≫ sp K g := by
  ext1
  change Spec.map (CommRingCat.ofHom (h.comp g).toRingHom) =
    Spec.map (CommRingCat.ofHom h.toRingHom) ≫ Spec.map (CommRingCat.ofHom g.toRingHom)
  rw [← Spec.map_comp]; rfl

private noncomputable def conv {D : Type w} [CommRing D] [Algebra K D]
    (f g : A K →ₐ[K] D) : A K →ₐ[K] D := (toConv f * toConv g).ofConv

set_option maxHeartbeats 400000 in
private theorem nonclosed :
    ¬ ∃ f : B K →ₐ[K] T K,
      f.comp (q K) = conv K (D := T K) ((px K).comp (q K)) ((py K).comp (q K)) := by
  rintro ⟨f, hh⟩
  let x := MonoidAlgebra.of K (M K) (Multiplicative.ofAdd (1, 0))
  let y := MonoidAlgebra.of K (M K) (Multiplicative.ofAdd (0, 1))
  let xy := (x - 1) * (y - 1)
  let c := conv K (D := T K) ((px K).comp (q K)) ((py K).comp (q K))
  have zeroB : (TrivSqZeroExt.inr ((0, 0) : K × K) : B K) = 0 := rfl
  have hx : c x = 1 + px K (u K) := by
    dsimp only [c, x, conv]; rw [groupLike K (D := T K)]
    simp [q, charB, u, px, py, zeroB, TensorProduct.add_tmul, Algebra.TensorProduct.one_def]
    simp only [← Algebra.TensorProduct.one_def]; exact mul_one (1 + u K ⊗ₜ[K] (1 : B K) : T K)
  have hy : c y = 1 + py K (v K) := by
    dsimp only [c, y, conv]; rw [groupLike K (D := T K)]
    simp [q, charB, v, px, py, zeroB, TensorProduct.tmul_add, Algebra.TensorProduct.one_def]
    simp only [← Algebra.TensorProduct.one_def]; exact one_mul (1 + (1 : B K) ⊗ₜ[K] v K : T K)
  have hc : px K (u K) * py K (v K) = 0 := by
    have h0 := congrArg (fun g : A K →ₐ[K] T K => g xy) hh
    change f (q K xy) = c xy at h0
    have hq0 : q K xy = 0 := by simp [xy, x, y, q, charB]
    rw [hq0, map_zero] at h0
    have h1 : c (1 : A K) = 1 := c.map_one
    simp only [xy, map_mul, map_sub, hx, hy, h1] at h0
    simpa using h0.symm
  let e₁ : B K →ₗ[K] K := (LinearMap.fst K K K).comp (TrivSqZeroExt.sndHom K (K × K))
  let e₂ : B K →ₗ[K] K := (LinearMap.snd K K K).comp (TrivSqZeroExt.sndHom K (K × K))
  have hne := congrArg (fun b : T K => Algebra.TensorProduct.lid K K (TensorProduct.map e₁ e₂ b)) hc
  have hpu : px K (u K) = u K ⊗ₜ[K] (1 : B K) := by simp [px, u]
  have hpv : py K (v K) = (1 : B K) ⊗ₜ[K] v K := by simp [py, v]
  rw [hpu, hpv] at hne; simp [e₁, e₂, u, v] at hne

local instance [Finite K] : Module.Finite K (B K) :=
  haveI : Finite (B K) := inferInstanceAs (Finite (K × (K × K)))
  Module.Finite.of_finite (R := K) (M := B K)

private theorem tor [CharP K 3] :
    (toConv (AlgHom.id K (A K)) : WithConv (A K →ₐ[K] A K)) ^ (3 : ℕ) = 1 := by
  apply WithConv.ofConv_injective; apply (MonoidAlgebra.lift K (A K) (M K)).symm.injective
  apply MonoidHom.ext; intro m
  change ((toConv (AlgHom.id K (A K)) : WithConv (A K →ₐ[K] A K)) ^ (3 : ℕ)).ofConv
    (MonoidAlgebra.of K (M K) m) = (1 : WithConv (A K →ₐ[K] A K)).ofConv (MonoidAlgebra.of K (M K) m)
  have h1 : (1 : WithConv (A K →ₐ[K] A K)).ofConv (MonoidAlgebra.of K (M K) m) = 1 := by
    simp [AlgHom.convOne_apply, MonoidAlgebra.of, MonoidAlgebra.one_def]
  rw [groupLikePow, h1]; simp only [AlgHom.id_apply, ← map_pow, ← map_one (MonoidAlgebra.of K (M K))]
  congr 1; change Multiplicative.ofAdd (3 • m.toAdd) = Multiplicative.ofAdd 0
  congr 1; ext <;> simp [nsmul_eq_mul, show (3 : K) = 0 from CharP.cast_eq_zero K 3]

private theorem st (n : ℕ) : (scale K n).comp (q K) = (toConv (q K) ^ n).ofConv := by
  apply (MonoidAlgebra.lift K (B K) (M K)).symm.injective; apply MonoidHom.ext; intro x
  change scale K n (q K (MonoidAlgebra.of K (M K) x)) =
    (toConv (q K) ^ n).ofConv (MonoidAlgebra.of K (M K) x)
  rw [groupLikePow]; simp only [q, MonoidAlgebra.lift_of, ← map_pow]
  ext <;> simp [scale, charB, nsmul_eq_mul]

private theorem rB [Finite K] (s : base K) : (specOver K (B K)).hom.finrank s = 3 := by
  change (Spec.map (CommRingCat.ofHom (algebraMap K (B K)))).finrank s = 3
  rw [Scheme.Hom.finrank_SpecMap_algebraMap K (B K) (show PrimeSpectrum K from s),
    Module.rankAtStalk_eq_finrank_of_free]
  change Module.finrank K (K × (K × K)) = 3; simp [Module.finrank_prod]

private lemma sp_mul {D : Type w} [CommRing D] [Algebra K D] (f g : A K →ₐ[K] D) :
    sp K (conv K f g) = sp K f * sp K g :=
  (Spec.mapMulEquiv (R := K) (S := A K) (T := D)).map_mul _ _

private lemma sp_surj {C D : Type w} [CommRing C] [CommRing D] [Algebra K C] [Algebra K D]
    (g : specOver K D ⟶ specOver K C) : ∃ f : C →ₐ[K] D, sp K f = g := by
  let g' : (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K D)) ⟶
      (algSpec (CommRingCat.of K)).obj (Opposite.op (CommAlgCat.of K C)) := g
  exact ⟨((algSpec.fullyFaithful (R := CommRingCat.of K)).preimage g').unop.hom,
    (algSpec.fullyFaithful (R := CommRingCat.of K)).map_preimage g'⟩

set_option maxHeartbeats 400000 in
private theorem disproofOver [Finite K] [CharP K 3] :
    ¬ (type_of% @OMA.S_mo_253915.main.{w}) := by
  intro h
  have hsurj : Function.Surjective (q K) := fun b =>
    ⟨(MonoidAlgebra.of K (M K) (Multiplicative.ofAdd b.snd) : A K) - 1 + algebraMap K (A K) b.fst, by
      simp [q, charB]; ext <;> simp⟩
  have : IsClosedImmersion (sp K (q K)).left :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom (q K).toRingHom) hsurj
  have h3 : (𝟙 (specOver K (A K))) ^ (3 : ℕ) = 1 := by
    have hh := congrArg (Spec.mapMulEquiv (R := K) (S := A K) (T := A K)) (tor K)
    rw [map_pow, map_one] at hh
    convert hh using 2; ext1; exact (Spec.map_id _).symm
  have hs (m : Fin 3) : ∃ j : specOver K (B K) ⟶ specOver K (B K),
      j ≫ sp K (q K) = sp K (q K) ^ m.val := by
    refine ⟨sp K (scale K m.val), ?_⟩
    rw [← sp_comp, st]; exact map_pow (Spec.mapMulEquiv (R := K) (S := A K) (T := B K)) _ _
  have : IsFinite (specOver K (A K)).hom := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap K (A K))))
    rw [IsFinite.SpecMap_iff]; change (algebraMap K (A K)).Finite
    rw [RingHom.finite_algebraMap]; infer_instance
  have : Flat (specOver K (A K)).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap K (A K))))
    rw [Flat.SpecMap_iff]; change (algebraMap K (A K)).Flat
    rw [RingHom.flat_algebraMap_iff]; infer_instance
  have : Flat (specOver K (B K)).hom := by
    change Flat (Spec.map (CommRingCat.ofHom (algebraMap K (B K))))
    rw [Flat.SpecMap_iff]; change (algebraMap K (B K)).Flat
    rw [RingHom.flat_algebraMap_iff]; infer_instance
  obtain ⟨g, hg⟩ := @h 3 (by decide) (base K)
    (inferInstanceAs (IsNoetherian (Spec (CommRingCat.of K)))) (specOver K (A K))
    (inferInstanceAs (CommGrpObj ((Spec (CommRingCat.of (A K))).asOver (base K))))
    (by assumption) (by assumption) (specOver K (B K)) (by assumption)
    (sp K (q K)) (by assumption) (rB K) h3 hs
  let hX : CommGrpObj (specOver K (B K)) := g
  have : IsMonHom (sp K (q K)) := hg
  obtain ⟨f, hf⟩ := sp_surj K ((sp K (px K) : specOver K (T K) ⟶ specOver K (B K)) * sp K (py K))
  have hsp : sp K (C := A K) (D := T K) (f.comp (q K)) =
      sp K (C := A K) (D := T K) (conv K (D := T K) ((px K).comp (q K)) ((py K).comp (q K))) := by
    rw [sp_comp K, hf, MonObj.mul_comp, sp_mul K, sp_comp K, sp_comp K]
  exact nonclosed K ⟨f, AlgHom.coe_ringHom_injective
    (congrArg CommRingCat.Hom.hom (Spec.map_injective (congrArg Over.Hom.left hsp)))⟩

end

private theorem disproofAt : ¬ (type_of% @OMA.S_mo_253915.main.{w}) :=
  disproofOver (ULift.{w} (ZMod 3))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253915.main) := disproofAt
