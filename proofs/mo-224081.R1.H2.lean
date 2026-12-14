import OMAReductions.R_mo_224081_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-224081.lean (author @evnsnclr)
-- The proof below is that merged proof of the full statement, unchanged except that its final
-- theorem is renamed; H2 is the full statement with one extra hypothesis.

/- Crux. For every nontrivial finite-dimensional associative unital rational
algebra A, let J = Ring.jacobson A, B = A ⧸ J, and q : A →ₐ[ℚ] B be the
quotient map. For every subring T of A satisfying
∀ x : A, ∃ d : ℕ, 0 < d ∧ d • x ∈ T, there exist σ : B →ₐ[ℚ] A
and n : ℕ such that (∀ b : B, q (σ b) = b), 0 < n, and
∀ x : A, x ∈ T → n • σ (q x) ∈ T.

A separability tensor of B controls both lifts. For a unital linear lift f
with defect D(a,b) = f(a)f(b) - f(ab) in a square-zero ideal, subtracting
∑ i, f(u i) D(v i,a) from f(a) gives a multiplicative lift.
-/

open scoped TensorProduct nonZeroDivisors
open OMA.S_mo_224081 Module

namespace OMA.Mo224081

private theorem nilElem_map {R A : Type*} [NonUnitalRing R] [Ring A]
    (f : R →ₙ+* A) {x : R} (hx : IsNilElem x) : IsNilpotent (f x) := by
  have h (k : ℕ) : f ((fun y => x * y)^[k] x) = (f x) ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', map_mul, ih]
      exact (pow_succ' (f x) (k + 1)).symm
  obtain ⟨k, hk⟩ := hx
  exact ⟨k + 1, by rw [← h, hk, map_zero]⟩

private theorem nilElem_of_map {R A : Type*} [NonUnitalRing R] [Ring A]
    (f : R →ₙ+* A) (hf : Function.Injective f) {x : R} (hx : IsNilpotent (f x)) :
    IsNilElem x := by
  have h (k : ℕ) : f ((fun y => x * y)^[k] x) = (f x) ^ (k + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', map_mul, ih]
      exact (pow_succ' (f x) (k + 1)).symm
  obtain ⟨k, hk⟩ := hx
  exact ⟨k, hf (by rw [h, pow_succ, hk, zero_mul, map_zero])⟩

private theorem nilpotent_mem_jacobson_of_mul {A : Type*} [Ring A] {x : A}
    (h : ∀ y : A, IsNilpotent (y * x)) : x ∈ Ring.jacobson A := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff]
  intro y
  obtain ⟨u, hu⟩ := (h y).isUnit_one_add
  refine ⟨↑u⁻¹, ?_⟩
  rw [Ideal.mem_bot, mul_assoc]
  have hmul : (↑u⁻¹ : A) * (y * x) + ↑u⁻¹ = 1 := by
    conv_lhs => rhs; rw [← mul_one (↑u⁻¹ : A)]
    rw [← mul_add, add_comm, ← hu, Units.inv_mul]
  rw [hmul, sub_self]

private theorem trace_pairing {B : Type*} [Ring B] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [IsSemisimpleRing B] :
    ∀ x : B, (∀ y : B, LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (x * y)) = 0) → x = 0 := by
  let τ : B →ₗ[ℚ] ℚ := (LinearMap.trace ℚ B).comp (LinearMap.mul ℚ B)
  have cyc (a b : B) : τ (a * b) = τ (b * a) := by
    change LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (a * b)) =
      LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (b * a))
    rw [LinearMap.mulLeft_mul, LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm]
  let I : Ideal B :=
    { carrier := {x | ∀ y, τ (x * y) = 0}
      zero_mem' := by simp
      add_mem' := by
        intro x z hx hz y
        rw [add_mul, map_add, hx y, hz y, add_zero]
      smul_mem' := by
        intro a x hx y
        change τ (a * x * y) = 0
        rw [mul_assoc a x y, cyc a (x * y), mul_assoc]
        exact hx (y * a) }
  obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent I
  have hem : e ∈ I := hI ▸ Ideal.subset_span (Set.mem_singleton e)
  have he0 : τ e = 0 := by
    have h : τ (e * 1) = 0 := hem 1
    simpa only [mul_one] using h
  have hid : IsIdempotentElem (LinearMap.mulLeft ℚ e) := by
    change LinearMap.mulLeft ℚ e * LinearMap.mulLeft ℚ e = _
    rw [Module.End.mul_eq_comp, ← LinearMap.mulLeft_mul, he.eq]
  have hz : LinearMap.mulLeft ℚ e = 0 := LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero hid he0
  have hez : e = 0 := by simpa using LinearMap.congr_fun hz 1
  intro x hx
  have hm : x ∈ I := hx
  simpa [hI, hez] using hm

private theorem separability_tensor {B : Type*} [Ring B] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [IsSemisimpleRing B] :
    ∃ (n : ℕ) (u v : Fin n → B),
      (∑ i, u i * v i) = 1 ∧
        ∀ a : B, (∑ i, (a * u i) ⊗ₜ[ℚ] v i) = ∑ i, u i ⊗ₜ[ℚ] (v i * a) := by
  classical
  let τ : B →ₗ[ℚ] ℚ := (LinearMap.trace ℚ B).comp (LinearMap.mul ℚ B)
  have cyc (a b : B) : τ (a * b) = τ (b * a) := by
    change LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (a * b)) =
      LinearMap.trace ℚ B (LinearMap.mulLeft ℚ (b * a))
    rw [LinearMap.mulLeft_mul, LinearMap.mulLeft_mul, ← Module.End.mul_eq_comp,
      ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm]
  let F : LinearMap.BilinForm ℚ B := (LinearMap.mul ℚ B).compr₂ₛₗ τ
  have hF (x y : B) : F x y = τ (x * y) := rfl
  have nd : F.Nondegenerate :=
    LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft (fun x hx => trace_pairing x hx)
  let u := Module.finBasis ℚ B
  let v := F.dualBasis nd u
  have hu (x : B) (i : Fin (Module.finrank ℚ B)) : u.repr x i = τ (v i * x) := by
    rw [← hF]
    change u.repr x i = F ((u.dualBasis.map (F.toDual nd).symm) i) x
    rw [Basis.map_apply, ← LinearMap.BilinForm.toDual_def nd,
      LinearEquiv.apply_symm_apply, Basis.coe_dualBasis]
    rfl
  have hv (x : B) (i : Fin (Module.finrank ℚ B)) : v.repr x i = τ (x * u i) := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, hF]
  have hsum (x : B) : (∑ i, τ (x * u i * v i)) = τ x := by
    simp_rw [cyc (_ * _) (v _), ← hu]
    change (∑ i, u.repr ((LinearMap.mulLeft ℚ x) (u i)) i) = _
    simp [τ, LinearMap.trace_eq_matrix_trace ℚ u, Matrix.trace, LinearMap.toMatrix_apply]
  refine ⟨_, u, v, ?_, ?_⟩
  · apply sub_eq_zero.mp
    apply trace_pairing
    intro x
    change τ (((∑ i, u i * v i) - 1) * x) = 0
    rw [cyc, mul_sub, map_sub, mul_one, Finset.mul_sum, map_sum]
    simp_rw [← mul_assoc x]
    rw [hsum, sub_self]
  · intro a
    calc
      (∑ i, (a * u i) ⊗ₜ[ℚ] v i) =
          ∑ i, ∑ j, τ (v j * (a * u i)) • (u j ⊗ₜ[ℚ] v i) := by
        apply Finset.sum_congr rfl
        intro i _
        simpa only [hu, TensorProduct.sum_tmul, TensorProduct.smul_tmul'] using
          congrArg (fun x : B => x ⊗ₜ[ℚ] v i) (u.sum_repr (a * u i)).symm
      _ = ∑ i, u i ⊗ₜ[ℚ] (v i * a) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        simpa only [hv, mul_assoc, TensorProduct.tmul_sum, TensorProduct.tmul_smul] using
          congrArg (fun x : B => u j ⊗ₜ[ℚ] x) (v.sum_repr (v j * a))

private def defect {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    (f : B →ₗ[ℚ] A) : B →ₗ[ℚ] B →ₗ[ℚ] A :=
  (LinearMap.mul ℚ A).compl₁₂ f f - (LinearMap.mul ℚ B).compr₂ₛₗ f

private theorem defect_apply {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    (f : B →ₗ[ℚ] A) (x y : B) : defect f x y = f x * f y - f (x * y) := rfl

private theorem improve_lift {A B : Type*} [Ring A] [Ring B] [Algebra ℚ A] [Algebra ℚ B]
    (J : Ideal A) [J.IsTwoSided] (q : A →ₐ[ℚ] B) (hq : ∀ x ∈ J, q x = 0)
    (m : ℕ) (u v : Fin m → B) (huv : (∑ i, u i * v i) = 1)
    (hc : ∀ a : B, (∑ i, (a * u i) ⊗ₜ[ℚ] v i) = ∑ i, u i ⊗ₜ[ℚ] (v i * a))
    (k : ℕ) (hk : 0 < k) (f : B →ₗ[ℚ] A) (h1 : f 1 = 1)
    (hf : ∀ x, q (f x) = x) (hd : ∀ x y, defect f x y ∈ J ^ k) :
    ∃ g : B →ₗ[ℚ] A, g 1 = 1 ∧ (∀ x, q (g x) = x) ∧
      ∀ x y, defect g x y ∈ J ^ (k + 1) := by
  classical
  let c : B →ₗ[ℚ] A := ∑ i, (LinearMap.mulLeft ℚ (f (u i))).comp (defect f (v i))
  have c_eq (a : B) : c a = ∑ i, f (u i) * defect f (v i) a := by
    simp [c]
  have cm (a : B) : c a ∈ J ^ k := by
    rw [c_eq]
    exact Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hd (v i) a))
  let g := f - c
  have g_eq (a : B) : g a = f a - c a := rfl
  refine ⟨g, ?_, ?_, ?_⟩
  · simp [g_eq, c_eq, defect_apply, h1]
  · intro x
    have hm : c x ∈ J := J.pow_one ▸ (Ideal.pow_le_pow_right hk (cm x))
    rw [g_eq, map_sub, hf, hq _ hm, sub_zero]
  let K := J ^ (k + 1)
  let π := Ideal.Quotient.mkₐ ℚ K
  let F := π.toLinearMap.comp f
  let D := defect F
  let C (a : B) := π (c a)
  have Deq (a b : B) : D a b = F a * F b - F (a * b) := rfl
  have Dmap (a b : B) : D a b = π (defect f a b) := by
    simp [Deq, F, defect_apply]
  have Ceq (a : B) : C a = ∑ i, F (u i) * D (v i) a := by
    simp [C, c_eq, Dmap, F]
  have hkill {a b : A} (ha : a ∈ J ^ k) (hb : b ∈ J ^ k) : π a * π b = 0 := by
    rw [← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    apply Ideal.pow_le_pow_right (show k + 1 ≤ k + k by omega)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul ha hb
  have hDD (a b x y : B) : D a b * D x y = 0 := by
    rw [Dmap, Dmap]
    exact hkill (hd a b) (hd x y)
  have hCC (x y : B) : C x * C y = 0 := hkill (cm x) (cm y)
  have sumD (x y : B) :
      (∑ i, (F (u i) * F (v i)) * D x y) = D x y := by
    calc
      _ = ∑ i, F (u i * v i) * D x y := by
        apply Finset.sum_congr rfl
        intro i _
        have hh := hDD (u i) (v i) x y
        rwa [Deq, sub_mul, sub_eq_zero] at hh
      _ = _ := by
        rw [← Finset.sum_mul, ← map_sum F, huv]
        simp [F, h1]
  have central (x y : B) :
      (∑ i, F (x * u i) * D (v i) y) = ∑ i, F (u i) * D (v i * x) y := by
    let E := (LinearMap.mul ℚ (A ⧸ K)).compl₁₂ F (D.flip y)
    have h := congrArg (TensorProduct.lift E) (hc x)
    simpa [E] using h
  have sumC (x y : B) :
      (∑ i, F (u i) * D (v i * x) y) = F x * C y := by
    rw [← central, Ceq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh := hDD x (u i) (v i) y
    rw [Deq, sub_mul, sub_eq_zero, mul_assoc] at hh
    exact hh.symm
  have cocycle (x y : B) : C (x * y) = F x * C y + C x * F y - D x y := by
    rw [Ceq (x * y), ← sumC, Ceq x, Finset.sum_mul, ← sumD x y,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have identity (a b c d e p z : A ⧸ K) :
        a * (b * c - z) = a * (d * e - z) + a * (b * p - d) * e -
          (a * b) * (p * e - c) := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    simp only [Deq, mul_assoc (v i) x y]
    exact identity _ _ _ _ _ _ _
  intro x y
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  have hg (a : B) : π (g a) = F a - C a := by simp [g_eq, F, C]
  change π (defect g x y) = 0
  rw [defect_apply, map_sub, map_mul, hg, hg, hg, cocycle]
  have hxy := hCC x y
  rw [sub_mul, mul_sub, mul_sub, hxy, sub_zero]
  rw [Deq]
  abel

private theorem rational_section {A : Type*} [Ring A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] [Nontrivial A] :
    ∃ σ : (A ⧸ Ring.jacobson A) →ₐ[ℚ] A,
      ∀ b, Ideal.Quotient.mk (Ring.jacobson A) (σ b) = b := by
  classical
  let J := Ring.jacobson A
  let B := A ⧸ J
  let q : A →ₐ[ℚ] B := Ideal.Quotient.mkₐ ℚ J
  letI : IsArtinianRing A := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ A)
  have jq {x} : x ∈ J ↔ q x = 0 := Ideal.Quotient.eq_zero_iff_mem.symm
  have hJ : IsNilpotent J := by
    simpa [J, Ideal.jacobson_bot] using (IsArtinianRing.isNilpotent_jacobson_bot (R := A))
  have hJ1 : (1 : A) ∉ J := by
    intro h
    obtain ⟨n, hn⟩ := hJ
    simpa [hn] using Ideal.pow_mem_pow h n
  have hB : (1 : B) ≠ 0 := fun h => hJ1 (jq.mpr (by simpa using h))
  letI : IsArtinianRing B := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ B)
  letI : IsSemisimpleRing B :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)
  obtain ⟨m, u, v, huv, hc⟩ := separability_tensor (B := B)
  obtain ⟨f₀, hf₀⟩ := LinearMap.exists_rightInverse_of_surjective q.toLinearMap
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mk_surjective (I := J)))
  have hf₀' (a : B) : q (f₀ a) = a := LinearMap.congr_fun hf₀ a
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℚ hB
  let f := f₀ + ℓ.smulRight (1 - f₀ 1)
  have f_one : f 1 = 1 := by simp [f, hℓ]
  have f_sec (a : B) : q (f a) = a := by simp [f, hf₀']
  have lifts (n : ℕ) : ∃ g : B →ₗ[ℚ] A, g 1 = 1 ∧ (∀ a, q (g a) = a) ∧
      ∀ a b, defect g a b ∈ J ^ (n + 1) := by
    induction n with
    | zero =>
      refine ⟨f, f_one, f_sec, fun a b => ?_⟩
      rw [Nat.zero_add, J.pow_one, jq, defect_apply, map_sub, map_mul, f_sec, f_sec, f_sec, sub_self]
    | succ n ih =>
      obtain ⟨g, g1, gs, gd⟩ := ih
      exact improve_lift J q (fun _ => jq.mp) m u v huv hc (n + 1) (by omega) g g1 gs gd
  obtain ⟨n, hn⟩ := hJ
  obtain ⟨g, g1, gs, gd⟩ := lifts n
  have gmul (a b : B) : g (a * b) = g a * g b := by
    have hm := Ideal.pow_le_pow_right (Nat.le_succ n) (gd a b)
    rw [hn] at hm
    change defect g a b ∈ (⊥ : Ideal A) at hm
    rw [Ideal.mem_bot, defect_apply, sub_eq_zero] at hm
    exact hm.symm
  let σ : B →ₐ[ℚ] A :=
    { toFun := g
      map_zero' := g.map_zero
      map_one' := g1
      map_add' := g.map_add
      map_mul' := gmul
      commutes' := fun r => by simp [Algebra.algebraMap_eq_smul_one, g1] }
  exact ⟨σ, gs⟩

private theorem integral_tensor {B : Type*} [Ring B] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [IsSemisimpleRing B]
    (U V : Subring B) (hVU : V ≤ U)
    (hV : ∀ b : B, ∃ n : ℕ, 0 < n ∧ n • b ∈ V) :
    ∃ (m n : ℕ) (u v : Fin m → U), 0 < n ∧
      (∀ i, (v i : B) ∈ V) ∧ (∑ i, u i * v i) = n • (1 : U) ∧
      ∀ a : U, (∑ i, (a * u i) ⊗ₜ[ℤ] v i) = ∑ i, u i ⊗ₜ[ℤ] (v i * a) := by
  classical
  obtain ⟨m, a, b, hab, hc⟩ := separability_tensor (B := B)
  choose da ha hva using fun i => hV (a i)
  choose db hb hvb using fun i => hV (b i)
  let d := ∏ i, da i * db i
  have hd : 0 < d := Finset.prod_pos fun i _ => Nat.mul_pos (ha i) (hb i)
  have mulV {c : B} {k : ℕ} (hk : k ∣ d) (hm : k • c ∈ V) : d • c ∈ V := by
    obtain ⟨l, hl⟩ := hk
    rw [hl, mul_comm, mul_smul]
    exact V.nsmul_mem hm l
  have ha' (i : Fin m) : d • a i ∈ V :=
    mulV ((dvd_mul_right (da i) (db i)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (hva i)
  have hb' (i : Fin m) : d • b i ∈ V :=
    mulV ((dvd_mul_left (db i) (da i)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))) (hvb i)
  let u : Fin m → U := fun i => ⟨d • a i, hVU (ha' i)⟩
  let v : Fin m → U := fun i => ⟨d • b i, hVU (hb' i)⟩
  let j : U →ₗ[ℤ] B := U.subtype.toAddMonoidHom.toIntLinearMap
  letI : Module.IsTorsionFree ℤ B :=
    Module.IsTorsionFree.of_smul_eq_zero fun z x h => by
      rw [← Int.cast_smul_eq_zsmul ℚ] at h
      rcases smul_eq_zero.mp h with hz | hx
      · exact Or.inl (by exact_mod_cast hz)
      · exact Or.inr hx
  letI : Module.IsTorsionFree ℤ U := Module.IsTorsionFree.of_smul_eq_zero fun z x hx => by
    have h : z • (x : B) = 0 := congrArg Subtype.val hx
    rcases smul_eq_zero.mp h with hz | hx'
    · exact Or.inl hz
    · exact Or.inr (Subtype.ext hx')
  let F := TensorProduct.map j j
  have hF : Function.Injective F :=
    TensorProduct.map_injective_of_flat_flat j j Subtype.val_injective Subtype.val_injective
  let E := TensorProduct.equivOfCompatibleSMul ℤ ℚ ℤ B B
  refine ⟨m, d * d, u, v, Nat.mul_pos hd hd, hb', ?_, ?_⟩
  · apply Subtype.val_injective
    change U.subtype (∑ i, u i * v i) = U.subtype ((d * d) • (1 : U))
    simp only [map_sum, map_mul, map_nsmul, map_one]
    change (∑ i, (d • a i) * (d • b i)) = _
    simp_rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← Finset.smul_sum, hab]
  · intro x
    apply hF
    apply E.symm.injective
    change E.symm (F _) = E.symm (F _)
    simp only [map_sum, F, TensorProduct.map_tmul]
    change (∑ i, ((x : B) * (d • a i)) ⊗ₜ[ℚ] (d • b i)) =
      ∑ i, (d • a i) ⊗ₜ[ℚ] ((d • b i) * (x : B))
    simp_rw [mul_smul_comm, smul_mul_assoc, ← Nat.cast_smul_eq_nsmul ℚ,
      TensorProduct.smul_tmul_smul, ← Finset.smul_sum, hc]

private theorem equal_lifts_scaled {U D : Type*} [Ring U] [Ring D]
    (f g : U →+* D) (m n : ℕ) (u v : Fin m → U)
    (hv : ∀ i, f (v i) = g (v i)) (hs : (∑ i, u i * v i) = n • (1 : U))
    (hc : ∀ a : U, (∑ i, (a * u i) ⊗ₜ[ℤ] v i) = ∑ i, u i ⊗ₜ[ℤ] (v i * a))
    (hzero : ∀ x y : U, (f x - g x) * (f y - g y) = 0) :
    ∀ x : U, f (n • x) = g (n • x) := by
  let δ := f.toAddMonoidHom.toIntLinearMap - g.toAddMonoidHom.toIntLinearMap
  have d_eq (a : U) : δ a = f a - g a := rfl
  have hδ (a b : U) : δ (a * b) = g a * δ b + δ a * g b := by
    simp only [d_eq, map_mul]
    have h := hzero a b
    calc
      f a * f b - g a * g b = g a * (f b - g b) + (f a - g a) * g b +
          (f a - g a) * (f b - g b) := by noncomm_ring
      _ = _ := by rw [h, add_zero]
  let F := (LinearMap.mul ℤ D).compl₁₂ g.toAddMonoidHom.toIntLinearMap δ
  intro x
  have hh := congrArg (TensorProduct.lift F) (hc x)
  have h : (∑ i, g (x * u i) * δ (v i)) = ∑ i, g (u i) * δ (v i * x) := by
    simpa [F] using hh
  have hz (i : Fin m) : δ (v i) = 0 := by rw [d_eq, hv, sub_self]
  simp only [hδ (v _) x, hz, zero_mul, mul_zero, add_zero, Finset.sum_const_zero,
    ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, hs, map_nsmul, map_one,
    smul_mul_assoc, one_mul] at h
  rw [map_nsmul, map_nsmul, ← sub_eq_zero, ← smul_sub]
  exact h.symm

set_option maxHeartbeats 1000000 in
private theorem bounded_layer {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]
    [FiniteDimensional ℚ B] [IsSemisimpleRing B]
    (J : Ideal A) [J.IsTwoSided] (q : A →ₐ[ℚ] B) (σ : B →ₐ[ℚ] A)
    (hsec : ∀ b, q (σ b) = b) (hker : ∀ a, q a = 0 ↔ a ∈ J)
    (T : Subring A) (hT : ∀ a : A, ∃ d : ℕ, 0 < d ∧ d • a ∈ T)
    (k : ℕ) (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ T, a - σ (q a) ∈ J ^ k →
      ∃ t ∈ T, n • σ (q a) - t ∈ J ^ (k + 1) := by
  let K := J ^ k
  let L := J ^ (k + 1)
  have hKL {x y : A} (hx : x ∈ K) (hy : y ∈ K) : x * y ∈ L := by
    apply Ideal.pow_le_pow_right (show k+1 ≤ k+k by omega)
    rw [Ideal.IsTwoSided.pow_add]
    exact Ideal.mul_mem_mul hx hy
  let π := Ideal.Quotient.mk K
  let P := (σ.comp q).toRingHom
  let Tk := T ⊓ RingHom.eqLocus π (π.comp P)
  have hTk (a : A) : a ∈ Tk ↔ a ∈ T ∧ a - σ (q a) ∈ K := by
    change a ∈ T ∧ π a = π (σ (q a)) ↔ _
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  let W := (Tk.map π).comap π
  have hW (a : A) : a ∈ W ↔ ∃ t ∈ Tk, a - t ∈ K := by
    change (∃ t ∈ Tk, π t = π a) ↔ _
    constructor <;> rintro ⟨t, ht, h⟩
    · exact ⟨t, ht, (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp h.symm⟩
    · exact ⟨t, ht, ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr h).symm⟩
  have hTW : Tk ≤ W := fun a ha => (hW a).mpr ⟨a, ha, by simp⟩
  have wk (a : W) : ∃ t ∈ Tk, (a : A) - t ∈ K := (hW a).mp a.property
  let I : Ideal W :=
    { carrier := {x | ∃ t ∈ Tk, t ∈ K ∧ (x : A) - t ∈ L}
      zero_mem' := ⟨0, Tk.zero_mem, K.zero_mem, by simp⟩
      add_mem' := by
        rintro x y ⟨s, hs, hsk, hx⟩ ⟨t, ht, htk, hy⟩
        refine ⟨s+t, Tk.add_mem hs ht, K.add_mem hsk htk, ?_⟩
        change (x : A) + y - (s+t) ∈ L
        convert L.add_mem hx hy using 1 <;> abel
      smul_mem' := by
        rintro a x ⟨t, ht, htk, hx⟩
        obtain ⟨s, hs, ha⟩ := wk a
        refine ⟨s*t, Tk.mul_mem hs ht, K.mul_mem_left s htk, ?_⟩
        change (a : A) * x - s*t ∈ L
        have h := L.add_mem (L.mul_mem_left (a : A) hx) (hKL ha htk)
        convert h using 1 <;> noncomm_ring }
  have hI (a : W) : a ∈ I ↔ ∃ t ∈ Tk, t ∈ K ∧ (a : A) - t ∈ L := Iff.rfl
  letI : I.IsTwoSided := ⟨by
    intro x a hx
    obtain ⟨t, ht, htk, hx⟩ := (hI x).mp hx
    obtain ⟨s, hs, ha⟩ := wk a
    apply (hI (x*a)).mpr
    refine ⟨t*s, Tk.mul_mem ht hs, Ideal.mul_mem_right _ _ htk, ?_⟩
    change (x : A) * a - t*s ∈ L
    have h := L.add_mem (Ideal.mul_mem_right (a : A) L hx) (hKL htk ha)
    convert h using 1 <;> noncomm_ring⟩
  let qt := q.toRingHom.comp Tk.subtype
  let U := qt.range
  let qt' := qt.rangeRestrict
  let V := T.comap σ.toRingHom
  have hsv {b : B} (hb : b ∈ V) : σ b ∈ Tk :=
    (hTk (σ b)).mpr ⟨hb, by rw [hsec, sub_self]; exact K.zero_mem⟩
  have hVU : V ≤ U := fun b hb => ⟨⟨σ b, hsv hb⟩, hsec b⟩
  have hV (b : B) : ∃ d : ℕ, 0 < d ∧ d • b ∈ V := by
    obtain ⟨d, hd, hm⟩ := hT (σ b)
    exact ⟨d, hd, by change σ (d • b) ∈ T; rwa [map_nsmul]⟩
  let p := Ideal.Quotient.mk I
  let F := p.comp (Subring.inclusion hTW)
  have hker' : RingHom.ker qt' ≤ RingHom.ker F := by
    intro a ha
    have ha' : q (a : A) = 0 := congrArg Subtype.val (RingHom.mem_ker.mp ha)
    have h0 : (a : A) ∈ K := by simpa [ha'] using ((hTk a).mp a.property).2
    apply RingHom.mem_ker.mpr
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact ⟨a, a.property, h0, by change (a : A) - a ∈ L; simp⟩
  let f : U →+* W ⧸ I := qt'.liftOfSurjective qt.rangeRestrict_surjective ⟨F, hker'⟩
  have hf (a : Tk) : f (qt' a) = p ⟨a, hTW a.property⟩ :=
    qt'.liftOfSurjective_comp_apply qt.rangeRestrict_surjective ⟨F, hker'⟩ a
  have hσW (b : U) : σ (b : B) ∈ W := by
    obtain ⟨a, ha⟩ := b.property
    apply (hW _).mpr
    refine ⟨a, a.property, ?_⟩
    rw [← ha, ← neg_sub]
    exact K.neg_mem ((hTk a).mp a.property).2
  let G := (σ.toRingHom.comp U.subtype).codRestrict W hσW
  let g := p.comp G
  obtain ⟨m, n, u, v, hn, hv, hsum, hc⟩ := integral_tensor U V hVU hV
  have hagree (i : Fin m) : f (v i) = g (v i) := by
    let a : Tk := ⟨σ (v i : B), hsv (hv i)⟩
    have he : qt' a = v i := Subtype.ext (hsec _)
    rw [← he, hf]
    apply congrArg p
    exact Subtype.ext ((congrArg (fun b : U => σ (b : B)) he).symm)
  have hz (x y : U) : (f x - g x) * (f y - g y) = 0 := by
    obtain ⟨a, rfl⟩ := qt.rangeRestrict_surjective x
    obtain ⟨b, rfl⟩ := qt.rangeRestrict_surjective y
    rw [hf, hf]
    change (p ⟨a, hTW a.property⟩ - p (G (qt' a))) *
      (p ⟨b, hTW b.property⟩ - p (G (qt' b))) = 0
    rw [← map_sub, ← map_sub, ← map_mul]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    refine ⟨0, Tk.zero_mem, K.zero_mem, ?_⟩
    change ((a : A) - σ (q a)) * ((b : A) - σ (q b)) - 0 ∈ L
    rw [sub_zero]
    exact hKL ((hTk a).mp a.property).2 ((hTk b).mp b.property).2
  have he := equal_lifts_scaled f g m n u v hagree hsum hc hz
  refine ⟨n, hn, fun a ha hd => ?_⟩
  let a' : Tk := ⟨a, (hTk a).mpr ⟨ha, hd⟩⟩
  have hh := (he (qt' a')).symm
  rw [← map_nsmul qt', hf] at hh
  change p (G (qt' (n • a'))) = p ⟨(n • a' : Tk), hTW (n • a' : Tk).property⟩ at hh
  obtain ⟨t, ht, _, ht'⟩ := (hI _).mp ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hh)
  change (σ (q (n • a)) - n • a) - t ∈ L at ht'
  rw [map_nsmul, map_nsmul, ← sub_add_eq_sub_sub] at ht'
  exact ⟨n • a + t, T.add_mem (T.nsmul_mem ha n) ((hTk t).mp ht).1, ht'⟩

private theorem rational_complement {A : Type*} [Ring A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] [Nontrivial A] (T : Subring A)
    (hT : ∀ x : A, ∃ n : ℕ, 0 < n ∧ n • x ∈ T) :
    ∃ σ : (A ⧸ Ring.jacobson A) →ₐ[ℚ] A,
      (∀ b, Ideal.Quotient.mk (Ring.jacobson A) (σ b) = b) ∧
      ∃ n : ℕ, 0 < n ∧ ∀ x ∈ T, n • σ (Ideal.Quotient.mk (Ring.jacobson A) x) ∈ T := by
  classical
  let J := Ring.jacobson A
  let B := A ⧸ J
  let q : A →ₐ[ℚ] B := Ideal.Quotient.mkₐ ℚ J
  obtain ⟨σ, hσ⟩ := rational_section (A := A)
  have hs (b : B) : q (σ b) = b := hσ b
  have hker (a : A) : q a = 0 ↔ a ∈ J := Ideal.Quotient.eq_zero_iff_mem
  letI : IsArtinianRing A := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ A)
  letI : IsArtinianRing B := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ B)
  letI : IsSemisimpleRing B :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)
  have hJ : IsNilpotent J := by
    simpa [J, Ideal.jacobson_bot] using (IsArtinianRing.isNilpotent_jacobson_bot (R := A))
  have close (k : ℕ) : ∃ n : ℕ, 0 < n ∧ ∀ x ∈ T, ∃ t ∈ T,
      n • σ (q x) - t ∈ J ^ (k + 1) := by
    induction k with
    | zero =>
      refine ⟨1, Nat.one_pos, fun x hx => ⟨x, hx, ?_⟩⟩
      rw [Nat.zero_add, J.pow_one, ← hker, one_smul, map_sub, hs, sub_self]
    | succ k ih =>
      obtain ⟨n, hn, hclose⟩ := ih
      obtain ⟨m, hm, hstep⟩ := bounded_layer J q σ hs hker T hT (k + 1) (by omega)
      refine ⟨m * n, Nat.mul_pos hm hn, fun x hx => ?_⟩
      obtain ⟨t, ht, htt⟩ := hclose x hx
      have hle : J ^ (k + 1) ≤ J :=
        (Ideal.pow_le_pow_right (by omega : 1 ≤ k + 1)).trans (le_of_eq J.pow_one)
      have htJ : n • σ (q x) - t ∈ J := hle htt
      have hqt : q t = n • q x := by
        have hh := (hker _).mpr htJ
        rw [map_sub, map_nsmul, hs, sub_eq_zero] at hh
        exact hh.symm
      have htk : t - σ (q t) ∈ J ^ (k + 1) := by
        rw [hqt, map_nsmul, ← neg_sub]
        exact (J ^ (k + 1)).neg_mem htt
      obtain ⟨s, hst, hh⟩ := hstep t ht htk
      rw [hqt, map_nsmul, ← mul_smul] at hh
      exact ⟨s, hst, hh⟩
  obtain ⟨k, hk⟩ := hJ
  obtain ⟨n, hn, hc⟩ := close k
  refine ⟨σ, hσ, n, hn, fun x hx => ?_⟩
  obtain ⟨t, ht, he⟩ := hc x hx
  have hh := Ideal.pow_le_pow_right (Nat.le_succ k) he
  rw [hk] at hh
  change n • σ (q x) - t ∈ (⊥ : Ideal A) at hh
  rw [Ideal.mem_bot, sub_eq_zero] at hh
  exact hh ▸ ht

end OMA.Mo224081

open OMA.Mo224081

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem A224081Full.solution : type_of% @OMA.S_mo_224081.main := by
  intro R _ ht hr
  classical
  let U := Unitization ℤ R
  letI : Ring U := inferInstanceAs (Ring (Unitization ℤ R))
  letI : Algebra ℤ U := inferInstanceAs (Algebra ℤ (Unitization ℤ R))
  let A := ℚ ⊗[ℤ] U
  letI : Ring A := inferInstanceAs (Ring (ℚ ⊗[ℤ] U))
  letI : Algebra ℚ A := inferInstanceAs (Algebra ℚ (ℚ ⊗[ℤ] U))
  letI : Algebra ℤ A := inferInstanceAs (Algebra ℤ (ℚ ⊗[ℤ] U))
  let j : U →ₐ[ℤ] A := Algebra.TensorProduct.includeRight
  let i : R →ₙ+* U := ↑(Unitization.inrNonUnitalAlgHom ℤ R)
  let f : R →ₙ+* A := j.toRingHom.toNonUnitalRingHom.comp i
  letI : Module.IsTorsionFree ℤ U := Module.IsTorsionFree.of_smul_eq_zero fun z x hz => by
    by_cases h : z = 0
    · exact Or.inl h
    right
    apply Unitization.ext
    · exact (smul_eq_zero.mp (show z • x.fst = 0 from
        congrArg (fun a : U => a.fst) hz)).resolve_left h
    · exact (ht z x.snd (congrArg (fun a : U => a.snd) hz)).resolve_left h
  have hj : Function.Injective j :=
    Algebra.TensorProduct.includeRight_injective (IsFractionRing.injective ℤ ℚ)
  have hf : Function.Injective f := hj.comp Unitization.inr_injective
  let g : U →ₗ[ℤ] ℤ := (Unitization.fstHom ℤ R).toLinearMap
  have hrange : Function.Surjective g := fun k => ⟨⟨k, 0⟩, rfl⟩
  let e : g.ker ≃ₗ[ℤ] R :=
    { toFun := fun x => x.1.snd
      invFun := fun x => ⟨i x, rfl⟩
      left_inv := fun x => Subtype.ext (Unitization.ext x.2.symm rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hU : Module.rank ℤ U < Cardinal.aleph0 := by
    have ee := g.lift_rank_eq_of_surjective hrange
    simp only [e.rank_eq, Module.rank_self, Cardinal.lift_one, Cardinal.lift_id'] at ee
    rw [ee]
    exact Cardinal.add_lt_aleph0 (a := 1) (by simp) hr
  have bc : IsBaseChange ℚ j.toLinearMap := TensorProduct.isBaseChange ℤ U ℚ
  letI : FiniteDimensional ℚ A := Module.rank_lt_aleph0_iff.mp (bc.rank_eq.symm ▸ hU)
  letI : IsArtinianRing A := isArtinian_of_tower ℚ (inferInstance : IsArtinian ℚ A)
  let T := j.toRingHom.range
  letI : IsLocalizedModule ℤ⁰ j.toLinearMap :=
    (isLocalizedModule_iff_isBaseChange ℤ⁰ ℚ _).mpr bc
  have hT (a : A) : ∃ n : ℕ, 0 < n ∧ n • a ∈ T := by
    obtain ⟨⟨b, d⟩, hd⟩ := IsLocalizedModule.surj ℤ⁰ j.toLinearMap a
    have hd' : (d : ℤ) • a ∈ T := ⟨b, hd.symm⟩
    have hn : (d : ℤ) ≠ 0 := nonZeroDivisors.ne_zero d.property
    refine ⟨(d : ℤ).natAbs, by omega, ?_⟩
    by_cases h : 0 ≤ (d : ℤ)
    · have eq : ((d : ℤ).natAbs : ℤ) = d := by omega
      rw [← natCast_zsmul, eq]
      exact hd'
    · have eq : ((d : ℤ).natAbs : ℤ) = -(d : ℤ) := by omega
      rw [← natCast_zsmul, eq, neg_smul]
      exact T.neg_mem hd'
  let ε : A →ₐ[ℚ] ℚ :=
    Algebra.TensorProduct.lift (AlgHom.id ℚ ℚ)
      ((Algebra.ofId ℤ ℚ).comp (Unitization.fstHom ℤ R)) (fun _ _ => mul_comm _ _)
  letI : Nontrivial A := ⟨⟨0, 1, fun h =>
    zero_ne_one (ε.map_zero.symm.trans ((congrArg (fun b : A => ε b) h).trans ε.map_one))⟩⟩
  have he (x : U) : ε (j x) = (x.fst : ℚ) := by
    change (1 : ℚ) * (x.fst : ℚ) = _
    exact one_mul _
  let J := Ring.jacobson A
  have hJ : IsNilpotent J := by
    simpa [J, Ideal.jacobson_bot] using (IsArtinianRing.isNilpotent_jacobson_bot (R := A))
  have hnJ {x : A} (hx : x ∈ J) : IsNilpotent x := by
    obtain ⟨k, hk⟩ := hJ
    have hm := Ideal.pow_mem_pow hx k
    exact ⟨k, by simpa [hk] using hm⟩
  have hεJ {x : A} (hx : x ∈ J) : ε x = 0 :=
    isNilpotent_iff_eq_zero.mp ((hnJ hx).map ε)
  have hR (x : A) (hx : x ∈ T) (hε : ε x = 0) : ∃ r : R, f r = x := by
    obtain ⟨a, rfl⟩ := hx
    have ha : a.fst = 0 := by exact_mod_cast (he a).symm.trans hε
    exact ⟨a.snd, congrArg j (Unitization.ext ha.symm rfl)⟩
  have hnil (r : R) : r ∈ nilRadical R ↔ f r ∈ J := by
    constructor
    · intro ⟨I, hrI, hI⟩
      apply nilpotent_mem_jacobson_of_mul
      intro a
      obtain ⟨n, hn, b, hb⟩ := hT a
      have hb' : n • (a * f r) = f (b.fst • r + b.snd * r) := by
        rw [← smul_mul_assoc, ← hb]
        change j b * j (i r) = j (i _)
        rw [← map_mul]
        congr 1
        apply Unitization.ext
        · change b.fst * (0 : ℤ) = 0
          exact mul_zero _
        · change b.fst • r + (0 : ℤ) • b.snd + b.snd * r = b.fst • r + b.snd * r
          rw [zero_smul, add_zero]
      have hm : b.fst • r + b.snd * r ∈ I :=
        I.add_mem (I.zsmul_mem _ hrI) (I.mul_mem_left _ _ hrI)
      have hnil := nilElem_map f (hI _ hm)
      rw [← hb'] at hnil
      have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
      have hh := hnil.smul ((n : ℚ)⁻¹)
      rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, inv_mul_cancel₀ hnq, one_smul] at hh
    · intro h
      refine ⟨J.toTwoSided.comap f, (TwoSidedIdeal.mem_comap f).mpr h, ?_⟩
      intro x hx
      exact nilElem_of_map f hf (hnJ ((TwoSidedIdeal.mem_comap f).mp hx))
  obtain ⟨σ, hσ, n, hn, hσT⟩ := rational_complement T hT
  let q := Ideal.Quotient.mk J
  let S : NonUnitalSubring R := σ.toRingHom.range.toNonUnitalSubring.comap f
  refine ⟨S, ?_, n, hn, ?_⟩
  · intro x hx hz
    obtain ⟨b, hb⟩ : ∃ b, σ b = f x := hx
    have hq : q (f x) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((hnil x).mp hz)
    have hb0 : b = 0 := (hσ b).symm.trans ((congrArg q hb).trans hq)
    apply hf
    rw [← hb, hb0, map_zero, map_zero]
  · intro r
    let a := n • σ (q (f r))
    have ha : a ∈ T := hσT _ ⟨i r, rfl⟩
    have hd : f r - σ (q (f r)) ∈ J := by
      apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
      exact (hσ _).symm
    have he0 : ε (f r) = 0 := by
      change ε (j (i r)) = 0
      rw [he]
      rfl
    have hea : ε a = 0 := by
      have hd' := hεJ hd
      rw [map_sub ε, he0, zero_sub, neg_eq_zero] at hd'
      change ε (n • σ (q (f r))) = 0
      rw [map_nsmul ε, hd', smul_zero]
    obtain ⟨s, hs⟩ := hR a ha hea
    have hsS : s ∈ S := by
      change ∃ b, σ b = f s
      exact ⟨n • q (f r), by rw [map_nsmul, hs]⟩
    refine ⟨s, hsS, n • r - s, (hnil _).mpr ?_, by abel⟩
    rw [map_sub f, map_nsmul f, hs]
    change n • f r - n • σ (q (f r)) ∈ J
    rw [← smul_sub]
    exact J.nsmul_mem hd n

theorem OMA.solution : OMA.R_mo_224081_R1.H2 := by
  intro R _ _ ht hr
  exact A224081Full.solution R ht hr
