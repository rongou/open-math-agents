import OMAStatements.S_mo_462041
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/- Crux (lineConnected).
   For every commutative Noetherian ring R, every q : Spec R ⟶ complexSpec,
   every irreducible scheme A, every integral morphism
   v : A ⟶ pullback (projectiveSpaceToComplexSpec 1) q, every s : Spec R ⟶ A
   with s ≫ v ≫ pullback.snd _ _ = 𝟙 (Spec R), and every t : Spec R with
   IsClosed ({t} : Set (Spec R)), the subspace
   (v ≫ pullback.snd _ _) ⁻¹' ({t} : Set (Spec R)) is preconnected.

   A clopen partition gives an idempotent on the closed fiber. On the two
   affine charts, iteration of u ↦ u²(3 - 2u) improves the agreement of its
   lifts on the overlap. Artin–Rees on a finite module of Laurent terms
   then gives lifts agreeing exactly. The section and irreducibility force
   the resulting global function to have constant vanishing locus on the fiber.

   For the original morphism, take the closure of its graph. Around each
   closed fiber, choose a pencil whose restriction to the line is nonconstant.
   The relative normalization of the graph of this pencil is integral over
   the relative projective line. After base change along a smooth affine open
   we get a section and can apply the crux. The quasi-finite locus transfers
   this connectedness back to the fiber of the compactification. -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits OMA.S_mo_462041
  HomogeneousLocalization TopologicalSpace Opposite Polynomial


section

variable {R P Q : Type*} [CommRing R]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (I : Ideal R) (δ : P →ₗ[R] Q)

private theorem correctAdicDifference {p : P} (h : δ p ∈ I • LinearMap.range δ) :
    ∃ z : P, δ z = 0 ∧ p - z ∈ I • (⊤ : Submodule R P) := by
  rw [← Submodule.map_top (f := δ), ← Submodule.map_smul''] at h
  obtain ⟨q, hq, eq⟩ := Submodule.mem_map.mp h
  refine ⟨p - q, ?_, ?_⟩
  · rw [map_sub, eq, sub_self]
  · simpa using hq

private theorem correctionBoundOfFiniteComplement [IsNoetherianRing R]
    (F : Submodule R Q) [Module.Finite R F]  :
    ∃ k : ℕ, ∀ p : P, δ p ∈ I ^ (k + 1) • (LinearMap.range δ ⊔ F) →
      ∃ z : P, δ z = 0 ∧ p - z ∈ I • (⊤ : Submodule R P) := by
  obtain ⟨k, hk⟩ := I.exists_pow_inf_eq_pow_smul ((LinearMap.range δ).comap F.subtype)
  refine ⟨k, fun p hp ↦ correctAdicDifference I δ ?_⟩
  rw [Submodule.smul_sup] at hp
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hp
  have ha' : a ∈ I • LinearMap.range δ := by
    apply Submodule.smul_mono_left _ ha
    simpa using (Ideal.pow_le_pow_right (I := I) (show 1 ≤ k + 1 by omega))
  have haR : a ∈ LinearMap.range δ := Submodule.smul_le_right ha
  have hbR : b ∈ LinearMap.range δ := by
    rw [eq_sub_of_add_eq' hab]
    exact Submodule.sub_mem _ (LinearMap.mem_range_self δ p) haR
  rw [← Submodule.range_subtype F, ← Submodule.map_top, ← Submodule.map_smul''] at hb
  obtain ⟨b', hb', rfl⟩ := Submodule.mem_map.mp hb
  have h : b' ∈ I ^ (k + 1) • (⊤ : Submodule R F) ⊓ (LinearMap.range δ).comap F.subtype :=
    ⟨hb', hbR⟩
  rw [hk _ (Nat.le_succ k), show k + 1 - k = 1 by omega, pow_one] at h
  have hmem := Submodule.mem_map_of_mem (f := F.subtype) h
  rw [Submodule.map_smul''] at hmem
  rw [← hab]
  refine Submodule.add_mem _ ha' (SetLike.le_def.mp (smul_mono_right _ ?_) hmem)
  rintro _ ⟨c, hc, rfl⟩
  exact hc.2

end
private theorem finiteComplementOfSpanningShifts {R Q J : Type*}
    [CommRing R] [CommRing Q] [Algebra R Q] [Finite J]
    (D : Submodule R Q) (t : Qˣ) (a : J → Q) (k : J → ℕ)
    (hl : ∀ (j : J) (n : ℕ), (t : Q) ^ n * a j ∈ D)
    (hr : ∀ (j : J) (n : ℕ), k j ≤ n → ((t⁻¹ : Qˣ) : Q) ^ n * a j ∈ D)
    (C : Submodule R Q) (hspan : C ≤ Submodule.span R
      (Set.range (fun jn : J × ℕ ↦ (t : Q) ^ jn.2 * a jn.1) ∪
       Set.range (fun jn : J × ℕ ↦ ((t⁻¹ : Qˣ) : Q) ^ jn.2 * a jn.1))) :
    ∃ F : Submodule R Q, F.FG ∧ C ≤ D ⊔ F := by
  classical
  let b (j : J) (n : Fin (k j)) := ((t⁻¹ : Qˣ) : Q) ^ (n : ℕ) * a j
  let G : Set Q := Set.range (fun jn : Σ j : J, Fin (k j) ↦ b jn.1 jn.2)
  refine ⟨Submodule.span R G, Submodule.fg_span (Set.finite_range _), ?_⟩
  refine hspan.trans ?_
  rw [Submodule.span_le]
  rintro x (⟨⟨j, n⟩, rfl⟩ | ⟨⟨j, n⟩, rfl⟩)
  · exact SetLike.le_def.mp le_sup_left (hl j n)
  · by_cases hn : k j ≤ n
    · exact SetLike.le_def.mp le_sup_left (hr j n hn)
    · apply SetLike.le_def.mp le_sup_right
      exact Submodule.subset_span ⟨⟨j, ⟨n, Nat.lt_of_not_ge hn⟩⟩, rfl⟩

private theorem finiteComplementOfPolynomialCharts {R L M Q J : Type*}
    [CommRing R] [CommRing L] [CommRing M] [CommRing Q]
    [Algebra R L] [Algebra R M] [Algebra R Q] [Fintype J]
    (r : L →ₐ[R] Q) (s : M →ₐ[R] Q) (t : Qˣ)
    (x : L) (y : M) (hx : r x = (t : Q)) (hy : s y = ((t⁻¹ : Qˣ) : Q))
    (a : J → L)
    (C : Submodule R Q) (B : Set L) (hgen : ∀ b ∈ B, ∃ P : J → R[X],
      b = ∑ j, (P j).eval₂ (algebraMap R L) x * a j)
    (hloc : ∀ q ∈ C, ∃ (n : ℕ) (b : L), b ∈ B ∧ q * (t : Q) ^ n = r b)
    (hneg : ∀ j : J, ∃ (n : ℕ) (b : M), r (a j) * ((t⁻¹ : Qˣ) : Q) ^ n = s b) :
    ∃ F : Submodule R Q,
      F.FG ∧ C ≤ (LinearMap.range r.toLinearMap ⊔ LinearMap.range s.toLinearMap) ⊔ F := by
  classical
  choose k b hb using hneg
  let D := LinearMap.range r.toLinearMap ⊔ LinearMap.range s.toLinearMap
  let S := Submodule.span R
    (Set.range (fun jn : J × ℕ ↦ (t : Q) ^ jn.2 * r (a jn.1)) ∪
      Set.range (fun jn : J × ℕ ↦ ((t⁻¹ : Qˣ) : Q) ^ jn.2 * r (a jn.1)))
  refine finiteComplementOfSpanningShifts D t (r ∘ a) k ?_ ?_ C ?_
  · intro j n
    apply SetLike.le_def.mp le_sup_left
    refine ⟨x ^ n * a j, ?_⟩
    change r _ = _
    rw [map_mul, map_pow, hx]
    rfl
  · intro j n hj
    apply SetLike.le_def.mp le_sup_right
    refine ⟨y ^ (n - k j) * b j, ?_⟩
    change s _ = _
    rw [map_mul, map_pow, hy, ← hb]
    change ((t⁻¹ : Qˣ) : Q) ^ (n - k j) * (r (a j) * ((t⁻¹ : Qˣ) : Q) ^ k j) =
      ((t⁻¹ : Qˣ) : Q) ^ n * r (a j)
    calc
      _ = ((t⁻¹ : Qˣ) : Q) ^ (n - k j + k j) * r (a j) := by rw [pow_add]; ring
      _ = _ := by rw [Nat.sub_add_cancel hj]
  · change C ≤ S
    intro q hqC
    obtain ⟨n, d, hdB, hd⟩ := hloc q hqC
    obtain ⟨P, hP⟩ := hgen d hdB
    have hq : q = ((t⁻¹ : Qˣ) : Q) ^ n * r d := by
      rw [← hd, mul_comm q, ← mul_assoc, ← mul_pow]
      simp
    rw [hq, hP, map_sum, Finset.mul_sum]
    apply Submodule.sum_mem
    intro j _
    rw [map_mul]
    change ((t⁻¹ : Qˣ) : Q) ^ n *
      (r.toRingHom ((P j).eval₂ (algebraMap R L) x) * r (a j)) ∈ S
    rw [Polynomial.hom_eval₂]
    have hr₀ : r.toRingHom.comp (algebraMap R L) = algebraMap R Q :=
      RingHom.ext r.commutes
    have hr₁ : r.toRingHom x = (t : Q) := hx
    rw [hr₀, hr₁,
      Polynomial.eval₂_eq_sum, Polynomial.sum, Finset.sum_mul, Finset.mul_sum]
    apply Submodule.sum_mem
    intro m _
    have shift : ((t⁻¹ : Qˣ) : Q) ^ n * (t : Q) ^ m * r (a j) ∈ S := by
      rcases le_total n m with h | h
      · rw [show m = n + (m - n) by omega, pow_add, ← mul_assoc, ← mul_pow]
        simp only [Units.inv_mul, one_pow, one_mul]
        exact Submodule.subset_span (Or.inl ⟨(j, m - n), rfl⟩)
      · rw [show n = n - m + m by omega, pow_add,
          mul_assoc (((t⁻¹ : Qˣ) : Q) ^ (n - m)), ← mul_pow]
        simp only [Units.inv_mul, one_pow, mul_one]
        exact Submodule.subset_span (Or.inr ⟨(j, n - m), rfl⟩)
    convert Submodule.smul_mem S ((P j).coeff m) shift using 1
    rw [Algebra.smul_def]
    ring



section
variable {R L Q : Type*} [CommRing R] [CommRing L] [CommRing Q]
    [Algebra R L] [Algebra R Q] (r : L →ₐ[R] Q) (x : L)

private noncomputable def fractionsOf (S : Finset L) : Subalgebra R Q :=
  letI : Algebra R[X] L := (Polynomial.aeval x).toRingHom.toAlgebra
  let B := Algebra.adjoin R[X] (S : Set L)
  have hx : x ∈ B := by
    have h := B.algebraMap_mem Polynomial.X
    change Polynomial.aeval x Polynomial.X ∈ B at h
    rwa [Polynomial.aeval_X] at h
  { carrier := {q | ∃ (n : ℕ) (b : L), b ∈ B ∧ q * r x ^ n = r b}
    zero_mem' := ⟨0, 0, B.zero_mem, by simp⟩
    one_mem' := ⟨0, 1, B.one_mem, by simp⟩
    add_mem' := by
      rintro a b ⟨n, u, hu, eu⟩ ⟨m, v, hv, ev⟩
      refine ⟨n+m, u * x^m + v * x^n,
        B.add_mem (B.mul_mem hu (B.pow_mem hx m)) (B.mul_mem hv (B.pow_mem hx n)), ?_⟩
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← eu, ← ev, pow_add]
      ring
    mul_mem' := by
      rintro a b ⟨n, u, hu, eu⟩ ⟨m, v, hv, ev⟩
      refine ⟨n+m, u*v, B.mul_mem hu hv, ?_⟩
      rw [map_mul, ← eu, ← ev, pow_add]
      ring
    algebraMap_mem' := by
      intro c
      refine ⟨0, algebraMap R L c, ?_, by simp⟩
      have h := B.algebraMap_mem (Polynomial.C c)
      change Polynomial.aeval x (Polynomial.C c) ∈ B at h
      rwa [Polynomial.aeval_C] at h }

private theorem fractionsMono : Monotone (fractionsOf r x) := by
  letI : Algebra R[X] L := (Polynomial.aeval x).toRingHom.toAlgebra
  rintro S T h q ⟨n, b, hb, e⟩
  exact ⟨n, b, Algebra.adjoin_mono (Finset.coe_subset.mpr h) hb, e⟩

private theorem fractionsSmul (hloc : ∀ q : Q, ∃ (n : ℕ) (b : L), q * r x ^ n = r b)
    (I : Ideal R) {q : Q} (hq : q ∈ I • (⊤ : Submodule R Q)) :
    ∃ S : Finset L, q ∈ I • (fractionsOf r x S).toSubmodule := by
  classical
  letI : Algebra R[X] L := (Polynomial.aeval x).toRingHom.toAlgebra
  refine Submodule.smul_induction_on hq ?_ ?_
  · intro c hc z _
    obtain ⟨n, b, h⟩ := hloc z
    exact ⟨{b}, Submodule.smul_mem_smul hc
      (show z ∈ (fractionsOf r x {b}).toSubmodule from
        ⟨n, b, Algebra.subset_adjoin (by simp), h⟩)⟩
  · rintro u v ⟨S,hS⟩ ⟨T,hT⟩
    exact ⟨S ∪ T, Submodule.add_mem _
      (SetLike.le_def.mp (smul_mono_right I (show (fractionsOf r x S).toSubmodule ≤
        (fractionsOf r x (S ∪ T)).toSubmodule from fractionsMono r x Finset.subset_union_left)) hS)
      (SetLike.le_def.mp (smul_mono_right I (show (fractionsOf r x T).toSubmodule ≤
        (fractionsOf r x (S ∪ T)).toSubmodule from fractionsMono r x Finset.subset_union_right)) hT)⟩

private theorem fractionComplement {M : Type*} [CommRing M] [Algebra R M]
    (s : M →ₐ[R] Q) (y : M) (hxy : r x * s y = 1)
    (hneg : ∀ q : Q, ∃ (n : ℕ) (b : M), q * s y ^ n = s b)
    (hint : (Polynomial.aeval (R := R) x).toRingHom.IsIntegral) (S : Finset L) :
    ∃ F : Submodule R Q, F.FG ∧ (fractionsOf r x S).toSubmodule ≤
      (LinearMap.range r.toLinearMap ⊔ LinearMap.range s.toLinearMap) ⊔ F := by
  let t : Qˣ := ⟨r x, s y, hxy, (mul_comm _ _).trans hxy⟩
  letI : Algebra R[X] L := (Polynomial.aeval x).toRingHom.toAlgebra
  let B := Algebra.adjoin R[X] (S : Set L)
  haveI : Module.Finite R[X] B :=
    Algebra.finite_adjoin_of_finite_of_isIntegral S.finite_toSet (fun b _ ↦ hint b)
  obtain ⟨n, a, ha⟩ := Module.Finite.exists_fin (R := R[X]) (M := B)
  refine finiteComplementOfPolynomialCharts r s t x y rfl rfl (fun j ↦ (a j : L))
    (fractionsOf r x S).toSubmodule (B : Set L) ?_ (fun _ h ↦ h) (fun j ↦ hneg (r (a j)))
  intro b hb
  have h : (⟨b,hb⟩ : B) ∈ Submodule.span R[X] (Set.range a) := ha ▸ Submodule.mem_top
  obtain ⟨P,hP⟩ := (Submodule.mem_span_range_iff_exists_fun R[X]).mp h
  refine ⟨P, ?_⟩
  have he := congrArg B.val hP.symm
  rw [map_sum] at he
  exact he

end


private def polish {A : Type*} [CommRing A] (a : A) : ℕ → A
  | 0 => a
  | n+1 => (polish a n)^2 * (3 - 2 * polish a n)

private theorem polish_map {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (a : A) (n : ℕ) : φ (polish a n) = polish (φ a) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [polish, ih, map_ofNat]

private theorem polish_fixed {A : Type*} [CommRing A] {a : A}
    (ha : IsIdempotentElem a) (n : ℕ) : polish a n = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [polish, ih, pow_two, ha.eq]
    linear_combination -2 * ha.eq

private theorem polish_diff {A : Type*} [CommRing A] (I : Ideal A) {a b : A}
    (ha : a * a - a ∈ I) (hab : a - b ∈ I) (n : ℕ) :
    polish a n - polish b n ∈ I ^ (n+1) := by
  let φ := Ideal.Quotient.mk I
  have hφ : φ a = φ b := Ideal.Quotient.eq.mpr hab
  have hφa : IsIdempotentElem (φ a) := by
    rw [IsIdempotentElem, ← map_mul]
    exact Ideal.Quotient.eq.mpr ha
  induction n with
  | zero => simpa [polish] using hab
  | succ n ih =>
    let u := polish a n
    let v := polish b n
    have h : 3 * (u+v) - 2 * (u^2+u*v+v^2) ∈ I := by
      apply (Ideal.Quotient.eq_zero_iff_mem).mp
      change φ _ = 0
      simp only [u, v, map_sub, map_add, map_mul, map_ofNat, map_pow, polish_map, ← hφ,
        polish_fixed hφa, pow_two, hφa.eq]
      ring
    rw [pow_succ]
    convert Ideal.mul_mem_mul ih h using 1
    change u^2 * (3 - 2*u) - v^2 * (3 - 2*v) =
      (u-v) * (3 * (u+v) - 2 * (u^2+u*v+v^2))
    ring

private theorem inSubalgebraSmul {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q]
    (C : Subalgebra R Q) (I : Ideal R) (q : C) :
    q ∈ I.map (algebraMap R C) ↔ (q : Q) ∈ I • C.toSubmodule := by
  have he : (I • (⊤ : Submodule R C)).map C.val.toLinearMap = I • C.toSubmodule := by
    rw [Submodule.map_smul'', Submodule.map_top]
    have h : LinearMap.range C.val.toLinearMap = C.toSubmodule := by
      ext z
      exact ⟨by rintro ⟨p,rfl⟩; exact p.2, fun hz ↦ ⟨⟨z,hz⟩,rfl⟩⟩
    rw [h]
  rw [← he, Ideal.smul_top_eq_map, Submodule.mem_map]
  exact ⟨fun h ↦ ⟨q,h,rfl⟩, by
    rintro ⟨q',hq',e⟩
    exact (show q' = q from Subtype.ext e) ▸ hq'⟩

private theorem improveDifference {R Q : Type*} [CommRing R] [CommRing Q] [Algebra R Q]
    (C : Subalgebra R Q) (I : Ideal R) (a b : Q) (ha : a ∈ C)
    (he : a*a-a ∈ I • C.toSubmodule) (hd : a-b ∈ I • C.toSubmodule) (n : ℕ) :
    polish a n - polish b n ∈ I ^ (n+1) • C.toSubmodule := by
  let u : C := ⟨a,ha⟩
  let v : C := ⟨b, by
    have h : a - b ∈ C := Submodule.smul_le_right hd
    simpa using C.sub_mem ha h⟩
  have H := polish_diff (I.map (algebraMap R C)) (a := u) (b := v)
    ((inSubalgebraSmul C I _).mpr he) ((inSubalgebraSmul C I _).mpr hd) n
  rw [← Ideal.map_pow] at H
  have h := (inSubalgebraSmul C _ _).mp H
  change C.val.toRingHom (polish u n - polish v n) ∈ _ at h
  rw [map_sub, polish_map, polish_map] at h
  exact h


private theorem correctPair {R L M Q : Type*}
    [CommRing R] [IsNoetherianRing R] [CommRing L] [CommRing M] [CommRing Q]
    [Algebra R L] [Algebra R M] [Algebra R Q]
    (r : L →ₐ[R] Q) (s : M →ₐ[R] Q) (x : L) (y : M) (hxy : r x * s y = 1)
    (hloc : ∀ q : Q, ∃ (n : ℕ) (b : L), q * r x ^ n = r b)
    (hneg : ∀ q : Q, ∃ (n : ℕ) (b : M), q * s y ^ n = s b)
    (hint : (Polynomial.aeval (R := R) x).toRingHom.IsIntegral)
    (I : Ideal R) (a : L) (b : M)
    (he : r a * r a - r a ∈ I • (⊤ : Submodule R Q))
    (hd : r a - s b ∈ I • (⊤ : Submodule R Q)) :
    ∃ (n : ℕ) (l : L) (m : M), r l = s m ∧
      polish a n - l ∈ I • (⊤ : Submodule R L) ∧
      polish b n - m ∈ I • (⊤ : Submodule R M) := by
  classical
  obtain ⟨S,hS⟩ := fractionsSmul r x hloc I he
  obtain ⟨T,hT⟩ := fractionsSmul r x hloc I hd
  let W := insert a (S ∪ T)
  let C := fractionsOf r x W
  have ha : r a ∈ C := by
    letI : Algebra R[X] L := (Polynomial.aeval x).toRingHom.toAlgebra
    exact ⟨0, a, Algebra.subset_adjoin (by simp [W]), by simp⟩
  have hSC : (fractionsOf r x S).toSubmodule ≤ C.toSubmodule :=
    fractionsMono r x (Finset.subset_union_left.trans (Finset.subset_insert _ _))
  have hTC : (fractionsOf r x T).toSubmodule ≤ C.toSubmodule :=
    fractionsMono r x (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  obtain ⟨F,hfg,hF⟩ := fractionComplement r x s y hxy hneg hint W
  haveI : Module.Finite R F := Module.Finite.of_fg hfg
  let δ := r.toLinearMap.coprod (-s.toLinearMap)
  have hrange : LinearMap.range δ = LinearMap.range r.toLinearMap ⊔ LinearMap.range s.toLinearMap := by
    rw [LinearMap.range_coprod, LinearMap.range_neg]
  obtain ⟨k,hk⟩ := correctionBoundOfFiniteComplement I δ F
  let p := (polish a k, polish b k)
  have e (p : L × M) : δ p = r p.1 - s p.2 := (sub_eq_add_neg _ _).symm
  have h : δ p ∈ I ^ (k+1) • (LinearMap.range δ ⊔ F) := by
    rw [hrange, e]
    apply SetLike.le_def.mp (smul_mono_right _ hF)
    change r.toRingHom (polish a k) - s.toRingHom (polish b k) ∈ _
    rw [polish_map, polish_map]
    exact improveDifference C I (r a) (s b) ha
      (SetLike.le_def.mp (smul_mono_right I hSC) hS)
      (SetLike.le_def.mp (smul_mono_right I hTC) hT) k
  obtain ⟨z,hz,hpz⟩ := hk p h
  rw [e, sub_eq_zero] at hz
  refine ⟨k,z.1,z.2,hz,?_,?_⟩
  · have h := Submodule.mem_map_of_mem (f := LinearMap.fst R L M) hpz
    rw [Submodule.map_smul''] at h
    exact SetLike.le_def.mp (smul_mono_right I le_top) h
  · have h := Submodule.mem_map_of_mem (f := LinearMap.snd R L M) hpz
    rw [Submodule.map_smul''] at h
    exact SetLike.le_def.mp (smul_mono_right I le_top) h

private theorem idempotentOfClopen (A : Scheme) (s : Set A) (hs : IsClopen s) :
    ∃ e : Γ(A, ⊤), IsIdempotentElem e ∧ (A.basicOpen e : Set A) = s := by
  let U : Bool → A.Opens
    | true => ⟨s, hs.isOpen⟩
    | false => ⟨sᶜ, hs.isClosed.isOpen_compl⟩
  let i : ∀ b, U b ⟶ ⊤ := fun _ ↦ homOfLE le_top
  have hcover : (⊤ : A.Opens) ≤ iSup U := by
    intro x _
    rw [Opens.mem_iSup]
    by_cases hx : x ∈ s
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  let v : ∀ b, Γ(A, U b) := fun b ↦ if b then 1 else 0
  have hdisj : U true ⊓ U false = ⊥ := by
    apply Opens.ext
    change s ∩ sᶜ = ∅
    exact Set.inter_compl_self s
  have hc : TopCat.Presheaf.IsCompatible A.presheaf U v := by
    intro a b
    cases a <;> cases b
    · rfl
    · haveI : Subsingleton Γ(A, U false ⊓ U true) :=
        CommRingCat.subsingleton_of_isTerminal (A.sheaf.isTerminalOfEqEmpty
          (by rw [inf_comm, hdisj]))
      exact Subsingleton.elim _ _
    · haveI : Subsingleton Γ(A, U true ⊓ U false) :=
        CommRingCat.subsingleton_of_isTerminal (A.sheaf.isTerminalOfEqEmpty hdisj)
      exact Subsingleton.elim _ _
    · rfl
  obtain ⟨e, he, huniq⟩ := A.sheaf.existsUnique_gluing' U ⊤ i hcover v hc
  change Γ(A, ⊤) at e
  change (∀ b, (A.presheaf.map (i b).op) e = v b) at he
  refine ⟨e, ?_, ?_⟩
  · change e * e = e
    apply huniq
    intro b
    change (A.presheaf.map (i b).op) (e * e) = v b
    rw [map_mul, he]
    cases b <;> simp [v]
  · ext x
    by_cases hx : x ∈ s
    · have h := A.basicOpen_res e (i true).op
      rw [he true] at h
      have heq : U true = U true ⊓ A.basicOpen e := by simpa [v] using h
      have hm : x ∈ U true := hx
      rw [heq] at hm
      exact ⟨fun _ ↦ hx, fun _ ↦ hm.2⟩
    · have h := A.basicOpen_res e (i false).op
      rw [he false] at h
      have heq : (⊥ : A.Opens) = U false ⊓ A.basicOpen e := by simpa [v] using h
      constructor
      · intro hm
        have hh : x ∈ U false ⊓ A.basicOpen e := ⟨hx, hm⟩
        rw [← heq] at hh
        exact hh.elim
      · exact fun h ↦ (hx h).elim

private theorem rangePullbackProjection {A B C : Scheme} (f : A ⟶ C) (g : B ⟶ C) :
    Set.range (pullback.fst f g) = f ⁻¹' Set.range g := by
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨pullback.snd f g x, congrArg (fun m : pullback f g ⟶ C ↦ m x)
      pullback.condition.symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨x, hx, _⟩ := Scheme.Pullback.exists_preimage_pullback a b hb.symm
    exact ⟨x, hx⟩

private noncomputable def thickening {R : CommRingCat} {A : Scheme} (f : A ⟶ Spec R)
    (I : Ideal R) (n : ℕ) : Scheme :=
  pullback f (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))

private noncomputable def thickeningι {R : CommRingCat} {A : Scheme} (f : A ⟶ Spec R)
    (I : Ideal R) (n : ℕ) : thickening f I n ⟶ A :=
  pullback.fst _ _

private theorem rangeThickeningι {R : CommRingCat} {A : Scheme} (f : A ⟶ Spec R)
    (I : Ideal R) (n : ℕ) (hn : n ≠ 0) :
    Set.range (thickeningι f I n) = f ⁻¹' PrimeSpectrum.zeroLocus (I : Set R) := by
  change Set.range (pullback.fst f
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))))) = _
  rw [rangePullbackProjection]
  congr 1
  change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (I ^ n))) = _
  rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
    Ideal.mk_ker, PrimeSpectrum.zeroLocus_pow I hn]

private noncomputable def thickeningHomeomorphOfClosedPoint {R : CommRingCat} {A : Scheme}
    (f : A ⟶ Spec R) (t : Spec R) (ht : IsClosed ({t} : Set (Spec R))) (n : ℕ) (hn : n ≠ 0) :
    ↑(thickening f t.asIdeal n) ≃ₜ (f ⁻¹' ({t} : Set (Spec R))) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (t.asIdeal ^ n)))
  haveI : IsClosedImmersion (thickeningι f t.asIdeal n) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst f q))
  let t' : PrimeSpectrum R := t
  have h : PrimeSpectrum.zeroLocus (t'.asIdeal : Set R) = {t'} :=
    (PrimeSpectrum.closure_singleton t').symm.trans ht.closure_eq
  exact (thickeningι f t.asIdeal n).isClosedEmbedding.isEmbedding.toHomeomorph.trans
    (.setCongr ((rangeThickeningι f t.asIdeal n hn).trans
      (congrArg (Set.preimage (fun x : A ↦ (f x : PrimeSpectrum R))) h)))

private theorem integralFiberT1 {A B : Scheme} (v : A ⟶ B) [IsIntegralHom v] (x : B) :
    T1Space (v ⁻¹' ({x} : Set B)) := by
  let b := v.fiberToSpecResidueField x
  haveI : IsIntegralHom b := inferInstanceAs (IsIntegralHom (pullback.snd _ _))
  haveI : IsAffine (v.fiber x) := isAffine_of_isAffineHom b
  let E := (v.fiber x).isoSpec
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (E.inv ≫ b)
  haveI : IsIntegralHom (Spec.map φ) := hφ.symm ▸ inferInstanceAs (IsIntegralHom (E.inv ≫ b))
  have hInt := (IsIntegralHom.SpecMap_iff (φ := φ)).mp inferInstance
  haveI : T1Space (Spec Γ(v.fiber x, ⊤)) := by
    constructor
    intro q
    haveI : q.asIdeal.IsPrime := q.isPrime
    apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    apply Ideal.isMaximal_of_isIntegral_of_isMaximal_comap' φ.hom hInt q.asIdeal
    have he := congrArg PrimeSpectrum.asIdeal
      (Subsingleton.elim (PrimeSpectrum.comap φ.hom q)
        (IsLocalRing.closedPoint (B.residueField x)))
    rw [show q.asIdeal.comap φ.hom = _ from he]
    infer_instance
  haveI : T1Space (v.fiber x) := E.inv.homeomorph.t1Space
  exact (v.fiberHomeo x).t1Space

private theorem integralWithSectionInjective {A B : Scheme} (v : A ⟶ B) [IsIntegralHom v]
    [IrreducibleSpace A] (d : B ⟶ A) (hd : d ≫ v = 𝟙 B) :
    Function.Injective v := by
  have hleft (x : B) : v (d x) = x := by
    rw [← Scheme.Hom.comp_apply, hd]
    rfl
  haveI : IsProper (d ≫ v) := hd.symm ▸ inferInstanceAs (IsProper (𝟙 B))
  haveI : IsProper d := IsProper.of_comp d v
  let η := genericPoint A
  have hη := genericPoint_spec A
  haveI := integralFiberT1 v (v η)
  have hs : (⟨η, rfl⟩ : v ⁻¹' ({v η} : Set B)) ⤳ ⟨d (v η), hleft _⟩ :=
    (subtype_specializes_iff _ _).mpr (hη.specializes (Set.mem_univ _))
  have hηd := congrArg Subtype.val (specializes_iff_eq.mp hs)
  have hRange : Set.range d = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    exact (hη.specializes (Set.mem_univ z)).mem_closed d.isClosedMap.isClosed_range
      ⟨v η, hηd.symm⟩
  intro x y hxy
  obtain ⟨x', rfl⟩ := (Set.range_eq_univ.mp hRange) x
  obtain ⟨y', rfl⟩ := (Set.range_eq_univ.mp hRange) y
  exact congrArg d (by simpa only [hleft] using hxy)

private theorem eqAffinizationOfSameFiber {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    [IrreducibleSpace A] [UniversallyClosed u] [QuasiCompact u] (s : Spec R ⟶ A) (hs : s ≫ u = 𝟙 _) {a b : A}
    (hab : u a = u b) : A.toSpecΓ a = A.toSpecΓ b := by
  let v := Spec.map u.appTop ≫ (Spec R).isoSpec.inv
  have e : A.toSpecΓ ≫ v = u := by
    dsimp [v]
    rw [← Category.assoc, ← Scheme.toSpecΓ_naturality]
    simp
  haveI : IsIntegralHom (Spec.map u.appTop) :=
    (IsIntegralHom.SpecMap_iff (φ := u.appTop)).mpr (isIntegral_appTop_of_universallyClosed u)
  haveI : IsIntegralHom v := inferInstanceAs (IsIntegralHom (Spec.map u.appTop ≫ _))
  letI : CompactSpace A := QuasiCompact.compactSpace_of_compactSpace u
  haveI : UniversallyClosed A.toSpecΓ := by
    haveI : UniversallyClosed (A.toSpecΓ ≫ v) := e.symm ▸ inferInstanceAs (UniversallyClosed u)
    exact UniversallyClosed.of_comp_of_isSeparated A.toSpecΓ v
  haveI : IrreducibleSpace (Spec Γ(A, ⊤)) :=
    A.toSpecΓ.surjective.irreducibleSpace A.toSpecΓ.continuous
  let d := s ≫ A.toSpecΓ
  have hd : d ≫ v = 𝟙 _ := by
    dsimp [d]
    rwa [Category.assoc, e]
  apply integralWithSectionInjective v d hd
  simpa only [← Scheme.Hom.comp_apply, e] using hab

private noncomputable def sectionsFromBase {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    (U : A.Opens) : R ⟶ Γ(A, U) :=
  (Scheme.ΓSpecIso R).inv ≫ u.appTop ≫ A.presheaf.map (homOfLE le_top : U ⟶ ⊤).op

private theorem sectionsFromBase_restrict {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    {V U : A.Opens} (h : V ≤ U) :
    sectionsFromBase u U ≫ A.presheaf.map (homOfLE h).op = sectionsFromBase u V := by
  unfold sectionsFromBase
  rw [Category.assoc, Category.assoc, ← Functor.map_comp]
  rfl

private noncomputable abbrev sectionsAlgebra {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    (U : A.Opens) : Algebra R Γ(A, U) :=
  (sectionsFromBase u U).hom.toAlgebra

private theorem sectionsFromBase_app {R : CommRingCat} {A T : Scheme}
    (u : A ⟶ Spec R) (p : T ⟶ A) (U : A.Opens) :
    sectionsFromBase u U ≫ p.app U = sectionsFromBase (p ≫ u) (p ⁻¹ᵁ U) := by
  simp only [sectionsFromBase, Scheme.Hom.comp_appTop, Category.assoc, p.naturality]
  rfl

private noncomputable def restrictAlg {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    {V U : A.Opens} (h : V ≤ U) :
    letI (W : A.Opens) := sectionsAlgebra u W
    Γ(A, U) →ₐ[R] Γ(A, V) := by
  letI (W : A.Opens) := sectionsAlgebra u W
  let r : Γ(A, U) ⟶ Γ(A, V) := A.presheaf.map (homOfLE h).op
  exact { toRingHom := r.hom
          commutes' := fun a ↦ congrArg (fun f : R ⟶ Γ(A, V) ↦ f a)
            (sectionsFromBase_restrict u h) }
private theorem pushoutOfQuotient {R S T : CommRingCat} (f : R ⟶ S) (I : Ideal R)
    (b : S ⟶ T) (c : CommRingCat.of (R ⧸ I) ⟶ T)
    (h : IsPushout f (CommRingCat.ofHom (Ideal.Quotient.mk I)) b c) :
    Function.Surjective b ∧ RingHom.ker b.hom = I.map f.hom := by
  let J := I.map f.hom
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let q' := CommRingCat.ofHom (Ideal.Quotient.mk J)
  let w := CommRingCat.ofHom (Ideal.quotientMap J f.hom Ideal.le_comap_map)
  have hw : f ≫ q' = q ≫ w := by
    ext r
    exact (Ideal.quotientMap_mk (J := I) (I := J) (f := f.hom)
      (H := Ideal.le_comap_map) (x := r)).symm
  have hker : J ≤ RingHom.ker b.hom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    have h' := congrArg (fun g : R ⟶ T ↦ g r) h.w
    change b (f r) = c (Ideal.Quotient.mk I r) at h'
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hr, map_zero] at h'
    exact h'
  let j := h.desc q' w hw
  let t : CommRingCat.of (S ⧸ J) ⟶ T :=
    CommRingCat.ofHom (Ideal.Quotient.lift J b.hom fun _ hx ↦ hker hx)
  have hb : b ≫ j = q' := h.inl_desc q' w hw
  have ht : q' ≫ t = b := by
    ext s
    exact Ideal.Quotient.lift_mk J b.hom (fun _ hx ↦ hker hx)
  have hc : c ≫ j ≫ t = c := by
    haveI : Epi q := ConcreteCategory.epi_of_surjective q Ideal.Quotient.mk_surjective
    apply (cancel_epi q).mp
    rw [← Category.assoc, ← h.w, Category.assoc, ← Category.assoc b, hb, ht, h.w]
  have hinv : j ≫ t = 𝟙 T := by
    apply h.hom_ext
    · rw [← Category.assoc, hb, ht, Category.comp_id]
    · rw [hc, Category.comp_id]
  refine ⟨?_, le_antisymm ?_ hker⟩
  · intro y
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (j y)
    refine ⟨s, ?_⟩
    have eq := congrArg (fun g : T ⟶ T ↦ g y) hinv
    exact (congrArg t hs).trans eq
  · intro x hx
    have he := congrArg (fun g : S ⟶ _ ↦ g x) hb
    change j (b x) = Ideal.Quotient.mk J x at he
    have hzero : b x = 0 := hx
    rw [hzero, map_zero] at he
    exact Ideal.Quotient.eq_zero_iff_mem.mp he.symm

private theorem affineThickeningSections {R : CommRingCat} {A : Scheme} [IsAffine A]
    (u : A ⟶ Spec R) (I : Ideal R) (n : ℕ) :
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))
    let b := (pullback.fst u q).appTop
    Function.Surjective b ∧ RingHom.ker b.hom =
      (I ^ n).map ((Scheme.ΓSpecIso R).inv ≫ u.appTop).hom := by
  let q₀ := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))
  let q := Spec.map q₀
  let b := (pullback.fst u q).appTop
  let c := (pullback.snd u q).appTop
  let α := (Scheme.ΓSpecIso R).inv
  let β := (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ n))).inv
  have h := isPushout_appTop_of_isPullback (IsPullback.of_hasPullback u q)
  have g : IsPushout (α ≫ u.appTop) q₀ b (β ≫ c) := by
    refine h.of_iso (Scheme.ΓSpecIso R) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _)
      ?_ (Scheme.ΓSpecIso_naturality q₀) ?_ ?_
    · simp [α]
    · simp [b]
    · simp [β, c]
  exact pushoutOfQuotient (α ≫ u.appTop) (I ^ n) b (β ≫ c) g

private theorem affineOpenThickeningSections {R : CommRingCat} {A : Scheme}
    (u : A ⟶ Spec R) (U : A.Opens) (hU : IsAffineOpen U) (I : Ideal R) (n : ℕ) :
    let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n)))
    let b := (pullback.fst u q).app U
    Function.Surjective b ∧ RingHom.ker b.hom =
      (I ^ n).map ((Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ u).appTop ≫ U.topIso.hom).hom := by
  let q₀ := CommRingCat.ofHom (Ideal.Quotient.mk (I ^ n))
  let q := Spec.map q₀
  let p := pullback.fst u q
  let W := p ⁻¹ᵁ U
  let c := W.ι ≫ pullback.snd u q
  let α := Scheme.ΓSpecIso R
  let β := Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I ^ n))
  let f := α.inv ≫ (U.ι ≫ u).appTop ≫ U.topIso.hom
  haveI : IsAffine U.toScheme := hU
  have hpb : IsPullback (p ∣_ U) c (U.ι ≫ u) q :=
    ((isPullback_morphismRestrict p U).flip.paste_horiz (IsPullback.of_hasPullback u q).flip).flip
  have h := isPushout_appTop_of_isPullback hpb
  have hres : (p ∣_ U).appTop ≫ W.topIso.hom = U.topIso.hom ≫ p.app U := by
    have h := (arrowResLEAppIso p U W le_rfl).hom.w
    change U.topIso.hom ≫ p.appLE U (p ⁻¹ᵁ U) le_rfl =
      (p.resLE U (p ⁻¹ᵁ U) le_rfl).appTop ≫ (p ⁻¹ᵁ U).topIso.hom at h
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at h
    exact h.symm
  have g : IsPushout f q₀ (p.app U) (β.inv ≫ c.appTop ≫ W.topIso.hom) := by
    refine h.of_iso α U.topIso β W.topIso ?_ (Scheme.ΓSpecIso_naturality q₀) hres ?_
    · simp [f]
    · simp
  exact pushoutOfQuotient f (I ^ n) (p.app U) _ g

private theorem sectionsFromBase_eq {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    (U : A.Opens) :
    sectionsFromBase u U = (Scheme.ΓSpecIso R).inv ≫ (U.ι ≫ u).appTop ≫ U.topIso.hom := by
  simp only [sectionsFromBase, Scheme.Hom.comp_appTop, Scheme.Opens.ι_appTop,
    Scheme.Opens.topIso_hom, Category.assoc]
  erw [Category.assoc (Scheme.Hom.appTop u), ← Functor.map_comp]
  rfl

private theorem thickeningSectionsKernel {R : CommRingCat} {A : Scheme} (u : A ⟶ Spec R)
    (I : Ideal R) (n : ℕ) (U : A.Opens) (hU : IsAffineOpen U) (x : Γ(A, U)) :
    letI := sectionsAlgebra u U
    (thickeningι u I n).app U x = 0 ↔
      x ∈ I ^ n • (⊤ : Submodule R Γ(A, U)) := by
  letI := sectionsAlgebra u U
  have h := (affineOpenThickeningSections u U hU I n).2
  change RingHom.ker ((thickeningι u I n).app U).hom =
    (I ^ n).map _ at h
  rw [← sectionsFromBase_eq u U] at h
  rw [Ideal.smul_top_eq_map]
  change x ∈ RingHom.ker ((thickeningι u I n).app U).hom ↔
    x ∈ (I ^ n).map (sectionsFromBase u U).hom
  rw [h]

private theorem app_restrict_value {A T : Scheme} (f : T ⟶ A) {U V : A.Opens} (h : V ≤ U)
    (z : Γ(A, U)) :
    f.app V (A.presheaf.map (homOfLE h).op z) =
      T.presheaf.map (homOfLE ((Opens.map f.base).monotone h)).op (f.app U z) :=
  congrArg (fun φ : Γ(A, U) ⟶ Γ(T, f ⁻¹ᵁ V) ↦ φ z) (f.naturality (homOfLE h).op)



private theorem twoGlue {A : Scheme} (U V : A.Opens) (hcover : U ⊔ V = ⊤)
    (a : Γ(A,U)) (b : Γ(A,V))
    (he : A.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op a =
      A.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op b) :
    ∃ d : Γ(A,⊤), A.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op d = a ∧
      A.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op d = b := by
  let W : Bool → A.Opens := fun j ↦ if j then V else U
  let v : ∀ j, Γ(A, W j) := Bool.rec a b
  have hc : TopCat.Presheaf.IsCompatible A.presheaf W v := by
    intro i j
    cases i <;> cases j
    · rfl
    · exact he
    · have h : V ⊓ U = U ⊓ V := inf_comm V U
      apply (ConcreteCategory.bijective_of_isIso (A.presheaf.map (eqToHom h.symm).op)).1
      change ((A.presheaf.map _ ≫ A.presheaf.map _) b) =
        ((A.presheaf.map _ ≫ A.presheaf.map _) a)
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact he.symm
    · rfl
  have hcov : (⊤ : A.Opens) ≤ iSup W := by
    rw [← hcover]
    exact sup_le (le_iSup W false) (le_iSup W true)
  obtain ⟨d,hd,-⟩ := A.sheaf.existsUnique_gluing' W ⊤ (fun _ ↦ homOfLE le_top) hcov v hc
  exact ⟨d,hd false,hd true⟩

private theorem liftIdempotentOnCharts {R : CommRingCat} [IsNoetherianRing R]
    {A : Scheme} (u : A ⟶ Spec R) (I : Ideal R)
    (U V : A.Opens) (hcover : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Γ(A, U)) (y : Γ(A, V))
    (hx : U ⊓ V = A.basicOpen x) (hy : U ⊓ V = A.basicOpen y)
    (hxy : A.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x *
      A.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = 1)
    (hint : letI := sectionsAlgebra u U
      (Polynomial.aeval (R := R) x).toRingHom.IsIntegral)
    (e : Γ(thickening u I 1, ⊤)) (he : IsIdempotentElem e) :
    ∃ d : Γ(A, ⊤), (thickeningι u I 1).appTop d = e := by
  letI (W : A.Opens) := sectionsAlgebra u W
  let r := restrictAlg u (inf_le_left : U ⊓ V ≤ U)
  let s := restrictAlg u (inf_le_right : U ⊓ V ≤ V)
  let f := thickeningι u I 1
  let T := thickening u I 1
  let ρ (W : A.Opens) := T.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ W ≤ ⊤)).op
  have hi (W : A.Opens) : IsIdempotentElem (ρ W e) := by
    change ρ W e * ρ W e = _
    rw [← map_mul, he.eq]
  have ker (W : A.Opens) (hw : IsAffineOpen W) (z : Γ(A,W)) :
      f.app W z = 0 ↔ z ∈ I • (⊤ : Submodule R Γ(A,W)) := by
    simpa only [pow_one] using thickeningSectionsKernel u I 1 W hw z
  have lift (W : A.Opens) (hw : IsAffineOpen W) : ∃ a : Γ(A,W), f.app W a = ρ W e :=
    (affineOpenThickeningSections u W hw I 1).1 _
  obtain ⟨a,ha⟩ := lift U hU
  obtain ⟨b,hb⟩ := lift V hV
  have rest {W Z : A.Opens} (h : W ≤ Z) (z : Γ(A,Z)) (hz : f.app Z z = ρ Z e) :
      f.app W (restrictAlg u h z) = ρ W e := by
    change f.app W (A.presheaf.map (homOfLE h).op z) = _
    rw [app_restrict_value f h, hz]
    change (T.presheaf.map _ ≫ T.presheaf.map _) e = _
    rw [← Functor.map_comp]
    rfl
  have hr : f.app (U ⊓ V) (r a) = ρ (U ⊓ V) e := rest inf_le_left a ha
  have hs : f.app (U ⊓ V) (s b) = ρ (U ⊓ V) e := rest inf_le_right b hb
  have hw : IsAffineOpen (U ⊓ V) := hx.symm ▸ hU.basicOpen x
  have hl : ∀ q : Γ(A,U ⊓ V), ∃ (n : ℕ) (b : Γ(A,U)), q * r x ^ n = r b := by
    letI : Algebra Γ(A, U) Γ(A, U ⊓ V) := r.toRingHom.toAlgebra
    letI : IsLocalization.Away x Γ(A, U ⊓ V) :=
      hU.isLocalization_of_eq_basicOpen x (homOfLE inf_le_left) hx
    exact IsLocalization.Away.surj x
  have hn : ∀ q : Γ(A,U ⊓ V), ∃ (n : ℕ) (b : Γ(A,V)), q * s y ^ n = s b := by
    letI : Algebra Γ(A, V) Γ(A, U ⊓ V) := s.toRingHom.toAlgebra
    letI : IsLocalization.Away y Γ(A, U ⊓ V) :=
      hV.isLocalization_of_eq_basicOpen y (homOfLE inf_le_right) hy
    exact IsLocalization.Away.surj y
  obtain ⟨n,l,m,hlm,h₁,h₂⟩ := correctPair r s x y hxy hl hn hint I a b
    ((ker _ hw _).mp (by rw [map_sub, map_mul, hr, (hi _).eq, sub_self]))
    ((ker _ hw _).mp (by rw [map_sub, hr, hs, sub_self]))
  obtain ⟨d,hdU,hdV⟩ := twoGlue U V hcover l m hlm
  refine ⟨d, ?_⟩
  have eq (W : A.Opens) (hw : IsAffineOpen W) (z v : Γ(A,W))
      (hz : f.app W z = ρ W e) (hv : polish z n - v ∈ I • (⊤ : Submodule R Γ(A,W)))
      (hd : A.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op d = v) :
      ρ W (f.appTop d) = ρ W e := by
    have h := (ker W hw _).mpr hv
    rw [map_sub, sub_eq_zero] at h
    have hr := app_restrict_value f (show W ≤ ⊤ from le_top) d
    rw [hd, ← h] at hr
    refine hr.symm.trans ?_
    change (f.app W).hom (polish z n) = _
    rw [polish_map]
    change polish (f.app W z) n = _
    rw [hz, polish_fixed (hi W)]
  refine T.sheaf.eq_of_locally_eq₂ (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤))
    (homOfLE (le_top : f ⁻¹ᵁ V ≤ ⊤)) ?_ _ _ (eq U hU a l ha h₁ hdU) (eq V hV b m hb h₂ hdV)
  change ⊤ ≤ f ⁻¹ᵁ (U ⊔ V)
  rw [hcover, Scheme.Hom.preimage_top]

private theorem liftIdempotentIntegral {R : CommRingCat}
    [IsNoetherianRing R] {A B : Scheme} (v : A ⟶ B) [IsIntegralHom v]
    (u : B ⟶ Spec R) (I : Ideal R) (U V : B.Opens)
    (hcover : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Γ(B, U)) (y : Γ(B, V))
    (hx : U ⊓ V = B.basicOpen x) (hy : U ⊓ V = B.basicOpen y)
    (hxy : B.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x *
      B.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = 1)
    (hgen : letI := sectionsAlgebra u U; Function.Surjective (Polynomial.aeval (R := R) x))
    (e : Γ(thickening (v ≫ u) I 1, ⊤)) (he : IsIdempotentElem e) :
    ∃ d : Γ(A, ⊤), (thickeningι (v ≫ u) I 1).appTop d = e := by
  let U' := v ⁻¹ᵁ U
  let V' := v ⁻¹ᵁ V
  refine liftIdempotentOnCharts (v ≫ u) I U' V'
    ?_ (hU.preimage v) (hV.preimage v) (v.app U x) (v.app V y) ?_ ?_ ?_ ?_ e he
  · change v ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [hcover, Scheme.Hom.preimage_top]
  · change v ⁻¹ᵁ (U ⊓ V) = _
    rw [hx, Scheme.preimage_basicOpen]
  · change v ⁻¹ᵁ (U ⊓ V) = _
    rw [hy, Scheme.preimage_basicOpen]
  · have hl : B.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op ≫ v.app (U ⊓ V) =
        v.app U ≫ A.presheaf.map (homOfLE (inf_le_left : U' ⊓ V' ≤ U')).op :=
      v.naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
    have hr : B.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op ≫ v.app (U ⊓ V) =
        v.app V ≫ A.presheaf.map (homOfLE (inf_le_right : U' ⊓ V' ≤ V')).op :=
      v.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    change ((v.app U ≫ A.presheaf.map _ ) x) * ((v.app V ≫ A.presheaf.map _) y) = _
    rw [← hl, ← hr]
    change v.app (U ⊓ V) _ * v.app (U ⊓ V) _ = 1
    rw [← map_mul]
    exact (congrArg (fun a : Γ(B, U ⊓ V) ↦ v.app (U ⊓ V) a) hxy).trans (map_one _)
  · letI := sectionsAlgebra u U
    letI := sectionsAlgebra (v ≫ u) U'
    let q : R[X] →+* Γ(B, U) := (Polynomial.aeval x).toRingHom
    have h := RingHom.IsIntegral.trans q (v.app U).hom (RingHom.isIntegral_of_surjective _ hgen)
      (IsIntegralHom.isIntegral_app v U hU)
    have he : (v.app U).hom.comp q = (Polynomial.aeval (R := R) (v.app U x)).toRingHom := by
      apply Polynomial.ringHom_ext
      · intro a
        change v.app U ((Polynomial.aeval (R := R) x) (Polynomial.C a)) =
          (Polynomial.aeval (R := R) (v.app U x)) (Polynomial.C a)
        rw [Polynomial.aeval_C, Polynomial.aeval_C]
        change v.app U ((sectionsFromBase u U) a) = sectionsFromBase (v ≫ u) U' a
        exact congrArg (fun f : R ⟶ Γ(A, U') ↦ f a) (sectionsFromBase_app u v U)
      · simp [q]
    rw [he] at h
    exact h

private theorem preconnectedOfLiftingFirstThickening {R : CommRingCat}
    {A : Scheme} (u : A ⟶ Spec R) [IrreducibleSpace A] [UniversallyClosed u] [QuasiCompact u]
    (s : Spec R ⟶ A) (hs : s ≫ u = 𝟙 _)
    (t : Spec R) (ht : IsClosed ({t} : Set (Spec R)))
    (hlift : ∀ e : Γ(thickening u t.asIdeal 1, ⊤), IsIdempotentElem e →
        ∃ d : Γ(A, ⊤), (thickeningι u t.asIdeal 1).appTop d = e) :
    PreconnectedSpace (u ⁻¹' ({t} : Set (Spec R))) := by
  let F := u ⁻¹' ({t} : Set (Spec R))
  apply preconnectedSpace_iff_clopen.mpr
  intro C hC
  let D : Set A := Subtype.val '' C
  have hDF : (Subtype.val ⁻¹' D : Set F) = C := Set.preimage_image_eq _ Subtype.val_injective
  let i := thickeningι u t.asIdeal 1
  let E := thickeningHomeomorphOfClosedPoint u t ht 1 (by decide)
  have hcl : IsClopen (i ⁻¹' D) := (show IsClopen (Subtype.val ⁻¹' D : Set F)
    from hDF.symm ▸ hC).preimage E.continuous
  obtain ⟨e, he, heD⟩ := idempotentOfClopen _ _ hcl
  obtain ⟨d, hd⟩ := hlift e he
  have hd' : i.appTop d = e := hd
  have hD : i ⁻¹' (A.basicOpen d : Set A) = i ⁻¹' D := by
    have H := i.preimage_basicOpen_top d
    rw [hd'] at H
    change (↑(i ⁻¹ᵁ A.basicOpen d) : Set ↥(thickening u t.asIdeal 1)) = i ⁻¹' D
    rw [H]
    exact heD
  have hCD (z : F) : z ∈ C ↔ z.1 ∈ A.basicOpen d := by
    have hz : i (E.symm z) = z.1 := congrArg Subtype.val (E.apply_symm_apply z)
    have h : i (E.symm z) ∈ (A.basicOpen d : Set A) ↔ i (E.symm z) ∈ D :=
      Set.ext_iff.mp hD (E.symm z)
    rw [hz] at h
    rw [← hDF]
    exact h.symm
  let z₀ : F := ⟨s t, by change u (s t) = t; rw [← Scheme.Hom.comp_apply, hs]; rfl⟩
  have hall (z : F) : z ∈ C ↔ z₀ ∈ C := by
    rw [hCD z, hCD z₀, ← Scheme.toSpecΓ_preimage_basicOpen]
    change A.toSpecΓ z.1 ∈ PrimeSpectrum.basicOpen d ↔
      A.toSpecΓ z₀.1 ∈ PrimeSpectrum.basicOpen d
    rw [eqAffinizationOfSameFiber u s hs (z.2.trans z₀.2.symm)]
  by_cases hz₀ : z₀ ∈ C
  · right
    exact Set.eq_univ_of_forall fun z ↦ (hall z).mpr hz₀
  · left
    exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ hz₀ ((hall z).mp hz)


noncomputable local instance (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
  MvPolynomial.gradedAlgebra

private theorem projectiveSpaceProper (n : ℕ) :
    IsProper (projectiveSpaceToComplexSpec n) := by
  let A := MvPolynomial (Fin (n + 1)) ℂ
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  have hsurj : Function.Surjective (algebraMap ℂ ↥(grading 0)) := by
    intro z
    have hz := z.property
    change z.val ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ 0 at hz
    rw [MvPolynomial.homogeneousSubmodule_zero, Submodule.mem_one] at hz
    obtain ⟨c, hc⟩ := hz
    exact ⟨c, Subtype.ext hc⟩
  haveI : IsScalarTower ℂ ↥(grading 0) A :=
    IsScalarTower.of_algebraMap_eq' (R := ℂ) (S := ↥(grading 0)) (A := A) rfl
  haveI : Algebra.FiniteType ↥(grading 0) A :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(grading 0)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ hsurj)
  change IsProper (Proj.toSpecZero grading ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(grading 0))))
  haveI : IsProper (Proj.toSpecZero grading) := inferInstance
  infer_instance

private theorem projectiveSpaceIrreducible (n : ℕ) : IrreducibleSpace (projectiveSpace n) := by
  let grading := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ
  let pt : ProjectiveSpectrum grading :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, by
      intro h
      have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := grading)
        Nat.zero_lt_one (MvPolynomial.isHomogeneous_X ℂ (0 : Fin (n + 1))))
      change MvPolynomial.X _ ∈ (⊥ : HomogeneousIdeal grading).toIdeal at hx
      rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hx
      exact MvPolynomial.X_ne_zero _ hx⟩
  have hpt : IsGenericPoint pt Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    exact (ProjectiveSpectrum.le_iff_mem_closure _ pt x).mp
      (show pt.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
  exact (irreducibleSpace_def _).2 hpt.isIrreducible


private theorem adjoinAwayOfPair {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    {𝒜 : ℕ → σ}
    [GradedRing 𝒜] (f g : A) (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hgen : Algebra.adjoin (𝒜 0) (Set.range (![f, g] : Fin 2 → A)) = ⊤) :
    Algebra.adjoin (𝒜 0) ({Away.isLocalizationElem hf hg} : Set (Away 𝒜 f)) = ⊤ := by
  classical
  let v : Fin 2 → A := ![f, g]
  have hv : ∀ i, v i ∈ 𝒜 (1 : ℕ) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  have h := Away.adjoin_mk_prod_pow_eq_top hf (Fin 2) v hgen (fun _ ↦ 1) hv
  rw [← top_le_iff, ← h, Algebra.adjoin_le_iff]
  rintro _ ⟨a, ai, hai, _, rfl⟩
  have ha : a = ai 0 + ai 1 := by simpa [Fin.sum_univ_two] using hai.symm
  have he : Away.mk 𝒜 hf a (∏ i, v i ^ ai i)
      (hai ▸ SetLike.prod_pow_mem_graded _ _ _ _ fun i _ ↦ hv i) =
      Away.isLocalizationElem hf hg ^ ai 1 := by
    apply val_injective
    simp only [val_pow, Away.val_mk, Localization.mk_pow, Fin.prod_univ_two,
      SubmonoidClass.coe_pow, pow_one]
    apply Localization.mk_eq_mk_iff.mpr
    apply Localization.r_of_eq
    change f ^ ai 1 * (f ^ ai 0 * g ^ ai 1) = f ^ a * g ^ ai 1
    rw [ha, pow_add]
    ring
  rw [he]
  exact pow_mem (Algebra.self_mem_adjoin_singleton _ _) _

private theorem awayCoordinatesReciprocal {A σ : Type*} [CommRing A]
    [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    awayMap 𝒜 hg (rfl : f * g = f * g) (Away.isLocalizationElem hf hg) *
      awayMap 𝒜 hf (mul_comm f g) (Away.isLocalizationElem hg hf) = 1 := by
  apply val_injective
  simp only [val_mul, val_one, awayMap_mk, Away.val_mk, Localization.mk_mul, pow_one]
  rw [← Localization.mk_one, Localization.mk_eq_mk_iff]
  apply Localization.r_of_eq
  simp only [OneMemClass.coe_one, Submonoid.coe_mul, mul_one, one_mul]
  ring

private abbrev lineGrading (R : Type*) [CommRing R] :=
  MvPolynomial.homogeneousSubmodule (Fin 2) R

noncomputable local instance {R : Type*} [CommRing R] :
    GradedAlgebra (lineGrading R) := MvPolynomial.gradedAlgebra

private theorem coefficientMapSurjective (R : Type*) [CommRing R] :
    Function.Surjective (algebraMap R (lineGrading R 0)) := by
  rintro ⟨x, hx⟩
  change x ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R 0 at hx
  rw [MvPolynomial.homogeneousSubmodule_zero] at hx
  obtain ⟨r, hr⟩ := hx
  refine ⟨r, Subtype.ext ?_⟩
  change MvPolynomial.C r = x
  simpa [LinearMap.toSpanSingleton_apply, Algebra.smul_def, MvPolynomial.algebraMap_eq] using hr

private theorem projectiveLineGenerators (R : Type*) [CommRing R] :
    Algebra.adjoin (lineGrading R 0) (Set.range (![MvPolynomial.X 0, MvPolynomial.X 1] :
      Fin 2 → MvPolynomial (Fin 2) R)) = ⊤ := by
  apply top_unique
  intro z hzTop
  clear hzTop
  have hz : z ∈ Algebra.adjoin R (Set.range (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) R)) := by
    rw [MvPolynomial.adjoin_range_X]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem _ hp =>
    obtain ⟨i, rfl⟩ := hp
    apply Algebra.subset_adjoin
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  | algebraMap r =>
    exact Subalgebra.algebraMap_mem _ (algebraMap R (lineGrading R 0) r)
  | add _ _ _ _ hp hq => exact Subalgebra.add_mem _ hp hq
  | mul _ _ _ _ hp hq => exact Subalgebra.mul_mem _ hp hq

private theorem lineChartPolynomialGeneration (R : Type*) [CommRing R] :
    Function.Surjective
      (Polynomial.aeval (R := lineGrading R 0)
        (Away.isLocalizationElem (𝒜 := lineGrading R)
          (MvPolynomial.isHomogeneous_X (R := R) (0 : Fin 2))
          (MvPolynomial.isHomogeneous_X (R := R) (1 : Fin 2)))) := by
  rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
  exact adjoinAwayOfPair _ _ _ _ (projectiveLineGenerators R)

private theorem pairBasicOpensCover {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] (f g : A)
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1)
    (hgen : Algebra.adjoin (𝒜 0) (Set.range (![f, g] : Fin 2 → A)) = ⊤) :
    Proj.basicOpen 𝒜 f ⊔ Proj.basicOpen 𝒜 g = ⊤ := by
  have h := Proj.iSup_basicOpen_eq_top' 𝒜 (![f, g] : Fin 2 → A)
    (fun i ↦ ⟨1, by fin_cases i; exact hf; exact hg⟩) hgen
  apply le_antisymm le_top
  rw [← h]
  apply iSup_le
  intro i
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

private theorem pairChartIntersection {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    Proj.basicOpen 𝒜 f ⊓ Proj.basicOpen 𝒜 g =
      (Proj 𝒜).basicOpen (Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)) := by
  let U := Proj.basicOpen 𝒜 f
  let V := Proj.basicOpen 𝒜 g
  let b := Proj.basicOpenIsoSpec 𝒜 f hf Nat.one_pos
  let c := Proj.basicOpenIsoAway 𝒜 f hf Nat.one_pos
  let j := Proj.awayι 𝒜 f hf Nat.one_pos
  let x := c.hom (Away.isLocalizationElem hf hg)
  have hj : j.opensRange = U := Proj.opensRange_awayι _ _ _ _
  have hpre : j ⁻¹ᵁ V = PrimeSpectrum.basicOpen (Away.isLocalizationElem hf hg) :=
    Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hf Nat.one_pos hg Nat.one_pos
  have hj' : b.inv ≫ U.toSpecΓ = Spec.map c.inv := by
    apply (cancel_mono (Spec.map c.hom)).mp
    rw [Category.assoc, ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]
    change b.inv ≫ Proj.basicOpenToSpec 𝒜 f = 𝟙 _
    exact b.inv_hom_id
  have hk : j ⁻¹ᵁ (Proj 𝒜).basicOpen x = j ⁻¹ᵁ V := by
    change (b.inv ≫ U.ι) ⁻¹ᵁ _ = _
    rw [Scheme.Hom.comp_preimage, ← U.toSpecΓ_preimage_basicOpen]
    change (b.inv ≫ U.toSpecΓ) ⁻¹ᵁ PrimeSpectrum.basicOpen x = _
    rw [hj', SpecMap_preimage_basicOpen, hpre]
    congr 1
    exact c.hom_inv_id_apply _
  have hm := congrArg (j ''ᵁ ·) hk
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
    hj, inf_eq_right.mpr ((Proj 𝒜).basicOpen_le x)] at hm
  exact hm.symm

private theorem pairChartReciprocalSections {A σ : Type*} [CommRing A] [SetLike σ A]
    [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f g : A}
    (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) :
    let U := Proj.basicOpen 𝒜 f
    let V := Proj.basicOpen 𝒜 g
    let x := Proj.awayToSection 𝒜 f (Away.isLocalizationElem hf hg)
    let y := Proj.awayToSection 𝒜 g (Away.isLocalizationElem hg hf)
    (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x *
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = 1 := by
  dsimp only
  let U := Proj.basicOpen 𝒜 f
  let V := Proj.basicOpen 𝒜 g
  let W := Proj.basicOpen 𝒜 (f * g)
  have hw : W = U ⊓ V := Proj.basicOpen_mul _ _ _
  let α := (Proj 𝒜).presheaf.map (eqToHom hw).op
  apply (ConcreteCategory.bijective_of_isIso α).1
  rw [map_mul, map_one]
  have el : (Proj.awayToSection 𝒜 f ≫
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op ≫ α) =
      CommRingCat.ofHom (awayMap 𝒜 hg (rfl : f * g = f * g)) ≫ Proj.awayToSection 𝒜 (f * g) := by
    rw [← Functor.map_comp]
    exact (Proj.awayMap_awayToSection 𝒜 hg rfl).symm
  have er : (Proj.awayToSection 𝒜 g ≫
      (Proj 𝒜).presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op ≫ α) =
      CommRingCat.ofHom (awayMap 𝒜 hf (mul_comm f g)) ≫ Proj.awayToSection 𝒜 (f * g) := by
    rw [← Functor.map_comp]
    exact (Proj.awayMap_awayToSection 𝒜 hf (mul_comm f g)).symm
  change (Proj.awayToSection 𝒜 f ≫ _ ≫ α) _ *
    (Proj.awayToSection 𝒜 g ≫ _ ≫ α) _ = _
  rw [el, er]
  change Proj.awayToSection 𝒜 (f * g) (awayMap 𝒜 hg rfl (Away.isLocalizationElem hf hg)) *
    Proj.awayToSection 𝒜 (f * g) (awayMap 𝒜 hf (mul_comm f g) (Away.isLocalizationElem hg hf)) = _
  rw [← map_mul, awayCoordinatesReciprocal hf hg, map_one]

private noncomputable def relativeLine (R : CommRingCat) : Scheme := Proj (lineGrading R)

private noncomputable def relativeLineMap (R : CommRingCat) : relativeLine R ⟶ Spec R :=
  Proj.toSpecZero (lineGrading R) ≫
    Spec.map (CommRingCat.ofHom (algebraMap R (lineGrading R 0)))

private noncomputable def relativeLineChart (R : CommRingCat) (i : Fin 2) :
    (relativeLine R).Opens :=
  Proj.basicOpen (lineGrading R) (MvPolynomial.X i)

private noncomputable def relativeLineCoordinate (R : CommRingCat) (i j : Fin 2) :
    Γ(relativeLine R, relativeLineChart R i) :=
  Proj.awayToSection (lineGrading R) (MvPolynomial.X i)
    (Away.isLocalizationElem (𝒜 := lineGrading R)
      (MvPolynomial.isHomogeneous_X R i) (MvPolynomial.isHomogeneous_X R j))

private theorem relativeLineChartScalars (R : CommRingCat) (i : Fin 2) :
    (Scheme.ΓSpecIso R).inv ≫ (relativeLineMap R).appTop ≫
      (relativeLine R).presheaf.map (homOfLE (le_top : relativeLineChart R i ≤ ⊤)).op =
    CommRingCat.ofHom (algebraMap R (lineGrading R 0)) ≫
      CommRingCat.ofHom (fromZeroRingHom (lineGrading R) (Submonoid.powers (MvPolynomial.X i))) ≫
      Proj.awayToSection (lineGrading R) (MvPolynomial.X i) := by
  let U := relativeLineChart R i
  let a := CommRingCat.ofHom (algebraMap R (lineGrading R 0))
  let c := CommRingCat.ofHom (fromZeroRingHom (lineGrading R) (Submonoid.powers (MvPolynomial.X i)))
  let s := Proj.awayToSection (lineGrading R) (MvPolynomial.X i)
  let b := Proj.basicOpenIsoSpec (lineGrading R) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X R i) Nat.one_pos
  have e : U.ι ≫ relativeLineMap R = U.toSpecΓ ≫ Spec.map (a ≫ c ≫ s) := by
    apply (cancel_epi b.inv).mp
    have el : b.inv ≫ U.ι ≫ relativeLineMap R = Spec.map c ≫ Spec.map a :=
      (Category.assoc _ _ _).symm.trans
        (Proj.awayι_toSpecZero_assoc (lineGrading R) (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X R i) Nat.one_pos (Spec.map a))
    have eb : b.inv ≫ U.toSpecΓ ≫ Spec.map s = 𝟙 _ := b.inv_hom_id
    calc
      _ = Spec.map c ≫ Spec.map a := el
      _ = _ := by
        erw [Spec.map_comp a (c ≫ s), Spec.map_comp c s, Category.assoc (Spec.map s),
          ← Category.assoc U.toSpecΓ, ← Category.assoc b.inv, eb, Category.id_comp]
  have ht := congrArg Scheme.Hom.appTop e
  simp only [Scheme.Hom.comp_appTop, Scheme.Opens.toSpecΓ_appTop] at ht
  have he := congrArg (fun k ↦ (Scheme.ΓSpecIso R).inv ≫ k ≫ U.topIso.hom) ht
  have hι : U.ι.appTop ≫ U.topIso.hom =
      (relativeLine R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
    erw [Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom, ← Functor.map_comp]
    rfl
  simpa only [Category.assoc, ← Scheme.ΓSpecIso_inv_naturality_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, hι] using! he

private theorem relativeLineChartGenerated (R : CommRingCat) :
    let U := relativeLineChart R 0
    let a := (Scheme.ΓSpecIso R).inv ≫ (relativeLineMap R).appTop ≫
      (relativeLine R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
    letI := a.hom.toAlgebra
    Function.Surjective (Polynomial.aeval (R := R) (relativeLineCoordinate R 0 1)) := by
  dsimp only
  let c := algebraMap R (lineGrading R 0)
  let z := Away.isLocalizationElem (𝒜 := lineGrading R)
    (MvPolynomial.isHomogeneous_X R (0 : Fin 2)) (MvPolynomial.isHomogeneous_X R (1 : Fin 2))
  let s := (Proj.basicOpenIsoAway (lineGrading R) (MvPolynomial.X 0)
    (MvPolynomial.isHomogeneous_X R 0) Nat.one_pos).hom
  intro x
  obtain ⟨y, rfl⟩ := (ConcreteCategory.bijective_of_isIso s).2 x
  obtain ⟨p, rfl⟩ := lineChartPolynomialGeneration R y
  obtain ⟨q, rfl⟩ := Polynomial.map_surjective c (coefficientMapSurjective R) p
  refine ⟨q, ?_⟩
  simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
  change _ = s.hom _
  rw [Polynomial.hom_eval₂]
  change Polynomial.eval₂ _ (s z) q = Polynomial.eval₂ _ (s z) q
  rw [relativeLineChartScalars]
  rfl


private theorem pushoutPolynomial {K R L Q : CommRingCat} (a : K ⟶ L)
    (b : K ⟶ R) (r : L ⟶ Q) (s : R ⟶ Q)
    (h : IsPushout a b r s) (x : L)
    (hx : letI := a.hom.toAlgebra
      Function.Surjective (Polynomial.aeval (R := K) x)) :
    letI := s.hom.toAlgebra
    Function.Surjective (Polynomial.aeval (R := R) (r x)) := by
  letI := a.hom.toAlgebra
  letI := s.hom.toAlgebra
  let C := (Polynomial.aeval (R := R) (r x)).range
  have hr (l : L) : r l ∈ C := by
    obtain ⟨p,rfl⟩ := hx l
    refine ⟨p.map b.hom, ?_⟩
    change Polynomial.aeval (R := R) (r x) (p.map b.hom) = _
    simp only [Polynomial.aeval_def, Polynomial.eval₂_map]
    change _ = r.hom _
    rw [Polynomial.hom_eval₂]
    have hcomm : (algebraMap R Q).comp b.hom = r.hom.comp (algebraMap K L) :=
      congrArg CommRingCat.Hom.hom h.w.symm
    rw [hcomm]
    <;> rfl
  let c : CommRingCat.of C ⟶ Q := CommRingCat.ofHom C.val.toRingHom
  let r' : L ⟶ CommRingCat.of C := CommRingCat.ofHom (r.hom.codRestrict C hr)
  let s' : R ⟶ CommRingCat.of C := CommRingCat.ofHom (algebraMap R C)
  have hr' : r' ≫ c = r := rfl
  have hs' : s' ≫ c = s := rfl
  have e : a ≫ r' = b ≫ s' := by
    ext k
    exact congrArg (fun z : K ⟶ Q ↦ z k) h.w
  let d := h.desc r' s' e
  have hd : d ≫ c = 𝟙 Q := by
    apply h.hom_ext
    · rw [← Category.assoc, show r ≫ d = r' from h.inl_desc .., hr', Category.comp_id]
    · rw [← Category.assoc, show s ≫ d = s' from h.inr_desc .., hs', Category.comp_id]
  intro q
  have eq : (d q : Q) = q := congrArg (fun z : Q ⟶ Q ↦ z q) hd
  exact eq ▸ (d q).2

private theorem polynomialBaseChange {K R : CommRingCat} {A : Scheme}
    (u : A ⟶ Spec K) (q : Spec R ⟶ Spec K) (U : A.Opens) (hU : IsAffineOpen U)
    (x : Γ(A,U)) (hx : letI := sectionsAlgebra u U
      Function.Surjective (Polynomial.aeval (R := K) x)) :
    letI := sectionsAlgebra (pullback.snd u q) (pullback.fst u q ⁻¹ᵁ U)
    Function.Surjective (Polynomial.aeval (R := R) ((pullback.fst u q).app U x)) := by
  let p := pullback.fst u q
  let W := p ⁻¹ᵁ U
  let c := W.ι ≫ pullback.snd u q
  let α := Scheme.ΓSpecIso K
  let β := Scheme.ΓSpecIso R
  let f := α.inv ≫ (U.ι ≫ u).appTop ≫ U.topIso.hom
  let b := α.inv ≫ q.appTop ≫ β.hom
  haveI : IsAffine U.toScheme := hU
  have hpb : IsPullback (p ∣_ U) c (U.ι ≫ u) q :=
    ((isPullback_morphismRestrict p U).flip.paste_horiz (IsPullback.of_hasPullback u q).flip).flip
  have h := isPushout_appTop_of_isPullback hpb
  have hres : (p ∣_ U).appTop ≫ W.topIso.hom = U.topIso.hom ≫ p.app U := by
    have h := (arrowResLEAppIso p U W le_rfl).hom.w
    change U.topIso.hom ≫ p.appLE U (p ⁻¹ᵁ U) le_rfl =
      (p.resLE U (p ⁻¹ᵁ U) le_rfl).appTop ≫ (p ⁻¹ᵁ U).topIso.hom at h
    rw [Scheme.Hom.resLE_eq_morphismRestrict, Scheme.Hom.appLE_eq_app] at h
    exact h.symm
  have g : IsPushout (sectionsFromBase u U) b (p.app U)
      (sectionsFromBase (pullback.snd u q) W) := by
    rw [sectionsFromBase_eq, sectionsFromBase_eq]
    refine h.of_iso α U.topIso β W.topIso ?_ ?_ hres ?_
    · exact (α.hom_inv_id_assoc _).symm
    · simp only [b, Iso.hom_inv_id_assoc]
    · exact (β.hom_inv_id_assoc _).symm
  exact pushoutPolynomial _ _ _ _ g x hx


private theorem connectedOverCharts {K R : CommRingCat} [IsNoetherianRing R]
    {L A : Scheme} (p : L ⟶ Spec K) [IsProper p] (q : Spec R ⟶ Spec K)
    [IrreducibleSpace A] (v : A ⟶ pullback p q) [IsIntegralHom v]
    (s : Spec R ⟶ A) (hs : s ≫ v ≫ pullback.snd _ _ = 𝟙 _)
    (t : Spec R) (ht : IsClosed ({t} : Set (Spec R)))
    (U V : L.Opens) (hcover : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (x : Γ(L, U)) (y : Γ(L, V))
    (hx : U ⊓ V = L.basicOpen x) (hy : U ⊓ V = L.basicOpen y)
    (hxy : L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x *
      L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = 1)
    (hgen : letI := sectionsAlgebra p U
      Function.Surjective (Polynomial.aeval (R := K) x)) :
    PreconnectedSpace ((v ≫ pullback.snd _ _) ⁻¹' ({t} : Set (Spec R))) := by
  let B := pullback p q
  let a := pullback.fst p q
  let u := pullback.snd p q
  haveI : IsAffineHom q := isAffineHom_of_isAffine q
  haveI : IsAffineHom a := 
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback p q).flip (inferInstanceAs (IsAffineHom q))
  refine preconnectedOfLiftingFirstThickening (v ≫ pullback.snd _ _) s hs t ht ?_
  intro e he
  let U' := a ⁻¹ᵁ U
  let V' := a ⁻¹ᵁ V
  refine liftIdempotentIntegral v u t.asIdeal U' V' ?_ (hU.preimage a) (hV.preimage a)
    (a.app U x) (a.app V y) ?_ ?_ ?_ ?_ e he
  · change a ⁻¹ᵁ (U ⊔ V) = ⊤
    rw [hcover, Scheme.Hom.preimage_top]
  · change a ⁻¹ᵁ (U ⊓ V) = _
    rw [hx, Scheme.preimage_basicOpen]
  · change a ⁻¹ᵁ (U ⊓ V) = _
    rw [hy, Scheme.preimage_basicOpen]
  · have hl : L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op ≫ a.app (U ⊓ V) =
        a.app U ≫ B.presheaf.map (homOfLE (inf_le_left : U' ⊓ V' ≤ U')).op :=
      a.naturality (homOfLE (inf_le_left : U ⊓ V ≤ U)).op
    have hr : L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op ≫ a.app (U ⊓ V) =
        a.app V ≫ B.presheaf.map (homOfLE (inf_le_right : U' ⊓ V' ≤ V')).op :=
      a.naturality (homOfLE (inf_le_right : U ⊓ V ≤ V)).op
    change ((a.app U ≫ B.presheaf.map _ ) x) * ((a.app V ≫ B.presheaf.map _) y) = _
    rw [← hl, ← hr]
    change a.app (U ⊓ V) _ * a.app (U ⊓ V) _ = 1
    rw [← map_mul]
    exact (congrArg (fun z : Γ(L, U ⊓ V) ↦ a.app (U ⊓ V) z) hxy).trans (map_one _)
  · exact polynomialBaseChange p q U hU x hgen

private theorem lineConnected {R : CommRingCat} [IsNoetherianRing R]
    (q : Spec R ⟶ complexSpec) {A : Scheme} [IrreducibleSpace A]
    (v : A ⟶ pullback (projectiveSpaceToComplexSpec 1) q) [IsIntegralHom v]
    (s : Spec R ⟶ A) (hs : s ≫ v ≫ pullback.snd _ _ = 𝟙 _)
    (t : Spec R) (ht : IsClosed ({t} : Set (Spec R))) :
    PreconnectedSpace ((v ≫ pullback.snd _ _) ⁻¹' ({t} : Set (Spec R))) := by
  haveI := projectiveSpaceProper 1
  let K := CommRingCat.of ℂ
  let L := projectiveSpace 1
  let p := projectiveSpaceToComplexSpec 1
  let B := pullback p q
  let a := pullback.fst p q
  let u := pullback.snd p q
  let U := relativeLineChart K 0
  let V := relativeLineChart K 1
  let x := relativeLineCoordinate K 0 1
  let y := relativeLineCoordinate K 1 0
  let f : MvPolynomial (Fin 2) K := MvPolynomial.X 0
  let g : MvPolynomial (Fin 2) K := MvPolynomial.X 1
  have hf : f ∈ lineGrading K 1 := MvPolynomial.isHomogeneous_X K 0
  have hg : g ∈ lineGrading K 1 := MvPolynomial.isHomogeneous_X K 1
  have hcover : U ⊔ V = ⊤ := pairBasicOpensCover f g hf hg (projectiveLineGenerators K)
  have hU : IsAffineOpen U := Proj.isAffineOpen_basicOpen _ _ hf Nat.one_pos
  have hV : IsAffineOpen V := Proj.isAffineOpen_basicOpen _ _ hg Nat.one_pos
  have hx : U ⊓ V = L.basicOpen x := pairChartIntersection hf hg
  have hy : U ⊓ V = L.basicOpen y := (inf_comm U V).trans (pairChartIntersection hg hf)
  have hxy : L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op x *
      L.presheaf.map (homOfLE (inf_le_right : U ⊓ V ≤ V)).op y = 1 :=
    pairChartReciprocalSections hf hg
  exact connectedOverCharts (projectiveSpaceToComplexSpec 1) q v s hs t ht
    U V hcover hU hV x y hx hy hxy (relativeLineChartGenerated K)

private theorem irreducibleOfDenseRange {A B : Scheme} (a : A ⟶ B) [IrreducibleSpace A]
    (ha : DenseRange a) : IrreducibleSpace B := by
  apply (irreducibleSpace_def _).mpr
  have h := ((IrreducibleSpace.isIrreducible_univ A).image a a.continuous.continuousOn).closure
  rwa [Set.image_univ, ha.closure_range] at h

private theorem selfPullbackIrreducible {X Y : Scheme} (p : Y ⟶ complexSpec) (f : X ⟶ Y)
    [IsIntegral X] [Smooth p] [Smooth f]
    (h : ∀ y : Y, IsClosed ({y} : Set Y) → IrreducibleSpace (f.fiber y)) :
    IrreducibleSpace (↥(pullback f f : Scheme)) := by
  let u := pullback.snd f f
  haveI : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace (f ≫ p)
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  have hF (x : X) (hx : IsClosed ({x} : Set X)) : IrreducibleSpace (u.fiber x) := by
    have hy : IsClosed ({f x} : Set Y) := f.closePoints_subset_preimage_closedPoints hx
    have isoBase {A : Scheme} (b : A ⟶ complexSpec) [LocallyOfFiniteType b]
        (z : A) (hz : IsClosed ({z} : Set A)) : IsIso (A.fromSpecResidueField z ≫ b) := by
      rw [← SpecMap_residueFieldIsoBase_inv b z hz]
      infer_instance
    haveI := isoBase p (f x) hy
    haveI : IsIso (Spec.map (f.residueFieldMap x) ≫ Y.fromSpecResidueField (f x) ≫ p) := by
      rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField_assoc]
      exact isoBase (f ≫ p) x hx
    haveI : IsIso (Spec.map (f.residueFieldMap x)) :=
      IsIso.of_isIso_comp_right _ (Y.fromSpecResidueField (f x) ≫ p)
    let pb := IsPullback.of_hasPullback f f
    let a : u.fiber x ⟶ f.fiber (f x) := pullback.map _ _ _ _
      (pullback.fst f f) (Spec.map (f.residueFieldMap x)) f pb.w.symm (by simp)
    have sq : IsPullback a (u.fiberToSpecResidueField x)
        (f.fiberToSpecResidueField (f x)) (Spec.map (f.residueFieldMap x)) :=
      isPullback_fiberToSpecResidueField_of_isPullback pb x
    haveI : IsIso a := sq.isIso_fst_of_isIso
    exact a.homeomorph.irreducibleSpace_iff.mpr (h (f x) hy)
  have hOpen : IsOpenMap u := (pullback.snd f f).isOpenMap
  haveI : PreirreducibleSpace (↥(pullback f f : Scheme)) := by
    apply PreirreducibleSpace.of_forall_nonempty_inter
    intro U V hU hV hUn hVn
    obtain ⟨x, ⟨hxU, hxV⟩, hx⟩ :=
      nonempty_inter_closedPoints
        (nonempty_preirreducible_inter (hOpen U hU) (hOpen V hV)
          (hUn.image u) (hVn.image u))
        ((hOpen U hU).inter (hOpen V hV)).isLocallyClosed
    have hn (S : Set (↥(pullback f f : Scheme))) (hxS : x ∈ u '' S) :
        (u.fiberι x ⁻¹' S).Nonempty := by
      obtain ⟨z, hz, hzx⟩ := hxS
      refine ⟨(u.fiberHomeo x).symm ⟨z, hzx⟩, ?_⟩
      simpa only [Set.mem_preimage, Scheme.Hom.fiberι_fiberHomeo_symm] using hz
    haveI := hF x hx
    obtain ⟨z, hzU, hzV⟩ := nonempty_preirreducible_inter
      (hU.preimage (u.fiberι x).continuous) (hV.preimage (u.fiberι x).continuous)
      (hn U hxU) (hn V hxV)
    exact ⟨u.fiberι x z, hzU, hzV⟩
  exact ⟨⟨pullback.diagonal f (Nonempty.some inferInstance)⟩⟩


private theorem graphClosureOverOpen {X P Z : Scheme} (i : X ⟶ P) (p : P ⟶ Z)
    [IsSeparated p] [IsOpenImmersion (i ≫ p)] :
    closure (Set.range i) ∩ p ⁻¹' Set.range (i ≫ p) ⊆ Set.range i := by
  let j := i ≫ p
  let Q := pullback p j
  let a : Q ⟶ P := pullback.fst p j
  let b : Q ⟶ X := pullback.snd p j
  let s : X ⟶ Q := pullback.lift i (𝟙 _) (by simp [j])
  haveI : IsOpenImmersion a := inferInstanceAs (IsOpenImmersion (pullback.fst p j))
  haveI : IsSeparated b := inferInstanceAs (IsSeparated (pullback.snd p j))
  have hsa : s ≫ a = i := pullback.lift_fst ..
  have hsb : s ≫ b = 𝟙 _ := pullback.lift_snd ..
  haveI : IsClosedImmersion (s ≫ b) := hsb.symm ▸ inferInstanceAs (IsClosedImmersion (𝟙 X))
  haveI : IsClosedImmersion s := IsClosedImmersion.of_comp s b
  have har : Set.range a = p ⁻¹' Set.range j := Scheme.Pullback.range_fst p j
  have hsimage : Set.range i = a '' Set.range s := by
    rw [← hsa]
    exact Set.range_comp a s
  have hpre : a ⁻¹' Set.range i = Set.range s := by
    rw [hsimage, Set.preimage_image_eq _ a.isOpenEmbedding.injective]
  rintro z ⟨hz, hzad⟩
  obtain ⟨w, rfl⟩ := har.symm ▸ hzad
  have hw : w ∈ closure (a ⁻¹' Set.range i) := by
    rw [← a.isOpenMap.preimage_closure_eq_closure_preimage a.continuous]
    exact hz
  rw [hpre, s.isClosedEmbedding.isClosed_range.closure_eq] at hw
  rw [hsimage]
  exact ⟨w, hw, rfl⟩

private theorem graphImageLiftOverOpen {X P Z : Scheme} (i : X ⟶ P) (p : P ⟶ Z)
    [IsSeparated p] [IsOpenImmersion (i ≫ p)] [QuasiCompact i] :
    (i.imageι ≫ p) ⁻¹' Set.range (i ≫ p) = Set.range i.toImage := by
  ext z
  constructor
  · intro hz
    have hmem : i.imageι z ∈ closure (Set.range i) := by
      rw [← i.support_ker]
      rw [← i.ker.range_subschemeι]
      exact Set.mem_range_self z
    obtain ⟨x, hx⟩ := graphClosureOverOpen i p ⟨hmem, hz⟩
    refine ⟨x, i.imageι.isClosedEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, Scheme.Hom.toImage_imageι, hx]
  · rintro ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    change p (i x) = p (i.imageι (i.toImage x))
    exact congrArg p (congrArg (fun a : X ⟶ P ↦ a x) i.toImage_imageι).symm

private theorem graphImageProperSurjective {X P Z : Scheme} (i : X ⟶ P) (p : P ⟶ Z)
    [IsProper p] [IsDominant (i ≫ p)] [QuasiCompact i] :
    IsProper (i.imageι ≫ p) ∧ Surjective (i.imageι ≫ p) := by
  haveI : IsProper (i.imageι ≫ p) := inferInstance
  haveI : IsDominant (i.imageι ≫ p) := by
    haveI : IsDominant (i.toImage ≫ i.imageι ≫ p) := by
      rwa [← Category.assoc, i.toImage_imageι]
    exact IsDominant.of_comp i.toImage _
  exact ⟨inferInstance, surjective_of_isDominant_of_isClosed_range _
    (i.imageι ≫ p).isClosedMap.isClosed_range⟩

/- A proper model having a quasi-finite pencil at an open and closed part of a fiber
   retains this part in the normalization of the pencil. The fiber inclusion after
   normalization is open because the normalization map is locally an isomorphism there. -/
private theorem fiberImageOpenAtQuasiFinite {A L B : Scheme} (v : A ⟶ L)
    (b : L ⟶ B) [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (y : B) (D : A.Opens) (hq : ∀ a ∈ D, (v ≫ b) a = y → v.QuasiFiniteAt a) :
    IsOpen (Subtype.val ⁻¹' (v.toNormalization '' ((D : Set A) ∩ (v ≫ b) ⁻¹' {y})) :
      Set ((v.fromNormalization ≫ b) ⁻¹' ({y} : Set B))) := by
  let n := v.toNormalization
  let t := v.fromNormalization ≫ b
  have hn : n ≫ t = v ≫ b := by simp [n, t, ← Category.assoc]
  let F := t ⁻¹' ({y} : Set B)
  let S : Set F := Subtype.val ⁻¹' (n '' ((D : Set A) ∩ (v ≫ b) ⁻¹' {y}))
  change IsOpen S
  apply isOpen_iff_forall_mem_open.mpr
  rintro z ⟨a, ⟨ha, hay⟩, haz⟩
  obtain ⟨V, hV, hi⟩ := v.exists_mem_and_isIso_morphismRestrict_toNormalization a (hq a ha hay)
  let W := n ⁻¹ᵁ V
  let k := n ∣_ V
  haveI : IsIso k := hi
  have hk (p : W) : (V.ι) (k p) = n (W.ι p) :=
    congrArg (fun f : W.toScheme ⟶ v.normalization ↦ f p) (morphismRestrict_ι n V)
  let U : Set v.normalization := (k ≫ V.ι) '' (W.ι ⁻¹' (D : Set A))
  have hU : IsOpen U := (k ≫ V.ι).isOpenMap _ (D.isOpen.preimage W.ι.continuous)
  refine ⟨Subtype.val ⁻¹' U, ?_, hU.preimage continuous_subtype_val, ?_⟩
  · intro w hw
    obtain ⟨p, hp, he⟩ := hw
    refine ⟨W.ι p, ⟨hp, ?_⟩, (hk p).symm.trans he⟩
    change (v ≫ b) (W.ι p) = y
    rw [← hn, Scheme.Hom.comp_apply, ← hk p]
    exact (congrArg t he).trans w.2
  · refine ⟨⟨a, hV⟩, ha, ?_⟩
    exact (hk _).trans haz

private theorem normalizationCategoricalFiberSurjective {A L B : Scheme} (v : A ⟶ L)
    (b : L ⟶ B) [IsProper v] (y : B) (p : A) (hp : (v ≫ b) p = y)
    (D : A.Opens) (hpp : p ∈ D)
    (hq : ∀ a ∈ D, (v ≫ b) a = y → v.QuasiFiniteAt a)
    (hc : IsClosed ((D : Set A) ∩ (v ≫ b) ⁻¹' ({y} : Set B)))
    [PreconnectedSpace ((v.fromNormalization ≫ b) ⁻¹' ({y} : Set B))] :
    (v ≫ b) ⁻¹' ({y} : Set B) ⊆ D := by
  let n := v.toNormalization
  let t := v.fromNormalization ≫ b
  have hn : n ≫ t = v ≫ b := by simp [n, t, ← Category.assoc]
  haveI : IsProper n := by
    haveI : IsProper (n ≫ v.fromNormalization) := v.toNormalization_fromNormalization.symm ▸ ‹_›
    exact IsProper.of_comp n v.fromNormalization
  let F := t ⁻¹' ({y} : Set B)
  let S : Set F := Subtype.val ⁻¹' (n '' ((D : Set A) ∩ (v ≫ b) ⁻¹' {y}))
  have hS : IsClopen S := ⟨(n.isClosedMap _ hc).preimage continuous_subtype_val,
    fiberImageOpenAtQuasiFinite v b y D hq⟩
  have hne : S.Nonempty := by
    refine ⟨⟨n p, ?_⟩, p, ⟨hpp, hp⟩, rfl⟩
    change t (n p) = y
    rwa [← Scheme.Hom.comp_apply, hn]
  have hu := hS.eq_univ hne
  intro a ha
  have hy : n a ∈ F := by
    change t (n a) = y
    rwa [← Scheme.Hom.comp_apply, hn]
  obtain ⟨a', ⟨ha'D, ha'y⟩, ha'⟩ := Set.eq_univ_iff_forall.mp hu ⟨n a, hy⟩
  obtain ⟨V, hV, hi⟩ := v.exists_mem_and_isIso_morphismRestrict_toNormalization a'
    (hq a' ha'D ha'y)
  let W := n ⁻¹ᵁ V
  let k := n ∣_ V
  haveI : IsIso k := hi
  have hk (q : W) : V.ι (k q) = n (W.ι q) :=
    congrArg (fun f : W.toScheme ⟶ v.normalization ↦ f q) (morphismRestrict_ι n V)
  change n a' = n a at ha'
  have haV : n a ∈ V := ha' ▸ hV
  let p₁ : W := ⟨a', hV⟩
  let p₂ : W := ⟨a, haV⟩
  have he : p₁ = p₂ := by
    apply k.homeomorph.injective
    apply V.ι.isOpenEmbedding.injective
    change V.ι (k p₁) = V.ι (k p₂)
    rw [hk p₁, hk p₂]
    exact ha'
  have h : a' = a := congrArg (fun q : W ↦ q.1) he
  exact h ▸ ha'D



private theorem preirrRight {X Y Z U : Scheme} (f : X ⟶ Y) (g : Z ⟶ Y) (k : U ⟶ Z)
    [IsOpenImmersion k] [PreirreducibleSpace (↥(pullback f g : Scheme))] :
    PreirreducibleSpace (↥(pullback f (k ≫ g) : Scheme)) := by
  let e := pullbackLeftPullbackSndIso f g k
  exact (e.inv ≫ pullback.fst (pullback.snd f g) k).isOpenEmbedding.preirreducibleSpace

private theorem selfOpenSquare {X Y U : Scheme} (f : X ⟶ Y) (k : U ⟶ X)
    [IsOpenImmersion k] [Nonempty U] [IrreducibleSpace (↥(pullback f f : Scheme))] :
    IrreducibleSpace (↥(pullback (k ≫ f) (k ≫ f) : Scheme)) := by
  haveI := preirrRight f f k
  haveI : PreirreducibleSpace (↥(pullback (k ≫ f) f : Scheme)) :=
    (pullbackSymmetry (k ≫ f) f).hom.isOpenEmbedding.preirreducibleSpace
  haveI := preirrRight (k ≫ f) f k
  exact ⟨⟨pullback.diagonal (k ≫ f) (Nonempty.some inferInstance)⟩⟩

private theorem denseSquare {X Z Y : Scheme}
    (j : X ⟶ Z) (g : Z ⟶ Y)
    [IsDominant j] [Smooth (j ≫ g)]
    [IrreducibleSpace (↥(pullback (j ≫ g) (j ≫ g) : Scheme))] :
    IrreducibleSpace (↥(pullback g (j ≫ g) : Scheme)) := by
  let f := j ≫ g
  let a : pullback f f ⟶ pullback g f :=
    pullback.map f f g f j (𝟙 _) (𝟙 _) (by simp [f]) (by simp)
  apply irreducibleOfDenseRange a
  have e : Set.range a = pullback.fst g f ⁻¹' Set.range j := by
    change Set.range (pullback.map f f g f j (𝟙 _) (𝟙 _) _ _) = _
    rw [Scheme.Pullback.range_map]
    simp
  change Dense (Set.range a)
  rw [e, dense_iff_inter_open]
  intro U hU hn
  let v := pullback.fst g f
  have hd : DenseRange j := j.denseRange
  obtain ⟨z, hz, hzj⟩ := (dense_iff_inter_open.mp hd) (v '' U)
    ((pullback.fst g f).isOpenMap U hU) (hn.image v)
  obtain ⟨w, hw, hwe⟩ := hz
  refine ⟨w, hw, ?_⟩
  change v w ∈ Set.range j
  rwa [hwe]


private theorem lineBaseSection {Y N : Scheme} (p : Y ⟶ complexSpec)
    (v : N ⟶ pullback (projectiveSpaceToComplexSpec 1) p) [IsIntegralHom v]
    {R : CommRingCat} [IsNoetherianRing R] (d : Spec R ⟶ N)
    [IsDominant d] [Smooth (d ≫ v ≫ pullback.snd _ _)]
    (hirr : let h := d ≫ v ≫ pullback.snd _ _
      IrreducibleSpace (↥(pullback h h : Scheme)))
    (t : Spec R) (ht : IsClosed ({t} : Set (Spec R))) :
    let g := v ≫ pullback.snd _ _
    PreconnectedSpace (g ⁻¹' ({g (d t)} : Set Y)) := by
  let l := projectiveSpaceToComplexSpec 1
  let b := pullback.snd l p
  let g := v ≫ b
  let h := d ≫ g
  let q := h ≫ p
  let a := pullback.fst g h
  let u := pullback.snd g h
  let r := pullback.snd l q
  let c : pullback l q ⟶ pullback l p := pullback.lift (pullback.fst l q) (r ≫ h) (by
    rw [Category.assoc]; exact pullback.condition)
  have cb : c ≫ b = r ≫ h := pullback.lift_snd ..
  have H : IsPullback c r b h := by
    refine IsPullback.of_right ?_ cb (IsPullback.of_hasPullback l p)
    rw [show c ≫ pullback.fst l p = pullback.fst l q from pullback.lift_fst ..]
    exact IsPullback.of_hasPullback l q
  have av : (a ≫ v) ≫ b = u ≫ h := by rw [Category.assoc]; exact pullback.condition
  let w := H.lift (a ≫ v) u av
  have wc : w ≫ c = a ≫ v := H.lift_fst ..
  have wr : w ≫ r = u := H.lift_snd ..
  have G : IsPullback a w v c := by
    apply IsPullback.of_bot _ wc.symm H
    rw [wr]
    exact IsPullback.of_hasPullback g h
  haveI : IsIntegralHom w := MorphismProperty.of_isPullback G inferInstance
  haveI : IrreducibleSpace (↥(pullback h h : Scheme)) := hirr
  haveI : IrreducibleSpace (↥(pullback g h : Scheme)) := denseSquare d g
  let s : Spec R ⟶ pullback g h := pullback.lift d (𝟙 _) (by simp [h])
  have hs : s ≫ w ≫ r = 𝟙 _ := by rw [wr]; exact pullback.lift_snd ..
  have hh : PreconnectedSpace (u ⁻¹' ({t} : Set (Spec R))) := by
    rw [← wr]
    exact lineConnected q w s hs t ht
  let y := g (d t)
  have hmap (z : ↥(pullback g h : Scheme)) : g (a z) = h (u z) :=
    congrArg (fun k : pullback g h ⟶ Y ↦ k z) pullback.condition
  let m : (u ⁻¹' ({t} : Set (Spec R))) → (g ⁻¹' ({y} : Set Y)) :=
    fun z ↦ ⟨a z, (hmap z).trans (congrArg h z.property)⟩
  have hm : Function.Surjective m := by
    intro z
    obtain ⟨w, hwa, hwu⟩ := Scheme.Pullback.exists_preimage_pullback
      (f := g) (g := h) z t z.property
    exact ⟨⟨w, hwu⟩, Subtype.ext hwa⟩
  exact hm.denseRange.preconnectedSpace ((a.continuous.comp continuous_subtype_val).subtype_mk _)

private theorem dominantOpen {W X : Scheme} (k : W ⟶ X)
    [IsOpenImmersion k] [PreirreducibleSpace X] (w : W) : IsDominant k :=
  ⟨k.isOpenEmbedding.isOpen_range.dense ⟨k w, w, rfl⟩⟩

private theorem preconnOfDenseOpen {X Y N W : Scheme} (p : Y ⟶ complexSpec)
    (f : X ⟶ Y) [Smooth p] [Smooth f] [IrreducibleSpace (↥(pullback f f : Scheme))]
    [IsIntegral X] (k : W ⟶ X) [IsOpenImmersion k]
    (v : N ⟶ pullback (projectiveSpaceToComplexSpec 1) p) [IsIntegralHom v]
    (d : W ⟶ N) [IsDominant d] (hd : d ≫ v ≫ pullback.snd _ _ = k ≫ f)
    (y : Y) (hy : IsClosed ({y} : Set Y)) (w : W) (hw : f (k w) = y) :
    PreconnectedSpace ((v ≫ pullback.snd _ _) ⁻¹' ({y} : Set Y)) := by
  obtain ⟨a,t,ht⟩ := W.affineCover.exists_eq w
  let U := W.affineCover.X a
  let R := Γ(U, ⊤)
  let i : Spec R ⟶ W := U.isoSpec.inv ≫ W.affineCover.f a
  haveI : PreirreducibleSpace W := k.isOpenEmbedding.preirreducibleSpace
  obtain ⟨s,hs⟩ := U.isoSpec.inv.homeomorph.surjective t
  have hsi : i s = w := (congrArg (W.affineCover.f a) hs).trans ht
  haveI := dominantOpen i s
  haveI : Nonempty (Spec R) := ⟨s⟩
  haveI : IsNoetherianRing R :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian (i ≫ k ≫ f ≫ p))
  haveI : JacobsonSpace (Spec R) := LocallyOfFiniteType.jacobsonSpace (i ≫ k ≫ f ≫ p)
  let g := v ≫ pullback.snd _ _
  let h := (i ≫ d) ≫ g
  have eh : h = (i ≫ k) ≫ f := by
    change (i ≫ d) ≫ v ≫ pullback.snd _ _ = _
    exact (Category.assoc i d g).trans ((congrArg (fun u : W ⟶ Y ↦ i ≫ u) hd).trans
      (Category.assoc i k f).symm)
  haveI : Smooth h := by rw [eh]; infer_instance
  have hirr : IrreducibleSpace (↥(pullback h h : Scheme)) := by
    rw [eh]
    exact selfOpenSquare f (i ≫ k)
  have hn : (h ⁻¹' ({y} : Set Y)).Nonempty := by
    refine ⟨s, ?_⟩
    change h s = y
    rw [eh, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hsi, hw]
  obtain ⟨t',ht'y,ht'⟩ := nonempty_inter_closedPoints hn (hy.preimage h.continuous).isLocallyClosed
  change g ((i ≫ d) t') = y at ht'y
  rw [← ht'y]
  exact lineBaseSection p v (i ≫ d) hirr t' ht'

private theorem quasiFiniteAtOfIsolatingOpen {A L : Scheme} (v : A ⟶ L)
    [LocallyOfFiniteType v] (a : A) (D : A.Opens) (ha : a ∈ D)
    (hD : ∀ z ∈ D, v z = v a → z = a) : v.QuasiFiniteAt a := by
  apply Scheme.Hom.quasiFiniteAt_iff_isOpen_singleton_asFiber.mpr
  have h : v.fiberι (v a) ⁻¹' (D : Set A) = {v.asFiber a} := by
    ext z
    constructor
    · intro hz
      apply (v.fiberHomeo (v a)).injective
      apply Subtype.ext
      change v.fiberι (v a) z = v.fiberι (v a) (v.asFiber a)
      rw [Scheme.Hom.fiberι_asFiber]
      exact hD _ hz ((v.fiberHomeo (v a) z).property)
    · rintro (rfl : z = v.asFiber a)
      change v.fiberι (v a) (v.asFiber a) ∈ D
      rwa [Scheme.Hom.fiberι_asFiber]
  rw [← h]
  exact D.isOpen.preimage (v.fiberι (v a)).continuous

private theorem isolateInFiber {T L : Scheme} (g : T ⟶ L) [LocallyQuasiFinite g] (x : T) :
    ∃ O : Set T, IsOpen O ∧ x ∈ O ∧ ∀ z ∈ O, g z = g x → z = x := by
  let S := g ⁻¹' ({g x} : Set L)
  haveI : DiscreteTopology S := (g.isDiscrete_preimage_singleton (g x)).to_subtype
  let a : S := ⟨x,rfl⟩
  obtain ⟨O,ho,he⟩ := isOpen_induced_iff.mp (isOpen_discrete ({a} : Set S))
  refine ⟨O,ho,?_,?_⟩
  · show a ∈ Subtype.val ⁻¹' O
    rw [he]
    exact rfl
  · intro z hz hzx
    have h : (⟨z,hzx⟩ : S) ∈ Subtype.val ⁻¹' O := hz
    rw [he] at h
    exact congrArg Subtype.val (show (⟨z,hzx⟩ : S) = a from h)

private theorem finiteOnPiece {T L A Y Q : Scheme} (v : A ⟶ L) [LocallyOfFiniteType v]
    (b : L ⟶ Y) (c : L ⟶ Q) (y : Y) (D : A.Opens)
    (l : T ⟶ A) [IsProper l] (hi : Function.Injective l)
    (hr : Set.range l = (D : Set A) ∩ (v ≫ b) ⁻¹' ({y} : Set Y))
    [LocallyQuasiFinite (l ≫ v ≫ c)] :
    ∀ a ∈ D, (v ≫ b) a = y → v.QuasiFiniteAt a := by
  intro a ha hay
  obtain ⟨x,rfl⟩ := show a ∈ Set.range l from hr.symm ▸ ⟨ha,hay⟩
  obtain ⟨O,ho,hx,hu⟩ := isolateInFiber (l ≫ v ≫ c) x
  let U : A.Opens := ⟨(l '' Oᶜ)ᶜ, (l.isClosedMap _ ho.isClosed_compl).isOpen_compl⟩
  apply quasiFiniteAtOfIsolatingOpen v (l x) (D ⊓ U)
  · refine ⟨ha,?_⟩
    rintro ⟨z,hz,he⟩
    exact hz ((hi he).symm ▸ hx)
  · rintro a ⟨had,hau⟩ he
    have hay' : (v ≫ b) a = y := (congrArg b he).trans hay
    obtain ⟨z,rfl⟩ := show a ∈ Set.range l from hr.symm ▸ ⟨had,hay'⟩
    exact congrArg l (hu z (by by_contra hn; exact hau ⟨z,hn,rfl⟩) (congrArg c he))

private theorem graphFiber {X Z Y W : Scheme} (p : Y ⟶ complexSpec)
    (f : X ⟶ Y) (j : X ⟶ Z) (g : Z ⟶ Y) (hfg : j ≫ g = f)
    [IsIntegral X] [NoetherianSpace X] [Smooth p] [IsSeparated p] [Smooth f]
    [IrreducibleSpace (↥(pullback f f : Scheme))] [IsOpenImmersion j] [IsDominant j] [IsProper g]
    (y : Y) (hy : IsClosed ({y} : Set Y))
    (k : W ⟶ X) [IsOpenImmersion k] (l : projectiveSpace 1 ⟶ W)
    (hl : Set.range l = (k ≫ f) ⁻¹' ({y} : Set Y))
    (hli : Function.Injective l) (hp : l ≫ k ≫ f ≫ p = projectiveSpaceToComplexSpec 1)
    (r : W ⟶ projectiveSpace 1) (hr : r ≫ projectiveSpaceToComplexSpec 1 = k ≫ f ≫ p)
    [LocallyQuasiFinite (l ≫ r)] : ConnectedSpace (g ⁻¹' ({y} : Set Y)) := by
  haveI := projectiveSpaceProper 1
  haveI := projectiveSpaceIrreducible 1
  let x : projectiveSpace 1 := Nonempty.some inferInstance
  haveI := dominantOpen k (l x)
  haveI : NoetherianSpace W := k.isEmbedding.isInducing.noetherianSpace
  let q := projectiveSpaceToComplexSpec 1
  let b := pullback.snd q p
  let c := pullback.fst q p
  let m : W ⟶ pullback q p := pullback.lift r (k ≫ f) (by rw [Category.assoc]; exact hr)
  have mb : m ≫ b = k ≫ f := pullback.lift_snd ..
  have mc : m ≫ c = r := pullback.lift_fst ..
  let π := pullback.fst g b
  let t := pullback.snd g b
  let i : W ⟶ pullback g b := pullback.lift (k ≫ j) m (by rw [Category.assoc,hfg,mb])
  have hi : i ≫ π = k ≫ j := pullback.lift_fst ..
  haveI : IsDominant (i ≫ π) := by rw [hi]; infer_instance
  haveI : IsImmersion (i ≫ π) := by rw [hi]; infer_instance
  haveI : IsImmersion i := IsImmersion.of_comp i π
  let u := i.toImage
  let a := i.imageι ≫ π
  let v := i.imageι ≫ t
  haveI : IsOpenImmersion u := inferInstanceAs (IsOpenImmersion i.toImage)
  haveI : IsDominant u := inferInstanceAs (IsDominant i.toImage)
  haveI : IsProper v := inferInstanceAs (IsProper (i.imageι ≫ pullback.snd g b))
  haveI : Surjective a := (graphImageProperSurjective i π).2
  have uv : u ≫ v = m := by
    dsimp only [u,v]
    rw [← Category.assoc,i.toImage_imageι]
    exact pullback.lift_snd ..
  have ag : a ≫ g = v ≫ b := by
    dsimp only [a,v,π,t]
    rw [Category.assoc, Category.assoc, pullback.condition]
  have hbase : u ≫ v ≫ b = k ≫ f := by rw [← Category.assoc,uv,mb]
  have hbx (z : W) : (v ≫ b) (u z) = (k ≫ f) z :=
    congrArg (fun e : W ⟶ Y ↦ e z) hbase
  have hyx : (k ≫ f) (l x) = y := show l x ∈ (k ≫ f) ⁻¹' ({y} : Set Y) from
    hl ▸ Set.mem_range_self x
  haveI : PreconnectedSpace ((v.fromNormalization ≫ b) ⁻¹' ({y} : Set Y)) := by
    apply preconnOfDenseOpen p f k v.fromNormalization (u ≫ v.toNormalization) _ y hy (l x) hyx
    rw [Category.assoc, ← Category.assoc v.toNormalization, v.toNormalization_fromNormalization]
    exact hbase
  haveI : IsProper ((l ≫ u) ≫ v ≫ b ≫ p) := by
    rw [Category.assoc, ← Category.assoc v b p, ← Category.assoc u, hbase,
      Category.assoc k, hp]
    exact projectiveSpaceProper 1
  haveI : IsProper (l ≫ u) := IsProper.of_comp _ (v ≫ b ≫ p)
  let D := u.opensRange
  have hD : Set.range (l ≫ u) = (D : Set i.image) ∩ (v ≫ b) ⁻¹' ({y} : Set Y) := by
    change Set.range (u ∘ l) = Set.range u ∩ _
    rw [Set.range_comp, hl]
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨⟨w,rfl⟩,(hbx w).trans hw⟩
    · rintro ⟨⟨w,rfl⟩,hw⟩
      exact ⟨w,(hbx w).symm.trans hw,rfl⟩
  haveI : LocallyQuasiFinite ((l ≫ u) ≫ v ≫ c) := by
    rw [Category.assoc, ← Category.assoc u, uv, mc]
    infer_instance
  have hii : Function.Injective (l ≫ u) := u.isOpenEmbedding.injective.comp hli
  have hs := normalizationCategoricalFiberSurjective v b y (u (l x))
    ((hbx _).trans hyx) D (Set.mem_range_self _) (finiteOnPiece v b c y D (l ≫ u) hii hD)
    (hD ▸ (l ≫ u).isClosedMap.isClosed_range)
  have hrange : Set.range ((l ≫ u) ≫ a) = g ⁻¹' ({y} : Set Y) := by
    change Set.range (a ∘ (l ≫ u)) = _
    rw [Set.range_comp,hD]
    have hga (z : i.image) : g (a z) = (v ≫ b) z :=
      congrArg (fun e : i.image ⟶ Y ↦ e z) ag
    ext z
    constructor
    · rintro ⟨w,⟨-,hw⟩,rfl⟩
      exact (hga _).trans hw
    · intro hz
      obtain ⟨w,rfl⟩ := a.surjective z
      have hw : (v ≫ b) w = y := (hga _).symm.trans hz
      exact ⟨w,⟨hs hw, hw⟩,rfl⟩
  rw [← hrange]
  exact isConnected_iff_connectedSpace.mp (isConnected_range ((l ≫ u) ≫ a).continuous)

private theorem properClosedFiniteOfGenericComplement {T : Type*} [TopologicalSpace T]
    [NoetherianSpace T] [QuasiSober T] (η : T) (hη : IsGenericPoint η Set.univ)
    (hpoints : ∀ x, x ≠ η → IsClosed ({x} : Set T))
    {C : Set T} (hC : IsClosed C) (hne : C ≠ Set.univ) : C.Finite := by
  obtain ⟨S, hS, hclosed, hirred, hEq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hC
  rw [hEq]
  rw [Set.sUnion_eq_biUnion]
  refine hS.biUnion ?_
  intro D hD
  have hDc := hclosed D hD
  have hDi := hirred D hD
  have hDC : D ⊆ C := by
    exact hEq.symm ▸ Set.subset_sUnion_of_mem hD
  have hηC : η ∉ C := by
    intro hm
    apply hne
    apply Set.eq_univ_of_forall
    intro x
    exact (hη.specializes (Set.mem_univ x)).mem_closed hC hm
  let ξ := hDi.genericPoint
  have hξ := hDi.isGenericPoint_genericPoint hDc
  have hξD := hξ.mem
  have hd : D = {ξ} := hξ.symm.trans
    (hpoints ξ (fun e ↦ hηC (e ▸ hDC hξD))).closure_eq
  exact hd ▸ Set.finite_singleton ξ

private noncomputable abbrev projectiveLine := Proj (lineGrading ℂ)

private noncomputable def lineGeneric : ProjectiveSpectrum (lineGrading ℂ) :=
    ⟨⊥, by rw [HomogeneousIdeal.toIdeal_bot]; exact Ideal.isPrime_bot, by
      intro h
      have hx := h (HomogeneousIdeal.mem_irrelevant_of_mem (𝒜 := lineGrading ℂ)
        Nat.zero_lt_one (MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)))
      change MvPolynomial.X _ ∈ (⊥ : HomogeneousIdeal (lineGrading ℂ)).toIdeal at hx
      rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at hx
      exact MvPolynomial.X_ne_zero _ hx⟩

private theorem lineGeneric_isGeneric : IsGenericPoint (lineGeneric : projectiveLine) Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  exact (ProjectiveSpectrum.le_iff_mem_closure _ lineGeneric x).mp
    (show lineGeneric.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)

private theorem chartPolynomialSurjective (i : Fin 2) :
    ∃ φ : Polynomial ℂ →+* Away (lineGrading ℂ) (MvPolynomial.X i), Function.Surjective φ := by
  let j : Fin 2 := if i = 0 then 1 else 0
  let q := Away.isLocalizationElem (𝒜 := lineGrading ℂ)
    (MvPolynomial.isHomogeneous_X ℂ i) (MvPolynomial.isHomogeneous_X ℂ j)
  let a := algebraMap ℂ (lineGrading ℂ 0)
  let φ := Polynomial.aeval (R := lineGrading ℂ 0) q
  have hp : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval]
    apply adjoinAwayOfPair _ _ (MvPolynomial.isHomogeneous_X ℂ i)
      (MvPolynomial.isHomogeneous_X ℂ j)
    convert projectiveLineGenerators ℂ using 1
    congr 1
    ext z
    fin_cases i <;> simp [j, Set.range, Fin.exists_fin_two, or_comm, eq_comm]
  exact ⟨φ.toRingHom.comp (Polynomial.mapRingHom a),
    hp.comp (Polynomial.map_surjective a (coefficientMapSurjective ℂ))⟩

private theorem chartPrimeIsMaximal (i : Fin 2)
    (p : PrimeSpectrum (Away (lineGrading ℂ) (MvPolynomial.X i))) (hp : p.asIdeal ≠ ⊥) :
    p.asIdeal.IsMaximal := by
  obtain ⟨φ, hφ⟩ := chartPolynomialSurjective i
  have hc : (p.asIdeal.comap φ).IsPrime := p.isPrime.comap _
  have hn : p.asIdeal.comap φ ≠ ⊥ := by
    intro h
    apply hp
    apply le_antisymm _ bot_le
    intro z hz
    obtain ⟨w, rfl⟩ := hφ z
    have hw : w ∈ p.asIdeal.comap φ := hz
    rw [h, Ideal.mem_bot] at hw
    simpa [hw]
  have hk : RingHom.ker φ ≤ p.asIdeal.comap φ := by
    intro z hz
    change φ z ∈ p.asIdeal
    rw [RingHom.mem_ker.mp hz]
    exact p.asIdeal.zero_mem
  have hm := (hc.isMaximal hn).map_of_surjective_of_ker_le hφ hk
  rwa [Ideal.map_comap_of_surjective φ hφ] at hm

private theorem lineClosedOfNeGeneric (x : projectiveLine) (hx : x ≠ lineGeneric) :
    IsClosed ({x} : Set projectiveLine) := by
  let a (i : Fin 2) := Proj.awayι (lineGrading ℂ) (MvPolynomial.X i)
    (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos
  haveI (i : Fin 2) : IsOpenImmersion (a i) := by
    change IsOpenImmersion ((Proj.basicOpenIsoSpec (lineGrading ℂ) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos).inv ≫
        (Proj.basicOpen (lineGrading ℂ) (MvPolynomial.X i)).ι)
    infer_instance
  have ha (i : Fin 2) : Set.range (a i) = Proj.basicOpen (lineGrading ℂ) (MvPolynomial.X i) :=
    congrArg SetLike.coe (Proj.opensRange_awayι (lineGrading ℂ) (MvPolynomial.X i)
      (MvPolynomial.isHomogeneous_X ℂ i) Nat.one_pos)
  have hcover : ⨆ i : Fin 2, Proj.basicOpen (lineGrading ℂ) (MvPolynomial.X i) = ⊤ := by
    apply Proj.iSup_basicOpen_eq_top'
    · exact fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩
    · convert projectiveLineGenerators ℂ using 1
      congr 1
      ext z
      simp [Set.mem_range, Fin.exists_fin_two, or_comm, eq_comm]
  have hpreimage (i : Fin 2) : IsClosed ((a i) ⁻¹' ({x} : Set projectiveLine)) := by
    by_cases hr : x ∈ Set.range (a i)
    · obtain ⟨p, hp⟩ := hr
      have hinj : Function.Injective (a i) := (a i).isOpenEmbedding.injective
      have hpre : (a i) ⁻¹' ({x} : Set projectiveLine) = {p} := by
        ext w
        exact ⟨fun hw ↦ hinj (hw.trans hp.symm), fun hw ↦ by rwa [hw]⟩
      rw [hpre]
      change IsClosed ({p} : Set (PrimeSpectrum (Away (lineGrading ℂ) (MvPolynomial.X i))))
      apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal p).2
      apply chartPrimeIsMaximal
      intro hbot
      have hm : (lineGeneric : projectiveLine) ∈ Set.range (a i) := by
        rw [ha]
        change lineGeneric ∈ ProjectiveSpectrum.basicOpen _ _
        rw [ProjectiveSpectrum.mem_basicOpen]
        change MvPolynomial.X i ∉ (⊥ : HomogeneousIdeal (lineGrading ℂ)).toIdeal
        rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot]
        exact MvPolynomial.X_ne_zero _
      obtain ⟨q, hq⟩ := hm
      have hspec : p ⤳ q := by
        apply specializes_iff_mem_closure.mpr
        apply (PrimeSpectrum.le_iff_mem_closure p q).mp
        change p.asIdeal ≤ q.asIdeal
        rw [hbot]
        exact bot_le
      apply hx
      have e : x ⤳ lineGeneric := by
        rw [← hp, ← hq]
        exact hspec.map (a i).continuous
      exact (e.antisymm (lineGeneric_isGeneric.specializes (Set.mem_univ x))).eq
    · have h : (a i) ⁻¹' ({x} : Set projectiveLine) = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        exact fun p hp ↦ hr ⟨p, hp⟩
      rw [h]
      exact isClosed_empty
  rw [← isOpen_compl_iff]
  let U (i : Fin 2) : Set projectiveLine := (a i) '' ((a i) ⁻¹' ({x} : Set projectiveLine)ᶜ)
  have hU : ({x} : Set projectiveLine)ᶜ = ⋃ i, U i := by
    ext z
    constructor
    · intro hz
      have hz' : z ∈ ⨆ i : Fin 2, Proj.basicOpen (lineGrading ℂ) (MvPolynomial.X i) := by
        rw [hcover]
        trivial
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hz'
      obtain ⟨p, hp⟩ := show z ∈ Set.range (a i) from (ha i).symm ▸ hi
      exact Set.mem_iUnion.mpr ⟨i, p, by change (a i) p ∉ {x}; rwa [hp], hp⟩
    · rintro hz
      obtain ⟨i, p, hp, rfl⟩ := Set.mem_iUnion.mp hz
      exact hp
  rw [hU]
  exact isOpen_iUnion fun i ↦ (a i).isOpenEmbedding.isOpenMap _ (hpreimage i).isOpen_compl

private theorem projectiveLineProper : IsProper (projectiveSpaceToComplexSpec 1) := by
  haveI : IsScalarTower ℂ ↥(lineGrading ℂ 0) (MvPolynomial (Fin 2) ℂ) :=
    IsScalarTower.of_algebraMap_eq' (R := ℂ) (S := ↥(lineGrading ℂ 0))
      (A := MvPolynomial (Fin 2) ℂ) rfl
  haveI : Algebra.FiniteType ↥(lineGrading ℂ 0) (MvPolynomial (Fin 2) ℂ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(lineGrading ℂ 0)))) :=
    (IsFinite.SpecMap_iff _).mpr (RingHom.Finite.of_surjective _ (coefficientMapSurjective ℂ))
  change IsProper (Proj.toSpecZero (lineGrading ℂ) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ ↥(lineGrading ℂ 0))))
  infer_instance

private theorem lineProperClosedFinite {S : Set projectiveLine}
    (hS : IsClosed S) (hne : S ≠ Set.univ) : S.Finite := by
  haveI := projectiveLineProper
  haveI : IsNoetherian projectiveLine :=
    { LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToComplexSpec 1),
      (quasiCompact_iff_compactSpace (projectiveSpaceToComplexSpec 1)).mp inferInstance with }
  exact @properClosedFiniteOfGenericComplement projectiveLine _
    (IsNoetherian.noetherianSpace (X := projectiveLine)) _
    (lineGeneric : projectiveLine) lineGeneric_isGeneric lineClosedOfNeGeneric S hS hne

private abbrev complexGrading (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ

private theorem standardProjectiveCover (n : ℕ) :
    ⨆ i : Fin (n + 1), Proj.basicOpen (complexGrading n) (MvPolynomial.X i) = ⊤ := by
  refine Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, MvPolynomial.isHomogeneous_X ℂ i⟩) ?_
  apply top_unique
  intro z hzTop
  clear hzTop
  have hz : z ∈ Algebra.adjoin ℂ
      (Set.range (MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℂ)) := by
    rw [MvPolynomial.adjoin_range_X]
    trivial
  induction hz using Algebra.adjoin_induction with
  | mem _ hp => exact Algebra.subset_adjoin hp
  | algebraMap r => exact Subalgebra.algebraMap_mem _ (algebraMap ℂ (complexGrading n 0) r)
  | add _ _ _ _ hp hq => exact Subalgebra.add_mem _ hp hq
  | mul _ _ _ _ hp hq => exact Subalgebra.mul_mem _ hp hq

private theorem existsLinearFormAvoidingFinite {n : ℕ} {S : Set (projectiveSpace n)}
    (hS : S.Finite) : ∃ l : complexGrading n 1, ∀ x ∈ S,
      x ∈ Proj.basicOpen (complexGrading n) (l : MvPolynomial (Fin (n + 1)) ℂ) := by
  classical
  let V := complexGrading n 1
  let s := hS.toFinset
  let N (x : projectiveSpace n) : Submodule ℂ V :=
    ((x : ProjectiveSpectrum (complexGrading n)).asHomogeneousIdeal.toIdeal.restrictScalars ℂ).comap V.subtype
  have hN (x : projectiveSpace n) : N x ≠ ⊤ := by
    intro hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp ((standardProjectiveCover n).ge (Set.mem_univ x))
    change (x : ProjectiveSpectrum (complexGrading n)) ∈ ProjectiveSpectrum.basicOpen _ _ at hi
    apply (ProjectiveSpectrum.mem_basicOpen (complexGrading n) (MvPolynomial.X i)
      (x : ProjectiveSpectrum (complexGrading n))).mp hi
    have h : (⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X ℂ i⟩ : V) ∈ N x := by
      rw [hx]
      trivial
    exact h
  obtain ⟨l, -, hl⟩ := Set.exists_of_ssubset
    (Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt s N hN (by
      rw [ENat.card_eq_top_of_infinite]
      exact ENat.coe_lt_top _))
  refine ⟨l, fun x hx ↦ ?_⟩
  change (x : ProjectiveSpectrum (complexGrading n)) ∈ ProjectiveSpectrum.basicOpen _ _
  apply (ProjectiveSpectrum.mem_basicOpen (complexGrading n) (l : MvPolynomial _ ℂ)
    (x : ProjectiveSpectrum (complexGrading n))).mpr
  exact fun h ↦ hl (Set.mem_iUnion₂.mpr ⟨x, hS.mem_toFinset.mpr hx, h⟩)

private theorem existsPencilCoveringLine {n : ℕ} (i : projectiveLine ⟶ projectiveSpace n) :
    ∃ l₀ l₁ : complexGrading n 1, (i lineGeneric) ∈ Proj.basicOpen (complexGrading n)
        (l₀ : MvPolynomial (Fin (n + 1)) ℂ) ∧
      ∀ x : projectiveLine, i x ∈ Proj.basicOpen (complexGrading n)
        (l₀ : MvPolynomial (Fin (n + 1)) ℂ) ⊔ Proj.basicOpen (complexGrading n)
        (l₁ : MvPolynomial (Fin (n + 1)) ℂ) := by
  obtain ⟨l₀, hl₀⟩ := existsLinearFormAvoidingFinite (Set.finite_singleton (i lineGeneric))
  let U := Proj.basicOpen (complexGrading n) (l₀ : MvPolynomial (Fin (n + 1)) ℂ)
  let S : Set projectiveLine := i ⁻¹' (U : Set (Proj (complexGrading n)))ᶜ
  have hη : lineGeneric ∉ S := fun h ↦ h (hl₀ _ rfl)
  have hS : S.Finite := lineProperClosedFinite (S := S)
    (U.isOpen.isClosed_compl.preimage i.continuous)
    (fun h ↦ hη (h.symm ▸ Set.mem_univ _))
  obtain ⟨l₁, hl₁⟩ := existsLinearFormAvoidingFinite (hS.image i)
  refine ⟨l₀, l₁, hl₀ _ rfl, fun x ↦ ?_⟩
  by_cases hx : i x ∈ U
  · exact Opens.mem_sup.mpr (Or.inl hx)
  · exact Opens.mem_sup.mpr (Or.inr (hl₁ _ ⟨x, hx, rfl⟩))

private theorem lineQuasiFiniteOfNonconstant (g : projectiveLine ⟶ projectiveLine)
    [IsProper g] (hg : ∃ x z : projectiveLine, g x ≠ g z) : LocallyQuasiFinite g := by
  apply locallyQuasiFinite_iff_finite_preimage_singleton.mpr
  intro y
  by_cases hy : IsClosed ({y} : Set projectiveLine)
  · apply lineProperClosedFinite (hy.preimage g.continuous)
    intro he
    obtain ⟨x, z, hne⟩ := hg
    have h (w : projectiveLine) : g w = y :=
      show w ∈ g ⁻¹' {y} from he.symm ▸ Set.mem_univ w
    exact hne ((h x).trans (h z).symm)
  · apply (Set.finite_singleton (lineGeneric : projectiveLine)).subset
    intro x hx
    by_contra hn
    have he : g '' ({x} : Set projectiveLine) = {y} := by
      exact (show g '' ({x} : Set projectiveLine) = {g x} from Set.image_singleton).trans
        (congrArg (fun w : projectiveLine ↦ ({w} : Set projectiveLine)) hx)
    exact hy (he ▸ g.isClosedMap _ (lineClosedOfNeGeneric x hn))


noncomputable local instance {R : Type*} [CommRing R] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  MvPolynomial.gradedAlgebra

private abbrev grading (R : Type*) [CommRing R] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

private noncomputable def pencilHom {n : ℕ} (l : Fin (1 + 1) → MvPolynomial (Fin (n + 1)) ℂ)
    (hl : ∀ i, l i ∈ grading ℂ n 1) : grading ℂ 1 →+*ᵍ grading ℂ n where
  toRingHom := MvPolynomial.eval₂Hom MvPolynomial.C l
  map_mem := by
    intro i a ha
    change (MvPolynomial.eval₂ MvPolynomial.C l a).IsHomogeneous i
    simpa using ha.eval₂ MvPolynomial.C l
      (fun t ↦ MvPolynomial.isHomogeneous_C _ _) hl

private theorem awayMapNaturality
    {A B : Type*} [CommRing A] [CommRing B]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {τ : Type*} [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) {a b c : A} {d e : ℕ} (ha : a ∈ 𝒜 d) (hb : b ∈ 𝒜 e)
    (hc : c = a * b) :
    (Away.map φ c).comp (awayMap 𝒜 (f := a) hb hc) =
      (awayMap ℬ (f := φ a) (GradedRingHom.map_mem φ hb) ((congrArg φ hc).trans (map_mul φ a b))).comp (Away.map φ a) := by
  subst c
  ext x
  obtain ⟨k, w, hw, rfl⟩ := Away.mk_surjective 𝒜 ha x
  simp [map_mul]

private def gradeZeroRingHom
    {A B : Type*} [CommRing A] [CommRing B]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {τ : Type*} [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) : 𝒜 0 →+* ℬ 0 :=
         { toFun := fun x ↦ ⟨φ (x : A), GradedRingHom.map_mem φ x.2⟩
           map_one' := Subtype.ext (map_one φ)
           map_mul' := fun x y ↦ Subtype.ext (map_mul φ (x : A) (y : A))
           map_zero' := Subtype.ext (map_zero φ)
           map_add' := fun x y ↦ Subtype.ext (map_add φ (x : A) (y : A)) }

private theorem awayMapBase
    {A B : Type*} [CommRing A] [CommRing B]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {τ : Type*} [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (a : A) :
    (Away.map φ a).comp (fromZeroRingHom 𝒜 _) =
      (fromZeroRingHom ℬ _).comp (gradeZeroRingHom φ) := by
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply, RingHom.comp_apply]
  change Away.map φ a (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  change HomogeneousLocalization.map _ _ (HomogeneousLocalization.mk _) = HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  congr 1
  ext <;> simp [gradeZeroRingHom]

section

universe v

variable {A B : Type v} [CommRing A] [CommRing B]
    {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {τ : Type*} [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ]
    (φ : 𝒜 →+*ᵍ ℬ) (a : Bool → A) (ha : ∀ i, a i ∈ 𝒜 1)

private abbrev pencilDomain : (Proj ℬ).Opens :=
  ⨆ i : Bool, Proj.basicOpen ℬ (φ (a i))

private noncomputable def pencilChart (i : Bool) :
    Spec (.of (Away ℬ (φ (a i)))) ⟶ Proj ℬ :=
  Proj.awayι ℬ _ (GradedRingHom.map_mem φ (ha i)) Nat.one_pos

private instance (i : Bool) : IsOpenImmersion (pencilChart φ a ha i) :=
  inferInstanceAs (IsOpenImmersion (Proj.awayι ℬ (φ (a i)) _ _))

private noncomputable def pencilChartRestrict (i : Bool) :
    Spec (.of (Away ℬ (φ (a i)))) ⟶ (pencilDomain φ a).toScheme :=
  IsOpenImmersion.lift (pencilDomain φ a).ι (pencilChart φ a ha i) (by
    rw [Scheme.Opens.range_ι]
    change (pencilChart φ a ha i).opensRange ≤ pencilDomain φ a
    change (Proj.awayι ℬ (φ (a i)) (GradedRingHom.map_mem φ (ha i))
      Nat.one_pos).opensRange ≤ _
    rw [Proj.opensRange_awayι]
    exact le_iSup (fun j : Bool ↦ Proj.basicOpen ℬ (φ (a j))) i)

private theorem pencilChartRestrict_ι (i : Bool) :
    pencilChartRestrict φ a ha i ≫ (pencilDomain φ a).ι = pencilChart φ a ha i :=
  IsOpenImmersion.lift_fac ..

private noncomputable def pencilCover : (pencilDomain φ a).toScheme.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun i ↦ Spec (.of (Away ℬ (φ (a i))))) (pencilChartRestrict φ a ha)
    (by
      intro x
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
      have hr : x.1 ∈ (pencilChart φ a ha i).opensRange := by
        change x.1 ∈ ((pencilChart φ a ha i).opensRange : Set (Proj ℬ))
        change x.1 ∈ ((Proj.awayι ℬ (φ (a i)) (GradedRingHom.map_mem φ (ha i))
          Nat.one_pos).opensRange : Set (Proj ℬ))
        rw [Proj.opensRange_awayι]
        exact hi
      obtain ⟨y, hy⟩ := hr
      refine ⟨i, y, (pencilDomain φ a).ι.isOpenEmbedding.injective ?_⟩
      rw [← Scheme.Hom.comp_apply, pencilChartRestrict_ι]
      exact hy) (fun i ↦ by
        haveI : IsOpenImmersion (pencilChartRestrict φ a ha i ≫ (pencilDomain φ a).ι) :=
          (pencilChartRestrict_ι φ a ha i).symm ▸ inferInstance
        exact IsOpenImmersion.of_comp _ (pencilDomain φ a).ι)

private noncomputable def pencilChartMap (i : Bool) :
    Spec (.of (Away ℬ (φ (a i)))) ⟶ Proj 𝒜 :=
  Spec.map (CommRingCat.ofHom (Away.map φ (a i))) ≫
    Proj.awayι 𝒜 (a i) (ha i) Nat.one_pos

private theorem pencilChartMap_overlap (i j : Bool) :
    pullback.fst (pencilChart φ a ha i) (pencilChart φ a ha j) ≫ pencilChartMap φ a ha i =
    pullback.snd (pencilChart φ a ha i) (pencilChart φ a ha j) ≫ pencilChartMap φ a ha j := by
  let H := Proj.pullbackAwayιIso ℬ
    (GradedRingHom.map_mem φ (ha i)) Nat.one_pos (GradedRingHom.map_mem φ (ha j)) Nat.one_pos
    (map_mul φ (a i) (a j))
  apply (cancel_epi H.inv).mp
  let b := a i * a j
  let hbl : φ b = φ (a i) * φ (a j) := map_mul φ _ _
  let hbr : φ b = φ (a j) * φ (a i) := hbl.trans (mul_comm _ _)
  have Hleft : H.inv ≫ pullback.fst (pencilChart φ a ha i) (pencilChart φ a ha j) =
      Spec.map (CommRingCat.ofHom (awayMap ℬ (GradedRingHom.map_mem φ (ha j)) hbl)) :=
    Proj.pullbackAwayιIso_inv_fst _ _ _ _ _ _
  have Hright : H.inv ≫ pullback.snd (pencilChart φ a ha i) (pencilChart φ a ha j) =
      Spec.map (CommRingCat.ofHom (awayMap ℬ (GradedRingHom.map_mem φ (ha i)) hbr)) :=
    Proj.pullbackAwayιIso_inv_snd _ _ _ _ _ _
  have el := (Category.assoc H.inv (pullback.fst _ _) (pencilChartMap φ a ha i)).symm.trans
    (congrArg (fun k ↦ k ≫ pencilChartMap φ a ha i) Hleft)
  have er := (Category.assoc H.inv (pullback.snd _ _) (pencilChartMap φ a ha j)).symm.trans
    (congrArg (fun k ↦ k ≫ pencilChartMap φ a ha j) Hright)
  refine el.trans ((?_ : _ = _).trans er.symm)
  dsimp only [pencilChartMap, b, hbl, hbr]
  simp only [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [← awayMapNaturality φ (ha i) (ha j) rfl,
    ← awayMapNaturality φ (ha j) (ha i) (mul_comm (a i) (a j))]
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc,
    Proj.SpecMap_awayMap_awayι]

private noncomputable def pencil :
    (pencilDomain φ a).toScheme ⟶ Proj 𝒜 :=
  (pencilCover φ a ha).glueMorphisms (pencilChartMap φ a ha) (by
    intro i j
    let k : pullback ((pencilCover φ a ha).f i) ((pencilCover φ a ha).f j) ⟶
        pullback (pencilChart φ a ha i) (pencilChart φ a ha j) := pullback.lift
      (pullback.fst _ _) (pullback.snd _ _) (by
        rw [← pencilChartRestrict_ι φ a ha i, ← pencilChartRestrict_ι φ a ha j]
        exact pullback.condition_assoc _)
    have hc : k ≫ pullback.fst _ _ ≫ pencilChartMap φ a ha i =
        k ≫ pullback.snd _ _ ≫ pencilChartMap φ a ha j :=
      congrArg (k ≫ ·) (pencilChartMap_overlap φ a ha i j)
    have h₀ : k ≫ pullback.fst _ _ =
        pullback.fst ((pencilCover φ a ha).f i) ((pencilCover φ a ha).f j) :=
      pullback.lift_fst ..
    have h₁ : k ≫ pullback.snd _ _ =
        pullback.snd ((pencilCover φ a ha).f i) ((pencilCover φ a ha).f j) :=
      pullback.lift_snd ..
    exact ((Category.assoc k _ _).symm.trans
      (congrArg (fun k ↦ k ≫ pencilChartMap φ a ha i) h₀)).symm.trans
      (hc.trans ((Category.assoc k _ _).symm.trans
        (congrArg (fun k ↦ k ≫ pencilChartMap φ a ha j) h₁))))

private theorem pencilChartRestrict_pencil (i : Bool) :
    pencilChartRestrict φ a ha i ≫ pencil φ a ha = pencilChartMap φ a ha i :=
  Scheme.Cover.ι_glueMorphisms ..

set_option maxHeartbeats 900000 in
private theorem pencil_toSpecZero :
    pencil φ a ha ≫ Proj.toSpecZero 𝒜 =
      (pencilDomain φ a).ι ≫ Proj.toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom (gradeZeroRingHom φ)) := by
  apply (pencilCover φ a ha).hom_ext
  intro i
  change pencilChartRestrict φ a ha i ≫ _ = pencilChartRestrict φ a ha i ≫ _
  erw [← Category.assoc, pencilChartRestrict_pencil,
    ← Category.assoc (pencilChartRestrict φ a ha i), pencilChartRestrict_ι]
  change (Spec.map (CommRingCat.ofHom (Away.map φ (a i))) ≫ Proj.awayι 𝒜 _ (ha i) Nat.one_pos) ≫
    Proj.toSpecZero 𝒜 = Proj.awayι ℬ _ (GradedRingHom.map_mem φ (ha i)) Nat.one_pos ≫ _
  rw [Category.assoc, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    awayMapBase]

private theorem awayMapRatio (i j : Bool) :
    Away.map φ (a i) (Away.isLocalizationElem (ha i) (ha j)) =
      Away.isLocalizationElem (GradedRingHom.map_mem φ (ha i))
        (GradedRingHom.map_mem φ (ha j)) := by
  change HomogeneousLocalization.map _ _ (HomogeneousLocalization.mk _) =
    HomogeneousLocalization.mk _
  rw [HomogeneousLocalization.map_mk]
  congr 1
  ext <;> simp

private theorem pencilPreimageCoordinateChart (i j : Bool) :
    (pencilChartRestrict φ a ha i ≫ pencil φ a ha) ⁻¹ᵁ Proj.basicOpen 𝒜 (a j) =
      (pencilChart φ a ha i) ⁻¹ᵁ Proj.basicOpen ℬ (φ (a j)) := by
  have h : (pencilChart φ a ha i) ⁻¹ᵁ Proj.basicOpen ℬ (φ (a j)) =
      PrimeSpectrum.basicOpen (Away.isLocalizationElem (GradedRingHom.map_mem φ (ha i))
        (GradedRingHom.map_mem φ (ha j))) :=
    Proj.awayι_preimage_basicOpen (𝒜 := ℬ) (GradedRingHom.map_mem φ (ha i))
      Nat.one_pos (GradedRingHom.map_mem φ (ha j)) Nat.one_pos
  rw [pencilChartRestrict_pencil, h]
  unfold pencilChartMap
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) (ha i) Nat.one_pos (ha j) Nat.one_pos,
    SpecMap_preimage_basicOpen]
  exact congrArg PrimeSpectrum.basicOpen (awayMapRatio φ a ha i j)

private theorem pencilPreimageCoordinate (j : Bool) :
    pencil φ a ha ⁻¹ᵁ Proj.basicOpen 𝒜 (a j) =
      (pencilDomain φ a).ι ⁻¹ᵁ Proj.basicOpen ℬ (φ (a j)) := by
  apply Opens.ext
  ext x
  obtain ⟨i, p, hp⟩ := (pencilCover φ a ha).exists_eq x
  subst x
  have h := SetLike.ext_iff.mp (pencilPreimageCoordinateChart φ a ha i j) p
  change (pencil φ a ha (pencilChartRestrict φ a ha i p) ∈ Proj.basicOpen 𝒜 (a j)) ↔
    (pencilDomain φ a).ι (pencilChartRestrict φ a ha i p) ∈ Proj.basicOpen ℬ (φ (a j))
  have hr := congrArg (fun k : _ ⟶ Proj ℬ ↦ k p) (pencilChartRestrict_ι φ a ha i)
  refine h.trans ?_
  change (pencilChart φ a ha i p ∈ Proj.basicOpen ℬ (φ (a j))) ↔
    ((pencilChartRestrict φ a ha i ≫ (pencilDomain φ a).ι) p ∈
      Proj.basicOpen ℬ (φ (a j)))
  exact iff_of_eq (congrArg (fun x : Proj ℬ ↦ x ∈ Proj.basicOpen ℬ (φ (a j))) hr).symm

end

private theorem constantToAffine {A T : Scheme} (u : A ⟶ complexSpec) [IsProper u]
    (r : A ⟶ T) [IsAffine T] (x y : A) (h : x ⤳ y) : r x = r y := by
  let v := Spec.map u.appTop
  haveI : IsIntegralHom v :=
    (IsIntegralHom.SpecMap_iff (φ := u.appTop)).mpr (isIntegral_appTop_of_universallyClosed u)
  have hv : v (A.toSpecΓ y) = v (A.toSpecΓ x) := by
    have hxy : u y = u x := Subsingleton.elim _ _
    dsimp only [v]
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
      ← Scheme.toSpecΓ_naturality, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hxy]
  haveI := integralFiberT1 v (v (A.toSpecΓ x))
  have hs : (⟨A.toSpecΓ x, rfl⟩ : v ⁻¹' ({v (A.toSpecΓ x)} : Set _)) ⤳ ⟨A.toSpecΓ y,hv⟩ :=
    (subtype_specializes_iff _ _).mpr (h.map A.toSpecΓ.continuous)
  have he : A.toSpecΓ x = A.toSpecΓ y := congrArg Subtype.val (specializes_iff_eq.mp hs)
  apply T.isoSpec.hom.homeomorph.injective
  change T.toSpecΓ (r x) = T.toSpecΓ (r y)
  rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Scheme.toSpecΓ_naturality,
    Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, he]

private theorem lineHasOther : ∃ z : projectiveLine, lineGeneric ≠ z := by
  let X := (MvPolynomial.X : Fin 2 → MvPolynomial (Fin 2) ℂ)
  let I := Ideal.span ({X 0} : Set (MvPolynomial (Fin 2) ℂ))
  let J := I.homogeneousCore (lineGrading ℂ)
  have h0 : X 0 ∈ J.toIdeal := by
    apply Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    · exact ⟨1,MvPolynomial.isHomogeneous_X ℂ (0 : Fin 2)⟩
    · exact Ideal.subset_span (Set.mem_singleton _)
  have hJ : J.toIdeal = I := le_antisymm (Ideal.toIdeal_homogeneousCore_le _ _)
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h0))
  have hp : J.toIdeal.IsPrime := by
    rw [hJ]
    exact (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero _)).mpr MvPolynomial.X_prime
  let z : ProjectiveSpectrum (lineGrading ℂ) := ⟨J,hp,by
    intro h
    have h1 : X 1 ∈ J.toIdeal := h (HomogeneousIdeal.mem_irrelevant_of_mem
      (𝒜 := lineGrading ℂ) Nat.zero_lt_one (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2)))
    rw [hJ] at h1
    exact (show (0 : Fin 2) ≠ 1 by decide) (MvPolynomial.X_dvd_X.mp
      (Ideal.mem_span_singleton.mp h1))⟩
  refine ⟨z,?_⟩
  intro e
  have hh : X 0 ∈ lineGeneric.asHomogeneousIdeal.toIdeal := by
    rw [show lineGeneric = z from e]
    exact h0
  change X 0 ∈ (⊥ : HomogeneousIdeal (lineGrading ℂ)).toIdeal at hh
  rw [HomogeneousIdeal.toIdeal_bot,Ideal.mem_bot] at hh
  exact MvPolynomial.X_ne_zero _ hh

private theorem lineNotInChart {A : Scheme} (i : projectiveSpace 1 ⟶ A)
    (hi : Function.Injective i) (U : A.Opens) (hU : IsAffineOpen U) :
    ∃ z : projectiveSpace 1, i z ∉ U := by
  by_contra! hall
  have h : Set.range i ⊆ Set.range U.ι := by
    rintro _ ⟨z,rfl⟩
    exact ⟨⟨i z,hall z⟩,rfl⟩
  let r := IsOpenImmersion.lift U.ι i h
  have hr : r ≫ U.ι = i := IsOpenImmersion.lift_fac ..
  haveI : IsAffine U.toScheme := hU
  haveI := projectiveSpaceProper 1
  obtain ⟨z,hz⟩ := lineHasOther
  apply hz
  apply hi
  rw [← hr]
  exact congrArg U.ι (constantToAffine (projectiveSpaceToComplexSpec 1) r lineGeneric z
    (lineGeneric_isGeneric.specializes (Set.mem_univ z)))

private theorem pencilOver {n : ℕ} (l : Fin (1+1) → MvPolynomial (Fin (n+1)) ℂ)
    (hl : ∀ i, l i ∈ grading ℂ n 1)
    (a : Bool → MvPolynomial (Fin (1+1)) ℂ) (ha : ∀ i, a i ∈ grading ℂ 1 1) :
    pencil (pencilHom l hl) a ha ≫ projectiveSpaceToComplexSpec 1 =
      (pencilDomain (pencilHom l hl) a).ι ≫ projectiveSpaceToComplexSpec n := by
  let φ := pencilHom l hl
  let c (m : ℕ) := algebraMap ℂ ↥(grading ℂ m 0)
  have hc : (gradeZeroRingHom φ).comp (c 1) = c n := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    change MvPolynomial.eval₂ MvPolynomial.C l (MvPolynomial.C x) = MvPolynomial.C x
    rw [MvPolynomial.eval₂_C]
  change pencil φ a ha ≫ Proj.toSpecZero (grading ℂ 1) ≫ Spec.map (CommRingCat.ofHom (c 1)) =
    (pencilDomain φ a).ι ≫ Proj.toSpecZero (grading ℂ n) ≫ Spec.map (CommRingCat.ofHom (c n))
  rw [← Category.assoc, pencil_toSpecZero, Category.assoc, Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hc]

set_option maxHeartbeats 800000 in
private theorem linePencil {X : Scheme} {n : ℕ} (i : X ⟶ projectiveSpace n)
    [IsImmersion i] (d : projectiveSpace 1 ⟶ X) (hd : Function.Injective d)
    (he : d ≫ i ≫ projectiveSpaceToComplexSpec n = projectiveSpaceToComplexSpec 1) :
    ∃ (W : Scheme) (k : W ⟶ X) (l : projectiveSpace 1 ⟶ W) (r : W ⟶ projectiveSpace 1),
      IsOpenImmersion k ∧ l ≫ k = d ∧
      r ≫ projectiveSpaceToComplexSpec 1 = k ≫ i ≫ projectiveSpaceToComplexSpec n ∧
      LocallyQuasiFinite (l ≫ r) := by
  obtain ⟨l₀,l₁,hgen,hcov⟩ := existsPencilCoveringLine (d ≫ i)
  let L : Fin (1+1) → MvPolynomial (Fin (n+1)) ℂ := ![l₀.val,l₁.val]
  have hL : ∀ a, L a ∈ grading ℂ n 1 := by
    intro a
    fin_cases a
    · exact l₀.property
    · exact l₁.property
  let φ := pencilHom L hL
  let a : Bool → MvPolynomial (Fin (1+1)) ℂ :=
    fun j ↦ MvPolynomial.X (if j then 1 else 0)
  have ha : ∀ j, a j ∈ grading ℂ 1 1 := fun j ↦ MvPolynomial.isHomogeneous_X ℂ _
  have e₀ : φ (a false) = l₀.val := by
    change MvPolynomial.eval₂ MvPolynomial.C L (MvPolynomial.X 0) = _
    rw [MvPolynomial.eval₂_X]
    rfl
  have e₁ : φ (a true) = l₁.val := by
    change MvPolynomial.eval₂ MvPolynomial.C L (MvPolynomial.X 1) = _
    rw [MvPolynomial.eval₂_X]
    rfl
  let P := pencilDomain φ a
  let U := i ⁻¹ᵁ P
  let k := U.ι
  have hsub : Set.range d ⊆ Set.range k := by
    rintro _ ⟨z,rfl⟩
    have hz : i (d z) ∈ P := by
      apply Opens.mem_iSup.mpr
      rcases Opens.mem_sup.mp (hcov z) with h|h
      · exact ⟨false,by rw [e₀]; exact h⟩
      · exact ⟨true,by rw [e₁]; exact h⟩
    exact ⟨⟨d z,hz⟩,rfl⟩
  let l := IsOpenImmersion.lift k d hsub
  have hl : l ≫ k = d := IsOpenImmersion.lift_fac ..
  let t := i ∣_ P
  let c := pencil φ a ha
  let r : U.toScheme ⟶ projectiveSpace 1 := t ≫ c
  have ht : t ≫ P.ι = k ≫ i := morphismRestrict_ι i P
  have hr : r ≫ projectiveSpaceToComplexSpec 1 = k ≫ i ≫ projectiveSpaceToComplexSpec n := by
    dsimp only [r,c,φ]
    erw [Category.assoc,pencilOver,← Category.assoc t,ht,Category.assoc]
  refine ⟨U.toScheme,k,l,r,inferInstance,hl,hr,?_⟩
  haveI : IsProper (projectiveSpaceToComplexSpec 1) := projectiveSpaceProper 1
  haveI : IsProper ((l ≫ r) ≫ projectiveSpaceToComplexSpec 1) := by
    erw [Category.assoc, hr, ← Category.assoc l, hl, he]
    exact projectiveSpaceProper 1
  have hrp : IsProper (l ≫ r) := IsProper.of_comp (l ≫ r) (projectiveSpaceToComplexSpec 1)
  let V := Proj.basicOpen (grading ℂ 1) (a false)
  let B := Proj.basicOpen (grading ℂ n) l₀.val
  have hv (x : projectiveSpace 1) : (l ≫ r) x ∈ V ↔ (d ≫ i) x ∈ B := by
    have hw : c ⁻¹ᵁ V = P.ι ⁻¹ᵁ B := by
      dsimp only [c,V]
      rw [pencilPreimageCoordinate,e₀]
    change t (l x) ∈ c ⁻¹ᵁ V ↔ _
    rw [hw]
    have hcomp : l ≫ t ≫ P.ι = d ≫ i :=
      (congrArg (fun a : U.toScheme ⟶ projectiveSpace n ↦ l ≫ a) ht).trans
        ((Category.assoc l k i).symm.trans (congrArg (fun a : projectiveSpace 1 ⟶ X ↦ a ≫ i) hl))
    exact iff_of_eq (congrArg (fun a : projectiveSpace 1 ⟶ projectiveSpace n ↦ a x ∈ B) hcomp)
  obtain ⟨z,hz⟩ := lineNotInChart (d ≫ i) (i.isEmbedding.injective.comp hd) B
    (Proj.isAffineOpen_basicOpen _ _ l₀.property Nat.one_pos)
  refine @lineQuasiFiniteOfNonconstant (l ≫ r) hrp ?_
  refine ⟨lineGeneric,z,?_⟩
  intro eq
  exact hz ((hv z).mp (eq ▸ (hv lineGeneric).mpr hgen))

private theorem pencilArgument {X Z Y : Scheme} {n : ℕ} (p : Y ⟶ complexSpec)
    (f : X ⟶ Y) (j : X ⟶ Z) (g : Z ⟶ Y) (hfg : j ≫ g = f)
    [IsIntegral X] [NoetherianSpace X] [Smooth p] [IsSeparated p] [Smooth f]
    [IrreducibleSpace (↥(pullback f f : Scheme))] [IsOpenImmersion j] [IsDominant j] [IsProper g]
    (i : X ⟶ projectiveSpace n) [IsImmersion i] (hi : i ≫ projectiveSpaceToComplexSpec n = f ≫ p)
    (y : Y) (hy : IsClosed ({y} : Set Y)) (e : f.fiber y ≅ projectiveSpace 1)
    (he : e.hom ≫ projectiveSpaceToComplexSpec 1 = f.fiberι y ≫ f ≫ p) :
    ConnectedSpace (g ⁻¹' ({y} : Set Y)) := by
  let d := e.inv ≫ f.fiberι y
  have hd : Function.Injective d :=
    (f.fiberι y).isEmbedding.injective.comp e.inv.homeomorph.injective
  have hdf : d ≫ f ≫ p = projectiveSpaceToComplexSpec 1 := by
    dsimp only [d]
    rw [Category.assoc, ← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hrange : Set.range d = f ⁻¹' ({y} : Set Y) := by
    change Set.range (f.fiberι y ∘ e.inv) = _
    rw [Set.range_comp,show Set.range e.inv = Set.univ from
      Set.range_eq_univ.mpr e.inv.homeomorph.surjective,
      Set.image_univ,Scheme.Hom.range_fiberι]
  have hdi : d ≫ i ≫ projectiveSpaceToComplexSpec n = projectiveSpaceToComplexSpec 1 :=
    (congrArg (fun a : X ⟶ complexSpec ↦ d ≫ a) hi).trans hdf
  obtain ⟨W,k,l,r,hk,hl,hr,hq⟩ := linePencil i d hd hdi
  have hli : Function.Injective l := by
    intro x z eq
    apply hd
    rw [← hl]
    exact congrArg k eq
  have hrl : Set.range l = (k ≫ f) ⁻¹' ({y} : Set Y) := by
    rw [← hl] at hrange
    ext w
    change w ∈ Set.range l ↔ k w ∈ f ⁻¹' ({y} : Set Y)
    rw [← hrange]
    exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,congrArg k hx⟩,
      fun ⟨x,hx⟩ ↦ ⟨x,k.isOpenEmbedding.injective hx⟩⟩
  have hp : l ≫ k ≫ f ≫ p = projectiveSpaceToComplexSpec 1 := by
    rw [← Category.assoc,hl,hdf]
  rw [hi] at hr
  exact graphFiber p f j g hfg y hy k l hrl hli hp r hr

private theorem allInOpen {X Z Y : Scheme} (j : X ⟶ Z) (g : Z ⟶ Y)
    [IsOpenImmersion j] [IsProper g] [JacobsonSpace Y] [Surjective (j ≫ g)]
    (hconn : ∀ y : Y, IsClosed ({y} : Set Y) → ConnectedSpace (g ⁻¹' ({y} : Set Y)))
    (hclosed : ∀ y : Y, IsClosed ({y} : Set Y) →
      IsClosed (Set.range ((j ≫ g).fiberι y ≫ j))) :
    IsIso j := by
  have fiberSubset (y : Y) (hy : IsClosed ({y} : Set Y)) :
      g ⁻¹' ({y} : Set Y) ⊆ Set.range j := by
    letI := hconn y hy
    let F := g ⁻¹' ({y} : Set Y)
    have hEq : Set.range ((j ≫ g).fiberι y ≫ j) =
        Set.range j ∩ F := by
      change Set.range (j ∘ (j ≫ g).fiberι y) = _
      rw [Set.range_comp, Scheme.Hom.range_fiberι]
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨⟨x, rfl⟩, hx⟩
      · rintro ⟨⟨x, rfl⟩, hx⟩
        exact ⟨x, hx, rfl⟩
    have hc : IsClopen (Subtype.val ⁻¹' Set.range j : Set F) := by
      constructor
      · have he : (Subtype.val ⁻¹' Set.range j : Set F) =
            Subtype.val ⁻¹' Set.range ((j ≫ g).fiberι y ≫ j) := by
          rw [hEq]
          ext z
          exact ⟨fun hz ↦ ⟨hz, z.property⟩, fun hz ↦ hz.1⟩
        rw [he]
        exact (hclosed y hy).preimage continuous_subtype_val
      · exact j.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val
    obtain ⟨x, hx⟩ := (j ≫ g).surjective y
    have hne : (Subtype.val ⁻¹' Set.range j : Set F).Nonempty :=
      ⟨⟨j x, hx⟩, x, rfl⟩
    have hu := hc.eq_univ hne
    intro z hz
    exact (Set.eq_univ_iff_forall.mp hu) ⟨z, hz⟩
  have he : g '' (Set.range j)ᶜ = ∅ := by
    by_contra hn
    have hC := g.isClosedMap _ j.isOpenEmbedding.isOpen_range.isClosed_compl
    obtain ⟨y, ⟨⟨z, hz, rfl⟩, hy⟩⟩ :=
      nonempty_inter_closedPoints (Set.nonempty_iff_ne_empty.mpr hn) hC.isLocallyClosed
    exact hz (fiberSubset (g z) hy (by rfl))
  have : Surjective j := ⟨by
    intro z
    by_contra hz
    have hz' : g z ∈ g '' (Set.range j)ᶜ := ⟨z, hz, rfl⟩
    simpa [he] using hz'⟩
  exact (isIso_iff_isOpenImmersion_and_surjective j).2 ⟨inferInstance, inferInstance⟩

theorem OMA.solution : type_of% @OMA.S_mo_462041.main := by
  intro X Y pX pY hX hY hsmX hsmY hqX hqY f hf hsmf hsurj hFib
  obtain ⟨n, i, hi, hcomm⟩ := hqX
  obtain ⟨m, k, hk, hkcomm⟩ := hqY
  haveI := projectiveSpaceProper n
  haveI := projectiveSpaceProper m
  haveI : IsSeparated pY := by
    rw [← hkcomm]
    infer_instance
  haveI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace pY
  haveI : IsNoetherian (projectiveSpace n) :=
    { LocallyOfFiniteType.isLocallyNoetherian (projectiveSpaceToComplexSpec n),
      (quasiCompact_iff_compactSpace (projectiveSpaceToComplexSpec n)).mp inferInstance with }
  haveI : NoetherianSpace X := i.isEmbedding.isInducing.noetherianSpace
  let q : X ⟶ pullback (projectiveSpaceToComplexSpec n) pY :=
    pullback.lift i f (hcomm.trans hf.symm)
  haveI : IsImmersion q := by
    haveI : IsImmersion (q ≫ pullback.fst (projectiveSpaceToComplexSpec n) pY) := by
      rw [show q ≫ pullback.fst _ _ = i from pullback.lift_fst ..]
      exact hi
    exact IsImmersion.of_comp q (pullback.fst (projectiveSpaceToComplexSpec n) pY)
  let j := q.toImage
  let g := q.imageι ≫ pullback.snd (projectiveSpaceToComplexSpec n) pY
  haveI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion q.toImage)
  haveI : IsDominant j := inferInstanceAs (IsDominant q.toImage)
  haveI : IsProper g :=
    inferInstanceAs (IsProper (q.imageι ≫ pullback.snd (projectiveSpaceToComplexSpec n) pY))
  have he : j ≫ g = f := by
    change q.toImage ≫ q.imageι ≫ pullback.snd _ _ = f
    rw [← Category.assoc, q.toImage_imageι]
    exact pullback.lift_snd ..
  haveI : Smooth (j ≫ g) := he.symm ▸ hsmf
  haveI : Surjective (j ≫ g) := he.symm ▸ hsurj
  have hirr : ∀ y : Y, IsClosed ({y} : Set Y) → IrreducibleSpace (f.fiber y) := by
    intro y hy
    obtain ⟨e, -⟩ := hFib y hy
    exact e.hom.homeomorph.irreducibleSpace_iff.mpr (projectiveSpaceIrreducible 1)
  have hc : ∀ y : Y, IsClosed ({y} : Set Y) → ConnectedSpace (g ⁻¹' ({y} : Set Y)) := by
    intro y hy
    obtain ⟨e,heover⟩ := hFib y hy
    haveI : IrreducibleSpace (↥(pullback f f : Scheme)) := selfPullbackIrreducible pY f hirr
    exact pencilArgument pY f j g he i (hcomm.trans hf.symm) y hy e (heover.trans
      (congrArg (fun b : X ⟶ complexSpec ↦ f.fiberι y ≫ b) hf.symm))
  have hclosed (y : Y) (hy : IsClosed ({y} : Set Y)) :
      IsClosed (Set.range ((j ≫ g).fiberι y ≫ j)) := by
    suffices H : IsClosed (Set.range (f.fiberι y ≫ j)) from
      Eq.mp (congrArg (fun a : X ⟶ Y ↦ IsClosed (Set.range (a.fiberι y ≫ j))) he.symm) H
    obtain ⟨e, heover⟩ := hFib y hy
    haveI := projectiveSpaceProper 1
    haveI : IsProper (f.fiberι y ≫ pX) := by rw [← heover]; infer_instance
    haveI : IsSeparated (g ≫ pY) := inferInstance
    haveI : IsProper ((f.fiberι y ≫ j) ≫ (g ≫ pY)) := by
      rwa [Category.assoc, ← Category.assoc j, he, hf]
    haveI : IsProper (f.fiberι y ≫ j) := IsProper.of_comp _ (g ≫ pY)
    exact (f.fiberι y ≫ j).isClosedMap.isClosed_range
  haveI : IsIso j := allInOpen j g hc hclosed
  rw [← he]
  infer_instance
