import OMAStatements.S_mo_107271

/-
Crux. Write X for the glued scheme and s for its map to the complex base.
There exist p : Wall → X, W : Fin 3 → Scheme, integral structures on every
W j, closed immersions k j : W j ⟶ X, and cycles D j : W j →₀ ℤ such that
for every j : Fin 3, IsPrincipalCycle (W j) (D j) and
(D j).mapDomain (k j) = ∑ w : Wall, Finsupp.single (p w) (wallCoefficient j w).
There also exist a scheme Z, a closed immersion i : Z ⟶ X with Smooth (i ≫ s),
and an injective z : {w : Wall // w ∈ selectedWalls} → Z such that
genericPoints Z = Set.range z and ∀ w : {w : Wall // w ∈ selectedWalls},
i (z w) = p w.val.
-/

namespace OMA.Fan107271

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_107271

private noncomputable abbrev LocalComplexBase : Scheme := Spec (CommRingCat.of ℂ)
private noncomputable abbrev localTorusSpec (M : Type) [CommMonoid M] : Scheme :=
  Spec (CommRingCat.of (MonoidAlgebra ℂ M))
private noncomputable abbrev localTorusBase (M : Type) [CommMonoid M] :
    localTorusSpec M ⟶ LocalComplexBase := Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ M)))


private noncomputable abbrev localTorusMap {M N : Type} [CommMonoid M] [CommMonoid N]
    (f : M →* N) : localTorusSpec N ⟶ localTorusSpec M :=
  Spec.map (CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ f))

private abbrev Ray := Fin 7
private abbrev Cone := Fin 10
private abbrev Coord := Fin 3 → ℤ

private def rays : Ray → Coord :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![-1, -1, -1],
    ![0, -1, -1], ![-1, 0, -1], ![-1, -1, 0]]

private def coneRays : Cone → Fin 3 → Ray :=
  ![![0, 1, 2], ![0, 1, 4], ![1, 4, 5], ![3, 4, 5],
    ![1, 2, 5], ![2, 5, 6], ![3, 5, 6],
    ![2, 0, 6], ![0, 6, 4], ![3, 6, 4]]

private def dual : Cone → Fin 3 → Coord :=
  ![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]],
    ![![1, 0, 0], ![0, 1, -1], ![0, 0, -1]],
    ![![1, 1, -1], ![1, 0, -1], ![-1, 0, 0]],
    ![![-1, -1, 1], ![1, 0, -1], ![0, 1, -1]],
    ![![0, 1, 0], ![-1, 0, 1], ![-1, 0, 0]],
    ![![-1, 1, 1], ![-1, 1, 0], ![0, -1, 0]],
    ![![1, -1, -1], ![-1, 1, 0], ![-1, 0, 1]],
    ![![0, 0, 1], ![1, -1, 0], ![0, -1, 0]],
    ![![1, -1, 1], ![0, -1, 1], ![0, 0, -1]],
    ![![-1, 1, -1], ![0, -1, 1], ![1, -1, 0]]]

private def dot (m v : Coord) : ℤ := m 0 * v 0 + m 1 * v 1 + m 2 * v 2

private theorem dot_add (m n v : Coord) : dot (m + n) v = dot m v + dot n v := by
  simp [dot, Pi.add_apply]
  ring

private theorem dot_zsmul (k : ℤ) (m v : Coord) : dot (k • m) v = k * dot m v := by
  simp [dot, Pi.smul_apply, zsmul_eq_mul]
  ring

private theorem dot_neg (m v : Coord) : dot (-m) v = -dot m v := by
  simpa using dot_zsmul (-1) m v

private theorem dot_sum {ι : Type} (s : Finset ι) (u : ι → Coord) (v : Coord) :
    dot (∑ j ∈ s, u j) v = ∑ j ∈ s, dot (u j) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dot]
  | insert a s ha ih => simp [ha, dot_add, ih]

private theorem dot_dual :
    ∀ (c : Cone) (i j : Fin 3),
      dot (dual c i) (rays (coneRays c j)) = if i = j then 1 else 0 := by
  decide

private theorem expand_dual_coeff :
    ∀ (c : Cone) (i j : Fin 3),
      (∑ k : Fin 3, rays (coneRays c k) i * dual c k j) = if i = j then 1 else 0 := by
  simp only [Fin.sum_univ_three]
  decide

private theorem expand_dual (c : Cone) (m : Coord) :
    (∑ k : Fin 3, dot m (rays (coneRays c k)) • dual c k) = m := by
  ext j
  have h (i : Fin 3) := expand_dual_coeff c i j
  simp only [Fin.sum_univ_three] at h ⊢
  simp only [dot, Pi.add_apply, zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_id]
  linear_combination m 0 * h 0 + m 1 * h 1 + m 2 * h 2 +
    (by fin_cases j <;> simp : m 0 * (if (0 : Fin 3) = j then 1 else 0) +
      m 1 * (if (1 : Fin 3) = j then 1 else 0) +
      m 2 * (if (2 : Fin 3) = j then 1 else 0) = m j)

private def face (c : Cone) : Finset Ray := Finset.univ.image (coneRays c)

private theorem mem_face (c : Cone) (r : Ray) : r ∈ face c ↔ ∃ i, coneRays c i = r := by
  simp [face]

private def semigroup (F : Finset Ray) : Submonoid (Lattice 3) where
  carrier := {m | ∀ r ∈ F, 0 ≤ dot (Multiplicative.toAdd m) (rays r)}
  one_mem' := by simp [dot]
  mul_mem' := by
    intro m n hm hn r hr
    change 0 ≤ dot (m.toAdd + n.toAdd) (rays r)
    rw [dot_add]
    exact add_nonneg (hm r hr) (hn r hr)

private theorem mem_semigroup {F : Finset Ray} {m : Lattice 3} :
    m ∈ semigroup F ↔ ∀ r ∈ F, 0 ≤ dot m.toAdd (rays r) := Iff.rfl

private def boundary (c : Cone) (F : Finset Ray) : Coord :=
  ∑ i ∈ Finset.univ.filter (fun i => coneRays c i ∉ F), dual c i

private theorem dot_boundary {c : Cone} {F : Finset Ray} {r : Ray} (hr : r ∈ face c) :
    dot (boundary c F) (rays r) = if r ∈ F then 0 else 1 := by
  obtain ⟨j, rfl⟩ := (mem_face c r).mp hr
  rw [boundary, dot_sum]
  simp_rw [dot_dual]
  rw [Finset.sum_ite_eq']
  by_cases hj : coneRays c j ∈ F <;> simp [hj]

private def separator : Cone → Cone → Coord :=
  ![
    ![![0, 0, 0], ![0, 0, 1], ![1, 0, 1], ![1, 1, 1], ![1, 0, 0], ![1, 1, 0],
      ![1, 1, 1], ![0, 1, 0], ![0, 1, 1], ![1, 1, 1]],
    ![![0, 0, -1], ![0, 0, 0], ![1, 0, 0], ![2, 1, -1], ![2, 0, -1], ![3, 1, -2],
      ![3, 1, -2], ![0, 1, -2], ![0, 1, -1], ![1, 1, -1]],
    ![![-1, 0, -1], ![-1, 0, 0], ![0, 0, 0], ![1, 1, -1], ![1, 0, -1], ![2, 1, -2],
      ![2, 1, -2], ![-1, 2, -3], ![-1, 2, -2], ![1, 2, -2]],
    ![![-1, -1, -1], ![-2, -1, 1], ![-1, -1, 1], ![0, 0, 0], ![1, -1, -1], ![2, -1, -2],
      ![1, 0, -1], ![-1, 2, -3], ![-1, 2, -2], ![0, 1, -1]],
    ![![-1, 0, 0], ![-2, 0, 1], ![-1, 0, 1], ![-1, 1, 1], ![0, 0, 0], ![0, 1, 0],
      ![-1, 2, 1], ![-1, 2, 0], ![-2, 3, 1], ![-2, 3, 1]],
    ![![-1, -1, 0], ![-3, -1, 2], ![-2, -1, 2], ![-2, 1, 2], ![0, -1, 0], ![0, 0, 0],
      ![-1, 1, 1], ![-1, 1, 0], ![-2, 2, 1], ![-2, 2, 1]],
    ![![-1, -1, -1], ![-3, -1, 2], ![-2, -1, 2], ![-1, 0, 1], ![1, -2, -1], ![1, -1, -1],
      ![0, 0, 0], ![-1, 1, -1], ![-2, 2, -1], ![-1, 1, 0]],
    ![![0, -1, 0], ![0, -1, 2], ![1, -2, 3], ![1, -2, 3], ![1, -2, 0], ![1, -1, 0],
      ![1, -1, 1], ![0, 0, 0], ![0, 0, 1], ![1, -1, 2]],
    ![![0, -1, -1], ![0, -1, 1], ![1, -2, 2], ![1, -2, 2], ![2, -3, -1], ![2, -2, -1],
      ![2, -2, 1], ![0, 0, -1], ![0, 0, 0], ![1, -1, 1]],
    ![![-1, -1, -1], ![-1, -1, 1], ![-1, -2, 2], ![0, -1, 1], ![2, -3, -1], ![2, -2, -1],
      ![1, -1, 0], ![-1, 1, -2], ![-1, 1, -1], ![0, 0, 0]]]

private theorem separator_left :
    ∀ i j r, r ∈ face i →
      if r ∈ face j then dot (separator i j) (rays r) = 0
      else 0 < dot (separator i j) (rays r) := by
  intro i
  fin_cases i <;> decide

private theorem separator_skew : ∀ i j k, separator j i k = -separator i j k := by
  intro i
  fin_cases i <;> decide

private abbrev chartRing (F : Finset Ray) := MonoidAlgebra ℂ (semigroup F)

private noncomputable abbrev chart (F : Finset Ray) : Scheme := localTorusSpec (semigroup F)

private def monoidInclusion {F G : Finset Ray} (h : F ⊆ G) :
    semigroup G →* semigroup F :=
  Submonoid.inclusion (fun _ hm r hr => hm r (h hr))

private noncomputable def faceMap {F G : Finset Ray} (h : F ⊆ G) :
    chart F ⟶ chart G :=
  localTorusMap (monoidInclusion h)

private theorem faceMap_comp {F G H : Finset Ray} (h : F ⊆ G) (k : G ⊆ H) :
    faceMap h ≫ faceMap k = faceMap (h.trans k) := by
  let a := CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h))
  let b := CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion k))
  change Spec.map a ≫ Spec.map b = _
  rw [← Spec.map_comp b a]
  dsimp only [a, b]
  rw [← CommRingCat.ofHom_comp, ← MonoidAlgebra.mapDomainRingHom_comp]
  rfl

private theorem faceMap_id (F : Finset Ray) : faceMap (Finset.Subset.refl F) = 𝟙 (chart F) := by
  change Spec.map (CommRingCat.ofHom
    (MonoidAlgebra.mapDomainRingHom ℂ (.id (semigroup F)))) = _
  simp [CommRingCat.ofHom_id, localTorusSpec]

private theorem faceMap_comp_assoc {F G H : Finset Ray} {Y : Scheme}
    (h : F ⊆ G) (k : G ⊆ H) (g : chart H ⟶ Y) :
    faceMap h ≫ faceMap k ≫ g = faceMap (h.trans k) ≫ g := by
  rw [← Category.assoc, faceMap_comp]

private theorem faceMap_eqToHom {F G : Finset Ray} (e : F = G) (h : F ⊆ G) :
    faceMap h = eqToHom (congrArg chart e) := by
  subst G
  rw [faceMap_id]
  rfl

private theorem isLocalization_of_monomial {S T : Submonoid (Lattice 3)} (h : S ≤ T)
    (d : S) (hd : IsUnit (Submonoid.inclusion h d))
    (shift : ∀ t : T, ∃ n : ℕ, (t * (Submonoid.inclusion h d) ^ n).val ∈ S) :
    letI := (MonoidAlgebra.mapDomainRingHom ℂ (Submonoid.inclusion h)).toAlgebra
    IsLocalization.Away (MonoidAlgebra.of ℂ S d) (MonoidAlgebra ℂ T) := by
  let f := MonoidAlgebra.mapDomainRingHom ℂ (Submonoid.inclusion h)
  letI := f.toAlgebra
  let x := MonoidAlgebra.of ℂ S d
  have hmon (m : S) :
      f (MonoidAlgebra.of ℂ S m) = MonoidAlgebra.of ℂ T (Submonoid.inclusion h m) := by
    simp [f, MonoidAlgebra.of_apply]
  apply IsLocalization.Away.mk x
  · change IsUnit (f x)
    rw [hmon]
    exact hd.map (MonoidAlgebra.of ℂ T)
  · intro v
    change ∃ n a, v * f x ^ n = f a
    induction v using MonoidAlgebra.induction_on with
    | of m =>
      obtain ⟨n, hn⟩ := shift m
      refine ⟨n, MonoidAlgebra.of ℂ S ⟨_, hn⟩, ?_⟩
      dsimp only [x]
      rw [hmon, hmon, ← map_pow, ← map_mul]
      rfl
    | add a b ha hb =>
      obtain ⟨j, a', ha'⟩ := ha
      obtain ⟨k, b', hb'⟩ := hb
      refine ⟨j + k, a' * x ^ k + b' * x ^ j, ?_⟩
      rw [add_mul, pow_add, map_add, map_mul, map_mul, map_pow, map_pow]
      rw [← mul_assoc, ha', mul_comm (f x ^ j) (f x ^ k), ← mul_assoc, hb']
    | smul r a ha =>
      obtain ⟨n, a', ha'⟩ := ha
      have hbase : f (algebraMap ℂ (MonoidAlgebra ℂ S) r) =
          algebraMap ℂ (MonoidAlgebra ℂ T) r :=
        DFunLike.congr_fun (MonoidAlgebra.mapDomainRingHom_comp_algebraMap (Submonoid.inclusion h)) r
      refine ⟨n, r • a', ?_⟩
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hbase, mul_assoc, ha']
  · intro a b hab
    have hf : Function.Injective f :=
      MonoidAlgebra.mapDomain_injective (fun _ _ eq =>
        Subtype.ext (congrArg (fun t : T => t.val) eq))
    exact ⟨0, by simp [hf hab]⟩

private def boundaryElement {F G : Finset Ray} (v : Coord)
    (hv : ∀ r ∈ G, if r ∈ F then dot v (rays r) = 0 else 0 < dot v (rays r)) :
    semigroup G :=
  ⟨Multiplicative.ofAdd v, fun r hr => by
    specialize hv r hr
    split_ifs at hv
    · exact le_of_eq hv.symm
    · exact hv.le⟩

private theorem face_isLocalization {F G : Finset Ray} (h : F ⊆ G) (v : Coord)
    (hv : ∀ r ∈ G, if r ∈ F then dot v (rays r) = 0 else 0 < dot v (rays r)) :
    letI := (MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h)).toAlgebra
    IsLocalization.Away (MonoidAlgebra.of ℂ _ (boundaryElement v hv)) (chartRing F) := by
  classical
  let d := boundaryElement v hv
  apply isLocalization_of_monomial (d := d)
  · let invD : semigroup F := ⟨Multiplicative.ofAdd (-v), fun r hr => by
        change 0 ≤ dot (-v) (rays r)
        rw [dot_neg, if_pos hr |>.mp (hv r (h hr)), neg_zero]⟩
    refine ⟨⟨monoidInclusion h d, invD, ?_, ?_⟩, rfl⟩
    · exact Subtype.ext (show Multiplicative.ofAdd (v + -v) = _ by simp)
    · exact Subtype.ext (show Multiplicative.ofAdd (-v + v) = _ by simp)
  · intro t
    let n := ∑ r ∈ G, (dot t.val.toAdd (rays r)).natAbs
    refine ⟨n, ?_⟩
    intro r hr
    change 0 ≤ dot (t.val.toAdd + (n • v)) (rays r)
    rw [dot_add, ← Nat.cast_smul_eq_nsmul ℤ, dot_zsmul]
    by_cases hrF : r ∈ F
    · have hvr : dot v (rays r) = 0 := by simpa only [if_pos hrF] using hv r hr
      simpa [hvr] using t.property r hrF
    · have hvr : 0 < dot v (rays r) := by simpa only [if_neg hrF] using hv r hr
      have hsum : (dot t.val.toAdd (rays r)).natAbs ≤ n :=
        Finset.single_le_sum (f := fun r => (dot t.val.toAdd (rays r)).natAbs)
          (fun r _ => Nat.zero_le _) hr
      have hbound : -(n : ℤ) ≤ dot t.val.toAdd (rays r) := by omega
      have hmul : (n : ℤ) ≤ (n : ℤ) * dot v (rays r) := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ dot v (rays r) by omega)
          (Int.natCast_nonneg n)
      omega

private theorem boundary_spec {c : Cone} {F G : Finset Ray} (hG : G ⊆ face c) :
    ∀ r ∈ G, if r ∈ F then dot (boundary c F) (rays r) = 0
      else 0 < dot (boundary c F) (rays r) := by
  intro r hr
  rw [dot_boundary (hG hr)]
  split <;> decide

private theorem faceMap_open_of_boundary {F G : Finset Ray} (h : F ⊆ G) (v : Coord)
    (hv : ∀ r ∈ G, if r ∈ F then dot v (rays r) = 0 else 0 < dot v (rays r)) :
    IsOpenImmersion (faceMap h) := by
  letI := (MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h)).toAlgebra
  letI := face_isLocalization h v hv
  exact IsOpenImmersion.of_isLocalization (MonoidAlgebra.of ℂ _ (boundaryElement v hv))

private theorem faceMap_open {F G : Finset Ray} (h : F ⊆ G) {c : Cone}
    (hG : G ⊆ face c) : IsOpenImmersion (faceMap h) :=
  faceMap_open_of_boundary h _ (boundary_spec hG)

private theorem faceMap_opensRange {F G : Finset Ray} (h : F ⊆ G) (v : Coord)
    (hv : ∀ r ∈ G, if r ∈ F then dot v (rays r) = 0 else 0 < dot v (rays r))
    [IsOpenImmersion (faceMap h)] :
    (faceMap h).opensRange = PrimeSpectrum.basicOpen
      (MonoidAlgebra.of ℂ _ (boundaryElement v hv)) := by
  letI := (MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h)).toAlgebra
  letI := face_isLocalization h v hv
  apply TopologicalSpace.Opens.ext
  exact PrimeSpectrum.localization_away_comap_range (chartRing F)
    (MonoidAlgebra.of ℂ _ (boundaryElement v hv))

private theorem faceMap_range_inter {F G H : Finset Ray} {c : Cone}
    (hF : F ⊆ H) (hG : G ⊆ H) (hH : H ⊆ face c) :
    Set.range (faceMap (Finset.inter_subset_left.trans hF : F ∩ G ⊆ H)) =
      Set.range (faceMap hF) ∩ Set.range (faceMap hG) := by
  let hFG : F ∩ G ⊆ H := Finset.inter_subset_left.trans hF
  haveI := faceMap_open hF hH
  haveI := faceMap_open hG hH
  haveI := faceMap_open hFG hH
  have hv : ∀ r ∈ H, if r ∈ F ∩ G then dot (boundary c F + boundary c G) (rays r) = 0
      else 0 < dot (boundary c F + boundary c G) (rays r) := by
    intro r hr
    rw [dot_add, dot_boundary (hH hr), dot_boundary (hH hr)]
    by_cases hf : r ∈ F <;> by_cases hg : r ∈ G <;> simp [hf, hg]
  have eqOpens : (faceMap hFG).opensRange =
      (faceMap hF).opensRange ⊓ (faceMap hG).opensRange := by
    rw [faceMap_opensRange hFG _ hv, faceMap_opensRange hF _ (boundary_spec hH),
      faceMap_opensRange hG _ (boundary_spec hH)]
    let dF := boundaryElement (boundary c F) (boundary_spec hH)
    let dG := boundaryElement (boundary c G) (boundary_spec hH)
    let m := MonoidAlgebra.of ℂ (semigroup H)
    change PrimeSpectrum.basicOpen (m (dF * dG)) =
      PrimeSpectrum.basicOpen (m dF) ⊓ PrimeSpectrum.basicOpen (m dG)
    exact (congrArg PrimeSpectrum.basicOpen (map_mul m dF dG)).trans
      (PrimeSpectrum.basicOpen_mul (m dF) (m dG))
  exact congrArg SetLike.coe eqOpens

private noncomputable def facePullbackIso {F G H : Finset Ray} {c : Cone}
    (hF : F ⊆ H) (hG : G ⊆ H) (hH : H ⊆ face c) :
    chart (F ∩ G) ≅ pullback (faceMap hF) (faceMap hG) := by
  letI := faceMap_open hF hH
  letI := faceMap_open hG hH
  letI := faceMap_open (Finset.inter_subset_left.trans hF : F ∩ G ⊆ H) hH
  exact IsOpenImmersion.isoOfRangeEq
    (faceMap (Finset.inter_subset_left.trans hF : F ∩ G ⊆ H))
    (pullback.fst (faceMap hF) (faceMap hG) ≫ faceMap hF)
    ((faceMap_range_inter hF hG hH).trans
      (IsOpenImmersion.range_pullback_to_base_of_left (faceMap hF) (faceMap hG)).symm)

private theorem facePullbackIso_fst {F G H : Finset Ray} {c : Cone}
    (hF : F ⊆ H) (hG : G ⊆ H) (hH : H ⊆ face c) :
    (facePullbackIso hF hG hH).hom ≫ pullback.fst _ _ =
      faceMap (Finset.inter_subset_left : F ∩ G ⊆ F) := by
  letI := faceMap_open hF hH
  letI := faceMap_open hG hH
  letI := faceMap_open (Finset.inter_subset_left.trans hF : F ∩ G ⊆ H) hH
  rw [← cancel_mono (faceMap hF), Category.assoc, faceMap_comp]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private theorem facePullbackIso_snd {F G H : Finset Ray} {c : Cone}
    (hF : F ⊆ H) (hG : G ⊆ H) (hH : H ⊆ face c) :
    (facePullbackIso hF hG hH).hom ≫ pullback.snd _ _ =
      faceMap (Finset.inter_subset_right : F ∩ G ⊆ G) := by
  letI := faceMap_open hG hH
  letI := faceMap_open hF hH
  letI := faceMap_open (Finset.inter_subset_left.trans hF : F ∩ G ⊆ H) hH
  rw [← cancel_mono (faceMap hG), Category.assoc, ← pullback.condition, faceMap_comp]
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private abbrev overlap (i j : Cone) := face i ∩ face j

private theorem separator_boundary (i j : Cone) :
    ∀ r ∈ face i, if r ∈ overlap i j then dot (separator i j) (rays r) = 0
      else 0 < dot (separator i j) (rays r) := by
  intro r hr
  simpa [overlap, hr] using separator_left i j r hr

private theorem overlap_factorization (i j : Cone) (m : semigroup (overlap i j)) :
    ∃ a : semigroup (face i), ∃ b : semigroup (face j), a.val * b.val = m.val := by
  let d := separator i j
  let n := ∑ r ∈ face i, (dot m.val.toAdd (rays r)).natAbs
  refine ⟨⟨Multiplicative.ofAdd (m.val.toAdd + (n : ℤ) • d), ?_⟩,
    ⟨Multiplicative.ofAdd ((n : ℤ) • -d), ?_⟩, ?_⟩
  · intro r hr
    change 0 ≤ dot (m.val.toAdd + (n : ℤ) • d) (rays r)
    rw [dot_add, dot_zsmul]
    have hd := separator_boundary i j r hr
    change (if r ∈ overlap i j then dot d (rays r) = 0
      else 0 < dot d (rays r)) at hd
    by_cases hs : r ∈ overlap i j
    · rw [if_pos hs] at hd
      simpa [hd] using m.property r hs
    · rw [if_neg hs] at hd
      have hsum : (dot m.val.toAdd (rays r)).natAbs ≤ n :=
        Finset.single_le_sum (f := fun r => (dot m.val.toAdd (rays r)).natAbs)
          (fun r _ => Nat.zero_le _) hr
      have hmul : (n : ℤ) ≤ (n : ℤ) * dot d (rays r) := by
        simpa using mul_le_mul_of_nonneg_left (show 1 ≤ dot d (rays r) by omega)
          (Int.natCast_nonneg n)
      omega
  · intro r hr
    change 0 ≤ dot ((n : ℤ) • -d) (rays r)
    have hrev : -d = separator j i := by
      ext k
      exact (separator_skew i j k).symm
    rw [dot_zsmul, hrev]
    apply mul_nonneg (Int.natCast_nonneg n)
    have h := separator_boundary j i r hr
    split_ifs at h
    · exact le_of_eq h.symm
    · exact le_of_lt h
  · change Multiplicative.ofAdd (m.val.toAdd + (n : ℤ) • d + (n : ℤ) • -d) = _
    simp [smul_neg]

private theorem dot_comm (a b : Coord) : dot a b = dot b a := by
  simp only [dot, mul_comm]

private theorem support_subset_of_sum (i j : Cone) (S : Finset Ray) (hi : S ⊆ face i)
    (hj : ∀ k, 0 ≤ dot (dual j k) (∑ r ∈ S, rays r)) :
    S ⊆ face j := by
  let v := ∑ r ∈ S, rays r
  let d := separator i j
  have hrev : -d = separator j i := by
    ext k
    exact (separator_skew i j k).symm
  have hnonneg : 0 ≤ dot (-d) v := by
    rw [← expand_dual j (-d), dot_sum]
    apply Finset.sum_nonneg
    intro k _
    rw [dot_zsmul]
    apply mul_nonneg _ (hj k)
    rw [hrev]
    have h := separator_left j i (coneRays j k) ((mem_face j _).mpr ⟨k, rfl⟩)
    split_ifs at h
    · exact le_of_eq h.symm
    · exact h.le
  have hnonpos : dot d v ≤ 0 := by
    rw [dot_neg] at hnonneg
    omega
  intro r hr
  by_contra hnot
  have hpos : 0 < dot d (rays r) := by
    simpa [d, hnot] using separator_left i j r (hi hr)
  have hsum : dot d (rays r) ≤ ∑ s ∈ S, dot d (rays s) := by
    apply Finset.single_le_sum _ hr
    intro s hs
    have h := separator_left i j s (hi hs)
    split_ifs at h
    · exact le_of_eq h.symm
    · exact h.le
  have hv : dot d v = ∑ s ∈ S, dot d (rays s) := by
    calc
      dot d v = dot v d := dot_comm _ _
      _ = ∑ s ∈ S, dot (rays s) d := dot_sum S rays d
      _ = _ := Finset.sum_congr rfl fun _ _ => dot_comm _ _
  omega

private abbrev tripleOverlap (i j k : Cone) := overlap i j ∩ overlap i k

private noncomputable abbrev fanRestriction (i j : Cone) :
    chart (overlap i j) ⟶ chart (face i) :=
  faceMap Finset.inter_subset_left

private noncomputable abbrev tripleIso (i j k : Cone) :
    chart (tripleOverlap i j k) ≅ pullback (fanRestriction i j) (fanRestriction i k) :=
  facePullbackIso Finset.inter_subset_left Finset.inter_subset_left (Finset.Subset.refl (face i))

private theorem tripleRotate (i j k : Cone) :
    tripleOverlap i j k ⊆ tripleOverlap j k i := by
  intro r
  simp only [tripleOverlap, overlap, Finset.mem_inter]
  tauto

private noncomputable abbrev fanGlue : Scheme.GlueData where
  J := Cone
  U i := chart (face i)
  V ij := chart (overlap ij.1 ij.2)
  f := fanRestriction
  f_open i j := faceMap_open Finset.inter_subset_left (Finset.Subset.refl (face i))
  f_mono i j := by
    letI := faceMap_open (Finset.inter_subset_left : overlap i j ⊆ face i)
      (Finset.Subset.refl (face i))
    infer_instance
  f_id i := by
    change IsIso (faceMap (Finset.inter_subset_left : overlap i i ⊆ face i))
    rw [faceMap_eqToHom (Finset.inter_self (face i))]
    infer_instance
  t i j := faceMap (by simp [overlap, Finset.inter_comm])
  t_id i := faceMap_id _
  t' i j k := (tripleIso i j k).inv ≫ faceMap (tripleRotate i j k) ≫ (tripleIso j k i).hom
  t_fac i j k := by
    rw [← cancel_epi (tripleIso i j k).hom]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [facePullbackIso_snd (Finset.inter_subset_left : overlap j k ⊆ face j)
      (Finset.inter_subset_left : overlap j i ⊆ face j) (Finset.Subset.refl (face j))]
    rw [← Category.assoc (tripleIso i j k).hom,
      facePullbackIso_fst (Finset.inter_subset_left : overlap i j ⊆ face i)
        (Finset.inter_subset_left : overlap i k ⊆ face i) (Finset.Subset.refl (face i))]
    rw [faceMap_comp, faceMap_comp]
  cocycle i j k := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, faceMap_comp_assoc, faceMap_id,
      Category.id_comp, Iso.inv_hom_id]

private theorem faceMap_base {F G : Finset Ray} (h : F ⊆ G) :
    faceMap h ≫ localTorusBase (semigroup G) = localTorusBase (semigroup F) := by
  let f := CommRingCat.ofHom (algebraMap ℂ (chartRing G))
  let g := CommRingCat.ofHom (MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h))
  change Spec.map g ≫ Spec.map f = _
  rw [← Spec.map_comp f g]
  dsimp only [f, g]
  rw [← CommRingCat.ofHom_comp, MonoidAlgebra.mapDomainRingHom_comp_algebraMap]

private instance fanMulticoequalizer : HasMulticoequalizer fanGlue.toGlueData.diagram :=
  (fun d : Scheme.GlueData => (inferInstance : HasMulticoequalizer d.toGlueData.diagram)) fanGlue

private noncomputable def fanBase : fanGlue.glued ⟶ LocalComplexBase :=
  Multicoequalizer.desc fanGlue.toGlueData.diagram _ (fun i => localTorusBase (semigroup (face i))) (by
    rintro ⟨i, j⟩
    change Cone at i j
    change fanRestriction i j ≫ localTorusBase (semigroup (face i)) =
      (faceMap (F := overlap i j) (G := overlap j i)
        (by simp [overlap, Finset.inter_comm]) ≫ fanRestriction j i) ≫
        localTorusBase (semigroup (face j))
    rw [Category.assoc]
    simp only [fanRestriction, faceMap_base])

private theorem fanBase_chart (i : Cone) :
    fanGlue.ι i ≫ fanBase = localTorusBase (semigroup (face i)) :=
  Multicoequalizer.π_desc fanGlue.toGlueData.diagram _ _ _ i

private theorem fanFaceEq {F : Finset Ray} (i j : Cone) (hi : F ⊆ face i) (hj : F ⊆ face j) :
    faceMap hi ≫ fanGlue.ι i = faceMap hj ≫ fanGlue.ι j := by
  have h : F ⊆ overlap i j := fun r hr => Finset.mem_inter.mpr ⟨hi hr, hj hr⟩
  have ht : overlap i j ⊆ overlap j i := by simp [overlap, Finset.inter_comm]
  have he := fanGlue.glue_condition i j
  change faceMap ht ≫ fanRestriction j i ≫ fanGlue.ι j =
    fanRestriction i j ≫ fanGlue.ι i at he
  calc
    faceMap hi ≫ fanGlue.ι i =
        faceMap h ≫ fanRestriction i j ≫ fanGlue.ι i :=
      (faceMap_comp_assoc h Finset.inter_subset_left (fanGlue.ι i)).symm
    _ = faceMap h ≫ faceMap ht ≫ fanRestriction j i ≫ fanGlue.ι j :=
      congrArg (fun k => faceMap h ≫ k) he.symm
    _ = faceMap (h.trans ht) ≫ fanRestriction j i ≫ fanGlue.ι j :=
      faceMap_comp_assoc h ht (fanRestriction j i ≫ fanGlue.ι j)
    _ = faceMap hj ≫ fanGlue.ι j :=
      faceMap_comp_assoc (h.trans ht) Finset.inter_subset_left (fanGlue.ι j)

private theorem fanCompact : CompactSpace fanGlue.glued := by
  letI : Finite fanGlue.openCover.I₀ := inferInstanceAs (Finite Cone)
  letI (i : fanGlue.openCover.I₀) : CompactSpace (fanGlue.openCover.X i) :=
    inferInstanceAs (CompactSpace (PrimeSpectrum (chartRing (face i))))
  exact fanGlue.openCover.compactSpace

private theorem fanQuasiCompact : QuasiCompact fanBase := by
  haveI : CompactSpace fanGlue.glued := fanCompact
  exact (quasiCompact_iff_compactSpace fanBase).mpr inferInstance

private def emptyCharacter : Lattice 3 ≃* semigroup ∅ where
  toFun m := ⟨m, by simp [mem_semigroup]⟩
  invFun m := m.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private noncomputable def torusEmptyIso : localTorusSpec (Lattice 3) ≅ chart ∅ :=
  Scheme.Spec.mapIso
    (MonoidAlgebra.domCongr ℂ ℂ emptyCharacter.symm).toRingEquiv.toCommRingCatIso.op

private noncomputable def fanTorus : localTorusSpec (Lattice 3) ⟶ fanGlue.glued :=
  torusEmptyIso.hom ≫ faceMap (Finset.empty_subset (face 0)) ≫ fanGlue.ι (0 : Cone)

private theorem fanTorus_chart (i : Cone) :
    fanTorus = torusEmptyIso.hom ≫ faceMap (Finset.empty_subset (face i)) ≫ fanGlue.ι i := by
  unfold fanTorus
  rw [fanFaceEq (0 : Cone) i (Finset.empty_subset _) (Finset.empty_subset _)]

private theorem fanTorus_open : IsOpenImmersion fanTorus := by
  have hf : IsOpenImmersion (faceMap (Finset.empty_subset (face 0))) :=
    faceMap_open (Finset.empty_subset (face 0)) (Finset.Subset.refl (face 0))
  have hi : IsOpenImmersion (fanGlue.ι (0 : Cone)) := fanGlue.ι_isOpenImmersion (0 : Cone)
  have he : IsOpenImmersion torusEmptyIso.hom := IsOpenImmersion.of_isIso torusEmptyIso.hom
  unfold fanTorus
  exact @IsOpenImmersion.comp _ _ _ _ _ he (@IsOpenImmersion.comp _ _ _ _ _ hf hi)

private theorem faceMap_dense {F G : Finset Ray} (h : F ⊆ G) : DenseRange (faceMap h) := by
  let ringMap := MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h)
  change DenseRange (PrimeSpectrum.comap ringMap)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical]
  have hinj : Function.Injective ringMap :=
    MonoidAlgebra.mapDomain_injective (R := ℂ) (f := monoidInclusion h) (fun a b e =>
      Subtype.ext (congrArg (fun t : semigroup F => t.val) e))
  rw [(RingHom.injective_iff_ker_eq_bot ringMap).mp hinj]
  exact bot_le

private theorem fanTorus_dense : DenseRange fanTorus := by
  intro x
  obtain ⟨i, y, rfl⟩ := fanGlue.ι_jointly_surjective x
  let ιi := fanGlue.ι i
  change Cone at i
  have hd := faceMap_dense (Finset.empty_subset (face i)) y
  have hc := image_closure_subset_closure_image ιi.continuous ⟨y, hd, rfl⟩
  apply closure_mono _ hc
  rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
  refine ⟨torusEmptyIso.inv t, ?_⟩
  rw [fanTorus_chart i]
  have e : torusEmptyIso.hom (torusEmptyIso.inv t) = t := by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  simp only [Scheme.Hom.comp_apply, e]
  rfl

private theorem fanTorus_base : fanTorus ≫ fanBase = localTorusBase (Lattice 3) := by
  rw [fanTorus_chart (0 : Cone), Category.assoc, Category.assoc, fanBase_chart, faceMap_base]
  let e := MonoidAlgebra.domCongr ℂ ℂ emptyCharacter.symm
  change Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing ∅))) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MonoidAlgebra ℂ (Lattice 3))))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) e.toAlgHom.comp_algebraMap

open scoped TensorProduct

private abbrev torusRing := MonoidAlgebra ℂ (Lattice 3)

private noncomputable def affineActionCharacter (F : Finset Ray) :
    semigroup F →* torusRing ⊗[ℂ] chartRing F where
  toFun m := MonoidAlgebra.of ℂ (Lattice 3) m.val ⊗ₜ[ℂ] MonoidAlgebra.of ℂ (semigroup F) m
  map_one' := by
    change (MonoidAlgebra.of ℂ (Lattice 3) 1 ⊗ₜ[ℂ] MonoidAlgebra.of ℂ (semigroup F) 1) = 1
    rw [map_one, map_one, ← Algebra.TensorProduct.one_def]
  map_mul' m n := by
    simp only [Submonoid.coe_mul, map_mul, Algebra.TensorProduct.tmul_mul_tmul]

private noncomputable def affineActionRing (F : Finset Ray) :
    chartRing F →ₐ[ℂ] torusRing ⊗[ℂ] chartRing F :=
  MonoidAlgebra.lift _ _ _ (affineActionCharacter F)

private noncomputable def affineAction (F : Finset Ray) :
    pullback (localTorusBase (Lattice 3)) (localTorusBase (semigroup F)) ⟶ chart F :=
  (pullbackSpecIso ℂ torusRing (chartRing F)).hom ≫
    Spec.map (CommRingCat.ofHom (affineActionRing F).toRingHom)

private theorem affineAction_base (F : Finset Ray) :
    affineAction F ≫ localTorusBase (semigroup F) =
      pullback.snd (localTorusBase (Lattice 3)) (localTorusBase (semigroup F)) ≫
        localTorusBase (semigroup F) := by
  unfold affineAction localTorusBase
  rw [Category.assoc, ← pullback.condition]
  change _ ≫ Spec.map (CommRingCat.ofHom (affineActionRing F).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing F))) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h :
      (affineActionRing F).toRingHom.comp (algebraMap ℂ (chartRing F)) =
        algebraMap ℂ (torusRing ⊗[ℂ] chartRing F) :=
    (affineActionRing F).comp_algebraMap
  rw [h]
  exact pullbackSpecIso_hom_base ℂ torusRing (chartRing F)

private noncomputable def overTorusMap {X Y : Scheme} {f : X ⟶ LocalComplexBase}
    {g : Y ⟶ LocalComplexBase} (k : X ⟶ Y) (hk : k ≫ g = f) :
    pullback (localTorusBase (Lattice 3)) f ⟶ pullback (localTorusBase (Lattice 3)) g :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ k) (by
    rw [Category.assoc, hk, pullback.condition])

private theorem overTorusMap_fst {X Y : Scheme} {f : X ⟶ LocalComplexBase}
    {g : Y ⟶ LocalComplexBase} (k : X ⟶ Y) (hk : k ≫ g = f) :
    overTorusMap k hk ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

private theorem overTorusMap_snd {X Y : Scheme} {f : X ⟶ LocalComplexBase}
    {g : Y ⟶ LocalComplexBase} (k : X ⟶ Y) (hk : k ≫ g = f) :
    overTorusMap k hk ≫ pullback.snd _ _ = pullback.snd _ _ ≫ k :=
  pullback.lift_snd _ _ _

private theorem overTorusMap_isPullback {X Y : Scheme} {f : X ⟶ LocalComplexBase}
    {g : Y ⟶ LocalComplexBase} (k : X ⟶ Y) (hk : k ≫ g = f) :
    IsPullback (overTorusMap k hk) (pullback.snd _ _) (pullback.snd _ _) k := by
  apply IsPullback.flip
  refine IsPullback.of_bot ?_ (overTorusMap_snd k hk).symm
    (IsPullback.of_hasPullback (localTorusBase (Lattice 3)) g).flip
  rw [overTorusMap_fst, hk]
  exact (IsPullback.of_hasPullback (localTorusBase (Lattice 3)) f).flip

private noncomputable abbrev actionCover :
    (pullback (localTorusBase (Lattice 3)) fanBase).OpenCover :=
  fanGlue.openCover.pullback₁ (pullback.snd (localTorusBase (Lattice 3)) fanBase)

private noncomputable def actionCoverIso (i : Cone) :
    pullback (localTorusBase (Lattice 3)) (localTorusBase (semigroup (face i))) ≅ actionCover.X i :=
  (overTorusMap_isPullback (fanGlue.ι i) (fanBase_chart i)).isoPullback

private theorem actionCoverIso_fst (i : Cone) :
    (actionCoverIso i).hom ≫ actionCover.f i = overTorusMap (fanGlue.ι i) (fanBase_chart i) :=
  IsPullback.isoPullback_hom_fst _

private noncomputable def actionOnCover (i : Cone) : actionCover.X i ⟶ fanGlue.glued :=
  (actionCoverIso i).inv ≫ affineAction (face i) ≫ fanGlue.ι i

private theorem overTorusMap_comp {X Y Z : Scheme} {f : X ⟶ LocalComplexBase}
    {g : Y ⟶ LocalComplexBase} {h : Z ⟶ LocalComplexBase} (u : X ⟶ Y) (v : Y ⟶ Z)
    (hu : u ≫ g = f) (hv : v ≫ h = g) :
    overTorusMap u hu ≫ overTorusMap v hv =
      overTorusMap (u ≫ v) (by rw [Category.assoc, hv, hu]) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, overTorusMap_fst]
  · simp only [Category.assoc, overTorusMap_snd, ← Category.assoc (overTorusMap u hu),
      overTorusMap_snd, Category.assoc]

private theorem overTorusMap_overlap {A B C D : Scheme} {a : A ⟶ LocalComplexBase}
    {b : B ⟶ LocalComplexBase} {c : C ⟶ LocalComplexBase} {d : D ⟶ LocalComplexBase}
    {f₁ : A ⟶ B} {f₂ : A ⟶ C} {g₁ : B ⟶ D} {g₂ : C ⟶ D}
    (h₁ : f₁ ≫ b = a) (h₂ : f₂ ≫ c = a) (k₁ : g₁ ≫ d = b) (k₂ : g₂ ≫ d = c)
    (h : IsPullback f₁ f₂ g₁ g₂) :
    IsPullback (overTorusMap f₁ h₁) (overTorusMap f₂ h₂)
      (overTorusMap g₁ k₁) (overTorusMap g₂ k₂) := by
  have hp := (overTorusMap_isPullback f₁ h₁).paste_vert h
  rw [← overTorusMap_snd f₂ h₂, ← overTorusMap_snd g₁ k₁] at hp
  apply IsPullback.of_bot hp _ (overTorusMap_isPullback g₂ k₂)
  rw [overTorusMap_comp, overTorusMap_comp]
  apply pullback.hom_ext
  · simp only [overTorusMap_fst]
  · simp only [overTorusMap_snd, h.w]

private noncomputable abbrev chartRingMap {F G : Finset Ray} (h : F ⊆ G) :
    chartRing G →ₐ[ℂ] chartRing F :=
  MonoidAlgebra.mapDomainAlgHom ℂ ℂ (monoidInclusion h)

private noncomputable def overlapRingMap (i j : Cone) :
    (chartRing (face i) ⊗[ℂ] chartRing (face j)) →ₐ[ℂ] chartRing (overlap i j) :=
  Algebra.TensorProduct.lift
    (chartRingMap (Finset.inter_subset_left : overlap i j ⊆ face i))
    (chartRingMap (Finset.inter_subset_right : overlap i j ⊆ face j)) (fun _ _ => .all ..)

private theorem overlapRingMap_surj (i j : Cone) : Function.Surjective (overlapRingMap i j) := by
  let f := overlapRingMap i j
  intro x
  change ∃ a, f a = x
  induction x using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨a, b, hab⟩ := overlap_factorization i j m
    refine ⟨MonoidAlgebra.of ℂ _ a ⊗ₜ[ℂ] MonoidAlgebra.of ℂ _ b, ?_⟩
    dsimp only [f, overlapRingMap]
    rw [Algebra.TensorProduct.lift_tmul]
    simp only [chartRingMap, MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
      MonoidAlgebra.mapDomain_single]
    change MonoidAlgebra.of ℂ _ (monoidInclusion Finset.inter_subset_left a) *
      MonoidAlgebra.of ℂ _ (monoidInclusion Finset.inter_subset_right b) = _
    rw [← map_mul]
    exact congrArg (MonoidAlgebra.of ℂ (semigroup (overlap i j))) (Subtype.ext hab)
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, map_add f x y⟩
  | smul r a ha =>
    obtain ⟨x, rfl⟩ := ha
    exact ⟨r • x, map_smul f r x⟩

private theorem overlapSpec_closed (i j : Cone) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (overlapRingMap i j).toRingHom)) :=
  IsClosedImmersion.spec_of_surjective _ (overlapRingMap_surj i j)

private noncomputable abbrev tensorChartRingMap {F G : Finset Ray} (h : F ⊆ G) :
    (torusRing ⊗[ℂ] chartRing G) →ₐ[ℂ] (torusRing ⊗[ℂ] chartRing F) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ torusRing) (chartRingMap h)

private theorem affineActionRing_natural {F G : Finset Ray} (h : F ⊆ G) :
    (tensorChartRingMap h).comp (affineActionRing G) =
      (affineActionRing F).comp (chartRingMap h) := by
  apply (MonoidAlgebra.lift ℂ (torusRing ⊗[ℂ] chartRing F) (semigroup G)).symm.injective
  ext m
  change (tensorChartRingMap h) (affineActionRing G (MonoidAlgebra.of ℂ _ m)) =
    affineActionRing F (chartRingMap h (MonoidAlgebra.of ℂ _ m))
  simp [affineActionRing, affineActionCharacter, Algebra.TensorProduct.map_tmul,
    MonoidAlgebra.of_apply]
  rfl

private theorem overTorusMap_tensor {F G : Finset Ray} (h : F ⊆ G) :
    overTorusMap (faceMap h) (faceMap_base h) =
      (pullbackSpecIso ℂ torusRing (chartRing F)).hom ≫
        Spec.map (CommRingCat.ofHom (tensorChartRingMap h).toRingHom) ≫
          (pullbackSpecIso ℂ torusRing (chartRing G)).inv := by
  apply pullback.hom_ext
  · rw [overTorusMap_fst]
    unfold localTorusBase
    rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_fst]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rw [show (tensorChartRingMap h).toRingHom.comp Algebra.TensorProduct.includeLeftRingHom =
        Algebra.TensorProduct.includeLeftRingHom by
      simp [tensorChartRingMap]]
    exact (pullbackSpecIso_hom_fst ℂ torusRing (chartRing F)).symm
  · rw [overTorusMap_snd]
    unfold localTorusBase
    rw [Category.assoc, Category.assoc, pullbackSpecIso_inv_snd]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    have hs :
        (tensorChartRingMap h).comp Algebra.TensorProduct.includeRight =
          Algebra.TensorProduct.includeRight.comp (chartRingMap h) :=
      Algebra.TensorProduct.map_comp_includeRight _ _
    change _ = _ ≫ Spec.map (CommRingCat.ofHom
      ((tensorChartRingMap h).comp Algebra.TensorProduct.includeRight).toRingHom)
    rw [hs]
    change _ = _ ≫ Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.includeRight :
          chartRing F →ₐ[ℂ] (torusRing ⊗[ℂ] chartRing F)).toRingHom.comp
            (chartRingMap h).toRingHom))
    rw [show CommRingCat.ofHom ((Algebra.TensorProduct.includeRight :
      chartRing F →ₐ[ℂ] torusRing ⊗[ℂ] chartRing F).toRingHom.comp (chartRingMap h).toRingHom) =
      CommRingCat.ofHom (chartRingMap h).toRingHom ≫ CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : chartRing F →ₐ[ℂ] torusRing ⊗[ℂ] chartRing F).toRingHom from rfl,
      Spec.map_comp, ← Category.assoc]
    rw [show (pullbackSpecIso ℂ torusRing (chartRing F)).hom ≫
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
        chartRing F →ₐ[ℂ] torusRing ⊗[ℂ] chartRing F).toRingHom) = _ from
      pullbackSpecIso_hom_snd ℂ torusRing (chartRing F)]
    rfl

private theorem affineAction_natural {F G : Finset Ray} (h : F ⊆ G) :
    overTorusMap (faceMap h) (faceMap_base h) ≫ affineAction G =
      affineAction F ≫ faceMap h := by
  rw [overTorusMap_tensor]
  unfold affineAction faceMap localTorusMap localTorusBase
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rw [show (tensorChartRingMap h).toRingHom.comp (affineActionRing G).toRingHom =
      (affineActionRing F).toRingHom.comp (chartRingMap h).toRingHom from
    congrArg AlgHom.toRingHom (affineActionRing_natural h)]
  rfl

private abbrev leftOverlap (i j : Cone) : overlap i j ⊆ face i := Finset.inter_subset_left
private abbrev rightOverlap (i j : Cone) : overlap i j ⊆ face j := Finset.inter_subset_right

private theorem overlap_isPullback (i j : Cone) :
    IsPullback (faceMap (leftOverlap i j)) (faceMap (rightOverlap i j))
      (fanGlue.ι i) (fanGlue.ι j) := by
  have h := IsPullback.of_isLimit (fanGlue.vPullbackConeIsLimit i j)
  change IsPullback (fanRestriction i j)
    (faceMap (F := overlap i j) (G := overlap j i) (by simp [overlap, Finset.inter_comm]) ≫
      fanRestriction j i) (fanGlue.ι i) (fanGlue.ι j) at h
  rwa [fanRestriction, faceMap_comp] at h

private theorem actionCoverIso_inv_base (i : Cone) :
    (actionCoverIso i).inv ≫ overTorusMap (fanGlue.ι i) (fanBase_chart i) = actionCover.f i := by
  rw [← actionCoverIso_fst, Iso.inv_hom_id_assoc]

private theorem actionCover_compat (i j : actionCover.I₀) :
    pullback.fst (actionCover.f i) (actionCover.f j) ≫ actionOnCover i =
      pullback.snd (actionCover.f i) (actionCover.f j) ≫ actionOnCover j := by
  change Cone at i j
  let p := pullback.fst (actionCover.f i) (actionCover.f j) ≫ (actionCoverIso i).inv
  let q := pullback.snd (actionCover.f i) (actionCover.f j) ≫ (actionCoverIso j).inv
  have h := overTorusMap_overlap (faceMap_base (leftOverlap i j)) (faceMap_base (rightOverlap i j))
    (fanBase_chart i) (fanBase_chart j) (overlap_isPullback i j)
  have hpq : p ≫ overTorusMap (fanGlue.ι i) (fanBase_chart i) =
      q ≫ overTorusMap (fanGlue.ι j) (fanBase_chart j) := by
    simp only [p, q, Category.assoc, actionCoverIso_inv_base]
    exact pullback.condition
  let v := h.lift p q hpq
  have ep := h.lift_fst p q hpq
  have eq := h.lift_snd p q hpq
  change v ≫ _ = p at ep
  change v ≫ _ = q at eq
  change p ≫ affineAction (face i) ≫ fanGlue.ι i =
    q ≫ affineAction (face j) ≫ fanGlue.ι j
  rw [← ep, ← eq]
  change (v ≫ _) ≫ _ = (v ≫ _) ≫ _
  simp only [Category.assoc]
  rw [← Category.assoc (overTorusMap (faceMap (leftOverlap i j)) _), affineAction_natural,
    ← Category.assoc (overTorusMap (faceMap (rightOverlap i j)) _), affineAction_natural]
  simp only [Category.assoc, fanFaceEq i j (leftOverlap i j) (rightOverlap i j)]

private noncomputable def fanAction : pullback (localTorusBase (Lattice 3)) fanBase ⟶ fanGlue.glued :=
  actionCover.glueMorphisms actionOnCover actionCover_compat

private theorem fanAction_chart (i : Cone) :
    overTorusMap (fanGlue.ι i) (fanBase_chart i) ≫ fanAction =
      affineAction (face i) ≫ fanGlue.ι i := by
  rw [← actionCoverIso_fst, Category.assoc]
  unfold fanAction
  have h := Scheme.Cover.ι_glueMorphisms actionCover actionOnCover actionCover_compat i
  change actionCover.f i ≫ _ = actionOnCover i at h
  rw [h]
  simp [actionOnCover]

private theorem fanAction_base :
    fanAction ≫ fanBase = pullback.snd (localTorusBase (Lattice 3)) fanBase ≫ fanBase := by
  apply actionCover.hom_ext
  intro i
  change Cone at i
  rw [← cancel_epi (actionCoverIso i).hom]
  simp only [← Category.assoc, actionCoverIso_fst, fanAction_chart, overTorusMap_snd]
  simp only [Category.assoc, fanBase_chart, affineAction_base]

private abbrev doubleTorus := Lattice 3 × Lattice 3

private noncomputable def productChartRing (F : Finset Ray) :
    (torusRing ⊗[ℂ] chartRing F) →ₐ[ℂ] MonoidAlgebra ℂ doubleTorus :=
  Algebra.TensorProduct.lift
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ (MonoidHom.inl (Lattice 3) (Lattice 3)))
    (MonoidAlgebra.mapDomainAlgHom ℂ ℂ
      ((MonoidHom.inr (Lattice 3) (Lattice 3)).comp (semigroup F).subtype))
    (fun _ _ => .all ..)

private theorem productChartRing_action (F : Finset Ray) :
    (productChartRing F).comp (affineActionRing F) =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ ((semigroup F).subtype.prod (semigroup F).subtype) := by
  apply (MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ doubleTorus) (semigroup F)).symm.injective
  apply MonoidHom.ext
  intro m
  change productChartRing F (affineActionRing F (MonoidAlgebra.of ℂ _ m)) =
    MonoidAlgebra.mapDomainAlgHom ℂ ℂ ((semigroup F).subtype.prod (semigroup F).subtype)
      (MonoidAlgebra.of ℂ _ m)
  rw [affineActionRing, MonoidAlgebra.lift_of]
  change (productChartRing F) (MonoidAlgebra.of ℂ (Lattice 3) m.val ⊗ₜ[ℂ]
      MonoidAlgebra.of ℂ (semigroup F) m) = _
  rw [productChartRing, Algebra.TensorProduct.lift_tmul]
  simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomainAlgHom_apply,
    MonoidAlgebra.mapDomain_single]
  change MonoidAlgebra.of ℂ doubleTorus (m.val, 1) *
      MonoidAlgebra.of ℂ doubleTorus (1, m.val) = MonoidAlgebra.of ℂ doubleTorus (m.val, m.val)
  rw [← map_mul]
  simp [Prod.mk_mul_mk]

private noncomputable def productChart (F : Finset Ray) :
    localTorusSpec doubleTorus ⟶ pullback (localTorusBase (Lattice 3)) (localTorusBase (semigroup F)) :=
  Spec.map (CommRingCat.ofHom (productChartRing F).toRingHom) ≫
    (pullbackSpecIso ℂ torusRing (chartRing F)).inv

private theorem productChart_action (F : Finset Ray) :
    productChart F ≫ affineAction F =
      localTorusMap ((semigroup F).subtype.prod (semigroup F).subtype) := by
  unfold productChart affineAction localTorusMap
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
    ((productChartRing F).comp (affineActionRing F)).toRingHom) = _
  rw [productChartRing_action]
  rfl

private theorem productChart_fst (F : Finset Ray) :
    productChart F ≫ pullback.fst (localTorusBase (Lattice 3)) (localTorusBase (semigroup F)) =
      localTorusMap (MonoidHom.inl (Lattice 3) (Lattice 3)) := by
  unfold productChart localTorusBase localTorusMap
  rw [Category.assoc, pullbackSpecIso_inv_fst, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
    ((productChartRing F).comp Algebra.TensorProduct.includeLeft).toRingHom) = _
  rw [productChartRing, Algebra.TensorProduct.lift_comp_includeLeft]
  rfl

private theorem productChart_snd (F : Finset Ray) :
    productChart F ≫ pullback.snd (localTorusBase (Lattice 3)) (localTorusBase (semigroup F)) =
      localTorusMap ((MonoidHom.inr (Lattice 3) (Lattice 3)).comp (semigroup F).subtype) := by
  unfold productChart localTorusBase localTorusMap
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  change Spec.map (CommRingCat.ofHom
    ((productChartRing F).comp Algebra.TensorProduct.includeRight).toRingHom) = _
  have hh : (productChartRing F).comp Algebra.TensorProduct.includeRight =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ
        ((MonoidHom.inr (Lattice 3) (Lattice 3)).comp (semigroup F).subtype) := by
    apply (MonoidAlgebra.lift ℂ (MonoidAlgebra ℂ doubleTorus) (semigroup F)).symm.injective
    apply MonoidHom.ext
    intro m
    change (productChartRing F) (1 ⊗ₜ[ℂ] MonoidAlgebra.of ℂ _ m) = _
    simp [productChartRing, Algebra.TensorProduct.lift_tmul]
  rw [hh]
  rfl

private theorem torusIntoChart (F : Finset Ray) :
    torusEmptyIso.hom ≫ faceMap (Finset.empty_subset F) = localTorusMap (semigroup F).subtype := by
  change localTorusMap emptyCharacter.symm.toMonoidHom ≫
    localTorusMap (monoidInclusion (Finset.empty_subset F)) = localTorusMap (semigroup F).subtype
  unfold localTorusMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← MonoidAlgebra.mapDomainRingHom_comp]
  rfl

private theorem localTorusMap_comp {A B C : Type} [CommMonoid A] [CommMonoid B] [CommMonoid C]
    (f : A →* B) (g : B →* C) : localTorusMap g ≫ localTorusMap f = localTorusMap (g.comp f) := by
  unfold localTorusMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, MonoidAlgebra.mapDomainRingHom_comp]

private def IsLocalToric {X : Scheme} (s : X ⟶ LocalComplexBase) : Prop :=
  ∃ (n : ℕ) (j : localTorusSpec (Lattice n) ⟶ X),
    j ≫ s = localTorusBase (Lattice n) ∧ IsOpenImmersion j ∧ DenseRange j ∧
    ∃ (act : pullback (localTorusBase (Lattice n)) s ⟶ X),
      act ≫ s = pullback.snd (localTorusBase (Lattice n)) s ≫ s ∧
      ∃ (lift : localTorusSpec (Lattice n × Lattice n) ⟶ pullback (localTorusBase (Lattice n)) s),
        lift ≫ pullback.fst (localTorusBase (Lattice n)) s =
          localTorusMap (MonoidHom.inl (Lattice n) (Lattice n)) ∧
        lift ≫ pullback.snd (localTorusBase (Lattice n)) s =
          localTorusMap (MonoidHom.inr (Lattice n) (Lattice n)) ≫ j ∧
        lift ≫ act = localTorusMap ((MonoidHom.id (Lattice n)).prod (MonoidHom.id (Lattice n))) ≫ j

private theorem fanToricLocal : IsLocalToric fanBase := by
  refine ⟨3, fanTorus, fanTorus_base, fanTorus_open, fanTorus_dense, fanAction, fanAction_base,
    productChart (face 0) ≫ overTorusMap (fanGlue.ι (0 : Cone)) (fanBase_chart 0), ?_, ?_, ?_⟩
  · rw [Category.assoc, overTorusMap_fst, productChart_fst]
  · rw [Category.assoc, overTorusMap_snd, ← Category.assoc, productChart_snd, fanTorus_chart (0 : Cone),
      ← Category.assoc torusEmptyIso.hom, torusIntoChart, ← Category.assoc, localTorusMap_comp]
  · rw [Category.assoc, fanAction_chart, ← Category.assoc, productChart_action, fanTorus_chart (0 : Cone),
      ← Category.assoc torusEmptyIso.hom, torusIntoChart, ← Category.assoc, localTorusMap_comp]
    rfl

private theorem fanToric : IsToric fanBase := fanToricLocal

private def chartExponent (c : Cone) (m : semigroup (face c)) (i : Fin 3) : ℕ :=
  (dot m.val.toAdd (rays (coneRays c i))).toNat

private theorem chartExponent_nonneg (c : Cone) (m : semigroup (face c)) (i : Fin 3) :
    0 ≤ dot m.val.toAdd (rays (coneRays c i)) :=
  m.property _ ((mem_face c _).mpr ⟨i, rfl⟩)

private theorem sum_dual_pair (c : Cone) (z : Fin 3 → ℤ) (i : Fin 3) :
    dot (∑ j, z j • dual c j) (rays (coneRays c i)) = z i := by
  rw [dot_sum]
  simp_rw [dot_zsmul, dot_dual]
  simp [mul_ite]

private noncomputable def chartExponents (c : Cone) :
    semigroup (face c) ≃* Multiplicative (Fin 3 →₀ ℕ) where
  toFun m := Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm (chartExponent c m))
  invFun n := ⟨Multiplicative.ofAdd (∑ i, (n.toAdd i : ℤ) • dual c i), by
    intro r hr
    obtain ⟨i, rfl⟩ := (mem_face c r).mp hr
    change 0 ≤ dot (∑ j, (n.toAdd j : ℤ) • dual c j) (rays (coneRays c i))
    rw [sum_dual_pair]
    exact Int.natCast_nonneg _⟩
  left_inv m := by
    apply Subtype.ext
    change Multiplicative.ofAdd (∑ j, ((chartExponent c m j : ℕ) : ℤ) • dual c j) = m.val
    simp_rw [chartExponent, Int.toNat_of_nonneg (chartExponent_nonneg c m _)]
    exact congrArg Multiplicative.ofAdd (expand_dual c m.val.toAdd)
  right_inv n := by
    change Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm _) = n
    apply congrArg Multiplicative.ofAdd
    apply Finsupp.ext
    intro i
    simp only [Finsupp.coe_equivFunOnFinite_symm, chartExponent]
    change (dot (∑ j, (n.toAdd j : ℤ) • dual c j) (rays (coneRays c i))).toNat = n.toAdd i
    rw [sum_dual_pair, Int.toNat_natCast]
  map_mul' m n := by
    change Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm _) =
      Multiplicative.ofAdd (Finsupp.equivFunOnFinite.symm _ + Finsupp.equivFunOnFinite.symm _)
    apply congrArg Multiplicative.ofAdd
    apply Finsupp.ext
    intro i
    change chartExponent c (m * n) i = chartExponent c m i + chartExponent c n i
    unfold chartExponent
    change (dot (m.val.toAdd + n.val.toAdd) (rays (coneRays c i))).toNat = _
    rw [dot_add, Int.toNat_add (chartExponent_nonneg c m i) (chartExponent_nonneg c n i)]

private noncomputable def polynomialChart (c : Cone) :
    chartRing (face c) ≃ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
  (MonoidAlgebra.domCongr ℂ ℂ (chartExponents c)).trans
    (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin 3 →₀ ℕ)).symm

private abbrev orbitVariables (c : Cone) (B : Finset Ray) :=
  { k : Fin 3 // coneRays c k ∉ B }

private noncomputable def orbitPolynomialProjection (c : Cone) (B : Finset Ray) :
    MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (orbitVariables c B) ℂ :=
  MvPolynomial.aeval fun k =>
    if h : coneRays c k ∉ B then MvPolynomial.X ⟨k, h⟩ else 0

private theorem orbitPolynomialProjection_surj (c : Cone) (B : Finset Ray) :
    Function.Surjective (orbitPolynomialProjection c B) := by
  let s : MvPolynomial (orbitVariables c B) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ :=
    MvPolynomial.rename Subtype.val
  have hs : (orbitPolynomialProjection c B).comp s = AlgHom.id ℂ _ := by
    ext k
    simp [s, orbitPolynomialProjection, k.property]
  intro p
  exact ⟨s p, DFunLike.congr_fun hs p⟩

private noncomputable def orbitChartInclusion (c : Cone) (B : Finset Ray) :
    Spec (CommRingCat.of (MvPolynomial (orbitVariables c B) ℂ)) ⟶ chart (face c) :=
  Spec.map (CommRingCat.ofHom
    ((orbitPolynomialProjection c B).comp (polynomialChart c).toAlgHom).toRingHom)

private theorem orbitChart_closed (c : Cone) (B : Finset Ray) :
    IsClosedImmersion (orbitChartInclusion c B) :=
  IsClosedImmersion.spec_of_surjective _
    ((orbitPolynomialProjection_surj c B).comp (polynomialChart c).surjective)

private theorem polynomialSpec_smooth (σ : Type) [Finite σ] :
    Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial σ ℂ)))) := by
  classical
  letI : Fintype σ := Fintype.ofFinite σ
  rw [HasRingHomProperty.Spec_iff (P := @Smooth.{0}) (Q := RingHom.Smooth)]
  change (algebraMap ℂ (MvPolynomial σ ℂ)).Smooth
  rw [RingHom.smooth_algebraMap]
  constructor <;> infer_instance

private theorem fanSmooth : Smooth fanBase := by
  letI : IsAffine LocalComplexBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  letI (i : fanGlue.openCover.I₀) : IsAffine (fanGlue.openCover.X i) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (chartRing (face i)))))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{0})
    (Q := RingHom.Smooth) (f := fanBase) fanGlue.openCover
  intro i
  change Cone at i
  change RingHom.Smooth ((fanGlue.ι i ≫ fanBase).appTop).hom
  rw [fanBase_chart]
  haveI : IsAffine (localTorusSpec (semigroup (face i))) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (chartRing (face i)))))
  apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0}) (Q := RingHom.Smooth)
    (f := localTorusBase (semigroup (face i)))).mp
  change Smooth (Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing (face i)))))
  rw [HasRingHomProperty.Spec_iff (P := @Smooth.{0}) (Q := RingHom.Smooth)]
  change (algebraMap ℂ (chartRing (face i))).Smooth
  rw [RingHom.smooth_algebraMap]
  letI : Algebra.Smooth ℂ (MvPolynomial (Fin 3) ℂ) := by constructor <;> infer_instance
  exact Algebra.Smooth.of_equiv (polynomialChart i).symm

private def orderedPairing {Γ : Type} [AddCommGroup Γ] (v : Coord) (w : Fin 3 → Γ) : Γ :=
  v 0 • w 0 + v 1 • w 1 + v 2 • w 2

private theorem subdivision {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (a b c : Γ) (hca : c ≤ a) (hcb : c ≤ b) (hc : c ≤ 0) :
    (0 ≤ a ∧ 0 ≤ b - c ∧ 0 ≤ -c) ∨
    (0 ≤ a + b - c ∧ 0 ≤ a - c ∧ 0 ≤ -a) ∨
    (0 ≤ c - (a + b) ∧ 0 ≤ a - c ∧ 0 ≤ b - c) := by
  by_cases ha : 0 ≤ a
  · exact Or.inl ⟨ha, sub_nonneg.mpr hcb, neg_nonneg.mpr hc⟩
  by_cases hab : c ≤ a + b
  · exact Or.inr (Or.inl ⟨sub_nonneg.mpr hab, sub_nonneg.mpr hca, neg_nonneg.mpr (le_of_not_ge ha)⟩)
  exact Or.inr (Or.inr ⟨sub_nonneg.mpr (le_of_not_ge hab), sub_nonneg.mpr hca, sub_nonneg.mpr hcb⟩)

private theorem fan_complete {Γ : Type} [AddCommGroup Γ] [LinearOrder Γ] [IsOrderedAddMonoid Γ]
    (w : Fin 3 → Γ) : ∃ c : Cone, ∀ i : Fin 3, 0 ≤ orderedPairing (dual c i) w := by
  let a := w 0
  let b := w 1
  let c := w 2
  suffices (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c) ∨
      (a ≤ b ∧ a ≤ c ∧ a ≤ 0) ∨ (b ≤ c ∧ b ≤ a ∧ b ≤ 0) ∨
      (c ≤ a ∧ c ≤ b ∧ c ≤ 0) by
    rcases this with ⟨ha, hb, hc⟩ | ⟨hab, hac, ha⟩ | ⟨hbc, hba, hb⟩ | ⟨hca, hcb, hc⟩
    · refine ⟨0, fun i => ?_⟩
      fin_cases i <;> simpa [orderedPairing, dual, a, b, c] using ‹_›
    · rcases subdivision b c a hab hac ha with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
      · refine ⟨4, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
      · refine ⟨5, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
      · refine ⟨6, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
    · rcases subdivision c a b hbc hba hb with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
      · refine ⟨7, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
      · refine ⟨8, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
      · refine ⟨9, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
    · rcases subdivision a b c hca hcb hc with ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩ | ⟨h₀, h₁, h₂⟩
      · refine ⟨1, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
      · refine ⟨2, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
      · refine ⟨3, fun i => ?_⟩
        fin_cases i <;> first
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using h₀
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₁
          | simpa [orderedPairing, dual, a, b, c, sub_eq_add_neg, add_comm] using h₂
  rcases le_total a b with hab | hba
  · rcases le_total a c with hac | hca
    · rcases le_total 0 a with ha | ha
      · exact Or.inl ⟨ha, ha.trans hab, ha.trans hac⟩
      · exact Or.inr (Or.inl ⟨hab, hac, ha⟩)
    · rcases le_total 0 c with hc | hc
      · exact Or.inl ⟨hc.trans hca, hc.trans (hca.trans hab), hc⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hca, hca.trans hab, hc⟩))
  · rcases le_total b c with hbc | hcb
    · rcases le_total 0 b with hb | hb
      · exact Or.inl ⟨hb.trans hba, hb, hb.trans hbc⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hbc, hba, hb⟩))
    · rcases le_total 0 c with hc | hc
      · exact Or.inl ⟨hc.trans (hcb.trans hba), hc.trans hcb, hc⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hcb.trans hba, hcb, hc⟩))

private def chartGenerator (c : Cone) (k : Fin 3) : semigroup (face c) :=
  ⟨Multiplicative.ofAdd (dual c k), by
    intro r hr
    obtain ⟨j, rfl⟩ := (mem_face c r).mp hr
    simp [dot_dual]
    split_ifs <;> decide⟩

private theorem chartGenerator_exponent (c : Cone) (k j : Fin 3) :
    chartExponent c (chartGenerator c k) j = if k = j then 1 else 0 := by
  change (dot (dual c k) (rays (coneRays c j))).toNat = _
  rw [dot_dual]
  split_ifs <;> rfl

private theorem polynomialChart_generator (c : Cone) (k : Fin 3) :
    polynomialChart c (MonoidAlgebra.of ℂ _ (chartGenerator c k)) = MvPolynomial.X k := by
  have hm : Finsupp.equivFunOnFinite.symm (chartExponent c (chartGenerator c k)) =
      Finsupp.single k 1 := by
    ext j
    simp [chartGenerator_exponent, Finsupp.single_apply]
  apply (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (Fin 3 →₀ ℕ)).injective
  simp only [polynomialChart, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply,
    MonoidAlgebra.of_apply, MonoidAlgebra.domCongr_single]
  change MonoidAlgebra.single (Multiplicative.ofAdd
    (Finsupp.equivFunOnFinite.symm (chartExponent c (chartGenerator c k)))) (1 : ℂ) = _
  rw [hm]
  change _ = AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ _
    (AddMonoidAlgebra.single (Finsupp.single k 1) 1)
  rw [AddMonoidAlgebra.toMultiplicativeAlgEquiv_single]

private theorem chartRing_hom_ext {A : Type} [CommRing A] [Algebra ℂ A] (c : Cone)
    {f g : chartRing (face c) →ₐ[ℂ] A}
    (h : ∀ k, f (MonoidAlgebra.of ℂ _ (chartGenerator c k)) =
      g (MonoidAlgebra.of ℂ _ (chartGenerator c k))) : f = g := by
  have he : f.comp (polynomialChart c).symm.toAlgHom =
      g.comp (polynomialChart c).symm.toAlgHom := by
    apply MvPolynomial.algHom_ext
    intro k
    rw [← polynomialChart_generator c k]
    simpa using h k
  apply AlgHom.ext
  intro x
  have hx := DFunLike.congr_fun he (polynomialChart c x)
  simpa using hx

private def annihilates (B : Finset Ray) (m : Lattice 3) : Prop :=
  ∀ r ∈ B, dot m.toAdd (rays r) = 0

private instance annihilatesDecidable (B : Finset Ray) (m : Lattice 3) :
    Decidable (annihilates B m) :=
  inferInstanceAs (Decidable (∀ r ∈ B, dot m.toAdd (rays r) = 0))

private theorem annihilates_mul {F B : Finset Ray} (h : B ⊆ F) (m n : semigroup F) :
    annihilates B (m * n).val ↔ annihilates B m.val ∧ annihilates B n.val := by
  simp only [annihilates, Submonoid.coe_mul]
  constructor
  · intro he
    constructor <;> intro r hr <;> have hmn := he r hr <;>
      change dot (m.val.toAdd + n.val.toAdd) (rays r) = 0 at hmn <;>
      rw [dot_add] at hmn <;> have hm := m.property r (h hr) <;>
      have hn := n.property r (h hr) <;> omega
  · intro ⟨hm, hn⟩ r hr
    change dot (m.val.toAdd + n.val.toAdd) (rays r) = 0
    rw [dot_add, hm r hr, hn r hr, add_zero]

private def zeroedCharacter {A : Type} [MonoidWithZero A]
    {F B : Finset Ray} (h : B ⊆ F) (χ : Lattice 3 →* A) : semigroup F →* A where
  toFun m := if annihilates B m.val then χ m.val else 0
  map_one' := by simp [annihilates, dot]
  map_mul' m n := by
    change (if annihilates B (m * n).val then χ (m * n).val else 0) =
      (if annihilates B m.val then χ m.val else 0) * (if annihilates B n.val then χ n.val else 0)
    simp only [annihilates_mul h m n]
    by_cases m0 : annihilates B m.val <;> by_cases n0 : annihilates B n.val <;>
      simp [m0, n0]

private theorem annihilates_generator (c : Cone) {B : Finset Ray} (hB : B ⊆ face c) (k : Fin 3) :
    annihilates B (chartGenerator c k).val ↔ coneRays c k ∉ B := by
  constructor
  · intro ha hk
    simpa [chartGenerator, dot_dual] using ha _ hk
  · intro hk r hr
    obtain ⟨j, rfl⟩ := (mem_face c r).mp (hB hr)
    have hn : k ≠ j := fun e => hk (e ▸ hr)
    simp [chartGenerator, dot_dual, hn]

private theorem overlapMap_closed (i j : Cone) :
    IsClosedImmersion (pullback.mapDesc (fanGlue.ι i) (fanGlue.ι j) fanBase) := by
  let e := (overlap_isPullback i j).isoPullback
  let e' := pullback.congrHom (fanBase_chart i) (fanBase_chart j) ≪≫
    pullbackSpecIso ℂ (chartRing (face i)) (chartRing (face j))
  have h : e.hom ≫ pullback.mapDesc (fanGlue.ι i) (fanGlue.ι j) fanBase =
      Spec.map (CommRingCat.ofHom (overlapRingMap i j).toRingHom) ≫ e'.inv := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.comp_id, e,
        IsPullback.isoPullback_hom_fst]
      unfold e'
      rw [Iso.trans_inv, Category.assoc, show (pullback.congrHom (fanBase_chart i) (fanBase_chart j)).inv ≫
          pullback.fst _ _ = pullback.fst _ _ by
            simp [pullback.congrHom, pullback.map]
            exact (pullback.lift_fst _ _ _).symm,
        show (pullbackSpecIso ℂ (chartRing (face i)) (chartRing (face j))).inv ≫
          pullback.fst (localTorusBase (semigroup (face i))) (localTorusBase (semigroup (face j))) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := ℂ)
            (A := chartRing (face i)) (B := chartRing (face j)))) from
            pullbackSpecIso_inv_fst ℂ (chartRing (face i)) (chartRing (face j)),
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      change faceMap (leftOverlap i j) = Spec.map (CommRingCat.ofHom
        ((overlapRingMap i j).comp Algebra.TensorProduct.includeLeft).toRingHom)
      rw [overlapRingMap, Algebra.TensorProduct.lift_comp_includeLeft]
      rfl
    · simp only [Category.assoc, pullback.lift_snd, Category.comp_id, e,
        IsPullback.isoPullback_hom_snd]
      unfold e'
      rw [Iso.trans_inv, Category.assoc, show (pullback.congrHom (fanBase_chart i) (fanBase_chart j)).inv ≫
          pullback.snd _ _ = pullback.snd _ _ by
            simp [pullback.congrHom, pullback.map]
            exact (pullback.lift_snd _ _ _).symm,
        show (pullbackSpecIso ℂ (chartRing (face i)) (chartRing (face j))).inv ≫
          pullback.snd (localTorusBase (semigroup (face i))) (localTorusBase (semigroup (face j))) =
          Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := ℂ)
            (A := chartRing (face i)) (B := chartRing (face j))).toRingHom) from
            pullbackSpecIso_inv_snd ℂ (chartRing (face i)) (chartRing (face j)),
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      have hh : (overlapRingMap i j).comp Algebra.TensorProduct.includeRight =
          chartRingMap (rightOverlap i j) := by
        apply (MonoidAlgebra.lift ℂ (chartRing (overlap i j)) (semigroup (face j))).symm.injective
        apply MonoidHom.ext
        intro m
        change (overlapRingMap i j) (1 ⊗ₜ[ℂ] MonoidAlgebra.of ℂ _ m) =
          chartRingMap (rightOverlap i j) (MonoidAlgebra.of ℂ _ m)
        simp [overlapRingMap, Algebra.TensorProduct.lift_tmul]
      change faceMap (rightOverlap i j) = Spec.map (CommRingCat.ofHom
        ((overlapRingMap i j).comp Algebra.TensorProduct.includeRight).toRingHom)
      rw [hh]
      rfl
  apply (MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.hom _).mp
  rw [h]
  letI := overlapSpec_closed i j
  infer_instance

private theorem fanSeparated : IsSeparated fanBase := by
  let Q : AffineTargetMorphismProperty :=
    fun X _ f ↦ IsAffine X ∧ Function.Surjective (f.appTop)
  letI : HasAffineProperty @IsClosedImmersion Q := IsClosedImmersion.hasAffineProperty
  letI : Q.IsLocal := HasAffineProperty.isLocal_affineProperty @IsClosedImmersion
  letI : IsAffine LocalComplexBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  letI (i : fanGlue.openCover.I₀) : IsAffine (fanGlue.openCover.X i) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (chartRing (face i)))))
  rw [IsSeparated.isSeparated_eq_diagonal_isClosedImmersion,
    ← HasAffineProperty.diagonal_iff (Q := Q) @IsClosedImmersion]
  refine AffineTargetMorphismProperty.diagonal_of_openCover_source (Q := Q) fanBase fanGlue.openCover ?_
  intro i j
  exact (HasAffineProperty.iff_of_isAffine (P := @IsClosedImmersion)).mp
    (overlapMap_closed i j)

private def coordinateBasis (k : Fin 3) : Coord := fun j => if k = j then 1 else 0

private theorem orderedPairing_addHom {Γ : Type} [AddCommGroup Γ] (f : Coord →+ Γ)
    (m : Coord) : orderedPairing m (fun k => f (coordinateBasis k)) = f m := by
  have h : m 0 • coordinateBasis 0 + m 1 • coordinateBasis 1 + m 2 • coordinateBasis 2 = m := by
    ext k
    fin_cases k <;> simp [coordinateBasis]
  conv_rhs => rw [← h]
  simp only [orderedPairing, map_add, map_zsmul]

private def characterOfCoordinates {K : Type} [Field K] (c : Cone)
    (u : Fin 3 → Kˣ) : Lattice 3 →* Kˣ where
  toFun m := ∏ k, u k ^ dot m.toAdd (rays (coneRays c k))
  map_one' := by simp [dot]
  map_mul' m n := by
    change (∏ k, u k ^ dot (m.toAdd + n.toAdd) (rays (coneRays c k))) = _
    simp_rw [dot_add, zpow_add]
    exact Finset.prod_mul_distrib

private theorem characterOfCoordinates_dual {K : Type} [Field K] (c : Cone)
    (u : Fin 3 → Kˣ) (k : Fin 3) :
    characterOfCoordinates c u (Multiplicative.ofAdd (dual c k)) = u k := by
  unfold characterOfCoordinates
  change (∏ j, u j ^ dot (dual c k) (rays (coneRays c j))) = u k
  simp only [dot_dual, apply_ite (fun n : ℤ => u _ ^ n), zpow_zero, zpow_one]
  simp [Finset.prod_ite_eq']

private theorem coneRays_injective : ∀ c, Function.Injective (coneRays c) := by decide

private noncomputable def zeroRays {K : Type} [Field K] (c : Cone) (x : Fin 3 → K) : Finset Ray := by
  classical
  exact (Finset.univ.filter (fun k => x k = 0)).image (coneRays c)

private theorem zeroRays_subset {K : Type} [Field K] (c : Cone) (x : Fin 3 → K) :
    zeroRays c x ⊆ face c := by
  classical
  exact Finset.image_subset_image (Finset.filter_subset _ _)

private theorem mem_zeroRays {K : Type} [Field K] (c : Cone) (x : Fin 3 → K) (k : Fin 3) :
    coneRays c k ∈ zeroRays c x ↔ x k = 0 := by
  classical
  simp [zeroRays, (coneRays_injective c).eq_iff]

private def characterWeight {K G : Type} [Field K] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (χ : Lattice 3 →* Kˣ) (B : Finset Ray) :
    Coord →+ Lex (ℤ × (Additive Gˣ)ᵒᵈ) where
  toFun m := toLex (dot m (∑ r ∈ B, rays r), Additive.ofMul (Units.map v.toMonoidHom
    (χ (Multiplicative.ofAdd m))))
  map_zero' := by
    change toLex (dot 0 _, Additive.ofMul (Units.map v.toMonoidHom (χ 1))) =
      toLex (0, Additive.ofMul 1)
    simp [dot]
  map_add' m n := by
    change toLex (dot (m + n) _, Additive.ofMul
        (Units.map v.toMonoidHom (χ (Multiplicative.ofAdd m * Multiplicative.ofAdd n)))) =
      toLex (dot m _ + dot n _, Additive.ofMul
        (Units.map v.toMonoidHom (χ (Multiplicative.ofAdd m)) *
          Units.map v.toMonoidHom (χ (Multiplicative.ofAdd n))))
    rw [dot_add, map_mul, map_mul]

private theorem dot_rays_sum (m : Coord) (B : Finset Ray) :
    dot m (∑ r ∈ B, rays r) = ∑ r ∈ B, dot m (rays r) := by
  rw [dot_comm, dot_sum]
  exact Finset.sum_congr rfl fun _ _ => dot_comm _ _

private theorem integralChart_exists {K G : Type} [Field K] [LinearOrderedCommGroupWithZero G]
    (v : Valuation K G) (χ : Lattice 3 →* Kˣ) (i : Cone) (B : Finset Ray)
    (hB : B ⊆ face i) :
    ∃ (j : Cone) (hj : B ⊆ face j), ∀ k,
      v (zeroedCharacter hj ((Units.coeHom K).comp χ) (chartGenerator j k)) ≤ 1 := by
  let w := characterWeight v χ B
  obtain ⟨j, hj⟩ := fan_complete (fun k => w (coordinateBasis k))
  have h (k : Fin 3) : 0 ≤ w (dual j k) := by
    simpa only [orderedPairing_addHom] using hj k
  have h' (k : Fin 3) := Prod.Lex.toLex_le_toLex'.mp (h k)
  have hBi : B ⊆ face j := support_subset_of_sum i j B hB (fun k => (h' k).1)
  refine ⟨j, hBi, fun k => ?_⟩
  change v (if annihilates B (chartGenerator j k).val then
    (χ (Multiplicative.ofAdd (dual j k)) : K) else 0) ≤ 1
  split_ifs with he
  · have hz : dot (dual j k) (∑ r ∈ B, rays r) = 0 := by
      rw [dot_rays_sum]
      exact Finset.sum_eq_zero fun r hr => he r hr
    have hv := (h' k).2 hz.symm
    change (Units.map v.toMonoidHom (χ (Multiplicative.ofAdd (dual j k))) : Gˣ) ≤ 1 at hv
    exact hv
  · simp

private noncomputable def faceEvaluation {K : Type} [Field K] [Algebra ℂ K]
    {F B : Finset Ray} (h : B ⊆ F) (χ : Lattice 3 →* Kˣ) : chartRing F →ₐ[ℂ] K :=
  MonoidAlgebra.lift ℂ K _ (zeroedCharacter h ((Units.coeHom K).comp χ))

private theorem faceEvaluation_comp {K : Type} [Field K] [Algebra ℂ K]
    {F H B : Finset Ray} (h : F ⊆ H) (hB : B ⊆ F) (χ : Lattice 3 →* Kˣ) :
    (faceEvaluation hB χ).comp (chartRingMap h) = faceEvaluation (hB.trans h) χ := by
  apply (MonoidAlgebra.lift ℂ K (semigroup H)).symm.injective
  apply MonoidHom.ext
  intro m
  change faceEvaluation hB χ (chartRingMap h (MonoidAlgebra.of ℂ _ m)) =
    faceEvaluation (hB.trans h) χ (MonoidAlgebra.of ℂ _ m)
  rw [show chartRingMap h (MonoidAlgebra.of ℂ _ m) =
    MonoidAlgebra.of ℂ _ (monoidInclusion h m) by simp [MonoidAlgebra.of_apply]]
  simp only [faceEvaluation, MonoidAlgebra.lift_of]
  rfl

private theorem chartEvaluation_eq {K : Type} [Field K] [Algebra ℂ K]
    (i : Cone) (a : chartRing (face i) →ₐ[ℂ] K) :
    ∃ (B : Finset Ray) (hB : B ⊆ face i) (χ : Lattice 3 →* Kˣ), faceEvaluation hB χ = a := by
  classical
  let x (k : Fin 3) := a (MonoidAlgebra.of ℂ _ (chartGenerator i k))
  let B := zeroRays i x
  let u (k : Fin 3) : Kˣ := if h : x k = 0 then 1 else Units.mk0 (x k) h
  refine ⟨B, zeroRays_subset i x, characterOfCoordinates i u, ?_⟩
  apply chartRing_hom_ext
  intro k
  simp only [faceEvaluation, MonoidAlgebra.lift_of]
  change (if annihilates B (chartGenerator i k).val then
    (characterOfCoordinates i u (Multiplicative.ofAdd (dual i k)) : K) else 0) = x k
  have hA : annihilates B (chartGenerator i k).val ↔ x k ≠ 0 :=
    (annihilates_generator i (zeroRays_subset i x) k).trans (not_congr (mem_zeroRays i x k))
  simp only [hA, characterOfCoordinates_dual]
  by_cases h : x k = 0 <;> simp [u, h]

private theorem specMap_injective {A D : CommRingCat} {f g : A ⟶ D}
    (h : Spec.map f = Spec.map g) : f = g :=
  Quiver.Hom.op_inj (Scheme.Spec.map_injective (show Scheme.Spec.map f.op = Scheme.Spec.map g.op from h))

private theorem exists_specMap {A D : CommRingCat} (g : Spec D ⟶ Spec A) :
    ∃ f : A ⟶ D, Spec.map f = g := by
  let f := Scheme.Spec.preimage (X := Opposite.op D) (Y := Opposite.op A) g
  exact ⟨f.unop, Scheme.Spec.map_preimage g⟩

private theorem fanValuativeExistence : ValuativeCriterion.Existence fanBase := by
  intro S
  classical
  let A := CommRingCat.of S.R
  let K := CommRingCat.of S.K
  let aK : A ⟶ K := CommRingCat.ofHom (algebraMap S.R S.K)
  obtain ⟨base, hbase⟩ := exists_specMap S.i₂
  letI : Algebra ℂ S.R := base.hom.toAlgebra
  letI : Algebra ℂ S.K := (base ≫ aK).hom.toAlgebra
  let rK : S.R →ₐ[ℂ] S.K := ⟨aK.hom, fun _ => rfl⟩
  let x : Spec K := (default : PrimeSpectrum S.K)
  let i : Cone := fanGlue.openCover.idx (S.i₁ x)
  have hr : Set.range S.i₁ ⊆ Set.range (fanGlue.ι i) := by
    rintro _ ⟨p, rfl⟩
    have hp : p = x := Subsingleton.elim (α := PrimeSpectrum S.K) p x
    rw [hp]
    exact fanGlue.openCover.covers (S.i₁ x)
  letI : IsOpenImmersion (fanGlue.ι i) := fanGlue.ι_isOpenImmersion i
  let u := IsOpenImmersion.lift (fanGlue.ι i) S.i₁ hr
  have hu : u ≫ fanGlue.ι i = S.i₁ := IsOpenImmersion.lift_fac (fanGlue.ι i) S.i₁ hr
  obtain ⟨a, ha⟩ := exists_specMap u
  have hbase' : CommRingCat.ofHom (algebraMap ℂ (chartRing (face i))) ≫ a = base ≫ aK := by
    apply specMap_injective
    rw [Spec.map_comp, Spec.map_comp, ha, hbase]
    change u ≫ localTorusBase (semigroup (face i)) = _
    rw [← fanBase_chart, ← Category.assoc, hu]
    exact S.commSq.w
  let a' : chartRing (face i) →ₐ[ℂ] S.K :=
    ⟨a.hom, fun t => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hbase') t⟩
  obtain ⟨B, hB, χ, hχ⟩ := chartEvaluation_eq i a'
  let v := ValuationRing.valuation S.R S.K
  obtain ⟨j, hj, hval⟩ := integralChart_exists v χ i B hB
  let bj := faceEvaluation hj χ
  have hex (k : Fin 3) : ∃ y : S.R, rK y = bj (MonoidAlgebra.of ℂ _ (chartGenerator j k)) := by
    apply (ValuationRing.mem_integer_iff S.R S.K _).mp
    rw [Valuation.mem_integer_iff]
    simpa only [bj, faceEvaluation, MonoidAlgebra.lift_of] using hval k
  choose y hy using hex
  let b : chartRing (face j) →ₐ[ℂ] S.R :=
    (MvPolynomial.aeval y).comp (polynomialChart j).toAlgHom
  have hb : rK.comp b = bj := by
    apply chartRing_hom_ext
    intro k
    change rK (MvPolynomial.aeval y
      (polynomialChart j (MonoidAlgebra.of ℂ _ (chartGenerator j k)))) = _
    rw [polynomialChart_generator, MvPolynomial.aeval_X]
    exact hy k
  let hBij : B ⊆ overlap i j := fun _ h => Finset.mem_inter.mpr ⟨hB h, hj h⟩
  let z := Spec.map (CommRingCat.ofHom (faceEvaluation hBij χ).toRingHom)
  have hz₁ : z ≫ faceMap (leftOverlap i j) = u := by
    rw [← ha]
    change Spec.map (CommRingCat.ofHom (faceEvaluation hBij χ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartRingMap (leftOverlap i j)).toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom
      ((faceEvaluation hBij χ).comp (chartRingMap (leftOverlap i j))).toRingHom) = _
    rw [faceEvaluation_comp, hχ]
    rfl
  have hz₂ : z ≫ faceMap (rightOverlap i j) = Spec.map (CommRingCat.ofHom bj.toRingHom) := by
    change Spec.map (CommRingCat.ofHom (faceEvaluation hBij χ).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (chartRingMap (rightOverlap i j)).toRingHom) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom
      ((faceEvaluation hBij χ).comp (chartRingMap (rightOverlap i j))).toRingHom) = _
    rw [faceEvaluation_comp]
  apply CommSq.HasLift.mk'
  refine ⟨Spec.map (CommRingCat.ofHom b.toRingHom) ≫ fanGlue.ι j, ?_, ?_⟩
  · change Spec.map aK ≫ Spec.map (CommRingCat.ofHom b.toRingHom) ≫ fanGlue.ι j = S.i₁
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom (rK.comp b).toRingHom) ≫ fanGlue.ι j = S.i₁
    rw [hb, ← hz₂, Category.assoc, ← fanFaceEq i j (leftOverlap i j) (rightOverlap i j),
      ← Category.assoc, hz₁, hu]
  · rw [Category.assoc, fanBase_chart, ← hbase]
    change Spec.map (CommRingCat.ofHom b.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing (face j)))) = _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    change Spec.map (CommRingCat.ofHom (b.toRingHom.comp (algebraMap ℂ (chartRing (face j))))) = _
    exact congrArg (fun f : ℂ →+* S.R => Spec.map (CommRingCat.ofHom f)) b.comp_algebraMap

private theorem fanProper : IsProper fanBase := by
  letI := fanQuasiCompact
  letI := fanSmooth
  letI := fanSeparated
  letI := UniversallyClosed.of_valuativeCriterion fanBase fanValuativeExistence
  exact ⟨⟩


private noncomputable def primeRays (c : Cone) (p : chart (face c)) : Finset Ray := by
  classical
  exact (Finset.univ.filter fun k : Fin 3 =>
    MonoidAlgebra.of ℂ _ (chartGenerator c k) ∈ p.asIdeal).image (coneRays c)

private theorem mem_primeRays (c : Cone) (p : chart (face c)) (k : Fin 3) :
    coneRays c k ∈ primeRays c p ↔
      MonoidAlgebra.of ℂ _ (chartGenerator c k) ∈ p.asIdeal := by
  classical
  simp [primeRays, (coneRays_injective c).eq_iff]

private theorem primeRays_subset (c : Cone) (p : chart (face c)) : primeRays c p ⊆ face c := by
  classical
  exact Finset.image_subset_image (Finset.filter_subset _ _)

private theorem of_character_isUnit {F : Finset Ray} (m : semigroup F)
    (h : annihilates F m.val) : IsUnit (MonoidAlgebra.of ℂ _ m) := by
  let n : semigroup F := ⟨m.val⁻¹, fun r hr => by
    change 0 ≤ dot (-m.val.toAdd) (rays r)
    rw [dot_neg, h r hr, neg_zero]⟩
  have hm : m * n = 1 := Subtype.ext (by change m.val * m.val⁻¹ = 1; simp)
  exact (isUnit_iff_exists_inv.mpr ⟨MonoidAlgebra.of ℂ _ n, by rw [← map_mul, hm, map_one]⟩)

private theorem character_mem_prime_iff {F : Finset Ray} (p : chart F) (m n : semigroup F)
    (h : ∀ r ∈ F, dot m.val.toAdd (rays r) = dot n.val.toAdd (rays r)) :
    MonoidAlgebra.of ℂ _ m ∈ p.asIdeal ↔ MonoidAlgebra.of ℂ _ n ∈ p.asIdeal := by
  let u : semigroup F := ⟨n.val⁻¹ * m.val, fun r hr => by
    change 0 ≤ dot (-n.val.toAdd + m.val.toAdd) (rays r)
    rw [dot_add, dot_neg, h r hr, neg_add_cancel]⟩
  have hu : annihilates F u.val := by
    intro r hr
    change dot (-n.val.toAdd + m.val.toAdd) (rays r) = 0
    rw [dot_add, dot_neg, h r hr, neg_add_cancel]
  have hm : n * u = m := Subtype.ext (by change n.val * (n.val⁻¹ * m.val) = m.val; simp)
  rw [← hm, map_mul, p.isPrime.mul_mem_iff_mem_or_mem]
  have hn : MonoidAlgebra.of ℂ _ u ∉ p.asIdeal :=
    fun hmem => p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hmem (of_character_isUnit u hu))
  exact or_iff_left hn

private theorem faceMap_mem_generator {F : Finset Ray} {c : Cone} (h : F ⊆ face c)
    (p : chart F) (k : Fin 3) :
    MonoidAlgebra.of ℂ _ (chartGenerator c k) ∈ (faceMap h p).asIdeal ↔
      MonoidAlgebra.of ℂ _ (monoidInclusion h (chartGenerator c k)) ∈ p.asIdeal := by
  change MonoidAlgebra.mapDomainRingHom ℂ (monoidInclusion h)
    (MonoidAlgebra.of ℂ _ (chartGenerator c k)) ∈ p.asIdeal ↔ _
  simp [MonoidAlgebra.of_apply]

private theorem primeRays_faceMap_subset {F : Finset Ray} {c : Cone} (h : F ⊆ face c)
    (p : chart F) : primeRays c (faceMap h p) ⊆ F := by
  intro r hr
  obtain ⟨k, rfl⟩ := (mem_face c r).mp (primeRays_subset c _ hr)
  by_contra hn
  have hu : annihilates F (monoidInclusion h (chartGenerator c k)).val := by
    intro s hs
    obtain ⟨j, rfl⟩ := (mem_face c s).mp (h hs)
    have hkj : k ≠ j := fun he => hn (he ▸ hs)
    change dot (dual c k) (rays (coneRays c j)) = 0
    simp [dot_dual, hkj]
  have hm := (faceMap_mem_generator h p k).mp ((mem_primeRays c _ k).mp hr)
  exact p.isPrime.ne_top (p.asIdeal.eq_top_of_isUnit_mem hm (of_character_isUnit _ hu))

private theorem primeRays_faceMap_eq {F : Finset Ray} {i j : Cone}
    (hi : F ⊆ face i) (hj : F ⊆ face j) (p : chart F) :
    primeRays i (faceMap hi p) = primeRays j (faceMap hj p) := by
  ext r
  by_cases hr : r ∈ F
  · obtain ⟨k, hk⟩ := (mem_face i r).mp (hi hr)
    obtain ⟨l, hl⟩ := (mem_face j r).mp (hj hr)
    conv_lhs => rw [← hk, mem_primeRays, faceMap_mem_generator]
    conv_rhs => rw [← hl, mem_primeRays, faceMap_mem_generator]
    apply character_mem_prime_iff
    intro s hs
    obtain ⟨a, ha⟩ := (mem_face i s).mp (hi hs)
    obtain ⟨b, hb⟩ := (mem_face j s).mp (hj hs)
    change dot (dual i k) (rays s) = dot (dual j l) (rays s)
    have e₁ : k = a ↔ r = s := by rw [← hk, ← ha, (coneRays_injective i).eq_iff]
    have e₂ : l = b ↔ r = s := by rw [← hl, ← hb, (coneRays_injective j).eq_iff]
    have h₁ : dot (dual i k) (rays s) = if k = a then 1 else 0 := ha ▸ dot_dual i k a
    have h₂ : dot (dual j l) (rays s) = if l = b then 1 else 0 := hb ▸ dot_dual j l b
    rw [h₁, h₂]
    by_cases h : r = s <;> simp [e₁, e₂, h]
  · exact iff_of_false (fun h => hr (primeRays_faceMap_subset hi p h))
      (fun h => hr (primeRays_faceMap_subset hj p h))

private theorem primeRays_descend {i j : Cone} {p : chart (face i)} {q : chart (face j)}
    (h : fanGlue.ι i p = fanGlue.ι j q) : primeRays i p = primeRays j q := by
  obtain ⟨x, hx, hy⟩ := Scheme.Pullback.exists_preimage_pullback p q h
  let e := (overlap_isPullback i j).isoPullback
  let y := e.inv x
  have h₁ : faceMap (leftOverlap i j) y = p := by
    rw [← hx]
    exact congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _))
      (show e.inv ≫ faceMap (leftOverlap i j) = pullback.fst _ _ by
        rw [← IsPullback.isoPullback_hom_fst (overlap_isPullback i j), Iso.inv_hom_id_assoc])) x
  have h₂ : faceMap (rightOverlap i j) y = q := by
    rw [← hy]
    exact congrFun (congrArg (fun f : _ ⟶ _ => (f : _ → _))
      (show e.inv ≫ faceMap (rightOverlap i j) = pullback.snd _ _ by
        rw [← IsPullback.isoPullback_hom_snd (overlap_isPullback i j), Iso.inv_hom_id_assoc])) x
  rw [← h₁, ← h₂, primeRays_faceMap_eq]

private def localOrbitSet (c : Cone) (B : Finset Ray) : Set (chart (face c)) :=
  {p | B ⊆ primeRays c p}

private theorem localOrbitSet_closed (c : Cone) (B : Finset Ray) :
    IsClosed (localOrbitSet c B) := by
  by_cases hB : B ⊆ face c
  · let S : Set (chartRing (face c)) :=
      {f | ∃ k : Fin 3, coneRays c k ∈ B ∧ f = MonoidAlgebra.of ℂ _ (chartGenerator c k)}
    have h : localOrbitSet c B = PrimeSpectrum.zeroLocus S := by
      ext p
      change B ⊆ primeRays c p ↔ S ⊆ p.asIdeal
      constructor
      · rintro hp f ⟨k, hk, rfl⟩
        exact (mem_primeRays c p k).mp (hp hk)
      · intro hp r hr
        obtain ⟨k, rfl⟩ := (mem_face c r).mp (hB hr)
        exact (mem_primeRays c p k).mpr (hp ⟨k, hr, rfl⟩)
    rw [h]
    exact PrimeSpectrum.isClosed_zeroLocus S
  · have he : localOrbitSet c B = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun p hp => hB (hp.trans (primeRays_subset c p))
    rw [he]
    exact isClosed_empty

private def globalOrbitSet (B : Finset Ray) : Set fanGlue.glued :=
  ⋃ c : Cone, fanGlue.ι c '' localOrbitSet c B

private theorem preimage_globalOrbitSet (c : Cone) (B : Finset Ray) :
    fanGlue.ι c ⁻¹' globalOrbitSet B = localOrbitSet c B := by
  ext p
  constructor
  · intro hp
    obtain ⟨j, q, hq, h⟩ := Set.mem_iUnion.mp hp
    change B ⊆ primeRays j q at hq
    change B ⊆ primeRays c p
    rwa [primeRays_descend h.symm]
  · intro hp
    exact Set.mem_iUnion.mpr ⟨c, p, hp, rfl⟩

private theorem globalOrbitSet_closed (B : Finset Ray) :
    IsClosed (globalOrbitSet B) := by
  rw [← isOpen_compl_iff]
  have hs : (globalOrbitSet B)ᶜ =
      ⋃ c : Cone, fanGlue.ι c '' (localOrbitSet c B)ᶜ := by
    ext p
    constructor
    · intro hp
      let c : Cone := fanGlue.openCover.idx p
      obtain ⟨q, hq⟩ := fanGlue.openCover.covers p
      exact Set.mem_iUnion.mpr ⟨c, q, fun h => hp (Set.mem_iUnion.mpr ⟨c, q, h, hq⟩), hq⟩
    · intro hp
      obtain ⟨c, q, hq, he⟩ := Set.mem_iUnion.mp hp
      subst p
      exact fun h => hq (by rwa [← preimage_globalOrbitSet c B])
  rw [hs]
  exact isOpen_iUnion fun c =>
    (fanGlue.ι_isOpenImmersion c).base_open.isOpenMap _ (localOrbitSet_closed c B).isOpen_compl


private theorem orbitChart_range (c : Cone) (B : Finset Ray) (hB : B ⊆ face c) :
    Set.range (orbitChartInclusion c B) = localOrbitSet c B := by
  let π := (orbitPolynomialProjection c B).comp (polynomialChart c).toAlgHom
  have hπ (k : Fin 3) : π (MonoidAlgebra.of ℂ _ (chartGenerator c k)) =
      if h : coneRays c k ∉ B then MvPolynomial.X ⟨k, h⟩ else 0 := by
    change orbitPolynomialProjection c B
      (polynomialChart c (MonoidAlgebra.of ℂ _ (chartGenerator c k))) = _
    rw [polynomialChart_generator]
    exact MvPolynomial.aeval_X _ _
  ext p
  constructor
  · rintro ⟨q, rfl⟩ r hr
    obtain ⟨k, rfl⟩ := (mem_face c r).mp (hB hr)
    apply (mem_primeRays c _ k).mpr
    change π (MonoidAlgebra.of ℂ _ (chartGenerator c k)) ∈ q.asIdeal
    rw [hπ, dif_neg (not_not_intro hr)]
    exact q.asIdeal.zero_mem
  · intro hp
    let s := (polynomialChart c).symm.toAlgHom.comp (MvPolynomial.rename
      (R := ℂ) (Subtype.val : orbitVariables c B → Fin 3))
    let f := Ideal.Quotient.mkₐ ℂ p.asIdeal
    have he : f.comp (s.comp π) = f := by
      apply chartRing_hom_ext
      intro k
      change f (s (π (MonoidAlgebra.of ℂ _ (chartGenerator c k)))) = _
      by_cases hk : coneRays c k ∈ B
      · rw [hπ, dif_neg (not_not_intro hk), map_zero, map_zero]
        exact (Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_primeRays c p k).mp (hp hk))).symm
      · rw [hπ, dif_pos hk]
        congr 1
        change (polynomialChart c).symm (MvPolynomial.rename Subtype.val (MvPolynomial.X ⟨k, hk⟩)) = _
        rw [MvPolynomial.rename_X, ← polynomialChart_generator c k, AlgEquiv.symm_apply_apply]
    refine ⟨PrimeSpectrum.comap s.toRingHom p, ?_⟩
    apply PrimeSpectrum.ext
    ext x
    change s (π x) ∈ p.asIdeal ↔ x ∈ p.asIdeal
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.eq_zero_iff_mem]
    change f (s (π x)) = 0 ↔ f x = 0
    rw [show f (s (π x)) = f x from DFunLike.congr_fun he x]

private def orbitCloseds (B : Finset Ray) : TopologicalSpace.Closeds fanGlue.glued :=
  ⟨globalOrbitSet B, globalOrbitSet_closed B⟩

private noncomputable def reducedClosed {X : Scheme} (S : TopologicalSpace.Closeds X) :
    X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal S

private theorem reducedClosed_isReduced {X : Scheme} (S : TopologicalSpace.Closeds X) :
    IsReduced (reducedClosed S).subscheme := by
  let I := reducedClosed S
  let U := I.subschemeCover
  letI (i : U.openCover.I₀) : IsReduced (U.openCover.X i) := by
    change IsReduced (Spec (CommRingCat.of (Γ(X, i.1) ⧸ I.ideal i)))
    letI : _root_.IsReduced (Γ(X, i.1) ⧸ I.ideal i) := by
      apply (Ideal.isRadical_iff_quotient_reduced _).mp
      change ((Scheme.IdealSheafData.vanishingIdeal S).ideal i).IsRadical
      exact PrimeSpectrum.isRadical_vanishingIdeal _
    infer_instance
  exact IsReduced.of_openCover (𝒰 := U.openCover)

private theorem reducedClosed_range {X : Scheme} (S : TopologicalSpace.Closeds X) :
    Set.range (reducedClosed S).subschemeι = S := by
  rw [Scheme.IdealSheafData.range_subschemeι]
  exact Scheme.IdealSheafData.coe_support_vanishingIdeal S

private theorem ker_reduced {Y X : Scheme} (f : Y ⟶ X) [IsReduced Y] :
    f.ker = reducedClosed (TopologicalSpace.Closeds.closure (Set.range f)) := by
  unfold reducedClosed
  rw [← Scheme.IdealSheafData.map_bot, ← Scheme.nilradical_eq_bot (X := Y),
    ← Scheme.IdealSheafData.vanishingIdeal_top, Scheme.IdealSheafData.map_vanishingIdeal]
  simp

private noncomputable def reducedClosedChartIso {Y U X : Scheme} [IsReduced Y]
    (u : U ⟶ X) [IsOpenImmersion u] (S : TopologicalSpace.Closeds X)
    (f : Y ⟶ U) [IsClosedImmersion f] (h : Set.range f = u ⁻¹' (S : Set X)) :
    Y ≅ pullback u (reducedClosed S).subschemeι := by
  let I := reducedClosed S
  let g : pullback u I.subschemeι ⟶ U := pullback.fst _ _
  letI : IsReduced I.subscheme := reducedClosed_isReduced S
  letI : IsReduced (pullback u I.subschemeι) :=
    isReduced_of_isOpenImmersion (pullback.snd u I.subschemeι)
  letI : IsClosedImmersion g := inferInstanceAs (IsClosedImmersion (pullback.fst u I.subschemeι))
  have hg : Set.range g = Set.range f := by
    rw [h]
    change Set.range (pullback.fst u (reducedClosed S).subschemeι) = _
    rw [Scheme.Pullback.range_fst, reducedClosed_range]
  have hk : g.ker = f.ker := by rw [ker_reduced g, ker_reduced f, hg]
  let e := IsClosedImmersion.lift g f hk.le
  letI := IsClosedImmersion.isIso_lift g f hk
  exact asIso e

private theorem reducedClosedChartIso_fst {Y U X : Scheme} [IsReduced Y]
    (u : U ⟶ X) [IsOpenImmersion u] (S : TopologicalSpace.Closeds X)
    (f : Y ⟶ U) [IsClosedImmersion f] (h : Set.range f = u ⁻¹' (S : Set X)) :
    (reducedClosedChartIso u S f h).hom ≫ pullback.fst _ _ = f := by
  unfold reducedClosedChartIso
  exact IsClosedImmersion.lift_fac _ _ _

private noncomputable def orbitPatch (c : Cone) (B : Finset Ray) (hB : B ⊆ face c) :
    Spec (CommRingCat.of (MvPolynomial (orbitVariables c B) ℂ)) ⟶
      (reducedClosed (orbitCloseds B)).subscheme := by
  letI := orbitChart_closed c B
  letI := fanGlue.ι_isOpenImmersion c
  let e := @reducedClosedChartIso _ _ _ inferInstance (fanGlue.ι c) (fanGlue.ι_isOpenImmersion c)
    (orbitCloseds B) (orbitChartInclusion c B) (orbitChart_closed c B)
    ((orbitChart_range c B hB).trans (preimage_globalOrbitSet c B).symm)
  exact e.hom ≫ pullback.snd _ _

private theorem orbitPatch_open (c : Cone) (B : Finset Ray) (hB : B ⊆ face c) :
    IsOpenImmersion (orbitPatch c B hB) := by
  letI := orbitChart_closed c B
  letI := fanGlue.ι_isOpenImmersion c
  unfold orbitPatch
  infer_instance

private theorem orbitPatch_fac (c : Cone) (B : Finset Ray) (hB : B ⊆ face c) :
    orbitPatch c B hB ≫ (reducedClosed (orbitCloseds B)).subschemeι =
      orbitChartInclusion c B ≫ fanGlue.ι c := by
  letI := orbitChart_closed c B
  letI := fanGlue.ι_isOpenImmersion c
  unfold orbitPatch
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ fanGlue.ι c) (reducedClosedChartIso_fst (fanGlue.ι c) (orbitCloseds B)
    (orbitChartInclusion c B) ((orbitChart_range c B hB).trans (preimage_globalOrbitSet c B).symm))

private theorem orbitPatch_range (c : Cone) (B : Finset Ray) (hB : B ⊆ face c) :
    Set.range (orbitPatch c B hB) =
      (reducedClosed (orbitCloseds B)).subschemeι ⁻¹' Set.range (fanGlue.ι c) := by
  letI := orbitChart_closed c B
  letI := fanGlue.ι_isOpenImmersion c
  unfold orbitPatch
  rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
    (ConcreteCategory.bijective_of_isIso _).surjective.range_eq, Set.image_univ,
    Scheme.Pullback.range_snd]

private noncomputable abbrev orbitCover (B : Finset Ray) :
    (reducedClosed (orbitCloseds B)).subscheme.OpenCover where
  I₀ := {c : Cone // B ⊆ face c}
  X c := Spec (CommRingCat.of (MvPolynomial (orbitVariables c.1 B) ℂ))
  f c := orbitPatch c.1 B c.2
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun c => orbitPatch_open c.1 B c.2⟩
    intro x
    let i := (reducedClosed (orbitCloseds B)).subschemeι
    obtain ⟨c, y, hy, h⟩ := Set.mem_iUnion.mp (show i x ∈ globalOrbitSet B from x.2)
    refine ⟨⟨c, hy.trans (primeRays_subset c y)⟩, ?_⟩
    rw [orbitPatch_range]
    exact ⟨y, h⟩

private theorem orbitSmooth (B : Finset Ray) :
    Smooth ((reducedClosed (orbitCloseds B)).subschemeι ≫ fanBase) := by
  let U := orbitCover B
  letI : IsAffine LocalComplexBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  letI (c : U.I₀) : IsAffine (U.X c) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (orbitVariables c.1 B) ℂ))))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) (Q := RingHom.Smooth) U
  intro c
  apply (HasRingHomProperty.iff_of_isAffine (P := @Smooth.{0}) (Q := RingHom.Smooth)).mp
  change {c : Cone // B ⊆ face c} at c
  change Smooth (orbitPatch c.1 B c.2 ≫
    (reducedClosed (orbitCloseds B)).subschemeι ≫ fanBase)
  have hcomp : (orbitChartInclusion c.1 B ≫ fanGlue.ι c.1) ≫ fanBase =
      orbitChartInclusion c.1 B ≫ localTorusBase (semigroup (face c.1)) :=
    (Category.assoc _ _ _).trans (congrArg (orbitChartInclusion c.1 B ≫ ·) (fanBase_chart c.1))
  rw [← Category.assoc, orbitPatch_fac, hcomp]
  change Smooth (Spec.map (CommRingCat.ofHom
      ((orbitPolynomialProjection c.1 B).comp (polynomialChart c.1).toAlgHom).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (chartRing (face c.1)))))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  let a := (orbitPolynomialProjection c.1 B).comp (polynomialChart c.1).toAlgHom
  have ha : a.toRingHom.comp (algebraMap ℂ (chartRing (face c.1))) =
      algebraMap ℂ (MvPolynomial (orbitVariables c.1 B) ℂ) := RingHom.ext a.commutes
  change Smooth (Spec.map (CommRingCat.ofHom (a.toRingHom.comp _)))
  rw [ha]
  exact polynomialSpec_smooth (orbitVariables c.1 B)


private noncomputable abbrev Orbit (B : Finset Ray) := (reducedClosed (orbitCloseds B)).subscheme
private noncomputable abbrev orbitι (B : Finset Ray) := (reducedClosed (orbitCloseds B)).subschemeι

private theorem orbit_exists_common_point {B : Finset Ray} {i j : Cone}
    (hi : B ⊆ face i) (hj : B ⊆ face j) :
    ∃ x : Orbit B, x ∈ Set.range (orbitPatch i B hi) ∧ x ∈ Set.range (orbitPatch j B hj) := by
  let h : B ⊆ overlap i j := fun _ hr => Finset.mem_inter.mpr ⟨hi hr, hj hr⟩
  let p : chart (overlap i j) := Spec.map
    (CommRingCat.ofHom (faceEvaluation h (1 : Lattice 3 →* ℂˣ)).toRingHom)
    (default : PrimeSpectrum ℂ)
  let q := faceMap (leftOverlap i j) p
  have hq : q ∈ localOrbitSet i B := by
    intro r hr
    obtain ⟨k, rfl⟩ := (mem_face i r).mp (hi hr)
    apply (mem_primeRays i q k).mpr
    apply (faceMap_mem_generator (leftOverlap i j) p k).mpr
    change faceEvaluation h (1 : Lattice 3 →* ℂˣ)
      (MonoidAlgebra.of ℂ _ (monoidInclusion (leftOverlap i j) (chartGenerator i k))) ∈
        (default : PrimeSpectrum ℂ).asIdeal
    rw [faceEvaluation, MonoidAlgebra.lift_of]
    have hz := (annihilates_generator i hi k).not.mpr (not_not_intro hr)
    change (if annihilates B (chartGenerator i k).val then _ else 0) ∈ _
    rw [if_neg hz]
    exact Ideal.zero_mem _
  obtain ⟨y, hy⟩ := (orbitChart_range i B hi).symm ▸ hq
  let x := orbitPatch i B hi y
  refine ⟨x, ⟨y, rfl⟩, ?_⟩
  rw [orbitPatch_range]
  refine ⟨faceMap (rightOverlap i j) p, ?_⟩
  have hf := congrArg (fun f : chart (overlap i j) ⟶ fanGlue.glued => f p) (fanFaceEq i j
    (leftOverlap i j) (rightOverlap i j))
  have hι := congrArg (fun f : Spec (CommRingCat.of (MvPolynomial (orbitVariables i B) ℂ)) ⟶ fanGlue.glued => f y) (orbitPatch_fac i B hi)
  change fanGlue.ι i q = fanGlue.ι j (faceMap (rightOverlap i j) p) at hf
  change orbitι B x = fanGlue.ι i (orbitChartInclusion i B y) at hι
  rw [hι, hy, hf]

private theorem orbitIntegral (B : Finset Ray) (hB : ∃ c, B ⊆ face c) : IsIntegral (Orbit B) := by
  rw [isIntegral_iff_irreducibleSpace_and_isReduced]
  refine ⟨?_, reducedClosed_isReduced _⟩
  obtain ⟨c, hc⟩ := hB
  obtain ⟨x, _⟩ := orbit_exists_common_point hc hc
  letI : Nonempty (Orbit B) := ⟨x⟩
  let U := orbitCover B
  have hPre : PreirreducibleSpace (Orbit B) := by
    apply PreirreducibleSpace.of_isOpenCover _ U.isOpenCover_opensRange
    · intro i
      change {c : Cone // B ⊆ face c} at i
      letI : PreirreducibleSpace (U.X i) := inferInstanceAs
        (PreirreducibleSpace (PrimeSpectrum (MvPolynomial (orbitVariables i.1 B) ℂ)))
      letI : IsOpenImmersion (U.f i) := orbitPatch_open i.1 B i.2
      let e := (U.f i).isOpenEmbedding.isEmbedding.toHomeomorph
      exact e.surjective.preirreducibleSpace e.continuous
    · intro i j _
      change {c : Cone // B ⊆ face c} at i j
      obtain ⟨y, hi, hj⟩ := orbit_exists_common_point i.2 j.2
      intro hd
      have hset := TopologicalSpace.Opens.coe_disjoint.mpr hd
      exact (Set.disjoint_left.mp hset) hi hj
  letI := hPre
  exact { toPreirreducibleSpace := hPre, toNonempty := inferInstance }

private abbrev Wall := Fin 15

private def wallPair : Wall → Ray × Ray :=
  ![(0, 1), (0, 2), (0, 4), (0, 6), (1, 2), (1, 4), (1, 5), (2, 5),
    (2, 6), (3, 4), (3, 5), (3, 6), (4, 5), (4, 6), (5, 6)]

private def selectedWalls : Finset Wall := {3, 5, 7}

private def divisorRay : Fin 3 → Ray := ![4, 5, 6]

private def divisorCharacter : Fin 3 → Coord := ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

private theorem divisorCharacter_orthogonal :
    ∀ j, dot (divisorCharacter j) (rays (divisorRay j)) = 0 := by
  decide

private def wallCoefficient (j : Fin 3) (w : Wall) : ℤ :=
  if (wallPair w).1 = divisorRay j then dot (divisorCharacter j) (rays (wallPair w).2)
  else if (wallPair w).2 = divisorRay j then dot (divisorCharacter j) (rays (wallPair w).1)
  else 0

private theorem wallCoefficient_sum :
    ∀ w, (∑ j, wallCoefficient j w) = if w ∈ selectedWalls then 1 else 0 := by
  simp only [Fin.sum_univ_three]
  decide

private theorem selectedWalls_disjoint :
    ∀ (i : Cone) (u v : Wall),
      u ∈ selectedWalls → v ∈ selectedWalls →
      (wallPair u).1 ∈ face i → (wallPair u).2 ∈ face i →
      (wallPair v).1 ∈ face i → (wallPair v).2 ∈ face i → u = v := by
  intro i u v hu hv
  have hu' : u = 3 ∨ u = 5 ∨ u = 7 := by simpa [selectedWalls] using hu
  have hv' : v = 3 ∨ v = 5 ∨ v = 7 := by simpa [selectedWalls] using hv
  rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl
  all_goals first | intros; rfl | fin_cases i <;> decide

private def wallRays (w : Wall) : Finset Ray := {(wallPair w).1, (wallPair w).2}

private theorem wallRays_cone (w : Wall) : ∃ c, wallRays w ⊆ face c := by
  fin_cases w <;> decide

private theorem divisorRay_cone (j : Fin 3) : ∃ c, {divisorRay j} ⊆ face c := by
  fin_cases j <;> decide

private noncomputable def wallPoint (w : Wall) : fanGlue.glued :=
  letI := orbitIntegral (wallRays w) (wallRays_cone w)
  orbitι (wallRays w) (genericPoint (Orbit (wallRays w)))

private abbrev Selected := (↑selectedWalls : Set Wall)

private def selectedSet : Set fanGlue.glued := ⋃ w : Selected, globalOrbitSet (wallRays w.1)

private def selectedCloseds : TopologicalSpace.Closeds fanGlue.glued :=
  ⟨selectedSet, isClosed_iUnion_of_finite (fun w => globalOrbitSet_closed (wallRays w.1))⟩

private theorem selectedOrbits_disjoint (w v : Selected) (hne : w ≠ v) :
    Disjoint (globalOrbitSet (wallRays w.1)) (globalOrbitSet (wallRays v.1)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  obtain ⟨c, y, hyc, rfl⟩ := Set.mem_iUnion.mp hx
  have hvc : y ∈ localOrbitSet c (wallRays v.1) := by
    rw [← preimage_globalOrbitSet]
    exact hy
  have hwc := hyc.trans (primeRays_subset c y)
  have hv := hvc.trans (primeRays_subset c y)
  apply hne
  apply Subtype.ext
  exact selectedWalls_disjoint c w.1 v.1 w.2 v.2
    (hwc (Finset.mem_insert_self _ _)) (hwc (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    (hv (Finset.mem_insert_self _ _)) (hv (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))

private noncomputable abbrev SelectedCurve := (reducedClosed selectedCloseds).subscheme

private noncomputable abbrev selectedι := (reducedClosed selectedCloseds).subschemeι

private noncomputable def selectedComponent (w : Selected) :
    Orbit (wallRays w.1) ⟶ SelectedCurve :=
  Scheme.IdealSheafData.inclusion (by
    unfold reducedClosed
    apply Scheme.IdealSheafData.vanishingIdeal_antimono
    exact Set.subset_iUnion (fun v : Selected => globalOrbitSet (wallRays v.1)) w)

private theorem selectedComponent_fac (w : Selected) :
    selectedComponent w ≫ selectedι = orbitι (wallRays w.1) :=
  Scheme.IdealSheafData.inclusion_subschemeι _

private theorem selectedComponent_range (w : Selected) :
    Set.range (selectedComponent w) = selectedι ⁻¹' globalOrbitSet (wallRays w.1) := by
  ext x
  change (∃ y, selectedComponent w y = x) ↔ selectedι x ∈ globalOrbitSet (wallRays w.1)
  have hs : Function.Injective selectedι := (IsClosedImmersion.isClosedEmbedding selectedι).injective
  have he (y : Orbit (wallRays w.1)) :
      selectedι (selectedComponent w y) = orbitι (wallRays w.1) y :=
    congrArg (fun f : Orbit (wallRays w.1) ⟶ fanGlue.glued => f y) (selectedComponent_fac w)
  rw [← show Set.range (orbitι (wallRays w.1)) = globalOrbitSet (wallRays w.1)
    from reducedClosed_range _]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, (he y).symm⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, hs ((he y).trans hy)⟩

private theorem selectedComponent_closed (w : Selected) : IsClosedImmersion (selectedComponent w) := by
  letI : IsPreimmersion (selectedComponent w ≫ selectedι) :=
    (selectedComponent_fac w).symm ▸ inferInstanceAs (IsPreimmersion (orbitι (wallRays w.1)))
  letI := IsPreimmersion.of_comp (selectedComponent w) selectedι
  apply IsClosedImmersion.of_isPreimmersion
  rw [selectedComponent_range]
  exact (globalOrbitSet_closed _).preimage selectedι.continuous

private theorem selected_ranges_disjoint (w v : Selected) (h : w ≠ v) :
    Disjoint (Set.range (selectedComponent w)) (Set.range (selectedComponent v)) := by
  rw [selectedComponent_range, selectedComponent_range]
  exact (selectedOrbits_disjoint w v h).preimage selectedι

private theorem selected_ranges_cover : ⋃ w : Selected, Set.range (selectedComponent w) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨w, hw⟩ := Set.mem_iUnion.mp (show selectedι x ∈ selectedSet from x.2)
  exact Set.mem_iUnion.mpr ⟨w, (selectedComponent_range w).symm ▸ hw⟩

private theorem selected_range_open (w : Selected) : IsOpen (Set.range (selectedComponent w)) := by
  rw [← isClosed_compl_iff]
  have h : (Set.range (selectedComponent w))ᶜ =
      ⋃ v : {v : Selected // v ≠ w}, Set.range (selectedComponent v.1) := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ ⋃ v : Selected, Set.range (selectedComponent v) := by
        rw [selected_ranges_cover]
        trivial
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hmem
      exact Set.mem_iUnion.mpr ⟨⟨v, fun e => hx (e ▸ hv)⟩, hv⟩
    · intro hx hw
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
      exact Set.disjoint_left.mp (selected_ranges_disjoint v.1 w v.2) hv hw
  rw [h]
  exact isClosed_iUnion_of_finite fun v => (selectedComponent_closed v.1).isClosedEmbedding.isClosed_range

private theorem selectedComponent_open (w : Selected) : IsOpenImmersion (selectedComponent w) := by
  letI := selectedComponent_closed w
  let U : SelectedCurve.Opens := ⟨_, selected_range_open w⟩
  let f := IsOpenImmersion.lift U.ι (selectedComponent w) (by
    rw [U.range_ι]
    exact Set.Subset.rfl)
  have hf : f ≫ U.ι = selectedComponent w := IsOpenImmersion.lift_fac _ _ _
  letI : IsPreimmersion (f ≫ U.ι) := hf.symm ▸ inferInstanceAs (IsPreimmersion (selectedComponent w))
  letI : IsPreimmersion f := IsPreimmersion.of_comp f U.ι
  letI : Surjective f := ⟨by
    intro x
    have hx : U.ι x ∈ Set.range (selectedComponent w) := x.2
    obtain ⟨y, hy⟩ := hx
    refine ⟨y, U.ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, hf, hy]⟩
  letI : IsClosedImmersion f := IsClosedImmersion.of_isPreimmersion f (by simp)
  letI : IsReduced SelectedCurve := reducedClosed_isReduced _
  letI : IsReduced U := isReduced_of_isOpenImmersion U.ι
  letI : IsIso f := isIso_of_isClosedImmersion_of_surjective f
  rw [← hf]
  infer_instance

private noncomputable def selectedCover : SelectedCurve.OpenCover where
  I₀ := Selected
  X w := Orbit (wallRays w.1)
  f := selectedComponent
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    constructor
    · intro x
      have hx : x ∈ ⋃ w : Selected, Set.range (selectedComponent w) := by
        rw [selected_ranges_cover]
        trivial
      exact Set.mem_iUnion.mp hx
    · exact selectedComponent_open

private theorem selected_smooth : Smooth (selectedι ≫ fanBase) := by
  let U : SelectedCurve.OpenCover :=
    { I₀ := Σ w : Selected, {c : Cone // wallRays w.1 ⊆ face c}
      X := fun a => (orbitCover (wallRays a.1.1)).X a.2
      f := fun a => (orbitCover (wallRays a.1.1)).f a.2 ≫ selectedComponent a.1
      mem₀ := by
        rw [Scheme.presieve₀_mem_precoverage_iff]
        constructor
        · intro x
          let w := selectedCover.idx x
          obtain ⟨y, hy⟩ := selectedCover.covers x
          let V := orbitCover (wallRays w.1)
          let c := V.idx y
          obtain ⟨z, hz⟩ := V.covers y
          exact ⟨⟨w, c⟩, z, (congrArg (selectedComponent w) hz).trans hy⟩
        · intro a
          change IsOpenImmersion (orbitPatch a.2.1 (wallRays a.1.1) a.2.2 ≫ selectedComponent a.1)
          letI := selectedComponent_open a.1
          letI := orbitPatch_open a.2.1 (wallRays a.1.1) a.2.2
          infer_instance }
  letI : IsAffine LocalComplexBase := inferInstanceAs (IsAffine (Spec (CommRingCat.of ℂ)))
  letI (a : U.I₀) : IsAffine (U.X a) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of (MvPolynomial (orbitVariables a.2.1 (wallRays a.1.1)) ℂ))))
  apply HasRingHomProperty.of_source_openCover (P := @Smooth.{0}) (Q := RingHom.Smooth) U
  intro a
  change RingHom.Smooth ((((orbitCover (wallRays a.1.1)).f a.2 ≫ selectedComponent a.1) ≫
    selectedι ≫ fanBase).appTop.hom)
  rw [Category.assoc, ← Category.assoc (selectedComponent a.1), selectedComponent_fac]
  exact ((HasRingHomProperty.iff_of_source_openCover (P := @Smooth.{0}) (Q := RingHom.Smooth)
    (orbitCover (wallRays a.1.1))).mp (orbitSmooth (wallRays a.1.1))) a.2

private noncomputable def selectedPoint (w : Selected) : SelectedCurve :=
  letI := orbitIntegral (wallRays w.1) (wallRays_cone w.1)
  selectedComponent w (genericPoint (Orbit (wallRays w.1)))

private theorem selectedPoint_generic (w : Selected) :
    IsGenericPoint (selectedPoint w) (Set.range (selectedComponent w)) := by
  letI := orbitIntegral (wallRays w.1) (wallRays_cone w.1)
  have h := (genericPoint_spec (Orbit (wallRays w.1))).image (selectedComponent w).continuous
  rwa [Set.image_univ, (selectedComponent_closed w).isClosedEmbedding.isClosed_range.closure_eq] at h

private theorem selectedPoint_injective : Function.Injective selectedPoint := by
  intro w v he
  by_contra hn
  exact Set.disjoint_left.mp (selected_ranges_disjoint w v hn)
    (selectedPoint_generic w).mem (he.symm ▸ (selectedPoint_generic v).mem)

private theorem selected_generic : genericPoints SelectedCurve = Set.range selectedPoint := by
  have sub (S : Set SelectedCurve) (hS : IsIrreducible S) :
      ∃ w, S ⊆ Set.range (selectedComponent w) := by
    obtain ⟨x, hx⟩ := hS.nonempty
    have hu : x ∈ ⋃ w : Selected, Set.range (selectedComponent w) := by
      rw [selected_ranges_cover]
      trivial
    obtain ⟨w, hw⟩ := Set.mem_iUnion.mp hu
    refine ⟨w, ?_⟩
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp hS.isPreirreducible)
      (Set.range (selectedComponent w)) (Set.range (selectedComponent w))ᶜ
      (selectedComponent_closed w).isClosedEmbedding.isClosed_range
      (selected_range_open w).isClosed_compl (by simp) with h | h
    · exact h
    · exact False.elim (h hx hw)
  ext x
  constructor
  · intro hx
    change Maximal IsIrreducible (closure {x}) at hx
    obtain ⟨w, hw⟩ := sub _ hx.1
    have he := hx.eq_of_subset (selectedPoint_generic w).isIrreducible hw
    exact ⟨w, (selectedPoint_generic w).eq (show IsGenericPoint x _ from he)⟩
  · rintro ⟨w, rfl⟩
    change Maximal IsIrreducible (closure {selectedPoint w})
    rw [(selectedPoint_generic w).def]
    refine ⟨(selectedPoint_generic w).isIrreducible, ?_⟩
    intro S hS hsub
    obtain ⟨v, hv⟩ := sub S hS
    have he : w = v := by
      by_contra hn
      exact Set.disjoint_left.mp (selected_ranges_disjoint w v hn)
        (selectedPoint_generic w).mem (hv (hsub (selectedPoint_generic w).mem))
    exact he ▸ hv

private theorem selectedPoint_eq (w : Selected) : selectedι (selectedPoint w) = wallPoint w.1 := by
  letI := orbitIntegral (wallRays w.1) (wallRays_cone w.1)
  exact congrArg (fun f : Orbit (wallRays w.1) ⟶ fanGlue.glued =>
    f (genericPoint (Orbit (wallRays w.1)))) (selectedComponent_fac w)

private theorem wallRays_injective : Function.Injective wallRays := by decide

private theorem wallPair_ne : ∀ w, (wallPair w).1 ≠ (wallPair w).2 := by decide

private theorem wall_of_coordinates :
    ∀ (c : Cone) (i k : Fin 3), i ≠ k →
      ∃ w, wallRays w = {coneRays c k, coneRays c i} := by
  intro c i k h
  fin_cases c <;> fin_cases i <;> fin_cases k <;> first | contradiction | decide

private theorem wallCoefficient_insert (j : Fin 3) (w : Wall) (r : Ray)
    (hr : r ≠ divisorRay j) (h : wallRays w = {r, divisorRay j}) :
    wallCoefficient j w = dot (divisorCharacter j) (rays r) := by
  have h₁ : (wallPair w).1 = r ∨ (wallPair w).1 = divisorRay j := by
    have hm : (wallPair w).1 ∈ wallRays w := Finset.mem_insert_self _ _
    rw [h] at hm
    simpa using hm
  have h₂ : (wallPair w).2 = r ∨ (wallPair w).2 = divisorRay j := by
    have hm : (wallPair w).2 ∈ wallRays w := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    rw [h] at hm
    simpa using hm
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact (wallPair_ne w (h₁.trans h₂.symm)).elim
  · simp [wallCoefficient, h₁, h₂, hr]
  · simp [wallCoefficient, h₁, h₂]
  · exact (wallPair_ne w (h₁.trans h₂.symm)).elim

private theorem wallCoefficient_zero (j : Fin 3) (w : Wall)
    (h : divisorRay j ∉ wallRays w) : wallCoefficient j w = 0 := by
  have h₁ : (wallPair w).1 ≠ divisorRay j := fun e =>
    h (e ▸ (Finset.mem_insert_self _ _ : (wallPair w).1 ∈ wallRays w))
  have h₂ : (wallPair w).2 ≠ divisorRay j := fun e =>
    h (e ▸ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _) : (wallPair w).2 ∈ wallRays w))
  simp [wallCoefficient, h₁, h₂]

private theorem orbitPoint_generic (B : Finset Ray) [IsIntegral (Orbit B)] :
    IsGenericPoint (orbitι B (genericPoint (Orbit B))) (globalOrbitSet B) := by
  have h := (genericPoint_spec (Orbit B)).image (orbitι B).continuous
  rw [Set.image_univ, reducedClosed_range] at h
  change IsGenericPoint _ (closure (globalOrbitSet B)) at h
  rwa [(globalOrbitSet_closed B).closure_eq] at h

private theorem wallPoint_generic (w : Wall) : IsGenericPoint (wallPoint w) (globalOrbitSet (wallRays w)) := by
  letI := orbitIntegral (wallRays w) (wallRays_cone w)
  exact orbitPoint_generic _

private theorem orbitPatch_generic (c : Cone) (B : Finset Ray) (hB : B ⊆ face c)
    [IsIntegral (Orbit B)] :
    orbitPatch c B hB (⊥ : PrimeSpectrum (MvPolynomial (orbitVariables c B) ℂ)) =
      genericPoint (Orbit B) := by
  letI := orbitPatch_open c B hB
  rw [← genericPoint_eq_bot_of_affine (CommRingCat.of (MvPolynomial (orbitVariables c B) ℂ))]
  exact genericPoint_eq_of_isOpenImmersion _

private theorem orbitChartInclusion_mem_primeRays (c : Cone) (B : Finset Ray)
    (p : PrimeSpectrum (MvPolynomial (orbitVariables c B) ℂ)) (k : Fin 3) :
    coneRays c k ∈ primeRays c (orbitChartInclusion c B p) ↔
      ∀ h : coneRays c k ∉ B, MvPolynomial.X ⟨k, h⟩ ∈ p.asIdeal := by
  rw [mem_primeRays]
  change orbitPolynomialProjection c B
    (polynomialChart c (MonoidAlgebra.of ℂ _ (chartGenerator c k))) ∈ p.asIdeal ↔ _
  rw [polynomialChart_generator]
  simp only [orbitPolynomialProjection, MvPolynomial.aeval_X]
  by_cases h : coneRays c k ∉ B
  · rw [dif_pos h]
    exact ⟨fun hp _ => hp, fun hp => hp h⟩
  · rw [dif_neg h]
    simp [show coneRays c k ∈ B from not_not.mp h]

private theorem orbitChartInclusion_bot_rays (c : Cone) (B : Finset Ray) (hB : B ⊆ face c) :
    primeRays c (orbitChartInclusion c B (⊥ : PrimeSpectrum (MvPolynomial (orbitVariables c B) ℂ))) = B := by
  ext r
  by_cases hr : r ∈ face c
  · obtain ⟨k, rfl⟩ := (mem_face c r).mp hr
    rw [orbitChartInclusion_mem_primeRays]
    by_cases hk : coneRays c k ∈ B
    · simp [hk]
    · simp [hk, MvPolynomial.X_ne_zero]
  · exact iff_of_false (fun hc => hr (primeRays_subset c _ hc)) (fun hb => hr (hB hb))

private theorem wallPoint_chart (w : Wall) (c : Cone) (hw : wallRays w ⊆ face c) :
    wallPoint w = fanGlue.ι c (orbitChartInclusion c (wallRays w)
      (⊥ : PrimeSpectrum (MvPolynomial (orbitVariables c (wallRays w)) ℂ))) := by
  letI := orbitIntegral (wallRays w) (wallRays_cone w)
  have h := congrArg (fun f : Spec (CommRingCat.of (MvPolynomial (orbitVariables c (wallRays w)) ℂ)) ⟶
    fanGlue.glued => f (⊥ : PrimeSpectrum (MvPolynomial (orbitVariables c (wallRays w)) ℂ)))
      (orbitPatch_fac c (wallRays w) hw)
  change orbitι (wallRays w) (orbitPatch c (wallRays w) hw
    (⊥ : PrimeSpectrum (MvPolynomial (orbitVariables c (wallRays w)) ℂ))) = _ at h
  rw [orbitPatch_generic] at h
  exact h

private theorem wallPoint_injective : Function.Injective wallPoint := by
  intro w v he
  obtain ⟨c, hc⟩ := wallRays_cone w
  have hv : wallRays v ⊆ face c := by
    have hm := (wallPoint_generic v).mem
    rw [← he, wallPoint_chart w c hc, ← Set.mem_preimage, preimage_globalOrbitSet] at hm
    exact hm.trans (primeRays_subset c _)
  rw [wallPoint_chart w c hc, wallPoint_chart v c hv] at he
  have hp := (fanGlue.ι_isOpenImmersion c).base_open.injective he
  apply wallRays_injective
  rw [← orbitChartInclusion_bot_rays c (wallRays w) hc,
    ← orbitChartInclusion_bot_rays c (wallRays v) hv, hp]

private abbrev orbitPolynomialRing (c : Cone) (B : Finset Ray) :=
  MvPolynomial (orbitVariables c B) ℂ

private theorem coordinate_span_ideal (c : Cone) (B : Finset Ray) (hB : B ⊆ face c)
    (k : orbitVariables c B) (w : Wall) (hw : wallRays w = insert (coneRays c k.1) B)
    (p : PrimeSpectrum (orbitPolynomialRing c B)) :
    orbitι B (orbitPatch c B hB p) = wallPoint w ↔
      p.asIdeal = Ideal.span {MvPolynomial.X k} := by
  let f := orbitPatch c B hB ≫ orbitι B
  have hf : f = orbitChartInclusion c B ≫ fanGlue.ι c := orbitPatch_fac c B hB
  let g : PrimeSpectrum (orbitPolynomialRing c B) → fanGlue.glued := fun x => f x
  letI := orbitPatch_open c B hB
  have hemb : Topology.IsEmbedding g :=
    (orbitι B).isEmbedding.comp (orbitPatch c B hB).isOpenEmbedding.isEmbedding
  have hz : g ⁻¹' globalOrbitSet (wallRays w) = PrimeSpectrum.zeroLocus {MvPolynomial.X k} := by
    ext q
    change f q ∈ globalOrbitSet _ ↔ _
    rw [hf]
    change fanGlue.ι c (orbitChartInclusion c B q) ∈ globalOrbitSet _ ↔ _
    rw [← Set.mem_preimage, preimage_globalOrbitSet]
    change wallRays w ⊆ primeRays c (orbitChartInclusion c B q) ↔ _
    rw [hw, Finset.insert_subset_iff, orbitChartInclusion_mem_primeRays c B q k.1]
    have hsub : B ⊆ primeRays c (orbitChartInclusion c B q) := by
      have he : orbitChartInclusion c B q ∈ Set.range (orbitChartInclusion c B) :=
        ⟨q, rfl⟩
      rw [orbitChart_range c B hB] at he
      exact he
    rw [and_iff_left hsub]
    have he := PrimeSpectrum.mem_zeroLocus (x := q) (s := {MvPolynomial.X k})
    exact ⟨fun h => he.mpr (Set.singleton_subset_iff.mpr (h k.2)),
      fun h _ => Set.singleton_subset_iff.mp (he.mp h)⟩
  have forward (q : PrimeSpectrum (orbitPolynomialRing c B)) (hq : g q = wallPoint w) :
      q.asIdeal = Ideal.span {MvPolynomial.X k} := by
    have hclosure : closure ({q} : Set (PrimeSpectrum (orbitPolynomialRing c B))) =
        PrimeSpectrum.zeroLocus {MvPolynomial.X k} := by
      rw [hemb.closure_eq_preimage_closure_image, Set.image_singleton, hq, (wallPoint_generic w).def, hz]
    rw [PrimeSpectrum.closure_singleton] at hclosure
    have hprime : (Ideal.span ({MvPolynomial.X k} : Set (orbitPolynomialRing c B))).IsPrime :=
      (Ideal.span_singleton_prime (MvPolynomial.X_ne_zero k)).mpr (MvPolynomial.X_prime (i := k))
    have he : PrimeSpectrum.zeroLocus (q.asIdeal : Set (orbitPolynomialRing c B)) =
        PrimeSpectrum.zeroLocus (Ideal.span {MvPolynomial.X k} : Ideal (orbitPolynomialRing c B)) :=
      hclosure.trans (PrimeSpectrum.zeroLocus_span _).symm
    have h := PrimeSpectrum.zeroLocus_eq_iff.mp he
    rwa [q.isPrime.isRadical.radical, hprime.isRadical.radical] at h
  refine ⟨forward p, fun hp => ?_⟩
  have hc : wallRays w ⊆ face c := by
    rw [hw, Finset.insert_subset_iff]
    exact ⟨(mem_face c _).mpr ⟨k.1, rfl⟩, hB⟩
  have hsub : B ⊆ primeRays c (orbitChartInclusion c (wallRays w)
      (⊥ : PrimeSpectrum (orbitPolynomialRing c (wallRays w)))) := by
    rw [orbitChartInclusion_bot_rays c _ hc, hw]
    exact Finset.subset_insert _ _
  obtain ⟨q, hq⟩ := (orbitChart_range c B hB).symm ▸
    (show _ ∈ localOrbitSet c B from hsub)
  have hq' : g q = wallPoint w := by
    change f q = _
    rw [hf, Scheme.Hom.comp_apply, hq, ← wallPoint_chart w c hc]
  have ep : p = (q : PrimeSpectrum (orbitPolynomialRing c B)) :=
    PrimeSpectrum.ext (hp.trans (forward q hq').symm)
  change g p = wallPoint w
  rwa [ep]

private abbrev DivisorRays (j : Fin 3) : Finset Ray := {divisorRay j}

private noncomputable def commonOrbitChart {B : Finset Ray} {c : Cone} (hB : B ⊆ face c) :
    chart B ⟶ fanGlue.glued := faceMap hB ≫ fanGlue.ι c

private theorem commonOrbitChart_open {B : Finset Ray} {c : Cone} (hB : B ⊆ face c) :
    IsOpenImmersion (commonOrbitChart hB) := by
  letI := faceMap_open hB (Finset.Subset.refl (face c))
  letI := fanGlue.ι_isOpenImmersion c
  unfold commonOrbitChart
  infer_instance

private theorem orbit_generic_in_common_chart {B : Finset Ray} {c : Cone} (hB : B ⊆ face c)
    [IsIntegral (Orbit B)] :
    orbitι B (genericPoint (Orbit B)) ∈ Set.range (commonOrbitChart hB) := by
  letI := commonOrbitChart_open hB
  apply ((orbitPoint_generic B).mem_open_set_iff
    (commonOrbitChart hB).isOpenEmbedding.isOpen_range).mpr
  let p : chart B := Spec.map
    (CommRingCat.ofHom (faceEvaluation (Finset.Subset.refl B) (1 : Lattice 3 →* ℂˣ)).toRingHom)
    (default : PrimeSpectrum ℂ)
  refine ⟨commonOrbitChart hB p, ?_, Set.mem_range_self p⟩
  change fanGlue.ι c (faceMap hB p) ∈ globalOrbitSet B
  rw [← Set.mem_preimage, preimage_globalOrbitSet]
  intro r hr
  obtain ⟨k, rfl⟩ := (mem_face c r).mp (hB hr)
  apply (mem_primeRays c _ k).mpr
  apply (faceMap_mem_generator hB p k).mpr
  change faceEvaluation (Finset.Subset.refl B) (1 : Lattice 3 →* ℂˣ)
    (MonoidAlgebra.of ℂ _ (monoidInclusion hB (chartGenerator c k))) ∈
      (default : PrimeSpectrum ℂ).asIdeal
  rw [faceEvaluation, MonoidAlgebra.lift_of]
  have hz := (annihilates_generator c hB k).not.mpr (not_not_intro hr)
  change (if annihilates B (chartGenerator c k).val then _ else 0) ∈ _
  rw [if_neg hz]
  exact Ideal.zero_mem _

private noncomputable def affineStalkMap {R : CommRingCat} {Y : Scheme}
    (u : Spec R ⟶ Y) [IsOpenImmersion u] (p : Spec R) :
    R ⟶ Y.presheaf.stalk (u p) :=
  StructureSheaf.toStalk R p ≫
    @CategoryTheory.inv _ _ _ _ (u.stalkMap p)
      ((IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion u›).2 p)

private theorem affineStalkMap_fac {R : CommRingCat} {Y : Scheme}
    (u : Spec R ⟶ Y) [IsOpenImmersion u] (p : Spec R) :
    Spec.map (affineStalkMap u p) ≫ u = Y.fromSpecStalk (u p) := by
  letI : IsIso (u.stalkMap p) := (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion u›).2 p
  rw [affineStalkMap, Spec.map_comp, Category.assoc, ← Spec.fromSpecStalk_eq']
  change Spec.map (inv (u.stalkMap p)) ≫ ((Spec R).fromSpecStalk p ≫ u) = _
  rw [← Scheme.SpecMap_stalkMap_fromSpecStalk u (x := p), ← Spec.map_comp_assoc,
    IsIso.hom_inv_id, Spec.map_id, Category.id_comp]

private noncomputable def orbitProj (c : Cone) (B : Finset Ray) :
    CommRingCat.of (chartRing (face c)) ⟶ CommRingCat.of (orbitPolynomialRing c B) :=
  CommRingCat.ofHom ((orbitPolynomialProjection c B).comp (polynomialChart c).toAlgHom).toRingHom

private theorem orbitProj_generator (c : Cone) (B : Finset Ray) (k : Fin 3) :
    orbitProj c B (MonoidAlgebra.of ℂ _ (chartGenerator c k)) =
      if h : coneRays c k ∉ B then MvPolynomial.X ⟨k, h⟩ else 0 := by
  change orbitPolynomialProjection c B
    (polynomialChart c (MonoidAlgebra.of ℂ _ (chartGenerator c k))) = _
  rw [polynomialChart_generator]
  exact MvPolynomial.aeval_X _ _

private theorem orbit_generic_ring (B : Finset Ray) [IsIntegral (Orbit B)]
    (hB : ∃ c, B ⊆ face c) :
    ∃ ψ : CommRingCat.of (chartRing B) ⟶ (Orbit B).functionField,
      ∀ (c : Cone) (hc : B ⊆ face c)
        (p : Spec (CommRingCat.of (orbitPolynomialRing c B))),
        letI := orbitPatch_open c B hc
        orbitProj c B ≫ affineStalkMap (orbitPatch c B hc) p ≫
          CommRingCat.ofHom (algebraMap ((Orbit B).presheaf.stalk (orbitPatch c B hc p))
            (Orbit B).functionField) =
          CommRingCat.ofHom (chartRingMap hc).toRingHom ≫ ψ := by
  obtain ⟨i, hi⟩ := hB
  let W := Orbit B
  let f := W.fromSpecStalk (genericPoint W) ≫ orbitι B
  letI := commonOrbitChart_open hi
  have hf : Set.range f ⊆ Set.range (commonOrbitChart hi) := by
    rintro _ ⟨x, rfl⟩
    have hx : W.fromSpecStalk (genericPoint W) x = genericPoint W := by
      change PrimeSpectrum W.functionField at x
      have h : x = IsLocalRing.closedPoint W.functionField := Subsingleton.elim _ _
      rw [h]
      exact Scheme.fromSpecStalk_closedPoint
    rw [Scheme.Hom.comp_apply, hx]
    exact orbit_generic_in_common_chart hi
  obtain ⟨ψ, hψ⟩ := exists_specMap (IsOpenImmersion.lift (commonOrbitChart hi) f hf)
  have hψ' : Spec.map ψ ≫ commonOrbitChart hi = f := by
    rw [hψ, IsOpenImmersion.lift_fac]
  refine ⟨ψ, fun c hc p => ?_⟩
  letI := fanGlue.ι_isOpenImmersion c
  letI := orbitPatch_open c B hc
  let u := orbitPatch c B hc
  let φ := W.presheaf.stalkSpecializes ((genericPoint_spec W).specializes
    (show u p ∈ (Set.univ : Set W) from trivial))
  change orbitProj c B ≫ affineStalkMap u p ≫ φ =
    CommRingCat.ofHom (chartRingMap hc).toRingHom ≫ ψ
  apply specMap_injective
  apply (cancel_mono (fanGlue.ι c)).mp
  calc
    Spec.map (orbitProj c B ≫ affineStalkMap u p ≫ φ) ≫ fanGlue.ι c =
        Spec.map φ ≫ (Spec.map (affineStalkMap u p) ≫ u) ≫ orbitι B := by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc, Category.assoc,
        ← show orbitChartInclusion c B ≫ fanGlue.ι c = u ≫ orbitι B from (orbitPatch_fac c B hc).symm]
      simp only [Category.assoc]
      rfl
    _ = f := by
      rw [affineStalkMap_fac, Scheme.SpecMap_stalkSpecializes_fromSpecStalk_assoc]
    _ = Spec.map (CommRingCat.ofHom (chartRingMap hc).toRingHom ≫ ψ) ≫ fanGlue.ι c := by
      rw [Spec.map_comp, Category.assoc]
      change f = Spec.map ψ ≫ faceMap hc ≫ fanGlue.ι c
      rw [← fanFaceEq i c hi hc]
      exact hψ'.symm

private def characterOnFace {B : Finset Ray} (m : Coord)
    (hm : annihilates B (Multiplicative.ofAdd m)) : semigroup B :=
  ⟨Multiplicative.ofAdd m, fun r hr => (hm r hr).ge⟩

private theorem characterOnFace_unit {B : Finset Ray} (m : Coord)
    (hm : annihilates B (Multiplicative.ofAdd m)) :
    IsUnit (MonoidAlgebra.of ℂ _ (characterOnFace m hm) : chartRing B) := by
  exact of_character_isUnit (characterOnFace m hm) hm

private def characterPart (c : Cone) (m : Coord) : semigroup (face c) :=
  ∏ k : Fin 3, chartGenerator c k ^ (dot m (rays (coneRays c k))).toNat

private theorem characterPart_pairing (c : Cone) (m : Coord) (i : Fin 3) :
    dot (characterPart c m).val.toAdd (rays (coneRays c i)) =
      ((dot m (rays (coneRays c i))).toNat : ℤ) := by
  let f : semigroup (face c) →* Multiplicative ℤ :=
    { toFun := fun a => Multiplicative.ofAdd (dot a.val.toAdd (rays (coneRays c i)))
      map_one' := by simp [dot]
      map_mul' := fun a b => dot_add a.val.toAdd b.val.toAdd _ }
  change (f (characterPart c m)).toAdd = _
  rw [characterPart, map_prod]
  simp only [map_pow]
  have h (k : Fin 3) : f (chartGenerator c k) =
      Multiplicative.ofAdd (if k = i then 1 else 0) := dot_dual c k i
  have he (k : Fin 3) : f (chartGenerator c k) ^ (dot m (rays (coneRays c k))).toNat =
      if k = i then Multiplicative.ofAdd (1 : ℤ) ^ (dot m (rays (coneRays c k))).toNat else 1 := by
    by_cases hk : k = i
    · rw [h, if_pos hk, if_pos hk]
    · rw [h, if_neg hk, if_neg hk]
      exact one_pow _
  simp only [he, Finset.prod_ite_eq', Finset.mem_univ, if_true]
  change (dot m (rays (coneRays c i))).toNat • (1 : ℤ) = _
  simp

private theorem characterPart_relation {B : Finset Ray} {c : Cone} (hc : B ⊆ face c)
    (m : Coord) (hm : annihilates B (Multiplicative.ofAdd m)) :
    monoidInclusion hc (characterPart c m) =
      characterOnFace m hm * monoidInclusion hc (characterPart c (-m)) := by
  apply Subtype.ext
  apply Multiplicative.toAdd.injective
  rw [← expand_dual c ((monoidInclusion hc (characterPart c m)).val.toAdd),
    ← expand_dual c ((characterOnFace m hm * monoidInclusion hc (characterPart c (-m))).val.toAdd)]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  change dot (characterPart c m).val.toAdd (rays (coneRays c k)) =
    dot (m + (characterPart c (-m)).val.toAdd) (rays (coneRays c k))
  rw [dot_add, characterPart_pairing, characterPart_pairing, dot_neg]
  omega

private noncomputable def characterPolynomial (c : Cone) (B : Finset Ray) (m : Coord) :
    orbitPolynomialRing c B :=
  ∏ k : orbitVariables c B, (MvPolynomial.X k) ^ (dot m (rays (coneRays c k.1))).toNat

private theorem characterPolynomial_ne_zero (c : Cone) (B : Finset Ray) (m : Coord) :
    characterPolynomial c B m ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro k _
  exact pow_ne_zero _ (MvPolynomial.X_ne_zero k)

private theorem orbitProj_characterPart (c : Cone) (B : Finset Ray) (m : Coord)
    (hm : annihilates B (Multiplicative.ofAdd m)) :
    orbitProj c B (MonoidAlgebra.of ℂ _ (characterPart c m)) =
      characterPolynomial c B m := by
  let f : Fin 3 → orbitPolynomialRing c B := fun k =>
    orbitProj c B (MonoidAlgebra.of ℂ _ (chartGenerator c k)) ^
      (dot m (rays (coneRays c k))).toNat
  change (orbitProj c B).hom (MonoidAlgebra.of ℂ _ (characterPart c m)) = _
  rw [characterPart, map_prod, map_prod]
  simp only [map_pow]
  change (∏ k, f k) = _
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun k => coneRays c k ∉ B) f]
  have h : (∏ k : {k : Fin 3 // ¬ coneRays c k ∉ B}, f k.1) = 1 := by
    apply Finset.prod_eq_one
    intro k _
    change ∀ r ∈ B, dot m (rays r) = 0 at hm
    simp [f, hm _ (not_not.mp k.2)]
  rw [h, mul_one]
  apply Finset.prod_congr rfl
  intro k _
  change (orbitProj c B (MonoidAlgebra.of ℂ _ (chartGenerator c k.1))) ^ _ =
    MvPolynomial.X k ^ (dot m (rays (coneRays c k.1))).toNat
  rw [orbitProj_generator, dif_pos k.2]

private theorem divisorCharacter_annihilates (j : Fin 3) :
    annihilates (DivisorRays j) (Multiplicative.ofAdd (divisorCharacter j)) := by
  intro r hr
  have h : r = divisorRay j := Finset.mem_singleton.mp hr
  exact h ▸ divisorCharacter_orthogonal j

private theorem orbit_character_exists (B : Finset Ray) [IsIntegral (Orbit B)]
    (hB : ∃ c, B ⊆ face c) (m : Coord) (hm : annihilates B (Multiplicative.ofAdd m)) :
    ∃ f : (Orbit B).functionField, f ≠ 0 ∧
      ∀ (c : Cone) (hc : B ⊆ face c) (p : Spec (CommRingCat.of (orbitPolynomialRing c B))),
        letI := orbitPatch_open c B hc
        let u := orbitPatch c B hc
        let α := (affineStalkMap u p).hom
        let ρ := algebraMap ((Orbit B).presheaf.stalk (u p)) (Orbit B).functionField
        ρ (α (characterPolynomial c B m)) = f * ρ (α (characterPolynomial c B (-m))) := by
  obtain ⟨ψ, hψ⟩ := orbit_generic_ring B hB
  let t := MonoidAlgebra.of ℂ _ (characterOnFace m hm)
  refine ⟨ψ t, ((characterOnFace_unit m hm).map ψ.hom).ne_zero, fun c hc p => ?_⟩
  letI := orbitPatch_open c B hc
  have hn : annihilates B (Multiplicative.ofAdd (-m)) := by
    intro r hr
    change dot (-m) (rays r) = 0
    rw [dot_neg, show dot m (rays r) = 0 from hm r hr, neg_zero]
  dsimp only
  rw [← orbitProj_characterPart c B m hm, ← orbitProj_characterPart c B (-m) hn]
  have he (v : semigroup (face c)) :
      algebraMap ((Orbit B).presheaf.stalk (orbitPatch c B hc p)) (Orbit B).functionField
        ((affineStalkMap (orbitPatch c B hc) p).hom (orbitProj c B (MonoidAlgebra.of ℂ _ v))) =
          ψ (MonoidAlgebra.of ℂ _ (monoidInclusion hc v)) :=
    by
      have h := congrArg (fun x : CommRingCat.of (chartRing (face c)) ⟶ (Orbit B).functionField =>
        x (MonoidAlgebra.of ℂ _ v)) (hψ c hc p)
      change _ = ψ (chartRingMap hc (MonoidAlgebra.of ℂ _ v)) at h
      have hm : chartRingMap hc (MonoidAlgebra.of ℂ _ v) =
          MonoidAlgebra.of ℂ _ (monoidInclusion hc v) := by
        simp [chartRingMap, MonoidAlgebra.of]
      rw [hm] at h
      exact h
  rw [he, he, characterPart_relation hc m hm, map_mul, map_mul]

private theorem affineStalkMap_injective {R : CommRingCat} [IsDomain R] {Y : Scheme}
    (u : Spec R ⟶ Y) [IsOpenImmersion u] (p : Spec R) :
    Function.Injective (affineStalkMap u p).hom := by
  let S := (Spec R).presheaf.stalk p
  letI : Algebra R S := StructureSheaf.stalkAlgebra R p
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  haveI : IsIso (u.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion u›).2 p
  let e := (asIso (u.stalkMap p)).symm.commRingCatIsoToRingEquiv
  change Function.Injective (fun x : R => e (algebraMap R S x))
  exact e.injective.comp (IsLocalization.injective S p.asIdeal.primeCompl_le_nonZeroDivisors)

private theorem affineStalkMap_isUnit {R : CommRingCat} {Y : Scheme}
    (u : Spec R ⟶ Y) [IsOpenImmersion u] (p : Spec R) (x : R) :
    IsUnit (affineStalkMap u p x) ↔ x ∉ p.asIdeal := by
  let S := (Spec R).presheaf.stalk p
  letI : Algebra R S := StructureSheaf.stalkAlgebra R p
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  haveI : IsIso (u.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion u›).2 p
  let e := (asIso (u.stalkMap p)).symm.commRingCatIsoToRingEquiv
  change IsUnit (e (algebraMap R S x)) ↔ _
  exact (isUnit_map_iff e _).trans (IsLocalization.AtPrime.isUnit_to_map_iff S p.asIdeal x)

private theorem affineStalkMap_span {R : CommRingCat} {Y : Scheme}
    (u : Spec R ⟶ Y) [IsOpenImmersion u] (p : Spec R) (x : R)
    (hp : p.asIdeal = Ideal.span {x}) :
    Ideal.span {affineStalkMap u p x} = IsLocalRing.maximalIdeal (Y.presheaf.stalk (u p)) := by
  let S := (Spec R).presheaf.stalk p
  letI : Algebra R S := StructureSheaf.stalkAlgebra R p
  letI : p.asIdeal.IsPrime := p.isPrime
  letI : IsLocalization.AtPrime S p.asIdeal := StructureSheaf.IsLocalization.to_stalk R p
  haveI : IsIso (u.stalkMap p) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion u›).2 p
  let e := (asIso (u.stalkMap p)).symm.commRingCatIsoToRingEquiv
  change Ideal.span {e (algebraMap R S x)} = _
  have hS := IsLocalization.AtPrime.map_eq_maximalIdeal p.asIdeal S
  rw [hp, Ideal.map_span, Set.image_singleton] at hS
  rw [← Set.image_singleton, ← Ideal.map_span, hS]
  exact IsLocalRing.map_ringEquiv_maximalIdeal e

private theorem quotientLength_unit {R : Type} [CommRing R] (x : R) (hx : IsUnit x) :
    quotientLength x = 0 := by
  unfold quotientLength
  rw [Ideal.span_singleton_eq_top.mpr hx]
  have h : Subsingleton (R ⧸ (⊤ : Ideal R)) := Ideal.Quotient.subsingleton_iff.mpr rfl
  rw [Module.length_eq_zero_iff.mpr h]
  rfl

private theorem quotientLength_maximal {R : Type} [CommRing R] [IsLocalRing R] (x : R)
    (hx : Ideal.span {x} = IsLocalRing.maximalIdeal R) : quotientLength x = 1 := by
  unfold quotientLength
  rw [hx]
  letI : IsSimpleModule R (R ⧸ IsLocalRing.maximalIdeal R) :=
    isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (IsLocalRing.maximalIdeal.isMaximal R))
  rw [Module.length_eq_one]
  rfl

private theorem affineStalkMap_dimension {R : CommRingCat} {Y : Scheme}
    (u : Spec R ⟶ Y) [IsOpenImmersion u] (p : Spec R) :
    ringKrullDim (Y.presheaf.stalk (u p)) = 1 ↔ p.asIdeal.height = 1 := by
  rw [ringKrullDim_stalk_eq_coheight, coheight_eq_of_isOpenImmersion u, ← idealHeight_eq_coheight R p]
  exact WithBot.coe_eq_coe

private theorem coordinateIdeal_height {σ : Type} [Finite σ] (k : σ) :
    (Ideal.span {MvPolynomial.X (R := ℂ) k}).height = 1 :=
  Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero k)) (MvPolynomial.X_prime (i := k)).not_unit

private theorem characterLength_coordinate (c : Cone) (B : Finset Ray) (m : Coord)
    (hB : B ⊆ face c) (p : Spec (CommRingCat.of (orbitPolynomialRing c B)))
    (k : orbitVariables c B) (hp : p.asIdeal = Ideal.span {MvPolynomial.X k})
    (he : (dot m (rays (coneRays c k.1))).toNat ≤ 1) :
    letI := orbitPatch_open c B hB
    quotientLength (affineStalkMap (orbitPatch c B hB) p (characterPolynomial c B m)) =
      ((dot m (rays (coneRays c k.1))).toNat : ℤ) := by
  classical
  letI := orbitPatch_open c B hB
  let u := orbitPatch c B hB
  let α := (affineStalkMap u p).hom
  let e : orbitVariables c B → ℕ := fun l => (dot m (rays (coneRays c l.1))).toNat
  change quotientLength (α (∏ l, (MvPolynomial.X l) ^ e l)) = (e k : ℤ)
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have hun : IsUnit (∏ l ∈ Finset.univ.erase k, α (MvPolynomial.X l ^ e l)) := by
    apply IsUnit.prod_iff.mpr
    intro l hl
    rw [map_pow]
    apply IsUnit.pow
    apply (affineStalkMap_isUnit u p _).mpr
    rw [hp, Ideal.mem_span_singleton]
    exact fun h => (Finset.mem_erase.mp hl).1 ((MvPolynomial.X_dvd_X.mp h).symm)
  have he' : e k ≤ 1 := he
  have hs := affineStalkMap_span u p (MvPolynomial.X k) hp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp he' with h | h
  · rw [h, pow_zero, map_one, one_mul, quotientLength_unit _ hun]
    rfl
  · rw [h, pow_one]
    have hspan : Ideal.span {α (MvPolynomial.X k) * (∏ l ∈ Finset.univ.erase k, α (MvPolynomial.X l ^ e l))} =
        IsLocalRing.maximalIdeal ((Orbit B).presheaf.stalk (u p)) :=
      (Ideal.span_singleton_mul_right_unit hun (α (MvPolynomial.X k))).trans hs
    rw [quotientLength_maximal _ hspan]
    rfl

private theorem characterLength_unit (c : Cone) (B : Finset Ray) (m : Coord)
    (hB : B ⊆ face c) (p : Spec (CommRingCat.of (orbitPolynomialRing c B)))
    (hp : ∀ k : orbitVariables c B, MvPolynomial.X k ∉ p.asIdeal) :
    letI := orbitPatch_open c B hB
    quotientLength (affineStalkMap (orbitPatch c B hB) p (characterPolynomial c B m)) = 0 := by
  letI := orbitPatch_open c B hB
  apply quotientLength_unit
  change IsUnit ((affineStalkMap (orbitPatch c B hB) p).hom (characterPolynomial c B m))
  rw [characterPolynomial, map_prod]
  apply IsUnit.prod_iff.mpr
  intro k _
  rw [map_pow]
  exact ((affineStalkMap_isUnit (orbitPatch c B hB) p _).mpr (hp k)).pow _

private theorem divisorCharacter_bounds : ∀ (j : Fin 3) (r : Ray),
    -1 ≤ dot (divisorCharacter j) (rays r) ∧ dot (divisorCharacter j) (rays r) ≤ 1 := by decide

private noncomputable def wallCycle {X : Scheme} (p : Wall → X) (j : Fin 3) : X →₀ ℤ :=
  ∑ w, Finsupp.single (p w) (wallCoefficient j w)

private theorem wallCycle_at (j : Fin 3) (w : Wall) :
    wallCycle wallPoint j (wallPoint w) = wallCoefficient j w := by
  classical
  rw [wallCycle, Finsupp.finset_sum_apply]
  rw [Finset.sum_eq_single w]
  · exact Finsupp.single_eq_same
  · intro v _ hv
    exact Finsupp.single_eq_of_ne (fun h => hv (wallPoint_injective h.symm))
  · simp

private theorem wallCycle_zero (j : Fin 3) (x : fanGlue.glued)
    (h : ∀ w, wallPoint w = x → wallCoefficient j w = 0) :
    wallCycle wallPoint j x = 0 := by
  classical
  rw [wallCycle, Finsupp.finset_sum_apply]
  apply Finset.sum_eq_zero
  intro w _
  by_cases he : wallPoint w = x
  · rw [h w he, Finsupp.single_zero, Finsupp.zero_apply]
  · exact Finsupp.single_eq_of_ne (Ne.symm he)

private noncomputable def divisorCycle (j : Fin 3) : Orbit (DivisorRays j) →₀ ℤ :=
  Finsupp.comapDomain (orbitι (DivisorRays j)) (wallCycle wallPoint j)
    (orbitι (DivisorRays j)).isEmbedding.injective.injOn

private theorem divisorCycle_apply (j : Fin 3) (p : Orbit (DivisorRays j)) :
    divisorCycle j p = wallCycle wallPoint j (orbitι (DivisorRays j) p) :=
  Finsupp.comapDomain_apply _ _ _ _

private theorem divisorCycle_push (j : Fin 3) :
    (divisorCycle j).mapDomain (orbitι (DivisorRays j)) = wallCycle wallPoint j := by
  apply Finsupp.mapDomain_comapDomain _ (orbitι (DivisorRays j)).isEmbedding.injective
  intro x hx
  by_contra hn
  exact (Finsupp.mem_support_iff.mp hx) (wallCycle_zero j x fun w hw => by
    apply wallCoefficient_zero
    intro hj
    apply hn
    rw [reducedClosed_range, ← hw]
    obtain ⟨c, q, hq, he⟩ := Set.mem_iUnion.mp (wallPoint_generic w).mem
    exact Set.mem_iUnion.mpr ⟨c, q, (Finset.singleton_subset_iff.mpr hj).trans hq, he⟩)

private theorem surfaceWall_coordinate (j : Fin 3) (c : Cone) (hc : DivisorRays j ⊆ face c)
    (p : Spec (CommRingCat.of (orbitPolynomialRing c (DivisorRays j)))) (w : Wall)
    (hw : wallPoint w = orbitι (DivisorRays j) (orbitPatch c (DivisorRays j) hc p))
    (hcoeff : wallCoefficient j w ≠ 0) :
    ∃ k : orbitVariables c (DivisorRays j), p.asIdeal = Ideal.span {MvPolynomial.X k} := by
  have hj : divisorRay j ∈ wallRays w := by
    by_contra hn
    exact hcoeff (wallCoefficient_zero j w hn)
  have hchart : wallRays w ⊆ face c := by
    have hm := (wallPoint_generic w).mem
    have he := congrArg
      (fun f : Spec (CommRingCat.of (orbitPolynomialRing c (DivisorRays j))) ⟶ fanGlue.glued => f p)
      (orbitPatch_fac c (DivisorRays j) hc)
    change orbitι (DivisorRays j) (orbitPatch c (DivisorRays j) hc p) =
      fanGlue.ι c (orbitChartInclusion c (DivisorRays j) p) at he
    rw [hw, he, ← Set.mem_preimage, preimage_globalOrbitSet] at hm
    exact hm.trans (primeRays_subset c _)
  have hpair : ∃ r : Ray, r ≠ divisorRay j ∧ wallRays w = {r, divisorRay j} := by
    change divisorRay j ∈ insert (wallPair w).1 {(wallPair w).2} at hj
    rcases Finset.mem_insert.mp hj with h | h
    · refine ⟨(wallPair w).2, ?_, ?_⟩
      · rw [h]
        exact (wallPair_ne w).symm
      · rw [h]
        exact Finset.pair_comm _ _
    · have h' := Finset.mem_singleton.mp h
      refine ⟨(wallPair w).1, ?_, ?_⟩
      · rw [h']
        exact wallPair_ne w
      · rw [h']
        rfl
  obtain ⟨r, hr, hwr⟩ := hpair
  have hr' : r ∈ face c := hchart (hwr ▸ Finset.mem_insert_self _ _)
  obtain ⟨k, rfl⟩ := (mem_face c r).mp hr'
  let l : orbitVariables c (DivisorRays j) := ⟨k, fun hm => hr (Finset.mem_singleton.mp hm)⟩
  exact ⟨l, (coordinate_span_ideal c _ hc l w hwr p).mp hw.symm⟩

private theorem divisorCycle_principal (j : Fin 3) :
    @IsPrincipalCycle (Orbit (DivisorRays j))
      (orbitIntegral (DivisorRays j) (divisorRay_cone j)) (divisorCycle j) := by
  classical
  let B := DivisorRays j
  let m := divisorCharacter j
  letI := orbitIntegral B (divisorRay_cone j)
  obtain ⟨f, hf, hloc⟩ := orbit_character_exists B (divisorRay_cone j) m (divisorCharacter_annihilates j)
  refine ⟨f, hf, fun x => ?_⟩
  let U := orbitCover B
  let a := U.idx x
  obtain ⟨p, hp⟩ := U.covers x
  let c := a.1
  have hc : B ⊆ face c := a.2
  let u := orbitPatch c B hc
  letI := orbitPatch_open c B hc
  have hx : u p = x := hp
  rw [← hx]
  have dim : ringKrullDim ((Orbit B).presheaf.stalk (u p)) = 1 ↔ p.asIdeal.height = 1 :=
    affineStalkMap_dimension u p
  by_cases hd : ringKrullDim ((Orbit B).presheaf.stalk (u p)) = 1
  · rw [if_pos hd]
    let α := (affineStalkMap u p).hom
    let v := characterPolynomial c B m
    let v' := characterPolynomial c B (-m)
    have hn (z : Coord) : α (characterPolynomial c B z) ≠ 0 := by
      intro h
      exact characterPolynomial_ne_zero c B z
        (affineStalkMap_injective u p (h.trans (map_zero α).symm))
    refine ⟨α v, α v', hn m, hn (-m), hloc c hc p, ?_⟩
    by_cases hk : ∃ k : orbitVariables c B, MvPolynomial.X k ∈ p.asIdeal
    · obtain ⟨k, hk⟩ := hk
      letI : p.asIdeal.IsPrime := p.isPrime
      have he := Ideal.eq_span_singleton_of_height_eq_one (dim.mp hd) hk (MvPolynomial.X_prime (i := k))
      have hj : divisorRay j ∈ face c := hc (Finset.mem_singleton_self _)
      obtain ⟨i, hi⟩ := (mem_face c _).mp hj
      have hik : i ≠ k.1 := by
        intro h
        exact k.2 (Finset.mem_singleton.mpr (h ▸ hi))
      obtain ⟨w, hw⟩ := wall_of_coordinates c i k.1 hik
      rw [hi] at hw
      have hpt := (coordinate_span_ideal c B hc k w hw p).mpr he
      have hcoef := wallCoefficient_insert j w (coneRays c k.1)
        (fun h => k.2 (Finset.mem_singleton.mpr h)) hw
      obtain ⟨hmin, hmax⟩ := divisorCharacter_bounds j (coneRays c k.1)
      have h₁ : (dot m (rays (coneRays c k.1))).toNat ≤ 1 := by
        change (dot (divisorCharacter j) (rays (coneRays c k.1))).toNat ≤ 1
        omega
      have h₂ : (dot (-m) (rays (coneRays c k.1))).toNat ≤ 1 := by
        rw [dot_neg]
        change (-dot (divisorCharacter j) (rays (coneRays c k.1))).toNat ≤ 1
        omega
      change divisorCycle j (u p) =
        quotientLength (affineStalkMap u p (characterPolynomial c B m)) -
          quotientLength (affineStalkMap u p (characterPolynomial c B (-m)))
      rw [divisorCycle_apply, hpt, wallCycle_at, hcoef,
        characterLength_coordinate c B m hc p k he h₁,
        characterLength_coordinate c B (-m) hc p k he h₂, dot_neg]
      change dot m (rays (coneRays c k.1)) =
        ((dot m (rays (coneRays c k.1))).toNat : ℤ) -
          ((-dot m (rays (coneRays c k.1))).toNat : ℤ)
      omega
    · have hn' (k : orbitVariables c B) : MvPolynomial.X k ∉ p.asIdeal := fun h => hk ⟨k, h⟩
      change divisorCycle j (u p) =
        quotientLength (affineStalkMap u p (characterPolynomial c B m)) -
          quotientLength (affineStalkMap u p (characterPolynomial c B (-m)))
      rw [characterLength_unit c B m hc p hn', characterLength_unit c B (-m) hc p hn', sub_self,
        divisorCycle_apply]
      apply wallCycle_zero
      intro w hw
      by_contra hcoeff
      obtain ⟨k, he⟩ := surfaceWall_coordinate j c hc p w hw hcoeff
      exact hn' k (he ▸ Ideal.subset_span (Set.mem_singleton _))
  · rw [if_neg hd, divisorCycle_apply]
    apply wallCycle_zero
    intro w hw
    by_contra hcoeff
    obtain ⟨k, he⟩ := surfaceWall_coordinate j c hc p w hw hcoeff
    apply hd
    apply dim.mpr
    rw [he]
    exact coordinateIdeal_height k

private theorem wallCycle_sum {X : Scheme} (p : Wall → X) :
    (∑ j, wallCycle p j) = ∑ w ∈ selectedWalls, Finsupp.single (p w) (1 : ℤ) := by
  classical
  unfold wallCycle
  rw [Finset.sum_comm]
  have hf : Finset.univ.filter (· ∈ selectedWalls) = selectedWalls := by ext; simp
  conv_rhs => rw [← hf, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro w _
  change (∑ j, Finsupp.singleAddHom (M := ℤ) (p w) (wallCoefficient j w)) = _
  rw [← map_sum, wallCoefficient_sum]
  by_cases hw : w ∈ selectedWalls <;> simp [hw]

private theorem fundamental_of_genericPoints {X Z : Scheme} [IsNoetherian Z]
    (i : Z ⟶ X) (p : Wall → X) (z : (↑selectedWalls : Set Wall) → Z)
    (hz : Function.Injective z) (hgen : genericPoints Z = Set.range z)
    (hip : ∀ w, i (z w) = p w) :
    fundamentalClass i = QuotientAddGroup.mk' (rationalEquivalence X)
      (∑ w ∈ selectedWalls, Finsupp.single (p w) (1 : ℤ)) := by
  classical
  let pts := (genericPoints.finite (finite_irreducibleComponents_of_isNoetherian (X := Z))).toFinset
  have hp : pts = Finset.univ.image z := by
    ext x
    simp [pts, hgen]
  change QuotientAddGroup.mk' (rationalEquivalence X)
    ((∑ x ∈ pts, Finsupp.single x (1 : ℤ)).mapDomain i) = _
  apply congrArg (QuotientAddGroup.mk' (rationalEquivalence X))
  rw [hp, Finset.sum_image (fun _ _ _ _ e => hz e)]
  change Finsupp.mapDomain.addMonoidHom i (∑ w, Finsupp.single (z w) (1 : ℤ)) = _
  rw [map_sum]
  simp only [Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain_single, hip]
  exact Finset.sum_attach selectedWalls (fun w => Finsupp.single (p w) (1 : ℤ))

private structure FanOrbitGeometry where
  wallPoint : Wall → fanGlue.glued
  surface : Fin 3 → Scheme
  integral : ∀ j, IsIntegral (surface j)
  surfaceMap : ∀ j, surface j ⟶ fanGlue.glued
  surfaceClosed : ∀ j, IsClosedImmersion (surfaceMap j)
  cycle : ∀ j, surface j →₀ ℤ
  principal : ∀ j, @IsPrincipalCycle (surface j) (integral j) (cycle j)
  pushCycle : ∀ j, (cycle j).mapDomain (surfaceMap j) = wallCycle wallPoint j
  curves : Scheme
  inclusion : curves ⟶ fanGlue.glued
  closed : IsClosedImmersion inclusion
  smooth : Smooth (inclusion ≫ fanBase)
  component : (↑selectedWalls : Set Wall) → curves
  injective : Function.Injective component
  generic : genericPoints curves = Set.range component
  point_eq : ∀ w, inclusion (component w) = wallPoint w

private noncomputable def fanOrbitGeometry : FanOrbitGeometry where
  wallPoint := wallPoint
  surface j := Orbit (DivisorRays j)
  integral j := orbitIntegral (DivisorRays j) (divisorRay_cone j)
  surfaceMap j := orbitι (DivisorRays j)
  surfaceClosed _ := inferInstance
  cycle := divisorCycle
  principal := divisorCycle_principal
  pushCycle := divisorCycle_push
  curves := SelectedCurve
  inclusion := selectedι
  closed := inferInstance
  smooth := selected_smooth
  component := selectedPoint
  injective := selectedPoint_injective
  generic := selected_generic
  point_eq := selectedPoint_eq

end OMA.Fan107271

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open OMA.S_mo_107271 OMA.Fan107271

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_107271.main) := by
  classical
  intro h
  let d := fanOrbitGeometry
  letI := fanSmooth
  letI := fanProper
  letI := d.closed
  letI := d.smooth
  have hn : Nonempty d.curves := ⟨d.component ⟨3, by decide⟩⟩
  have hne := h fanBase fanToric d.inclusion hn
  letI : IsLocallyNoetherian d.curves :=
    LocallyOfFiniteType.isLocallyNoetherian (d.inclusion ≫ fanBase)
  letI : CompactSpace d.curves := QuasiCompact.compactSpace_of_compactSpace (d.inclusion ≫ fanBase)
  letI : IsNoetherian d.curves := ⟨⟩
  apply hne
  rw [fundamental_of_genericPoints d.inclusion d.wallPoint d.component d.injective d.generic
    d.point_eq, ← wallCycle_sum]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  refine AddSubgroup.sum_mem _ fun j _ => ?_
  apply AddSubgroup.subset_closure
  exact ⟨d.surface j, d.integral j, d.surfaceMap j, d.surfaceClosed j, d.cycle j,
    d.principal j, (d.pushCycle j).symm⟩
