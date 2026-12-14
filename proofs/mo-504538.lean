import OMAStatements.S_mo_504538

/- Crux:
For every universe u, all schemes X Y : Scheme.{u}, and every morphism
f : Y ⟶ X with IsClosedImmersion f and IsAffine Y, if f is surjective on
points and for every affine open U of X the ideal ker(f.app U) has square
zero, then for every a : Γ(Y, ⊤) there is an A : Γ(X, ⊤) with f.appTop A = a.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open OMA.S_mo_504538
open scoped AlgebraicGeometry Filter

universe u

private def res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U) :
    Γ(X, U) →+* Γ(X, V) := (X.presheaf.map (homOfLE h).op).hom

private theorem res_res {X : Scheme.{u}} {U V W : X.Opens} (h : W ≤ V) (g : V ≤ U)
    (a : Γ(X, U)) : res h (res g a) = res (h.trans g) a := by
  simp only [res, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

private theorem app_res {X Y : Scheme.{u}} (f : Y ⟶ X) {U V : X.Opens} (h : V ≤ U)
    (a : Γ(X, U)) :
    f.app V (res h a) = res (f.preimage_mono h) (f.app U a) := by
  change f.app V ((X.presheaf.map (homOfLE h).op) a) =
    (Y.presheaf.map ((Opens.map f.base).map (homOfLE h)).op) (f.app U a)
  rw [← CommRingCat.comp_apply, f.naturality, CommRingCat.comp_apply]
  rfl

private theorem preimage_inj {X Y : Scheme.{u}} {f : Y ⟶ X} (hf : Function.Surjective f) :
    Function.Injective (fun U : X.Opens ↦ f ⁻¹ᵁ U) := by
  intro U V h
  ext x
  obtain ⟨y, rfl⟩ := hf x
  exact SetLike.ext_iff.mp h y

private theorem exists_affine_principal_cover {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsClosedImmersion f] [IsAffine Y] :
    ∃ s : Finset Γ(Y, ⊤), Ideal.span (s : Set Γ(Y, ⊤)) = ⊤ ∧
      ∀ r ∈ s, ∃ U : X.affineOpens, f ⁻¹ᵁ U.1 = Y.basicOpen r := by
  classical
  let S : Set Γ(Y, ⊤) := {r | ∃ U : X.affineOpens, f ⁻¹ᵁ U.1 = Y.basicOpen r}
  have hS : Ideal.span S = ⊤ := by
    rw [← (isAffineOpen_top Y).self_le_iSup_basicOpen_iff]
    intro y _
    obtain ⟨U, hU, hyU, _⟩ := exists_isAffineOpen_mem_and_subset (x := f y) (U := ⊤) (by trivial)
    obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hyr, hrU⟩ :=
      (isBasis_basicOpen Y).exists_subset_of_mem_open (show y ∈ f ⁻¹ᵁ U from hyU) (f ⁻¹ᵁ U).2
    obtain ⟨a, ha⟩ := f.app_surjective U hU (res le_top r)
    have eq : f ⁻¹ᵁ (X.basicOpen a) = Y.basicOpen r := by
      rw [Scheme.preimage_basicOpen, ha]
      change Y.basicOpen (Y.presheaf.map (homOfLE le_top).op r) = _
      rw [Y.basicOpen_res]
      exact inf_eq_right.mpr hrU
    exact Opens.mem_iSup.mpr ⟨⟨r, ⟨⟨_, hU.basicOpen a⟩, eq⟩⟩, hyr⟩
  obtain ⟨s, hs, hspan⟩ := (Ideal.span_eq_top_iff_finite S).mp hS
  exact ⟨s, hspan, fun r hr ↦ hs hr⟩

private theorem basicOpen_res {X : Scheme.{u}} {U V : X.Opens} (h : V ≤ U)
    (a : Γ(X, U)) : X.basicOpen (res h a) = V ⊓ X.basicOpen a :=
  X.basicOpen_res a (homOfLE h).op

private theorem vanish_after_power {X : Scheme.{u}} {U V : X.Opens} (hU : IsAffineOpen U)
    (g : Γ(X, U)) (e : X.basicOpen g = V) (b : Γ(X, U))
    (hb : res (e.symm.trans_le (X.basicOpen_le g)) b = 0) :
    ∃ n : ℕ, g ^ n * b = 0 := by
  subst V
  exact exists_pow_mul_eq_zero_of_res_basicOpen_eq_zero_of_isAffineOpen X hU b g hb

private theorem extend_kernel_section {X Y : Scheme.{u}} (f : Y ⟶ X) [IsClosedImmersion f]
    {U V : X.Opens} (hU : IsAffineOpen U)
    (g : Γ(X, U)) (e : X.basicOpen g = V) (d : Γ(X, V)) (hd : f.app V d = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ b : Γ(X, U), f.app U b = 0 ∧
      res (e.symm.trans_le (X.basicOpen_le g)) b =
        (res (e.symm.trans_le (X.basicOpen_le g)) g) ^ n * d := by
  subst V
  let v := X.basicOpen_le g
  letI := hU.isLocalization_basicOpen g
  obtain ⟨p, a, ha⟩ := IsLocalization.Away.surj g d
  change d * res v g ^ p = res v a at ha
  rw [mul_comm] at ha
  have hz : res (f.preimage_mono v) (f.app U a) = 0 := by
    rw [← app_res f v a, ← ha]
    change (f.app _).hom (res v g ^ p * d) = 0
    rw [map_mul, show (f.app _).hom d = 0 from hd, mul_zero]
  have e : Y.basicOpen (f.app U g) = f ⁻¹ᵁ X.basicOpen g := (f.preimage_basicOpen g).symm
  obtain ⟨q, hq⟩ := vanish_after_power (hU.preimage f) (f.app U g) e (f.app U a) hz
  refine Filter.eventually_atTop.mpr ⟨q + p, fun n hn ↦ ?_⟩
  have hn' : q ≤ n - p := by omega
  refine ⟨g ^ (n - p) * a, ?_, ?_⟩
  · change (f.app U).hom (g ^ (n - p) * a) = 0
    rw [map_mul, map_pow, ← Nat.sub_add_cancel hn', pow_add, mul_assoc]
    rw [show (f.app U).hom g ^ q * (f.app U).hom a = 0 from hq, mul_zero]
  · change res v (g ^ (n - p) * a) = res v g ^ n * d
    rw [map_mul, map_pow, ← ha, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : p ≤ n)]

private theorem mul_eq_of_square_zero {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (hsq : RingHom.ker φ ^ 2 = ⊥) {a b z : R}
    (hab : φ a = φ b) (hz : φ z = 0) (n : ℕ) :
    a ^ n * z = b ^ n * z := by
  have h : a ^ n - b ^ n ∈ RingHom.ker φ := by
    rw [RingHom.mem_ker, map_sub, map_pow, map_pow, hab, sub_self]
  have hm := Ideal.mul_mem_mul h (RingHom.mem_ker.mpr hz)
  rw [← pow_two, hsq, Ideal.mem_bot, sub_mul, sub_eq_zero] at hm
  exact hm

set_option maxHeartbeats 1000000 in
private theorem square_zero_sections_surjective {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsClosedImmersion f] [IsAffine Y]
    (hf : Function.Surjective f)
    (hsq : ∀ U : X.affineOpens, (RingHom.ker (f.app U.1).hom) ^ 2 = ⊥) :
    Function.Surjective f.appTop := by
  classical
  intro a
  obtain ⟨s, hspan, hs⟩ := exists_affine_principal_cover f
  choose U hU using fun i : s ↦ hs i.1 i.2
  let V (i j : s) : X.Opens := (U i).1 ⊓ (U j).1
  let L (i j : s) : Γ(X, (U i).1) →+* Γ(X, V i j) := res inf_le_left
  let R (i j : s) : Γ(X, (U j).1) →+* Γ(X, V i j) := res inf_le_right
  choose a' ha' using fun i : s ↦ f.app_surjective _ (U i).2 (res le_top a)
  choose g hg using fun (i k : s) ↦ f.app_surjective _ (U i).2 (res le_top (k : Γ(Y, ⊤)))
  have e (i k : s) : X.basicOpen (g i k) = V i k := by
    apply preimage_inj hf
    change f ⁻¹ᵁ X.basicOpen (g i k) = f ⁻¹ᵁ V i k
    rw [Scheme.preimage_basicOpen, hg, basicOpen_res, ← hU k]
    rfl
  have hV (i j : s) : IsAffineOpen (V i j) := e i j ▸ (U i).2.basicOpen (g i j)
  let d (i j : s) : Γ(X, V i j) := L i j (a' i) - R i j (a' j)
  have hd (i j : s) : f.app (V i j) (d i j) = 0 := by
    change (f.app (V i j)).hom (res inf_le_left (a' i) - res inf_le_right (a' j)) = 0
    rw [map_sub]
    change f.app _ (res inf_le_left (a' i)) - f.app _ (res inf_le_right (a' j)) = 0
    simp only [app_res, ha', res_res, sub_self]
  have hgg (i j k : s) : f.app (V i j) (L i j (g i k)) = f.app (V i j) (R i j (g j k)) := by
    change f.app _ (res inf_le_left (g i k)) = f.app _ (res inf_le_right (g j k))
    simp only [app_res, hg, res_res]
  -- For each k, extend the differences against the lift on U k and clear denominators.
  have patch (k : s) : ∃ (n : ℕ) (b : ∀ i : s, Γ(X, (U i).1)),
      (∀ i, f.app (U i).1 (b i) = 0) ∧
      ∀ i j, L i j (b i) - R i j (b j) = (L i j (g i k)) ^ n * d i j := by
    have hExt (i : s) : ∀ᶠ p : ℕ in Filter.atTop, ∃ b : Γ(X, (U i).1),
        f.app (U i).1 b = 0 ∧ L i k b = (L i k (g i k)) ^ p * d i k :=
      extend_kernel_section f (U i).2 (g i k) (e i k) (d i k) (hd i k)
    obtain ⟨p, hp⟩ := (Filter.eventually_all.mpr hExt).exists
    choose b hb0 hb using hp
    have vanish (i j : s) : ∃ q : ℕ, (L i j (g i k)) ^ q *
        (L i j (b i) - R i j (b j) - (L i j (g i k)) ^ p * d i j) = 0 := by
      let W : X.Opens := V i j ⊓ (U k).1
      have hw : X.basicOpen (L i j (g i k)) = W := by
        change X.basicOpen (res inf_le_left (g i k)) = W
        rw [basicOpen_res, e]
        dsimp [V, W]
        ac_rfl
      have hWi : W ≤ V i k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
      have hWj : W ≤ V j k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
      let r : Γ(X, V i j) →+* Γ(X, W) := res inf_le_left
      let ri : Γ(X, V i k) →+* Γ(X, W) := res hWi
      let rj : Γ(X, V j k) →+* Γ(X, W) := res hWj
      have ai : r (L i j (b i)) = r (L i j (g i k)) ^ p * ri (d i k) := by
        have H := congrArg ri (hb i)
        simpa only [L, r, ri, res_res, map_mul, map_pow] using H
      have aj : r (R i j (b j)) = r (R i j (g j k)) ^ p * rj (d j k) := by
        have H := congrArg rj (hb j)
        simpa only [L, R, r, rj, res_res, map_mul, map_pow] using H
      have aj' : r (R i j (b j)) = r (L i j (g i k)) ^ p * rj (d j k) := by
        rw [aj]
        apply mul_eq_of_square_zero (f.app W).hom (hsq ⟨W, hw ▸ (hV i j).basicOpen _⟩) _ _ p
        · change f.app W (res inf_le_left (R i j (g j k))) =
            f.app W (res inf_le_left (L i j (g i k)))
          let h : W ≤ V i j := inf_le_left
          rw [app_res f h (R i j (g j k)), app_res f h (L i j (g i k)), hgg]
        · change f.app W (res hWj (d j k)) = 0
          rw [app_res, hd, map_zero]
      have hdW : ri (d i k) - rj (d j k) = r (d i j) := by
        simp only [d, r, ri, rj, L, R, map_sub, res_res]
        abel
      apply vanish_after_power (hV i j) (L i j (g i k)) hw
      change r (L i j (b i) - R i j (b j) - (L i j (g i k)) ^ p * d i j) = 0
      rw [map_sub, map_sub, map_mul, map_pow, ai, aj', ← mul_sub, hdW, sub_self]
    choose q hq using vanish
    let Q := Finset.univ.sup (fun ij : s × s ↦ q ij.1 ij.2)
    refine ⟨Q + p, fun i ↦ (g i k) ^ Q * b i, ?_, ?_⟩
    · intro i
      change (f.app (U i).1).hom ((g i k) ^ Q * b i) = 0
      simp only [map_mul, show (f.app (U i).1).hom (b i) = 0 from hb0 i, mul_zero]
    · intro i j
      have qle : q i j ≤ Q := Finset.le_sup (f := fun ij : s × s ↦ q ij.1 ij.2)
        (Finset.mem_univ (i, j))
      have H : (L i j (g i k)) ^ Q *
          (L i j (b i) - R i j (b j) - (L i j (g i k)) ^ p * d i j) = 0 := by
        rw [← Nat.sub_add_cancel qle, pow_add, mul_assoc, hq, mul_zero]
      have comp : (R i j (g j k)) ^ Q * R i j (b j) =
          (L i j (g i k)) ^ Q * R i j (b j) := by
        apply mul_eq_of_square_zero (f.app (V i j)).hom (hsq ⟨_, hV i j⟩) (hgg i j k).symm _ Q
        change f.app _ (res inf_le_right (b j)) = 0
        rw [app_res, hb0, map_zero]
      rw [map_mul, map_mul, map_pow, map_pow, comp, ← mul_sub]
      rwa [mul_sub, ← mul_assoc, ← pow_add, sub_eq_zero] at H
  choose n b hb0 hb using patch
  -- The powers of the covering functions still generate the unit ideal.
  have hspan' : Ideal.span (Set.range (fun i : s ↦ (i : Γ(Y, ⊤)) ^ n i)) = ⊤ :=
    Ideal.span_range_pow_eq_top _ hspan n
  have h1 : (1 : Γ(Y, ⊤)) ∈ Ideal.span (Set.range (fun i : s ↦ (i : Γ(Y, ⊤)) ^ n i)) :=
    by simp [hspan']
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  choose c' hc' using fun (i k : s) ↦ f.app_surjective _ (U i).2 (res le_top (c k))
  let E (i : s) : Γ(X, (U i).1) := ∑ k : s, c' i k * b k i
  let S (i : s) : Γ(X, (U i).1) := a' i - E i
  have Sy (i : s) : f.app (U i).1 (S i) = res le_top a := by
    change (f.app (U i).1).hom (a' i - ∑ k : s, c' i k * b k i) = _
    simp only [map_sub, map_sum, map_mul, show ∀ k, (f.app (U i).1).hom (b k i) = 0 from
      fun k ↦ hb0 k i, mul_zero, Finset.sum_const_zero, sub_zero]
    exact ha' i
  have compatible : TopCat.Presheaf.IsCompatible X.presheaf (fun i ↦ (U i).1) S := by
    intro i j
    change L i j (S i) = R i j (S j)
    simp only [S, map_sub]
    suffices H : L i j (E i) - R i j (E j) = d i j by
      change L i j (E i) - R i j (E j) = L i j (a' i) - R i j (a' j) at H
      linear_combination -H
    let φ := (f.app (V i j)).hom
    have hcoeff (k : s) : φ (L i j (c' i k)) = φ (R i j (c' j k)) := by
      change f.app _ (res inf_le_left (c' i k)) = f.app _ (res inf_le_right (c' j k))
      simp only [app_res, hc', res_res]
    have hbr (k : s) : φ (R i j (b k j)) = 0 := by
      change f.app _ (res inf_le_right (b k j)) = 0
      rw [app_res, hb0, map_zero]
    have hmul (k : s) : R i j (c' j k) * R i j (b k j) =
        L i j (c' i k) * R i j (b k j) := by
      simpa only [pow_one] using mul_eq_of_square_zero φ (hsq ⟨_, hV i j⟩)
        (hcoeff k).symm (hbr k) 1
    have hsum : φ (∑ k : s, L i j (c' i k) * (L i j (g i k)) ^ n k) = 1 := by
      simp only [map_sum, map_mul, map_pow]
      change (∑ k : s, f.app _ (res inf_le_left (c' i k)) *
        (f.app _ (res inf_le_left (g i k))) ^ n k) = 1
      simp only [app_res, hc', hg, res_res, ← map_pow, ← map_mul, ← map_sum]
      rw [hc, map_one]
    have hscale : (∑ k : s, L i j (c' i k) * (L i j (g i k)) ^ n k) * d i j = d i j := by
      simpa only [pow_one, one_mul] using mul_eq_of_square_zero φ (hsq ⟨_, hV i j⟩)
        (hsum.trans φ.map_one.symm) (hd i j) 1
    simp only [E, map_sum, map_mul, ← Finset.sum_sub_distrib, hmul, ← mul_sub, hb, ← mul_assoc]
    rw [← Finset.sum_mul, hscale]
  -- Glue the corrected lifts and check the image on the same cover.
  have hcoverY : (⊤ : Y.Opens) ≤ ⨆ i : s, f ⁻¹ᵁ (U i).1 := by
    simp_rw [hU]
    exact ((isAffineOpen_top Y).self_le_iSup_basicOpen_iff).mpr hspan
  have hcoverX : (⊤ : X.Opens) ≤ ⨆ i : s, (U i).1 := by
    intro x _
    obtain ⟨y, rfl⟩ := hf x
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hcoverY (show y ∈ (⊤ : Y.Opens) from trivial))
    exact Opens.mem_iSup.mpr ⟨j, hj⟩
  obtain ⟨A, hA, _⟩ := X.sheaf.existsUnique_gluing' (fun i ↦ (U i).1) ⊤
    (fun _ ↦ homOfLE le_top) hcoverX S compatible
  refine ⟨A, ?_⟩
  apply Y.sheaf.eq_of_locally_eq' (fun i ↦ f ⁻¹ᵁ (U i).1) ⊤
    (fun _ ↦ homOfLE le_top) hcoverY
  intro i
  let h : (U i).1 ≤ ⊤ := le_top
  change res (f.preimage_mono h) (f.app ⊤ A) = res le_top a
  rw [← app_res f h A, show res h A = S i from hA i, Sy]

private theorem affine_of_square_zero {X Y : Scheme.{u}}
    (f : Y ⟶ X) [IsClosedImmersion f] [IsAffine Y]
    (hf : Function.Surjective f)
    (hsq : ∀ U : X.affineOpens, (RingHom.ker (f.app U.1).hom) ^ 2 = ⊥) :
    IsAffine X := by
  classical
  obtain ⟨s, hspan, hs⟩ := exists_affine_principal_cover f
  let t : s → Γ(Y, ⊤) := Subtype.val
  have ht : Set.range t = (s : Set Γ(Y, ⊤)) := by simp [t]
  have hsurj := square_zero_sections_surjective f hf hsq
  choose a ha using fun j : s ↦ hsurj (t j)
  have incl : ∀ j, IsAffineOpen (X.basicOpen (a j)) := by
    intro j
    obtain ⟨U, hU⟩ := hs _ j.property
    have eq : X.basicOpen (a j) = U.1 := preimage_inj hf (by
      change f ⁻¹ᵁ X.basicOpen (a j) = f ⁻¹ᵁ U.1
      rw [Scheme.preimage_basicOpen_top, ha, hU])
    exact eq ▸ U.2
  refine isAffine_of_isAffineOpen_basicOpen (Set.range a) ?_ (by rintro _ ⟨j, rfl⟩; exact incl j)
  have hmap : Ideal.map f.appTop.hom (Ideal.span (Set.range a)) = ⊤ := by
    rw [Ideal.map_span, ← Set.range_comp, show f.appTop ∘ a = t by funext j; exact ha j, ht, hspan]
  have hm : (1 : Γ(Y, ⊤)) ∈ Ideal.map f.appTop.hom (Ideal.span (Set.range a)) := by simp [hmap]
  obtain ⟨b, hb, hb1⟩ := (Ideal.mem_map_iff_of_surjective _ hsurj).mp hm
  have he : X.basicOpen b = ⊤ := preimage_inj hf (by
    change f ⁻¹ᵁ X.basicOpen b = (⊤ : Y.Opens)
    rw [Scheme.preimage_basicOpen_top, show f.appTop b = 1 from hb1, Y.basicOpen_one])
  apply Ideal.eq_top_of_isUnit_mem _ hb
  apply X.toRingedSpace.isUnit_of_isUnit_germ
  intro x hx
  exact (X.mem_basicOpen_top b x).mp (he.ge hx)

private theorem pow_inclusion_closed {X : Scheme.{u}} (I : X.IdealSheafData)
    {m n : ℕ} (hmn : m ≤ n) :
    IsClosedImmersion (Scheme.IdealSheafData.inclusion
      (I := I ^ (n + 1)) (J := I ^ (m + 1))
      (fun _ ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))) := by
  let L := I ^ (n + 1)
  let K := I ^ (m + 1)
  let f : K.subscheme ⟶ L.subscheme :=
    Scheme.IdealSheafData.inclusion (fun _ ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))
  haveI : IsClosedImmersion (f ≫ L.subschemeι) := by
    have h : f ≫ L.subschemeι = K.subschemeι := Scheme.IdealSheafData.inclusion_subschemeι _
    rw [h]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion f L.subschemeι

private theorem pow_inclusion_kernel {X : Scheme.{u}} (I : X.IdealSheafData)
    {m n : ℕ} (hmn : m ≤ n) (k : ℕ) (hk : n + 1 ≤ (m + 1) * k) :
    let f := Scheme.IdealSheafData.inclusion
      (I := I ^ (n + 1)) (J := I ^ (m + 1))
      (fun _ ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))
    f.ker ^ k = ⊥ := by
  let L := I ^ (n + 1)
  let K := I ^ (m + 1)
  let f : K.subscheme ⟶ L.subscheme :=
    Scheme.IdealSheafData.inclusion (fun _ ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))
  change f.ker ^ k = ⊥
  let U (V : X.affineOpens) : L.subscheme.affineOpens :=
    ⟨L.subschemeι ⁻¹ᵁ V.1, V.2.preimage L.subschemeι⟩
  have hcover : ⨆ V, (U V).1 = ⊤ := by
    apply top_unique
    intro z _
    obtain ⟨V, hV, hz, _⟩ :=
      exists_isAffineOpen_mem_and_subset (x := L.subschemeι z) (U := ⊤) (by trivial)
    exact Opens.mem_iSup.mpr ⟨⟨V, hV⟩, hz⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top U hcover
  intro V
  change (f.ker.ideal (U V)) ^ k = ⊥
  have hcomp : f ≫ L.subschemeι = K.subschemeι :=
    Scheme.IdealSheafData.inclusion_subschemeι _
  have hcomap : (f.ker.ideal (U V)).comap (L.subschemeι.app V.1).hom = K.ideal V := by
    rw [← Scheme.IdealSheafData.ideal_map_of_isAffineHom, Scheme.IdealSheafData.map_ker,
      hcomp, Scheme.IdealSheafData.ker_subschemeι]
  rw [← Ideal.map_comap_of_surjective (L.subschemeι.app V.1).hom
    (L.subschemeι_app_surjective V) (f.ker.ideal (U V)), hcomap, ← Ideal.map_pow]
  change Ideal.map (L.subschemeι.app V.1).hom ((I.ideal V ^ (m + 1)) ^ k) = ⊥
  apply le_antisymm _ bot_le
  rw [← pow_mul, Ideal.map_le_iff_le_comap, ← RingHom.ker_eq_comap_bot,
    L.ker_subschemeι_app V]
  exact Ideal.pow_le_pow_right hk

private theorem pow_inclusion_surjective {X : Scheme.{u}} (I : X.IdealSheafData)
    {m n : ℕ} (hmn : m ≤ n) :
    Function.Surjective (Scheme.IdealSheafData.inclusion
      (I := I ^ (n + 1)) (J := I ^ (m + 1))
      (fun _ ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))) := by
  let L := I ^ (n + 1)
  let K := I ^ (m + 1)
  let f : K.subscheme ⟶ L.subscheme :=
    Scheme.IdealSheafData.inclusion (fun _ ↦ Ideal.pow_le_pow_right (Nat.succ_le_succ hmn))
  intro x
  have h : L.subschemeι x ∈ Set.range K.subschemeι := by
    rw [K.range_subschemeι, show K.support = L.support by simp [K, L]]
    rw [← L.range_subschemeι]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h
  refine ⟨y, L.subschemeι.isClosedEmbedding.injective ?_⟩
  exact (Scheme.Hom.comp_apply f L.subschemeι y).symm.trans
    ((congrArg (fun g : K.subscheme ⟶ X ↦ g y)
      (Scheme.IdealSheafData.inclusion_subschemeι _)).trans hy)

private theorem affine_thickenings {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsAffine Z] (n : ℕ) : IsAffine ((thickenings i.ker).obj n) := by
  induction n with
  | zero =>
    change IsAffine (i.ker ^ (0 + 1)).subscheme
    rw [Nat.zero_add, pow_one]
    exact IsAffine.of_isIso (inv i.toImage)
  | succ n ih =>
    letI : IsAffine ((thickenings i.ker).obj n) := ih
    let h : n ≤ n + 1 := Nat.le_succ n
    let f := (thickenings i.ker).map (homOfLE h)
    letI : IsClosedImmersion f := pow_inclusion_closed i.ker h
    refine affine_of_square_zero f (pow_inclusion_surjective i.ker h) ?_
    intro U
    have hk : f.ker ^ 2 = ⊥ :=
      pow_inclusion_kernel i.ker h 2 (by omega)
    have eq := congrArg (fun J : ((thickenings i.ker).obj (n + 1)).IdealSheafData ↦ J.ideal U) hk
    simpa using eq

theorem OMA.solution : type_of% @OMA.S_mo_504538.main := by
  intro X Z i _ _
  let D := thickenings i.ker
  let A := D.op ⋙ Scheme.Γ
  letI (n : ℕ) : IsAffine (D.obj n) := affine_thickenings i n
  refine ⟨A, ?_, ?_⟩
  · intro m n h
    let f := D.map (homOfLE h)
    letI : IsClosedImmersion f := pow_inclusion_closed i.ker h
    change Function.Surjective f.appTop ∧ IsNilpotent (RingHom.ker f.appTop.hom)
    refine ⟨(IsClosedImmersion.isAffine_surjective_of_isAffine f).2, n + 1, ?_⟩
    have hk : f.ker ^ (n + 1) = ⊥ :=
      pow_inclusion_kernel i.ker h (n + 1) (by
        exact Nat.le_mul_of_pos_left _ (by omega))
    rw [Ideal.zero_eq_bot]
    let U : (D.obj n).affineOpens := ⟨⊤, isAffineOpen_top (D.obj n)⟩
    have eq := congrArg (fun J : (D.obj n).IdealSheafData ↦ J.ideal U) hk
    change (f.ker.ideal U) ^ (n + 1) = ⊥ at eq
    rw [f.ker_apply] at eq
    exact eq
  · let e : D ≅ A.rightOp ⋙ Scheme.Spec :=
      NatIso.ofComponents (fun n ↦
        letI : IsAffine (D.obj n) := affine_thickenings i n
        (D.obj n).isoSpec) (fun f ↦
        Scheme.toSpecΓ_naturality (D.map f))
    exact ⟨colim.mapIso (Functor.isoWhiskerRight (Functor.isoWhiskerRight e yoneda)
      ((Functor.whiskeringLeft _ _ _).obj AffineScheme.forgetToScheme.op))⟩
