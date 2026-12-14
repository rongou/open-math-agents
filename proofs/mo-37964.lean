import OMAStatements.S_mo_37964

-- A non-quasi-separated scheme whose stalk functor has no right inverse.
-- Credit: @AgenticEdge-CA

/-
Glue two copies of Spec A, with A local, along the union of D(t) and the
D(y_i) for i > 0. The transition on D(t) is the identity. On D(y_i) it
is a shear of a square-zero ideal, taking z to z + y_i ε. In the ideal,
t^i y_i ε vanishes, but t^n y_i^p ε survives whenever n < i and p > 0.
The transition maps agree on all pairwise intersections.

At the closed point of the first chart, a functorial section would give
a quasi-coherent M and a global endomorphism φ. On that chart M has a
basis b and φ(b) = z b. This uses naturality for one endomorphism of
the regular module.

On the second chart choose v agreeing with t^k b on D(t). There is a
single n such that t^n φ(v) = t^n z v on the whole second chart. Now
choose i > n + k. On D(y_i) write y_i^m v = a b. The overlap with D(t)
determines the power series component of a. Comparing the two formulas
for φ on D(y_i) would kill t^(n + k) y_i^(m + 1) ε after multiplication by
some power of y_i. Its surviving coefficient gives the contradiction.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TopologicalSpace Opposite
noncomputable section
namespace LocalTwist
universe u

-- Here d 0 = t and d i = y_i for i > 0. The obstruction is stated
-- after clearing denominators on D(t y_i) and D(y_i) respectively.
structure Pattern (R : Type u) [CommRing R] where
  d : ℕ → R
  z : R
  s : ℕ → R ≃+* R
  base : s 0 = RingEquiv.refl R
  fix : ∀ i j, s i (d j) = d j
  nil : ∀ i a, (s i a - a)^2 = 0
  cross : ∀ i j, i ≠ j → ∀ a, ∃ p : ℕ, d j ^ p * (s i a - a) = 0
  obstruction : ∀ k n : ℕ, ∃ i : ℕ, ∀ (a : R) (l m p : ℕ),
    (d 0 * d i)^l * a = (d 0 * d i)^l * (d i^m * d 0^k) →
    d i^p * (d 0^n * (s i z - z) * a) ≠ 0

section Series
open MvPowerSeries Finsupp
abbrev B := MvPowerSeries ℕ (ULift.{u} ℚ)

-- On branch i retain precisely the monomials in t and y_i with t-degree below i.
def keep (i : ℕ) (m : ℕ →₀ ℕ) : Prop :=
  m 0 < i ∧ ∀ j, j ≠ 0 → j ≠ i → m j = 0

def cuts : Ideal B.{u} where
  carrier := { f | ∀ i m, keep i m → coeff m f = 0 }
  zero_mem' := by intro i m h; exact map_zero _
  add_mem' := by
    intro a b ha hb i m h
    rw [map_add, ha i m h, hb i m h, add_zero]
  smul_mem' := by
    intro a b hb i m h
    rw [smul_eq_mul, coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨r, s⟩ hrs
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hrs
    change r + s = m at hrs
    subst m
    change coeff r a * coeff s b = 0
    simp only [keep, Finsupp.add_apply] at h
    rw [hb i s ⟨by omega, fun j hj hi => by have := h.2 j hj hi; omega⟩, mul_zero]

abbrev C := B.{u} ⧸ cuts.{u}
def q : B.{u} →+* C.{u} := Ideal.Quotient.mk _

lemma cut_t (i : ℕ) (hi : i ≠ 0) :
    q.{u} ((X 0) ^ i * X i) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro j m hm
  rw [X_pow_eq, X, monomial_mul_monomial]
  apply coeff_monomial_ne
  rintro rfl
  simp only [keep, Finsupp.add_apply] at hm
  by_cases hij : i = j
  · subst j
    simp [hi] at hm
  · simpa using hm.2 i hi hij

lemma cut_pair (i j : ℕ) (hi : i ≠ 0) (hj : j ≠ 0) (hne : i ≠ j) :
    q.{u} (X j * X i) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro k m hm
  rw [X, X, monomial_mul_monomial]
  apply coeff_monomial_ne
  rintro rfl
  by_cases h : i = k
  · subst k
    simpa using hm.2 j hj hne.symm
  · simpa using hm.2 i hi h

lemma survives (i n p : ℕ) (h : n < i) :
    q.{u} ((X 0)^n * (X i)^p) ≠ 0 := by
  intro he
  have hh := Ideal.Quotient.eq_zero_iff_mem.mp he
  have hi : i ≠ 0 := by omega
  have hh' := hh i (single 0 n + single i p) (by
    refine ⟨by simpa [hi], ?_⟩
    intro j hj hji
    simp [Ne.symm hj, Ne.symm hji])
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, coeff_monomial_same, one_mul] at hh'
  exact one_ne_zero hh'

lemma cancel_X (i n : ℕ) {a b : B.{u}} (h : (X i)^n * a = (X i)^n * b) : a = b := by
  rw [X_pow_eq] at h
  apply MvPowerSeries.ext
  intro m
  have he := congrArg (coeff (single i n + m)) h
  simpa only [coeff_add_monomial_mul, one_mul] using he

end Series

section Twist
open TrivSqZeroExt MvPowerSeries

-- The two factors of the square-zero ideal have generators z and ε.
abbrev A := TrivSqZeroExt B.{u} (C.{u} × C.{u})

instance localA : IsLocalRing A.{u} where
  isUnit_or_isUnit_of_add_one {a b} h := by
    rw [isUnit_iff_isUnit_fst, isUnit_iff_isUnit_fst]
    exact IsLocalRing.isUnit_or_isUnit_of_add_one (congrArg TrivSqZeroExt.fst h)

def slide (v : B.{u}) : C.{u} × C.{u} →ₗ[B.{u}] C.{u} × C.{u} where
  toFun x := (x.1, x.2 + v • x.1)
  map_add' a b := by simp [smul_add]; abel
  map_smul' r a := by simp [smul_add, smul_comm v r]

def twist (v : B.{u}) : A.{u} ≃+* A.{u} where
  toFun := TrivSqZeroExt.map (slide v)
  invFun := TrivSqZeroExt.map (slide (-v))
  left_inv a := TrivSqZeroExt.ext (by simp) (by simp [slide])
  right_inv a := TrivSqZeroExt.ext (by simp) (by simp [slide])
  map_add' := map_add _
  map_mul' := map_mul _

def v (i : ℕ) : B.{u} := if i = 0 then 0 else X i

lemma diff (i : ℕ) (a : A.{u}) :
    twist (v i) a - a = inr (0, q (v i) * a.snd.1) := by
  apply TrivSqZeroExt.ext
  · simp [twist]
  · apply Prod.ext <;> simp [twist, slide]
    rfl

lemma mul_eps (a : A.{u}) (b : C.{u}) :
    a * (inr (0, b) : A.{u}) = inr (0, q a.fst * b) := by
  apply TrivSqZeroExt.ext
  · simp
  · simp
    rfl

lemma killed (i j : ℕ) (h : i ≠ j) :
    ∃ p : ℕ, q.{u} ((X j)^p * v i) = 0 := by
  by_cases hi : i = 0
  · exact ⟨1, by simp [v, hi]⟩
  by_cases hj : j = 0
  · subst j; exact ⟨i, by simpa [v, hi] using cut_t.{u} i hi⟩
  exact ⟨1, by simpa [v, hi] using cut_pair.{u} i j hi hj h⟩

def axes (i : ℕ) : A.{u} := inl (X i)
def marker : A.{u} := inr (1, 0)

lemma no_uniform_bound (k n : ℕ) :
    ∃ i : ℕ, ∀ (a : A.{u}) (l m p : ℕ),
    (axes 0 * axes i)^l * a = (axes 0 * axes i)^l * (axes i^m * axes 0^k) →
    axes i^p * (axes 0^n * (twist (v i) marker - marker) * a) ≠ 0 := by
  let i := n + k + 1
  have hi : i ≠ 0 := by omega
  refine ⟨i, fun a l m p ha => ?_⟩
  have he := congrArg TrivSqZeroExt.fst ha
  simp only [axes, fst_mul, fst_pow, fst_inl, mul_pow, mul_assoc] at he
  have hh := cancel_X i l (cancel_X 0 l he)
  rw [diff, mul_comm _ a, mul_eps, mul_eps, mul_eps]
  intro hz
  have h := congrArg (fun x : A.{u} => x.snd.2) hz
  simp only [axes, marker, fst_pow, fst_inl, snd_inr, snd_zero, Prod.snd_zero, v,
    if_neg hi, hh, mul_one, ← map_mul] at h
  apply survives.{u} i (n + k) (p + m + 1) (by omega)
  convert h using 2
  ring

def examplePattern : Pattern A.{u} where
  d := axes
  z := marker
  s i := twist (v i)
  base := by
    apply RingEquiv.ext
    intro a
    change twist (v 0) a = a
    rw [← sub_eq_zero, diff]
    simp [v]
    rfl
  fix i j := TrivSqZeroExt.map_inl _ _
  nil i a := by rw [diff, sq, inr_mul_inr]
  cross i j hij a := by
    obtain ⟨p, hp⟩ := killed.{u} i j hij
    refine ⟨p, ?_⟩
    rw [diff, mul_eps, fst_pow, axes, fst_inl, ← mul_assoc, ← map_mul, hp]
    simp
    rfl
  obstruction := no_uniform_bound

end Twist

def Claim : Prop := ∀ (X : Scheme.{u}) (x : X),
    ∃ F : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x) ⥤ X.Modules,
      (∀ N, (F.obj N).IsQuasicoherent) ∧
      ∃ e : ∀ N : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x),
          TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (F.obj N).1.presheaf x ≃ₗ[
            TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x] N,
        ∀ (N N' : ModuleCat.{u} (TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x))
          (f : N ⟶ N')
          (s : TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) (F.obj N).1.presheaf x),
          e N' ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
              ((Scheme.Modules.toPresheaf X).map (F.map f)) s) = f (e N s)

section Sections

variable {X : Scheme.{u}} {U V W : X.Opens}
-- Ring and module restrictions in the ambient scheme.
def rr (h : W ≤ U) : Γ(X, U) →+* Γ(X, W) :=
  (X.presheaf.map (homOfLE h).op).hom

def mr (M : X.Modules) (h : W ≤ U) : Γ(M, U) →+ Γ(M, W) :=
  (M.presheaf.map (homOfLE h).op).hom

lemma rr_rr (i : W ≤ V) (j : V ≤ U) (r : Γ(X, U)) :
    rr i (rr j r) = rr (i.trans j) r := by
  change (X.presheaf.map _ ≫ X.presheaf.map _) r = _
  rw [← Functor.map_comp]
  rfl

lemma mr_mr (M : X.Modules) (i : W ≤ V) (j : V ≤ U) (b : Γ(M, U)) :
    mr M i (mr M j b) = mr M (i.trans j) b := by
  change (M.presheaf.map _ ≫ M.presheaf.map _) b = _
  rw [← Functor.map_comp]
  rfl

lemma mr_smul (M : X.Modules) (h : W ≤ U) (r : Γ(X, U)) (b : Γ(M, U)) :
    mr M h (r • b) = rr h r • mr M h b :=
  M.map_smul (homOfLE h) r b

lemma mr_app {M : X.Modules} (φ : M ⟶ M) (h : W ≤ U) (b : Γ(M, U)) :
    mr M h (φ.app U b) = φ.app W (mr M h b) :=
  ConcreteCategory.congr_hom (φ.mapPresheaf.naturality (homOfLE h).op).symm b

variable {R : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f]

def patch : X.Opens := f ''ᵁ ⊤
def piece (r : R) : X.Opens := f ''ᵁ PrimeSpectrum.basicOpen r
lemma sub (r : R) : piece f r ≤ patch f := f.image_mono le_top
lemma sub_left (r s : R) : piece f (r * s) ≤ piece f r :=
  f.image_mono (PrimeSpectrum.basicOpen_mul_le_left r s)
lemma sub_right (r s : R) : piece f (r * s) ≤ piece f s :=
  f.image_mono (PrimeSpectrum.basicOpen_mul_le_right r s)

def coor : R →+* Γ(X, patch f) :=
  ((Scheme.ΓSpecIso R).inv ≫ (f.appIso ⊤).inv).hom

lemma coor_bij : Function.Bijective (coor f) :=
  ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso R).inv ≫ (f.appIso ⊤).inv)

lemma restricted_coor (r s : R) :
    rr (sub f r) (coor f s) =
      (f.appIso (PrimeSpectrum.basicOpen r)).inv
        ((Spec R).presheaf.map (PrimeSpectrum.basicOpen r).leTop.op ((Scheme.ΓSpecIso R).inv s)) :=
  ConcreteCategory.congr_hom (f.appIso_inv_naturality (PrimeSpectrum.basicOpen r).leTop.op).symm
    ((Scheme.ΓSpecIso R).inv s)

variable (M : X.Modules) [M.IsQuasicoherent]
-- Quasi-coherence on an affine chart gives both parts of localization.
lemma lift_section (r : R) (b : Γ(M, piece f r)) :
    ∃ (n : ℕ) (a : Γ(M, patch f)), mr M (sub f r) a =
      rr (sub f r) (coor f (r^n)) • b := by
  let L := M.restrict f
  let g := ((modulesSpecToSheaf.obj L).obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom
  have : IsLocalizedModule.Away r g :=
    (isIso_fromTildeΓ_iff_isLocalizing L).mp (by unfold L; infer_instance) r
  obtain ⟨n, a, ha⟩ := IsLocalizedModule.Away.surj g r b
  refine ⟨n, a, ?_⟩
  rw [restricted_coor]
  exact ha.symm

lemma eq_section (r : R) (a b : Γ(M, patch f)) (h : mr M (sub f r) a = mr M (sub f r) b) :
    ∃ n : ℕ, coor f (r^n) • a = coor f (r^n) • b := by
  let L := M.restrict f
  let g := ((modulesSpecToSheaf.obj L).obj.map (PrimeSpectrum.basicOpen r).leTop.op).hom
  have : IsLocalizedModule.Away r g :=
    (isIso_fromTildeΓ_iff_isLocalizing L).mp (by unfold L; infer_instance) r
  obtain ⟨n, hn⟩ := IsLocalizedModule.Away.exists_of_eq (f := g) r (x := a) (y := b) h
  refine ⟨n, ?_⟩
  let a' : Γ(L, ⊤) := a
  let b' : Γ(L, ⊤) := b
  change (r^n) • a' = (r^n) • b' at hn
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_Spec_def] at hn
  simp only [Opens.leTop, homOfLE_refl, op_id] at hn
  exact hn

end Sections

section Stalk

lemma small_germ {T : TopCat.{u}} {D : Type (u + 1)} [Category.{u} D] [HasColimits.{u} D]
    {FC : D → D → Type u} {CC : D → Type u}
    [∀ A B, FunLike (FC A B) (CC A) (CC B)] [ConcreteCategory.{u} D FC]
    [PreservesFilteredColimits (forget D)]
    (F : T.Presheaf D) (x : T) (U : Opens T) (hx : x ∈ U)
    (least : ∀ W : Opens T, x ∈ W → U ≤ W) :
    Function.Bijective (F.germ U x hx) := by
  constructor
  · intro a b h
    obtain ⟨W, hw, i, j, e⟩ := F.germ_eq x hx hx a b h
    have : W = U := le_antisymm i.le (least _ hw)
    subst W
    rw [Subsingleton.elim i (𝟙 U), Subsingleton.elim j (𝟙 U), op_id, F.map_id] at e
    simpa only [ConcreteCategory.id_apply] using e
  · intro t
    obtain ⟨W, hw, a, ha⟩ := F.exists_germ_eq t
    exact ⟨F.map (homOfLE (least _ hw)).op a, (F.germ_res_apply _ x hx a).trans ha⟩

variable {X : Scheme.{u}} {R : CommRingCat.{u}} (f : Spec R ⟶ X) [IsOpenImmersion f]

lemma least_patch [IsLocalRing R] :
    ∃ x : X, x ∈ patch f ∧ ∀ W : X.Opens, x ∈ W → patch f ≤ W := by
  let p : Spec R := IsLocalRing.closedPoint R
  refine ⟨f p, ⟨p, trivial, rfl⟩, ?_⟩
  intro W hw
  have h : f ⁻¹ᵁ W = ⊤ := (IsLocalRing.closedPoint_mem_iff (R := R) _).mp hw
  rintro _ ⟨q, _, rfl⟩
  show q ∈ f ⁻¹ᵁ W
  rw [h]; trivial

-- Transport right multiplication by z using the proposed natural isomorphism.
lemma get_action [IsLocalRing R] (h : Claim.{u}) (z : R) :
    ∃ (M : X.Modules) (_ : M.IsQuasicoherent) (b : Γ(M, patch f)) (φ : M ⟶ M),
      Function.Bijective (fun a : R => coor f a • b) ∧
      φ.app (patch f) b = coor f z • b := by
  obtain ⟨x, hx, hle⟩ := least_patch f
  obtain ⟨F, hF, e, he⟩ := h X x
  let S := TopCat.Presheaf.stalk (C := RingCat.{u}) X.ringCatSheaf.obj x
  let N := ModuleCat.of S S
  let M := F.obj N
  let U := patch f
  let g : Γ(M, U) → S := fun c => e N (M.presheaf.germ U x hx c)
  let j : R → S := fun a => TopCat.Presheaf.germ X.ringCatSheaf.obj U x hx (coor f a)
  have hg : Function.Bijective g := (e N).bijective.comp (small_germ M.presheaf x U hx hle)
  have hj : Function.Bijective j :=
    (small_germ X.ringCatSheaf.obj x U hx hle).comp (coor_bij f)
  obtain ⟨b, hb⟩ := hg.surjective 1
  have act (a : R) : g (coor f a • b) = j a := by
    have h1 := PresheafOfModules.germ_ringCat_smul (X := X) M.val x U hx (coor f a) b
    refine (congrArg (e N) h1).trans ?_
    refine ((e N).map_smul (j a) _).trans ?_
    change j a * g b = _
    rw [hb, mul_one]
  let d : N ⟶ N := ModuleCat.ofHom (LinearMap.mulRight S (j z))
  refine ⟨M, hF N, b, F.map d, ⟨?_, ?_⟩, hg.injective ?_⟩
  · intro a a' eq
    exact hj.injective ((act a).symm.trans ((congrArg g eq).trans (act a')))
  · intro c
    obtain ⟨a, ha⟩ := hj.surjective (g c)
    exact ⟨a, hg.injective ((act a).trans ha)⟩
  · rw [act]
    have E := he N N d (M.presheaf.germ U x hx b)
    have En := TopCat.Presheaf.stalkFunctor_map_germ_apply
      (F := M.presheaf) (G := M.presheaf) U x hx (F.map d).mapPresheaf b
    refine (congrArg (e N) En.symm).trans (E.trans ?_)
    change g b * j z = _
    rw [hb, one_mul]

end Stalk

section Gluing

variable {R : CommRingCat.{u}}

def rot (e : R ≃+* R) : R ⟶ R := CommRingCat.ofHom e.toRingHom
instance rot_iso (e : R ≃+* R) : IsIso (rot e) :=
  e.toCommRingCatIso.isIso_hom

def move (e : R ≃+* R) : Spec R ⟶ Spec R := Spec.map (rot e)
instance move_iso (e : R ≃+* R) : IsIso (move e) := by
  unfold move
  infer_instance

variable (D : Pattern R)
def zone (i : ℕ) : (Spec R).Opens := PrimeSpectrum.basicOpen (D.d i)

lemma move_point (i : ℕ) (x : Spec R) : move (D.s i) x = x := by
  change PrimeSpectrum.comap (rot (D.s i)).hom x = x
  apply PrimeSpectrum.ext
  ext a
  change D.s i a ∈ x.asIdeal ↔ a ∈ x.asIdeal
  have H := x.isPrime.mem_of_pow_mem 2 (show (D.s i a - a)^2 ∈ x.asIdeal by
    rw [D.nil]; exact x.asIdeal.zero_mem)
  exact ⟨fun h => by simpa using x.asIdeal.sub_mem h H,
    fun h => by simpa using x.asIdeal.add_mem H h⟩

lemma move_off (i j : ℕ) (h : i ≠ j) :
    (zone D j).ι ≫ move (D.s i) = (zone D j).ι := by
  apply ext_of_isAffine
  rw [Scheme.Hom.comp_appTop, ← cancel_epi (Scheme.ΓSpecIso R).inv, ← Category.assoc,
    move, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc]
  let g := (Scheme.ΓSpecIso R).inv ≫ (zone D j).ι.appTop
  have hu : IsUnit (g.hom (D.d j)) := by
    unfold g
    rw [Scheme.Opens.ι_appTop]
    change IsUnit (((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map
      (((zone D j).ι ''ᵁ ⊤).leTop.op)).hom (D.d j))
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι, zone,
      ← basicOpen_eq_of_affine]
    exact (Spec R).toRingedSpace.isUnit_res_basicOpen ((Scheme.ΓSpecIso R).inv (D.d j))
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro a
  change g.hom (D.s i a) = g.hom a
  obtain ⟨p, hp⟩ := D.cross i j h a
  have eq := congrArg g.hom hp
  rw [map_mul, map_pow, map_sub, map_zero] at eq
  exact sub_eq_zero.mp ((hu.pow p).mul_right_eq_zero.mp eq)

-- The twists fix all points and restrict to the identity on the other opens.
lemma glue_maps :
    ∃ (Y : Scheme.{u}) (a b : Y ⟶ Spec R), IsOpenImmersion a ∧ IsOpenImmersion b ∧
      ∀ i, ∃ u : (zone D i).toScheme ⟶ Y,
        u ≫ a = (zone D i).ι ∧ u ≫ b = (zone D i).ι ≫ move (D.s i) := by
  let W := ⨆ i, zone D i
  let E := Scheme.Opens.iSupOpenCover (zone D)
  let t (i : ℕ) := (zone D i).ι ≫ move (D.s i)
  have e (i : ℕ) : E.f i ≫ W.ι = (zone D i).ι :=
    Scheme.homOfLE_ι _ (le_iSup (zone D) i)
  have comp (i j : ℕ) :
      pullback.fst (E.f i) (E.f j) ≫ (zone D i).ι =
      pullback.snd (E.f i) (E.f j) ≫ (zone D j).ι := by
    rw [← e, ← e, pullback.condition_assoc]
  have agree (i j : ℕ) :
      pullback.fst (E.f i) (E.f j) ≫ t i = pullback.snd (E.f i) (E.f j) ≫ t j := by
    by_cases h : i = j
    · subst j
      dsimp only [t]
      erw [← Category.assoc, comp, Category.assoc]
    dsimp only [t]
    erw [← Category.assoc, comp, Category.assoc, move_off D i j h,
      ← Category.assoc, ← comp, Category.assoc, move_off D j i (Ne.symm h), comp]
  let b := E.glueMorphisms t agree
  have eb (i : ℕ) : E.f i ≫ b = t i := E.ι_glueMorphisms t agree i
  have point (x : W.toScheme) : b x = W.ι x := by
    obtain ⟨i, u, rfl⟩ := E.exists_eq x
    exact (congrArg (fun w : (zone D i).toScheme ⟶ Spec R => w u) (eb i)).trans
      ((move_point D i ((zone D i).ι u)).trans
        (congrArg (fun w : (zone D i).toScheme ⟶ Spec R => w u) (e i)).symm)
  refine ⟨W.toScheme, W.ι, b, inferInstance, ?_, fun i => ⟨E.f i, e i, eb i⟩⟩
  apply IsOpenImmersion.of_openCover_source b E
  · intro x y h
    apply W.ι.isOpenEmbedding.injective
    rwa [point, point] at h
  · have ht (i : ℕ) : IsOpenImmersion (t i) := by unfold t; infer_instance
    intro i
    exact (eb i).symm ▸ ht i

end Gluing

lemma join_two {Y Z : Scheme.{u}} (a b : Y ⟶ Z) [IsOpenImmersion a] [IsOpenImmersion b] :
    ∃ (X : Scheme.{u}) (f g : Z ⟶ X), IsOpenImmersion f ∧ IsOpenImmersion g ∧
      a ≫ f = b ≫ g := by
  have hi : ∀ {i j : WalkingSpan} (r : i ⟶ j), IsOpenImmersion ((span a b).map r) := by
    rintro i j (_ | k)
    · rw [WidePushoutShape.hom_id, (span a b).map_id]; infer_instance
    · cases k
      · exact ‹IsOpenImmersion a›
      · exact ‹IsOpenImmersion b›
  have hm : ∀ k, Mono ((span a b ⋙ Scheme.forget).map (.init k)) := by
    intro k
    apply (CategoryTheory.mono_iff_injective _).mpr
    exact ((span a b).map (.init k)).isOpenEmbedding.injective
  have hd : (span a b ⋙ Scheme.forget).IsLocallyDirected := by infer_instance
  refine ⟨colimit (span a b), colimit.ι (span a b) WalkingSpan.left,
    colimit.ι (span a b) WalkingSpan.right, ?_, ?_, ?_⟩
  · exact (Scheme.IsLocallyDirected.openCover (span a b)).map_prop WalkingSpan.left
  · exact (Scheme.IsLocallyDirected.openCover (span a b)).map_prop WalkingSpan.right
  exact (colimit.w (span a b) WalkingSpan.Hom.fst).trans
    (colimit.w (span a b) WalkingSpan.Hom.snd).symm

lemma charts {R : CommRingCat.{u}} (D : Pattern R) :
    ∃ (X : Scheme.{u}) (f g : Spec R ⟶ X), IsOpenImmersion f ∧ IsOpenImmersion g ∧
      ∀ i, (zone D i).ι ≫ f = (zone D i).ι ≫ move (D.s i) ≫ g := by
  obtain ⟨Y, a, b, ha, hb, h⟩ := glue_maps D
  obtain ⟨X, f, g, hf, hg, e⟩ := join_two a b
  refine ⟨X, f, g, hf, hg, fun i => ?_⟩
  obtain ⟨u, hu, hv⟩ := h i
  rw [← hu, Category.assoc, e, ← Category.assoc, hv, Category.assoc, hu]

section Transition

variable {R : CommRingCat.{u}} {X Y : Scheme.{u}}
variable (f g : Spec R ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]

lemma pull_coor (k : Y ⟶ Spec R) (w : Y ⟶ X) (e : w = k ≫ f)
    (hw : (⊤ : Y.Opens) ≤ w ⁻¹ᵁ patch f) (a : R) :
    w.appLE (patch f) ⊤ hw (coor f a) = k.appTop ((Scheme.ΓSpecIso R).inv a) := by
  subst w
  have h1 : (⊤ : (Spec R).Opens) ≤ f ⁻¹ᵁ patch f := (f.preimage_image_eq ⊤).ge
  have h2 : (⊤ : Y.Opens) ≤ k ⁻¹ᵁ ⊤ := le_rfl
  unfold patch at hw h1
  change (((Scheme.ΓSpecIso R).inv ≫ (f.appIso ⊤).inv) ≫
    (k ≫ f).appLE (f ''ᵁ ⊤) ⊤ hw) a = ((Scheme.ΓSpecIso R).inv ≫ k.appTop) a
  rw [← Scheme.Hom.appLE_comp_appLE k f _ _ _ h1 h2, Category.assoc,
    Scheme.Hom.appIso_inv_appLE_assoc]
  have eid : (Spec R).presheaf.map (homOfLE (le_refl (⊤ : (Spec R).Opens))).op = 𝟙 _ := by
    exact (Spec R).presheaf.map_id _
  rw [eid, Category.id_comp]
  erw [k.appLE_eq_app]

lemma res_test {U V W : X.Opens} (w : Y ⟶ X) [IsOpenImmersion w] (ew : w ''ᵁ ⊤ = W)
    (p : W ≤ U) (q : W ≤ V) (a : Γ(X, U)) (b : Γ(X, V))
    (h : ∀ (hu : ⊤ ≤ w ⁻¹ᵁ U) (hv : ⊤ ≤ w ⁻¹ᵁ V),
      w.appLE U ⊤ hu a = w.appLE V ⊤ hv b) :
    rr p a = rr q b := by
  subst W
  apply (ConcreteCategory.bijective_of_isIso (w.appIso ⊤).hom).injective
  change (X.presheaf.map (homOfLE p).op ≫ (w.appIso ⊤).hom) a =
    (X.presheaf.map (homOfLE q).op ≫ (w.appIso ⊤).hom) b
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE, Scheme.Hom.map_appLE]
  apply h

variable (D : Pattern R)
def MatchCharts : Prop :=
  ∀ i, (zone D i).ι ≫ f = (zone D i).ι ≫ move (D.s i) ≫ g

lemma same_piece (H : MatchCharts f g D) (i : ℕ) :
    piece f (D.d i) = piece g (D.d i) := by
  have e (p : Spec R) (hp : p ∈ zone D i) : f p = g p := by
    have h := congrArg (fun w : (zone D i).toScheme ⟶ X => w ⟨p, hp⟩) (H i)
    change f p = g (move (D.s i) p) at h
    rwa [move_point] at h
  apply Opens.ext
  apply Set.ext
  intro x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp,(e p hp).symm⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, hp, e p hp⟩

lemma right_le (H : MatchCharts f g D) (i : ℕ) : piece f (D.d i) ≤ patch g :=
  (same_piece f g D H i).le.trans (sub g _)

lemma change_coor (H : MatchCharts f g D) (i : ℕ) (a : R) :
    rr (right_le f g D H i) (coor g a) =
      rr (sub f (D.d i)) (coor f (D.s i a)) := by
  let k := (zone D i).ι
  have hw : (k ≫ f) ''ᵁ ⊤ = piece f (D.d i) := by
    rw [Scheme.Hom.comp_image, Scheme.Opens.ι_image_top]
    rfl
  apply res_test (k ≫ f) hw
  intro hu hv
  have e : k ≫ f = (k ≫ move (D.s i)) ≫ g := by rw [Category.assoc]; exact H i
  rw [pull_coor g _ _ e hu, pull_coor f k _ rfl hv, Scheme.Hom.comp_appTop]
  have E := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (rot (D.s i))) a
  exact congrArg (fun b => k.appTop b) E.symm

end Transition

section Transfer
variable {R : CommRingCat.{u}} {X : Scheme.{u}}
variable (f g : Spec R ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
variable (M : X.Modules) [M.IsQuasicoherent]

lemma lift_on (r : R) {W : X.Opens} (e : W = piece f r) (h : W ≤ patch f) (b : Γ(M, W)) :
    ∃ (n : ℕ) (a : Γ(M, patch f)), mr M h a = rr h (coor f (r^n)) • b := by
  subst W
  exact lift_section f M r b

lemma eq_on (r : R) {W : X.Opens} (e : W = piece f r) (h : W ≤ patch f)
    (a b : Γ(M, patch f)) (hab : mr M h a = mr M h b) :
    ∃ n : ℕ, coor f (r^n) • a = coor f (r^n) • b := by
  subst W
  exact eq_section f M r a b hab

lemma clear_coor (b : Γ(M, patch f)) (hb : Function.Injective (fun a : R => coor f a • b))
    (r s t : R) (h : mr M (sub f r) (coor f s • b) = mr M (sub f r) (coor f t • b)) :
    ∃ n : ℕ, r^n * s = r^n * t := by
  obtain ⟨n, hn⟩ := eq_section f M r _ _ h
  refine ⟨n, hb ?_⟩
  dsimp only
  rw [map_mul, map_mul, mul_smul, mul_smul]
  exact hn

variable (D : Pattern R) (H : MatchCharts f g D)
include H

lemma start_section (b : Γ(M, patch f)) :
    ∃ (k : ℕ) (v : Γ(M, patch g)),
      mr M (right_le f g D H 0) v =
      mr M (sub f (D.d 0)) (coor f ((D.d 0)^k) • b) := by
  obtain ⟨k, v, hv⟩ := lift_on g M _ (same_piece f g D H 0) (right_le f g D H 0)
    (mr M (sub f (D.d 0)) b)
  refine ⟨k, v,?_⟩
  rw [hv, change_coor f g D H, D.base, RingEquiv.refl_apply, mr_smul]

-- Choose this exponent before selecting the branch on which to test it.
lemma uniform_power (b : Γ(M, patch f)) (φ : M ⟶ M)
    (hφ : φ.app (patch f) b = coor f D.z • b)
    (k : ℕ) (v : Γ(M, patch g))
    (hv : mr M (right_le f g D H 0) v =
      mr M (sub f (D.d 0)) (coor f ((D.d 0)^k) • b)) :
    ∃ n : ℕ, coor g ((D.d 0)^n) • φ.app (patch g) v =
      coor g ((D.d 0)^n) • (coor g D.z • v) := by
  apply eq_on g M _ (same_piece f g D H 0) (right_le f g D H 0)
  rw [mr_app, mr_smul, change_coor f g D H, D.base, RingEquiv.refl_apply, hv, mr_smul,
    Scheme.Modules.Hom.app_smul, ← mr_app, hφ, mr_smul, smul_comm]

lemma branch_section (b : Γ(M, patch f)) (hb : Function.Surjective (fun a : R => coor f a • b))
    (v : Γ(M, patch g)) (i : ℕ) :
    ∃ (m : ℕ) (a : R),
      mr M (sub f (D.d i)) (coor f a • b) =
      rr (sub f (D.d i)) (coor f ((D.d i)^m)) • mr M (right_le f g D H i) v := by
  obtain ⟨m, u, hu⟩ := lift_section f M (D.d i) (mr M (right_le f g D H i) v)
  obtain ⟨a, rfl⟩ := hb u
  exact ⟨m, a, hu⟩

end Transfer

section Bounds
variable {R : CommRingCat.{u}} {X : Scheme.{u}}
variable (f g : Spec R ⟶ X) [IsOpenImmersion f] [IsOpenImmersion g]
variable (M : X.Modules) [M.IsQuasicoherent]
variable (D : Pattern R) (H : MatchCharts f g D) (b : Γ(M, patch f))
    (hb : Function.Injective (fun a : R => coor f a • b))
    (v : Γ(M, patch g)) (i m : ℕ) (a : R)
    (ha : mr M (sub f (D.d i)) (coor f a • b) =
      rr (sub f (D.d i)) (coor f ((D.d i)^m)) • mr M (right_le f g D H i) v)
include H hb ha

-- Restrict the two descriptions of v to D(t y_i).
lemma matching (k : ℕ)
    (hv : mr M (right_le f g D H 0) v =
      mr M (sub f (D.d 0)) (coor f ((D.d 0)^k) • b)) :
    ∃ l : ℕ, (D.d 0 * D.d i)^l * a = (D.d 0 * D.d i)^l * (D.d i^m * D.d 0^k) := by
  apply clear_coor f M b hb
  let p := sub_left f (D.d 0) (D.d i)
  let q := sub_right f (D.d 0) (D.d i)
  have hv' := congrArg (mr M p) hv
  rw [mr_mr, mr_mr] at hv'
  have ha' := congrArg (mr M q) ha
  rw [mr_mr, mr_smul M q, rr_rr, mr_mr, hv'] at ha'
  exact ha'.trans (by rw [← mr_smul, map_mul, mul_smul])

-- Evaluate φ on y_i^m v = a b, using a different chart on each side.
lemma conflict (φ : M ⟶ M) (hφ : φ.app (patch f) b = coor f D.z • b) (n : ℕ)
    (hn : coor g ((D.d 0)^n) • φ.app (patch g) v =
      coor g ((D.d 0)^n) • (coor g D.z • v)) :
    ∃ p : ℕ, D.d i^p * (D.d 0^n * (D.s i D.z - D.z) * a) = 0 := by
  let u := sub f (D.d i)
  let w := right_le f g D H i
  have eq := congrArg (mr M w) hn
  rw [mr_smul, mr_smul, mr_smul, mr_app, change_coor f g D H i, change_coor f g D H i,
    map_pow, D.fix] at eq
  have left : φ.app (piece f (D.d i)) (mr M u (coor f a • b)) =
      rr u (coor f D.z) • mr M u (coor f a • b) := by
    rw [← mr_app, Scheme.Modules.Hom.app_smul, hφ, smul_comm, mr_smul]
  have dif : rr u (coor f ((D.d 0)^n)) •
      (rr u (coor f (D.s i D.z)) • mr M u (coor f a • b)) =
      rr u (coor f ((D.d 0)^n)) •
      (rr u (coor f D.z) • mr M u (coor f a • b)) := by
    rw [← left, ha, Scheme.Modules.Hom.app_smul]
    rw [smul_comm (rr u (coor f (D.s i D.z))),
      smul_comm (rr u (coor f ((D.d 0)^n))) (rr u (coor f ((D.d i)^m))),
      smul_comm (rr u (coor f ((D.d 0)^n))) (rr u (coor f ((D.d i)^m)))]
    exact congrArg (fun c => rr u (coor f ((D.d i)^m)) • c) eq.symm
  have hz : mr M u (coor f (D.d 0^n * (D.s i D.z - D.z) * a) • b) =
      mr M u (coor f 0 • b) := by
    rw [map_mul, mul_smul, mr_smul, map_mul, map_sub, map_mul, map_sub, mul_smul, sub_smul,
      smul_sub, dif, sub_self, map_zero, zero_smul, map_zero]
  obtain ⟨p, hp⟩ := clear_coor f M b hb (D.d i) _ _ hz
  exact ⟨p, by simpa only [mul_zero] using hp⟩

end Bounds

theorem impossible (h : Claim.{u}) {R : Type u} [CommRing R] [IsLocalRing R]
    (D : Pattern R) : False := by
  obtain ⟨X, f, g, hf, hg, H⟩ := charts (R := CommRingCat.of R) D
  obtain ⟨M, hM, b, φ, hb, hφ⟩ := get_action f h D.z
  obtain ⟨k, v, hv⟩ := start_section f g M D H b
  obtain ⟨n, hn⟩ := uniform_power f g M D H b φ hφ k v hv
  obtain ⟨i, hi⟩ := D.obstruction k n
  obtain ⟨m, a, ha⟩ := branch_section f g M D H b hb.surjective v i
  obtain ⟨l, hl⟩ := matching f g M D H b hb.injective v i m a ha k hv
  obtain ⟨p, hp⟩ := conflict f g M D H b hb.injective v i m a ha φ hφ n hn
  exact hi a l m p hl hp

end LocalTwist
end

open LocalTwist in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_37964.main) := by
  intro h
  exact impossible h examplePattern
