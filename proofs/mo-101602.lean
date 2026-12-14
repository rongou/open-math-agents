import OMAStatements.S_mo_101602
open OMA.S_mo_101602
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u

namespace DiagonalExample

open AlgebraicGeometry.Scheme

set_option maxHeartbeats 600000 in
lemma obstruction {A X D E : Scheme.{u}} {T : ℕ → Scheme.{u}} [IsAffine A]
    (a b : A ⟶ X) [IsOpenImmersion b] (s : A ⟶ A)
    (d : D ⟶ A) (v : E ⟶ D) (hv : Function.Surjective v)
    (c : ∀ n, T n ⟶ A)
    (hfinite : ∀ n, c n ≫ a = c n ≫ s ≫ b)
    (hlocal : d ≫ a = d ≫ b)
    (hfix : v ≫ d ≫ s = v ≫ d)
    (hne : d ≫ s ≠ d)
    (hinj : ∀ x y : Γ(A, ⊤), (∀ n, (c n).appTop x = (c n).appTop y) → x = y) :
    ¬ IsStrongImmersion (pullback.diagonal (terminal.from X)) := by
  rintro ⟨Z, i, j, hi, hj, hΔ⟩
  let f := terminal.from X
  change pullback.diagonal f = i ≫ j at hΔ
  let P := pullback f f
  let g : A ⟶ P := pullback.lift a (s ≫ b) (Subsingleton.elim _ _)
  have hg₁ : g ≫ pullback.fst f f = a := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd f f = s ≫ b := pullback.lift_snd _ _ _
  have hc (n : ℕ) : c n ≫ g = (c n ≫ a ≫ i) ≫ j := by
    simp only [Category.assoc, ← hΔ]
    apply pullback.hom_ext
    · simp [Category.assoc, hg₁]
    · simpa only [Category.assoc, hg₂, pullback.diagonal_snd, Category.comp_id] using hfinite n |>.symm
  let p : pullback g j ⟶ A := pullback.fst g j
  let cn (n : ℕ) : T n ⟶ pullback g j :=
    pullback.lift (c n) (c n ≫ a ≫ i) (hc n)
  have hcn (n : ℕ) : cn n ≫ p = c n := pullback.lift_fst _ _ _
  let _ : IsClosedImmersion p := inferInstanceAs (IsClosedImmersion (pullback.fst g j))
  have : IsIso p := IsClosedImmersion.isIso_of_injective_of_isAffine (f := p) (by
    intro x y he
    apply hinj x y
    intro n
    rw [← hcn n, Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, he])
  let q : A ⟶ Z := inv p ≫ pullback.snd g j
  have hq : q ≫ j = g := by
    change inv p ≫ pullback.snd g j ≫ j = g
    rw [← pullback.condition]
    change inv p ≫ p ≫ g = g
    simp
  have hvd : v ≫ d ≫ g = (v ≫ d ≫ a) ≫ pullback.diagonal f := by
    have hs := congrArg (fun u : E ⟶ A => u ≫ b) hfix
    have ht := congrArg (fun u : D ⟶ X => v ≫ u) hlocal
    apply pullback.hom_ext
    · simp [Category.assoc, hg₁]
    · simpa only [Category.assoc, hg₂, pullback.diagonal_snd, Category.comp_id] using
        (by simpa only [Category.assoc] using hs.trans ht.symm :
          v ≫ d ≫ s ≫ b = v ≫ d ≫ a)
  have hr : Set.range ⇑(d ≫ q) ⊆ Set.range ⇑i := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hv x
    refine ⟨(v ≫ d ≫ a) y, j.isClosedEmbedding.injective ?_⟩
    have H := congrArg (fun k : E ⟶ P => k y) hvd
    rw [hΔ] at H
    simpa only [Scheme.Hom.comp_apply] using (show
        ((v ≫ d ≫ a) ≫ (i ≫ j)) y = (v ≫ d ≫ (q ≫ j)) y by rw [hq]; exact H.symm)
  let m := IsOpenImmersion.lift i (d ≫ q) hr
  have hm : m ≫ pullback.diagonal f = d ≫ g := by
    rw [hΔ, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hq]
  have hma : m = d ≫ a := by
    simpa only [Category.assoc, pullback.diagonal_fst, Category.comp_id, hg₁] using
      congrArg (fun k : D ⟶ P => k ≫ pullback.fst f f) hm
  have hmb : m = d ≫ s ≫ b := by
    simpa only [Category.assoc, pullback.diagonal_snd, Category.comp_id, hg₂] using
      congrArg (fun k : D ⟶ P => k ≫ pullback.snd f f) hm
  apply hne
  apply (cancel_mono b).mp
  rw [Category.assoc, ← hmb, hma, hlocal]

end DiagonalExample
namespace DiagonalExample

open AlgebraicGeometry.Scheme

abbrev Base (n : ℕ) := ULift.{u} (ZMod (2 ^ (n + 1)))
abbrev Piece (n : ℕ) := TrivSqZeroExt (Base.{u} n) (Base.{u} n)
abbrev R := ∀ n : ℕ, Piece.{u} n

def parameter : R.{u} := fun _ => TrivSqZeroExt.inl 2
def epsilon : R.{u} := fun _ => TrivSqZeroExt.inr 1
def L := Localization.Away parameter.{u}

noncomputable instance : CommRing L.{u} :=
  inferInstanceAs (CommRing (Localization.Away parameter.{u}))

noncomputable instance : Algebra R.{u} L.{u} :=
  inferInstanceAs (Algebra R.{u} (Localization.Away parameter.{u}))

instance : IsLocalization.Away parameter.{u} L.{u} :=
  inferInstanceAs (IsLocalization.Away parameter.{u} (Localization.Away parameter.{u}))

noncomputable def sigmaRing : R.{u} →+* R.{u} :=
  RingHom.pi fun n =>
    (TrivSqZeroExt.map (-(LinearMap.id : Base.{u} n →ₗ[Base.{u} n] Base.{u} n))).toRingHom.comp
      (Pi.evalRingHom Piece.{u} n)

@[simp] lemma sigma_fst (r : R.{u}) (n : ℕ) : (sigmaRing r n).fst = (r n).fst :=
  TrivSqZeroExt.fst_map _ _

@[simp] lemma sigma_snd (r : R.{u}) (n : ℕ) : (sigmaRing r n).snd = -(r n).snd := by
  change (TrivSqZeroExt.map (-(LinearMap.id : Base.{u} n →ₗ[Base.{u} n] Base.{u} n)) (r n)).snd = _
  simp

lemma sigma_involutive : Function.Involutive sigmaRing.{u} := by
  intro r
  funext n
  exact TrivSqZeroExt.ext (by simp) (by simp)

noncomputable def sigmaEquiv : R.{u} ≃+* R.{u} :=
  { sigmaRing with
    invFun := sigmaRing
    left_inv := sigma_involutive
    right_inv := sigma_involutive }

lemma sigma_difference (r : R.{u}) : (sigmaRing r - r) ^ 2 = 0 := by
  funext n
  change ((sigmaRing r n - r n) ^ 2 : Piece.{u} n) = 0
  have hh : (sigmaRing r n - r n).fst = 0 := by simp
  apply TrivSqZeroExt.ext <;> simp [pow_two, hh]

lemma parameter_pow_coord (n : ℕ) : parameter.{u} n ^ (n + 1) = 0 := by
  have h : (2 : Base.{u} n) ^ (n + 1) = 0 := by
    apply ULift.down_injective
    change (2 : ZMod (2 ^ (n + 1))) ^ (n + 1) = 0
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using ZMod.natCast_self (2 ^ (n + 1))
  change (TrivSqZeroExt.inl (2 : Base.{u} n) : Piece.{u} n) ^ (n + 1) = 0
  rw [TrivSqZeroExt.inl_pow, h, TrivSqZeroExt.inl_zero]

lemma sigma_eps_survives :
    algebraMap R.{u} L.{u} (sigmaRing epsilon) ≠ algebraMap R.{u} L.{u} epsilon := by
  intro h
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers parameter.{u}) L.{u}).mp h
  have H := congrArg (fun r : R.{u} => (r (k + 1)).snd) hk
  change ((parameter.{u} (k + 1)) ^ k * sigmaRing epsilon (k + 1)).snd =
    ((parameter.{u} (k + 1)) ^ k * epsilon (k + 1)).snd at H
  have hf (n : ℕ) : (epsilon.{u} n).fst = 0 := rfl
  have hs (n : ℕ) : (epsilon.{u} n).snd = 1 := rfl
  have ht (n : ℕ) : (parameter.{u} n).fst = 2 := rfl
  simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_pow, hf, hs, ht, sigma_fst, sigma_snd,
    MulOpposite.op_zero, zero_smul, add_zero, smul_eq_mul, mul_one, mul_neg] at H
  have H' : (2 : Base.{u} (k + 1)) ^ (k + 1) = 0 := by
    rw [pow_succ, mul_two, ← neg_eq_iff_add_eq_zero.mp H]
  have Hd : 2 ^ (k + 1 + 1) ∣ 2 ^ (k + 1) :=
    (ZMod.natCast_eq_zero_iff _ _).mp (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using (congrArg ULift.down H' : (2 : ZMod (2 ^ (k + 1 + 1))) ^ (k + 1) = 0))
  have Hpos : 0 < (2 : ℕ) ^ (k + 1) := by positivity
  have Hle := Nat.le_of_dvd Hpos Hd
  rw [pow_succ] at Hle
  omega

end DiagonalExample
namespace DiagonalExample

open AlgebraicGeometry.Scheme

noncomputable abbrev A := AlgebraicGeometry.Spec (CommRingCat.of R.{u})
noncomputable abbrev D := AlgebraicGeometry.Spec (CommRingCat.of L.{u})
noncomputable abbrev E := AlgebraicGeometry.Spec (CommRingCat.of (L.{u} ⧸ nilradical L.{u}))
noncomputable abbrev T (n : ℕ) := AlgebraicGeometry.Spec (CommRingCat.of (Piece.{u} n))

noncomputable def charts (n : ℕ) : T.{u} n ⟶ A.{u} :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom Piece.{u} n))

noncomputable def d : D.{u} ⟶ A.{u} := Spec.map (CommRingCat.ofHom (algebraMap R.{u} L.{u}))
noncomputable def v : E.{u} ⟶ D.{u} := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (nilradical L.{u})))
noncomputable def s : A.{u} ⟶ A.{u} := Spec.map (CommRingCat.ofHom sigmaRing)

instance (n : ℕ) : IsOpenImmersion (charts.{u} n) := by
  unfold charts
  infer_instance

instance : IsOpenImmersion d.{u} := by
  exact IsOpenImmersion.of_isLocalization parameter.{u}

instance : IsIso s.{u} := by
  change IsIso (Scheme.Spec.map sigmaEquiv.{u}.toCommRingCatIso.hom.op)
  infer_instance

lemma s_points (x : A.{u}) : s x = x := by
  change PrimeSpectrum.comap sigmaRing x = x
  apply PrimeSpectrum.ext
  ext r
  change sigmaRing r ∈ x.asIdeal ↔ r ∈ x.asIdeal
  have H : sigmaRing r - r ∈ x.asIdeal :=
    x.isPrime.mem_of_pow_mem 2 (by rw [sigma_difference]; exact x.asIdeal.zero_mem)
  constructor
  · intro h
    simpa using x.asIdeal.sub_mem h H
  · intro h
    simpa using x.asIdeal.add_mem H h

lemma v_surjective : Function.Surjective v.{u} := by
  intro x
  let e := Ideal.primeSpectrumQuotientOrderIsoZeroLocus (nilradical L.{u})
  have hx : (x : PrimeSpectrum L.{u}) ∈ PrimeSpectrum.zeroLocus (nilradical L.{u} : Set L.{u}) := by
    exact (PrimeSpectrum.mem_zeroLocus _ _).mpr (x.isPrime.radical_le_iff.mpr bot_le)
  refine ⟨e.symm ⟨x, hx⟩, ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

lemma v_fix : v.{u} ≫ d ≫ s = v ≫ d := by
  simp only [v, d, s, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change Ideal.Quotient.mk (nilradical L.{u}) (algebraMap R.{u} L.{u} (sigmaRing r)) =
    Ideal.Quotient.mk (nilradical L.{u}) (algebraMap R.{u} L.{u} r)
  apply Ideal.Quotient.eq.mpr
  rw [← map_sub, mem_nilradical]
  exact ⟨2, by rw [← map_pow, sigma_difference, map_zero]⟩

lemma d_not_fixed : d.{u} ≫ s ≠ d := by
  intro h
  have H : CommRingCat.ofHom sigmaRing.{u} ≫ CommRingCat.ofHom (R := R.{u}) (S := L.{u}) (algebraMap R.{u} L.{u}) =
      CommRingCat.ofHom (R := R.{u}) (S := L.{u}) (algebraMap R.{u} L.{u}) := by
    apply Spec.map_injective
    simpa only [Spec.map_comp, d, s] using h
  apply sigma_eps_survives
  exact congrArg (fun k : CommRingCat.of R.{u} ⟶ CommRingCat.of L.{u} => k epsilon) H

lemma charts_detect (x y : Γ(A.{u}, ⊤)) (h : ∀ n, (charts n).appTop x = (charts n).appTop y) :
    x = y := by
  apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of R.{u})).hom).injective
  funext n
  let F := CommRingCat.ofHom (Pi.evalRingHom Piece.{u} n)
  have hF : (Scheme.ΓSpecIso (CommRingCat.of R.{u})).hom ≫ F =
      (charts n).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (Piece.{u} n))).hom := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, SpecMap_ΓSpecIso_hom, SpecMap_ΓSpecIso_hom]
    exact Scheme.toSpecΓ_naturality (charts n)
  have H (w : Γ(A.{u}, ⊤)) := congrArg (fun φ : Γ(A.{u}, ⊤) ⟶ CommRingCat.of (Piece.{u} n) => φ w) hF
  exact (H x).trans ((congrArg (fun z => (Scheme.ΓSpecIso (CommRingCat.of (Piece.{u} n))).hom z)
    (h n)).trans (H y).symm)

lemma d_charts_disjoint (n : ℕ) : Disjoint (Set.range ⇑d.{u}) (Set.range ⇑(charts.{u} n)) := by
  refine Set.disjoint_iff_forall_ne.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  have hmem : parameter ∈ (charts n y : PrimeSpectrum R.{u}).asIdeal := by
    change parameter n ∈ y.asIdeal
    apply y.isPrime.mem_of_pow_mem (n + 1)
    rw [parameter_pow_coord]
    exact y.asIdeal.zero_mem
  rw [← h] at hmem
  change algebraMap R.{u} L.{u} parameter ∈ x.asIdeal at hmem
  exact x.isPrime.ne_top
    (x.asIdeal.eq_top_of_isUnit_mem hmem (IsLocalization.Away.algebraMap_isUnit parameter))

lemma charts_disjoint {i j : ℕ} (hij : i ≠ j) :
    Disjoint (Set.range ⇑(charts.{u} i)) (Set.range ⇑(charts.{u} j)) := by
  classical
  refine Set.disjoint_iff_forall_ne.mpr ?_
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  let e : R.{u} := Function.update 0 j 1
  have hmem : e ∈ (charts i x : PrimeSpectrum R.{u}).asIdeal := by
    change e i ∈ x.asIdeal
    simp [e, Function.update_of_ne hij]
  rw [h] at hmem
  change e j ∈ y.asIdeal at hmem
  have h1 : (1 : Piece.{u} j) ∈ y.asIdeal := by simpa [e] using hmem
  exact y.isPrime.ne_top (y.asIdeal.eq_top_of_isUnit_mem h1 isUnit_one)

end DiagonalExample
namespace DiagonalExample

noncomputable abbrev overlapPiece : Option ℕ → Scheme.{u}
  | none => D
  | some n => T n

noncomputable def leftMap : (i : Option ℕ) → overlapPiece.{u} i ⟶ A.{u}
  | none => d
  | some n => charts n

noncomputable def rightMap : (i : Option ℕ) → overlapPiece.{u} i ⟶ A.{u}
  | none => d
  | some n => charts n ≫ s

instance (i : Option ℕ) : IsOpenImmersion (leftMap.{u} i) := by
  cases i <;> dsimp [leftMap] <;> infer_instance

instance (i : Option ℕ) : IsOpenImmersion (rightMap.{u} i) := by
  cases i <;> dsimp [rightMap] <;> infer_instance

lemma left_disjoint : Pairwise (fun i j => Disjoint (Set.range ⇑(leftMap.{u} i)) (Set.range ⇑(leftMap.{u} j))) := by
  intro i j h
  cases i with
  | none =>
    cases j with
    | none => exact (h rfl).elim
    | some n => exact d_charts_disjoint n
  | some n =>
    cases j with
    | none => exact (d_charts_disjoint n).symm
    | some m => exact charts_disjoint (fun e => h (congrArg some e))

lemma right_range (i : Option ℕ) : Set.range ⇑(rightMap.{u} i) = Set.range ⇑(leftMap.{u} i) := by
  apply congrArg Set.range
  funext x
  cases i with
  | none => rfl
  | some n => exact (Scheme.Hom.comp_apply _ _ _).trans (s_points (charts n x))

instance : IsOpenImmersion (Sigma.desc leftMap.{u}) :=
  isOpenImmersion_sigmaDesc overlapPiece.{u} leftMap left_disjoint

instance : IsOpenImmersion (Sigma.desc rightMap.{u}) := by
  apply isOpenImmersion_sigmaDesc overlapPiece.{u} rightMap
  intro i j h
  change Disjoint (Set.range ⇑(rightMap.{u} i)) (Set.range ⇑(rightMap.{u} j))
  rw [right_range, right_range]
  exact left_disjoint h

set_option maxHeartbeats 600000 in
lemma counterexample : ∃ X : Scheme.{u},
    ¬ IsStrongImmersion (pullback.diagonal (terminal.from X)) := by
  let l := Sigma.desc leftMap.{u}
  let r := Sigma.desc rightMap.{u}
  let X := pushout l r
  let a : A.{u} ⟶ X := pushout.inl l r
  let b : A.{u} ⟶ X := pushout.inr l r
  have : IsOpenImmersion b := by
    change IsOpenImmersion (colimit.ι (span l r) WalkingSpan.right)
    infer_instance
  have h (i : Option ℕ) : leftMap i ≫ a = rightMap i ≫ b := by
    calc
      _ = Sigma.ι overlapPiece.{u} i ≫ (l ≫ a) := by
        simp only [← Category.assoc, l, Sigma.ι_desc]
      _ = Sigma.ι overlapPiece.{u} i ≫ (r ≫ b) := by
        rw [show l ≫ a = r ≫ b from pushout.condition]
      _ = _ := by simp only [← Category.assoc, r, Sigma.ι_desc]
  refine ⟨X, obstruction a b s d v v_surjective charts ?_ (h none) v_fix d_not_fixed charts_detect⟩
  intro n
  simpa only [leftMap, rightMap, Category.assoc] using h (some n)

end DiagonalExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101602.main) := by
  intro h
  obtain ⟨X, hX⟩ := DiagonalExample.counterexample
  exact hX (h X)
