import OMAStatements.S_mo_279517
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_279517 Filter Topology

namespace OMA.X279517

universe u

variable {p : ℕ} [Fact p.Prime]

theorem tate_tendsto (f : TateAlgebra p 1) :
    Tendsto (fun t => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) ℚ_[p])) cofinite (𝓝 0) := by
  have h : MvPowerSeries.IsRestricted (fun _ : Fin 1 => (1 : ℝ))
      (f : MvPowerSeries (Fin 1) ℚ_[p]) := f.2
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa [MvPowerSeries.IsRestricted, Finsupp.prod] using h

theorem tate_summable (f : TateAlgebra p 1) :
    Summable (fun t => MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) ℚ_[p])) :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (tate_tendsto f)

noncomputable def ev1 : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p] where
  toFun f := ∑' t, MvPowerSeries.coeff t (f : MvPowerSeries (Fin 1) ℚ_[p])
  map_one' := by
    simp [MvPowerSeries.coeff_one]
  map_mul' f g := by
    simp only [MulMemClass.coe_mul, MvPowerSeries.coeff_mul]
    exact (Summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal (tate_summable f) (tate_summable g)
      (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
        (tendsto_mul_cofinite_nhds_zero (tate_tendsto f) (tate_tendsto g)))).symm
  map_zero' := by simp
  map_add' f g := by
    simp only [AddMemClass.coe_add, map_add]
    exact (tate_summable f).tsum_add (tate_summable g)
  commutes' a := by
    simp [MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]

noncomputable def ev0 : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p] where
  toFun f := MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 1) ℚ_[p])
  map_one' := by simp
  map_mul' f g := by simp
  map_zero' := by simp
  map_add' f g := by simp
  commutes' a := by simp [MvPowerSeries.algebraMap_apply]

theorem X_mem : (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℚ_[p]) ∈ TateAlgebra p 1 :=
  MvPowerSeries.isRestricted_monomial _ _ _

noncomputable def Xt : TateAlgebra p 1 := ⟨MvPowerSeries.X 0, X_mem⟩

theorem ev1_X : ev1 (Xt (p := p)) = 1 := by
  show ∑' t, MvPowerSeries.coeff t (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℚ_[p]) = 1
  simp [MvPowerSeries.coeff_X]

theorem ev0_X : ev0 (Xt (p := p)) = 0 := by
  show MvPowerSeries.constantCoeff (MvPowerSeries.X 0 : MvPowerSeries (Fin 1) ℚ_[p]) = 0
  simp

theorem idem_tate (e : TateAlgebra p 1) (h : e ^ 2 = e) : e = 0 ∨ e = 1 := by
  have h2 : (e : MvPowerSeries (Fin 1) ℚ_[p]) * ((e : MvPowerSeries (Fin 1) ℚ_[p]) - 1) = 0 := by
    have := congrArg (fun z : TateAlgebra p 1 => (z : MvPowerSeries (Fin 1) ℚ_[p])) h
    simp only [SubmonoidClass.coe_pow] at this
    rw [mul_sub, mul_one, ← sq, this, sub_self]
  rcases mul_eq_zero.mp h2 with h3 | h3
  · left; exact Subtype.ext h3
  · right; exact Subtype.ext (sub_eq_zero.mp h3)

theorem not_integral : ¬ IsIntegral ℤ_[p] (((p : ℚ_[p])⁻¹) ^ 2) := by
  rw [IsIntegrallyClosed.isIntegral_iff]
  rintro ⟨y, hy⟩
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : y * (p : ℤ_[p]) ^ 2 = 1 := by
    apply PadicInt.ext
    have : ((y : ℚ_[p])) = ((p : ℚ_[p])⁻¹) ^ 2 := hy
    push_cast
    rw [this, ← mul_pow, inv_mul_cancel₀ hp0, one_pow]
  have : IsUnit ((p : ℤ_[p]) ^ 2) := IsUnit.of_mul_eq_one y (by rw [mul_comm]; exact h1)
  exact PadicInt.irreducible_p.not_isUnit (isUnit_pow_iff (by norm_num) |>.mp this)


noncomputable def disc (p : ℕ) [Fact p.Prime] : Affinoid.{u} p where
  Ring := ULift.{u} (TateAlgebra p 1)
  quotient := ⟨1, ULift.algEquiv.symm.toAlgHom, ULift.algEquiv.symm.surjective⟩

noncomputable def resK (p : ℕ) [Fact p.Prime] : ResidueField.{u} p where
  Ring := ULift.{u} ℚ_[p]
  finite := Module.Finite.equiv ULift.moduleEquiv.symm

noncomputable def ptK (p : ℕ) [Fact p.Prime] : Affinoid.{u} p where
  Ring := ULift.{u} ℚ_[p]
  quotient := ⟨1, ULift.algEquiv.symm.toAlgHom.comp ev0, fun y =>
    ⟨algebraMap ℚ_[p] (TateAlgebra p 1) y.down, by
      simp
      rfl⟩⟩

noncomputable def evR (φ : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p]) :
    (disc.{u} p).Ring →ₐ[ℚ_[p]] (resK.{u} p).Ring :=
  ULift.algEquiv.symm.toAlgHom.comp (φ.comp ULift.algEquiv.toAlgHom)

noncomputable def evT (φ : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p]) :
    (disc.{u} p).Ring →ₐ[ℚ_[p]] (ptK.{u} p).Ring :=
  ULift.algEquiv.symm.toAlgHom.comp (φ.comp ULift.algEquiv.toAlgHom)

theorem evR_apply (φ : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p]) (y : (disc.{u} p).Ring) :
    evR φ y = ULift.up (φ y.down) := rfl

theorem evT_apply (φ : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p]) (y : (disc.{u} p).Ring) :
    evT φ y = ULift.up (φ y.down) := rfl

noncomputable def ptOf (φ : TateAlgebra p 1 →ₐ[ℚ_[p]] ℚ_[p]) : (disc.{u} p).Point :=
  ⟨RingHom.ker (evR φ).toRingHom, resK p, evR φ, rfl⟩

noncomputable def fD : (disc.{u} p).Ring :=
  algebraMap ℚ_[p] (disc.{u} p).Ring (((p : ℚ_[p])⁻¹) ^ 2) *
    (show (disc.{u} p).Ring from ULift.up (Xt (p := p)))

noncomputable def phiZ : ℤ_[p] →+* (disc.{u} p).Ring :=
  (algebraMap ℚ_[p] (disc.{u} p).Ring).comp (algebraMap ℤ_[p] ℚ_[p])

def Ov : Set (disc.{u} p).Point :=
  {P | ∃ q : Polynomial ℤ_[p], q.Monic ∧ q.eval₂ phiZ fD ∈ P.1}

theorem memO_iff (L : ResidueField.{u} p) (x : (disc.{u} p).Ring →ₐ[ℚ_[p]] L.Ring) :
    (⟨RingHom.ker x.toRingHom, L, x, rfl⟩ : (disc.{u} p).Point) ∈ Ov ↔
      InValuationRing L (x fD) := by
  unfold InValuationRing IsIntegral RingHom.IsIntegralElem
  apply exists_congr
  intro q
  apply and_congr Iff.rfl
  rw [RingHom.mem_ker]
  have h1 := Polynomial.hom_eval₂ q phiZ x.toRingHom fD
  rw [show x.toRingHom.comp phiZ = (algebraMap ℚ_[p] L.Ring).comp (algebraMap ℤ_[p] ℚ_[p]) by
    ext z; simp [phiZ]] at h1
  rw [h1]
  rfl

theorem isRational_univ (A : Affinoid.{u} p) : A.IsRational Set.univ := by
  refine ⟨0, Fin.elim0, 1, ?_, fun L x => ?_⟩
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one
  · exact iff_of_true trivial ⟨by simp, fun i => i.elim0⟩

theorem isRational_O : (disc.{u} p).IsRational Ov := by
  refine ⟨1, fun _ => fD, 1, ?_, fun L x => ?_⟩
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) isUnit_one
  · rw [memO_iff, map_one]
    simp only [div_one]
    exact ⟨fun h => ⟨one_ne_zero, fun _ => h⟩, fun h => h.2 0⟩

theorem admissible_of_rational (A : Affinoid.{u} p) (U : Set A.Point) (hU : A.IsRational U) :
    A.IsAdmissibleOpen U := by
  refine ⟨{U}, by simpa using hU, Set.sUnion_singleton U, fun T a ha => ?_⟩
  refine ⟨{Set.univ}, ?_, fun x => ⟨Set.univ, by simp, trivial⟩⟩
  intro W hW
  rw [Finset.mem_singleton] at hW
  subst hW
  exact ⟨isRational_univ T, U, rfl, fun x _ => ha x⟩


def relZ (a b : ULift.{u} Bool × (disc.{u} p).Point) : Prop :=
  a.2 = b.2 ∧ (a.1 = b.1 ∨ a.2 ∈ Ov)

def setoidZ (p : ℕ) [Fact p.Prime] : Setoid (ULift.{u} Bool × (disc.{u} p).Point) where
  r := relZ
  iseqv := by
    refine ⟨fun a => ⟨rfl, Or.inl rfl⟩, fun {a b} h => ⟨h.1.symm, ?_⟩, fun {a b c} h1 h2 => ⟨h1.1.trans h2.1, ?_⟩⟩
    · rcases h.2 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr (h.1 ▸ h')
    · rcases h1.2 with h' | h'
      · rcases h2.2 with h'' | h''
        · exact Or.inl (h'.trans h'')
        · exact Or.inr (h1.1 ▸ h'')
      · exact Or.inr h'

theorem mk_eq_iff (i j : ULift.{u} Bool) (x y : (disc.{u} p).Point) :
    Quotient.mk (setoidZ p) (i, x) = Quotient.mk (setoidZ p) (j, y) ↔
      x = y ∧ (i = j ∨ x ∈ Ov) :=
  Quotient.eq (r := setoidZ p)

def inclZ (i : ULift.{u} Bool) : (disc.{u} p).Point ↪ Quotient (setoidZ.{u} p) :=
  ⟨fun x => Quotient.mk (setoidZ p) (i, x), fun x y h => ((mk_eq_iff i i x y).mp h).1⟩

theorem inclZ_apply (i : ULift.{u} Bool) (x : (disc.{u} p).Point) :
    inclZ i x = Quotient.mk (setoidZ p) (i, x) := rfl

theorem mem_overlap (i j : ULift.{u} Bool) (x : (disc.{u} p).Point) :
    inclZ i x ∈ Set.range (inclZ (p := p) j) ↔ (j = i ∨ x ∈ Ov) := by
  constructor
  · rintro ⟨y, hy⟩
    rw [inclZ_apply, inclZ_apply, mk_eq_iff] at hy
    obtain ⟨rfl, h⟩ := hy
    exact h
  · intro h
    exact ⟨x, by rw [inclZ_apply, inclZ_apply, mk_eq_iff]; exact ⟨rfl, h⟩⟩

theorem pointMap_comp {A T S : Affinoid.{u} p} (a : A.Ring →ₐ[ℚ_[p]] T.Ring)
    (c : T.Ring →ₐ[ℚ_[p]] S.Ring) (x : S.Point) :
    Affinoid.pointMap (c.comp a) x = Affinoid.pointMap a (Affinoid.pointMap c x) := rfl

theorem pointMap_id {A : Affinoid.{u} p} (x : A.Point) :
    Affinoid.pointMap (AlgHom.id ℚ_[p] A.Ring) x = x := rfl

def agreesZ {T : Affinoid.{u} p} (i j : ULift.{u} Bool)
    (a b : (disc.{u} p).Ring →ₐ[ℚ_[p]] T.Ring) : Prop :=
  a = b ∧ (i = j ∨ ∀ x : T.Point, Affinoid.pointMap a x ∈ Ov)

noncomputable def Zsp (p : ℕ) [Fact p.Prime] : RigidSpace.{u} p where
  Point := Quotient (setoidZ.{u} p)
  Index := ULift.{u} Bool
  chart := fun _ => disc p
  incl := fun i => inclZ i
  covers := fun z => Quotient.inductionOn z (fun ix => ⟨ix.1, ix.2, rfl⟩)
  overlapOpen := fun i j => by
    by_cases hij : j = i
    · have : (inclZ i ⁻¹' Set.range (inclZ (p := p) j)) = Set.univ := by
        ext x; simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        exact (mem_overlap i j x).mpr (Or.inl hij)
      rw [this]
      exact admissible_of_rational _ _ (isRational_univ _)
    · have : (inclZ i ⁻¹' Set.range (inclZ (p := p) j)) = Ov := by
        ext x; simp only [Set.mem_preimage]
        rw [mem_overlap]
        exact ⟨fun h => h.resolve_left hij, Or.inr⟩
      rw [this]
      exact admissible_of_rational _ _ isRational_O
  agrees := fun {_} {i} {j} a b => agreesZ i j a b
  agreesOnPoints := by
    intro T i j a b h x
    obtain ⟨rfl, h⟩ := h
    show inclZ i _ = inclZ j _
    rw [inclZ_apply, inclZ_apply, mk_eq_iff]
    exact ⟨rfl, h.imp id (fun h' => h' x)⟩
  transition := by
    intro T i j a h
    refine ⟨a, ⟨rfl, ?_⟩, fun b hb => hb.1.symm⟩
    by_cases hij : i = j
    · exact Or.inl hij
    · right
      intro x
      have := (mem_overlap i j _).mp (h x)
      exact this.resolve_left (fun h' => hij h'.symm)
  agreesRefl := fun a => ⟨rfl, Or.inl rfl⟩
  agreesSymm := by
    intro T i j a b h
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, h.imp Eq.symm id⟩
  agreesTrans := by
    intro T i j k a b c h1 h2
    obtain ⟨rfl, h1⟩ := h1
    obtain ⟨rfl, h2⟩ := h2
    refine ⟨rfl, ?_⟩
    rcases h1 with h1 | h1
    · exact h2.imp (fun h => h1.trans h) id
    · exact Or.inr h1
  agreesComp := by
    intro T S i j a b h c
    obtain ⟨rfl, h⟩ := h
    exact ⟨rfl, h.imp id (fun h' x => h' (Affinoid.pointMap c x))⟩

noncomputable def mapZ (p : ℕ) [Fact p.Prime] : (Zsp.{u} p).MapToAffinoid (disc.{u} p) where
  pullback := fun _ => AlgHom.id ℚ_[p] (disc p).Ring
  compatible := by
    intro T i j a b h
    obtain ⟨rfl, -⟩ := h
    rfl


theorem ev0_fD : ev0 (fD.{u} (p := p)).down = 0 := by
  show ev0 (algebraMap ℚ_[p] (TateAlgebra p 1) (((p : ℚ_[p])⁻¹) ^ 2) * Xt) = 0
  rw [map_mul, ev0_X, mul_zero]

theorem ev1_fD : ev1 (fD.{u} (p := p)).down = ((p : ℚ_[p])⁻¹) ^ 2 := by
  show ev1 (algebraMap ℚ_[p] (TateAlgebra p 1) (((p : ℚ_[p])⁻¹) ^ 2) * Xt) = _
  rw [map_mul, ev1_X, mul_one, AlgHom.commutes]
  rfl

theorem ptOf_ev1_notin : ptOf.{u} (ev1 (p := p)) ∉ Ov := by
  rintro ⟨q, hq, hmem⟩
  have h0 : ev1 (Polynomial.eval₂ phiZ fD q).down = 0 := by
    have := (RingHom.mem_ker).mp hmem
    rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evR_apply] at this
    exact congrArg ULift.down this
  let g : (disc.{u} p).Ring →+* ℚ_[p] := (ev1 (p := p)).toRingHom.comp ULift.ringEquiv.toRingHom
  have h1 := Polynomial.hom_eval₂ q phiZ g fD
  have hg : g.comp phiZ = algebraMap ℤ_[p] ℚ_[p] := by
    ext z
    show ev1 (algebraMap ℚ_[p] (TateAlgebra p 1) (algebraMap ℤ_[p] ℚ_[p] z)) = algebraMap ℤ_[p] ℚ_[p] z
    exact AlgHom.commutes _ _
  rw [hg] at h1
  have h2 : g fD = ((p : ℚ_[p])⁻¹) ^ 2 := ev1_fD.{u}
  rw [h2] at h1
  exact not_integral ⟨q, hq, h1.symm.trans h0⟩

theorem refute : ¬ (type_of% @OMA.S_mo_279517.main.{u}) := by
  intro h
  have hp : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨e, hidem, hiff⟩ := @h 2 hp (disc.{u} 2) (Zsp.{u} 2) (mapZ.{u} 2) (ULift.up false)
    (fun _ => RingHom.Flat.id _) (fun b => ⟨ULift.up false, b, pointMap_id b⟩)
    (AlgHom.Finite.id _ _) (fun b => ⟨b, pointMap_id b⟩)
  -- compatibility through the point T = 0
  have hag : (Zsp.{u} 2).agrees (i := ULift.up false) (j := ULift.up true)
      (evT.{u} (ev0 (p := 2))) (evT.{u} (ev0 (p := 2))) := by
    refine ⟨rfl, Or.inr fun x => ⟨Polynomial.X, Polynomial.monic_X, ?_⟩⟩
    show evT ev0 (Polynomial.eval₂ phiZ fD Polynomial.X) ∈ x.1
    rw [Polynomial.eval₂_X, evT_apply, ev0_fD]
    exact x.1.zero_mem
  have hc := e.compatible hag
  -- chart 0 at T = 0
  have h0 := (hiff (ULift.up false) (ptOf.{u} (ev0 (p := 2)))).mp ⟨_, rfl⟩
  have h0' : ev0 (e.onChart (ULift.up false)).down = 1 := by
    let e0 : (disc.{u} 2).Ring := e.onChart (ULift.up false)
    have h0a : ULift.up (ev0 ((e0 - 1).down)) =
        (0 : ULift.{u} ℚ_[2]) := (RingHom.mem_ker).mp h0
    have h0b := congrArg ULift.down h0a
    rw [show (e0 - 1).down = e0.down - 1 from rfl, map_sub, map_one] at h0b
    exact sub_eq_zero.mp h0b
  have h1' : ev0 (e.onChart (ULift.up true)).down = 1 := by
    have : ev0 (e.onChart (ULift.up false) : (disc.{u} 2).Ring).down =
        ev0 (e.onChart (ULift.up true) : (disc.{u} 2).Ring).down := congrArg ULift.down hc
    rw [← this]; exact h0'
  have hid := hidem (ULift.up true)
  have hid' : (e.onChart (ULift.up true)).down ^ 2 = (e.onChart (ULift.up true)).down := by
    exact congrArg ULift.down hid
  rcases idem_tate _ hid' with hz | hz
  · rw [hz, map_zero] at h1'
    exact zero_ne_one h1'
  · have hin := (hiff (ULift.up true) (ptOf.{u} (ev1 (p := 2)))).mpr (by
      have he : e.onChart (ULift.up true) = 1 := ULift.ext _ _ hz
      rw [he, sub_self]
      exact Ideal.zero_mem _)
    have := (mem_overlap (p := 2) (ULift.up true) (ULift.up false) _).mp hin
    rcases this with h' | h'
    · exact absurd (congrArg ULift.down h') (by decide)
    · exact ptOf_ev1_notin h'

end OMA.X279517

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279517.main) := OMA.X279517.refute
