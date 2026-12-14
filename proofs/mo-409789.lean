import OMAStatements.S_mo_409789
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Proof of MathOverflow 409789: Automorphisms of projective planes and lines over division rings

We prove all four parts of `OMA.S_mo_409789.main` over an arbitrary division ring `D`:
1. `PC(ℙ²(D)) = PGL₃(D)` (projective collineations coincide with `PGL₃(D)`).
2. `Aut(ℙ²(D)) = PΓL₃(D)` (Fundamental Theorem of Projective Geometry).
3. `Aut(ℙ²(D)) = PGL₃(D)` iff every ring automorphism of `D` is inner.
4. `PJ(l) = PGL₂(D)` for every projective line `l ⊆ ℙ²(D)`.
-/

namespace OMA.P_mo_409789

open scoped LinearAlgebra.Projectivization
open OMA.S_mo_409789

/-! ### Section 1: Basic incidence geometry of `ℙ D (Fin 3 → D)` -/

section Incidence

variable {D : Type*} [DivisionRing D]

private lemma mem_linePoints_iff (p : ℙ D (Fin 3 → D)) (l : ProjLine D) :
    p ∈ linePoints l ↔ p.submodule ≤ l.1 := Iff.rfl

private lemma mem_linePoints_mk (v : Fin 3 → D) (hv : v ≠ 0) (l : ProjLine D) :
    Projectivization.mk D v hv ∈ linePoints l ↔ v ∈ l.1 := by
  rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]

private lemma finrank_fin3 : Module.finrank D (Fin 3 → D) = 3 := by
  simp

private lemma submodule_inf_eq_bot_of_ne {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) :
    p.submodule ⊓ q.submodule = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v ⟨hvp, hvq⟩
  by_contra hv0
  have hp : p = Projectivization.mk D v hv0 := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk]
    have hle : D ∙ v ≤ p.submodule := (Submodule.span_singleton_le_iff_mem v p.submodule).mpr hvp
    have hfr1 : Module.finrank D (D ∙ v) = 1 := finrank_span_singleton hv0
    have hfr2 : Module.finrank D p.submodule = 1 := p.finrank_submodule
    exact (Submodule.eq_of_le_of_finrank_eq hle (hfr1.trans hfr2.symm)).symm
  have hq : q = Projectivization.mk D v hv0 := by
    apply Projectivization.submodule_injective
    rw [Projectivization.submodule_mk]
    have hle : D ∙ v ≤ q.submodule := (Submodule.span_singleton_le_iff_mem v q.submodule).mpr hvq
    have hfr1 : Module.finrank D (D ∙ v) = 1 := finrank_span_singleton hv0
    have hfr2 : Module.finrank D q.submodule = 1 := q.finrank_submodule
    exact (Submodule.eq_of_le_of_finrank_eq hle (hfr1.trans hfr2.symm)).symm
  exact hpq (hp.trans hq.symm)

private lemma finrank_sup_of_ne {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) :
    Module.finrank D ↥(p.submodule ⊔ q.submodule) = 2 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
  rw [p.finrank_submodule, q.finrank_submodule, submodule_inf_eq_bot_of_ne hpq,
    finrank_bot, add_zero] at h
  exact h

private noncomputable def lineOf {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) : ProjLine D :=
  ⟨p.submodule ⊔ q.submodule, finrank_sup_of_ne hpq⟩

private lemma left_mem_lineOf {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) :
    p ∈ linePoints (lineOf hpq) :=
  show p.submodule ≤ p.submodule ⊔ q.submodule from le_sup_left

private lemma right_mem_lineOf {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) :
    q ∈ linePoints (lineOf hpq) :=
  show q.submodule ≤ p.submodule ⊔ q.submodule from le_sup_right

private lemma eq_lineOf_of_mem {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) {l : ProjLine D}
    (hp : p ∈ linePoints l) (hq : q ∈ linePoints l) : l = lineOf hpq := by
  apply Subtype.ext
  have hle : p.submodule ⊔ q.submodule ≤ l.1 := sup_le hp hq
  exact (Submodule.eq_of_le_of_finrank_eq hle ((finrank_sup_of_ne hpq).trans l.2.symm)).symm

private lemma finrank_inf_lines_of_ne {l₁ l₂ : ProjLine D} (hne : l₁ ≠ l₂) :
    Module.finrank D ↥(l₁.1 ⊓ l₂.1) = 1 := by
  have hsup_le : Module.finrank D ↥(l₁.1 ⊔ l₂.1) ≤ 3 := by
    calc Module.finrank D ↥(l₁.1 ⊔ l₂.1) ≤ Module.finrank D (Fin 3 → D) :=
          Submodule.finrank_le _
      _ = 3 := finrank_fin3
  have hsup_gt : 2 < Module.finrank D ↥(l₁.1 ⊔ l₂.1) := by
    by_contra hle
    have hle' : Module.finrank D ↥(l₁.1 ⊔ l₂.1) ≤ 2 := Nat.le_of_not_lt hle
    have hge : 2 ≤ Module.finrank D ↥(l₁.1 ⊔ l₂.1) := by
      have h1 := l₁.2
      have hmono : Module.finrank D l₁.1 ≤ Module.finrank D ↥(l₁.1 ⊔ l₂.1) :=
        Submodule.finrank_mono le_sup_left
      omega
    have heq : Module.finrank D ↥(l₁.1 ⊔ l₂.1) = 2 := le_antisymm hle' hge
    have h1 : l₁.1 = l₁.1 ⊔ l₂.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_left (l₁.2.trans heq.symm)
    have h2 : l₂.1 = l₁.1 ⊔ l₂.1 :=
      Submodule.eq_of_le_of_finrank_eq le_sup_right (l₂.2.trans heq.symm)
    exact hne (Subtype.ext (h1.trans h2.symm))
  have hsup_eq : Module.finrank D ↥(l₁.1 ⊔ l₂.1) = 3 := by omega
  have h := Submodule.finrank_sup_add_finrank_inf_eq l₁.1 l₂.1
  rw [l₁.2, l₂.2, hsup_eq] at h
  omega

private noncomputable def interOf {l₁ l₂ : ProjLine D} (hne : l₁ ≠ l₂) : ℙ D (Fin 3 → D) :=
  Projectivization.mk'' (l₁.1 ⊓ l₂.1) (finrank_inf_lines_of_ne hne)

private lemma eq_interOf_of_mem {l₁ l₂ : ProjLine D} (hne : l₁ ≠ l₂) {p : ℙ D (Fin 3 → D)}
    (h1 : p ∈ linePoints l₁) (h2 : p ∈ linePoints l₂) : p = interOf hne := by
  apply Projectivization.submodule_injective
  rw [interOf, Projectivization.submodule_mk'']
  exact Submodule.eq_of_le_of_finrank_eq (le_inf h1 h2)
    (p.finrank_submodule.trans (finrank_inf_lines_of_ne hne).symm)

private lemma exists_two_points_on_line (l : ProjLine D) :
    ∃ p q : ℙ D (Fin 3 → D), p ≠ q ∧ p ∈ linePoints l ∧ q ∈ linePoints l := by
  let b := Module.finBasisOfFinrankEq D l.1 l.2
  have hv0 : (b 0 : Fin 3 → D) ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  have hv1 : (b 1 : Fin 3 → D) ≠ 0 := fun h => b.ne_zero 1 (Subtype.ext h)
  refine ⟨Projectivization.mk D (b 0 : Fin 3 → D) hv0,
    Projectivization.mk D (b 1 : Fin 3 → D) hv1, ?_, ?_, ?_⟩
  · intro heq
    rw [Projectivization.mk_eq_mk_iff] at heq
    obtain ⟨a, ha⟩ := heq
    have hsub : (a : D) • b 1 = b 0 := Subtype.ext ha
    have h0 := congrArg (b.repr · 0) hsub
    simp at h0
  · rw [mem_linePoints_mk]; exact (b 0).2
  · rw [mem_linePoints_mk]; exact (b 1).2

private lemma isCollineation_symm {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsCollineation g) : IsCollineation g.symm := by
  intro l'
  obtain ⟨p', q', hpq', hp', hq'⟩ := exists_two_points_on_line l'
  have hpq : g.symm p' ≠ g.symm q' := fun h => hpq' (g.symm.injective h)
  let l := lineOf hpq
  obtain ⟨l'', hl''⟩ := hg l
  have hp'' : p' ∈ linePoints l'' := by
    rw [← hl'']
    exact ⟨g.symm p', left_mem_lineOf hpq, g.apply_symm_apply p'⟩
  have hq'' : q' ∈ linePoints l'' := by
    rw [← hl'']
    exact ⟨g.symm q', right_mem_lineOf hpq, g.apply_symm_apply q'⟩
  have heql : l'' = l' :=
    (eq_lineOf_of_mem hpq' hp'' hq'').trans (eq_lineOf_of_mem hpq' hp' hq').symm
  refine ⟨l, ?_⟩
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← heql, ← hl''] at hy
    obtain ⟨z, hz, hzy⟩ := hy
    simpa [← hzy] using hz
  · intro hx
    refine ⟨g x, ?_, g.symm_apply_apply x⟩
    rw [← heql, ← hl'']
    exact Set.mem_image_of_mem g hx

private lemma isCollineation_trans {g₁ g₂ : Equiv.Perm (ℙ D (Fin 3 → D))}
    (h₁ : IsCollineation g₁) (h₂ : IsCollineation g₂) : IsCollineation (g₁.trans g₂) := by
  intro l
  obtain ⟨l₁, hl₁⟩ := h₁ l
  obtain ⟨l₂, hl₂⟩ := h₂ l₁
  refine ⟨l₂, ?_⟩
  change (g₂ ∘ g₁) '' linePoints l = linePoints l₂
  rw [Set.image_comp, hl₁, hl₂]

private lemma isCollineation_map_lineOf {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsCollineation g) {p q : ℙ D (Fin 3 → D)} (hpq : p ≠ q) :
    g '' linePoints (lineOf hpq) = linePoints (lineOf (g.injective.ne hpq)) := by
  obtain ⟨l', hl'⟩ := hg (lineOf hpq)
  have hp' : g p ∈ linePoints l' := hl' ▸ Set.mem_image_of_mem g (left_mem_lineOf hpq)
  have hq' : g q ∈ linePoints l' := hl' ▸ Set.mem_image_of_mem g (right_mem_lineOf hpq)
  rw [hl', eq_lineOf_of_mem (g.injective.ne hpq) hp' hq']

private lemma isCollineation_mem_lineOf {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsCollineation g) {p q r : ℙ D (Fin 3 → D)} (hpq : p ≠ q)
    (hr : r ∈ linePoints (lineOf hpq)) :
    g r ∈ linePoints (lineOf (g.injective.ne hpq)) := by
  rw [← isCollineation_map_lineOf hg hpq]
  exact Set.mem_image_of_mem g hr

private lemma finrank_map_semilinear {σ : D ≃+* D}
    {V W : Type*} [AddCommGroup V] [Module D V] [AddCommGroup W] [Module D W]
    [FiniteDimensional D V] [FiniteDimensional D W]
    (T : V →ₛₗ[σ.toRingHom] W) (hT : Function.Bijective T)
    (L : Submodule D V) :
    haveI : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
    Module.finrank D (L.map T) = Module.finrank D L := by
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  let b := Module.finBasis D L
  let n := Module.finrank D L
  have hli : LinearIndependent D (fun i : Fin n => (⟨T (b i), Submodule.mem_map_of_mem (b i).2⟩ : L.map T)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hval : ∑ j : Fin n, c j • T (b j : V) = 0 := by
      have := congrArg Subtype.val hc
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero] at this
      exact this
    have hTsum : T (∑ j : Fin n, σ.symm (c j) • (b j : V)) = 0 := by
      rw [map_sum]
      convert hval using 2 with j
      rw [map_smulₛₗ]
      simp
    have hsum0 : ∑ j : Fin n, σ.symm (c j) • (b j : V) = 0 :=
      (map_eq_zero_iff T hT.1).mp hTsum
    have hsumL : ∑ j : Fin n, σ.symm (c j) • b j = 0 := by
      apply Subtype.ext; simpa using hsum0
    have hci : σ.symm (c i) = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent _ hsumL i
    simpa using congrArg σ hci
  have hsp : ⊤ ≤ Submodule.span D (Set.range (fun i : Fin n => (⟨T (b i), Submodule.mem_map_of_mem (b i).2⟩ : L.map T))) := by
    intro ⟨w, hw⟩ _
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw
    have hv_eq : (⟨v, hv⟩ : L) = ∑ i : Fin n, (b.repr ⟨v, hv⟩ i) • b i := (b.sum_repr ⟨v, hv⟩).symm
    have hv_val : v = ∑ i : Fin n, (b.repr ⟨v, hv⟩ i) • (b i : V) := by
      have := congrArg Subtype.val hv_eq
      simp only [Submodule.coe_sum, SetLike.val_smul] at this
      exact this
    have hTv : (⟨T v, Submodule.mem_map_of_mem hv⟩ : L.map T) =
        ∑ i : Fin n, σ (b.repr ⟨v, hv⟩ i) • (⟨T (b i), Submodule.mem_map_of_mem (b i).2⟩ : L.map T) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul]
      conv_lhs => rw [hv_val, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ]; rfl
    rw [hTv]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b' : Module.Basis (Fin n) D (L.map T) := Module.Basis.mk hli hsp
  exact (Module.finrank_eq_card_basis b').trans (Fintype.card_fin n)

private lemma isCollineation_of_isPΓL3 {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsPΓL3 g) : IsCollineation g := by
  obtain ⟨σ, T, hT, hgT⟩ := hg
  have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
  intro l
  have hfr : Module.finrank D (l.1.map T) = 2 := by
    rw [finrank_map_semilinear T hT l.1, l.2]
  refine ⟨⟨l.1.map T, hfr⟩, ?_⟩
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [hgT p]
    refine Projectivization.ind (fun v hv => ?_) p hp
    intro hv'
    rw [mem_linePoints_mk] at hv'
    rw [Projectivization.map_mk, mem_linePoints_mk]
    exact Submodule.mem_map_of_mem hv'
  · intro hq
    refine Projectivization.ind (fun w hw => ?_) q hq
    intro hw'
    rw [mem_linePoints_mk] at hw'
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hw'
    have hv0 : v ≠ 0 := fun h => hw (by rw [h, map_zero])
    refine ⟨Projectivization.mk D v hv0, (mem_linePoints_mk v hv0 l).mpr hv, ?_⟩
    rw [hgT, Projectivization.map_mk]

private lemma isPΓL3_of_isPGL3 {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsPGL3 g) : IsPΓL3 g := by
  obtain ⟨T, hgT⟩ := hg
  exact ⟨RingEquiv.refl D, T.toLinearMap, T.bijective, hgT⟩

private lemma isCollineation_of_isPGL3 {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsPGL3 g) : IsCollineation g :=
  isCollineation_of_isPΓL3 (isPΓL3_of_isPGL3 hg)

end Incidence

/-! ### Section 2: Fundamental Theorem of Projective Geometry (`Aut(ℙ²(D)) = PΓL₃(D)`) and inner automorphism criterion -/

section FundamentalTheorem

variable {D : Type*} [DivisionRing D]

/-- Standard 3D vectors for the projective frame. -/
private abbrev vec3 (x y z : D) : Fin 3 → D := ![x, y, z]

private lemma vec3_ne_zero_of_fst {x y z : D} (hx : x ≠ 0) : vec3 x y z ≠ 0 :=
  fun h => hx (by simpa [vec3] using congrFun h 0)

private lemma vec3_ne_zero_of_snd {x y z : D} (hy : y ≠ 0) : vec3 x y z ≠ 0 :=
  fun h => hy (by simpa [vec3] using congrFun h 1)

private lemma vec3_ne_zero_of_thd {x y z : D} (hz : z ≠ 0) : vec3 x y z ≠ 0 :=
  fun h => hz (by simpa [vec3] using congrFun h 2)

private abbrev pt0 : ℙ D (Fin 3 → D) := Projectivization.mk D (vec3 1 0 0) (vec3_ne_zero_of_fst one_ne_zero)
private abbrev pt1 : ℙ D (Fin 3 → D) := Projectivization.mk D (vec3 0 1 0) (vec3_ne_zero_of_snd one_ne_zero)
private abbrev pt2 : ℙ D (Fin 3 → D) := Projectivization.mk D (vec3 0 0 1) (vec3_ne_zero_of_thd one_ne_zero)
private abbrev pt3 : ℙ D (Fin 3 → D) := Projectivization.mk D (vec3 1 1 1) (vec3_ne_zero_of_fst one_ne_zero)
private abbrev ptE : ℙ D (Fin 3 → D) := Projectivization.mk D (vec3 1 1 0) (vec3_ne_zero_of_fst one_ne_zero)

private lemma pt_mk_ne_of_coords {x₁ y₁ z₁ x₂ y₂ z₂ : D}
    {h₁ : vec3 x₁ y₁ z₁ ≠ 0} {h₂ : vec3 x₂ y₂ z₂ ≠ 0}
    (h : ∀ a : Dˣ, (a : D) * x₂ ≠ x₁ ∨ (a : D) * y₂ ≠ y₁ ∨ (a : D) * z₂ ≠ z₁) :
    Projectivization.mk D (vec3 x₁ y₁ z₁) h₁ ≠ Projectivization.mk D (vec3 x₂ y₂ z₂) h₂ := by
  intro heq
  rw [Projectivization.mk_eq_mk_iff] at heq
  obtain ⟨a, ha⟩ := heq
  rcases h a with hx | hy | hz
  · exact hx (by simpa [Units.smul_def] using congrFun ha 0)
  · exact hy (by simpa [Units.smul_def] using congrFun ha 1)
  · exact hz (by simpa [Units.smul_def] using congrFun ha 2)

private lemma pt0_ne_pt1 : (pt0 : ℙ D (Fin 3 → D)) ≠ pt1 :=
  pt_mk_ne_of_coords fun a => Or.inl (by simp)

private lemma pt0_ne_pt2 : (pt0 : ℙ D (Fin 3 → D)) ≠ pt2 :=
  pt_mk_ne_of_coords fun a => Or.inl (by simp)

private lemma pt1_ne_pt2 : (pt1 : ℙ D (Fin 3 → D)) ≠ pt2 :=
  pt_mk_ne_of_coords fun a => Or.inr (Or.inl (by simp))

private lemma pt2_ne_pt3 : (pt2 : ℙ D (Fin 3 → D)) ≠ pt3 :=
  pt_mk_ne_of_coords fun a => Or.inl (by simp [Units.ne_zero])

private lemma pt0_ne_pt3 : (pt0 : ℙ D (Fin 3 → D)) ≠ pt3 :=
  pt_mk_ne_of_coords fun a => Or.inr (Or.inl (by simp [Units.ne_zero]))

private lemma pt2_ne_ptE : (pt2 : ℙ D (Fin 3 → D)) ≠ ptE :=
  pt_mk_ne_of_coords fun a => Or.inl (by simp [Units.ne_zero])

/-- Helper: a vector `w` lies in `p.submodule ⊔ q.submodule` iff it is a linear combination of
representatives of `p` and `q`. -/
private lemma mem_lineOf_iff_exists_comb {u v w : Fin 3 → D} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (hne : Projectivization.mk D u hu ≠ Projectivization.mk D v hv) :
    Projectivization.mk D w hw ∈ linePoints (lineOf hne) ↔ ∃ a b : D, w = a • u + b • v := by
  rw [mem_linePoints_mk]
  change w ∈ (Projectivization.mk D u hu).submodule ⊔ (Projectivization.mk D v hv).submodule ↔ _
  rw [Projectivization.submodule_mk, Projectivization.submodule_mk, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, y, hy, hxy⟩
    rw [Submodule.mem_span_singleton] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a, b, hxy.symm⟩
  · rintro ⟨a, b, rfl⟩
    exact ⟨a • u, Submodule.smul_mem _ _ (Submodule.subset_span rfl),
      b • v, Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩

/-- Any collineation can be normalized by a `PGL₃(D)` element to fix `pt0, pt1, pt2, pt3`. -/
private lemma exists_pgl3_fix_frame {g : Equiv.Perm (ℙ D (Fin 3 → D))} (hg : IsCollineation g) :
    ∃ h : Equiv.Perm (ℙ D (Fin 3 → D)), IsPGL3 h ∧
      h pt0 = g pt0 ∧ h pt1 = g pt1 ∧ h pt2 = g pt2 ∧ h pt3 = g pt3 := by
  set v₀ := (g pt0).rep
  set v₁ := (g pt1).rep
  set v₂ := (g pt2).rep
  set v₃ := (g pt3).rep
  have hv₀ : v₀ ≠ 0 := (g pt0).rep_nonzero
  have hv₁ : v₁ ≠ 0 := (g pt1).rep_nonzero
  have hv₂ : v₂ ≠ 0 := (g pt2).rep_nonzero
  -- No 3 of `g pt0, g pt1, g pt2, g pt3` are collinear, so `v₀, v₁, v₂` are linearly independent
  have hnot_mem : ∀ (p q r : ℙ D (Fin 3 → D)) (hpq : p ≠ q),
      r ∉ linePoints (lineOf hpq) → g r ∉ linePoints (lineOf (g.injective.ne hpq)) := by
    intro p q r hpq hnr hmem
    rw [← isCollineation_map_lineOf hg hpq] at hmem
    obtain ⟨s, hs, hsg⟩ := hmem
    exact hnr (g.injective hsg ▸ hs)
  have h2_not_01 : g pt2 ∉ linePoints (lineOf (g.injective.ne pt0_ne_pt1)) := by
    refine hnot_mem pt0 pt1 pt2 pt0_ne_pt1 ?_
    rw [mem_lineOf_iff_exists_comb]
    rintro ⟨a, b, h⟩
    have h2 := congrFun h 2
    simp at h2
  have h3_not_01 : g pt3 ∉ linePoints (lineOf (g.injective.ne pt0_ne_pt1)) := by
    refine hnot_mem pt0 pt1 pt3 pt0_ne_pt1 ?_
    rw [mem_lineOf_iff_exists_comb]
    rintro ⟨a, b, h⟩
    have h2 := congrFun h 2
    simp at h2
  have h3_not_02 : g pt3 ∉ linePoints (lineOf (g.injective.ne pt0_ne_pt2)) := by
    refine hnot_mem pt0 pt2 pt3 pt0_ne_pt2 ?_
    rw [mem_lineOf_iff_exists_comb]
    rintro ⟨a, b, h⟩
    have h1 := congrFun h 1
    simp at h1
  have h3_not_12 : g pt3 ∉ linePoints (lineOf (g.injective.ne pt1_ne_pt2)) := by
    refine hnot_mem pt1 pt2 pt3 pt1_ne_pt2 ?_
    rw [mem_lineOf_iff_exists_comb]
    rintro ⟨a, b, h⟩
    have h0 := congrFun h 0
    simp at h0
  have hli : LinearIndependent D (![v₀, v₁, v₂] : Fin 3 → Fin 3 → D) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • v₀ + c 1 • v₁ + c 2 • v₂ = 0 := by
      simpa [Fin.sum_univ_three] using hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hmem : v₂ ∈ (g pt0).submodule ⊔ (g pt1).submodule := by
        have hcomb : v₂ = (-(c 2)⁻¹ * c 0) • v₀ + (-(c 2)⁻¹ * c 1) • v₁ := by
          have := congrArg (fun x => (c 2)⁻¹ • x) hc'
          simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ h2, one_smul] at this
          rw [neg_mul, neg_mul, neg_smul, neg_smul, ← neg_add]
          exact eq_neg_of_add_eq_zero_right this
        rw [hcomb, Projectivization.submodule_eq, Projectivization.submodule_eq]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
          (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      apply h2_not_01
      rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
      exact hmem
    rw [hc2, zero_smul, add_zero] at hc'
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hcomb : v₁ = (-(c 1)⁻¹ * c 0) • v₀ := by
        have := congrArg (fun x => (c 1)⁻¹ • x) hc'
        simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ h1, one_smul] at this
        rw [neg_mul, neg_smul]
        exact eq_neg_of_add_eq_zero_right this
      have hne01 : g pt0 ≠ g pt1 := g.injective.ne pt0_ne_pt1
      apply hne01
      rw [← Projectivization.mk_rep (g pt0), ← Projectivization.mk_rep (g pt1)]
      rw [Projectivization.mk_eq_mk_iff']
      have hne0 : -(c 1)⁻¹ * c 0 ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hcomb; exact hv₁ hcomb
      exact ⟨(-(c 1)⁻¹ * c 0)⁻¹, by change (-(c 1)⁻¹ * c 0)⁻¹ • v₁ = v₀; rw [hcomb, smul_smul, inv_mul_cancel₀ hne0, one_smul]⟩
    rw [hc1, zero_smul, add_zero] at hc'
    have hc0 : c 0 = 0 := (smul_eq_zero.mp hc').resolve_right hv₀
    intro i; fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) D (Fin 3 → D) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  let c₀ := b.repr v₃ 0
  let c₁ := b.repr v₃ 1
  let c₂ := b.repr v₃ 2
  have hv₃_eq : v₃ = c₀ • v₀ + c₁ • v₁ + c₂ • v₂ := by
    have := (b.sum_repr v₃).symm
    simpa [Fin.sum_univ_three, b, c₀, c₁, c₂] using this
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    rw [h0, zero_smul, zero_add] at hv₃_eq
    apply h3_not_12
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    change v₃ ∈ (g pt1).submodule ⊔ (g pt2).submodule
    rw [hv₃_eq, Projectivization.submodule_eq, Projectivization.submodule_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hc₁ : c₁ ≠ 0 := by
    intro h1
    rw [h1, zero_smul, add_zero] at hv₃_eq
    apply h3_not_02
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    change v₃ ∈ (g pt0).submodule ⊔ (g pt2).submodule
    rw [hv₃_eq, Projectivization.submodule_eq, Projectivization.submodule_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  have hc₂ : c₂ ≠ 0 := by
    intro h2
    rw [h2, zero_smul, add_zero] at hv₃_eq
    apply h3_not_01
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    change v₃ ∈ (g pt0).submodule ⊔ (g pt1).submodule
    rw [hv₃_eq, Projectivization.submodule_eq, Projectivization.submodule_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
  -- Build the D-linear automorphism `T` sending `e_i ↦ c_i • v_i`
  let f : Fin 3 → Fin 3 → D := ![c₀ • v₀, c₁ • v₁, c₂ • v₂]
  have hf_li : LinearIndependent D f := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have ha' : (a 0 * c₀) • v₀ + (a 1 * c₁) • v₁ + (a 2 * c₂) • v₂ = 0 := by
      simpa [Fin.sum_univ_three, f, smul_smul] using ha
    have h' : ∑ i : Fin 3, (![a 0 * c₀, a 1 * c₁, a 2 * c₂] i) • (![v₀, v₁, v₂] i) = 0 := by
      simpa [Fin.sum_univ_three] using ha'
    have h0 := Fintype.linearIndependent_iff.mp hli _ h'
    intro i; fin_cases i
    · exact (mul_eq_zero.mp (by simpa using h0 0)).resolve_right hc₀
    · exact (mul_eq_zero.mp (by simpa using h0 1)).resolve_right hc₁
    · exact (mul_eq_zero.mp (by simpa using h0 2)).resolve_right hc₂
  let b' : Module.Basis (Fin 3) D (Fin 3 → D) :=
    basisOfLinearIndependentOfCardEqFinrank hf_li (by simp)
  let T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D) := (Pi.basisFun D (Fin 3)).equiv b' (Equiv.refl (Fin 3))
  have hT_vec : ∀ x y z : D, T (vec3 x y z) = x • (c₀ • v₀) + y • (c₁ • v₁) + z • (c₂ • v₂) := by
    intro x y z
    have hdec : vec3 x y z = x • Pi.basisFun D (Fin 3) 0 + y • Pi.basisFun D (Fin 3) 1 +
        z • Pi.basisFun D (Fin 3) 2 := by
      ext i; fin_cases i <;> simp [Pi.basisFun_apply]
    rw [hdec, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [T, Module.Basis.equiv_apply, Equiv.refl_apply, b', coe_basisOfLinearIndependentOfCardEqFinrank, f]
    rfl
  let h : Equiv.Perm (ℙ D (Fin 3 → D)) :=
    { toFun := Projectivization.map T.toLinearMap T.injective
      invFun := Projectivization.map T.symm.toLinearMap T.symm.injective
      left_inv := fun p => by
        rw [← Function.comp_apply (f := Projectivization.map T.symm.toLinearMap T.symm.injective),
          ← Projectivization.map_comp]
        have : T.symm.toLinearMap.comp T.toLinearMap = LinearMap.id := by ext; simp
        simp [this, Projectivization.map_id]
      right_inv := fun p => by
        rw [← Function.comp_apply (f := Projectivization.map T.toLinearMap T.injective),
          ← Projectivization.map_comp]
        have : T.toLinearMap.comp T.symm.toLinearMap = LinearMap.id := by ext; simp
        simp [this, Projectivization.map_id] }
  refine ⟨h, ⟨T, fun _ => rfl⟩, ?_, ?_, ?_, ?_⟩
  · change Projectivization.map T.toLinearMap T.injective pt0 = g pt0
    rw [Projectivization.map_mk, ← Projectivization.mk_rep (g pt0), Projectivization.mk_eq_mk_iff']
    refine ⟨c₀, ?_⟩
    change c₀ • v₀ = T (vec3 1 0 0)
    rw [hT_vec]; simp
  · change Projectivization.map T.toLinearMap T.injective pt1 = g pt1
    rw [Projectivization.map_mk, ← Projectivization.mk_rep (g pt1), Projectivization.mk_eq_mk_iff']
    refine ⟨c₁, ?_⟩
    change c₁ • v₁ = T (vec3 0 1 0)
    rw [hT_vec]; simp
  · change Projectivization.map T.toLinearMap T.injective pt2 = g pt2
    rw [Projectivization.map_mk, ← Projectivization.mk_rep (g pt2), Projectivization.mk_eq_mk_iff']
    refine ⟨c₂, ?_⟩
    change c₂ • v₂ = T (vec3 0 0 1)
    rw [hT_vec]; simp
  · change Projectivization.map T.toLinearMap T.injective pt3 = g pt3
    rw [Projectivization.map_mk, ← Projectivization.mk_rep (g pt3), Projectivization.mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    change (1 : D) • v₃ = T (vec3 1 1 1)
    rw [hT_vec, one_smul, one_smul, one_smul, one_smul, hv₃_eq]

/-- A collineation fixing `pt0, pt1, pt2, pt3` is coordinatewise application of a ring
automorphism `σ : D ≃+* D`. -/
private lemma collineation_fix_frame_eq_aut {g : Equiv.Perm (ℙ D (Fin 3 → D))}
    (hg : IsCollineation g)
    (h0 : g pt0 = pt0) (h1 : g pt1 = pt1) (h2 : g pt2 = pt2) (h3 : g pt3 = pt3) :
    ∃ σ : D ≃+* D, ∀ (x y z : D) (h : vec3 x y z ≠ 0),
      g (Projectivization.mk D (vec3 x y z) h) =
        Projectivization.mk D (vec3 (σ x) (σ y) (σ z)) (fun hz => h (by
          ext i; fin_cases i
          · exact σ.injective (by simpa using congrFun hz 0)
          · exact σ.injective (by simpa using congrFun hz 1)
          · exact σ.injective (by simpa using congrFun hz 2))) := by
  -- Helper: `[x, y, z]` lies on `lineOf pt0 pt1` iff `z = 0`
  have mem_L01 : ∀ (x y z : D) (h : vec3 x y z ≠ 0),
      Projectivization.mk D (vec3 x y z) h ∈ linePoints (lineOf pt0_ne_pt1) ↔ z = 0 := by
    intro x y z h
    rw [mem_lineOf_iff_exists_comb]
    constructor
    · rintro ⟨a, b, hab⟩; simpa using congrFun hab 2
    · intro hz; refine ⟨x, y, ?_⟩; ext i; fin_cases i <;> simp [hz]
  have mem_L02 : ∀ (x y z : D) (h : vec3 x y z ≠ 0),
      Projectivization.mk D (vec3 x y z) h ∈ linePoints (lineOf pt0_ne_pt2) ↔ y = 0 := by
    intro x y z h
    rw [mem_lineOf_iff_exists_comb]
    constructor
    · rintro ⟨a, b, hab⟩; simpa using congrFun hab 1
    · intro hy; refine ⟨x, z, ?_⟩; ext i; fin_cases i <;> simp [hy]
  have mem_L12 : ∀ (x y z : D) (h : vec3 x y z ≠ 0),
      Projectivization.mk D (vec3 x y z) h ∈ linePoints (lineOf pt1_ne_pt2) ↔ x = 0 := by
    intro x y z h
    rw [mem_lineOf_iff_exists_comb]
    constructor
    · rintro ⟨a, b, hab⟩; simpa using congrFun hab 0
    · intro hx; refine ⟨y, z, ?_⟩; ext i; fin_cases i <;> simp [hx]
  have mem_L03 : ∀ (x y z : D) (h : vec3 x y z ≠ 0),
      Projectivization.mk D (vec3 x y z) h ∈ linePoints (lineOf pt0_ne_pt3) ↔ y = z := by
    intro x y z h
    rw [mem_lineOf_iff_exists_comb]
    constructor
    · rintro ⟨a, b, hab⟩
      have h1' := congrFun hab 1
      have h2' := congrFun hab 2
      simp at h1' h2'
      rw [h1', h2']
    · intro hyz; refine ⟨x - y, y, ?_⟩; ext i; fin_cases i <;> simp [hyz]
  have mem_L2E : ∀ (x y z : D) (h : vec3 x y z ≠ 0),
      Projectivization.mk D (vec3 x y z) h ∈ linePoints (lineOf pt2_ne_ptE) ↔ x = y := by
    intro x y z h
    rw [mem_lineOf_iff_exists_comb]
    constructor
    · rintro ⟨a, b, hab⟩
      have h0' := congrFun hab 0
      have h1' := congrFun hab 1
      simp at h0' h1'
      rw [h0', h1']
    · intro hxy; refine ⟨z, x, ?_⟩; ext i; fin_cases i <;> simp [hxy]
  -- `g` preserves `L01`, `L02`, `L12`, `L03`, `L23`, `ptE`, `L2E`
  have hg_L01 : ∀ p, p ∈ linePoints (lineOf pt0_ne_pt1) → g p ∈ linePoints (lineOf pt0_ne_pt1) := by
    intro p hp
    have := isCollineation_mem_lineOf hg pt0_ne_pt1 hp
    simpa [h0, h1] using this
  have hg_L02 : ∀ p, p ∈ linePoints (lineOf pt0_ne_pt2) → g p ∈ linePoints (lineOf pt0_ne_pt2) := by
    intro p hp
    have := isCollineation_mem_lineOf hg pt0_ne_pt2 hp
    simpa [h0, h2] using this
  have hg_L12 : ∀ p, p ∈ linePoints (lineOf pt1_ne_pt2) → g p ∈ linePoints (lineOf pt1_ne_pt2) := by
    intro p hp
    have := isCollineation_mem_lineOf hg pt1_ne_pt2 hp
    simpa [h1, h2] using this
  have hg_L03 : ∀ p, p ∈ linePoints (lineOf pt0_ne_pt3) → g p ∈ linePoints (lineOf pt0_ne_pt3) := by
    intro p hp
    have := isCollineation_mem_lineOf hg pt0_ne_pt3 hp
    simpa [h0, h3] using this
  have hg_L23 : ∀ p, p ∈ linePoints (lineOf pt2_ne_pt3) → g p ∈ linePoints (lineOf pt2_ne_pt3) := by
    intro p hp
    have := isCollineation_mem_lineOf hg pt2_ne_pt3 hp
    simpa [h2, h3] using this
  have hE : g ptE = ptE := by
    have hneL : lineOf (pt0_ne_pt1 (D := D)) ≠ lineOf (pt2_ne_pt3 (D := D)) := by
      intro heq
      have h2m : pt2 ∈ linePoints (lineOf pt0_ne_pt1) := heq ▸ left_mem_lineOf pt2_ne_pt3
      rw [mem_L01] at h2m
      exact (one_ne_zero (α := D)) h2m
    have hE1 : (ptE : ℙ D (Fin 3 → D)) ∈ linePoints (lineOf pt0_ne_pt1) := (mem_L01 1 1 0 _).mpr rfl
    have hE2 : (ptE : ℙ D (Fin 3 → D)) ∈ linePoints (lineOf pt2_ne_pt3) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨-1, 1, by ext i; fin_cases i <;> simp⟩
    have hgE1 : g ptE ∈ linePoints (lineOf pt0_ne_pt1) := hg_L01 ptE hE1
    have hgE2 : g ptE ∈ linePoints (lineOf pt2_ne_pt3) := hg_L23 ptE hE2
    exact (eq_interOf_of_mem hneL hgE1 hgE2).trans (eq_interOf_of_mem hneL hE1 hE2).symm
  have hg_L2E : ∀ p, p ∈ linePoints (lineOf pt2_ne_ptE) → g p ∈ linePoints (lineOf pt2_ne_ptE) := by
    intro p hp
    have := isCollineation_mem_lineOf hg pt2_ne_ptE hp
    simpa [h2, hE] using this
  -- Helper: any point on `L01` distinct from `pt0` has the form `[b, 1, 0]`
  have on_L01_ne_pt0 : ∀ p : ℙ D (Fin 3 → D), p ∈ linePoints (lineOf pt0_ne_pt1) → p ≠ pt0 →
      ∃ b : D, p = Projectivization.mk D (vec3 b 1 0) (vec3_ne_zero_of_snd one_ne_zero) := by
    intro p hp hne0
    set w := p.rep
    have hw0 : w ≠ 0 := p.rep_nonzero
    have hw_vec : vec3 (w 0) (w 1) (w 2) = w := by ext i; fin_cases i <;> rfl
    have hmk_eq : Projectivization.mk D (vec3 (w 0) (w 1) (w 2)) (hw_vec.symm ▸ hw0) = p := by
      rw [← Projectivization.mk_rep p]
      congr 1
    have hw2 : w 2 = 0 := (mem_L01 (w 0) (w 1) (w 2) _).mp (hmk_eq.symm ▸ hp)
    have hw1 : w 1 ≠ 0 := by
      intro h1'
      apply hne0
      rw [← hmk_eq, Projectivization.mk_eq_mk_iff']
      have hw0' : w 0 ≠ 0 := fun h0' => hw0 (by ext i; fin_cases i <;> simp [h0', h1', hw2])
      exact ⟨w 0, by ext i; fin_cases i <;> simp [h1', hw2]⟩
    refine ⟨(w 1)⁻¹ * w 0, ?_⟩
    rw [← hmk_eq, Projectivization.mk_eq_mk_iff']
    refine ⟨w 1, ?_⟩
    ext i; fin_cases i
    · simp [← mul_assoc, mul_inv_cancel₀ hw1]
    · simp
    · simp [hw2]
  -- Extract `σ : D → D` from `g [a, 1, 0] = [σ a, 1, 0]`
  have hex_sigma : ∀ a : D, ∃ b : D,
      g (Projectivization.mk D (vec3 a 1 0) (vec3_ne_zero_of_snd one_ne_zero)) =
        Projectivization.mk D (vec3 b 1 0) (vec3_ne_zero_of_snd one_ne_zero) := by
    intro a
    refine on_L01_ne_pt0 _ (hg_L01 _ ((mem_L01 a 1 0 _).mpr rfl)) ?_
    intro heq
    rw [← h0] at heq
    exact pt_mk_ne_of_coords (fun c => Or.inr (Or.inl (by simp))) (g.injective heq)
  choose σfun hσfun using hex_sigma
  have hσ_inj : Function.Injective σfun := by
    intro a₁ a₂ heq
    have h12 : g (Projectivization.mk D (vec3 a₁ 1 0) (vec3_ne_zero_of_snd one_ne_zero)) =
        g (Projectivization.mk D (vec3 a₂ 1 0) (vec3_ne_zero_of_snd one_ne_zero)) := by
      rw [hσfun a₁, hσfun a₂, heq]
    have hmk := g.injective h12
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hc1 : c = 1 := by simpa using congrFun hc 1
    have hc0 := congrFun hc 0
    simpa [hc1] using hc0.symm
  have hσ_surj : Function.Surjective σfun := by
    intro b
    have hsymm := isCollineation_symm hg
    have h0' : g.symm pt0 = pt0 := g.symm_apply_eq.mpr h0.symm
    have h1' : g.symm pt1 = pt1 := g.symm_apply_eq.mpr h1.symm
    have hmem : g.symm (Projectivization.mk D (vec3 b 1 0) (vec3_ne_zero_of_snd one_ne_zero)) ∈
        linePoints (lineOf pt0_ne_pt1) := by
      have := isCollineation_mem_lineOf hsymm pt0_ne_pt1 ((mem_L01 b 1 0 (vec3_ne_zero_of_snd one_ne_zero)).mpr rfl)
      simpa [h0', h1'] using this
    have hne0 : g.symm (Projectivization.mk D (vec3 b 1 0) (vec3_ne_zero_of_snd one_ne_zero)) ≠ pt0 := by
      intro heq
      rw [← h0'] at heq
      exact pt_mk_ne_of_coords (fun c => Or.inr (Or.inl (by simp))) (g.symm.injective heq)
    obtain ⟨a, ha⟩ := on_L01_ne_pt0 _ hmem hne0
    refine ⟨a, ?_⟩
    have hmk : Projectivization.mk D (vec3 (σfun a) 1 0) (vec3_ne_zero_of_snd one_ne_zero) =
        Projectivization.mk D (vec3 b 1 0) (vec3_ne_zero_of_snd one_ne_zero) := by
      rw [← hσfun a, ← ha, g.apply_symm_apply]
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hc1 : c = 1 := by simpa using congrFun hc 1
    simpa [hc1] using (congrFun hc 0).symm
  have hσ0 : σfun 0 = 0 := by
    have hmk : Projectivization.mk D (vec3 (σfun 0) 1 0) (vec3_ne_zero_of_snd one_ne_zero) = pt1 := by
      rw [← hσfun 0]; exact h1
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    simpa using (congrFun hc 0).symm
  have hσ1 : σfun 1 = 1 := by
    have hmk : Projectivization.mk D (vec3 (σfun 1) 1 0) (vec3_ne_zero_of_snd one_ne_zero) = ptE := by
      rw [← hσfun 1]; exact hE
    rw [Projectivization.mk_eq_mk_iff'] at hmk
    obtain ⟨c, hc⟩ := hmk
    have hc1 : c = 1 := by simpa using congrFun hc 1
    simpa [hc1] using (congrFun hc 0).symm
  -- Step A: `g [a, 1, 1] = [σ a, 1, 1]`
  have hg_a11 : ∀ a : D,
      g (Projectivization.mk D (vec3 a 1 1) (vec3_ne_zero_of_thd one_ne_zero)) =
        Projectivization.mk D (vec3 (σfun a) 1 1) (vec3_ne_zero_of_thd one_ne_zero) := by
    intro a
    have hne : pt2 ≠ Projectivization.mk D (vec3 a 1 0) (vec3_ne_zero_of_snd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp))
    have hne' : pt2 ≠ Projectivization.mk D (vec3 (σfun a) 1 0) (vec3_ne_zero_of_snd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp))
    have hneL : lineOf pt0_ne_pt3 ≠ lineOf hne' := by
      intro heq
      have h2m : pt2 ∈ linePoints (lineOf pt0_ne_pt3) := heq ▸ left_mem_lineOf hne'
      rw [mem_L03] at h2m
      exact zero_ne_one h2m
    have hm1 : Projectivization.mk D (vec3 a 1 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt0_ne_pt3) := (mem_L03 a 1 1 _).mpr rfl
    have hm2 : Projectivization.mk D (vec3 a 1 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨1, 1, by ext i; fin_cases i <;> simp⟩
    have hgm1 : g (Projectivization.mk D (vec3 a 1 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf pt0_ne_pt3) := hg_L03 _ hm1
    have hgm2 : g (Projectivization.mk D (vec3 a 1 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf hne') := by
      have := isCollineation_mem_lineOf hg hne hm2
      simpa [h2, hσfun a] using this
    have ht1 : Projectivization.mk D (vec3 (σfun a) 1 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt0_ne_pt3) := (mem_L03 (σfun a) 1 1 _).mpr rfl
    have ht2 : Projectivization.mk D (vec3 (σfun a) 1 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne') := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨1, 1, by ext i; fin_cases i <;> simp⟩
    exact (eq_interOf_of_mem hneL hgm1 hgm2).trans (eq_interOf_of_mem hneL ht1 ht2).symm
  -- Step B: `g [a, 0, 1] = [σ a, 0, 1]`
  have hg_a01 : ∀ a : D,
      g (Projectivization.mk D (vec3 a 0 1) (vec3_ne_zero_of_thd one_ne_zero)) =
        Projectivization.mk D (vec3 (σfun a) 0 1) (vec3_ne_zero_of_thd one_ne_zero) := by
    intro a
    have hne : pt1 ≠ Projectivization.mk D (vec3 a 1 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hne' : pt1 ≠ Projectivization.mk D (vec3 (σfun a) 1 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hneL : lineOf pt0_ne_pt2 ≠ lineOf hne' := by
      intro heq
      have h1m : pt1 ∈ linePoints (lineOf pt0_ne_pt2) := heq ▸ left_mem_lineOf hne'
      rw [mem_L02] at h1m
      exact one_ne_zero h1m
    have hm1 : Projectivization.mk D (vec3 a 0 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt0_ne_pt2) := (mem_L02 a 0 1 _).mpr rfl
    have hm2 : Projectivization.mk D (vec3 a 0 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨-1, 1, by ext i; fin_cases i <;> simp⟩
    have hgm1 := hg_L02 _ hm1
    have hgm2 : g (Projectivization.mk D (vec3 a 0 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf hne') := by
      have := isCollineation_mem_lineOf hg hne hm2
      simpa [h1, hg_a11 a] using this
    have ht1 : Projectivization.mk D (vec3 (σfun a) 0 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt0_ne_pt2) := (mem_L02 (σfun a) 0 1 _).mpr rfl
    have ht2 : Projectivization.mk D (vec3 (σfun a) 0 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne') := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨-1, 1, by ext i; fin_cases i <;> simp⟩
    exact (eq_interOf_of_mem hneL hgm1 hgm2).trans (eq_interOf_of_mem hneL ht1 ht2).symm
  -- Step C: `g [a, a, 1] = [σ a, σ a, 1]`
  have hg_aa1 : ∀ a : D,
      g (Projectivization.mk D (vec3 a a 1) (vec3_ne_zero_of_thd one_ne_zero)) =
        Projectivization.mk D (vec3 (σfun a) (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) := by
    intro a
    have hne : pt1 ≠ Projectivization.mk D (vec3 a 0 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hne' : pt1 ≠ Projectivization.mk D (vec3 (σfun a) 0 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hneL : lineOf pt2_ne_ptE ≠ lineOf hne' := by
      intro heq
      have h1m : pt1 ∈ linePoints (lineOf pt2_ne_ptE) := heq ▸ left_mem_lineOf hne'
      rw [mem_L2E] at h1m
      exact zero_ne_one h1m
    have hm1 : Projectivization.mk D (vec3 a a 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt2_ne_ptE) := (mem_L2E a a 1 _).mpr rfl
    have hm2 : Projectivization.mk D (vec3 a a 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨a, 1, by ext i; fin_cases i <;> simp⟩
    have hgm1 := hg_L2E _ hm1
    have hgm2 : g (Projectivization.mk D (vec3 a a 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf hne') := by
      have := isCollineation_mem_lineOf hg hne hm2
      simpa [h1, hg_a01 a] using this
    have ht1 : Projectivization.mk D (vec3 (σfun a) (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt2_ne_ptE) := (mem_L2E (σfun a) (σfun a) 1 _).mpr rfl
    have ht2 : Projectivization.mk D (vec3 (σfun a) (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne') := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨σfun a, 1, by ext i; fin_cases i <;> simp⟩
    exact (eq_interOf_of_mem hneL hgm1 hgm2).trans (eq_interOf_of_mem hneL ht1 ht2).symm
  -- Step D: `g [0, a, 1] = [0, σ a, 1]`
  have hg_0a1 : ∀ a : D,
      g (Projectivization.mk D (vec3 0 a 1) (vec3_ne_zero_of_thd one_ne_zero)) =
        Projectivization.mk D (vec3 0 (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) := by
    intro a
    have hne : pt0 ≠ Projectivization.mk D (vec3 a a 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hne' : pt0 ≠ Projectivization.mk D (vec3 (σfun a) (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hneL : lineOf pt1_ne_pt2 ≠ lineOf hne' := by
      intro heq
      have h0m : pt0 ∈ linePoints (lineOf pt1_ne_pt2) := heq ▸ left_mem_lineOf hne'
      rw [mem_L12] at h0m
      exact one_ne_zero h0m
    have hm1 : Projectivization.mk D (vec3 0 a 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt1_ne_pt2) := (mem_L12 0 a 1 _).mpr rfl
    have hm2 : Projectivization.mk D (vec3 0 a 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨-a, 1, by ext i; fin_cases i <;> simp⟩
    have hgm1 := hg_L12 _ hm1
    have hgm2 : g (Projectivization.mk D (vec3 0 a 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf hne') := by
      have := isCollineation_mem_lineOf hg hne hm2
      simpa [h0, hg_aa1 a] using this
    have ht1 : Projectivization.mk D (vec3 0 (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf pt1_ne_pt2) := (mem_L12 0 (σfun a) 1 _).mpr rfl
    have ht2 : Projectivization.mk D (vec3 0 (σfun a) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne') := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨-σfun a, 1, by ext i; fin_cases i <;> simp⟩
    exact (eq_interOf_of_mem hneL hgm1 hgm2).trans (eq_interOf_of_mem hneL ht1 ht2).symm
  -- Step E: `g [x, y, 1] = [σ x, σ y, 1]`
  have hg_xy1 : ∀ x y : D,
      g (Projectivization.mk D (vec3 x y 1) (vec3_ne_zero_of_thd one_ne_zero)) =
        Projectivization.mk D (vec3 (σfun x) (σfun y) 1) (vec3_ne_zero_of_thd one_ne_zero) := by
    intro x y
    have hne1 : pt1 ≠ Projectivization.mk D (vec3 x 0 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hne1' : pt1 ≠ Projectivization.mk D (vec3 (σfun x) 0 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hne0 : pt0 ≠ Projectivization.mk D (vec3 0 y 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hne0' : pt0 ≠ Projectivization.mk D (vec3 0 (σfun y) 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inr (Or.inr (by simp [Units.ne_zero]))
    have hneL : lineOf hne1' ≠ lineOf hne0' := by
      intro heq
      have h0m : pt0 ∈ linePoints (lineOf hne1') := heq ▸ left_mem_lineOf hne0'
      rw [mem_lineOf_iff_exists_comb] at h0m
      obtain ⟨a, b, hab⟩ := h0m
      have h2' := congrFun hab 2
      have h0' := congrFun hab 0
      simp at h2' h0'
      rw [← h2', zero_mul] at h0'
      exact one_ne_zero h0'
    have hm1 : Projectivization.mk D (vec3 x y 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne1) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨y, 1, by ext i; fin_cases i <;> simp⟩
    have hm0 : Projectivization.mk D (vec3 x y 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne0) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨x, 1, by ext i; fin_cases i <;> simp⟩
    have hgm1 : g (Projectivization.mk D (vec3 x y 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf hne1') := by
      have := isCollineation_mem_lineOf hg hne1 hm1
      simpa [h1, hg_a01 x] using this
    have hgm0 : g (Projectivization.mk D (vec3 x y 1) (vec3_ne_zero_of_thd one_ne_zero)) ∈
        linePoints (lineOf hne0') := by
      have := isCollineation_mem_lineOf hg hne0 hm0
      simpa [h0, hg_0a1 y] using this
    have ht1 : Projectivization.mk D (vec3 (σfun x) (σfun y) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne1') := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨σfun y, 1, by ext i; fin_cases i <;> simp⟩
    have ht0 : Projectivization.mk D (vec3 (σfun x) (σfun y) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne0') := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨σfun x, 1, by ext i; fin_cases i <;> simp⟩
    exact (eq_interOf_of_mem hneL hgm1 hgm0).trans (eq_interOf_of_mem hneL ht1 ht0).symm
  -- Step F: Multiplicativity `σ (a * b) = σ a * σ b`
  have hσ_mul : ∀ a b : D, σfun (a * b) = σfun a * σfun b := by
    intro a b
    have hne : pt2 ≠ Projectivization.mk D (vec3 1 b 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inl (by simp [Units.ne_zero])
    have hne' : pt2 ≠ Projectivization.mk D (vec3 1 (σfun b) 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inl (by simp [Units.ne_zero])
    have hmem : Projectivization.mk D (vec3 a (a * b) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨1 - a, a, by ext i; fin_cases i <;> simp⟩
    have hgmem : Projectivization.mk D (vec3 (σfun a) (σfun (a * b)) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne') := by
      have := isCollineation_mem_lineOf hg hne hmem
      simpa [h2, hg_xy1, hσ1] using this
    rw [mem_lineOf_iff_exists_comb] at hgmem
    obtain ⟨u, v, huv⟩ := hgmem
    have hv : v = σfun a := by simpa using (congrFun huv 0).symm
    have hy := congrFun huv 1
    simpa [hv] using hy
  -- Step G: Additivity `σ (a + b) = σ a + σ b`
  have hσ_add : ∀ a b : D, σfun (a + b) = σfun a + σfun b := by
    intro a b
    have hne : ptE ≠ Projectivization.mk D (vec3 0 b 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inl (by simp)
    have hne' : ptE ≠ Projectivization.mk D (vec3 0 (σfun b) 1) (vec3_ne_zero_of_thd one_ne_zero) :=
      pt_mk_ne_of_coords fun c => Or.inl (by simp)
    have hmem : Projectivization.mk D (vec3 a (a + b) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne) := by
      rw [mem_lineOf_iff_exists_comb]
      exact ⟨a, 1, by ext i; fin_cases i <;> simp⟩
    have hgmem : Projectivization.mk D (vec3 (σfun a) (σfun (a + b)) 1) (vec3_ne_zero_of_thd one_ne_zero) ∈
        linePoints (lineOf hne') := by
      have := isCollineation_mem_lineOf hg hne hmem
      simpa [hE, hg_xy1, hσ0] using this
    rw [mem_lineOf_iff_exists_comb] at hgmem
    obtain ⟨u, v, huv⟩ := hgmem
    have hu : u = σfun a := by simpa using (congrFun huv 0).symm
    have hv : v = 1 := by simpa using (congrFun huv 2).symm
    have hy := congrFun huv 1
    simpa [hu, hv] using hy
  -- Assemble `σ : D ≃+* D`
  let σhom : D →+* D :=
    { toFun := σfun
      map_one' := hσ1
      map_mul' := hσ_mul
      map_zero' := hσ0
      map_add' := hσ_add }
  let σ : D ≃+* D := RingEquiv.ofBijective σhom ⟨hσ_inj, hσ_surj⟩
  refine ⟨σ, ?_⟩
  intro x y z h
  by_cases hz : z ≠ 0
  · have hscale : Projectivization.mk D (vec3 x y z) h =
        Projectivization.mk D (vec3 (z⁻¹ * x) (z⁻¹ * y) 1) (vec3_ne_zero_of_thd one_ne_zero) := by
      rw [Projectivization.mk_eq_mk_iff']
      exact ⟨z, by ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hz]⟩
    rw [hscale, hg_xy1, Projectivization.mk_eq_mk_iff']
    refine ⟨(σ z)⁻¹, ?_⟩
    ext i; fin_cases i
    · change (σ z)⁻¹ * σ x = σ (z⁻¹ * x); rw [map_mul, map_inv₀]
    · change (σ z)⁻¹ * σ y = σ (z⁻¹ * y); rw [map_mul, map_inv₀]
    · change (σ z)⁻¹ * σ z = 1; exact inv_mul_cancel₀ (fun h0' => hz (σ.injective (h0'.trans (map_zero σ).symm)))
  · have hz' : z = 0 := not_ne_iff.mp hz
    subst hz'
    by_cases hy : y ≠ 0
    · have hscale : Projectivization.mk D (vec3 x y 0) h =
          Projectivization.mk D (vec3 (y⁻¹ * x) 1 0) (vec3_ne_zero_of_snd one_ne_zero) := by
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨y, by ext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hy]⟩
      rw [hscale, hσfun, Projectivization.mk_eq_mk_iff']
      refine ⟨(σ y)⁻¹, ?_⟩
      ext i; fin_cases i
      · change (σ y)⁻¹ * σ x = σ (y⁻¹ * x); rw [map_mul, map_inv₀]
      · change (σ y)⁻¹ * σ y = 1; exact inv_mul_cancel₀ (fun h0' => hy (σ.injective (h0'.trans (map_zero σ).symm)))
      · change (σ y)⁻¹ * σ 0 = 0; simp
    · have hy' : y = 0 := not_ne_iff.mp hy
      subst hy'
      have hx : x ≠ 0 := fun hx0 => h (by ext i; fin_cases i <;> simp [hx0])
      have hscale : Projectivization.mk D (vec3 x 0 0) h = pt0 := by
        rw [Projectivization.mk_eq_mk_iff']
        exact ⟨x, by ext i; fin_cases i <;> simp⟩
      rw [hscale, h0, Projectivization.mk_eq_mk_iff']
      refine ⟨(σ x)⁻¹, ?_⟩
      ext i; fin_cases i
      · change (σ x)⁻¹ * σ x = 1; exact inv_mul_cancel₀ (fun h0' => hx (σ.injective (h0'.trans (map_zero σ).symm)))
      · change (σ x)⁻¹ * σ 0 = 0; simp
      · change (σ x)⁻¹ * σ 0 = 0; simp

/-- Part 2: Fundamental Theorem of Projective Geometry: `Aut(ℙ²(D)) = PΓL₃(D)`. -/
private lemma isCollineation_iff_isPΓL3 (g : Equiv.Perm (ℙ D (Fin 3 → D))) :
    IsCollineation g ↔ IsPΓL3 g := by
  refine ⟨?_, isCollineation_of_isPΓL3⟩
  intro hg
  obtain ⟨h, ⟨T, hT⟩, h0, h1, h2, h3⟩ := exists_pgl3_fix_frame hg
  have hh_coll : IsCollineation h := isCollineation_of_isPGL3 ⟨T, hT⟩
  let g' : Equiv.Perm (ℙ D (Fin 3 → D)) := g.trans h.symm
  have hg'_coll : IsCollineation g' := isCollineation_trans hg (isCollineation_symm hh_coll)
  have hg'0 : g' pt0 = pt0 := by change h.symm (g pt0) = pt0; rw [← h0, h.symm_apply_apply]
  have hg'1 : g' pt1 = pt1 := by change h.symm (g pt1) = pt1; rw [← h1, h.symm_apply_apply]
  have hg'2 : g' pt2 = pt2 := by change h.symm (g pt2) = pt2; rw [← h2, h.symm_apply_apply]
  have hg'3 : g' pt3 = pt3 := by change h.symm (g pt3) = pt3; rw [← h3, h.symm_apply_apply]
  obtain ⟨σ, hσ⟩ := collineation_fix_frame_eq_aut hg'_coll hg'0 hg'1 hg'2 hg'3
  let S₀ : (Fin 3 → D) →ₛₗ[σ.toRingHom] (Fin 3 → D) :=
    { toFun := fun v i => σ (v i)
      map_add' := fun u v => by ext i; exact map_add σ (u i) (v i)
      map_smul' := fun a v => by ext i; exact map_mul σ a (v i) }
  have hS₀_bij : Function.Bijective S₀ := by
    constructor
    · intro u v huv; ext i; exact σ.injective (congrFun huv i)
    · intro w; refine ⟨fun i => σ.symm (w i), ?_⟩; ext i; exact σ.apply_symm_apply (w i)
  let S : (Fin 3 → D) →ₛₗ[σ.toRingHom] (Fin 3 → D) := T.toLinearMap.comp S₀
  have hS_bij : Function.Bijective S := T.bijective.comp hS₀_bij
  refine ⟨σ, S, hS_bij, fun p => ?_⟩
  refine Projectivization.ind (fun v hv => ?_) p
  have hv_eq : vec3 (v 0) (v 1) (v 2) = v := by ext i; fin_cases i <;> rfl
  have hgp : g (Projectivization.mk D v hv) = h (g' (Projectivization.mk D v hv)) := by
    change g _ = h (h.symm (g _)); rw [h.apply_symm_apply]
  rw [hgp]
  have hg'v : g' (Projectivization.mk D v hv) =
      Projectivization.map S₀ hS₀_bij.1 (Projectivization.mk D v hv) := by
    have h1' := hσ (v 0) (v 1) (v 2) (hv_eq.symm ▸ hv)
    have hmk_v : Projectivization.mk D (vec3 (v 0) (v 1) (v 2)) (hv_eq.symm ▸ hv) =
        Projectivization.mk D v hv := by congr 1
    rw [hmk_v] at h1'
    rw [h1', Projectivization.map_mk]
    congr 1; ext i; fin_cases i <;> rfl
  rw [hg'v, hT, ← Function.comp_apply (f := Projectivization.map T.toLinearMap T.injective),
    ← Projectivization.map_comp]

/-- If a `σ`-semilinear bijection `T` on a `D`-module `V` of dimension `≥ 2` stabilizes every
1-dimensional subspace, then `T` is left multiplication by some `c : Dˣ` and `σ a = c * a * c⁻¹`. -/
private lemma semilinear_id_iff_inner {σ : D ≃+* D}
    {V : Type*} [AddCommGroup V] [Module D V] [FiniteDimensional D V]
    (hdim : 2 ≤ Module.finrank D V)
    (T : V →ₛₗ[σ.toRingHom] V) (hT : Function.Bijective T)
    (hid : ∀ v : V, v ≠ 0 → ∃ a : D, T v = a • v) :
    ∃ c : Dˣ, (∀ v : V, T v = (c : D) • v) ∧ (∀ a : D, σ a = (c : D) * a * (c⁻¹ : D)) := by
  let b := Module.finBasis D V
  let e₀ : V := b ⟨0, by omega⟩
  let e₁ : V := b ⟨1, by omega⟩
  have he₀ : e₀ ≠ 0 := b.ne_zero _
  have he₁ : e₁ ≠ 0 := b.ne_zero _
  have hli01 : ∀ x y : D, x • e₀ + y • e₁ = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have h0 := congrArg (b.repr · ⟨0, by omega⟩) hxy
    have h1 := congrArg (b.repr · ⟨1, by omega⟩) hxy
    simp [e₀, e₁] at h0 h1
    exact ⟨h0, h1⟩
  obtain ⟨c₀, hc₀⟩ := hid e₀ he₀
  obtain ⟨c₁, hc₁⟩ := hid e₁ he₁
  have he01 : e₀ + e₁ ≠ 0 := fun h => by
    have := (hli01 1 1 (by simpa using h)).1; exact one_ne_zero this
  obtain ⟨c01, hc01⟩ := hid (e₀ + e₁) he01
  have hc_eq : c₀ = c₁ := by
    have hcomb : (c₀ - c01) • e₀ + (c₁ - c01) • e₁ = 0 := by
      rw [sub_smul, sub_smul]
      have hTadd : c₀ • e₀ + c₁ • e₁ = c01 • e₀ + c01 • e₁ := by
        rw [← hc₀, ← hc₁, ← map_add, hc01, smul_add]
      calc (c₀ • e₀ - c01 • e₀) + (c₁ • e₁ - c01 • e₁)
          = (c₀ • e₀ + c₁ • e₁) - (c01 • e₀ + c01 • e₁) := by abel
        _ = 0 := sub_eq_zero.mpr hTadd
    have ⟨h0', h1'⟩ := hli01 _ _ hcomb
    exact (sub_eq_zero.mp h0').trans (sub_eq_zero.mp h1').symm
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hc₀; exact he₀ ((map_eq_zero_iff T hT.1).mp hc₀)
  let c : Dˣ := Units.mk0 c₀ hc₀_ne
  have hσ_inner : ∀ a : D, σ a = (c : D) * a * (c⁻¹ : D) := by
    intro a
    have hae : a • e₀ + e₁ ≠ 0 := fun h => by
      have := (hli01 a 1 (by simpa using h)).2; exact one_ne_zero this
    obtain ⟨ca, hca⟩ := hid (a • e₀ + e₁) hae
    have hTae : (σ a * c₀) • e₀ + c₀ • e₁ = (ca * a) • e₀ + ca • e₁ := by
      have h1' : T (a • e₀ + e₁) = (σ a * c₀) • e₀ + c₀ • e₁ := by
        rw [map_add, map_smulₛₗ, hc₀, hc₁, ← hc_eq, smul_smul]; rfl
      rw [← h1', hca, smul_add, smul_smul]
    have hcomb : (σ a * c₀ - ca * a) • e₀ + (c₀ - ca) • e₁ = 0 := by
      rw [sub_smul, sub_smul]
      calc ((σ a * c₀) • e₀ - (ca * a) • e₀) + (c₀ • e₁ - ca • e₁)
          = ((σ a * c₀) • e₀ + c₀ • e₁) - ((ca * a) • e₀ + ca • e₁) := by abel
        _ = 0 := sub_eq_zero.mpr hTae
    have ⟨h0', h1'⟩ := hli01 _ _ hcomb
    have hca_eq : ca = c₀ := (sub_eq_zero.mp h1').symm
    rw [hca_eq] at h0'
    have hmul : σ a * c₀ = c₀ * a := sub_eq_zero.mp h0'
    change σ a = c₀ * a * c₀⁻¹
    rw [← hmul, mul_inv_cancel_right₀ hc₀_ne]
  have hTv : ∀ v : V, T v = (c : D) • v := by
    intro v
    by_cases hv : v = 0
    · rw [hv, map_zero, smul_zero]
    · obtain ⟨a, ha⟩ := hid v hv
      by_cases hdep : ∃ t : D, v = t • e₀
      · obtain ⟨t, rfl⟩ := hdep
        have h1' : T (t • e₀) = (σ t * c₀) • e₀ := by
          rw [map_smulₛₗ, hc₀, smul_smul]; rfl
        have h2' : σ t * c₀ = c₀ * t := by
          have := hσ_inner t
          change σ t = c₀ * t * c₀⁻¹ at this
          rw [this, inv_mul_cancel_right₀ hc₀_ne]
        rw [h1', h2', ← smul_smul]; rfl
      · have hve₀ : v + e₀ ≠ 0 := fun h => hdep ⟨-1, by simpa using eq_neg_of_add_eq_zero_left h⟩
        obtain ⟨b', hb'⟩ := hid (v + e₀) hve₀
        have hcomb : (a - b') • v + (c₀ - b') • e₀ = 0 := by
          rw [sub_smul, sub_smul]
          have hTadd : a • v + c₀ • e₀ = b' • v + b' • e₀ := by
            rw [← ha, ← hc₀, ← map_add, hb', smul_add]
          calc (a • v - b' • v) + (c₀ • e₀ - b' • e₀)
              = (a • v + c₀ • e₀) - (b' • v + b' • e₀) := by abel
            _ = 0 := sub_eq_zero.mpr hTadd
        have hab : a = b' := by
          by_contra hne
          have hne' : a - b' ≠ 0 := sub_ne_zero.mpr hne
          apply hdep
          refine ⟨-(a - b')⁻¹ * (c₀ - b'), ?_⟩
          have := congrArg (fun x => (a - b')⁻¹ • x) hcomb
          simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ hne', one_smul] at this
          rw [neg_mul, neg_smul]
          exact eq_neg_of_add_eq_zero_left this
        rw [hab, sub_self, zero_smul, zero_add] at hcomb
        have hcb : c₀ = b' := sub_eq_zero.mp ((smul_eq_zero.mp hcomb).resolve_right he₀)
        rw [ha, hab, ← hcb]; rfl
  exact ⟨c, hTv, hσ_inner⟩

/-- If `T` is `σ`-semilinear and `σ` is inner (`σ a = c * a * c⁻¹`), then `c⁻¹ • T` is `D`-linear
and induces the same projective map. -/
private lemma isPGL3_of_inner {g : Equiv.Perm (ℙ D (Fin 3 → D))} {σ : D ≃+* D}
    (T : (Fin 3 → D) →ₛₗ[σ.toRingHom] (Fin 3 → D)) (hT : Function.Bijective T)
    (hgT : ∀ p, g p = Projectivization.map T hT.1 p)
    {c : Dˣ} (hc : ∀ a : D, σ a = (c : D) * a * (c⁻¹ : D)) :
    IsPGL3 g := by
  let S : (Fin 3 → D) →ₗ[D] (Fin 3 → D) :=
    { toFun := fun v => (c⁻¹ : D) • T v
      map_add' := fun u v => by rw [map_add, smul_add]
      map_smul' := fun a v => by
        simp only [RingHom.id_apply]
        rw [map_smulₛₗ, smul_smul, smul_smul]
        congr 1
        change (c⁻¹ : D) * σ a = a * (c⁻¹ : D)
        rw [hc a, ← mul_assoc, ← mul_assoc]
        simp }
  have hS_bij : Function.Bijective S := by
    have hsmul : Function.Bijective (fun w : Fin 3 → D => (c⁻¹ : D) • w) :=
      ⟨fun u v h => by
        have := congrArg (fun x => (c : D) • x) h
        simpa [smul_smul] using this,
       fun w => ⟨(c : D) • w, by simp [smul_smul]⟩⟩
    exact hsmul.comp hT
  refine ⟨LinearEquiv.ofBijective S hS_bij, fun p => ?_⟩
  rw [hgT p]
  refine Projectivization.ind (fun v hv => ?_) p
  rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨c, by simp [S, smul_smul]⟩

/-- Part 3: `Aut(ℙ²(D)) = PGL₃(D)` iff every ring automorphism of `D` is inner. -/
private lemma aut_eq_pgl3_iff_inner :
    (∀ g : Equiv.Perm (ℙ D (Fin 3 → D)), IsCollineation g ↔ IsPGL3 g) ↔
      ∀ σ : D ≃+* D, ∃ c : Dˣ, ∀ a : D, σ a = (c : D) * a * (c⁻¹ : D) := by
  constructor
  · intro hall σ
    let Tσ : (Fin 3 → D) →ₛₗ[σ.toRingHom] (Fin 3 → D) :=
      { toFun := fun v i => σ (v i)
        map_add' := fun u v => by ext i; exact map_add σ (u i) (v i)
        map_smul' := fun a v => by ext i; exact map_mul σ a (v i) }
    have hTσ_bij : Function.Bijective Tσ :=
      ⟨fun u v h => by ext i; exact σ.injective (congrFun h i),
       fun w => ⟨fun i => σ.symm (w i), by ext i; exact σ.apply_symm_apply (w i)⟩⟩
    let Tσ_inv : (Fin 3 → D) →ₛₗ[σ.symm.toRingHom] (Fin 3 → D) :=
      { toFun := fun v i => σ.symm (v i)
        map_add' := fun u v => by ext i; exact map_add σ.symm (u i) (v i)
        map_smul' := fun a v => by ext i; exact map_mul σ.symm a (v i) }
    have hTσ_inv_inj : Function.Injective Tσ_inv :=
      fun u v h => by ext i; exact σ.symm.injective (congrFun h i)
    let gσ : Equiv.Perm (ℙ D (Fin 3 → D)) :=
      { toFun := Projectivization.map Tσ hTσ_bij.1
        invFun := Projectivization.map Tσ_inv hTσ_inv_inj
        left_inv := fun p => by
          refine Projectivization.ind (fun v hv => ?_) p
          rw [Projectivization.map_mk, Projectivization.map_mk]
          congr 1; ext i; exact σ.symm_apply_apply (v i)
        right_inv := fun p => by
          refine Projectivization.ind (fun v hv => ?_) p
          rw [Projectivization.map_mk, Projectivization.map_mk]
          congr 1; ext i; exact σ.apply_symm_apply (v i) }
    have hgσ_coll : IsCollineation gσ := isCollineation_of_isPΓL3 ⟨σ, Tσ, hTσ_bij, fun _ => rfl⟩
    obtain ⟨S, hS⟩ := (hall gσ).mp hgσ_coll
    let U : (Fin 3 → D) →ₛₗ[σ.toRingHom] (Fin 3 → D) := S.symm.toLinearMap.comp Tσ
    have hU_bij : Function.Bijective U := S.symm.bijective.comp hTσ_bij
    have hU_id : ∀ v : Fin 3 → D, v ≠ 0 → ∃ a : D, U v = a • v := by
      intro v hv
      have h1' : Projectivization.map S.toLinearMap S.injective (Projectivization.mk D v hv) =
          Projectivization.map Tσ hTσ_bij.1 (Projectivization.mk D v hv) := (hS _).symm
      rw [Projectivization.map_mk, Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at h1'
      obtain ⟨a, ha⟩ := h1'
      refine ⟨a⁻¹, ?_⟩
      change S.symm (Tσ v) = a⁻¹ • v
      have ha0 : a ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at ha
        exact hv ((map_eq_zero_iff S S.injective).mp ha.symm)
      have := congrArg (fun x => S.symm (a⁻¹ • x)) ha
      simp only [map_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul] at this
      rw [this]; congr 1; exact S.symm_apply_apply v
    obtain ⟨c, _, hc⟩ := semilinear_id_iff_inner (by simp) U hU_bij hU_id
    exact ⟨c, hc⟩
  · intro hinner g
    refine ⟨fun hg => ?_, isCollineation_of_isPGL3⟩
    obtain ⟨σ, T, hT, hgT⟩ := (isCollineation_iff_isPΓL3 g).mp hg
    obtain ⟨c, hc⟩ := hinner σ
    exact isPGL3_of_inner T hT hgT hc

end FundamentalTheorem

/-! ### Section 3: Projectivities (`PJ(l) = PGL₂(D)`) and Projective Collineations (`PC(ℙ²(D)) = PGL₃(D)`) -/

section Projectivities

variable {D : Type*} [DivisionRing D]

/-- A bijection between two projective lines is induced by a `D`-linear isomorphism between
their underlying 2-dimensional subspaces. -/
private def InducedByLinearIso {l₁ l₂ : ProjLine D} (φ : linePoints l₁ ≃ linePoints l₂) : Prop :=
  ∃ S : l₁.1 ≃ₗ[D] l₂.1,
    ∀ (v : l₁.1) (hv : (v : Fin 3 → D) ≠ 0),
      (φ ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
        rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact v.2⟩).1 =
      Projectivization.mk D (S v : Fin 3 → D) (fun h => hv (by
        have h0 : S v = 0 := Subtype.ext h
        exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0)))

private lemma point_not_mem_isCompl {l : ProjLine D} {P : ℙ D (Fin 3 → D)}
    (hP : P ∉ linePoints l) : IsCompl l.1 P.submodule := by
  have hinf : l.1 ⊓ P.submodule = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    by_contra hv0
    apply hP
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem]
    have hmemP : v ∈ Submodule.span D {P.rep} := by
      rw [← Projectivization.submodule_eq]; exact hv.2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmemP
    have hc0 : c ≠ 0 := fun h0 => hv0 (by rw [← hc, h0, zero_smul]; exact Submodule.zero_mem _)
    have hrep : P.rep = c⁻¹ • v := by rw [← hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [hrep]
    exact l.1.smul_mem c⁻¹ hv.1
  have hsup : l.1 ⊔ P.submodule = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq l.1 P.submodule
    rw [l.2, P.finrank_submodule, hinf, finrank_bot, add_zero] at hsum
    rw [hsum, Module.finrank_fin_fun]
  exact ⟨disjoint_iff.mpr hinf, codisjoint_iff.mpr hsup⟩

private lemma linearProj_persp_equiv {l₁ l₂ : ProjLine D} {P : ℙ D (Fin 3 → D)}
    (hP1 : P ∉ linePoints l₁) (hP2 : P ∉ linePoints l₂) :
    ∃ S : l₁.1 ≃ₗ[D] l₂.1,
      ∀ v : l₁.1, (S v : Fin 3 → D) - (v : Fin 3 → D) ∈ P.submodule := by
  have hcompl1 : IsCompl l₁.1 P.submodule := point_not_mem_isCompl hP1
  have hcompl2 : IsCompl l₂.1 P.submodule := point_not_mem_isCompl hP2
  let π : (Fin 3 → D) →ₗ[D] l₂.1 := Submodule.projectionOnto l₂.1 P.submodule hcompl2
  let Smap : l₁.1 →ₗ[D] l₂.1 := π.comp l₁.1.subtype
  have hS_sub : ∀ v : l₁.1, (Smap v : Fin 3 → D) - (v : Fin 3 → D) ∈ P.submodule := by
    intro v
    have h1 : (v : Fin 3 → D) ∈ l₂.1 ⊔ P.submodule := by
      rw [hcompl2.codisjoint.eq_top]; trivial
    obtain ⟨w, hw, p, hp, hwp⟩ := Submodule.mem_sup.mp h1
    have hπv : π (v : Fin 3 → D) = ⟨w, hw⟩ := by
      rw [← hwp, map_add]
      have hπw : π w = ⟨w, hw⟩ := Submodule.projectionOnto_apply_left hcompl2 ⟨w, hw⟩
      have hπp : π p = 0 := Submodule.projectionOnto_apply_right hcompl2 ⟨p, hp⟩
      rw [hπw, hπp, add_zero]
    change (π (v : Fin 3 → D) : Fin 3 → D) - (v : Fin 3 → D) ∈ P.submodule
    rw [hπv, ← hwp]
    have : w - (w + p) = -p := by abel
    rw [this]
    exact P.submodule.neg_mem hp
  have hS_inj : Function.Injective Smap := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsub : (0 : Fin 3 → D) - (v : Fin 3 → D) ∈ P.submodule := by
      have := hS_sub v
      rw [hv] at this
      exact this
    rw [zero_sub] at hsub
    have hvP : (v : Fin 3 → D) ∈ P.submodule := by
      have := P.submodule.neg_mem hsub
      rwa [neg_neg] at this
    have hv_bot : (v : Fin 3 → D) ∈ l₁.1 ⊓ P.submodule := ⟨v.2, hvP⟩
    rw [hcompl1.disjoint.eq_bot] at hv_bot
    exact Subtype.ext hv_bot
  have hS_surj : Function.Surjective Smap := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hS_inj, l₁.2, l₂.2]
  exact ⟨LinearEquiv.ofBijective Smap ⟨hS_inj, hS_surj⟩, hS_sub⟩

private lemma isPerspectivity_inducedByLinearIso {l₁ l₂ : ProjLine D}
    {P : ℙ D (Fin 3 → D)} {φ : linePoints l₁ ≃ linePoints l₂}
    (hφ : IsPerspectivity l₁ l₂ P φ) : InducedByLinearIso φ := by
  obtain ⟨hP1, hP2, hcoll⟩ := hφ
  obtain ⟨S, hS_sub⟩ := linearProj_persp_equiv hP1 hP2
  refine ⟨S, fun v hv => ?_⟩
  let x : linePoints l₁ := ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
    rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact v.2⟩
  obtain ⟨m, hPm, hxm, hφxm⟩ := hcoll x
  have hm_ne_l₂ : m ≠ l₂ := fun h => hP2 (h ▸ hPm)
  have hSv_ne : (S v : Fin 3 → D) ≠ 0 := fun h => hv (by
    have h0 : S v = 0 := Subtype.ext h
    exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0))
  let q : ℙ D (Fin 3 → D) := Projectivization.mk D (S v : Fin 3 → D) hSv_ne
  have hqm : q ∈ linePoints m := by
    rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    have hv_m : (v : Fin 3 → D) ∈ m.1 := by
      have := hxm
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at this
      exact this
    have hdiff_m : (S v : Fin 3 → D) - (v : Fin 3 → D) ∈ m.1 := hPm (hS_sub v)
    have : (S v : Fin 3 → D) = ((S v : Fin 3 → D) - (v : Fin 3 → D)) + (v : Fin 3 → D) := by abel
    rw [this]
    exact m.1.add_mem hdiff_m hv_m
  have hql₂ : q ∈ linePoints l₂ := by
    rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact (S v).2
  exact (eq_interOf_of_mem hm_ne_l₂ hφxm (φ x).2).trans (eq_interOf_of_mem hm_ne_l₂ hqm hql₂).symm

private lemma isProjectivity_inducedByLinearIso {l₁ l₂ : ProjLine D}
    {φ : linePoints l₁ ≃ linePoints l₂} (hφ : IsProjectivity φ) :
    InducedByLinearIso φ := by
  induction hφ with
  | refl =>
    exact ⟨LinearEquiv.refl D _, fun _ _ => rfl⟩
  | trans_persp _ hψ ih =>
    obtain ⟨S₁, hS₁⟩ := ih
    obtain ⟨S₂, hS₂⟩ := isPerspectivity_inducedByLinearIso hψ
    refine ⟨S₁.trans S₂, fun v hv => ?_⟩
    have hS₁v_ne : (S₁ v : Fin 3 → D) ≠ 0 := fun h => hv (by
      have h0 : S₁ v = 0 := Subtype.ext h
      exact congrArg Subtype.val ((map_eq_zero_iff S₁ S₁.injective).mp h0))
    have h1 := hS₁ v hv
    have h2 := hS₂ (S₁ v) hS₁v_ne
    dsimp only [Equiv.trans_apply]
    have hφ_eq : _ = (⟨Projectivization.mk D (S₁ v : Fin 3 → D) hS₁v_ne, by
        rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact (S₁ v).2⟩ : linePoints _) := Subtype.ext h1
    rw [hφ_eq]
    exact h2

private lemma isPGL2_of_isProjectivity {l : ProjLine D} {φ : Equiv.Perm (linePoints l)}
    (hφ : IsProjectivity φ) : IsPGL2 l φ :=
  isProjectivity_inducedByLinearIso hφ

private lemma isProjectivity_of_persp {l₁ l₂ : ProjLine D} {P : ℙ D (Fin 3 → D)}
    {φ : linePoints l₁ ≃ linePoints l₂} (hφ : IsPerspectivity l₁ l₂ P φ) :
    IsProjectivity φ := by
  have := IsProjectivity.trans_persp (IsProjectivity.refl l₁) hφ
  simpa using this

private lemma isProjectivity_trans {l₁ l₂ l₃ : ProjLine D}
    {φ : linePoints l₁ ≃ linePoints l₂} {ψ : linePoints l₂ ≃ linePoints l₃}
    (hφ : IsProjectivity φ) (hψ : IsProjectivity ψ) :
    IsProjectivity (φ.trans ψ) := by
  induction hψ with
  | refl => simpa using hφ
  | trans_persp _ hχ ih =>
    have := IsProjectivity.trans_persp ih hχ
    simpa [Equiv.trans_assoc] using this

private lemma isPerspectivity_symm {l₁ l₂ : ProjLine D} {P : ℙ D (Fin 3 → D)}
    {φ : linePoints l₁ ≃ linePoints l₂} (hφ : IsPerspectivity l₁ l₂ P φ) :
    IsPerspectivity l₂ l₁ P φ.symm := by
  refine ⟨hφ.2.1, hφ.1, fun y => ?_⟩
  obtain ⟨m, hPm, h1, h2⟩ := hφ.2.2 (φ.symm y)
  rw [Equiv.apply_symm_apply] at h2
  exact ⟨m, hPm, h2, h1⟩

/-- The function `linePoints l₁ → linePoints l₂` induced by a `D`-linear isomorphism
`S : l₁.1 ≃ₗ[D] l₂.1`. -/
private noncomputable def projFunOfLinearEquiv {l₁ l₂ : ProjLine D}
    (S : l₁.1 ≃ₗ[D] l₂.1) (x : linePoints l₁) : linePoints l₂ :=
  have hx_mem : x.1.rep ∈ l₁.1 := by
    have := x.2
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  have hS_ne : (S ⟨x.1.rep, hx_mem⟩ : Fin 3 → D) ≠ 0 := fun h => x.1.rep_nonzero (by
    have h0 : S ⟨x.1.rep, hx_mem⟩ = 0 := Subtype.ext h
    exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0))
  ⟨Projectivization.mk D (S ⟨x.1.rep, hx_mem⟩ : Fin 3 → D) hS_ne, by
    rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    exact (S ⟨x.1.rep, hx_mem⟩).2⟩

private lemma projFunOfLinearEquiv_mk {l₁ l₂ : ProjLine D} (S : l₁.1 ≃ₗ[D] l₂.1)
    (v : l₁.1) (hv : (v : Fin 3 → D) ≠ 0) :
    (projFunOfLinearEquiv S ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩).1 =
    Projectivization.mk D (S v : Fin 3 → D) (fun h => hv (by
      have h0 : S v = 0 := Subtype.ext h
      exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0))) := by
  dsimp only [projFunOfLinearEquiv]
  let q := Projectivization.mk D (v : Fin 3 → D) hv
  have hq_mem : q.rep ∈ l₁.1 := by
    have : q.submodule ≤ l₁.1 := by
      rw [Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2
    rw [Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  have hq_rep : Projectivization.mk D q.rep q.rep_nonzero = Projectivization.mk D (v : Fin 3 → D) hv :=
    Projectivization.mk_rep q
  rw [Projectivization.mk_eq_mk_iff'] at hq_rep
  obtain ⟨c, hc⟩ := hq_rep
  have hc' : c • v = (⟨q.rep, hq_mem⟩ : l₁.1) := Subtype.ext hc
  have happly := congrArg (fun z => (S z : Fin 3 → D)) hc'
  simp only [map_smul, SetLike.val_smul] at happly
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨c, happly⟩

private lemma projFunOfLinearEquiv_comp {l₁ l₂ l₃ : ProjLine D}
    (S₁ : l₁.1 ≃ₗ[D] l₂.1) (S₂ : l₂.1 ≃ₗ[D] l₃.1) (x : linePoints l₁) :
    projFunOfLinearEquiv S₂ (projFunOfLinearEquiv S₁ x) =
      projFunOfLinearEquiv (S₁.trans S₂) x := by
  apply Subtype.ext
  have hx_mem : x.1.rep ∈ l₁.1 := by
    have := x.2
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  let v : l₁.1 := ⟨x.1.rep, hx_mem⟩
  have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
  have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
  have hS₁v_ne : (S₁ v : Fin 3 → D) ≠ 0 := fun h => hv (by
    have h0 : S₁ v = 0 := Subtype.ext h
    exact congrArg Subtype.val ((map_eq_zero_iff S₁ S₁.injective).mp h0))
  rw [hx_eq]
  have h1 : projFunOfLinearEquiv S₁ ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ = ⟨Projectivization.mk D (S₁ v : Fin 3 → D) hS₁v_ne, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact (S₁ v).2⟩ := Subtype.ext (projFunOfLinearEquiv_mk S₁ v hv)
  rw [h1, projFunOfLinearEquiv_mk S₂ (S₁ v) hS₁v_ne, projFunOfLinearEquiv_mk (S₁.trans S₂) v hv]
  rfl

/-- The bijection `linePoints l₁ ≃ linePoints l₂` induced by a `D`-linear isomorphism
`S : l₁.1 ≃ₗ[D] l₂.1`. -/
private noncomputable def projEquivOfLinearEquiv {l₁ l₂ : ProjLine D}
    (S : l₁.1 ≃ₗ[D] l₂.1) : linePoints l₁ ≃ linePoints l₂ where
  toFun := projFunOfLinearEquiv S
  invFun := projFunOfLinearEquiv S.symm
  left_inv x := by
    rw [projFunOfLinearEquiv_comp, LinearEquiv.self_trans_symm]
    apply Subtype.ext
    have hx_mem : x.1.rep ∈ l₁.1 := by
      have := x.2
      rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
      exact this
    let v : l₁.1 := ⟨x.1.rep, hx_mem⟩
    have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
    have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
        rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
    conv_lhs => rw [hx_eq]
    rw [projFunOfLinearEquiv_mk]
    exact Projectivization.mk_rep x.1
  right_inv y := by
    rw [projFunOfLinearEquiv_comp, LinearEquiv.symm_trans_self]
    apply Subtype.ext
    have hy_mem : y.1.rep ∈ l₂.1 := by
      have := y.2
      rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
      exact this
    let v : l₂.1 := ⟨y.1.rep, hy_mem⟩
    have hv : (v : Fin 3 → D) ≠ 0 := y.1.rep_nonzero
    have hy_eq : y = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
        rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact v.2⟩ := Subtype.ext (Projectivization.mk_rep y.1).symm
    conv_lhs => rw [hy_eq]
    rw [projFunOfLinearEquiv_mk]
    exact Projectivization.mk_rep y.1

private lemma projEquivOfLinearEquiv_mk {l₁ l₂ : ProjLine D} (S : l₁.1 ≃ₗ[D] l₂.1)
    (v : l₁.1) (hv : (v : Fin 3 → D) ≠ 0) :
    (projEquivOfLinearEquiv S ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩).1 =
    Projectivization.mk D (S v : Fin 3 → D) (fun h => hv (by
      have h0 : S v = 0 := Subtype.ext h
      exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0))) :=
  projFunOfLinearEquiv_mk S v hv

private lemma projEquivOfLinearEquiv_trans {l₁ l₂ l₃ : ProjLine D}
    (S₁ : l₁.1 ≃ₗ[D] l₂.1) (S₂ : l₂.1 ≃ₗ[D] l₃.1) :
    projEquivOfLinearEquiv (S₁.trans S₂) =
      (projEquivOfLinearEquiv S₁).trans (projEquivOfLinearEquiv S₂) := by
  ext x
  have hx_mem : x.1.rep ∈ l₁.1 := by
    have := x.2
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  let v : l₁.1 := ⟨x.1.rep, hx_mem⟩
  have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
  have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
  rw [hx_eq]
  change (projEquivOfLinearEquiv (S₁.trans S₂) _).1 =
    (projEquivOfLinearEquiv S₂ (projEquivOfLinearEquiv S₁ _)).1
  rw [projEquivOfLinearEquiv_mk]
  have hS₁v_ne : (S₁ v : Fin 3 → D) ≠ 0 := fun h => hv (by
    have h0 : S₁ v = 0 := Subtype.ext h
    exact congrArg Subtype.val ((map_eq_zero_iff S₁ S₁.injective).mp h0))
  have h1 : projEquivOfLinearEquiv S₁ ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ = ⟨Projectivization.mk D (S₁ v : Fin 3 → D) hS₁v_ne, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact (S₁ v).2⟩ := Subtype.ext (projEquivOfLinearEquiv_mk S₁ v hv)
  rw [h1, projEquivOfLinearEquiv_mk]
  rfl

private lemma projEquivOfLinearEquiv_eq_of_induced {l₁ l₂ : ProjLine D}
    {φ : linePoints l₁ ≃ linePoints l₂} (S : l₁.1 ≃ₗ[D] l₂.1)
    (hS : ∀ (v : l₁.1) (hv : (v : Fin 3 → D) ≠ 0),
      (φ ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
        rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact v.2⟩).1 =
      Projectivization.mk D (S v : Fin 3 → D) (fun h => hv (by
        have h0 : S v = 0 := Subtype.ext h
        exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0)))) :
    φ = projEquivOfLinearEquiv S := by
  ext x
  have hx_mem : x.1.rep ∈ l₁.1 := by
    have := x.2
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  let v : l₁.1 := ⟨x.1.rep, hx_mem⟩
  have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
  have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
  rw [hx_eq]
  exact (hS v hv).trans (projEquivOfLinearEquiv_mk S v hv).symm

private lemma isPerspectivity_of_linearEquiv {l₁ l₂ : ProjLine D}
    (P : ℙ D (Fin 3 → D)) (hP1 : P ∉ linePoints l₁) (hP2 : P ∉ linePoints l₂)
    (S : l₁.1 ≃ₗ[D] l₂.1)
    (hcol : ∀ v : l₁.1, (S v : Fin 3 → D) ∈ P.submodule ⊔ Submodule.span D {(v : Fin 3 → D)}) :
    IsPerspectivity l₁ l₂ P (projEquivOfLinearEquiv S) := by
  refine ⟨hP1, hP2, fun x => ?_⟩
  have hne : P ≠ x.1 := fun h => hP1 (h ▸ x.2)
  refine ⟨lineOf hne, left_mem_lineOf hne, right_mem_lineOf hne, ?_⟩
  have hx_mem : x.1.rep ∈ l₁.1 := by
    have := x.2
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  let v : l₁.1 := ⟨x.1.rep, hx_mem⟩
  have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
  have hsub := hcol v
  rw [mem_linePoints_iff]
  change (projEquivOfLinearEquiv S x).1.submodule ≤ P.submodule ⊔ x.1.submodule
  have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
  rw [hx_eq, projEquivOfLinearEquiv_mk, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  rw [Projectivization.submodule_mk]
  exact hsub

/-- Image of a projective line under a `D`-linear automorphism of `D³`. -/
private noncomputable def mapLineLinear (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D)) (l : ProjLine D) :
    ProjLine D :=
  ⟨l.1.map T.toLinearMap, by
    rw [← (T.submoduleMap l.1).finrank_eq, l.2]⟩

/-- The `D`-linear isomorphism `l.1 ≃ₗ[D] (mapLineLinear T l).1`. -/
private noncomputable def mapLineSubmoduleEquiv (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D)) (l : ProjLine D) :
    l.1 ≃ₗ[D] (mapLineLinear T l).1 :=
  T.submoduleMap l.1

/-- The induced bijection `linePoints l ≃ linePoints (mapLineLinear T l)`. -/
private noncomputable def mapLineEquiv (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D)) (l : ProjLine D) :
    linePoints l ≃ linePoints (mapLineLinear T l) :=
  projEquivOfLinearEquiv (mapLineSubmoduleEquiv T l)

private lemma mapLineEquiv_val (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D)) (l : ProjLine D)
    (x : linePoints l) :
    (mapLineEquiv T l x).1 = Projectivization.map T.toLinearMap T.injective x.1 := by
  have hx_mem : x.1.rep ∈ l.1 := by
    have := x.2
    rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
    exact this
  let v : l.1 := ⟨x.1.rep, hx_mem⟩
  have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
  have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
      rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
      exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
  rw [hx_eq, mapLineEquiv, projEquivOfLinearEquiv_mk, Projectivization.map_mk]
  rfl

private lemma mem_mapLineLinear_iff (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D)) (l : ProjLine D)
    (p : ℙ D (Fin 3 → D)) :
    Projectivization.map T.toLinearMap T.injective p ∈ linePoints (mapLineLinear T l) ↔
      p ∈ linePoints l := by
  refine Projectivization.ind (fun v hv => ?_) p
  rw [Projectivization.map_mk, mem_linePoints_iff, mem_linePoints_iff,
    Projectivization.submodule_mk, Projectivization.submodule_mk,
    Submodule.span_singleton_le_iff_mem, Submodule.span_singleton_le_iff_mem]
  change T v ∈ l.1.map T.toLinearMap ↔ v ∈ l.1
  constructor
  · rintro ⟨w, hw, hTw⟩
    have := T.injective hTw
    rwa [← this]
  · intro hv'
    exact ⟨v, hv', rfl⟩

private lemma isPerspectivity_conj (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D))
    {l₁ l₂ : ProjLine D} {P : ℙ D (Fin 3 → D)} {φ : linePoints l₁ ≃ linePoints l₂}
    (hφ : IsPerspectivity l₁ l₂ P φ) :
    IsPerspectivity (mapLineLinear T l₁) (mapLineLinear T l₂)
      (Projectivization.map T.toLinearMap T.injective P)
      ((mapLineEquiv T l₁).symm.trans (φ.trans (mapLineEquiv T l₂))) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_mapLineLinear_iff]; exact hφ.1
  · rw [mem_mapLineLinear_iff]; exact hφ.2.1
  · intro y
    let x : linePoints l₁ := (mapLineEquiv T l₁).symm y
    obtain ⟨m, hPm, hxm, hφxm⟩ := hφ.2.2 x
    refine ⟨mapLineLinear T m, (mem_mapLineLinear_iff T m P).mpr hPm, ?_, ?_⟩
    · have hy_eq : y = mapLineEquiv T l₁ x := (Equiv.apply_symm_apply _ y).symm
      rw [hy_eq, mapLineEquiv_val, mem_mapLineLinear_iff]
      exact hxm
    · change (mapLineEquiv T l₂ (φ x)).1 ∈ linePoints (mapLineLinear T m)
      rw [mapLineEquiv_val, mem_mapLineLinear_iff]
      exact hφxm

private lemma isProjectivity_conj (T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D))
    {l₁ l₂ : ProjLine D} {φ : linePoints l₁ ≃ linePoints l₂}
    (hφ : IsProjectivity φ) :
    IsProjectivity ((mapLineEquiv T l₁).symm.trans (φ.trans (mapLineEquiv T l₂))) := by
  induction hφ with
  | refl =>
    convert IsProjectivity.refl (mapLineLinear T _)
    ext y; simp
  | trans_persp _ hψ ih =>
    exact Eq.ndrec (motive := IsProjectivity)
      (IsProjectivity.trans_persp ih (isPerspectivity_conj T hψ))
      (Equiv.ext fun y => by simp)

/-- The standard coordinate line `{ v : Fin 3 → D | v i = 0 }`. -/
private def stdLine (i : Fin 3) : ProjLine D :=
  ⟨LinearMap.ker (LinearMap.proj (R := D) (φ := fun _ : Fin 3 => D) i), by
    have hsurj : Function.Surjective (LinearMap.proj (R := D) (φ := fun _ : Fin 3 => D) i) :=
      fun c => ⟨fun j => if j = i then c else 0, by simp⟩
    have h := LinearMap.finrank_range_add_finrank_ker
      (LinearMap.proj (R := D) (φ := fun _ : Fin 3 => D) i)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
      Module.finrank_fin_fun] at h
    omega⟩

private lemma mem_stdLine_mk {i : Fin 3} {v : Fin 3 → D} (hv : v ≠ 0) :
    Projectivization.mk D v hv ∈ linePoints (stdLine i) ↔ v i = 0 := by
  rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
  rfl

/-- Elementary perspectivity `stdLine 2 → stdLine 1` with center `[α, 1, γ]` (`γ ≠ 0`),
sending `(x, y, 0) ↦ (x - y * α, 0, -(y * γ))`. -/
private def persp01Equiv (α γ : D) (hγ : γ ≠ 0) : (stdLine (D := D) 2).1 ≃ₗ[D] (stdLine (D := D) 1).1 where
  toFun v := ⟨vec3 (v.1 0 - v.1 1 * α) 0 (-(v.1 1 * γ)), rfl⟩
  map_add' u v := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [sub_eq_add_neg, add_mul] <;> abel
  map_smul' c v := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [mul_sub, mul_assoc]
  invFun w := ⟨vec3 (w.1 0 - w.1 2 * γ⁻¹ * α) (-(w.1 2 * γ⁻¹)) 0, rfl⟩
  left_inv v := by
    apply Subtype.ext; ext i; fin_cases i
    · simp [mul_assoc, mul_inv_cancel₀ hγ]
    · simp [mul_assoc, mul_inv_cancel₀ hγ]
    · exact v.2.symm
  right_inv w := by
    apply Subtype.ext; ext i; fin_cases i
    · simp [mul_assoc, inv_mul_cancel₀ hγ]
    · exact w.2.symm
    · simp [mul_assoc, inv_mul_cancel₀ hγ]

private lemma isPersp_persp01 (α γ : D) (hγ : γ ≠ 0) :
    IsPerspectivity (stdLine 2) (stdLine 1)
      (Projectivization.mk D (vec3 α 1 γ) (fun h => hγ (congrFun h 2)))
      (projEquivOfLinearEquiv (persp01Equiv α γ hγ)) := by
  apply isPerspectivity_of_linearEquiv
  · rw [mem_stdLine_mk]; exact hγ
  · rw [mem_stdLine_mk]; exact one_ne_zero
  · intro v
    have hEq : (persp01Equiv α γ hγ v : Fin 3 → D) =
        (-v.1 1) • vec3 α 1 γ + (v : Fin 3 → D) := by
      ext i; fin_cases i
      · simp [persp01Equiv, sub_eq_add_neg, add_comm]
      · simp [persp01Equiv]
      · have hv2 : v.1 2 = 0 := v.2
        simp [persp01Equiv, hv2]
    rw [hEq, Projectivization.submodule_mk]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

/-- Elementary perspectivity `stdLine 1 → stdLine 0` with center `[-1, 1, 0]`,
sending `(u, 0, w) ↦ (0, u, w)`. -/
private def persp12SwapEquiv : (stdLine (D := D) 1).1 ≃ₗ[D] (stdLine (D := D) 0).1 where
  toFun v := ⟨vec3 0 (v.1 0) (v.1 2), rfl⟩
  map_add' u v := by apply Subtype.ext; ext i; fin_cases i <;> simp
  map_smul' c v := by apply Subtype.ext; ext i; fin_cases i <;> simp
  invFun w := ⟨vec3 (w.1 1) 0 (w.1 2), rfl⟩
  left_inv v := by
    apply Subtype.ext; ext i; fin_cases i
    · rfl
    · exact v.2.symm
    · rfl
  right_inv w := by
    apply Subtype.ext; ext i; fin_cases i
    · exact w.2.symm
    · rfl
    · rfl

private lemma isPersp_persp12Swap :
    IsPerspectivity (stdLine (D := D) 1) (stdLine 0)
      (Projectivization.mk D (vec3 (-1) 1 0) (fun h => one_ne_zero (congrFun h 1)))
      (projEquivOfLinearEquiv persp12SwapEquiv) := by
  apply isPerspectivity_of_linearEquiv
  · rw [mem_stdLine_mk]; exact one_ne_zero
  · rw [mem_stdLine_mk]; exact neg_ne_zero.mpr one_ne_zero
  · intro v
    have hEq : (persp12SwapEquiv v : Fin 3 → D) =
        (v.1 0) • vec3 (-1) 1 0 + (v : Fin 3 → D) := by
      ext i; fin_cases i
      · simp [persp12SwapEquiv]
      · have hv1 : v.1 1 = 0 := v.2
        simp [persp12SwapEquiv, hv1]
      · simp [persp12SwapEquiv]
    rw [hEq, Projectivization.submodule_mk]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

/-- Elementary perspectivity `stdLine 0 → stdLine 2` with center `[1, 0, 1]`,
sending `(0, r, s) ↦ (-s, r, 0)`. -/
private def persp20SwapEquiv : (stdLine (D := D) 0).1 ≃ₗ[D] (stdLine (D := D) 2).1 where
  toFun v := ⟨vec3 (-v.1 2) (v.1 1) 0, rfl⟩
  map_add' u v := by apply Subtype.ext; ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by apply Subtype.ext; ext i; fin_cases i <;> simp
  invFun w := ⟨vec3 0 (w.1 1) (-w.1 0), rfl⟩
  left_inv v := by
    apply Subtype.ext; ext i; fin_cases i
    · exact v.2.symm
    · rfl
    · simp
  right_inv w := by
    apply Subtype.ext; ext i; fin_cases i
    · simp
    · rfl
    · exact w.2.symm

private lemma isPersp_persp20Swap :
    IsPerspectivity (stdLine (D := D) 0) (stdLine 2)
      (Projectivization.mk D (vec3 1 0 1) (fun h => one_ne_zero (congrFun h 0)))
      (projEquivOfLinearEquiv persp20SwapEquiv) := by
  apply isPerspectivity_of_linearEquiv
  · rw [mem_stdLine_mk]; exact one_ne_zero
  · rw [mem_stdLine_mk]; exact one_ne_zero
  · intro v
    have hEq : (persp20SwapEquiv v : Fin 3 → D) =
        (-v.1 2) • vec3 1 0 1 + (v : Fin 3 → D) := by
      ext i; fin_cases i
      · have hv0 : v.1 0 = 0 := v.2
        simp [persp20SwapEquiv, hv0]
      · simp [persp20SwapEquiv]
      · simp [persp20SwapEquiv]
    rw [hEq, Projectivization.submodule_mk]
    exact Submodule.add_mem _
      (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

/-- Swap `(x, y, 0) ↦ (y, x, 0)` on `stdLine 2`. -/
private def swap0Equiv : (stdLine (D := D) 2).1 ≃ₗ[D] (stdLine (D := D) 2).1 where
  toFun v := ⟨vec3 (v.1 1) (v.1 0) 0, rfl⟩
  map_add' u v := by apply Subtype.ext; ext i; fin_cases i <;> simp
  map_smul' c v := by apply Subtype.ext; ext i; fin_cases i <;> simp
  invFun v := ⟨vec3 (v.1 1) (v.1 0) 0, rfl⟩
  left_inv v := by apply Subtype.ext; ext i; fin_cases i <;> [rfl; rfl; exact v.2.symm]
  right_inv v := by apply Subtype.ext; ext i; fin_cases i <;> [rfl; rfl; exact v.2.symm]

private lemma isProjectivity_swap0 :
    IsProjectivity (projEquivOfLinearEquiv (swap0Equiv (D := D))) := by
  have hS : (swap0Equiv (D := D)) =
      (persp01Equiv 0 1 one_ne_zero).trans (persp12SwapEquiv.trans persp20SwapEquiv) := by
    ext v i; fin_cases i <;> simp [swap0Equiv, persp01Equiv, persp12SwapEquiv, persp20SwapEquiv]
  rw [hS, projEquivOfLinearEquiv_trans, projEquivOfLinearEquiv_trans]
  exact isProjectivity_trans (isProjectivity_of_persp (isPersp_persp01 0 1 one_ne_zero))
    (isProjectivity_trans (isProjectivity_of_persp isPersp_persp12Swap)
      (isProjectivity_of_persp isPersp_persp20Swap))

/-- Affine generator `(x, y, 0) ↦ (x - y * α, y * γ, 0)` on `stdLine 2` (`γ ≠ 0`). -/
private def affine0Equiv (α γ : D) (hγ : γ ≠ 0) :
    (stdLine (D := D) 2).1 ≃ₗ[D] (stdLine (D := D) 2).1 :=
  (persp01Equiv α γ hγ).trans (persp01Equiv 0 1 one_ne_zero).symm

private lemma isProjectivity_affine0 (α γ : D) (hγ : γ ≠ 0) :
    IsProjectivity (projEquivOfLinearEquiv (affine0Equiv α γ hγ)) := by
  rw [affine0Equiv, projEquivOfLinearEquiv_trans]
  exact isProjectivity_trans (isProjectivity_of_persp (isPersp_persp01 α γ hγ))
    (isProjectivity_of_persp (isPerspectivity_symm (isPersp_persp01 0 1 one_ne_zero)))

private lemma affine0Equiv_apply (α γ : D) (hγ : γ ≠ 0) (v : (stdLine (D := D) 2).1) :
    (affine0Equiv α γ hγ v : Fin 3 → D) = vec3 (v.1 0 - v.1 1 * α) (v.1 1 * γ) 0 := by
  ext i; fin_cases i <;> simp [affine0Equiv, persp01Equiv]

private lemma isProjectivity_of_linearEquiv_stdLine2
    (S : (stdLine (D := D) 2).1 ≃ₗ[D] (stdLine (D := D) 2).1) :
    IsProjectivity (projEquivOfLinearEquiv S) := by
  -- Helper for the case where the (0,0) entry of S is nonzero
  have hcase_a : ∀ (U : (stdLine (D := D) 2).1 ≃ₗ[D] (stdLine (D := D) 2).1),
      (U ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 0 ≠ 0 →
      IsProjectivity (projEquivOfLinearEquiv U) := by
    intro U ha
    set a : D := (U ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 0
    set b : D := (U ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 1
    set c : D := (U ⟨vec3 0 1 0, rfl⟩ : Fin 3 → D) 0
    set d : D := (U ⟨vec3 0 1 0, rfl⟩ : Fin 3 → D) 1
    have hU_apply : ∀ v : (stdLine (D := D) 2).1,
        (U v : Fin 3 → D) = vec3 (v.1 0 * a + v.1 1 * c) (v.1 0 * b + v.1 1 * d) 0 := by
      intro v
      have hv_eq : v = v.1 0 • (⟨vec3 1 0 0, rfl⟩ : (stdLine (D := D) 2).1) +
          v.1 1 • (⟨vec3 0 1 0, rfl⟩ : (stdLine (D := D) 2).1) := by
        apply Subtype.ext; ext i; fin_cases i
        · simp
        · simp
        · have hv2 : v.1 2 = 0 := v.2
          simp [hv2]
      conv_lhs => rw [hv_eq, map_add, map_smul, map_smul]
      ext i; fin_cases i
      · simp [a, c]
      · simp [b, d]
      · have h1 : (U ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 2 = 0 := (U ⟨vec3 1 0 0, rfl⟩).2
        have h2 : (U ⟨vec3 0 1 0, rfl⟩ : Fin 3 → D) 2 = 0 := (U ⟨vec3 0 1 0, rfl⟩).2
        simp [h1, h2]
    set Δ : D := d - c * a⁻¹ * b
    have hΔ : Δ ≠ 0 := by
      intro h0
      let w : (stdLine (D := D) 2).1 := ⟨vec3 (-(c * a⁻¹)) 1 0, rfl⟩
      have hUw : U w = 0 := by
        apply Subtype.ext
        rw [hU_apply w]
        ext i; fin_cases i
        · simp [w, mul_assoc, inv_mul_cancel₀ ha]
        · simp [w]
          have : d = c * a⁻¹ * b := sub_eq_zero.mp h0
          rw [this]; simp [mul_assoc]
        · rfl
      have hw0 : w = 0 := (map_eq_zero_iff U U.injective).mp hUw
      exact one_ne_zero (congrFun (congrArg Subtype.val hw0) 1)
    let G₁ := affine0Equiv (-(c * a⁻¹)) 1 one_ne_zero
    let G₂ := swap0Equiv.trans ((affine0Equiv 0 a ha).trans swap0Equiv)
    let G₃ := affine0Equiv 0 Δ hΔ
    let G₄ := swap0Equiv.trans ((affine0Equiv (-(a⁻¹ * b)) 1 one_ne_zero).trans swap0Equiv)
    have hU_eq : U = G₁.trans (G₂.trans (G₃.trans G₄)) := by
      ext v i
      rw [hU_apply v]
      change (vec3 (v.1 0 * a + v.1 1 * c) (v.1 0 * b + v.1 1 * d) 0) i =
        (G₄ (G₃ (G₂ (G₁ v))) : Fin 3 → D) i
      have hG₁ : (G₁ v : Fin 3 → D) = vec3 (v.1 0 + v.1 1 * (c * a⁻¹)) (v.1 1) 0 := by
        rw [affine0Equiv_apply]; ext j; fin_cases j <;> simp [sub_neg_eq_add]
      have hG₂ : ∀ u : (stdLine (D := D) 2).1,
          (G₂ u : Fin 3 → D) = vec3 (u.1 0 * a) (u.1 1) 0 := by
        intro u
        have h1 : (affine0Equiv 0 a ha (swap0Equiv u) : Fin 3 → D) =
            vec3 (u.1 1) (u.1 0 * a) 0 := by
          rw [affine0Equiv_apply]; ext j; fin_cases j <;> simp [swap0Equiv]
        change vec3 ((affine0Equiv 0 a ha (swap0Equiv u) : Fin 3 → D) 1)
          ((affine0Equiv 0 a ha (swap0Equiv u) : Fin 3 → D) 0) 0 = _
        rw [h1]; ext j; fin_cases j <;> rfl
      have hG₃ : ∀ u : (stdLine (D := D) 2).1,
          (G₃ u : Fin 3 → D) = vec3 (u.1 0) (u.1 1 * Δ) 0 := by
        intro u; rw [affine0Equiv_apply]; ext j; fin_cases j <;> simp
      have hG₄ : ∀ u : (stdLine (D := D) 2).1,
          (G₄ u : Fin 3 → D) = vec3 (u.1 0) (u.1 1 + u.1 0 * (a⁻¹ * b)) 0 := by
        intro u
        have h1 : (affine0Equiv (-(a⁻¹ * b)) 1 one_ne_zero (swap0Equiv u) : Fin 3 → D) =
            vec3 (u.1 1 + u.1 0 * (a⁻¹ * b)) (u.1 0) 0 := by
          rw [affine0Equiv_apply]; ext j; fin_cases j <;> simp [swap0Equiv, sub_neg_eq_add]
        change vec3 ((affine0Equiv (-(a⁻¹ * b)) 1 one_ne_zero (swap0Equiv u) : Fin 3 → D) 1)
          ((affine0Equiv (-(a⁻¹ * b)) 1 one_ne_zero (swap0Equiv u) : Fin 3 → D) 0) 0 = _
        rw [h1]; ext j; fin_cases j <;> rfl
      rw [hG₄, hG₃, hG₂, hG₁]
      fin_cases i
      · simp [add_mul, mul_assoc, inv_mul_cancel₀ ha]
      · simp [Δ, add_mul, mul_sub, mul_assoc, mul_inv_cancel_left₀ ha]
        abel
      · rfl
    rw [hU_eq]
    simp only [G₁, G₂, G₃, G₄, projEquivOfLinearEquiv_trans]
    exact isProjectivity_trans (isProjectivity_affine0 _ _ _)
      (isProjectivity_trans
        (isProjectivity_trans isProjectivity_swap0
          (isProjectivity_trans (isProjectivity_affine0 _ _ _) isProjectivity_swap0))
        (isProjectivity_trans (isProjectivity_affine0 _ _ _)
          (isProjectivity_trans isProjectivity_swap0
            (isProjectivity_trans (isProjectivity_affine0 _ _ _) isProjectivity_swap0))))
  by_cases ha : (S ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 0 ≠ 0
  · exact hcase_a S ha
  · push Not at ha
    have hc : (S ⟨vec3 0 1 0, rfl⟩ : Fin 3 → D) 0 ≠ 0 := by
      intro hc0
      set b : D := (S ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 1
      set d : D := (S ⟨vec3 0 1 0, rfl⟩ : Fin 3 → D) 1
      have hb : b ≠ 0 := by
        intro hb0
        have hS1 : S ⟨vec3 1 0 0, rfl⟩ = 0 := by
          apply Subtype.ext; ext i; fin_cases i
          · exact ha
          · exact hb0
          · exact (S ⟨vec3 1 0 0, rfl⟩).2
        have h0 : (⟨vec3 1 0 0, rfl⟩ : (stdLine (D := D) 2).1) = 0 :=
          (map_eq_zero_iff S S.injective).mp hS1
        exact one_ne_zero (congrFun (congrArg Subtype.val h0) 0)
      let w : (stdLine (D := D) 2).1 := ⟨vec3 (-(d * b⁻¹)) 1 0, rfl⟩
      have hw_eq : w = (-(d * b⁻¹)) • (⟨vec3 1 0 0, rfl⟩ : (stdLine (D := D) 2).1) +
          (⟨vec3 0 1 0, rfl⟩ : (stdLine (D := D) 2).1) := by
        apply Subtype.ext; ext i; fin_cases i <;> simp [w]
      have hSw : S w = 0 := by
        rw [hw_eq, map_add, map_smul]
        apply Subtype.ext; ext i; fin_cases i
        · simp [ha, hc0]
        · simp [b, d, mul_assoc, inv_mul_cancel₀ hb]
        · have h1 : (S ⟨vec3 1 0 0, rfl⟩ : Fin 3 → D) 2 = 0 := (S ⟨vec3 1 0 0, rfl⟩).2
          have h2 : (S ⟨vec3 0 1 0, rfl⟩ : Fin 3 → D) 2 = 0 := (S ⟨vec3 0 1 0, rfl⟩).2
          simp [h1, h2]
      have hw0 : w = 0 := (map_eq_zero_iff S S.injective).mp hSw
      exact one_ne_zero (congrFun (congrArg Subtype.val hw0) 1)
    have hS' : IsProjectivity (projEquivOfLinearEquiv (swap0Equiv.trans S)) := by
      apply hcase_a
      have : swap0Equiv (⟨vec3 1 0 0, rfl⟩ : (stdLine (D := D) 2).1) = ⟨vec3 0 1 0, rfl⟩ := by
        apply Subtype.ext; ext i; fin_cases i <;> rfl
      change (S (swap0Equiv ⟨vec3 1 0 0, rfl⟩) : Fin 3 → D) 0 ≠ 0
      rw [this]
      exact hc
    have hSeq : S = swap0Equiv.trans (swap0Equiv.trans S) := by
      ext v i
      have : swap0Equiv (swap0Equiv v) = v := swap0Equiv.left_inv v
      change (S v : Fin 3 → D) i = (S (swap0Equiv (swap0Equiv v)) : Fin 3 → D) i
      rw [this]
    rw [hSeq, projEquivOfLinearEquiv_trans]
    exact isProjectivity_trans isProjectivity_swap0 hS'

private lemma exists_linearEquiv_map_stdLine2 (l : ProjLine D) :
    ∃ T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D), mapLineLinear T (stdLine 2) = l := by
  let bL : Module.Basis (Fin 2) D l.1 := (Module.finBasis D l.1).reindex (finCongr l.2)
  have hne_top : l.1 ≠ ⊤ := by
    intro htop
    have := l.2
    rw [htop, finrank_top, Module.finrank_fin_fun] at this
    omega
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → D, w ∉ l.1 := by
    by_contra hall
    push Not at hall
    apply hne_top
    rw [eq_top_iff]
    exact fun x _ => hall x
  let f : Fin 3 → Fin 3 → D := ![(bL 0 : Fin 3 → D), (bL 1 : Fin 3 → D), w]
  have hf_li : LinearIndependent D f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc' : c 0 • (bL 0 : Fin 3 → D) + c 1 • (bL 1 : Fin 3 → D) + c 2 • w = 0 := by
      simpa [Fin.sum_univ_three, f] using hc
    have hc2 : c 2 = 0 := by
      by_contra h2
      have hw_mem : w ∈ l.1 := by
        have hcomb : w = (-(c 2)⁻¹ * c 0) • (bL 0 : Fin 3 → D) +
            (-(c 2)⁻¹ * c 1) • (bL 1 : Fin 3 → D) := by
          have := congrArg (fun x => (c 2)⁻¹ • x) hc'
          simp only [smul_add, smul_smul, smul_zero, inv_mul_cancel₀ h2, one_smul] at this
          rw [neg_mul, neg_mul, neg_smul, neg_smul, ← neg_add]
          exact eq_neg_of_add_eq_zero_right this
        rw [hcomb]
        exact l.1.add_mem (l.1.smul_mem _ (bL 0).2) (l.1.smul_mem _ (bL 1).2)
      exact hw hw_mem
    rw [hc2, zero_smul, add_zero] at hc'
    have hL0 : ∑ j : Fin 2, c j.castSucc • bL j = 0 := by
      apply Subtype.ext
      simpa [Fin.sum_univ_two] using hc'
    have h01 := Fintype.linearIndependent_iff.mp bL.linearIndependent _ hL0
    intro i; fin_cases i
    · exact h01 0
    · exact h01 1
    · exact hc2
  let b3 : Module.Basis (Fin 3) D (Fin 3 → D) :=
    basisOfLinearIndependentOfCardEqFinrank hf_li (by simp)
  let T : (Fin 3 → D) ≃ₗ[D] (Fin 3 → D) :=
    (Pi.basisFun D (Fin 3)).equiv b3 (Equiv.refl (Fin 3))
  refine ⟨T, Subtype.ext ?_⟩
  change (stdLine (D := D) 2).1.map T.toLinearMap = l.1
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨v, hv, rfl⟩
    have hv_dec : v = v 0 • Pi.basisFun D (Fin 3) 0 + v 1 • Pi.basisFun D (Fin 3) 1 := by
      ext i; fin_cases i
      · simp [Pi.basisFun_apply]
      · simp [Pi.basisFun_apply]
      · have hv2 : v 2 = 0 := hv
        simp [Pi.basisFun_apply, hv2]
    rw [hv_dec, map_add, map_smul, map_smul]
    simp only [LinearEquiv.coe_coe, T, Module.Basis.equiv_apply, Equiv.refl_apply, b3,
      coe_basisOfLinearIndependentOfCardEqFinrank, f]
    exact l.1.add_mem (l.1.smul_mem _ (bL 0).2) (l.1.smul_mem _ (bL 1).2)
  · rw [← (T.submoduleMap (stdLine 2).1).finrank_eq, (stdLine 2).2, l.2]

/-- Part 4: For every projective line `l`, `PJ(l) = PGL₂(D)`. -/
private lemma isProjectivity_iff_isPGL2 (l : ProjLine D) (φ : Equiv.Perm (linePoints l)) :
    IsProjectivity φ ↔ IsPGL2 l φ := by
  refine ⟨isPGL2_of_isProjectivity, fun hφ => ?_⟩
  obtain ⟨S, hS⟩ := hφ
  have hφ_eq : φ = projEquivOfLinearEquiv S := projEquivOfLinearEquiv_eq_of_induced S hS
  obtain ⟨T, hTl⟩ := exists_linearEquiv_map_stdLine2 l
  subst hTl
  let e : (stdLine (D := D) 2).1 ≃ₗ[D] (mapLineLinear T (stdLine 2)).1 :=
    mapLineSubmoduleEquiv T (stdLine 2)
  let S₀ : (stdLine (D := D) 2).1 ≃ₗ[D] (stdLine (D := D) 2).1 :=
    e.trans (S.trans e.symm)
  have hproj0 : IsProjectivity (projEquivOfLinearEquiv S₀) :=
    isProjectivity_of_linearEquiv_stdLine2 S₀
  have hconj := isProjectivity_conj T hproj0
  have heq : (mapLineEquiv T (stdLine 2)).symm.trans
      ((projEquivOfLinearEquiv S₀).trans (mapLineEquiv T (stdLine 2))) =
      projEquivOfLinearEquiv S := by
    dsimp only [mapLineEquiv, S₀]
    rw [projEquivOfLinearEquiv_trans, projEquivOfLinearEquiv_trans]
    ext y
    simp only [Equiv.trans_apply]
    have h1 : projEquivOfLinearEquiv e ((projEquivOfLinearEquiv e).symm y) = y :=
      Equiv.apply_symm_apply _ y
    have h2 : projEquivOfLinearEquiv e.symm = (projEquivOfLinearEquiv e).symm := rfl
    change (projEquivOfLinearEquiv e
      (projEquivOfLinearEquiv e.symm
        (projEquivOfLinearEquiv S
          (projEquivOfLinearEquiv e ((projEquivOfLinearEquiv e).symm y))))).1 = _
    rw [h1, h2, Equiv.apply_symm_apply]
  rw [hφ_eq, ← heq]
  exact hconj

private lemma exists_point_not_on_two_lines {l₁ l₂ : ProjLine D} (hne : l₁ ≠ l₂) :
    ∃ P : ℙ D (Fin 3 → D), P ∉ linePoints l₁ ∧ P ∉ linePoints l₂ := by
  have hnot1 : ¬ l₁.1 ≤ l₂.1 := fun h =>
    hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (l₁.2.trans l₂.2.symm)))
  have hnot2 : ¬ l₂.1 ≤ l₁.1 := fun h =>
    hne (Subtype.ext (Submodule.eq_of_le_of_finrank_eq h (l₂.2.trans l₁.2.symm)).symm)
  obtain ⟨u, hu1, hu2⟩ := SetLike.not_le_iff_exists.mp hnot1
  obtain ⟨v, hv2, hv1⟩ := SetLike.not_le_iff_exists.mp hnot2
  have huv_ne : u + v ≠ 0 := by
    intro h0
    have hv_eq : v = -u := eq_neg_of_add_eq_zero_right h0
    exact hv1 (hv_eq ▸ l₁.1.neg_mem hu1)
  refine ⟨Projectivization.mk D (u + v) huv_ne, ?_, ?_⟩
  · rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    intro hmem
    have : v = (u + v) - u := by abel
    exact hv1 (this ▸ l₁.1.sub_mem hmem hu1)
  · rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
    intro hmem
    have : u = (u + v) - v := by abel
    exact hu2 (this ▸ l₂.1.sub_mem hmem hv2)

/-- Part 1: `PC(ℙ²(D)) = PGL₃(D)`. -/
private lemma isProjCollineation_iff_isPGL3 (g : Equiv.Perm (ℙ D (Fin 3 → D))) :
    IsProjCollineation g ↔ IsPGL3 g := by
  constructor
  · rintro ⟨hg_coll, hg_proj⟩
    obtain ⟨σ, T, hT, hgT⟩ := (isCollineation_iff_isPΓL3 g).mp hg_coll
    have : RingHomSurjective σ.toRingHom := ⟨σ.surjective⟩
    let l₀ : ProjLine D := stdLine 2
    obtain ⟨l', hl'⟩ := hg_coll l₀
    obtain ⟨φ, hφ_val, hφ_proj⟩ := hg_proj l₀ l' hl'
    obtain ⟨S, hS⟩ := isProjectivity_inducedByLinearIso hφ_proj
    have hT_mem : ∀ v : l₀.1, T (v : Fin 3 → D) ∈ l'.1 := by
      intro v
      by_cases hv : (v : Fin 3 → D) = 0
      · rw [hv, map_zero]; exact l'.1.zero_mem
      · let x : linePoints l₀ := ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
          rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
          exact v.2⟩
        have hgx : g x.1 ∈ linePoints l' := by
          rw [← hl']; exact ⟨x.1, x.2, rfl⟩
        rw [hgT x.1, Projectivization.map_mk, mem_linePoints_iff,
          Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem] at hgx
        exact hgx
    let T₀ : l₀.1 →ₛₗ[σ.toRingHom] l'.1 :=
      { toFun := fun v => ⟨T v, hT_mem v⟩
        map_add' := fun u v => Subtype.ext (T.map_add u v)
        map_smul' := fun c v => Subtype.ext (T.map_smulₛₗ c v) }
    have hT₀_inj : Function.Injective T₀ := fun u v h =>
      Subtype.ext (hT.1 (congrArg Subtype.val h))
    have hT₀_surj : Function.Surjective T₀ := by
      intro ⟨w, hw⟩
      obtain ⟨v, rfl⟩ := hT.2 w
      have hv_mem : v ∈ l₀.1 := by
        by_cases hv0 : v = 0
        · rw [hv0]; exact l₀.1.zero_mem
        · have hTv0 : T v ≠ 0 := fun h => hv0 ((map_eq_zero_iff T hT.1).mp h)
          have hmem' : Projectivization.mk D (T v) hTv0 ∈ linePoints l' := by
            rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
            exact hw
          rw [← hl'] at hmem'
          obtain ⟨q, hq, hgq⟩ := hmem'
          have hgp : g (Projectivization.mk D v hv0) = Projectivization.mk D (T v) hTv0 := by
            rw [hgT, Projectivization.map_mk]
          have hpq : Projectivization.mk D v hv0 = q := g.injective (hgp.trans hgq.symm)
          rw [← hpq, mem_linePoints_iff, Projectivization.submodule_mk,
            Submodule.span_singleton_le_iff_mem] at hq
          exact hq
      exact ⟨⟨v, hv_mem⟩, rfl⟩
    let U : l₀.1 →ₛₗ[σ.toRingHom] l₀.1 := S.symm.toLinearMap.comp T₀
    have hU_bij : Function.Bijective U := S.symm.bijective.comp ⟨hT₀_inj, hT₀_surj⟩
    have hU_id : ∀ v : l₀.1, v ≠ 0 → ∃ a : D, U v = a • v := by
      intro v hv
      have hv' : (v : Fin 3 → D) ≠ 0 := fun h => hv (Subtype.ext h)
      let x : linePoints l₀ := ⟨Projectivization.mk D (v : Fin 3 → D) hv', by
        rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
        exact v.2⟩
      have h1 : (φ x).1 = Projectivization.mk D (S v : Fin 3 → D) (fun h => hv' (by
          have h0 : S v = 0 := Subtype.ext h
          exact congrArg Subtype.val ((map_eq_zero_iff S S.injective).mp h0))) := hS v hv'
      have h2 : (φ x).1 = Projectivization.mk D (T₀ v : Fin 3 → D) (fun h => hv' (by
          have h0 : T₀ v = 0 := Subtype.ext h
          exact congrArg Subtype.val ((map_eq_zero_iff T₀ hT₀_inj).mp h0))) := by
        rw [hφ_val x, hgT x.1, Projectivization.map_mk]; rfl
      have hmk := h1.symm.trans h2
      rw [Projectivization.mk_eq_mk_iff'] at hmk
      obtain ⟨a, ha⟩ := hmk
      have ha' : a • T₀ v = S v := Subtype.ext ha
      have ha0 : a ≠ 0 := fun h0 => hv (by
        rw [h0, zero_smul] at ha'
        exact (map_eq_zero_iff S S.injective).mp ha'.symm)
      refine ⟨a⁻¹, ?_⟩
      change S.symm (T₀ v) = a⁻¹ • v
      have hstep := congrArg (fun z => S.symm (a⁻¹ • z)) ha'
      simp only [map_smul, smul_smul, inv_mul_cancel₀ ha0, one_smul,
        LinearEquiv.symm_apply_apply] at hstep
      exact hstep
    obtain ⟨c, _, hc⟩ := semilinear_id_iff_inner (by rw [l₀.2]) U hU_bij hU_id
    exact isPGL3_of_inner T hT hgT hc
  · intro hg
    refine ⟨isCollineation_of_isPGL3 hg, fun l l' hll' => ?_⟩
    obtain ⟨T, hgT⟩ := hg
    have hl'_eq : mapLineLinear T l = l' := by
      apply Subtype.ext
      have hpts : linePoints (mapLineLinear T l) = linePoints l' := by
        rw [← hll']
        ext q
        constructor
        · intro hq
          let p := Projectivization.map T.symm.toLinearMap T.symm.injective q
          have hpq : Projectivization.map T.toLinearMap T.injective p = q := by
            have hall : ∀ r : ℙ D (Fin 3 → D),
                Projectivization.map T.toLinearMap T.injective
                  (Projectivization.map T.symm.toLinearMap T.symm.injective r) = r := fun r =>
              Projectivization.ind (fun v hv => by
                rw [Projectivization.map_mk, Projectivization.map_mk]
                congr 1
                exact T.apply_symm_apply v) r
            exact hall q
          refine ⟨p, ?_, by rw [hgT, hpq]⟩
          exact (mem_mapLineLinear_iff T l p).mp (hpq.symm ▸ hq)
        · rintro ⟨p, hp, rfl⟩
          rw [hgT]
          exact (mem_mapLineLinear_iff T l p).mpr hp
      ext v
      by_cases hv : v = 0
      · simp [hv]
      · have := Set.ext_iff.mp hpts (Projectivization.mk D v hv)
        simpa only [mem_linePoints_iff, Projectivization.submodule_mk,
          Submodule.span_singleton_le_iff_mem] using this
    by_cases heq : l = l'
    · subst heq
      have hS_sub : l.1.map T.toLinearMap = l.1 := congrArg Subtype.val hl'_eq
      let S : l.1 ≃ₗ[D] l.1 := (T.submoduleMap l.1).trans (LinearEquiv.ofEq _ _ hS_sub)
      refine ⟨projEquivOfLinearEquiv S, fun x => ?_, ?_⟩
      · have hx_mem : x.1.rep ∈ l.1 := by
          have := x.2
          rw [mem_linePoints_iff, Projectivization.submodule_eq, Submodule.span_singleton_le_iff_mem] at this
          exact this
        let v : l.1 := ⟨x.1.rep, hx_mem⟩
        have hv : (v : Fin 3 → D) ≠ 0 := x.1.rep_nonzero
        have hx_eq : x = ⟨Projectivization.mk D (v : Fin 3 → D) hv, by
            rw [mem_linePoints_iff, Projectivization.submodule_mk, Submodule.span_singleton_le_iff_mem]
            exact v.2⟩ := Subtype.ext (Projectivization.mk_rep x.1).symm
        rw [hx_eq, projEquivOfLinearEquiv_mk, hgT, Projectivization.map_mk]
        rfl
      · rw [isProjectivity_iff_isPGL2]
        exact ⟨S, fun v hv => projEquivOfLinearEquiv_mk S v hv⟩
    · subst hl'_eq
      let φ : linePoints l ≃ linePoints (mapLineLinear T l) := mapLineEquiv T l
      refine ⟨φ, fun x => (mapLineEquiv_val T l x).trans (hgT x.1).symm, ?_⟩
      obtain ⟨P, hPl, hPl'⟩ := exists_point_not_on_two_lines heq
      obtain ⟨Sπ, hSπ⟩ := linearProj_persp_equiv hPl' hPl
      let π : linePoints (mapLineLinear T l) ≃ linePoints l := projEquivOfLinearEquiv Sπ
      have hπ_persp : IsPerspectivity (mapLineLinear T l) l P π := by
        apply isPerspectivity_of_linearEquiv P hPl' hPl Sπ
        intro v
        have h1 : (Sπ v : Fin 3 → D) = ((Sπ v : Fin 3 → D) - (v : Fin 3 → D)) + (v : Fin 3 → D) := by
          abel
        rw [h1]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (hSπ v))
          (Submodule.mem_sup_right (Submodule.subset_span rfl))
      have hcomp_proj : IsProjectivity (φ.trans π) := by
        rw [isProjectivity_iff_isPGL2]
        refine ⟨(mapLineSubmoduleEquiv T l).trans Sπ, fun v hv => ?_⟩
        have h1 := projEquivOfLinearEquiv_trans (mapLineSubmoduleEquiv T l) Sπ
        have h2 := projEquivOfLinearEquiv_mk ((mapLineSubmoduleEquiv T l).trans Sπ) v hv
        rw [h1] at h2
        exact h2
      have hback := isProjectivity_trans hcomp_proj
        (isProjectivity_of_persp (isPerspectivity_symm hπ_persp))
      have hsimp : (φ.trans π).trans π.symm = φ := by
        ext x; simp
      rwa [hsimp] at hback

end Projectivities

/-! ### Section 4: Main Theorem Assembly -/

private theorem main_proof :
    (∀ (D : Type*) [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))),
      IsProjCollineation g ↔ IsPGL3 g) ∧
    (∀ (D : Type*) [DivisionRing D] (g : Equiv.Perm (ℙ D (Fin 3 → D))),
      IsCollineation g ↔ IsPΓL3 g) ∧
    (∀ (D : Type*) [DivisionRing D],
      (∀ g : Equiv.Perm (ℙ D (Fin 3 → D)), IsCollineation g ↔ IsPGL3 g) ↔
        ∀ σ : D ≃+* D, ∃ c : Dˣ, ∀ a : D, σ a = (c : D) * a * (c⁻¹ : D)) ∧
    (∀ (D : Type*) [DivisionRing D] (l : ProjLine D) (φ : Equiv.Perm (linePoints l)),
      IsProjectivity φ ↔ IsPGL2 l φ) :=
  ⟨fun _ _ g => isProjCollineation_iff_isPGL3 g,
   fun _ _ g => isCollineation_iff_isPΓL3 g,
   fun _ _ => aut_eq_pgl3_iff_inner,
   fun _ _ l φ => isProjectivity_iff_isPGL2 l φ⟩

end OMA.P_mo_409789

theorem OMA.solution : type_of% @OMA.S_mo_409789.main := OMA.P_mo_409789.main_proof
