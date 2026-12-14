-- Upstream: statements/mse-2994725.lean (declaration OMA.S_mse_2994725.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mse_2994725
import Mathlib

open CategoryTheory CategoryTheory.Limits
open OMA.S_mse_2994725

namespace SB2994725

universe u

lemma comp_zero_iff {A B C : GrpCat.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    f ≫ g = 0 ↔ ∀ x, g.hom (f.hom x) = 1 := by
  constructor
  · intro h x
    have := congrArg (fun k : A ⟶ C => k.hom x) h
    exact this
  · intro h
    apply GrpCat.ext
    intro x
    exact h x

lemma range_le_ker {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q} (w : i ≫ q = 0) :
    i.hom.range ≤ q.hom.ker := by
  rintro _ ⟨y, rfl⟩
  exact MonoidHom.mem_ker.2 ((comp_zero_iff i q).1 w y)

lemma ker_le_range {K X Q : GrpCat.{u}} {i : K ⟶ X} {q : X ⟶ Q}
    (h : IsKernelInclusion i q) : q.hom.ker ≤ i.hom.range := by
  obtain ⟨w, ⟨hl⟩⟩ := h
  intro x hx
  let ι : GrpCat.of q.hom.ker ⟶ X := GrpCat.ofHom q.hom.ker.subtype
  have hι : ι ≫ q = 0 := (comp_zero_iff _ _).2 (fun y => MonoidHom.mem_ker.1 y.2)
  obtain ⟨l, hl'⟩ := KernelFork.IsLimit.lift' hl ι hι
  refine ⟨l.hom ⟨x, hx⟩, ?_⟩
  have := congrArg (fun k : GrpCat.of q.hom.ker ⟶ X => k.hom ⟨x, hx⟩) hl'
  exact this

noncomputable def liftHom {A K X : GrpCat.{u}} (i : K ⟶ X) (hi : Function.Injective i.hom)
    (k : A ⟶ X) (hk : ∀ a, k.hom a ∈ i.hom.range) : A ⟶ K :=
  GrpCat.ofHom ((MonoidHom.ofInjective hi).symm.toMonoidHom.comp (k.hom.codRestrict _ hk))

lemma liftHom_fac {A K X : GrpCat.{u}} (i : K ⟶ X) (hi : Function.Injective i.hom)
    (k : A ⟶ X) (hk : ∀ a, k.hom a ∈ i.hom.range) : liftHom i hi k hk ≫ i = k := by
  apply GrpCat.ext
  intro a
  show i.hom ((MonoidHom.ofInjective hi).symm ⟨k.hom a, hk a⟩) = k.hom a
  have := MonoidHom.ofInjective_apply hi (x := (MonoidHom.ofInjective hi).symm ⟨k.hom a, hk a⟩)
  rw [MulEquiv.apply_symm_apply] at this
  exact this.symm

lemma kerIncl {K X Q : GrpCat.{u}} (i : K ⟶ X) (q : X ⟶ Q) (hi : Function.Injective i.hom)
    (hr : i.hom.range = q.hom.ker) : IsKernelInclusion i q := by
  have w : i ≫ q = 0 := (comp_zero_iff i q).2 (fun y => by
    have : i.hom y ∈ q.hom.ker := hr ▸ ⟨y, rfl⟩
    exact MonoidHom.mem_ker.1 this)
  have : Mono i := (GrpCat.mono_iff_injective i).2 hi
  refine ⟨w, ⟨KernelFork.IsLimit.ofι' i w (fun {A} k hk => ⟨liftHom i hi k (fun a => by
    rw [hr]; exact MonoidHom.mem_ker.2 ((comp_zero_iff k q).1 hk a)), liftHom_fac _ _ _ _⟩)⟩⟩

lemma solv_of_cs {X : GrpCat.{u}} (h : CategoricalSolvable AbelianQuotient X) :
    Group.IsSolvable X := by
  induction h with
  | zero hX =>
    have := GrpCat.subsingleton_of_isZero hX
    exact Group.isSolvable_of_comm (fun a b => Subsingleton.elim _ _)
  | @extension K Y Q i q hk _ hA _ ih =>
    obtain ⟨A, ⟨e⟩⟩ := hA
    have hx : ∀ z : Q, e.hom.hom (e.inv.hom z) = z := fun z =>
      congrArg (fun k : Q ⟶ Q => k.hom z) e.inv_hom_id
    have : Group.IsSolvable Q := Group.isSolvable_of_comm (fun a b => by
      have := congrArg e.hom.hom (@mul_comm A _ (e.inv.hom a) (e.inv.hom b))
      rw [map_mul, map_mul, hx, hx] at this
      exact this)
    have := ih
    exact Group.isSolvable_of_ker_le_range i.hom q.hom (ker_le_range hk)

lemma ds_sub (G : Type u) [Group G] (n : ℕ) :
    (derivedSeries (commutator G) n).map (commutator G).subtype = derivedSeries G (n + 1) := by
  induction n with
  | zero =>
    rw [derivedSeries_zero, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
      derivedSeries_succ, derivedSeries_zero]
    rfl
  | succ n ih =>
    rw [derivedSeries_succ, Subgroup.map_commutator, ih, derivedSeries_succ G (n + 1)]

lemma cs_of_ds : ∀ (n : ℕ) (X : GrpCat.{u}), derivedSeries X n = ⊥ →
    CategoricalSolvable AbelianQuotient X
  | 0, X, h => by
    apply CategoricalSolvable.zero
    have : Subsingleton X := ⟨fun a b => by
      have ha : a ∈ (⊥ : Subgroup X) := h ▸ Subgroup.mem_top a
      have hb : b ∈ (⊥ : Subgroup X) := h ▸ Subgroup.mem_top b
      rw [Subgroup.mem_bot.1 ha, Subgroup.mem_bot.1 hb]⟩
    exact GrpCat.isZero_of_subsingleton X
  | n + 1, X, h => by
    have hK : derivedSeries (commutator X) n = ⊥ :=
      (Subgroup.map_eq_bot_iff_of_injective _ (commutator X).subtype_injective).1
        (by rw [ds_sub]; exact h)
    refine CategoricalSolvable.extension (K := GrpCat.of (commutator X))
      (Q := GrpCat.of (Abelianization X))
      (GrpCat.ofHom (commutator X).subtype) (GrpCat.ofHom Abelianization.of)
      (kerIncl _ _ Subtype.val_injective ?_) ?_ ?_ (cs_of_ds n (GrpCat.of (commutator X)) hK)
    · show (commutator X).subtype.range = (Abelianization.of : X →* Abelianization X).ker
      rw [Subgroup.range_subtype, Abelianization.ker_of]
    · rw [GrpCat.epi_iff_surjective]
      exact QuotientGroup.mk'_surjective (commutator X)
    · exact ⟨CommGrpCat.of (Abelianization X), ⟨Iso.refl _⟩⟩

lemma part1 (X : GrpCat.{u}) : CategoricalSolvable AbelianQuotient X ↔ Group.IsSolvable X :=
  ⟨solv_of_cs, fun h => by
    obtain ⟨n, hn⟩ := h.solvable
    exact cs_of_ds n X hn⟩

end SB2994725

theorem OMA.solution : type_of% @OMA.S_mse_2994725.main := by
  intro X
  refine ⟨SB2994725.part1 X, ⟨?_, ?_⟩⟩
  · rintro ⟨K, Q, i, q, hk, _, hfin, hK⟩
    have : Group.IsSolvable K := SB2994725.solv_of_cs hK
    have : Finite Q := Finite.of_injective
      (fun g : Q => (GrpCat.ofHom (FreeGroup.lift (fun _ => g)) : GroupProbe ⟶ Q)) (by
        intro a b hab
        have := congrArg (fun k : GroupProbe ⟶ Q => k.hom (FreeGroup.of PUnit.unit)) hab
        simpa using this)
    have h2 := SB2994725.ker_le_range hk
    obtain ⟨w, _⟩ := hk
    have hH : i.hom.range = q.hom.ker :=
      le_antisymm (SB2994725.range_le_ker w) h2
    refine ⟨i.hom.range, ?_, ?_⟩
    · rw [hH]; infer_instance
    · exact Group.isSolvable_of_surjective (f := i.hom.rangeRestrict)
        (MonoidHom.rangeRestrict_surjective _)
  · rintro ⟨H, hfi, hs⟩
    have hNs : Group.IsSolvable H.normalCore :=
      Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective (Subgroup.normalCore_le H))
    refine ⟨GrpCat.of H.normalCore, GrpCat.of (X ⧸ H.normalCore),
      GrpCat.ofHom H.normalCore.subtype, GrpCat.ofHom (QuotientGroup.mk' H.normalCore),
      SB2994725.kerIncl _ _ Subtype.val_injective ?_, ?_, ?_, (SB2994725.part1 _).2 hNs⟩
    · show H.normalCore.subtype.range = (QuotientGroup.mk' H.normalCore).ker
      rw [Subgroup.range_subtype, QuotientGroup.ker_mk']
    · rw [GrpCat.epi_iff_surjective]
      exact QuotientGroup.mk'_surjective _
    · refine Finite.of_injective
        (fun f : GroupProbe ⟶ GrpCat.of (X ⧸ H.normalCore) =>
          (f.hom (FreeGroup.of PUnit.unit) : X ⧸ H.normalCore)) ?_
      intro f g hfg
      have : f.hom = g.hom := FreeGroup.ext_hom f.hom g.hom (fun a => by cases a; exact hfg)
      exact GrpCat.ext (fun x => congrArg (fun φ => φ x) this)
