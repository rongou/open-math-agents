import OMAStatements.S_mo_325857
import Mathlib

-- Problem: mo-325857
-- Upstream: https://mathoverflow.net/questions/325857
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_325857
open OMA.S_mo_325857

theorem free_of_max {R : Type} [CommRing R] (I : Ideal R) [I.IsMaximal] (n : ℕ) :
    Module.Free (R ⧸ I) (ConormalGraded I n) := by
  let _ : Field (R ⧸ I) := Ideal.Quotient.field I
  exact Module.Free.of_divisionRing _ _

theorem mem_smul_top {R : Type} [CommRing R] (I : Ideal R) (n : ℕ) (y : ↥(I ^ n))
    (h : y ∈ (I • ⊤ : Submodule R ↥(I ^ n))) : (y : R) ∈ I ^ (n + 1) := by
  have := Submodule.mem_map_of_mem (f := (I ^ n).subtype) h
  rw [Submodule.map_smul'', Submodule.map_subtype_top, Ideal.smul_eq_mul, ← pow_succ'] at this
  exact this

theorem local_of_sq {R : Type} [CommRing R] [Nontrivial R]
    (h : ∀ a : R, a * a = 1 ∨ (1 - a) * (1 - a) = 1) : IsLocalRing R := by
  apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self
  intro a
  rcases h a with h | h
  · exact Or.inl (IsUnit.of_mul_eq_one _ h)
  · exact Or.inr (IsUnit.of_mul_eq_one _ h)

end OMA.Aux_mo_325857

theorem OMA.solution : type_of% @OMA.S_mo_325857.main := by
  open OMA.S_mo_325857 OMA.Aux_mo_325857 in
  refine ⟨fun R _ _ n => free_of_max _ n, ?_, ?_, ?_⟩
  · intro R _ x hx n
    have hg : x ^ n ∈ Ideal.span {x} ^ n := Ideal.pow_mem_pow (Ideal.mem_span_singleton_self x) n
    let v : ConormalGraded (Ideal.span {x}) n := Submodule.Quotient.mk ⟨x ^ n, hg⟩
    have hxn : x ^ n ∈ nonZeroDivisors R := pow_mem hx n
    have inj : Function.Injective
        (LinearMap.toSpanSingleton (R ⧸ Ideal.span {x}) (ConormalGraded (Ideal.span {x}) n) v) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro r hr
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
      have h0 : Submodule.Quotient.mk (p := (Ideal.span {x} • ⊤ : Submodule R ↥(Ideal.span {x} ^ n)))
          (a • (⟨x ^ n, hg⟩ : ↥(Ideal.span {x} ^ n))) = 0 := hr
      rw [Submodule.Quotient.mk_eq_zero] at h0
      have h1 := mem_smul_top _ n _ h0
      rw [Ideal.span_singleton_pow] at h1
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp h1
      simp only [Submodule.coe_smul, smul_eq_mul] at hc
      have h2 : (a - c * x) * x ^ n = 0 := by rw [sub_mul, ← hc]; ring
      have h3 := (mem_nonZeroDivisors_iff_right.mp hxn) _ h2
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      exact ⟨c, by linear_combination -h3⟩
    have surj : Function.Surjective
        (LinearMap.toSpanSingleton (R ⧸ Ideal.span {x}) (ConormalGraded (Ideal.span {x}) n) v) := by
      intro m
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      have hy : (y : R) ∈ Ideal.span {x ^ n} := by rw [← Ideal.span_singleton_pow]; exact y.2
      obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hy
      refine ⟨Ideal.Quotient.mk _ b, ?_⟩
      show Submodule.Quotient.mk (b • (⟨x ^ n, hg⟩ : ↥(Ideal.span {x} ^ n))) = Submodule.Quotient.mk y
      congr 1
      ext
      simp [hb]
    exact Module.Free.of_equiv (LinearEquiv.ofBijective _ ⟨inj, surj⟩)
  · have hmem : ∀ x : ZMod 4, x ∈ Ideal.span {(2 : ZMod 4)} ↔ ∃ a : ZMod 4, a * 2 = x :=
      fun x => Ideal.mem_span_singleton'
    have hmax : (Ideal.span {(2 : ZMod 4)}).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨by rw [hmem]; decide, fun J x _ hx hxJ => ?_⟩
      have key : ∀ y : ZMod 4, ¬ (∃ a : ZMod 4, a * 2 = y) → y * y = 1 := by decide
      have : x * x = 1 := key x (by rwa [hmem] at hx)
      rw [← this]
      exact J.mul_mem_left x hxJ
    have : Fact (1 < 4) := ⟨by norm_num⟩
    refine ⟨local_of_sq (by decide), inferInstance, hmax, fun n => free_of_max _ n, ?_⟩
    rintro ⟨rs, hreg, hI⟩
    cases rs with
    | nil =>
      rw [Ideal.ofList_nil] at hI
      have : (2 : ZMod 4) ∈ (⊥ : Ideal (ZMod 4)) := by rw [hI]; exact Ideal.mem_span_singleton_self 2
      rw [Ideal.mem_bot] at this
      exact absurd this (by decide)
    | cons r rs =>
      have hr : r ∈ Ideal.span {(2 : ZMod 4)} := by
        rw [← hI]; exact Ideal.subset_span (List.mem_cons_self)
      have hsr := ((RingTheory.Sequence.isWeaklyRegular_cons_iff (ZMod 4) r rs).mp
        hreg.toIsWeaklyRegular).1
      have : r • (2 : ZMod 4) = r • 0 := by
        have key : ∀ a : ZMod 4, (a * 2) • (2 : ZMod 4) = (a * 2) • 0 := by decide
        obtain ⟨a, ha⟩ := (hmem r).mp hr
        rw [← ha]; exact key a
      exact absurd (hsr this) (by decide)
  · have hmem : ∀ x : ZMod 8, x ∈ Ideal.span {(2 : ZMod 8)} ↔ ∃ a : ZMod 8, a * 2 = x :=
      fun x => Ideal.mem_span_singleton'
    have hmax : (Ideal.span {(2 : ZMod 8)}).IsMaximal := by
      rw [Ideal.isMaximal_iff]
      refine ⟨by rw [hmem]; decide, fun J x _ hx hxJ => ?_⟩
      have key : ∀ y : ZMod 8, ¬ (∃ a : ZMod 8, a * 2 = y) → y * y = 1 := by decide
      have : x * x = 1 := key x (by rwa [hmem] at hx)
      rw [← this]
      exact J.mul_mem_left x hxJ
    have : Fact (1 < 8) := ⟨by norm_num⟩
    refine ⟨local_of_sq (by decide), inferInstance, hmax, ?_, ?_⟩
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact (hmem 4).mpr ⟨2, by decide⟩
    · intro hfree
      set I : Ideal (ZMod 8) := Ideal.span {(4 : ZMod 8)} with hIdef
      have h4 : (4 : ZMod 8) ∈ I ^ 1 := by rw [pow_one]; exact Ideal.mem_span_singleton_self 4
      let v0 : ConormalGraded I 1 := Submodule.Quotient.mk ⟨4, h4⟩
      have hv0 : v0 ≠ 0 := by
        intro h
        rw [Submodule.Quotient.mk_eq_zero] at h
        have h1 := mem_smul_top I 1 _ h
        change (4 : ZMod 8) ∈ I ^ (1 + 1) at h1
        rw [hIdef, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h1
        revert h1; decide
      have hkill : ∀ m : ConormalGraded I 1, (2 : ZMod 8 ⧸ I) • m = 0 := by
        intro m
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ m
        have e2 : (2 : ZMod 8 ⧸ I) = Ideal.Quotient.mk I 2 := (map_ofNat _ 2).symm
        rw [e2]
        show Submodule.Quotient.mk (p := (I • ⊤ : Submodule (ZMod 8) ↥(I ^ 1))) ((2 : ZMod 8) • y) = 0
        have : (2 : ZMod 8) • y = 0 := by
          obtain ⟨yv, hyv⟩ := y
          rw [pow_one, hIdef, Ideal.mem_span_singleton'] at hyv
          obtain ⟨a, ha⟩ := hyv
          ext
          simp only [SetLike.mk_smul_mk, smul_eq_mul, ZeroMemClass.coe_zero]
          rw [← ha]
          have key : ∀ c : ZMod 8, 2 * (c * 4) = 0 := by decide
          exact key a
        rw [this, Submodule.Quotient.mk_zero]
      have h2ne : (2 : ZMod 8 ⧸ I) ≠ 0 := by
        rw [← map_ofNat (Ideal.Quotient.mk I) 2, Ne, Ideal.Quotient.eq_zero_iff_mem, hIdef,
          Ideal.mem_span_singleton']
        decide
      let b := Module.Free.chooseBasis (ZMod 8 ⧸ I) (ConormalGraded I 1)
      have hne : Nonempty (Module.Free.ChooseBasisIndex (ZMod 8 ⧸ I) (ConormalGraded I 1)) := by
        by_contra hne
        rw [not_nonempty_iff] at hne
        apply hv0
        apply b.repr.injective
        ext i
        exact hne.elim i
      obtain ⟨i⟩ := hne
      have := congrArg (fun m => b.repr m i) (hkill (b i))
      simp only [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
      exact h2ne this
