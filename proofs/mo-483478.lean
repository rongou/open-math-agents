import OMAStatements.S_mo_483478
import Mathlib

-- Problem: mo-483478
-- Upstream: https://mathoverflow.net/questions/483478
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_483478

open OMA.S_mo_483478
open MonoidAlgebra

section General

variable {R G : Type} [CommRing R] [Group G] [Fintype G]

lemma norm_coeff (g : G) : (normElement R G).coeff g = 1 := by
  classical
  simp [normElement, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single,
    Finsupp.single_apply]

lemma left_norm (g : G) : single g (1 : R) * normElement R G = normElement R G := by
  ext h
  simp [norm_coeff]

lemma norm_right (r : R) : normElement R G * single 1 r =
    r • normElement R G := by
  ext h
  simp [norm_coeff]

omit [Fintype G] in
lemma fixed_coeff (x : MonoidAlgebra R G)
    (hx : ∀ g : G, single g (1 : R) * x = x) (g : G) :
    x.coeff g = x.coeff 1 := by
  have h := congrArg (fun a : MonoidAlgebra R G => a.coeff g) (hx g)
  simpa using h.symm

lemma regular_norm (x : MonoidAlgebra R G)
    (hx : ∀ g : G, single g (1 : R) * x = x) :
    normElement R G * single 1 (x.coeff 1) = x := by
  ext g
  simp [norm_coeff, fixed_coeff x hx g]

lemma vanish_of_norm (M : Type) [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (h : ∀ m : M, (∀ g : G, single g (1 : R) • m = m) →
      ∃ y : M, normElement R G • y = m) :
    Subsingleton (tateZero R G M) := by
  change Subsingleton (invariants R G M ⧸
    (normRange R G M).comap (invariants R G M).subtype)
  apply QuotientAddGroup.subsingleton_iff.mpr
  ext m
  change (∃ y : M, normElement R G • y = m.val) ↔ True
  exact iff_true_intro (h m.val m.property)

lemma projective_vanish (P : Type) [AddCommGroup P] [Module (MonoidAlgebra R G) P]
    [Module.Projective (MonoidAlgebra R G) P] :
    Subsingleton (tateZero R G P) := by
  classical
  apply vanish_of_norm
  intro m hm
  obtain ⟨s, hs⟩ := Module.Projective.out (R := MonoidAlgebra R G) (P := P)
  have hf (p : P) (g : G) : single g (1 : R) * s m p = s m p := by
    have h := congrArg (fun f : P →₀ MonoidAlgebra R G => f p)
      ((s.map_smul (single g (1 : R)) m).symm.trans (congrArg s (hm g)))
    simpa [smul_eq_mul] using h
  let y := (s m).mapRange (fun a => single (1 : G) (a.coeff 1)) (by simp)
  have hy : normElement R G • y = s m := by
    apply Finsupp.ext
    intro p
    change normElement R G * single 1 ((s m p).coeff 1) = s m p
    exact regular_norm _ (hf p)
  let f := Finsupp.linearCombination (MonoidAlgebra R G) (id : P → P)
  refine ⟨f y, ?_⟩
  rw [← map_smul, hy]
  exact hs m

noncomputable def actionMap (M : Type) [AddCommGroup M] [Module (MonoidAlgebra R G) M] (m : M) :
    MonoidAlgebra R G →ₗ[MonoidAlgebra R G] M where
  toFun a := a • m
  map_add' a b := add_smul a b m
  map_smul' a b := mul_smul a b m

lemma act_of_fixed {M : Type} [AddCommGroup M] [Module (MonoidAlgebra R G) M]
    (m : M) (hm : ∀ g : G, single g (1 : R) • m = m)
    (a : MonoidAlgebra R G) :
    a • m = single (1 : G) ((a * normElement R G).coeff 1) • m := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [add_smul, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply,
      MonoidAlgebra.single_add, ha, hb]
  | single g r =>
    rw [MonoidAlgebra.coeff_single_mul_apply, norm_coeff, mul_one]
    calc
      single g r • m = (single (1 : G) r * single g 1) • m := by simp
      _ = _ := by rw [mul_smul, hm]

lemma injective_vanish (Q : Type) [AddCommGroup Q] [Module (MonoidAlgebra R G) Q]
    [Module.Injective (MonoidAlgebra R G) Q] :
    Subsingleton (tateZero R G Q) := by
  classical
  apply vanish_of_norm
  intro m hm
  let n := actionMap (R := R) (G := G) (MonoidAlgebra R G) (normElement R G)
  let f := actionMap (R := R) (G := G) Q m
  have hk : LinearMap.ker n ≤ LinearMap.ker f := by
    intro a ha
    change a * normElement R G = 0 at ha
    change a • m = 0
    rw [act_of_fixed m hm, ha]
    simp
  let d := ((LinearMap.ker n).liftQ f hk).comp n.quotKerEquivRange.symm.toLinearMap
  obtain ⟨e, he⟩ := Module.Injective.extension_property (MonoidAlgebra R G) Q
    _ _ (LinearMap.range n).subtype Subtype.val_injective d
  let z : LinearMap.range n := ⟨n 1, ⟨1, rfl⟩⟩
  have hz : e z.val = d z := LinearMap.congr_fun he z
  have hz' : d z = m := by
    change (LinearMap.ker n).liftQ f hk (n.quotKerEquivRange.symm z) = m
    have hzz : n.quotKerEquivRange ((LinearMap.ker n).mkQ 1) = z := by
      apply Subtype.ext
      exact n.quotKerEquivRange_apply_mk 1
    rw [← hzz, LinearEquiv.symm_apply_apply]
    change (1 : MonoidAlgebra R G) • m = m
    simp
  refine ⟨e 1, ?_⟩
  rw [← map_smul]
  change e (normElement R G * 1) = m
  rw [mul_one]
  simpa [z, n, actionMap, one_smul] using hz.trans hz'

end General
end OMA.Aux_mo_483478

namespace OMA.Aux_mo_483478

open OMA.S_mo_483478
open MonoidAlgebra

lemma nontrivial_of_fixed {R G M : Type} [CommRing R] [Group G] [Fintype G]
    [AddCommGroup M] [Module (MonoidAlgebra R G) M] (m : M)
    (hm : ∀ g : G, single g (1 : R) • m = m)
    (hn : ∀ y : M, normElement R G • y ≠ m) :
    Nontrivial (tateZero R G M) := by
  apply not_subsingleton_iff_nontrivial.mp
  intro h
  change Subsingleton (invariants R G M ⧸
    (normRange R G M).comap (invariants R G M).subtype) at h
  have ht := QuotientAddGroup.subsingleton_iff.mp h
  have hmem : (⟨m, hm⟩ : invariants R G M) ∈
      (normRange R G M).comap (invariants R G M).subtype := by
    rw [ht]
    trivial
  change ∃ y : M, normElement R G • y = m at hmem
  obtain ⟨y, hy⟩ := hmem
  exact hn y hy

lemma norm_comm {R G : Type} [CommRing R] [Group G] [Fintype G]
    (a : MonoidAlgebra R G) :
    normElement R G * a = a * normElement R G := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [mul_add, add_mul, ha, hb]
  | single g r =>
    ext h
    simp [norm_coeff]

abbrev K := ZMod 2
abbrev H := Multiplicative (ZMod 2)
abbrev S := MonoidAlgebra K H
noncomputable def n : S →ₗ[S] S := actionMap (R := K) (G := H) S (normElement K H)
noncomputable abbrev A := LinearMap.range n
abbrev C := S ⧸ A

lemma mem_A_norm : normElement K H ∈ A :=
  ⟨1, by change (1 : S) * normElement K H = _; simp⟩

lemma fixed_A (a : A) (g : H) : single g (1 : K) • a = a := by
  apply Subtype.ext
  obtain ⟨b, hb⟩ := a.property
  change b * normElement K H = a.val at hb
  change single g (1 : K) * a.val = a.val
  rw [← hb, ← norm_comm b, ← mul_assoc, left_norm]

lemma norm_zero_A (a : A) : normElement K H • a = 0 := by
  rw [normElement, Finset.sum_smul]
  simp only [fixed_A, Finset.sum_const, Finset.card_univ]
  have hcard : Fintype.card H = 2 := by
    change Fintype.card (ZMod 2) = 2
    exact ZMod.card 2
  rw [hcard, two_nsmul]
  apply Subtype.ext
  change a.val + a.val = 0
  ext g
  change a.val.coeff g + a.val.coeff g = 0
  rw [← two_mul, show (2 : K) = 0 by decide, zero_mul]

lemma norm_ne_zero : normElement K H ≠ 0 := by
  intro h
  have h' := congrArg (fun a : S => a.coeff 1) h
  simp [norm_coeff] at h'

lemma A_nontrivial : Nontrivial (tateZero K H A) := by
  let a : A := ⟨normElement K H, mem_A_norm⟩
  apply nontrivial_of_fixed a (fixed_A a)
  intro y hy
  rw [norm_zero_A] at hy
  exact norm_ne_zero (congrArg Subtype.val hy.symm)

lemma two_cases (g : H) : g = 1 ∨ g = Multiplicative.ofAdd (1 : K) := by
  have h : ∀ g : H, g = 1 ∨ g = Multiplicative.ofAdd (1 : K) := by decide
  exact h g

lemma single_sub_one_mem (g : H) : single g (1 : K) - 1 ∈ A := by
  rcases two_cases g with rfl | rfl
  · rw [← MonoidAlgebra.one_def, sub_self]
    exact A.zero_mem
  · have h : single (Multiplicative.ofAdd (1 : K)) (1 : K) - 1 = normElement K H := by
      classical
      ext i
      rcases two_cases i with rfl | rfl
      · simp [norm_coeff, MonoidAlgebra.one_def]
      · simp [norm_coeff, MonoidAlgebra.one_def]
    rw [h]
    exact mem_A_norm

lemma C_nontrivial : Nontrivial (tateZero K H C) := by
  let c : C := A.mkQ 1
  have hc : ∀ g : H, single g (1 : K) • c = c := by
    intro g
    change single g (1 : K) • A.mkQ 1 = A.mkQ 1
    rw [← map_smul]
    change A.mkQ (single g 1 * 1) = A.mkQ 1
    rw [mul_one, ← sub_eq_zero, ← map_sub]
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact single_sub_one_mem g
  apply nontrivial_of_fixed c hc
  intro y hy
  obtain ⟨b, rfl⟩ := A.mkQ_surjective y
  rw [← map_smul] at hy
  change A.mkQ (normElement K H * b) = A.mkQ 1 at hy
  have hzero : A.mkQ (normElement K H * b) = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact ⟨b, (norm_comm b).symm⟩
  rw [hzero] at hy
  have hmem : (1 : S) ∈ A := by
    rw [← Submodule.ker_mkQ A, LinearMap.mem_ker]
    exact hy.symm
  have h := fixed_A ⟨1, hmem⟩ (Multiplicative.ofAdd (1 : K))
  have h' := congrArg Subtype.val h
  change single (Multiplicative.ofAdd (1 : K)) (1 : K) * 1 = 1 at h'
  rw [mul_one] at h'
  have he := congrArg (fun a : S => a.coeff 1) h'
  simp at he

end OMA.Aux_mo_483478

open OMA.S_mo_483478 OMA.Aux_mo_483478 in
theorem OMA.solution : type_of% @OMA.S_mo_483478.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R G P _ _ _ _ _ _
    exact projective_vanish P
  · intro R G Q _ _ _ _ _ _
    exact injective_vanish Q
  · exact ⟨K, H, A, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, A_nontrivial⟩
  · refine ⟨K, H, A, S, C, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, A.subtype, A.mkQ, Subtype.val_injective, A.mkQ_surjective,
      ?_, ?_⟩
    · rw [Submodule.ker_mkQ, Submodule.range_subtype]
    · intro hi
      let _ : Subsingleton (tateZero K H S) := projective_vanish S
      exact (not_subsingleton_iff_nontrivial.mpr A_nontrivial) hi.subsingleton
  · refine ⟨K, H, A, S, C, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, A.subtype, A.mkQ, Subtype.val_injective, A.mkQ_surjective,
      ?_, ?_⟩
    · rw [Submodule.ker_mkQ, Submodule.range_subtype]
    · intro hs
      let _ : Subsingleton (tateZero K H S) := projective_vanish S
      exact (not_subsingleton_iff_nontrivial.mpr C_nontrivial) hs.subsingleton
