import OMAStatements.S_mo_294743
import Mathlib
-- Credit: @pankajarm

open Finsupp

namespace OMA.S_mo_294743.Pf

variable {K : Type*} [Field K] {D : Fibres K}

theorem comm_iff {R : Type*} [CommRing R] [Algebra K R] (T : D.Entry → R) :
    D.Commutes T ↔ D.NaturalFamily T := by
  unfold Fibres.Commutes Fibres.NaturalFamily Fibres.rel
  have key : ∀ {X Y : D.Obj} (f : D.Arrow X Y) (i : Fin (D.dim Y)) (j : Fin (D.dim X)),
      linearCombination K T ((∑ k, single (⟨X, k, j⟩ : D.Entry) (D.x f i k)) -
        ∑ k, single (⟨Y, i, k⟩ : D.Entry) (D.b f k j)) =
      (∑ k, algebraMap K R (D.x f i k) * T ⟨X, k, j⟩) -
        ∑ k, T ⟨Y, i, k⟩ * algebraMap K R (D.b f k j) := by
    intro X Y f i j
    simp only [map_sub, map_sum, linearCombination_single, Algebra.smul_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  constructor
  · intro h X Y f i j
    rw [key, h f i j, sub_self]
  · intro h X Y f i j
    have := h f i j
    rw [key] at this
    exact sub_eq_zero.mp this

theorem lc_comp {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (c : D.Entry → M) (l : M →ₗ[K] N) :
    l ∘ₗ linearCombination K c = linearCombination K (fun i => l (c i)) := by
  ext i
  simp

variable {P : Type*} [CommRing P] [Algebra K P]

theorem lin_uniq {R : Type*} [CommRing R] [Algebra K R] {c : D.Entry → P}
    (hc : D.DualData c) (l₁ l₂ : P →ₗ[K] R) (h : ∀ i, l₁ (c i) = l₂ (c i)) : l₁ = l₂ := by
  have : l₁ ∘ₗ linearCombination K c = l₂ ∘ₗ linearCombination K c := by
    rw [lc_comp, lc_comp]
    simp only [h]
  ext x
  obtain ⟨v, rfl⟩ := hc.finiteExpansion x
  exact LinearMap.congr_fun this v

theorem rel_zero {c : D.Entry → P} (hc : D.DualData c) {X Y : D.Obj} (f : D.Arrow X Y) i j :
    linearCombination K c (D.rel f i j) = 0 :=
  (hc.equalOnFamilies _).2 fun _ hT => hT f i j

theorem part1_rev {R : Type*} [CommRing R] [Algebra K R] {c : D.Entry → P}
    (hc : D.DualData c) (T : D.Entry → R) (l : P →ₗ[K] R) (hl : ∀ i, l (c i) = T i) :
    D.Commutes T := by
  rw [comm_iff]
  intro X Y f i j
  have h1 : linearCombination K T = l ∘ₗ linearCombination K c := by
    rw [lc_comp]; simp only [hl]
  rw [h1, LinearMap.comp_apply, rel_zero hc, map_zero]

theorem part1_fwd {R : Type*} [CommRing R] [Algebra K R] {c : D.Entry → P}
    (hc : D.DualData c) (T : D.Entry → R) (hT : D.Commutes T) :
    ∃ l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
  rw [comm_iff] at hT
  have hker : LinearMap.ker (linearCombination K c) ≤ LinearMap.ker (linearCombination K T) := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have h2 := (hc.equalOnFamilies v).1 hv
    rw [← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    have h3 : D.NaturalFamily (fun i => φ (T i)) := by
      intro X Y f i j
      have := congrArg φ (hT f i j)
      rw [map_zero] at this
      rw [← this]
      exact (LinearMap.congr_fun (lc_comp T φ) _).symm
    have h4 := h2 _ h3
    rw [← h4]
    exact LinearMap.congr_fun (lc_comp T φ) v
  let e := (linearCombination K c).quotKerEquivOfSurjective hc.finiteExpansion
  refine ⟨(Submodule.liftQ _ (linearCombination K T) hker) ∘ₗ e.symm.toLinearMap, fun i => ?_⟩
  have : c i = e (Submodule.Quotient.mk (single i 1)) := by
    simp [e]
  rw [this]
  simp

theorem part1 {R : Type*} [CommRing R] [Algebra K R] {c : D.Entry → P}
    (hc : D.DualData c) (T : D.Entry → R) :
    D.Commutes T ↔ ∃! l : P →ₗ[K] R, ∀ i, l (c i) = T i := by
  constructor
  · intro hT
    obtain ⟨l, hl⟩ := part1_fwd hc T hT
    exact ⟨l, hl, fun l' hl' => lin_uniq hc l' l fun i => by rw [hl, hl']⟩
  · rintro ⟨l, hl, _⟩
    exact part1_rev hc T l hl

theorem mul_ok {R : Type*} [CommRing R] [Algebra K R] {c : D.Entry → P}
    (hc : D.DualData c) (T : D.Entry → R) (hT : D.TensorCompatible T) (l : P →ₗ[K] R)
    (hl : ∀ i, l (c i) = T i) (x y : P) : l (x * y) = l x * l y := by
  obtain ⟨v, rfl⟩ := hc.finiteExpansion x
  obtain ⟨w, rfl⟩ := hc.finiteExpansion y
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ h₁ h₂ => simp only [map_add, add_mul, h₁, h₂]
  | single a b =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add w₁ w₂ h₁ h₂ => simp only [map_add, mul_add, h₁, h₂]
    | single a' b' =>
      simp only [linearCombination_single, smul_mul_smul_comm, map_smul]
      rw [← hc.coproduct, hl, hl, hl, hT.2]

theorem part2 {R : Type*} [CommRing R] [Algebra K R] {c : D.Entry → P}
    (hc : D.DualData c) (T : D.Entry → R) :
    D.Commutes T ∧ D.TensorCompatible T ↔ ∃! χ : P →ₐ[K] R, ∀ i, χ (c i) = T i := by
  constructor
  · rintro ⟨hT, hTC⟩
    obtain ⟨l, hl⟩ := part1_fwd hc T hT
    have h1 : l 1 = 1 := by rw [← hc.counit, hl, hTC.1]
    refine ⟨AlgHom.ofLinearMap l h1 (mul_ok hc T hTC l hl), hl, fun χ hχ => ?_⟩
    apply AlgHom.toLinearMap_injective
    exact lin_uniq hc _ _ fun i => by rw [AlgHom.toLinearMap_apply, hχ]; exact (hl i).symm
  · rintro ⟨χ, hχ, _⟩
    refine ⟨part1_rev hc T χ.toLinearMap hχ, ?_, fun i j => ?_⟩
    · rw [← hχ, hc.counit, map_one]
    · rw [← hχ, ← hχ, ← hχ, hc.coproduct, map_mul]

end OMA.S_mo_294743.Pf

open OMA.S_mo_294743.Pf in
theorem OMA.solution : type_of% @OMA.S_mo_294743.main := by
  intro K _ D P _ _ c hc R _ _
  exact ⟨part1 hc, part2 hc⟩
