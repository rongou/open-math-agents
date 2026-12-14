import OMAStatements.S_mo_333984
import Mathlib

-- Problem: mo-333984
-- Upstream: https://mathoverflow.net/questions/333984
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open scoped Manifold ContDiff


namespace OMA.Aux_mo_333984

noncomputable section

open Set Filter
open scoped Topology

private theorem negOne_sq : (-(1 : Circle)) * (-1) = 1 := by
  apply Circle.ext
  simp

private def signs : Subgroup Circle where
  carrier := {1, -1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change a = 1 ∨ a = -1 at ha
    change b = 1 ∨ b = -1 at hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp
  inv_mem' {a} ha := by
    change a = 1 ∨ a = -1 at ha
    rcases ha with rfl | rfl
    · simp
    · rw [inv_eq_of_mul_eq_one_right negOne_sq]
      simp

private abbrev Sign := ↥signs
private abbrev Target := Circle ⊕ Circle

scoped instance : Finite Sign :=
  ((finite_singleton (-(1 : Circle))).insert 1).to_subtype

scoped instance : ChartedSpace (EuclideanSpace ℝ (Fin 0)) Sign :=
  ChartedSpace.ofDiscreteTopology

scoped instance : LieGroup (𝓡 0) ∞ Sign where
  toIsManifold := IsManifold.of_discreteTopology ∞
  contMDiff_mul := contMDiff_of_discreteTopology
  contMDiff_inv := contMDiff_of_discreteTopology

private def flip : Sign := ⟨-1, by change -(1 : Circle) ∈ ({1, -1} : Set Circle); simp⟩

private theorem flip_ne_one : flip ≠ 1 :=
  fun h => Circle.neg_ne_self 1 (congrArg Subtype.val h)

private theorem eq_flip {g : Sign} (h : g ≠ 1) : g = flip := by
  have hg : (g : Circle) = 1 ∨ (g : Circle) = -1 := g.property
  exact hg.elim (fun h₁ => (h (Subtype.ext h₁)).elim) (fun h₂ => Subtype.ext h₂)

private theorem flip_mul_flip : flip * flip = 1 :=
  Subtype.ext negOne_sq

scoped instance : MulAction Sign Circle :=
  MulAction.compHom Circle signs.subtype

private noncomputable def act (g : Sign) (q : Target) : Target := by
  classical
  exact if g = 1 then q else q.swap

private theorem act_one (q : Target) : act 1 q = q := by
  simp [act]

private theorem act_of_ne_one {g : Sign} (h : g ≠ 1) (q : Target) :
    act g q = q.swap := by
  simp [act, h]

private abbrev targetAction : MulAction Sign Target where
  smul := act
  one_smul := act_one
  mul_smul g h q := by
    change act (g * h) q = act g (act h q)
    by_cases hg : g = 1
    · simp [hg, act_one]
    by_cases hh : h = 1
    · simp [hh, act_one]
    rw [eq_flip hg, eq_flip hh, flip_mul_flip, act_one,
      act_of_ne_one flip_ne_one, act_of_ne_one flip_ne_one, Sum.swap_swap]

private theorem smooth_circle :
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : Sign × Circle => p.1 • p.2) := by
  have h : ContMDiff (𝓡 0) (𝓡 1) ∞ (fun g : Sign => (g : Circle)) :=
    contMDiff_of_discreteTopology
  exact (h.comp contMDiff_fst).mul contMDiff_snd

private theorem smooth_target :
    ContMDiff ((𝓡 0).prod (𝓡 1)) (𝓡 1) ∞ (fun p : Sign × Target => act p.1 p.2) := by
  intro p
  have h : ContMDiff (𝓡 1) (𝓡 1) ∞ (act p.1) := by
    by_cases hp : p.1 = 1
    · rw [hp, show act 1 = @id Target from funext act_one]
      exact contMDiff_id
    · rw [show act p.1 = Sum.swap from funext (act_of_ne_one hp)]
      exact ContMDiff.swap
  have hl₀ : ∀ᶠ g : Sign in 𝓝 p.1, g = p.1 := by
    rw [nhds_discrete]
    simp
  have hl : ∀ᶠ q : Sign × Target in 𝓝 p, q.1 = p.1 :=
    continuous_fst.continuousAt.eventually hl₀
  apply (h.comp contMDiff_snd).contMDiffAt.congr_of_eventuallyEq
  filter_upwards [hl] with q hq
  change act q.1 q.2 = act p.1 q.2
  rw [hq]

private theorem free_circle (g : Sign) (p : Circle) (h : g • p = p) : g = 1 := by
  apply Subtype.ext
  apply (mul_left_inj p).mp
  change g • p = (1 : Circle) * p
  rwa [one_mul]

private theorem free_target (g : Sign) (q : Target) (h : act g q = q) : g = 1 := by
  by_contra hg
  rw [act_of_ne_one hg] at h
  cases q <;> cases h

private theorem no_equivariant_map (s : Circle → Target) (hs : Continuous s)
    (he : ∀ (g : Sign) (p : Circle), s (g • p) = act g (s p)) : False := by
  let side : Target → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have hc : Continuous side := continuous_const.sumElim continuous_const
  have hconst := (isPreconnected_range (hc.comp hs)).subsingleton
  have h := hconst (mem_range_self (1 : Circle)) (mem_range_self (flip • (1 : Circle)))
  change side (s 1) = side (s (flip • (1 : Circle))) at h
  rw [he] at h
  rw [act_of_ne_one flip_ne_one] at h
  cases hs₁ : s 1 <;> simp [hs₁, side] at h

end

end OMA.Aux_mo_333984

open OMA.Aux_mo_333984 in
open scoped OMA.Aux_mo_333984 in
theorem OMA.solution : type_of% @OMA.S_mo_333984.main := by
  refine ⟨Sign, Circle, Target, 0, 1, 1,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, targetAction, ?_⟩
  refine ⟨Nat.one_pos, Nat.one_pos, smooth_circle, smooth_target, free_circle, free_target,
    (smooth_circle.continuous.prodMk continuous_snd).isProperMap,
    (smooth_target.continuous.prodMk continuous_snd).isProperMap, ?_⟩
  refine ⟨Set.univ, Set.univ, fun _ => Sum.inl 1,
    isOpen_univ, Set.univ_nonempty, isOpen_univ, Set.univ_nonempty,
    fun _ _ => Set.mem_univ _, contMDiff_const.contMDiffOn, ?_⟩
  intro U V s _ _ hU _ _ _ _ hs he
  have h : U = Set.univ := Set.eq_univ_of_univ_subset hU
  subst U
  exact no_equivariant_map s (continuousOn_univ.mp hs) (fun g p => he g p (Set.mem_univ p))
