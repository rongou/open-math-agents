import OMAStatements.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever
import Mathlib

/-!
Reduction R1 for reversible cellular automata in three or more dimensions.
Credit: @bigdegenenergy

Splits Kari's problem in dimension `d ≥ 3` into:
- `H1`: Kari's 1996 1D local reversibility theorem lifted to single-axis-supported reversible
  cellular automata on `ℤ^d` (`d ≥ 3`, `0 < q`, arbitrary finite axis-aligned neighborhood).
- `H2`: The genuinely multi-dimensional open case in `d ≥ 3`, where no local rule presentation of
  `F` has its neighborhood contained in a single coordinate-axis coset.

The combination proof shows that every reversible cellular automaton whose neighborhood lies in an
arbitrary translated coordinate line factors as a full `ℤ^d` lattice shift (proved directly to be an
`IsPartialShift`) composed with a bijective axis-aligned cellular automaton covered by `H1`.
-/

namespace OMA.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1

open OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever
  (Position Configuration IsCellularAutomaton IsBlockPermutation IsPartialShift)

/-- Special case (Kari 1996 lifted to `ℤ^d`): every reversible cellular automaton in dimension
`d ≥ 3` over a positive finite alphabet `0 < q` whose local neighborhood is supported along a
single coordinate axis decomposes into block permutations and partial shifts. -/
def H1 : Prop :=
  ∀ (d q : ℕ) (F : Configuration d q → Configuration d q),
    3 ≤ d → 0 < q → IsCellularAutomaton F → Function.Bijective F →
    (∃ (a : Fin d) (N : Finset (Position d)) (update : (↥N → Fin q) → Fin q),
      (∀ v ∈ N, ∀ j, j ≠ a → v j = 0) ∧
      ∀ c i, F c i = update (fun k => c (i + k.val))) →
    ∃ operations : List (Configuration d q → Configuration d q),
      (∀ G ∈ operations, IsBlockPermutation G ∨ IsPartialShift G) ∧
      operations.foldr Function.comp id = F

/-- Complementary open remainder: every genuinely multi-dimensional reversible cellular automaton
in dimension `d ≥ 3` over `0 < q` (one that admits no neighborhood contained in a single
coordinate-axis coset) decomposes into block permutations and partial shifts. -/
def H2 : Prop :=
  ∀ (d q : ℕ) (F : Configuration d q → Configuration d q),
    3 ≤ d → 0 < q → IsCellularAutomaton F → Function.Bijective F →
    (∀ (a : Fin d) (N : Finset (Position d)) (update : (↥N → Fin q) → Fin q),
      (∀ c i, F c i = update (fun k => c (i + k.val))) →
      ∃ u ∈ N, ∃ v ∈ N, ∃ j, j ≠ a ∧ u j ≠ v j) →
    ∃ operations : List (Configuration d q → Configuration d q),
      (∀ G ∈ operations, IsBlockPermutation G ∨ IsPartialShift G) ∧
      operations.foldr Function.comp id = F

lemma isPartialShift_shift {d q : ℕ} (w : Position d) :
    IsPartialShift (fun (c : Configuration d q) (i : Position d) => c (i + w)) := by
  refine ⟨1, fun _ => q,
    { toFun := fun x _ => x
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun j => congrArg f (Subsingleton.elim 0 j) },
    fun _ => w, fun _ _ _ => rfl⟩

lemma bijective_shift_neg {d q : ℕ} (w : Position d) :
    Function.Bijective (fun (c : Configuration d q) (i : Position d) => c (i - w)) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun c i => c (i + w), fun c => ?_, fun c => ?_⟩
  · funext i
    simp
  · funext i
    simp

lemma shifted_axis_automaton {d q : ℕ} {F : Configuration d q → Configuration d q}
    (h1 : H1) (hd : 3 ≤ d) (hq : 0 < q) (hbij : Function.Bijective F)
    (a : Fin d) (N : Finset (Position d)) (update : (↥N → Fin q) → Fin q)
    (hF : ∀ c i, F c i = update (fun k => c (i + k.val)))
    (hline : ∀ u ∈ N, ∀ v ∈ N, ∀ j, j ≠ a → u j = v j) :
    ∃ operations : List (Configuration d q → Configuration d q),
      (∀ G ∈ operations, IsBlockPermutation G ∨ IsPartialShift G) ∧
      operations.foldr Function.comp id = F := by
  rcases N.eq_empty_or_nonempty with rfl | ⟨v₀, hv₀⟩
  · exact h1 d q F hd hq ⟨∅, update, hF⟩ hbij ⟨a, ∅, update, by simp, hF⟩
  · let w₀ : Position d := fun j => if j = a then 0 else v₀ j
    let F₀ : Configuration d q → Configuration d q := fun c i => F c (i - w₀)
    have hF₀_bij : Function.Bijective F₀ := (bijective_shift_neg w₀).comp hbij
    let N₀ : Finset (Position d) := N.image (fun v => v - w₀)
    let update₀ : (↥N₀ → Fin q) → Fin q :=
      fun f => update (fun k => f ⟨k.val - w₀, Finset.mem_image_of_mem _ k.property⟩)
    have hN₀_axis : ∀ u ∈ N₀, ∀ j, j ≠ a → u j = 0 := by
      intro u hu j hj
      rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
      simp only [Pi.sub_apply, w₀, if_neg hj]
      exact sub_eq_zero.mpr (hline v hv v₀ hv₀ j hj)
    have hF₀_eq : ∀ c i, F₀ c i = update₀ (fun k => c (i + k.val)) := by
      intro c i
      simp only [F₀, update₀, hF]
      congr 1
      funext k
      congr 1
      funext j
      simp only [Pi.sub_apply, Pi.add_apply]
      omega
    obtain ⟨ops₀, hops₀_mem, hops₀_fold⟩ :=
      h1 d q F₀ hd hq ⟨N₀, update₀, hF₀_eq⟩ hF₀_bij ⟨a, N₀, update₀, hN₀_axis, hF₀_eq⟩
    refine ⟨(fun c i => c (i + w₀)) :: ops₀, ?_, ?_⟩
    · intro G hG
      rcases List.mem_cons.mp hG with rfl | hG₀
      · exact Or.inr (isPartialShift_shift w₀)
      · exact hops₀_mem G hG₀
    · simp only [List.foldr_cons, hops₀_fold]
      funext c i
      simp [Function.comp, F₀]

theorem main :
    H1 → H2 →
    type_of% @OMA.S_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever.main := by
  intro h1 h2 d q F hd hq hCA hbij
  by_cases hline : ∃ (a : Fin d) (N : Finset (Position d)) (update : (↥N → Fin q) → Fin q),
      (∀ c i, F c i = update (fun k => c (i + k.val))) ∧
      ∀ u ∈ N, ∀ v ∈ N, ∀ j, j ≠ a → u j = v j
  · rcases hline with ⟨a, N, update, hF, hN⟩
    exact shifted_axis_automaton h1 hd hq hbij a N update hF hN
  · apply h2 d q F hd hq hCA hbij
    intro a N update hF
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    exact hline ⟨a, N, update, hF, hno⟩

end OMA.R_wp_is_every_reversible_cellular_automaton_in_three_or_more_dimensions_locally_rever_R1
