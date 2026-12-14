import OMAStatements.S_arxiv_2605_12793
import Mathlib

namespace OMA.R_arxiv_2605_12793_R1

open OMA.S_arxiv_2605_12793

universe u v

private theorem finite_virtuallyFree (G : Type u) [Group G] [Finite G] : VirtuallyFree G := by
  refine ⟨⊥, inferInstance, PEmpty, ⟨?_⟩⟩
  exact MulEquiv.ofUnique

private theorem finite_zero_generators {G : Type u} [Group G]
    (p : FreeGroup (Fin 0) →* G) (hp : Function.Surjective p) : Finite G :=
  Finite.of_surjective p hp

private theorem virtuallyFree_transport {G : Type u} {K : Type v} [Group G] [Group K]
    (e : G ≃* K) (h : VirtuallyFree G) : VirtuallyFree K := by
  obtain ⟨H, hH, T, ⟨f⟩⟩ := h
  have : Small.{v} T :=
    small_of_injective ((e.subgroupMap H).injective.comp (f.symm.injective.comp FreeGroup.of_injective))
  refine ⟨H.map e.toMonoidHom, ?_, Shrink.{v} T, ⟨?_⟩⟩
  · rw [Subgroup.finiteIndex_iff]
    change (H.map (e : G →* K)).index ≠ 0
    rw [Subgroup.index_map_equiv]
    exact Subgroup.finiteIndex_iff.mp hH
  · exact (e.subgroupMap H).symm.trans (f.trans (FreeGroup.freeGroupCongr (equivShrink T)))

private theorem cogrowth_transport {G : Type u} {K : Type v} [Group G] [Group K]
    (e : G ≃* K) {a : ℕ} (p : FreeGroup (Fin a) →* G) :
    cogrowthSeries (e.toMonoidHom.comp p) = cogrowthSeries p := by
  classical
  have hletter (l : Fin a × Bool) :
      letterValue (e.toMonoidHom.comp p) l = e (letterValue p l) := by
    simp [letterValue]
    split <;> simp
  apply PowerSeries.ext
  intro n
  rw [cogrowthSeries, cogrowthSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  apply congrArg (fun S : Finset (Fin n → Fin a × Bool) => (S.card : ℚ))
  apply Finset.filter_congr
  intro w _
  simp_rw [hletter]
  change (List.ofFn ((e : G → K) ∘ fun i => letterValue p (w i))).prod = 1 ↔
    (List.ofFn fun i => letterValue p (w i)).prod = 1
  rw [← List.map_ofFn, ← map_list_prod e, e.map_eq_one_iff]

/-- Rationality of the finite-state return series, expressed by its denominator equation. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (a : ℕ) (p : FreeGroup (Fin a) →* G),
    ∃ (d v : Polynomial ℚ), d.coeff 0 = 1 ∧
      (d : PowerSeries ℚ) * cogrowthSeries p = (v : PowerSeries ℚ)

/-- The complete one-generator branch for an infinite group. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (p : FreeGroup (Fin 1) →* G),
    Function.Surjective p →
      VirtuallyFree G ∧
        (1 - 4 * (PowerSeries.X : PowerSeries ℚ) ^ 2) * cogrowthSeries p ^ 2 = 1

/-- The known implication from virtual freeness for the remaining presentations. -/
def H3 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (a : ℕ), 2 ≤ a →
    ∀ p : FreeGroup (Fin a) →* G, Function.Surjective p →
      VirtuallyFree G → IsAlgebraic (Polynomial ℚ) (cogrowthSeries p)

/-- Algebraic cogrowth implies virtual freeness for the remaining presentations. -/
def H4 : Prop :=
  ∀ (G : Type) [Group G] [Infinite G] (a : ℕ), 2 ≤ a →
    ∀ p : FreeGroup (Fin a) →* G, Function.Surjective p →
      IsAlgebraic (Polynomial ℚ) (cogrowthSeries p) → VirtuallyFree G

theorem small_case : H1 → H2 → H3 → H4 →
    ∀ (G : Type) [Group G] (a : ℕ) (p : FreeGroup (Fin a) →* G),
      Function.Surjective p →
        (IsAlgebraic (Polynomial ℚ) (cogrowthSeries p) ↔ VirtuallyFree G) := by
  intro finiteSeries single largeFree largeAlg G _ a p hp
  rcases finite_or_infinite G with hG | hG
  · have : Finite G := hG
    have hVirt := finite_virtuallyFree G
    refine ⟨fun _ => hVirt, fun _ => ?_⟩
    obtain ⟨d, v, hd, he⟩ := finiteSeries G a p
    have hne : d ≠ 0 := by
      intro h
      rw [h] at hd
      norm_num at hd
    refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C v, ?_, ?_⟩
    · intro h
      have hh := congrArg (Polynomial.coeff · 1) h
      simpa using hne (by simpa using hh)
    · simpa [PowerSeries.algebraMap_apply'] using sub_eq_zero.mpr he
  · have : Infinite G := hG
    cases a with
    | zero =>
      have : Finite G := finite_zero_generators p hp
      exact (not_finite G).elim
    | succ a =>
      cases a with
      | zero =>
        obtain ⟨hv, he⟩ := single G p hp
        refine ⟨fun _ => hv, fun _ => ?_⟩
        let d : Polynomial ℚ := 1 - 4 * Polynomial.X ^ 2
        have hne : d ≠ 0 := by
          intro h
          have hh := congrArg (Polynomial.coeff · 0) h
          norm_num [d, Polynomial.coeff_X_pow] at hh
        refine ⟨Polynomial.C d * Polynomial.X ^ 2 - 1, ?_, ?_⟩
        · intro h
          have hh := congrArg (Polynomial.coeff · 2) h
          exact hne (by simpa [Polynomial.coeff_one] using hh)
        · have hx : algebraMap (Polynomial ℚ) (PowerSeries ℚ) Polynomial.X =
              PowerSeries.X := by simp [PowerSeries.algebraMap_apply']
          simpa only [map_sub, map_mul, map_pow, map_one, map_ofNat, Polynomial.aeval_C,
            Polynomial.aeval_X, d, hx] using sub_eq_zero.mpr he
      | succ a => exact ⟨largeAlg G _ (by omega) p hp, largeFree G _ (by omega) p hp⟩

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2605_12793.main := by
  intro finiteSeries single largeFree largeAlg G _ a p hp
  have : Small.{0} G := small_of_surjective hp
  let e : G ≃* Shrink.{0} G := Shrink.mulEquiv.symm
  have h := small_case finiteSeries single largeFree largeAlg (Shrink.{0} G) a
    (e.toMonoidHom.comp p) (e.surjective.comp hp)
  rw [cogrowth_transport e p] at h
  exact ⟨fun ha => virtuallyFree_transport e.symm (h.mp ha),
    fun hv => h.mpr (virtuallyFree_transport e hv)⟩

end OMA.R_arxiv_2605_12793_R1
