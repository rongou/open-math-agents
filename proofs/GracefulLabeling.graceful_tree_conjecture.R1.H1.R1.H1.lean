import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1

-- Step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H1`

Proves both structural components of the tight-span single-step reduction for
`GracefulLabeling.graceful_tree_conjecture.R1.H1`:
1. **Untight shift compression & extremal non-adjacency**:
   - If `K` is not attained, `f` itself takes values in `[0, K - 1]`.
   - If `0` is not attained, shifting `x ↦ f x - 1` preserves injectivity and all edge distances
     `Nat.dist (f a) (f b)` while lowering the maximum label to `≤ K - 1`.
   - If `f u = 0` and `f v = K` with `T.edgeFinset.card + 2 ≤ K`, then `u ≠ v`, and edge-length
     coverage (`bounds_of_coverage`) bounds every edge distance by `T.edgeFinset.card < K`,
     forcing `¬ T.Adj u v`.
2. **Constructive graceful labeling of finite star trees**:
   - Using `T.IsTree` (`T.edgeFinset.card + 1 = Fintype.card V`), labeling the universal center `c`
     by `0` and the `m` remaining vertices bijectively by `1, ..., m` via `Fintype.equivFinOfCardEq`
     realizes all edge distances `1, ..., m` inside `[0, m] ⊆ [0, m + 1]`.
-/

namespace OMA.GracefulTightStepH1

open SimpleGraph

private lemma untight_and_nonadj {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (K : ℕ) (hK : T.edgeFinset.card + 2 ≤ K)
    (f : V → ℕ) (hf : Function.Injective f) (hfb : ∀ v, f v ≤ K)
    (hfc : ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (f a) (f b) = d) :
    ((¬ ∃ v, f v = K) ∨ (¬ ∃ u, f u = 0) →
      ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ K - 1) ∧
        ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d) ∧
    (∀ u v : V, f u = 0 → f v = K → u ≠ v ∧ ¬ T.Adj u v) := by
  refine ⟨?_, ?_⟩
  · rintro (hnoK | hno0)
    · refine ⟨f, hf, fun v => ?_, hfc⟩
      have hne : f v ≠ K := fun hv => hnoK ⟨v, hv⟩
      have hle : f v ≤ K := hfb v
      omega
    · refine ⟨fun x => f x - 1, ?_, ?_, ?_⟩
      · intro x y hxy
        apply hf
        have hx : f x ≠ 0 := fun h => hno0 ⟨x, h⟩
        have hy : f y ≠ 0 := fun h => hno0 ⟨y, h⟩
        dsimp only at hxy
        omega
      · intro x
        have hx : f x ≤ K := hfb x
        dsimp only
        omega
      · intro d hd
        obtain ⟨a, b, hab, hdist⟩ := hfc d hd
        refine ⟨a, b, hab, ?_⟩
        have ha : f a ≠ 0 := fun h => hno0 ⟨a, h⟩
        have hb : f b ≠ 0 := fun h => hno0 ⟨b, h⟩
        simp only [Nat.dist] at hdist ⊢
        omega
  · intro u v hu hv
    refine ⟨by rintro rfl; omega, fun hadj => ?_⟩
    have hbd := OMA.R_GracefulLabeling_graceful_tree_conjecture_R1.bounds_of_coverage T f hfc hadj
    simp only [hu, hv, Nat.dist] at hbd
    omega

private lemma star_graceful {V : Type} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree)
    (hstar : ∃ c : V, ∀ v : V, v ≠ c → T.Adj c v) :
    ∃ g : V → ℕ, Function.Injective g ∧ (∀ v, g v ≤ T.edgeFinset.card + 1) ∧
      ∀ d ∈ Finset.Icc 1 T.edgeFinset.card, ∃ a b, T.Adj a b ∧ Nat.dist (g a) (g b) = d := by
  classical
  obtain ⟨c, hc⟩ := hstar
  have htree : T.edgeFinset.card + 1 = Fintype.card V := hT.card_edgeFinset
  have hsub_card : Fintype.card ({c}ᶜ : Set V) = Fintype.card V - 1 := by
    rw [Fintype.card_compl_set]
    simp
  have hcompl : Fintype.card ({c}ᶜ : Set V) = T.edgeFinset.card := by omega
  let e : ({c}ᶜ : Set V) ≃ Fin T.edgeFinset.card := Fintype.equivFinOfCardEq hcompl
  let g : V → ℕ := fun v => if hv : v = c then 0 else (e ⟨v, hv⟩).val + 1
  refine ⟨g, ?_, ?_, ?_⟩
  · intro x y hxy
    by_cases hx : x = c
    · by_cases hy : y = c
      · exact hx.trans hy.symm
      · simp only [g, dif_pos hx, dif_neg hy] at hxy
        omega
    · by_cases hy : y = c
      · simp only [g, dif_neg hx, dif_pos hy] at hxy
        omega
      · simp only [g, dif_neg hx, dif_neg hy] at hxy
        have heq : e ⟨x, hx⟩ = e ⟨y, hy⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (e.injective heq)
  · intro v
    by_cases hv : v = c
    · simp only [g, dif_pos hv]
      exact Nat.zero_le _
    · simp only [g, dif_neg hv]
      have hlt : (e ⟨v, hv⟩).val < T.edgeFinset.card := (e ⟨v, hv⟩).isLt
      omega
  · intro d hd
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
    let u : ({c}ᶜ : Set V) := e.symm ⟨d - 1, by omega⟩
    have hu_ne : u.val ≠ c := u.property
    refine ⟨c, u.val, hc u.val hu_ne, ?_⟩
    have hgc : g c = 0 := by simp [g]
    have hgu : g u.val = d := by
      simp only [g, dif_neg hu_ne]
      have hsub : (⟨u.val, hu_ne⟩ : ({c}ᶜ : Set V)) = u := rfl
      rw [hsub]
      simp only [u, Equiv.apply_symm_apply]
      omega
    rw [hgc, hgu]
    simp only [Nat.dist]
    omega

end OMA.GracefulTightStepH1

open OMA.GracefulTightStepH1 in
theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1.H1 :=
  ⟨untight_and_nonadj, star_graceful⟩
