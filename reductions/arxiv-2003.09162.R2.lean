import OMAStatements.S_arxiv_2003_09162

/-!
Reduction of `arxiv-2003.09162` (3-flow-critical graph density `|E| ≤ 3|V| - 8`):
1. Transfers arbitrary finite types `(V, E)` to canonical `(Fin n, Fin m)`.
2. Splits canonical 3-flow-critical loopless multigraphs into small orders `7 ≤ n ≤ 12` (`H1`)
   and larger orders `13 ≤ n` (`H2`).
-/

namespace OMA.R_arxiv_2003_09162_R2

open OMA.S_arxiv_2003_09162

/-- Small canonical 3-flow-critical loopless multigraphs (`7 ≤ n ≤ 12`). -/
def H1 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n),
    7 ≤ n → n ≤ 12 → (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head →
    m ≤ 3 * n - 8

/-- Canonical 3-flow-critical loopless multigraphs of order `13 ≤ n`. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n),
    13 ≤ n → (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head →
    m ≤ 3 * n - 8

lemma transport_flow {V E V' E' : Type} [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']
    (eV : V ≃ V') (eE : E ≃ E') (tail head : E → V) (k : ℕ) (f' : E' → ℤ)
    (hf' : IsNowhereZeroFlow (fun x => eV (tail (eE.symm x))) (fun x => eV (head (eE.symm x))) k f') :
    IsNowhereZeroFlow tail head k (fun e => f' (eE e)) := by
  refine ⟨fun e => hf'.1 (eE e), fun v => ?_⟩
  have hv := hf'.2 (eV v)
  have h1 : (∑ e ∈ Finset.univ.filter (fun e => head e = v), f' (eE e)) =
      ∑ x ∈ Finset.univ.filter (fun x => eV (head (eE.symm x)) = eV v), f' x := by
    refine Finset.sum_bij (fun e _ => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simp [he]
    · intro a _ b _ h; exact eE.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨eE.symm x, ?_, eE.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eV.injective hx
    · intro e _; rfl
  have h2 : (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f' (eE e)) =
      ∑ x ∈ Finset.univ.filter (fun x => eV (tail (eE.symm x)) = eV v), f' x := by
    refine Finset.sum_bij (fun e _ => eE e) ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simp [he]
    · intro a _ b _ h; exact eE.injective h
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine ⟨eE.symm x, ?_, eE.apply_symm_apply x⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eV.injective hx
    · intro e _; rfl
  rw [h1, h2]
  exact hv

lemma transport_reach {V E V' E' : Type} [DecidableEq E] [DecidableEq E']
    (eV : V ≃ V') (eE : E ≃ E') (tail head : E → V) (x : E') {u w : V}
    (hb : Relation.ReflTransGen (AdjAvoiding tail head {eE.symm x}) u w) :
    Relation.ReflTransGen
      (AdjAvoiding (fun y => eV (tail (eE.symm y))) (fun y => eV (head (eE.symm y))) {x})
      (eV u) (eV w) := by
  induction hb with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hadj ih =>
    refine ih.tail ?_
    rcases hadj with ⟨e, he, hdir⟩
    refine ⟨eE e, ?_, ?_⟩
    · intro hmem
      rw [Finset.mem_singleton] at hmem
      exact he (Finset.mem_singleton.mpr (eE.injective (by simpa using hmem)))
    · rcases hdir with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact Or.inl ⟨by simp [ht], by simp [hh]⟩
      · exact Or.inr ⟨by simp [ht], by simp [hh]⟩

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2003_09162.main := by
  intro h1 h2 V E _ _ _ _ tail head hloop hcrit hcard
  let n := Fintype.card V
  let m := Fintype.card E
  let eV : V ≃ Fin n := Fintype.equivFin V
  let eE : E ≃ Fin m := Fintype.equivFin E
  let tail' : Fin m → Fin n := fun x => eV (tail (eE.symm x))
  let head' : Fin m → Fin n := fun x => eV (head (eE.symm x))
  have hloop' : ∀ x, tail' x ≠ head' x := fun x h => hloop (eE.symm x) (eV.injective h)
  have hbridge' : Bridgeless tail' head' := fun x =>
    transport_reach eV eE tail head x (hcrit.1 (eE.symm x))
  have hnoflow' : ¬ ∃ f', IsNowhereZeroFlow tail' head' 3 f' := by
    rintro ⟨f', hf'⟩
    exact hcrit.2.1 ⟨fun e => f' (eE e), transport_flow eV eE tail head 3 f' hf'⟩
  have hcontr' : ∀ x, ContractionHasFlow tail' head' x := by
    intro x
    obtain ⟨f, hf⟩ := hcrit.2.2 (eE.symm x)
    let eSub : {y : Fin m // y ≠ x} ≃ {e : E // e ≠ eE.symm x} :=
      { toFun := fun y => ⟨eE.symm y.1, fun h => y.2 (by have h1 := congrArg eE h; simpa using h1)⟩
        invFun := fun e => ⟨eE e.1, fun h => e.2 (by have h1 := congrArg eE.symm h; simpa using h1)⟩
        left_inv := fun y => Subtype.ext (eE.apply_symm_apply y.1)
        right_inv := fun e => Subtype.ext (eE.symm_apply_apply e.1) }
    refine ⟨fun y => f (eSub y), ?_⟩
    have hmerge : ∀ v : V, merge tail' head' x (eV v) = eV (merge tail head (eE.symm x) v) := by
      intro v
      unfold merge
      by_cases hv : v = head (eE.symm x)
      · subst hv; simp [tail', head']
      · have hv' : eV v ≠ head' x := fun h => hv (eV.injective h)
        simp [hv, hv']
    have htr := transport_flow eV.symm eSub
      (fun y : {y : Fin m // y ≠ x} => merge tail' head' x (tail' y.1))
      (fun y : {y : Fin m // y ≠ x} => merge tail' head' x (head' y.1))
      3 f
    have hf_eq :
        IsNowhereZeroFlow
          (fun y : {e : E // e ≠ eE.symm x} => eV.symm (merge tail' head' x (tail' (eSub.symm y).1)))
          (fun y : {e : E // e ≠ eE.symm x} => eV.symm (merge tail' head' x (head' (eSub.symm y).1)))
          3 f := by
      have ht_eq : (fun y : {e : E // e ≠ eE.symm x} => eV.symm (merge tail' head' x (tail' (eSub.symm y).1))) =
          (fun y : {e : E // e ≠ eE.symm x} => merge tail head (eE.symm x) (tail y.1)) := by
        funext y
        change eV.symm (merge tail' head' x (eV (tail (eE.symm (eE y.1))))) = _
        rw [eE.symm_apply_apply, hmerge, eV.symm_apply_apply]
      have hh_eq : (fun y : {e : E // e ≠ eE.symm x} => eV.symm (merge tail' head' x (head' (eSub.symm y).1))) =
          (fun y : {e : E // e ≠ eE.symm x} => merge tail head (eE.symm x) (head y.1)) := by
        funext y
        change eV.symm (merge tail' head' x (eV (head (eE.symm (eE y.1))))) = _
        rw [eE.symm_apply_apply, hmerge, eV.symm_apply_apply]
      rw [ht_eq, hh_eq]
      exact hf
    exact htr hf_eq
  have hcrit' : IsThreeFlowCritical tail' head' := ⟨hbridge', hnoflow', hcontr'⟩
  by_cases h12 : n ≤ 12
  · exact h1 n m tail' head' hcard h12 hloop' hcrit'
  · exact h2 n m tail' head' (by omega) hloop' hcrit'

end OMA.R_arxiv_2003_09162_R2
