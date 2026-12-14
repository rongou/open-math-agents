import OMAReductions.R_arxiv_2107_09838_R1_H1_R1

-- Proof of step arxiv-2107.09838.R1.H1.R1.H1
-- Adapted from reductions/arxiv-2107.09838.R1.H1.R1.lean and
-- reductions/arxiv-2107.09838.R1.H1.R1.H2.R1.lean.
-- Credit: @TheBeems
-- Source: Lieb and Sahi, On the extension of the FKG inequality to n functions,
-- arXiv:2107.09838, Proposition 3.3, equation (1.1), and the two-dimensional result.

/-!
# Three or more indicators on a fair-bit cube of dimension at most two

We prove `OMA.R_arxiv_2107_09838_R1_H1_R1.H1` by reducing general lower-set families
to pairwise incomparable ones via the cycle-insertion formula (`indicator_antichain_reduction`),
proving that any pairwise incomparable family of lower sets on `{0, 1}^d` with `d ≤ 2`
has at most `2` members (`width_le_two`), and closing `k = 1, 2` via `one_event` and `two_events`.
-/

namespace LowDimFKG

open Equiv Finset OMA.S_arxiv_2107_09838
open scoped BigOperators

set_option maxHeartbeats 4000000 in
private lemma indicator_antichain_reduction (d : ℕ)
    (hAntichain : ∀ n (A : Fin n → Set (Fin d → Bool)), 1 ≤ n →
      (∀ i, IsLowerSet (A i)) → (∀ i j, i ≠ j → ¬ A i ⊆ A j) →
      0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ)^((OMA.S_arxiv_2107_09838.cycles σ).card-1) *
        ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
          (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b)/(2 : ℝ)^d) :
    ∀ n (A : Fin n → Set (Fin d → Bool)), 1 ≤ n → (∀ i, IsLowerSet (A i)) →
      0 ≤ ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ)^((OMA.S_arxiv_2107_09838.cycles σ).card-1) *
        ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
          (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b)/(2 : ℝ)^d := by
  classical
  have preserves_cycle {α β : Type} [Finite α] (σ : Perm α) (τ : Perm β) (f : α → β)
      (hstep : ∀ a, τ.SameCycle (f a) (f (σ a))) {x y : α} (h : σ.SameCycle x y) :
      τ.SameCycle (f x) (f y) := by
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simp [Perm.SameCycle.rfl]
    | succ k hk =>
      rw [pow_succ', Perm.mul_apply]
      exact hk.trans (hstep ((σ ^ k) x))

  have next_cycle {β : Type} (τ : Perm β) (x : β) : τ.SameCycle x (τ x) :=
    Perm.sameCycle_apply_right.mpr Perm.SameCycle.rfl

  have insert_apply_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i : α) :
      (Equiv.swap none (some i) * σ.optionCongr) none = some i := by
    simp

  have insert_apply_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a : α) :
      (Equiv.swap none (some i) * σ.optionCongr) (some a) = if σ a = i then none else some (σ a) := by
    by_cases h : σ a = i <;> simp [h, Equiv.swap_apply_of_ne_of_ne]

  have same_cycle_insert_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a b : α) :
      (Equiv.swap none (some i) * σ.optionCongr).SameCycle (some a) (some b) ↔ σ.SameCycle a b := by
    let τ := Equiv.swap none (some i) * σ.optionCongr
    let forget : Option α → α := fun a => a.getD i
    change τ.SameCycle (some a) (some b) ↔ σ.SameCycle a b
    constructor
    · intro h
      have hstep (x : Option α) : σ.SameCycle (forget x) (forget (τ x)) := by
        cases x with
        | none =>
          rw [insert_apply_none σ i]
          exact Perm.SameCycle.rfl
        | some x =>
          rw [insert_apply_some σ i x]
          split
          · rename_i hxi
            change σ.SameCycle x i
            rw [← hxi]
            exact next_cycle σ x
          · change σ.SameCycle x (σ x)
            exact next_cycle σ x
      exact preserves_cycle τ σ forget hstep h
    · intro h
      apply preserves_cycle σ τ some _ h
      intro x
      by_cases hxi : σ x = i
      · have h₁ : τ (some x) = none := by rw [insert_apply_some σ i x, if_pos hxi]
        have h₂ : τ none = some (σ x) := by rw [insert_apply_none σ i, hxi]
        have h₃ : τ.SameCycle (some x) none := h₁ ▸ next_cycle τ (some x)
        have h₄ : τ.SameCycle none (some (σ x)) := h₂ ▸ next_cycle τ none
        exact h₃.trans h₄
      · have hx : τ (some x) = some (σ x) := by rw [insert_apply_some σ i x, if_neg hxi]
        rw [← hx]
        exact next_cycle τ (some x)

  have same_cycle_insert_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a : α) :
      (Equiv.swap none (some i) * σ.optionCongr).SameCycle (some a) none ↔ σ.SameCycle a i := by
    rw [← Perm.sameCycle_apply_right (y := (none : Option α)), insert_apply_none, same_cycle_insert_some]

  let orbit {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (a : α) : Finset α := by
    classical
    exact univ.filter (σ.SameCycle a)

  have mem_orbit {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (a b : α) : b ∈ orbit σ a ↔ σ.SameCycle a b := by
    classical
    simp [orbit]

  let cycles {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : Finset (Finset α) :=
    univ.image (orbit σ)

  have mem_cycles {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (c : Finset α) : c ∈ cycles σ ↔ ∃ a, orbit σ a = c := by
    simp [cycles]

  let liftSome {α : Type} [Fintype α] [DecidableEq α] : Finset α ↪ Finset (Option α) :=
    (Finset.mapEmbedding Function.Embedding.some).toEmbedding

  have no_none {α : Type} (c : Finset α) : (none : Option α) ∉ c.map Function.Embedding.some := by
    rw [Finset.mem_map]
    rintro ⟨x, _, hx⟩
    exact Option.some_ne_none x hx

  have mem_map_some {α : Type} (c : Finset α) (a : α) :
      some a ∈ c.map Function.Embedding.some ↔ a ∈ c := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, hxa⟩
      exact (Option.some.inj hxa) ▸ hx
    · intro ha
      exact ⟨a, ha, rfl⟩

  let augment {α : Type} [Fintype α] [DecidableEq α] (i : α) : Finset α ↪ Finset (Option α) :=
    { toFun := fun c => if i ∈ c then c.insertNone else liftSome c
      inj' := by
        intro c e h
        have hErase (d : Finset α) : (if i ∈ d then d.insertNone else liftSome d).eraseNone = d := by
          split
          · exact Finset.eraseNone_insertNone d
          · exact Finset.eraseNone_map_some d
        exact (hErase c).symm.trans ((congrArg Finset.eraseNone h).trans (hErase e)) }

  have orbit_insert_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i a : α) :
      orbit (Equiv.swap none (some i) * σ.optionCongr) (some a) = augment i (orbit σ a) := by
    ext x
    cases x with
    | none =>
      rw [mem_orbit, same_cycle_insert_none, ← mem_orbit σ a i]
      change i ∈ orbit σ a ↔ none ∈
        (if i ∈ orbit σ a then (orbit σ a).insertNone else (orbit σ a).map Function.Embedding.some)
      by_cases h : i ∈ orbit σ a
      · rw [if_pos h]
        exact iff_of_true h Finset.none_mem_insertNone
      · rw [if_neg h]
        exact iff_of_false h (no_none (orbit σ a))
    | some x =>
      rw [mem_orbit, same_cycle_insert_some, ← mem_orbit σ a x]
      change x ∈ orbit σ a ↔ some x ∈
        (if i ∈ orbit σ a then (orbit σ a).insertNone else (orbit σ a).map Function.Embedding.some)
      by_cases h : i ∈ orbit σ a
      · rw [if_pos h]
        exact Finset.some_mem_insertNone.symm
      · rw [if_neg h]
        exact (mem_map_some (orbit σ a) x).symm

  have orbit_insert_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i : α) :
      orbit (Equiv.swap none (some i) * σ.optionCongr) none = augment i (orbit σ i) := by
    let τ := Equiv.swap none (some i) * σ.optionCongr
    have h : orbit τ none = orbit τ (some i) := by
      ext b
      have hτ : τ none = some i := insert_apply_none σ i
      rw [mem_orbit, mem_orbit, ← hτ]
      exact Perm.sameCycle_apply_left.symm
    exact h.trans (orbit_insert_some σ i i)

  have cycles_insert {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) (i : α) :
      cycles (Equiv.swap none (some i) * σ.optionCongr) = (cycles σ).map (augment i) := by
    ext c
    rw [mem_cycles, Finset.mem_map]
    constructor
    · rintro ⟨x, hx⟩
      cases x with
      | none => exact ⟨orbit σ i, (mem_cycles σ _).2 ⟨i, rfl⟩, (orbit_insert_none σ i).symm.trans hx⟩
      | some a => exact ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩, (orbit_insert_some σ i a).symm.trans hx⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := (mem_cycles σ b).1 hb
      exact ⟨some a, orbit_insert_some σ i a⟩

  have optionCongr_same_cycle_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) [Nonempty α] (a b : α) :
      Perm.SameCycle σ.optionCongr (some a) (some b) ↔ σ.SameCycle a b := by
    let project : Option α → α := fun a => a.getD (Classical.choice ‹Nonempty α›)
    constructor
    · intro h
      apply preserves_cycle σ.optionCongr σ project _ h
      intro x
      cases x with
      | none => exact Perm.SameCycle.rfl
      | some x => exact next_cycle σ x
    · exact preserves_cycle σ σ.optionCongr some (fun x => next_cycle σ.optionCongr (some x))

  have orbit_optionCongr_none {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) : orbit σ.optionCongr none = {none} := by
    ext x
    rw [mem_orbit, Finset.mem_singleton]
    have hfix : σ.optionCongr (none : Option α) = none := rfl
    exact ⟨fun h => (h.eq_of_left hfix).symm, fun h => h.symm.sameCycle _⟩

  have orbit_optionCongr_some {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) [Nonempty α] (a : α) :
      orbit σ.optionCongr (some a) = liftSome (orbit σ a) := by
    ext x
    cases x with
    | none =>
      have hfix : σ.optionCongr (none : Option α) = none := rfl
      have h : ¬ Perm.SameCycle σ.optionCongr (some a) none := fun h =>
        Option.some_ne_none a (h.eq_of_right hfix)
      rw [mem_orbit]
      exact iff_of_false h (no_none (orbit σ a))
    | some x =>
      rw [mem_orbit, optionCongr_same_cycle_some, ← mem_orbit σ a x]
      exact (mem_map_some (orbit σ a) x).symm

  have cycles_optionCongr {α : Type} [Fintype α] [DecidableEq α] (σ : Perm α) [Nonempty α] :
      cycles σ.optionCongr = insert {none} ((cycles σ).map liftSome) := by
    ext c
    rw [mem_cycles, Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro ⟨x, hx⟩
      cases x with
      | none => exact Or.inl (hx.symm.trans (orbit_optionCongr_none σ))
      | some a => exact Or.inr ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩,
          (orbit_optionCongr_some σ a).symm.trans hx⟩
    · rintro (rfl | ⟨b, hb, rfl⟩)
      · exact ⟨none, orbit_optionCongr_none σ⟩
      · obtain ⟨a, rfl⟩ := (mem_cycles σ b).1 hb
        exact ⟨some a, orbit_optionCongr_some σ a⟩

  let term {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] (M : ℝ) (σ : Perm α) (f : α → β → ℝ) : ℝ :=
    (-1) ^ ((cycles σ).card - 1) * ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c, f i b) / M

  let correlation {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] (M : ℝ) (f : α → β → ℝ) : ℝ :=
    ∑ σ : Perm α, term M σ f

  have prod_augment {α : Type} [Fintype α] [DecidableEq α] {β : Type} (i : α) (c : Finset α) (f : Option α → β → ℝ) (b : β) :
      (∏ j ∈ augment i c, f j b) = ∏ j ∈ c, f (some j) b * (if j = i then f none b else 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    change (∏ j ∈ (if i ∈ c then c.insertNone else c.map Function.Embedding.some), f j b) =
      (∏ j ∈ c, f (some j) b) * (if i ∈ c then f none b else 1)
    by_cases h : i ∈ c
    · rw [if_pos h, if_pos h]
      change (∏ j ∈ Finset.cons none (c.map Function.Embedding.some) (no_none c), f j b) = _
      rw [Finset.prod_cons, Finset.prod_map, mul_comm]
      simp only [Function.Embedding.some_apply]
    · simp only [if_neg h, Finset.prod_map, Function.Embedding.some_apply, mul_one]

  have term_insert {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] (M : ℝ) (σ : Perm α) (i : α)
      (f : Option α → β → ℝ) :
      term M (Equiv.swap none (some i) * σ.optionCongr) f =
        term M σ (fun j b => f (some j) b * (if j = i then f none b else 1)) := by
    unfold term
    rw [cycles_insert, Finset.card_map, Finset.prod_map]
    simp_rw [prod_augment]

  have term_optionCongr {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] [Nonempty α] (M : ℝ) (σ : Perm α)
      (f : Option α → β → ℝ) :
      term M σ.optionCongr f = -((∑ b, f none b) / M) * term M σ (fun j => f (some j)) := by
    have hnot : ({none} : Finset (Option α)) ∉ (cycles σ).map liftSome := by
      intro h
      obtain ⟨c, _, hc⟩ := Finset.mem_map.mp h
      have hn : none ∈ liftSome c := hc.symm ▸ Finset.mem_singleton_self none
      exact no_none c hn
    let a := Classical.choice ‹Nonempty α›
    have hcard : 1 ≤ (cycles σ).card := Finset.card_pos.mpr
      ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩⟩
    have hsign : (-1 : ℝ)^(cycles σ).card = -((-1 : ℝ)^((cycles σ).card - 1)) := by
      have h : (cycles σ).card = (cycles σ).card - 1 + 1 := by omega
      conv_lhs => rw [h, pow_succ]
      ring
    unfold term
    rw [cycles_optionCongr, Finset.card_insert_of_notMem hnot, Finset.card_map,
      Nat.add_sub_cancel, hsign, Finset.prod_insert hnot, Finset.prod_map]
    change -((-1 : ℝ) ^ ((cycles σ).card - 1)) *
        (((∑ b, ∏ i ∈ ({none} : Finset (Option α)), f i b) / M) *
          ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c.map Function.Embedding.some, f i b) / M) = _
    simp only [Finset.prod_singleton, Finset.prod_map, Function.Embedding.some_apply]
    ring

  have recur {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] [Nonempty α] (M : ℝ) (f : Option α → β → ℝ) :
      correlation M f =
        (∑ i : α, correlation M (fun j b => f (some j) b * (if j = i then f none b else 1))) -
          ((∑ b, f none b) / M) * correlation M (fun j : α => f (some j)) := by
    have hsum : ∑ σ : Perm (Option α), term M σ f =
        ∑ q : Option α × Perm α, term M (Perm.decomposeOption.symm q) f :=
      Fintype.sum_equiv Perm.decomposeOption _ _ (by intro σ; simp)
    have hNone (σ : Perm α) : term M (Perm.decomposeOption.symm (none, σ)) f =
        -((∑ b, f none b) / M) * term M σ (fun j => f (some j)) := by
      have he : Perm.decomposeOption.symm (none, σ) = σ.optionCongr :=
        Equiv.ext (fun x => Equiv.Perm.decomposeOption_symm_of_none_apply σ x)
      rw [he, term_optionCongr]
    have hSome (i : α) (σ : Perm α) : term M (Perm.decomposeOption.symm (some i, σ)) f =
        term M σ (fun j b => f (some j) b * (if j = i then f none b else 1)) :=
      term_insert M σ i f
    unfold correlation
    rw [hsum, Fintype.sum_prod_type, Fintype.sum_option]
    simp only [hNone, hSome, ← Finset.mul_sum]
    ring

  have same_cycle_congr {α : Type} [Fintype α] [DecidableEq α] {γ : Type} [Fintype γ] (e : α ≃ γ) (σ : Perm α) (a b : α) :
      (e.permCongr σ).SameCycle (e a) (e b) ↔ σ.SameCycle a b := by
    let τ := e.permCongr σ
    constructor
    · intro h
      have hstep (x : γ) : σ.SameCycle (e.symm x) (e.symm (τ x)) := by
        change σ.SameCycle (e.symm x) (e.symm (e (σ (e.symm x))))
        rw [e.symm_apply_apply]
        exact next_cycle σ (e.symm x)
      simpa using preserves_cycle τ σ e.symm hstep h
    · intro h
      apply preserves_cycle σ τ e _ h
      intro x
      have happ : τ (e x) = e (σ x) := by
        change e (σ (e.symm (e x))) = _
        simp
      rw [← happ]
      exact next_cycle τ (e x)

  have orbit_congr {α : Type} [Fintype α] [DecidableEq α] {γ : Type} [Fintype γ] [DecidableEq γ] (e : α ≃ γ) (σ : Perm α) (a : α) :
      orbit (e.permCongr σ) (e a) = (orbit σ a).map e.toEmbedding := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [mem_orbit, same_cycle_congr, ← mem_orbit σ a x, Finset.mem_map]
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      exact (e.injective hzx) ▸ hz

  have cycles_congr {α : Type} [Fintype α] [DecidableEq α] {γ : Type} [Fintype γ] [DecidableEq γ] (e : α ≃ γ) (σ : Perm α) :
      cycles (e.permCongr σ) = (cycles σ).map (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
    ext c
    rw [mem_cycles, Finset.mem_map]
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨a, rfl⟩ := e.surjective y
      exact ⟨orbit σ a, (mem_cycles σ _).2 ⟨a, rfl⟩, (orbit_congr e σ a).symm.trans hy⟩
    · rintro ⟨b, hb, rfl⟩
      obtain ⟨a, rfl⟩ := (mem_cycles σ b).1 hb
      exact ⟨e a, orbit_congr e σ a⟩

  have correlation_congr {α : Type} [Fintype α] [DecidableEq α] {γ β : Type} [Fintype γ] [DecidableEq γ] [Fintype β]
      (e : α ≃ γ) (M : ℝ) (f : α → β → ℝ) :
      correlation M (f ∘ e.symm) = correlation M f := by
    unfold correlation
    symm
    apply Fintype.sum_equiv (Equiv.permCongr e)
    intro σ
    unfold term
    rw [cycles_congr, Finset.card_map, Finset.prod_map]
    congr 1
    apply Finset.prod_congr rfl
    intro c _
    change (∑ b, ∏ i ∈ c, f i b) / M =
      (∑ b, ∏ i ∈ c.map e.toEmbedding, f (e.symm i) b) / M
    simp only [Finset.prod_map, Equiv.toEmbedding_apply, Equiv.symm_apply_apply]

  let indic {α : Type} [Fintype α] [DecidableEq α] {β : Type} (A : α → Set β) (i : α) (b : β) : ℝ :=
    (A i).indicator (fun _ => 1) b

  have comparable_option {α : Type} [Fintype α] [DecidableEq α] {β : Type} [Fintype β] [Preorder β] [Nonempty α]
      (A : Option α → Set β) (hA : ∀ i, IsLowerSet (A i)) (i : α) (hi : A (some i) ⊆ A none)
      (M : ℝ) (hM : 0 < M) (hMass : (Fintype.card β : ℝ) ≤ M)
      (ih : ∀ G : α → Set β, (∀ j, IsLowerSet (G j)) → 0 ≤ correlation M (indic G)) :
      0 ≤ correlation M (indic A) := by
    classical
    let B : α → Set β := fun j => A (some j)
    let G (j : α) (k : α) : Set β := if k = j then B k ∩ A none else B k
    have hl (j k) : IsLowerSet (G j k) := by
      dsimp only [G]
      split
      · exact (hA (some k)).inter (hA none)
      · exact hA (some k)
    have hGi : G i = B := by
      funext j
      by_cases h : j = i
      · subst j
        simpa only [G, if_pos rfl] using Set.inter_eq_left.mpr hi
      · simp [G, h]
    have hfun (j : α) :
        (fun k b => indic A (some k) b * (if k = j then indic A none b else 1)) = indic (G j) := by
      funext k b
      by_cases h : k = j
      · subst k
        by_cases h₁ : b ∈ A (some j) <;> by_cases h₂ : b ∈ A none <;>
          simp [G, indic, B, Set.indicator_apply, h₁, h₂]
      · simp [G, B, indic, h]
    have hB : 0 ≤ correlation M (indic B) := ih B (fun j => hA (some j))
    have hsum : correlation M (indic B) ≤ ∑ j : α, correlation M (indic (G j)) := by
      rw [← hGi]
      exact Finset.single_le_sum (fun j _ => ih (G j) (hl j)) (Finset.mem_univ i)
    have havg : (∑ b, indic A none b) / M ≤ 1 := by
      rw [div_le_iff₀ hM, one_mul]
      calc
        _ ≤ ∑ _b : β, (1 : ℝ) := Finset.sum_le_sum fun b _ => by
          by_cases hb : b ∈ A none <;> simp [indic, hb]
        _ ≤ M := by simpa using hMass
    rw [recur]
    simp only [hfun]
    change 0 ≤ (∑ j : α, correlation M (indic (G j))) -
      ((∑ b, indic A none b) / M) * correlation M (indic B)
    have hmul : ((∑ b, indic A none b) / M) * correlation M (indic B) ≤ correlation M (indic B) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right havg hB
    exact sub_nonneg.mpr (hmul.trans hsum)

  have from_incomparable {β : Type} [Fintype β] [Preorder β]
      (M : ℝ) (hM : 0 < M) (hMass : (Fintype.card β : ℝ) ≤ M)
      (hAntichain : ∀ n (A : Fin n → Set β), 0 < n → (∀ i, IsLowerSet (A i)) →
        (∀ i j, i ≠ j → ¬ A i ⊆ A j) → 0 ≤ correlation M (indic A)) :
      ∀ n (A : Fin n → Set β), 0 < n → (∀ i, IsLowerSet (A i)) → 0 ≤ correlation M (indic A) := by
    intro n
    induction n with
    | zero => intro A hn; exact (Nat.not_lt_zero _ hn).elim
    | succ n ih =>
      intro A hn hA
      by_cases h : ∃ i j : Fin (n + 1), i ≠ j ∧ A i ⊆ A j
      · obtain ⟨i, j, hne, hsub⟩ := h
        have hn' : 0 < n := by
          by_contra hn'
          obtain rfl : n = 0 := by omega
          apply hne
          apply Fin.ext
          have hi := i.isLt
          have hj := j.isLt
          omega
        let : Nonempty (Fin n) := ⟨⟨0, hn'⟩⟩
        let e := finSuccEquiv' j
        have he : e j = none := finSuccEquiv'_at j
        have hsome : e i ≠ none := fun h => hne (e.injective (h.trans he.symm))
        obtain ⟨k, hk⟩ : ∃ k, e i = some k := by
          cases h : e i with
          | none => exact (hsome h).elim
          | some k => exact ⟨k, rfl⟩
        rw [← correlation_congr e M (indic A)]
        change 0 ≤ correlation M (indic (A ∘ e.symm))
        apply comparable_option (A ∘ e.symm) (fun u => hA (e.symm u)) k _ M hM hMass
          (fun G hG => ih G hn' hG)
        change A (e.symm (some k)) ⊆ A (e.symm none)
        rw [← hk, ← he, e.symm_apply_apply, e.symm_apply_apply]
        exact hsub
      · exact hAntichain (n + 1) A hn hA fun i j hne hle => h ⟨i, j, hne, hle⟩
  have compare_score (n : ℕ) (A : Fin n → Set (Fin d → Bool)) :
      correlation ((2 : ℝ)^d) (indic A) =
        ∑ σ : Equiv.Perm (Fin n), (-1 : ℝ)^((OMA.S_arxiv_2107_09838.cycles σ).card-1) *
          ∏ c ∈ OMA.S_arxiv_2107_09838.cycles σ,
            (∑ b : Fin d → Bool, ∏ i ∈ c, (A i).indicator (fun _ => (1 : ℝ)) b)/(2 : ℝ)^d := by
    have hc (σ : Perm (Fin n)) : cycles σ = OMA.S_arxiv_2107_09838.cycles σ := by
      have ho (i : Fin n) : orbit σ i = univ.filter (σ.SameCycle i) := by
        ext j
        simp [mem_orbit]
      have ho' : orbit σ = (fun i => univ.filter (σ.SameCycle i)) := funext ho
      change univ.image (orbit σ) = univ.image (fun i => univ.filter (σ.SameCycle i))
      rw [ho']
    simp only [correlation, term, indic, hc]
  intro n A hn hA
  rw [← compare_score]
  have hmass : (Fintype.card (Fin d → Bool) : ℝ) ≤ (2 : ℝ)^d := by simp
  refine from_incomparable ((2 : ℝ)^d) (by positivity) hmass ?_ n A (by omega) hA
  intro k B hk hB hcmp
  rw [compare_score]
  exact hAntichain k B (by omega) hB hcmp

private lemma width_le_two {d k : ℕ} (hd : d ≤ 2) (B : Fin k → Set (Fin d → Bool))
    (hB : ∀ i, IsLowerSet (B i)) (hInc : ∀ i j, i ≠ j → ¬ B i ⊆ B j) : k ≤ 2 := by
  classical
  by_cases hk : k ≤ 1
  · omega
  have hk2 : 2 ≤ k := by omega
  rcases Nat.lt_or_eq_of_le hd with hd1 | rfl
  · have htotal : ∀ x y : Fin d → Bool, x ≤ y ∨ y ≤ x := by
      intro x y
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hd1) with hd0 | rfl
      · have : d = 0 := by omega
        subst this
        left
        intro i
        exact Fin.elim0 i
      · rcases le_total (x 0) (y 0) with h | h
        · left
          intro i
          rw [Fin.eq_zero i]
          exact h
        · right
          intro i
          rw [Fin.eq_zero i]
          exact h
    let i0 : Fin k := ⟨0, by omega⟩
    let i1 : Fin k := ⟨1, by omega⟩
    have hne : i0 ≠ i1 := fun h => by
      have hval : (0 : ℕ) = 1 := congrArg Fin.val h
      omega
    have h01 : ¬ B i0 ⊆ B i1 := hInc i0 i1 hne
    have h10 : ¬ B i1 ⊆ B i0 := hInc i1 i0 hne.symm
    rw [Set.not_subset] at h01 h10
    obtain ⟨x, hx0, hx1⟩ := h01
    obtain ⟨y, hy1, hy0⟩ := h10
    rcases htotal x y with hxy | hyx
    · exact False.elim (hx1 (hB i1 hxy hy1))
    · exact False.elim (hy0 (hB i0 hyx hx0))
  · let bot : Fin 2 → Bool := fun _ => false
    let top : Fin 2 → Bool := fun _ => true
    let e01 : Fin 2 → Bool := fun j => if j = 0 then false else true
    let e10 : Fin 2 → Bool := fun j => if j = 0 then true else false
    have hbot_le : ∀ x : Fin 2 → Bool, bot ≤ x := fun x j => Bool.false_le (x j)
    have hle_top : ∀ x : Fin 2 → Bool, x ≤ top := fun x j => Bool.le_true (x j)
    have other_index (i : Fin k) : ∃ j : Fin k, i ≠ j := by
      by_cases h0 : i.val = 0
      · refine ⟨⟨1, hk2⟩, fun h => ?_⟩
        have hval : (0 : ℕ) = 1 := by simpa [h0] using congrArg Fin.val h
        omega
      · exact ⟨⟨0, by omega⟩, fun h => h0 (congrArg Fin.val h)⟩
    have hbot_mem (i : Fin k) : bot ∈ B i := by
      obtain ⟨j, hne⟩ := other_index i
      have hnot := hInc i j hne
      rw [Set.not_subset] at hnot
      obtain ⟨x, hx, _⟩ := hnot
      exact hB i (hbot_le x) hx
    have htop_not_mem (i : Fin k) : top ∉ B i := by
      obtain ⟨j, hne⟩ := other_index i
      have hnot := hInc j i (Ne.symm hne)
      rw [Set.not_subset] at hnot
      obtain ⟨y, _, hy⟩ := hnot
      intro htop
      exact hy (hB i (hle_top y) htop)
    have hcoord (x : Fin 2 → Bool) :
        x = bot ∨ x = e01 ∨ x = e10 ∨ x = top := by
      cases hx0 : x 0 <;> cases hx1 : x 1
      · left; funext t; fin_cases t <;> simp [bot, hx0, hx1]
      · right; left; funext t; fin_cases t <;> simp [e01, hx0, hx1]
      · right; right; left; funext t; fin_cases t <;> simp [e10, hx0, hx1]
      · right; right; right; funext t; fin_cases t <;> simp [top, hx0, hx1]
    let g : Fin k → Bool := fun i => decide (e01 ∈ B i)
    have hinj : Function.Injective g := by
      intro i j hij
      by_contra hne
      have he01 : e01 ∈ B i ↔ e01 ∈ B j := by
        simpa [g] using hij
      have hsub_of : ∀ {a b : Fin k}, (e01 ∈ B a → e01 ∈ B b) → (e10 ∈ B a → e10 ∈ B b) →
          B a ⊆ B b := by
        intro a b h_e01 h_e10 x hx
        rcases hcoord x with rfl | rfl | rfl | rfl
        · exact hbot_mem b
        · exact h_e01 hx
        · exact h_e10 hx
        · exact False.elim (htop_not_mem a hx)
      by_cases hi10 : e10 ∈ B i
      · by_cases hj10 : e10 ∈ B j
        · exact hInc i j hne (hsub_of he01.mp (fun _ => hj10))
        · exact hInc j i (Ne.symm hne) (hsub_of he01.mpr (fun h => False.elim (hj10 h)))
      · exact hInc i j hne (hsub_of he01.mp (fun h => False.elim (hi10 h)))
    have hcard := Fintype.card_le_of_injective g hinj
    simpa using hcard

private lemma one_event {d : ℕ} (f : Fin 1 → (Fin d → Bool) → ℝ)
    (hn : ∀ i b, 0 ≤ f i b) :
    0 ≤ ∑ σ : Equiv.Perm (Fin 1), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c, f i b) / (2 : ℝ) ^ d := by
  apply Finset.sum_nonneg
  intro σ _
  have hc : (cycles σ).card ≤ 1 := by
    unfold cycles
    exact (Finset.card_image_le (s := (Finset.univ : Finset (Fin 1)))
      (f := fun i => Finset.univ.filter fun j => σ.SameCycle i j)).trans (by simp)
  rw [Nat.sub_eq_zero_of_le hc, pow_zero, one_mul]
  exact Finset.prod_nonneg fun c _ => div_nonneg
    (Finset.sum_nonneg fun b _ => Finset.prod_nonneg fun i _ => hn i b) (by positivity)

private lemma identity_ne_swap : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 2) => σ 0) h
  simp at h0

private lemma permutations_two : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
    {1, Equiv.swap 0 1} := by
  classical
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  norm_num [Fintype.card_perm, Nat.factorial, Finset.card_pair identity_ne_swap]

private lemma identity_cycles : cycles (1 : Equiv.Perm (Fin 2)) =
    {({0} : Finset (Fin 2)), {1}} := by
  classical
  have hs (i : Fin 2) : (Finset.univ.filter fun j => (1 : Equiv.Perm (Fin 2)).SameCycle i j) =
      {i} := by
    ext j
    simp [Equiv.Perm.sameCycle_one, eq_comm]
  have hFin : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  unfold cycles
  simp_rw [hs]
  simp [hFin]

private lemma swap_cycles : cycles (Equiv.swap (0 : Fin 2) 1) = {Finset.univ} := by
  classical
  have hs (i j : Fin 2) : (Equiv.swap (0 : Fin 2) 1).SameCycle i j := by
    fin_cases i <;> fin_cases j <;> first
    | exact Equiv.Perm.SameCycle.rfl
    | exact ⟨1, by simp⟩
  ext c
  simp [cycles, hs, eq_comm]

private lemma two_events {d : ℕ} (f : Fin 2 → (Fin d → Bool) → ℝ)
    (hn : ∀ i b, 0 ≤ f i b) (hf : ∀ i, Antitone (f i)) :
    0 ≤ ∑ σ : Equiv.Perm (Fin 2), (-1 : ℝ) ^ ((cycles σ).card - 1) *
      ∏ c ∈ cycles σ, (∑ b, ∏ i ∈ c, f i b) / (2 : ℝ) ^ d := by
  classical
  have hfour := four_functions_theorem_univ (f 0) (f 1) (fun b => f 0 b * f 1 b)
    (fun _ => 1) (hn 0) (hn 1) (fun b => mul_nonneg (hn 0 b) (hn 1 b))
    (fun _ => zero_le_one) (fun a b => by
      simpa only [mul_one] using
        mul_le_mul (hf 0 inf_le_left) (hf 1 inf_le_right) (hn 1 b) (hn 0 (a ⊓ b)))
  have hsize : (∑ b : Fin d → Bool, (1 : ℝ)) = 2 ^ d := by simp
  rw [hsize] at hfour
  have hden : 0 < (2 : ℝ) ^ d := by positivity
  have hprob : (∑ b, f 0 b) / (2 : ℝ) ^ d * ((∑ b, f 1 b) / (2 : ℝ) ^ d) ≤
      (∑ b, f 0 b * f 1 b) / (2 : ℝ) ^ d := by
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden hden) hden]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfour hden.le
  have hsneq : ({(0 : Fin 2)} : Finset (Fin 2)) ≠ {1} := by decide
  rw [permutations_two, Finset.sum_pair identity_ne_swap, identity_cycles, swap_cycles]
  norm_num [Finset.card_pair hsneq, Finset.prod_pair hsneq, Fin.prod_univ_two]
  linarith only [hprob]

theorem main : OMA.R_arxiv_2107_09838_R1_H1_R1.H1 := by
  classical
  intro d n A hd hn hA
  refine indicator_antichain_reduction d ?_ n A (by omega) hA
  intro k B hkn hB hInc
  have hk2 : k ≤ 2 := width_le_two hd B hB hInc
  let f (i : Fin k) (b : Fin d → Bool) : ℝ := (B i).indicator (fun _ => 1) b
  have h0 (i b) : 0 ≤ f i b := by
    by_cases h : b ∈ B i <;> simp [f, h]
  have hf (i) : Antitone (f i) := by
    intro x y hxy
    by_cases h : y ∈ B i
    · simp [f, h, hB i hxy h]
    · simpa [f, h] using h0 i x
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · exact one_event f h0
  · exact two_events f h0 hf

end LowDimFKG

theorem OMA.solution : OMA.R_arxiv_2107_09838_R1_H1_R1.H1 := LowDimFKG.main
