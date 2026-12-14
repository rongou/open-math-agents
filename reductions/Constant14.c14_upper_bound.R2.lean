import FormalConjectures.OptimizationConstants.«14»

/-!
# An internal clock and finite axiom fragments for the 230-state bound

The indexed history is an internal function on the model's natural numbers. Its value
at zero is the blank initial configuration and its successor values use the literal
transition table. H1 transfers proofs of each sign from the orbit sentence to this
history sentence. H2 asks for a history on which two consistent extensions of a
finite fragment disagree. The machine and its state count may vary with the fragment.

The proof gathers one finite axiom support per transition table. If the full theory
decided every table's history, the union of those supports would be a single finite
fragment deciding them all, contradicting H2.

Credit: @kasugano-haluka. The negation-involution argument is also used in the
merged reduction Constant14.c14_upper_bound.R1.H2.R1 by @Narden91.
-/

namespace OMA.R_Constant14_c14_upper_bound_R2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing BusyBeaver Constant14

/-- Both signs of the orbit sentence transfer to the computation indexed by internal time. -/
def H1 : Prop :=
  let history (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)) : SetTheorySentence :=
    f“∃ r ∈ !function.dfn (!(configSet (n + 1))) (!isω),
      !value.dfn r (!zero) = (!initialConfig) ∧
      (∀ t ∈ !isω, !value.dfn r (!succ.dfn t) =
        !value.dfn (!(nextStep (n + 1) (instructionTable M))) (!value.dfn r t)) ∧
      ∃ t ∈ !isω, ∃ m ∈ !integers, ∃ g ∈ !function.dfn (!(numeral 2)) (!integers),
        !value.dfn r t = !kpair.dfn (!(numeral n)) (!kpair.dfn m g)”
  ∀ {n : ℕ} [NeZero n] (M : Machine (Fin 2) (Fin n)),
    (Entailment.Provable 𝗭𝗙𝗖 (halts M) → Entailment.Provable 𝗭𝗙𝗖 (history n M)) ∧
    (Entailment.Provable 𝗭𝗙𝗖 (∼halts M) → Entailment.Provable 𝗭𝗙𝗖 (∼history n M))

/-- Each finite axiom fragment admits both signs of some bounded machine's indexed history. -/
def H2 : Prop :=
  let history (n : ℕ) [NeZero n] (M : Machine (Fin 2) (Fin n)) : SetTheorySentence :=
    f“∃ r ∈ !function.dfn (!(configSet (n + 1))) (!isω),
      !value.dfn r (!zero) = (!initialConfig) ∧
      (∀ t ∈ !isω, !value.dfn r (!succ.dfn t) =
        !value.dfn (!(nextStep (n + 1) (instructionTable M))) (!value.dfn r t)) ∧
      ∃ t ∈ !isω, ∃ m ∈ !integers, ∃ g ∈ !function.dfn (!(numeral 2)) (!integers),
        !value.dfn r t = !kpair.dfn (!(numeral n)) (!kpair.dfn m g)”
  ∀ F : Finset SetTheorySentence, (F : SetTheory) ⊆ 𝗭𝗙𝗖 →
    ∃ w : (k : Fin 230) × Machine (Fin 2) (Fin (k.val + 1)),
      (insert (history (w.1.val + 1) w.2) (F : SetTheory) ⊬ ⊥) ∧
      (insert (∼history (w.1.val + 1) w.2) (F : SetTheory) ⊬ ⊥)

section Proofs

private theorem double_negation {L : Language} {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula L ξ n), ∼(∼φ) = φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ ψ => congrArg₂ Semiformula.and (double_negation φ) (double_negation ψ)
  | _, .or φ ψ => congrArg₂ Semiformula.or (double_negation φ) (double_negation ψ)
  | _, .all φ => congrArg Semiformula.all (double_negation φ)
  | _, .exs φ => congrArg Semiformula.exs (double_negation φ)

/-- The concrete multiset of axioms in an LK proof supplies its finite support. -/
private theorem finite_support {T : SetTheory} {σ : SetTheorySentence}
    (hp : Entailment.Provable T σ) :
    ∃ F : Finset SetTheorySentence, (F : SetTheory) ⊆ T ∧
      Entailment.Provable (F : SetTheory) σ := by
  classical
  obtain ⟨⟨A, hA, d⟩⟩ := hp
  exact ⟨A.toFinset, fun ψ hψ => hA ψ (Multiset.mem_toFinset.mp hψ),
    ⟨⟨A, fun _ hψ => Multiset.mem_toFinset.mpr hψ, d⟩⟩⟩

private theorem weaken_proof {T U : SetTheory} {σ : SetTheorySentence}
    (hTU : T ⊆ U) (hp : Entailment.Provable T σ) : Entailment.Provable U σ := by
  obtain ⟨⟨A, hA, d⟩⟩ := hp
  exact ⟨⟨A, fun ψ hψ => hTU (hA ψ hψ), d⟩⟩

/-- A proof of the opposite of a new axiom gives a proof of falsity in the extension. -/
private theorem inconsistent_insert {T : SetTheory} {σ τ : SetTheorySentence}
    (opposite : ∼τ = σ) (hp : Entailment.Provable T σ) :
    Entailment.Provable (insert τ T) (⊥ : SetTheorySentence) := by
  obtain ⟨⟨A, hA, d⟩⟩ := hp
  refine ⟨⟨τ ::ₘ A, ?_, ?_⟩⟩
  · intro ψ hψ
    rcases Multiset.mem_cons.mp hψ with rfl | h
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (hA ψ h)
  · apply Derivation.contraction d
    intro x hx
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.mp hx
    apply Multiset.mem_map.mpr
    refine ⟨s, Multiset.mem_add.mpr (Or.inr ?_), rfl⟩
    change s ∈ (τ ::ₘ A).map (∼·)
    rw [Multiset.map_cons, opposite]
    rcases Multiset.mem_add.mp hs with h | h
    · exact Multiset.mem_cons.mpr (Or.inl (Multiset.mem_singleton.mp h))
    · exact Multiset.mem_cons.mpr (Or.inr h)

/-- Finiteness of the family allows the witness index to depend on the fragment. -/
private theorem independent_of_fragments {I : Type} [Finite I] {T : SetTheory}
    (sentence : I → SetTheorySentence)
    (localConsistency : ∀ F : Finset SetTheorySentence, (F : SetTheory) ⊆ T →
      ∃ i, (insert (sentence i) (F : SetTheory) ⊬ ⊥) ∧
        (insert (∼sentence i) (F : SetTheory) ⊬ ⊥)) :
    ∃ i, (T ⊬ sentence i) ∧ (T ⊬ ∼sentence i) := by
  classical
  let _ := Fintype.ofFinite I
  by_contra h
  have one (i : I) : ∃ F : Finset SetTheorySentence, (F : SetTheory) ⊆ T ∧
      (Entailment.Provable (F : SetTheory) (sentence i) ∨
       Entailment.Provable (F : SetTheory) (∼sentence i)) := by
    by_cases pos : Entailment.Provable T (sentence i)
    · obtain ⟨F, hFT, hp⟩ := finite_support pos
      exact ⟨F, hFT, Or.inl hp⟩
    · have neg : Entailment.Provable T (∼sentence i) := by
        by_contra hn
        exact h ⟨i, pos, hn⟩
      obtain ⟨F, hFT, hp⟩ := finite_support neg
      exact ⟨F, hFT, Or.inr hp⟩
  choose support sub decides using one
  let F := Finset.univ.biUnion support
  have contained : (F : SetTheory) ⊆ T := by
    intro ψ hψ
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hψ
    exact sub i hi
  obtain ⟨i, withPos, withNeg⟩ := localConsistency F contained
  have includes : (support i : SetTheory) ⊆ (F : SetTheory) :=
    Finset.subset_biUnion_of_mem support (Finset.mem_univ i)
  rcases decides i with hp | hn
  · exact withNeg (inconsistent_insert (double_negation _) (weaken_proof includes hp))
  · exact withPos (inconsistent_insert rfl (weaken_proof includes hn))

private theorem finite_tables (k : Fin 230) :
    Finite (Machine (Fin 2) (Fin (k.val + 1))) := by
  let _ : Finite (Stmt (Fin 2)) := Finite.of_surjective
    (fun a : Fin 2 × Bool => Stmt.write a.1 (if a.2 then .left else .right)) (by
      rintro ⟨s, d⟩
      cases d with
      | left => exact ⟨(s, true), rfl⟩
      | right => exact ⟨(s, false), rfl⟩)
  unfold Machine
  infer_instance

end Proofs

theorem main : H1 → H2 → type_of% @Constant14.c14_upper_bound := by
  intro transfer hLocal
  let _ : ∀ k : Fin 230, Finite (Machine (Fin 2) (Fin (k.val + 1))) := finite_tables
  obtain ⟨⟨k, M⟩, hp, hn⟩ := independent_of_fragments
    (I := (k : Fin 230) × Machine (Fin 2) (Fin (k.val + 1))) (T := 𝗭𝗙𝗖) _ hLocal
  obtain ⟨pos, neg⟩ := transfer M
  have upper : C14 ≤ k.val + 1 :=
    Nat.sInf_le ⟨inferInstance, M, fun h => hp (pos h), fun h => hn (neg h)⟩
  exact upper.trans k.isLt

end OMA.R_Constant14_c14_upper_bound_R2
