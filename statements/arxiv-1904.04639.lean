import Mathlib

/-!
# Separation profiles and hyperbolicity of finitely presented groups

Source: https://arxiv.org/abs/1904.04639, Question 1.5
Credit: @romechenko

When computing the separation profile, the maximum can be taken over
induced subgraphs. On a fixed vertex set, adding edges cannot make the
minimum balanced separator smaller. Balance is measured against the
original vertex count, before deleting the separator.
-/

open Filter

namespace OMA.S_arxiv_1904_04639

def FinitelyPresented (G : Type) [Group G] : Prop :=
  ∃ (n : ℕ) (rels : Finset (FreeGroup (Fin n))),
    Nonempty (G ≃* PresentedGroup (rels : Set (FreeGroup (Fin n))))

def cayleyGraph {G : Type} [Group G] (S : Finset G) : SimpleGraph G where
  Adj x y := x ≠ y ∧ (x⁻¹ * y ∈ S ∨ y⁻¹ * x ∈ S)
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def remaining {V : Type} (vertices separator : Finset V) : Set V :=
  (vertices : Set V) \ (separator : Set V)

def BalancedSeparator {V : Type} (G : SimpleGraph V)
    (vertices separator : Finset V) : Prop :=
  separator ⊆ vertices ∧
    ∀ v : remaining vertices separator,
      2 * ({w | (G.induce (remaining vertices separator)).Reachable v w} :
        Set (remaining vertices separator)).ncard ≤ vertices.card

noncomputable def cutSize {V : Type} (G : SimpleGraph V) (vertices : Finset V) : ℕ :=
  sInf {k | ∃ separator : Finset V, BalancedSeparator G vertices separator ∧ separator.card = k}

noncomputable def separation {V : Type} (G : SimpleGraph V) (n : ℕ) : ℕ :=
  sSup {k | ∃ vertices : Finset V, vertices.card ≤ n ∧ cutSize G vertices = k}

def FourPointHyperbolic {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ δ : ℕ, ∀ a b c d : V,
    G.dist a b + G.dist c d ≤
      max (G.dist a c + G.dist b d) (G.dist a d + G.dist b c) + 2 * δ

theorem main :
    ∀ (G : Type) [Group G], FinitelyPresented G →
      ∀ (S : Finset G), Subgroup.closure (S : Set G) = ⊤ →
        Asymptotics.IsLittleO atTop
          (fun n : ℕ => (separation (cayleyGraph S) n : ℝ))
          (fun n : ℕ => Real.sqrt (n : ℝ)) →
        FourPointHyperbolic (cayleyGraph S) := by
  sorry

end OMA.S_arxiv_1904_04639
