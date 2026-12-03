import Mathlib

/-!
# The parabolic complex of an Artin group of FC type

Source: https://arxiv.org/abs/1906.07058, Conjecture 5.6
Credit: @romechenko

Use the one-skeleton from Definition 4.1 and the unit-edge path distance.
Following the proof of Theorem 5.3, vertices in different components are
at infinite distance. Hyperbolicity is expressed by a uniform four-point
bound on the finite distances within each component.
-/

namespace OMA.S_arxiv_1906_07058

variable {S : Type} (M : CoxeterMatrix S)

def artinRelations : Set (FreeGroup S) :=
  {r | ∃ i j : S, i ≠ j ∧ M i j ≠ 0 ∧
    r = ((CoxeterSystem.braidWord M i j).map FreeGroup.of).prod *
      (((CoxeterSystem.braidWord M j i).map FreeGroup.of).prod)⁻¹}

abbrev ArtinGroup := PresentedGroup (artinRelations M)

def restrictMatrix (T : Set S) : CoxeterMatrix T where
  M i j := M i.val j.val
  isSymm := by
    ext i j
    exact M.symmetric j.val i.val
  diagonal i := M.diagonal i.val
  off_diagonal i j hij := M.off_diagonal i.val j.val (fun h => hij (Subtype.ext h))

def IsFC : Prop :=
  ∀ T : Set S, (∀ i j : T, i ≠ j → M i.val j.val ≠ 0) →
    Finite (restrictMatrix M T).Group

def Irreducible : Prop :=
  ∀ T : Set S, T.Nonempty → Tᶜ.Nonempty →
    ∃ i ∈ T, ∃ j ∈ Tᶜ, M i j ≠ 2

def standardParabolic (T : Set S) : Subgroup (ArtinGroup M) :=
  Subgroup.closure (PresentedGroup.of '' T)

def Vertex :=
  {P : Subgroup (ArtinGroup M) // P ≠ ⊤ ∧
    ∃ (T : Set S) (g : ArtinGroup M), T.Nonempty ∧
      Finite (restrictMatrix M T).Group ∧
      Irreducible (restrictMatrix M T) ∧
      P = (standardParabolic M T).map (MulAut.conj g).toMonoidHom}

def parabolicGraph : SimpleGraph (Vertex M) where
  Adj p q := p ≠ q ∧
    (p.val < q.val ∨ q.val < p.val ∨
      (p.val ⊓ q.val = ⊥ ∧ ∀ a ∈ p.val, ∀ b ∈ q.val, Commute a b))
  symm := ⟨by
    rintro p q ⟨hne, hpq | hqp | ⟨hdisj, hcomm⟩⟩
    · exact ⟨Ne.symm hne, Or.inr (Or.inl hpq)⟩
    · exact ⟨Ne.symm hne, Or.inl hqp⟩
    · exact ⟨Ne.symm hne, Or.inr (Or.inr
        ⟨by simpa [inf_comm] using hdisj, fun b hb a ha => (hcomm a ha b hb).symm⟩)⟩⟩
  loopless := ⟨by
    intro p h
    exact h.1 rfl⟩

def FourPointHyperbolic {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ δ : ℕ, ∀ a b c d : V,
    G.Reachable a b → G.Reachable a c → G.Reachable a d →
    G.edist a b + G.edist c d ≤
      max (G.edist a c + G.edist b d) (G.edist a d + G.edist b c) + 2 * (δ : ℕ∞)

theorem main :
    ∀ (S : Type) [Finite S] [Nontrivial S] (M : CoxeterMatrix S),
      Irreducible M → IsFC M →
        (∀ N : ℕ, ∃ p q : Vertex M, (N : ℕ∞) < (parabolicGraph M).edist p q) ∧
          FourPointHyperbolic (parabolicGraph M) := by
  sorry

end OMA.S_arxiv_1906_07058
