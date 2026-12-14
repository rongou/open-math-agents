import OMAReductions.R_Erdos101_erdos_101_R2_H1_R6_H2_R1

namespace OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

def H1 : Prop :=
  ∀ η : ℝ, 0 < η → η < 1 / 12 → ∃ k C : ℕ, ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ,
    ∀ (S B : Finset ℝ²) (D : ℕ),
    let L := linesWithPointsFor 4 (S : Set ℝ²)
    let deg := fun p : ℝ² => (L ∩ {l : AffineSubspace ℝ ℝ² | p ∈ l}).ncard
    N ≤ S.card → B ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
    η * S.card ≤ B.card → η * (S.card : ℝ) ^ 2 ≤ L.ncard →
    η * S.card ≤ D → 3 * D ≤ S.card → (∀ p ∈ S, η * S.card ≤ deg p) →
    (∀ p ∈ B, D ≤ deg p ∧ deg p < 2 * D) →
    ∃ T : Finset (S × S × S), ExplicitDisjoint T ∧ σ * (S.card : ℝ) ^ 2 ≤ T.card ∧
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
      (∀ e ∈ T, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
        line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ L) ∧
      ∃ A B' : S × S × S → ℝˣ,
        (∀ e ∈ T, (A e : ℝ) + (B' e : ℝ) = 1 ∧
          (A e : ℝ) • (e.1 : ℝ²) + (B' e : ℝ) • (e.2.1 : ℝ²) = (e.2.2 : ℝ²)) ∧
        ∃ (K : Finset ℝˣ) (F : Finset (S × S × S)), K.card ≤ k ∧ F.card ≤ C * T.card ∧
          ∀ x y z u v w, (x,y,u) ∈ T → (x,v,z) ∈ T → (w,y,z) ∈ T →
            A (x,v,z) * (B' (x,y,u) / A (x,y,u)) / B' (w,y,z) ∈ K ∨ (x,y,z) ∈ F

-- Descend three independent edge labels to the three pair projections.
def H2 : Prop :=
  ∀ (V : Type) (T : Finset (V × V × V)), ExplicitDisjoint T →
    ∀ A B D : V × V × V → ℝˣ, ∃ a b d : V → V → ℝˣ,
      ∀ x y z, (x,y,z) ∈ T → a x z = A (x,y,z) ∧ b y z = B (x,y,z) ∧ d x y = D (x,y,z)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1.H1 := by
  intro geom descend η hp hs
  obtain ⟨k,C,σ,hσ,N,hN⟩ := geom η hp hs
  refine ⟨k,C,σ,hσ,N,?_⟩
  intro S B D L deg hn hsub h5 hB hL hlo hhi hdeg hreg
  obtain ⟨T,hd,ht,hi,hl,A,B',hw,K,F,hk,hf,hcover⟩ :=
    hN S B D hn hsub h5 hB hL hlo hhi hdeg hreg
  obtain ⟨a,b,d,h⟩ := descend S T hd A B' (fun e => B' e / A e)
  refine ⟨T,hd,ht,hi,hl,a,b,d,?_,K,F,hk,hf,?_⟩
  · intro e he
    obtain ⟨ha,hb,hd'⟩ := h e.1 e.2.1 e.2.2 he
    rw [ha,hb,hd']
    exact ⟨(hw e he).1,(hw e he).2,rfl⟩
  · intro x y z ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw'⟩
    rw [(h x v z hv).1,(h x y u hu).2.2,(h w y z hw').2.1]
    exact hcover x y z u v w hu hv hw'

end OMA.R_Erdos101_erdos_101_R2_H1_R6_H2_R1_H1_R2
