import OMAReductions.R_Erdos101_erdos_101_R3_H2_R8_H2_R2

namespace OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2_H2_R1

open EuclideanGeometry Finset
open scoped Classical

/-- Quantitative triangle removal for a packing of edge-disjoint tripartite
triangles. Each part has at most n squared vertices. The three edge owners
uniquely encode each triangle in the union of the packing. -/
def H1 : Prop :=
  ∀ r : ℕ, 0 < r → ∃ q : ℕ, 0 < q ∧ ∀ C : ℕ, ∃ D : ℕ,
    ∀ (α : Type) [Fintype α] (v : α → Fin 4 → ℝ²) (n : ℕ),
    (∀ i, (univ.image (fun x => v x i)).card ≤ n ^ 2) →
    (∀ x y i j, i ≠ j → v x i = v y i → v x j = v y j → x = y) →
    q * (univ.filter (fun t : α × α × α =>
      v t.1 0 = v t.2.2 0 ∧ v t.1 1 = v t.2.1 1 ∧ v t.2.1 2 = v t.2.2 2)).card
      ≤ n ^ 6 + C → r * Fintype.card α ≤ n ^ 4 + D

/-- Sub-sextic count of closed triangles of transversals. Their three
corners have respective roles zero, one and two on the incident lines. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∃ C : ℕ, ∀ (S A : Finset ℝ²), NonCollinearFor 5 (S : Set ℝ²) →
    A ⊆ S → ∀ (W : ℝ² → Fin 4 → ℝ²) (c : ℝ² → Fin 16)
    (F : Finset (AffineSubspace ℝ ℝ²)) (p : F → Fin 4 → ℝ²),
    (∀ L, (∀ a ∈ A, a ∉ L.val) ∧ Function.Injective (p L) ∧
      line[ℝ, p L 0, p L 1] = L.val ∧ (∀ i, p L i ∈ S \ A ∧ p L i ∈ L.val) ∧
      (∀ i j, W (p L i) j ∈ A ∧ c (W (p L i) j) = ⟨4 * i.1 + j.1, by omega⟩) ∧
      (∀ i k, i ≠ k → ∀ a b j, W (p L i) a ≠ W (p L i) b →
        W (p L k) j ∉ line[ℝ, W (p L i) a, W (p L i) b]) ∧
      ∀ i, S.filter (fun x => x ∈ line[ℝ, W (p L i) 0, W (p L i) 1]) =
          {p L i, W (p L i) 0, W (p L i) 1} ∧
        S.filter (fun x => x ∈ line[ℝ, W (p L i) 2, W (p L i) 3]) =
          {p L i, W (p L i) 2, W (p L i) 3}) →
    q * (univ.filter (fun t : F × F × F =>
      p t.1 0 = p t.2.2 0 ∧ p t.1 1 = p t.2.1 1 ∧ p t.2.1 2 = p t.2.2 2)).card
      ≤ A.card ^ 6 + C

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2.H2 := by
  classical
  intro packing triangles r hr
  obtain ⟨q, hq, pack⟩ := packing r hr
  obtain ⟨C, count⟩ := triangles q hq
  obtain ⟨D, bound⟩ := pack C
  refine ⟨D, ?_⟩
  intro S A cap sub W c F hF
  choose p inj span pts colors sep clean using
    fun L : F => (hF L L.property).2
  have small (i : Fin 4) : (univ.image (fun L : F => p L i)).card ≤ A.card ^ 2 := by
    let code (x : ℝ²) := (W x 0, W x 1)
    calc
      _ ≤ (A ×ˢ A).card := by
        apply card_le_card_of_injOn code
        · intro x hx
          obtain ⟨L, _, rfl⟩ := mem_image.mp hx
          exact mem_product.mpr ⟨(colors L i 0).1, (colors L i 1).1⟩
        · intro x hx y hy eqc
          obtain ⟨L, _, rfl⟩ := mem_image.mp hx
          obtain ⟨M, _, rfl⟩ := mem_image.mp hy
          have e0 := congrArg Prod.fst eqc
          have e1 := congrArg Prod.snd eqc
          change W (p L i) 0 = W (p M i) 0 at e0
          change W (p L i) 1 = W (p M i) 1 at e1
          have hm : p L i ∈ S.filter (fun x => x ∈ line[ℝ, W (p L i) 0, W (p L i) 1]) := by
            rw [(clean L i).1]
            simp
          rw [e0, e1, (clean M i).1] at hm
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with h | h | h
          · exact h
          · exact False.elim ((mem_sdiff.mp (pts L i).1).2 (h ▸ (colors M i 0).1))
          · exact False.elim ((mem_sdiff.mp (pts L i).1).2 (h ▸ (colors M i 1).1))
      _ = _ := by simp [pow_two]
  have pairwise (L M : F) (i j : Fin 4) (hij : i ≠ j)
      (ei : p L i = p M i) (ej : p L j = p M j) : L = M := by
    have through (N : F) : line[ℝ, p N i, p N j] = N.val := by
      have a := (pts N i).2
      have b := (pts N j).2
      rw [← span N] at a b ⊢
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne a b ((inj N).ne hij)
    apply Subtype.ext
    rw [← through L, ← through M, ei, ej]
  have result := bound F p A.card small pairwise (count S A cap sub W c F p
    (fun L => ⟨(hF L L.property).1, inj L, span L, pts L, colors L, sep L, clean L⟩))
  simpa using result

end OMA.R_Erdos101_erdos_101_R3_H2_R8_H2_R2_H2_R1
