import OMAReductions.R_mo_58128_R1
import Mathlib

-- Credit: @longvvy

/-!
Count ordered walks x-u-w, stored as (u,x,w). Discard the walks contained
in a four-clique. Every remaining walk is counted at least twice by pairs
(Q,x) where Q is a four-clique through the edge uw. Each pair counts at
most six walks. This gives a bound on the sum of squared degrees.
-/

open Finset SimpleGraph

namespace DoubleCoverWalks

variable {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

private lemma local_bound (Q : Finset (Fin n)) (hQ : G.IsNClique 4 Q) (x : Fin n)
    (T : Finset (Fin n × Fin n × Fin n))
    (ht : ∀ u y w, (u,y,w) ∈ T → y = x ∧ u ∈ Q ∧ w ∈ Q ∧
      G.Adj x u ∧ G.Adj u w ∧
      ¬ ∃ K ∈ G.cliqueFinset 4, u ∈ K ∧ x ∈ K ∧ w ∈ K) :
    T.card ≤ 6 := by
  classical
  let S := Q.filter (G.Adj x)
  have sub : S ⊆ Q := filter_subset _ _
  by_cases small : S.card ≤ 2
  · let row := fun u => ({u} : Finset (Fin n)) ×ˢ (({x} : Finset (Fin n)) ×ˢ Q.erase u)
    have incl : T ⊆ S.biUnion row := by
      rintro ⟨u,y,w⟩ hp
      obtain ⟨rfl,hu,hw,hxu,huw,_⟩ := ht u y w hp
      exact mem_biUnion.mpr ⟨u,mem_filter.mpr ⟨hu,hxu⟩,by simp [row,hw,huw.ne']⟩
    have bound := (card_le_card incl).trans (card_biUnion_le_card_mul S row 3 (by
      intro u hu
      simp only [row,card_product,card_singleton,card_erase_of_mem (sub hu),hQ.card_eq]
      decide))
    omega
  · have incl : T ⊆ S ×ˢ (({x} : Finset (Fin n)) ×ˢ (Q \ S)) := by
      rintro ⟨u,y,w⟩ hp
      obtain ⟨hy,hu,hw,hxu,huw,miss⟩ := ht u y w hp
      refine mem_product.mpr ⟨mem_filter.mpr ⟨hu,hxu⟩,
        mem_product.mpr ⟨mem_singleton.mpr hy,mem_sdiff.mpr ⟨hw,?_⟩⟩⟩
      intro hws
      have outside : ¬ S ⊆ {u,w} := fun h => small ((card_le_card h).trans card_le_two)
      obtain ⟨z,hz,hz'⟩ := not_subset.mp outside
      simp only [mem_insert,mem_singleton,not_or] at hz'
      have tri : G.IsNClique 3 {u,w,z} :=
        is3Clique_triple_iff.mpr ⟨huw,hQ.isClique hu (sub hz) (Ne.symm hz'.1),
          hQ.isClique hw (sub hz) (Ne.symm hz'.2)⟩
      have four : G.IsNClique 4 {x,u,w,z} := by
        apply tri.insert
        simp [hxu,(mem_filter.mp hws).2,(mem_filter.mp hz).2]
      exact miss ⟨_,mem_cliqueFinset_iff.mpr four,by simp⟩
    have b := card_le_card incl
    rw [card_product,card_product,card_singleton,one_mul,card_sdiff_of_subset sub,
      hQ.card_eq] at b
    have h := card_le_card sub
    rw [hQ.card_eq] at h
    have casesS : S.card = 3 ∨ S.card = 4 := by omega
    rcases casesS with e | e <;> rw [e] at b <;> omega

private lemma degree_bound
    (twice : ∀ e ∈ G.edgeFinset,
      2 ≤ ((G.cliqueFinset 4).filter (fun Q => e ∈ Q.sym2)).card) :
    (∑ u, G.degree u ^ 2) ≤ (3*n+64) * (G.cliqueFinset 4).card := by
  classical
  let walks := fun u => ({u} : Finset (Fin n)) ×ˢ (G.neighborFinset u ×ˢ G.neighborFinset u)
  let W := univ.biUnion walks
  let C := G.cliqueFinset 4
  let B := C.biUnion fun Q => Q ×ˢ (Q ×ˢ Q)
  let T := W \ B
  have countW : W.card = ∑ u, G.degree u ^ 2 := by
    have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint walks := by
      intro u _ v _ hne
      apply Finset.disjoint_left.mpr
      rintro ⟨a,b,c⟩ h₁ h₂
      exact hne ((mem_singleton.mp (mem_product.mp h₁).1).symm.trans
        (mem_singleton.mp (mem_product.mp h₂).1))
    unfold W
    rw [card_biUnion dis]
    simp [walks, sq]
  have countB : B.card ≤ C.card * 64 := by
    apply card_biUnion_le_card_mul
    intro Q hQ
    simp [card_product,(mem_cliqueFinset_iff.mp hQ).card_eq]
  have adj (u x w : Fin n) (h : (u,x,w) ∈ T) : G.Adj u x ∧ G.Adj u w := by
    obtain ⟨v,_,hv⟩ := mem_biUnion.mp (mem_sdiff.mp h).1
    simp only [walks,mem_product,mem_singleton,mem_neighborFinset] at hv
    exact hv.1.symm ▸ hv.2
  let R := fun (p : Fin n × Fin n × Fin n) (b : Finset (Fin n) × Fin n) =>
    p.2.1 = b.2 ∧ s(p.1,p.2.2) ∈ b.1.sym2
  have countT : T.card * 2 ≤ (C ×ˢ (univ : Finset (Fin n))).card * 6 := by
    apply card_mul_le_card_mul R
    · rintro ⟨u,x,w⟩ hp
      apply (twice s(u,w) (by simpa using (adj u x w hp).2)).trans
      apply card_le_card_of_injOn (fun Q => (Q,x))
      · intro Q hQ
        obtain ⟨hc,he⟩ := mem_filter.mp hQ
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hc,mem_univ _⟩,rfl,he⟩
      · intro P _ Q _ he
        exact congrArg Prod.fst he
    · rintro ⟨Q,x⟩ hb
      apply local_bound Q (mem_cliqueFinset_iff.mp (mem_product.mp hb).1) x
      intro u y w h
      obtain ⟨hp,hy,he⟩ := mem_filter.mp h
      change y = x at hy
      subst y
      obtain ⟨hu,hw⟩ := mk_mem_sym2_iff.mp he
      obtain ⟨hux,huw⟩ := adj u x w hp
      refine ⟨rfl,hu,hw,hux.symm,huw,?_⟩
      rintro ⟨K,hK,uK,xK,wK⟩
      exact (mem_sdiff.mp hp).2 (mem_biUnion.mpr ⟨K,hK,
        mem_product.mpr ⟨uK,mem_product.mpr ⟨xK,wK⟩⟩⟩)
  rw [card_product,card_univ,Fintype.card_fin] at countT
  have split : W.card ≤ T.card + B.card := by
    exact (card_le_card (show W ⊆ T ∪ B by
      intro p hp
      by_cases h : p ∈ B
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hp,h⟩))).trans (card_union_le _ _)
  rw [← countW]
  change W.card ≤ (3*n+64) * C.card
  nlinarith only [split, countT, countB]

end DoubleCoverWalks

theorem OMA.solution : OMA.R_mo_58128_R1.H1 := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_ge (4 / ε)
  refine ⟨N+1,?_⟩
  intro n hn G dec twice _ _ _ _
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have big : 4 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp
    (hN.trans (by exact_mod_cast (show N ≤ n by omega)))
  have cs := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun v : Fin n => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges, card_univ, Fintype.card_fin] at cs
  have key : (2 * (G.edgeFinset.card : ℝ))^2 ≤
      (n : ℝ) * ((3*n+64) * (G.cliqueFinset 4).card) := by
    exact_mod_cast cs.trans (Nat.mul_le_mul_left n (DoubleCoverWalks.degree_bound twice))
  let A := (n : ℝ) * (3*n + 64)
  have hA : 0 < A := by unfold A; positivity
  calc
    _ ≤ A / 16 := by
      apply le_of_mul_le_mul_left _ hA
      have sqr := sq_nonneg (8 * (G.edgeFinset.card : ℝ) - A)
      unfold A at sqr ⊢
      nlinarith only [key, sqr]
    _ ≤ _ := by
      unfold A
      nlinarith only [mul_le_mul_of_nonneg_right big hn0.le]
