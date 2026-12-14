import OMAStatements.S_mo_409036
import Mathlib

-- Problem: Compact expression for triples of subsets with total sum zero
-- Upstream: formal-conjectures statements/mo-409036.lean:0 (declaration OMA.S_mo_409036.main)
-- Credit: @shenxicao (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
Finite case: expanding `∏ₓ (1 + t·X^x)` with `Finset.prod_one_add` shows that the coefficient of
`t^k` is `∑_{|S| = k} X^{ΣS}`. Cubing gives `∑_{A,B,C} X^{ΣA + ΣB + ΣC}` over triples of `k`-sets,
and the coefficient at `0` counts the triples whose total is zero.

Infinite case: for `k = 0` the only triple is `(∅, ∅, ∅)`. For `k ≥ 1` the triples inject into
`(Finset G)³`, which has cardinality `#G`. Conversely fix a `(k-1)`-set `E` with sum `e`, pick
`d` so that `w = -3e - d ∉ E`, and send each `g` outside a finite set to
`(insert g E, insert (d - g) E, insert w E)`; this is injective and has total zero.
-/

open scoped BigOperators

namespace OMA.T409
open OMA.S_mo_409036

lemma prod_mono {G : Type} [AddCommGroup G] (t : Finset G) :
    ∏ i ∈ t, Polynomial.monomial 1 (AddMonoidAlgebra.single i (1 : ℕ)) =
      Polynomial.monomial t.card (AddMonoidAlgebra.single (∑ i ∈ t, i) 1) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, Finset.sum_empty, ← AddMonoidAlgebra.one_def,
      Polynomial.monomial_zero_left, map_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Polynomial.monomial_mul_monomial,
      AddMonoidAlgebra.single_mul_single, Finset.card_insert_of_notMem ha, Finset.sum_insert ha,
      add_comm 1 s.card, mul_one]

lemma gen_coeff {G : Type} [AddCommGroup G] [Fintype G] (k : ℕ) :
    (generating (G := G)).coeff k =
      ∑ t ∈ Finset.powersetCard k (Finset.univ : Finset G),
        AddMonoidAlgebra.single (∑ x ∈ t, x) (1 : ℕ) := by
  classical
  unfold generating
  have h := Finset.prod_one_add (R := Polynomial (AddMonoidAlgebra ℕ G))
    (f := fun x : G => Polynomial.monomial 1 (AddMonoidAlgebra.single x (1 : ℕ))) Finset.univ
  rw [h]
  simp_rw [prod_mono]
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [← Finset.sum_filter, Finset.powersetCard_eq_filter]

lemma part1 (G : Type) [AddCommGroup G] [Fintype G] (k : ℕ) :
    Nat.card (Triples G k) = (((generating (G := G)).coeff k) ^ 3).coeff 0 := by
  classical
  rw [gen_coeff]
  set T : Finset (Finset G) := Finset.powersetCard k (Finset.univ : Finset G) with hT
  have hcube : (∑ t ∈ T, AddMonoidAlgebra.single (∑ x ∈ t, x) (1 : ℕ)) ^ 3 =
      ∑ p ∈ T ×ˢ T ×ˢ T, AddMonoidAlgebra.single (total p) 1 := by
    simp only [pow_three, Finset.sum_mul, Finset.mul_sum, Finset.sum_product,
      AddMonoidAlgebra.single_mul_single, mul_one, total, add_assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    congr 1
    abel
  rw [hcube, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  rw [← Finset.card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext p
  simp [hT, Finset.mem_powersetCard, and_assoc]

lemma part2 (G : Type) [AddCommGroup G] [Infinite G] (k : ℕ) :
    Cardinal.mk (Triples G k) = if k = 0 then 1 else Cardinal.mk G := by
  classical
  split_ifs with hk
  · subst hk
    rw [Cardinal.eq_one_iff_unique]
    refine ⟨⟨fun p q => Subtype.ext ?_⟩, ⟨⟨(∅, ∅, ∅), by simp [total]⟩⟩⟩
    obtain ⟨p, hp1, hp2, hp3, -⟩ := p
    obtain ⟨q, hq1, hq2, hq3, -⟩ := q
    rw [Finset.card_eq_zero] at hp1 hp2 hp3 hq1 hq2 hq3
    exact Prod.ext (hp1.trans hq1.symm) (Prod.ext (hp2.trans hq2.symm) (hp3.trans hq3.symm))
  · apply le_antisymm
    · calc Cardinal.mk (Triples G k) ≤ Cardinal.mk (Finset G × Finset G × Finset G) :=
            Cardinal.mk_subtype_le _
        _ = Cardinal.mk G := by
            simp only [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mk_finset_of_infinite]
            rw [Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G),
              Cardinal.mul_eq_self (Cardinal.aleph0_le_mk G)]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      obtain ⟨E, hE⟩ := Infinite.exists_subset_card_eq G m
      set e := ∑ x ∈ E, x with he
      obtain ⟨d, hd⟩ := Infinite.exists_notMem_finset (E.image (fun x => -(e + e + e) - x))
      set w := -(e + e + e) - d with hw
      have hwE : w ∉ E := by
        intro h
        apply hd
        rw [Finset.mem_image]
        exact ⟨w, h, by rw [hw]; abel⟩
      set S : Finset G := E ∪ E.image (fun x => d - x) with hS
      have key : ∀ g : G, g ∉ S → g ∉ E ∧ d - g ∉ E := by
        intro g hg
        refine ⟨fun h => hg (Finset.mem_union_left _ h), fun h => hg ?_⟩
        apply Finset.mem_union_right
        rw [Finset.mem_image]
        exact ⟨d - g, h, by abel⟩
      let f : ((↑S : Set G)ᶜ : Set G) → Triples G (m + 1) := fun g =>
        ⟨(insert g.1 E, insert (d - g.1) E, insert w E), by
          have h1 := key g.1 g.2
          refine ⟨by rw [Finset.card_insert_of_notMem h1.1, hE],
            by rw [Finset.card_insert_of_notMem h1.2, hE],
            by rw [Finset.card_insert_of_notMem hwE, hE], ?_⟩
          simp only [total]
          rw [Finset.sum_insert h1.1, Finset.sum_insert h1.2, Finset.sum_insert hwE, ← he, hw]
          abel⟩
      have hf : Function.Injective f := by
        intro g g' hgg
        have h1 := key g.1 g.2
        have h1' := key g'.1 g'.2
        have := congrArg (fun p : Triples G (m + 1) => p.1.1) hgg
        simp only [f] at this
        have hmem : g.1 ∈ insert g'.1 E := this ▸ Finset.mem_insert_self _ _
        rw [Finset.mem_insert] at hmem
        rcases hmem with h | h
        · exact Subtype.ext h
        · exact absurd h h1.1
      calc Cardinal.mk G = Cardinal.mk ((↑S : Set G)ᶜ : Set G) :=
            (Cardinal.mk_compl_finset_of_infinite S).symm
        _ ≤ Cardinal.mk (Triples G (m + 1)) := Cardinal.mk_le_of_injective hf

end OMA.T409

theorem OMA.solution : type_of% @OMA.S_mo_409036.main :=
  ⟨OMA.T409.part1, OMA.T409.part2⟩
