import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 151 (K₄-free): one-for-two weighted release bound on maximum Free sets

For any `K₄`-free graph `G` on `n` vertices and any maximum-cardinality `Free` set `F`
(containing neither a triangle nor a lone edge of `G`), this reduction proves the universal
weighted release inequality:
```
4 * n + 2 * e(F) ≤ 6 * |F| + ∑ a ∈ F, (deg(a) + loneDeg(a))
```
(written with `2 * e(F) = ∑ a ∈ F, |N(a) ∩ F|`).

Proof summary:
- Call `a ∈ F` a **key** for `x ∉ F` if `(F \ {a}) ∪ {x}` is `Free`. Every key `a` of `x` must
  be adjacent to `x`, and any two outsiders `x ≠ y` keyed by the same `a ∈ F` must be adjacent
  (otherwise `(F \ {a}) ∪ {x, y}` would be a strictly larger `Free` set). By `K₄`-freeness,
  each fibre `K(a)` has size at most 2, and if `a` has a lone key edge `ax`, then `K(a) = {x}`.
  Hence `∑_{x ∈ K(a)} (if Lone G a x then 2 else 1) ≤ 2` for every `a ∈ F`.
- Every outsider `x ∉ F` with weighted `F`-incidence `2p + q < 4` (`p` lone neighbors and `q`
  non-lone neighbors in `F`) is forced to have keys covering the exact deficit `4 - (2p + q)`:
  - `p = 0, q ≤ 1` contradicts maximality of `F`;
  - `p = 0, q = 2` forces the two neighbors in `F` to be adjacent, so both are keys (`2 + 1 + 1 = 4`);
  - `p = 0, q = 3` forces the triangle-free nonempty induced subgraph on the three neighbors to be a
    star, whose center is a key (`3 + 1 = 4`);
  - `p = 1, q ≤ 1` forces the unique lone neighbor in `F` to be a lone key (`2 + q + 2 ≥ 4`).
- Summing over `x ∉ F` and double-counting yields `4(n - |F|) ≤ ∑_{a ∈ F} (deg(a) + loneDeg(a)) - 2e(F) + 2|F|`.

Consequently, any graph in `R2.H2.R2.H2.R1.H2.R1.H2` failing either the global maximum-`Free`-set
bound (in particular, any graph with `D² + 6D + min(D · Δ_lone, |E_lone|) < 4n`, halving the
leading lone-free threshold from `D²/2` to `D²/4` and discharging all lone-edge-free graphs at
`H(n) ∈ {13, 14, 15, 16}`) or the local bound at any degree-`D` neighborhood `N(v)` is discharged
outright. The surviving residual cases are split at `Erdos151.H n = 13` (`H1`) and
`14 ≤ Erdos151.H n` (`H2`), both receiving the newly proved global and local release bounds.

Helpers `Free`, `Lone`, `clique_small`, `free_neighbors`, `sum_filter_counts`, and
`free_compl_transversal` follow the structure of `Erdos151LoneCount` (sibling `R1.H1` by `@wispiANt`).
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-- Threshold `H(n) = 13` (`D = 12`) with the proved global and local weighted release bounds. -/
def H1 : Prop :=
  ∀ (n : ℕ), Erdos151.H n = 13 → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < 13) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    (let lone := fun (x y : Fin n) => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z;
      (∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        2 * n + 13 * I.card + (12 - G.indepNum) +
            (∑ x : Fin n, ((I.filter (lone x)).card - 2)) ≤
          192 + ∑ x ∈ I, (univ.filter (lone x)).card) ∧
      (∃ F : Finset (Fin n),
        (∀ a ∈ F, ∀ b ∈ F, ¬ lone a b) ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
        F.card ≤ 12 ∧
        4 * n + ∑ a ∈ F, (F.filter (G.Adj a)).card ≤
          6 * F.card + ∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (lone a)).card)) ∧
      (∀ v : Fin n, (univ.filter (G.Adj v)).card = 12 →
        4 * n + ∑ a ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj a)).card ≤
          72 + ∑ a ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj a)).card + (univ.filter (lone a)).card))) →
    cliqueTransversalNumber G ≤ n - 13

/-- Thresholds `14 ≤ H(n)` with the proved global and local weighted release bounds. -/
def H2 : Prop :=
  ∀ (n : ℕ), 14 ≤ Erdos151.H n → ∀ G : SimpleGraph (Fin n), G.CliqueFree 4 →
    (∀ v, (univ.filter (G.Adj v)).card < Erdos151.H n) →
    (∃ x y, G.Adj x y ∧ 3 ≤ (univ.filter fun z => G.Adj x z ∧ G.Adj y z).card) →
    let D := Erdos151.H n - 1;
    (let lone := fun (x y : Fin n) => G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z;
      (∀ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) →
        2 * n + (D + 1) * I.card + (D - G.indepNum) +
            (∑ x : Fin n, ((I.filter (lone x)).card - 2)) ≤
          (D + 4) * D + ∑ x ∈ I, (univ.filter (lone x)).card) ∧
      (∃ F : Finset (Fin n),
        (∀ a ∈ F, ∀ b ∈ F, ¬ lone a b) ∧
        (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
        F.card ≤ D ∧
        4 * n + ∑ a ∈ F, (F.filter (G.Adj a)).card ≤
          6 * F.card + ∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (lone a)).card)) ∧
      (∀ v : Fin n, (univ.filter (G.Adj v)).card = D →
        4 * n + ∑ a ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj a)).card ≤
          6 * D + ∑ a ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj a)).card + (univ.filter (lone a)).card))) →
    cliqueTransversalNumber G ≤ n - Erdos151.H n

section ReleaseBound

private def Lone {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

private theorem lone_symm {V : Type} {G : SimpleGraph V} {x y : V} (h : Lone G x y) :
    Lone G y x :=
  ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩

private def Free {V : Type} (G : SimpleGraph V) (F : Finset V) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, ¬ Lone G a b) ∧
  (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))

private theorem free_empty {V : Type} (G : SimpleGraph V) : Free G ∅ :=
  ⟨fun _ h => (notMem_empty _ h).elim, fun _ h => (notMem_empty _ h).elim⟩

private theorem free_subset {V : Type} {G : SimpleGraph V} {A B : Finset V}
    (h : A ⊆ B) (hf : Free G B) : Free G A :=
  ⟨fun a ha b hb => hf.1 a (h ha) b (h hb),
   fun a ha b hb c hc => hf.2 a (h ha) b (h hb) c (h hc)⟩

private theorem free_insert {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hS : Free G S)
    (hl : ∀ a ∈ S, ¬ Lone G x a)
    (ht : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    Free G (insert x S) := by
  constructor
  · intro a ha b hb h
    rcases mem_insert.mp ha with rfl | haS <;> rcases mem_insert.mp hb with rfl | hbS
    · exact h.1.ne rfl
    · exact hl b hbS h
    · exact hl a haS (lone_symm h)
    · exact hS.1 a haS b hbS h
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haS <;>
      rcases mem_insert.mp hb with rfl | hbS <;>
      rcases mem_insert.mp hc with rfl | hcS
    · exact hab.ne rfl
    · exact hab.ne rfl
    · exact hac.ne rfl
    · exact ht b hbS c hcS hab hac hbc
    · exact hbc.ne rfl
    · exact ht a haS c hcS hab.symm hbc hac
    · exact ht a haS b hbS hac.symm hbc.symm hab
    · exact hS.2 a haS b hbS c hcS ⟨hab, hac, hbc⟩

private theorem clique_small {V : Type} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {A : Finset V} (hA : G.IsClique (A : Set V)) : A.card ≤ 3 := by
  by_contra h
  obtain ⟨B, hBA, hB⟩ := Finset.exists_subset_card_eq (show 4 ≤ A.card by omega)
  exact hG B (G.isNClique_iff.mpr ⟨IsClique.subset hBA hA, hB⟩)

private theorem clique_insert_of_adj {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} {x : V} (hA : G.IsClique (A : Set V)) (hx : ∀ y ∈ A, G.Adj x y) :
    G.IsClique ((insert x A : Finset V) : Set V) := by
  intro a ha b hb hab
  simp only [Finset.mem_coe, mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact (hab (ha.trans hb.symm)).elim
  · rw [ha]; exact hx b hb
  · rw [hb]; exact (hx a ha).symm
  · exact hA ha hb hab

private theorem free_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (v : V) : Free G (univ.filter (G.Adj v)) := by
  constructor
  · intro a ha b hb hab
    exact hab.2 ⟨v, (mem_filter.mp ha).2.symm, (mem_filter.mp hb).2.symm⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hT : G.IsClique (({a, b, c} : Finset V) : Set V) := by
      apply clique_insert_of_adj (clique_insert_of_adj (by simp) ?_) ?_
      · intro y hy
        obtain rfl := mem_singleton.mp hy
        exact hbc
      · intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact hab
        · obtain rfl := mem_singleton.mp hy
          exact hac
    have hQ := clique_insert_of_adj hT (x := v) (by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp ha).2
      rcases mem_insert.mp hy with rfl | hy
      · exact (mem_filter.mp hb).2
      obtain rfl := mem_singleton.mp hy
      exact (mem_filter.mp hc).2)
    have hc4 := clique_small hG hQ
    have hne₁ := (mem_filter.mp ha).2.ne
    have hne₂ := (mem_filter.mp hb).2.ne
    have hne₃ := (mem_filter.mp hc).2.ne
    simp [hne₁, hne₂, hne₃, hab.ne, hac.ne, hbc.ne] at hc4

private theorem sum_filter_counts {V : Type} (R : V → V → Prop)
    (hR : ∀ a b, R a b ↔ R b a) (A B : Finset V) :
    (∑ x ∈ A, (B.filter (R x)).card) = ∑ y ∈ B, (A.filter (R y)).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hR x y]

private theorem free_compl_transversal {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : Free G U) : G.IsCliqueTransversal Uᶜ := by
  intro s hs
  by_contra hmiss
  have hsU : s ⊆ U := by
    intro x hx
    by_contra hxU
    exact hmiss ⟨x, hx, Finset.mem_compl.mpr hxU⟩
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (show 1 < s.card by
    have := hs.2
    omega)
  have hadj : G.Adj a b := hs.1.1 ha hb hab
  have heq : s = {a, b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra he
      have hza : z ≠ a := fun h => he (Finset.mem_insert.mpr (Or.inl h))
      have hzb : z ≠ b := fun h => he (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
      exact hU.2 a (hsU ha) b (hsU hb) z (hsU hz)
        ⟨hadj, hs.1.1 ha hz hza.symm, hs.1.1 hb hz hzb.symm⟩
    · intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact ha
      · obtain rfl := Finset.mem_singleton.mp hz
        exact hb
  have hl : Lone G a b := by
    refine ⟨hadj, ?_⟩
    rintro ⟨z, haz, hbz⟩
    have hzi : z ∉ s := by simp [heq, haz.ne', hbz.ne']
    have hins : G.IsClique ((insert z s : Finset (Fin n)) : Set (Fin n)) :=
      clique_insert_of_adj hs.1.1 (by
        intro t ht
        rw [heq] at ht
        rcases Finset.mem_insert.mp ht with rfl | ht
        · exact haz.symm
        · obtain rfl := Finset.mem_singleton.mp ht
          exact hbz.symm)
    have h := hs.1.2 hins (Finset.subset_insert _ _)
    exact hzi (h (Finset.mem_insert_self _ _))
  exact hU.1 a (hsU ha) b (hsU hb) hl

private theorem key_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset V} (hF : Free G F)
    (hmax : ∀ F', Free G F' → F'.card ≤ F.card)
    {a x : V} (hx : x ∉ F)
    (hkey : Free G (insert x (F.erase a))) : G.Adj a x := by
  by_contra hnadj
  have hins : Free G (insert x F) := by
    apply free_insert hF
    · intro b hb hlb
      have hba : b ≠ a := fun h => hnadj (h ▸ hlb.1.symm)
      exact hkey.1 x (mem_insert_self _ _) b
        (mem_insert_of_mem (mem_erase.mpr ⟨hba, hb⟩)) hlb
    · intro b hb c hc hxb hxc hbc
      have hba : b ≠ a := fun h => hnadj (h ▸ hxb.symm)
      have hca : c ≠ a := fun h => hnadj (h ▸ hxc.symm)
      exact hkey.2 x (mem_insert_self _ _) b
        (mem_insert_of_mem (mem_erase.mpr ⟨hba, hb⟩)) c
        (mem_insert_of_mem (mem_erase.mpr ⟨hca, hc⟩)) ⟨hxb, hxc, hbc⟩
  have hle := hmax (insert x F) hins
  rw [card_insert_of_notMem hx] at hle
  omega

private theorem key_pair_adj {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset V}
    (hmax : ∀ F', Free G F' → F'.card ≤ F.card)
    {a x y : V} (ha : a ∈ F) (hx : x ∉ F) (hy : y ∉ F) (hxy : x ≠ y)
    (hkx : Free G (insert x (F.erase a))) (hky : Free G (insert y (F.erase a))) :
    G.Adj x y := by
  by_contra hnadj
  let S := F.erase a
  have hfree : Free G (insert x (insert y S)) := by
    apply free_insert hky
    · intro b hb hlb
      rcases mem_insert.mp hb with rfl | hbS
      · exact hnadj hlb.1
      · exact hkx.1 x (mem_insert_self _ _) b (mem_insert_of_mem hbS) hlb
    · intro b hb c hc hxb hxc hbc
      rcases mem_insert.mp hb with rfl | hbS
      · exact hnadj hxb
      rcases mem_insert.mp hc with rfl | hcS
      · exact hnadj hxc
      exact hkx.2 x (mem_insert_self _ _) b (mem_insert_of_mem hbS)
        c (mem_insert_of_mem hcS) ⟨hxb, hxc, hbc⟩
  have hle := hmax (insert x (insert y S)) hfree
  have hxS : x ∉ S := fun h => hx (mem_of_mem_erase h)
  have hyS : y ∉ S := fun h => hy (mem_of_mem_erase h)
  have hxyS : x ∉ insert y S := by simp [hxy, hxS]
  rw [card_insert_of_notMem hxyS, card_insert_of_notMem hyS, card_erase_of_mem ha] at hle
  have hpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private theorem fibre_weight_le_two {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.CliqueFree 4) {F : Finset V} (hF : Free G F)
    (hmax : ∀ F', Free G F' → F'.card ≤ F.card)
    {a : V} (ha : a ∈ F) :
    (∑ x ∈ Fᶜ, if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0) ≤ 2 := by
  let K := Fᶜ.filter (fun x => Free G (insert x (F.erase a)))
  have hK_clique : G.IsClique (K : Set V) := by
    intro x hx y hy hxy
    obtain ⟨hxF, hkx⟩ := mem_filter.mp hx
    obtain ⟨hyF, hky⟩ := mem_filter.mp hy
    exact key_pair_adj hmax ha (mem_compl.mp hxF) (mem_compl.mp hyF) hxy hkx hky
  have hK_adj : ∀ x ∈ K, G.Adj a x := by
    intro x hx
    obtain ⟨hxF, hkx⟩ := mem_filter.mp hx
    exact key_adj hF hmax (mem_compl.mp hxF) hkx
  have haK : a ∉ K := fun h => (mem_compl.mp (mem_filter.mp h).1) ha
  have hcard : K.card ≤ 2 := by
    have hcl := clique_small hG (clique_insert_of_adj hK_clique hK_adj)
    rw [card_insert_of_notMem haK] at hcl
    omega
  rw [← Finset.sum_filter]
  change (∑ x ∈ K, if Lone G a x then (2 : ℕ) else 1) ≤ 2
  by_cases h1 : K.card ≤ 1
  · calc
      (∑ x ∈ K, if Lone G a x then (2 : ℕ) else 1)
          ≤ ∑ _x ∈ K, (2 : ℕ) := Finset.sum_le_sum fun x _ => by split_ifs <;> omega
      _ = K.card * 2 := by simp
      _ ≤ 2 := by omega
  · have h2 : K.card = 2 := by omega
    obtain ⟨x, y, hxy, hKeq⟩ := Finset.card_eq_two.mp h2
    have hxK : x ∈ K := by rw [hKeq]; simp
    have hyK : y ∈ K := by rw [hKeq]; simp
    have hax : G.Adj a x := hK_adj x hxK
    have hay : G.Adj a y := hK_adj y hyK
    have hxyA : G.Adj x y := hK_clique hxK hyK hxy
    have hnlx : ¬ Lone G a x := fun hl => hl.2 ⟨y, hay, hxyA⟩
    have hnly : ¬ Lone G a y := fun hl => hl.2 ⟨x, hax, hxyA.symm⟩
    rw [hKeq, Finset.sum_pair hxy]
    simp [hnlx, hnly]

private theorem outsider_deficit_covered {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {F : Finset V} (hF : Free G F)
    (hmax : ∀ F', Free G F' → F'.card ≤ F.card)
    {x : V} (hx : x ∉ F) :
    4 ≤ (F.filter (G.Adj x)).card + (F.filter (Lone G x)).card +
      ∑ a ∈ F, if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0 := by
  let P := F.filter (Lone G x)
  let N := F.filter (G.Adj x)
  have hPN : P ⊆ N := fun a ha =>
    mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
  have hPN_le : P.card ≤ N.card := card_le_card hPN
  by_cases hge : 4 ≤ N.card + P.card
  · change 4 ≤ N.card + P.card + _
    omega
  have hkey_of_del : ∀ a ∈ F,
      (∀ b ∈ F.erase a, ¬ Lone G x b) →
      (∀ b ∈ F.erase a, ∀ c ∈ F.erase a, G.Adj x b → G.Adj x c → ¬ G.Adj b c) →
      Free G (insert x (F.erase a)) := fun a _ hl ht =>
    free_insert (free_subset (erase_subset a F) hF) hl ht
  by_cases hP0 : P.card = 0
  · have hnoLone : ∀ b ∈ F, ¬ Lone G x b := by
      intro b hb hl
      have : b ∈ P := mem_filter.mpr ⟨hb, hl⟩
      rw [card_eq_zero.mp hP0] at this
      exact notMem_empty _ this
    have hNge2 : 2 ≤ N.card := by
      by_contra hlt
      have hins : Free G (insert x F) := by
        apply free_insert hF hnoLone
        intro b hb c hc hxb hxc hbc
        have hbN : b ∈ N := mem_filter.mpr ⟨hb, hxb⟩
        have hcN : c ∈ N := mem_filter.mpr ⟨hc, hxc⟩
        exact hbc.ne (Finset.card_le_one.mp (by omega : N.card ≤ 1) b hbN c hcN)
      have hle := hmax (insert x F) hins
      rw [card_insert_of_notMem hx] at hle
      omega
    have hN23 : N.card = 2 ∨ N.card = 3 := by omega
    rcases hN23 with hN2 | hN3
    · obtain ⟨a, b, hab, hNeq⟩ := Finset.card_eq_two.mp hN2
      have haN : a ∈ N := by rw [hNeq]; simp
      have hbN : b ∈ N := by rw [hNeq]; simp
      have haF : a ∈ F := (mem_filter.mp haN).1
      have hbF : b ∈ F := (mem_filter.mp hbN).1
      have hka : Free G (insert x (F.erase a)) := by
        apply hkey_of_del a haF (fun u hu => hnoLone u (mem_of_mem_erase hu))
        intro u hu v hv hxu hxv huv
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        have hvN : v ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hv, hxv⟩
        rw [hNeq] at huN hvN
        have hua : u ≠ a := (mem_erase.mp hu).1
        have hva : v ≠ a := (mem_erase.mp hv).1
        simp [hua, hva] at huN hvN
        exact huv.ne (huN.trans hvN.symm)
      have hkb : Free G (insert x (F.erase b)) := by
        apply hkey_of_del b hbF (fun u hu => hnoLone u (mem_of_mem_erase hu))
        intro u hu v hv hxu hxv huv
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        have hvN : v ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hv, hxv⟩
        rw [hNeq] at huN hvN
        have hub : u ≠ b := (mem_erase.mp hu).1
        have hvb : v ≠ b := (mem_erase.mp hv).1
        simp [hub, hvb] at huN hvN
        exact huv.ne (huN.trans hvN.symm)
      have hsub : ({a, b} : Finset V) ⊆ F := by
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact haF
        · obtain rfl := mem_singleton.mp hu
          exact hbF
      have hsum := Finset.sum_le_sum_of_subset (f := fun a =>
        if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0) hsub
      rw [Finset.sum_pair hab] at hsum
      have hga : 1 ≤ (if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0) := by
        rw [if_pos hka]; split_ifs <;> omega
      have hgb : 1 ≤ (if Free G (insert x (F.erase b)) then (if Lone G b x then 2 else 1) else 0) := by
        rw [if_pos hkb]; split_ifs <;> omega
      change 4 ≤ N.card + P.card + _
      omega
    · obtain ⟨a, b, c, hab, hac, hbc, hNeq⟩ := Finset.card_eq_three.mp hN3
      have haF : a ∈ F := (mem_filter.mp (by rw [hNeq]; simp : a ∈ N)).1
      have hbF : b ∈ F := (mem_filter.mp (by rw [hNeq]; simp : b ∈ N)).1
      have hcF : c ∈ F := (mem_filter.mp (by rw [hNeq]; simp : c ∈ N)).1
      have hnot_tri : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := hF.2 a haF b hbF c hcF
      have hstar : ∃ v ∈ F, ∀ u ∈ F.erase v, ∀ w ∈ F.erase v,
          G.Adj x u → G.Adj x w → ¬ G.Adj u w := by
        by_cases h1 : ¬ G.Adj b c
        · refine ⟨a, haF, fun u hu w hw hxu hxw huw => ?_⟩
          have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
          have hwN : w ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hw, hxw⟩
          rw [hNeq] at huN hwN
          have hua := (mem_erase.mp hu).1
          have hwa := (mem_erase.mp hw).1
          simp [hua, hwa] at huN hwN
          rcases huN with rfl | rfl <;> rcases hwN with rfl | rfl
          · exact huw.ne rfl
          · exact h1 huw
          · exact h1 huw.symm
          · exact huw.ne rfl
        · by_cases h2 : ¬ G.Adj a c
          · refine ⟨b, hbF, fun u hu w hw hxu hxw huw => ?_⟩
            have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
            have hwN : w ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hw, hxw⟩
            rw [hNeq] at huN hwN
            have hub := (mem_erase.mp hu).1
            have hwb := (mem_erase.mp hw).1
            simp [hub, hwb] at huN hwN
            rcases huN with rfl | rfl <;> rcases hwN with rfl | rfl
            · exact huw.ne rfl
            · exact h2 huw
            · exact h2 huw.symm
            · exact huw.ne rfl
          · have h3 : ¬ G.Adj a b := fun h => hnot_tri ⟨h, not_not.mp h2, not_not.mp h1⟩
            refine ⟨c, hcF, fun u hu w hw hxu hxw huw => ?_⟩
            have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
            have hwN : w ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hw, hxw⟩
            rw [hNeq] at huN hwN
            have huc := (mem_erase.mp hu).1
            have hwc := (mem_erase.mp hw).1
            simp [huc, hwc] at huN hwN
            rcases huN with rfl | rfl <;> rcases hwN with rfl | rfl
            · exact huw.ne rfl
            · exact h3 huw
            · exact h3 huw.symm
            · exact huw.ne rfl
      obtain ⟨v, hvF, hvt⟩ := hstar
      have hkv : Free G (insert x (F.erase v)) :=
        hkey_of_del v hvF (fun u hu => hnoLone u (mem_of_mem_erase hu)) hvt
      have hterm := Finset.single_le_sum (f := fun a =>
        if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0)
        (fun _ _ => Nat.zero_le _) hvF
      have hgv : 1 ≤ (if Free G (insert x (F.erase v)) then (if Lone G v x then 2 else 1) else 0) := by
        rw [if_pos hkv]; split_ifs <;> omega
      change 4 ≤ N.card + P.card + _
      omega
  · have hP1 : P.card = 1 := by omega
    have hNle2 : N.card ≤ 2 := by omega
    obtain ⟨a, hPeq⟩ := Finset.card_eq_one.mp hP1
    have haP : a ∈ P := by rw [hPeq]; simp
    have haF : a ∈ F := (mem_filter.mp haP).1
    have hlxa : Lone G x a := (mem_filter.mp haP).2
    have hka : Free G (insert x (F.erase a)) := by
      apply hkey_of_del a haF
      · intro u hu hlu
        have huP : u ∈ P := mem_filter.mpr ⟨mem_of_mem_erase hu, hlu⟩
        rw [hPeq] at huP
        exact (mem_erase.mp hu).1 (mem_singleton.mp huP)
      · intro u hu w hw hxu hxw huw
        have haN : a ∈ N := hPN haP
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        have hwN : w ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hw, hxw⟩
        have hsub : ({a, u, w} : Finset V) ⊆ N := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact haN
          rcases mem_insert.mp ht with rfl | ht
          · exact huN
          obtain rfl := mem_singleton.mp ht
          exact hwN
        have h3 := card_le_card hsub
        have hua := (mem_erase.mp hu).1
        have hwa := (mem_erase.mp hw).1
        rw [card_insert_of_notMem (by simp [hua.symm, hwa.symm]),
            card_insert_of_notMem (by simp [huw.ne]), card_singleton] at h3
        omega
    have hterm := Finset.single_le_sum (f := fun a =>
      if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0)
      (fun _ _ => Nat.zero_le _) haF
    have hga : (if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0) = 2 := by
      rw [if_pos hka, if_pos (lone_symm hlxa)]
    change 4 ≤ N.card + P.card + _
    omega

private theorem weighted_release_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {F : Finset (Fin n)} (hF : Free G F)
    (hmax : ∀ F', Free G F' → F'.card ≤ F.card) :
    4 * n + ∑ a ∈ F, (F.filter (G.Adj a)).card ≤
      6 * F.card + ∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card) := by
  have hsum_out :
      4 * Fᶜ.card ≤
        (∑ x ∈ Fᶜ, (F.filter (G.Adj x)).card) +
        (∑ x ∈ Fᶜ, (F.filter (Lone G x)).card) +
        ∑ x ∈ Fᶜ, ∑ a ∈ F,
          if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0 := by
    calc
      4 * Fᶜ.card = ∑ _x ∈ Fᶜ, (4 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ x ∈ Fᶜ, ((F.filter (G.Adj x)).card + (F.filter (Lone G x)).card +
            ∑ a ∈ F, if Free G (insert x (F.erase a)) then
              (if Lone G a x then 2 else 1) else 0) :=
          Finset.sum_le_sum fun x hx => outsider_deficit_covered hF hmax (mem_compl.mp hx)
      _ = _ := by simp [Finset.sum_add_distrib]
  have hkeys :
      (∑ x ∈ Fᶜ, ∑ a ∈ F,
          if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0) ≤
        2 * F.card := by
    rw [Finset.sum_comm]
    calc
      (∑ a ∈ F, ∑ x ∈ Fᶜ,
          if Free G (insert x (F.erase a)) then (if Lone G a x then 2 else 1) else 0)
          ≤ ∑ _a ∈ F, (2 : ℕ) := Finset.sum_le_sum fun a ha => fibre_weight_le_two hG hF hmax ha
      _ = 2 * F.card := by simp [Nat.mul_comm]
  have hadj_dc :
      (∑ x ∈ Fᶜ, (F.filter (G.Adj x)).card) + (∑ a ∈ F, (F.filter (G.Adj a)).card) =
        ∑ a ∈ F, (univ.filter (G.Adj a)).card := by
    rw [sum_filter_counts G.Adj (fun _ _ => G.adj_comm _ _) Fᶜ F, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hdis : Disjoint (Fᶜ.filter (G.Adj a)) (F.filter (G.Adj a)) :=
      Finset.disjoint_left.mpr fun _ hx hy =>
        (mem_compl.mp (mem_filter.mp hx).1) (mem_filter.mp hy).1
    rw [← Finset.card_union_of_disjoint hdis]
    congr 1
    ext y
    simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]
    tauto
  have hlone_dc :
      (∑ x ∈ Fᶜ, (F.filter (Lone G x)).card) = ∑ a ∈ F, (univ.filter (Lone G a)).card := by
    rw [sum_filter_counts (Lone G) (fun _ _ => ⟨lone_symm, lone_symm⟩) Fᶜ F]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1
    ext y
    simp only [mem_filter, mem_compl, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hyF => hF.1 a ha y hyF h, h⟩⟩
  have hcard : Fᶜ.card + F.card = n := by
    rw [Finset.card_compl_add_card, Fintype.card_fin]
  have hsplit : ∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card) =
      (∑ a ∈ F, (univ.filter (G.Adj a)).card) + ∑ a ∈ F, (univ.filter (Lone G a)).card :=
    Finset.sum_add_distrib
  omega

end ReleaseBound

theorem main :
    H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1.H2 := by
  intro h13 h14 n hH G hG hdeg hbook D hlone
  by_contra hfail
  have hD_def : D = Erdos151.H n - 1 := rfl
  have hcap : ∀ F : Finset (Fin n), Free G F → F.card ≤ D := by
    intro F hF
    have hτ : G.cliqueTransversalNumber ≤ Fᶜ.card := csInf_le' ⟨_, free_compl_transversal hF, rfl⟩
    rw [Finset.card_compl, Fintype.card_fin] at hτ
    have hFn : F.card ≤ n := by simpa using Finset.card_le_univ F
    omega
  let cands := (univ : Finset (Fin n)).powerset.filter (Free G)
  have hcands : cands.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), free_empty G⟩⟩
  obtain ⟨F, hFm, hFmax⟩ := Finset.exists_max_image cands Finset.card hcands
  have hF : Free G F := (mem_filter.mp hFm).2
  have hFmax' : ∀ F', Free G F' → F'.card ≤ F.card :=
    fun F' hF' => hFmax F' (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hF'⟩)
  have hF_bound := weighted_release_bound hG hF hFmax'
  have hF_le : F.card ≤ D := hcap F hF
  have hnb_bound : ∀ v : Fin n, (univ.filter (G.Adj v)).card = D →
      4 * n + ∑ a ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj a)).card ≤
        6 * D + ∑ a ∈ univ.filter (G.Adj v),
          ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card) := by
    intro v hv
    have hNv := free_neighbors hG v
    have hNv_max : ∀ F', Free G F' → F'.card ≤ (univ.filter (G.Adj v)).card := by
      intro F' hF'
      rw [hv]
      exact hcap F' hF'
    have hrel := weighted_release_bound hG hNv hNv_max
    rwa [hv] at hrel
  have hlone_card : ∀ a : Fin n,
      (univ.filter (fun y => G.Adj a y ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj y z)).card =
        (univ.filter (Lone G a)).card := fun a => by
    congr 1; ext y; simp [Lone]
  have hF_bound' :
      4 * n + ∑ a ∈ F, (F.filter (G.Adj a)).card ≤
        6 * F.card + ∑ a ∈ F,
          ((univ.filter (G.Adj a)).card +
            (univ.filter (fun y => G.Adj a y ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj y z)).card) := by
    simpa only [hlone_card] using hF_bound
  have hnb_bound' : ∀ v : Fin n, (univ.filter (G.Adj v)).card = D →
      4 * n + ∑ a ∈ univ.filter (G.Adj v), ((univ.filter (G.Adj v)).filter (G.Adj a)).card ≤
        6 * D + ∑ a ∈ univ.filter (G.Adj v),
          ((univ.filter (G.Adj a)).card +
            (univ.filter (fun y => G.Adj a y ∧ ¬ ∃ z, G.Adj a z ∧ G.Adj y z)).card) := by
    intro v hv
    simpa only [hlone_card] using hnb_bound v hv
  by_cases hEq13 : Erdos151.H n = 13
  · have hD12 : D = 12 := by omega
    have hdeg13 : ∀ v, (univ.filter (G.Adj v)).card < 13 := by simpa [hEq13] using hdeg
    have hgoal := h13 n hEq13 G hG hdeg13 hbook
      ⟨fun I hI => by
        have hI' := hlone I hI
        simpa [hD_def, hEq13] using hI',
       ⟨F, hF.1, hF.2, hD12 ▸ hF_le, hF_bound'⟩,
       fun v hv => by simpa [hD12] using hnb_bound' v (hD12.symm ▸ hv)⟩
    rw [hEq13] at hfail
    exact hfail hgoal
  · have hge14 : 14 ≤ Erdos151.H n := by omega
    have hgoal := h14 n hge14 G hG hdeg hbook
      ⟨hlone, ⟨F, hF.1, hF.2, hF_le, hF_bound'⟩, hnb_bound'⟩
    exact hfail hgoal

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R1_H2_R1
