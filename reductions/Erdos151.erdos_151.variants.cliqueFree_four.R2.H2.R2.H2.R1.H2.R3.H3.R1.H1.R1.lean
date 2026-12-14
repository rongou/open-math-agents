import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-!
# Erdős Problem 151 (K₄-free, 61 ≤ n < 64): Anchored Release & Critical-Core Moment Reduction

Reduces `Erdos151.erdos_151.variants.cliqueFree_four.R2.H2.R2.H2.R1.H2.R3.H3.R1.H1`
(`61 ≤ n < 64`, `Erdos151.H n = 13`) via the Anchored Release Inequality and Critical-Core
Moment Bound:
```
4 * n * |A| + ∑ v ∈ A, (c_v * (c_v + 2) + 2 * (c_v - 1) * (12 - d_v)) ≤ 340 * |A|,
```
where `A = {v | 0 < C.degree v}` is the active vertex set of the extracted minimal
non-`Good`-colorable core `C ≤ G` (`e(C) ≤ t(C)`, `δ_active(C) ≥ 8`).

Consequences proved unconditionally inside `main`:
- Immediately closes **all non-full critical cores at orders `n = 62` and `n = 63`**
  (`4*62 + 94 = 342 > 340` and `4*63 + 94 = 346 > 340`, margins `-2` and `-6` per active vertex).
- Splits the remaining frontier into two tight leaves, both pre-supplied with the exact
  critical-core moment inequality:
  - `H1`: order `n = 61` with all active core vertices non-full (`G.degree v < 12`), leaving
    at most `2 * |A|` total moment slack.
  - `H2`: orders `61 ≤ n < 64` containing an active full vertex (`G.degree v = 12`).

Core extraction and good-coloring reductions reuse the public helpers of the parent reduction
`R2.H2.R2.H2.R1.H2.R3` (retaining credits to `@shawnveltman`, `@SanskarX10`, `@tameraktasTU`,
`@Exten298`, `@divmxnd0x`, and `@FelixDou`).
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1

/-- Order `n = 61` non-full critical core equipped with the proved core moment bound (slack ≤ 2|A|). -/
def H1 : Prop :=
  let Good (Q : SimpleGraph (Fin 61)) (c : Sym2 (Fin 61) → Bool) : Prop :=
    ∀ t : Finset (Fin 61), Q.IsNClique 3 t →
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
      (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
  ∀ G C : SimpleGraph (Fin 61), G.CliqueFree 4 → C ≤ G →
    (∀ U : Finset (Fin 61), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12) →
    (∀ v, G.degree v ≤ 12) →
    (∃ u v, C.Adj u v) →
    C.edgeFinset.card ≤ (C.cliqueFinset 3).card →
    (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
    (¬ ∃ c, Good C c) →
    (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) →
    (∀ v, 0 < C.degree v → G.degree v < 12) →
    (let A := univ.filter (fun v : Fin 61 => 0 < C.degree v);
      244 * A.card + ∑ v ∈ A, (C.degree v * (C.degree v + 2) +
        2 * (C.degree v - 1) * (12 - G.degree v)) ≤ 340 * A.card) →
    False

/-- Orders `61 ≤ n < 64` with an active full vertex (`G.degree v = 12`) and the proved core moment bound. -/
def H2 : Prop :=
  ∀ (n : ℕ), 61 ≤ n → n < 64 →
    let Good (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
      ∀ t : Finset (Fin n), Q.IsNClique 3 t →
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
        (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)
    ∀ G C : SimpleGraph (Fin n), G.CliqueFree 4 → C ≤ G →
      (∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12) →
      (∀ v, G.degree v ≤ 12) →
      (∃ u v, C.Adj u v) →
      C.edgeFinset.card ≤ (C.cliqueFinset 3).card →
      (∀ v, 0 < C.degree v → 8 ≤ C.degree v) →
      (¬ ∃ c, Good C c) →
      (∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) →
      (∃ v : Fin n, 0 < C.degree v ∧ G.degree v = 12) →
      (let A := univ.filter (fun v : Fin n => 0 < C.degree v);
        4 * n * A.card + ∑ v ∈ A, (C.degree v * (C.degree v + 2) +
          2 * (C.degree v - 1) * (12 - G.degree v)) ≤ 340 * A.card) →
      False

section AnchoredMoment

private def Good {n : ℕ} (Q : SimpleGraph (Fin n)) (c : Sym2 (Fin n) → Bool) : Prop :=
  ∀ t : Finset (Fin n), Q.IsNClique 3 t →
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = true) ∧
    (∃ a ∈ t, ∃ b ∈ t, a ≠ b ∧ c s(a, b) = false)

private def Lone {V : Type} (G : SimpleGraph V) (x y : V) : Prop :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

private theorem lone_symm {V : Type} {G : SimpleGraph V} {x y : V} (h : Lone G x y) :
    Lone G y x :=
  ⟨h.1.symm, fun ⟨z, hy, hx⟩ => h.2 ⟨z, hx, hy⟩⟩

private def FreeSet {V : Type} (G : SimpleGraph V) (F : Finset V) : Prop :=
  (∀ a ∈ F, ∀ b ∈ F, ¬ Lone G a b) ∧
  (∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c))

private theorem free_subset {V : Type} {G : SimpleGraph V} {A B : Finset V}
    (h : A ⊆ B) (hf : FreeSet G B) : FreeSet G A :=
  ⟨fun a ha b hb => hf.1 a (h ha) b (h hb),
   fun a ha b hb c hc => hf.2 a (h ha) b (h hb) c (h hc)⟩

private theorem free_insert {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {x : V} (hS : FreeSet G S)
    (hl : ∀ a ∈ S, ¬ Lone G x a)
    (ht : ∀ a ∈ S, ∀ b ∈ S, G.Adj x a → G.Adj x b → ¬ G.Adj a b) :
    FreeSet G (insert x S) := by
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

private theorem not_k4 {V : Type} [DecidableEq V] {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  apply hG {a, b, c, d}
  refine ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hab
    · exact hac
    · exact had
    · exact hab.symm
    · exact (hxy rfl).elim
    · exact hbc
    · exact hbd
    · exact hac.symm
    · exact hbc.symm
    · exact (hxy rfl).elim
    · exact hcd
    · exact had.symm
    · exact hbd.symm
    · exact hcd.symm
    · exact (hxy rfl).elim
  · rw [card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
        card_insert_of_notMem (by simp [hbc.ne, hbd.ne]),
        card_insert_of_notMem (by simp [hcd.ne]), card_singleton]

private theorem free_neighbors {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) (v : V) : FreeSet G (univ.filter (G.Adj v)) := by
  constructor
  · intro a ha b hb hab
    exact hab.2 ⟨v, (mem_filter.mp ha).2.symm, (mem_filter.mp hb).2.symm⟩
  · intro a ha b hb c hc ⟨hab, hac, hbc⟩
    exact not_k4 hG (mem_filter.mp ha).2 (mem_filter.mp hb).2 (mem_filter.mp hc).2 hab hac hbc

private theorem free_no_bigMaxClique {n : ℕ} {G : SimpleGraph (Fin n)} {U : Finset (Fin n)}
    (hU : FreeSet G U) : ∀ K : Finset (Fin n), G.IsBigMaximalClique K → ¬ K ⊆ U := by
  intro K hK hKU
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (show 1 < K.card by
    have := hK.2; omega)
  have hadj : G.Adj a b := hK.1.1 ha hb hab
  have heq : K = {a, b} := by
    apply Subset.antisymm
    · intro z hz
      by_contra he
      have hza : z ≠ a := fun h => he (mem_insert.mpr (Or.inl h))
      have hzb : z ≠ b := fun h => he (mem_insert.mpr (Or.inr (mem_singleton.mpr h)))
      exact hU.2 a (hKU ha) b (hKU hb) z (hKU hz)
        ⟨hadj, hK.1.1 ha hz hza.symm, hK.1.1 hb hz hzb.symm⟩
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact ha
      · obtain rfl := mem_singleton.mp hz; exact hb
  have hl : Lone G a b := by
    refine ⟨hadj, ?_⟩
    rintro ⟨z, haz, hbz⟩
    have hzi : z ∉ K := by simp [heq, haz.ne', hbz.ne']
    have hins : G.IsClique ((insert z K : Finset (Fin n)) : Set (Fin n)) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, mem_insert] at hx hy
      rcases hx with rfl | hxK <;> rcases hy with rfl | hyK
      · exact (hxy rfl).elim
      · rw [heq] at hyK
        rcases mem_insert.mp hyK with rfl | hy'
        · exact haz.symm
        · obtain rfl := mem_singleton.mp hy'; exact hbz.symm
      · rw [heq] at hxK
        rcases mem_insert.mp hxK with rfl | hx'
        · exact haz
        · obtain rfl := mem_singleton.mp hx'; exact hbz
      · exact hK.1.1 hxK hyK hxy
    exact hzi (hK.1.2 hins (subset_insert _ _) (mem_insert_self _ _))
  exact hU.1 a (hKU ha) b (hKU hb) hl

private theorem single_common {n : ℕ} {C : SimpleGraph (Fin n)}
    (hbad : ¬ ∃ c, Good C c)
    (hdel : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c)
    {a b : Fin n} (hab : C.Adj a b) :
    ∃ w : Fin n, C.Adj a w ∧ C.Adj b w := by
  by_contra hno
  obtain ⟨c, hc⟩ := hdel s(a, b) hab
  apply hbad
  refine ⟨c, fun t ht => hc t ⟨?_, ht.2⟩⟩
  intro x hx y hy hxy
  refine ⟨ht.1 hx hy hxy, ?_⟩
  intro hmem
  have heq : s(x, y) = s(a, b) := Set.mem_singleton_iff.mp hmem.1
  have hsub : ({a, b} : Finset (Fin n)) ⊆ t := by
    intro u hu
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases mem_insert.mp hu with rfl | hu
    · exact hx
    · obtain rfl := mem_singleton.mp hu; exact hy
    · exact hy
    · obtain rfl := mem_singleton.mp hu; exact hx
  have hgt : ({a, b} : Finset (Fin n)).card < t.card := by
    rw [ht.2, card_pair hab.ne]; omega
  obtain ⟨w, hwt, hwab⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt
  have hwa : w ≠ a := fun h => hwab (by simp [h])
  have hwb : w ≠ b := fun h => hwab (by simp [h])
  exact hno ⟨w, ht.1 (hsub (by simp)) hwt hwa.symm, ht.1 (hsub (by simp)) hwt hwb.symm⟩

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

private theorem triangleFree_card_le {V : Type} [DecidableEq V]
    (R : V → V → Prop) (hRsym : ∀ x y, R x y → R y x)
    (hRirr : ∀ x, ¬ R x x) :
    ∀ (q : ℕ) (S : Finset V),
      (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (R x y ∧ R x z ∧ R y z)) →
      (∀ U ⊆ S, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) → U.card ≤ q) →
      2 * S.card ≤ q * (q + 3) := by
  intro q
  induction q with
  | zero =>
    intro S _ hind
    have hempty : S = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have h1 := hind {x} (singleton_subset_iff.mpr hx) (by
        intro u hu v hv
        obtain rfl := mem_singleton.mp hu
        obtain rfl := mem_singleton.mp hv
        exact hRirr _)
      simp at h1
    simp [hempty]
  | succ q ih =>
    intro S htf hind
    by_cases hempty : S = ∅
    · simp [hempty]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      let Nx := S.filter (R x)
      let S' := (S.erase x).filter (fun y => ¬ R x y)
      have hNx_ind : ∀ u ∈ Nx, ∀ v ∈ Nx, ¬ R u v := by
        intro u hu v hv huv
        exact htf x hx u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
          ⟨(mem_filter.mp hu).2, (mem_filter.mp hv).2, huv⟩
      have hNx_le : Nx.card ≤ q + 1 := hind Nx (filter_subset _ S) hNx_ind
      have hS'_sub : S' ⊆ S := (filter_subset _ _).trans (erase_subset x S)
      have hS'_tf : ∀ u ∈ S', ∀ v ∈ S', ∀ w ∈ S', ¬ (R u v ∧ R u w ∧ R v w) :=
        fun u hu v hv w hw => htf u (hS'_sub hu) v (hS'_sub hv) w (hS'_sub hw)
      have hS'_ind : ∀ U ⊆ S', (∀ u ∈ U, ∀ v ∈ U, ¬ R u v) → U.card ≤ q := by
        intro U hU hUind
        have hxU : x ∉ U := fun h => (mem_erase.mp (mem_filter.mp (hU h)).1).1 rfl
        have hins_sub : insert x U ⊆ S := by
          intro u hu
          rcases mem_insert.mp hu with rfl | hu
          · exact hx
          · exact hS'_sub (hU hu)
        have hins_ind : ∀ u ∈ insert x U, ∀ v ∈ insert x U, ¬ R u v := by
          intro u hu v hv huv
          rcases mem_insert.mp hu with rfl | huU <;> rcases mem_insert.mp hv with rfl | hvU
          · exact hRirr _ huv
          · exact (mem_filter.mp (hU hvU)).2 huv
          · exact (mem_filter.mp (hU huU)).2 (hRsym _ _ huv)
          · exact hUind u huU v hvU huv
        have hle := hind (insert x U) hins_sub hins_ind
        rw [card_insert_of_notMem hxU] at hle
        omega
      have hih := ih S' hS'_tf hS'_ind
      have hcov : S ⊆ insert x (Nx ∪ S') := by
        intro y hy
        by_cases hyx : y = x
        · subst hyx; exact mem_insert_self _ _
        · apply mem_insert_of_mem
          by_cases hRxy : R x y
          · exact mem_union_left _ (mem_filter.mpr ⟨hy, hRxy⟩)
          · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨hyx, hy⟩, hRxy⟩)
      have hScard : S.card ≤ 1 + Nx.card + S'.card := by
        have h1 := card_le_card hcov
        have h2 := card_insert_le x (Nx ∪ S')
        have h3 := card_union_le Nx S'
        omega
      have hmul : 2 * S.card ≤ 2 * (q + 2) + q * (q + 3) := by omega
      have halg : 2 * (q + 2) + q * (q + 3) = (q + 1) * (q + 1 + 3) := by ring
      omega

private noncomputable def wInc {V : Type} [DecidableEq V] (G : SimpleGraph V) (F : Finset V) (x : V) : ℕ :=
  (F.filter (G.Adj x)).card + (F.filter (Lone G x)).card

private noncomputable def chg {V : Type} [DecidableEq V] (G : SimpleGraph V) (F : Finset V) (a x : V) : ℕ :=
  let N := F.filter (G.Adj x)
  let P := F.filter (Lone G x)
  if 4 ≤ N.card + P.card then 0
  else if P.card = 1 ∧ N.card = 1 then (if a ∈ P then 4 else 0)
  else if P.card = 1 ∧ N.card = 2 then (if a ∈ P then 2 else 0)
  else if P.card = 0 ∧ N.card = 2 then (if a ∈ N then 2 else 0)
  else if P.card = 0 ∧ N.card = 3 then
    if ∃ u ∈ N, (N.filter (G.Adj u)).card = 2 then
      (if a ∈ N ∧ (N.filter (G.Adj a)).card = 2 then 2 else 0)
    else
      (if a ∈ N ∧ (N.filter (G.Adj a)).card = 1 then 1 else 0)
  else 0

private theorem chg_sum_outsider {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {F : Finset V} (hF : FreeSet G F)
    (hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F))
    {x : V} (hx : x ∉ F) :
    8 + 2 * (wInc G F x - 4) ≤ 2 * wInc G F x + ∑ a ∈ F, chg G F a x := by
  let N := F.filter (G.Adj x)
  let P := F.filter (Lone G x)
  have hPN : P ⊆ N := fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1, (mem_filter.mp ha).2.1⟩
  have hPN_le : P.card ≤ N.card := card_le_card hPN
  have hNF : N ⊆ F := filter_subset _ F
  have hPF : P ⊆ F := filter_subset _ F
  change 8 + 2 * ((N.card + P.card) - 4) ≤ 2 * (N.card + P.card) + ∑ a ∈ F, chg G F a x
  by_cases hge : 4 ≤ N.card + P.card
  · omega
  by_cases hP1 : P.card = 1
  · have hN12 : N.card = 1 ∨ N.card = 2 := by omega
    obtain ⟨a, hPeq⟩ := Finset.card_eq_one.mp hP1
    have haP : a ∈ P := by rw [hPeq]; simp
    have haF : a ∈ F := hPF haP
    rcases hN12 with hN1 | hN2
    · have hsum : (∑ u ∈ F, chg G F u x) = 4 := by
        rw [Finset.sum_eq_single a]
        · simp [chg, N, P, hP1, hN1, haP]
        · intro u _ hua
          have huP : u ∉ P := by rw [hPeq]; simp [hua]
          simp [chg, N, P, hP1, hN1, huP]
        · intro h; exact (h haF).elim
      omega
    · have hsum : (∑ u ∈ F, chg G F u x) = 2 := by
        rw [Finset.sum_eq_single a]
        · simp [chg, N, P, hP1, hN2, haP]
        · intro u _ hua
          have huP : u ∉ P := by rw [hPeq]; simp [hua]
          simp [chg, N, P, hP1, hN2, huP]
        · intro h; exact (h haF).elim
      omega
  · have hP0 : P.card = 0 := by omega
    have hnoLone : ∀ b ∈ F, ¬ Lone G x b := by
      intro b hb hl
      have : b ∈ P := mem_filter.mpr ⟨hb, hl⟩
      rw [card_eq_zero.mp hP0] at this
      exact notMem_empty _ this
    have hNge2 : 2 ≤ N.card := by
      by_contra hlt
      apply hins_max x hx
      apply free_insert hF hnoLone
      intro b hb c hc hxb hxc hbc
      exact hbc.ne (Finset.card_le_one.mp (by omega : N.card ≤ 1)
        b (mem_filter.mpr ⟨hb, hxb⟩) c (mem_filter.mpr ⟨hc, hxc⟩))
    have hN23 : N.card = 2 ∨ N.card = 3 := by omega
    rcases hN23 with hN2 | hN3
    · have hsum : (∑ u ∈ F, chg G F u x) = 4 := by
        calc
          (∑ u ∈ F, chg G F u x) = ∑ u ∈ F, if u ∈ N then (2 : ℕ) else 0 := by
            apply Finset.sum_congr rfl
            intro u _
            simp [chg, N, P, hP0, hN2]
          _ = ∑ _u ∈ F.filter (· ∈ N), (2 : ℕ) := by rw [← Finset.sum_filter]
          _ = 2 * N.card := by
            have heq : F.filter (· ∈ N) = N := by
              ext u; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hNF h, h⟩⟩
            rw [heq]; simp [Nat.mul_comm]
          _ = 4 := by omega
      omega
    · obtain ⟨a, b, c, hab, hac, hbc, hNeq⟩ := Finset.card_eq_three.mp hN3
      have haF : a ∈ F := hNF (by rw [hNeq]; simp)
      have hbF : b ∈ F := hNF (by rw [hNeq]; simp)
      have hcF : c ∈ F := hNF (by rw [hNeq]; simp)
      have hnot_tri : ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c) := hF.2 a haF b hbF c hcF
      have hhas_edge : G.Adj a b ∨ G.Adj a c ∨ G.Adj b c := by
        by_contra hnone
        push Not at hnone
        apply hins_max x hx
        apply free_insert hF hnoLone
        intro u hu v hv hxu hxv huv
        have huN : u ∈ N := mem_filter.mpr ⟨hu, hxu⟩
        have hvN : v ∈ N := mem_filter.mpr ⟨hv, hxv⟩
        rw [hNeq] at huN hvN
        simp only [mem_insert, mem_singleton] at huN hvN
        rcases huN with rfl | rfl | rfl <;> rcases hvN with rfl | rfl | rfl
        · exact huv.ne rfl
        · exact hnone.1 huv
        · exact hnone.2.1 huv
        · exact hnone.1 huv.symm
        · exact huv.ne rfl
        · exact hnone.2.2 huv
        · exact hnone.2.1 huv.symm
        · exact hnone.2.2 huv.symm
        · exact huv.ne rfl
      have hdeg_a : (N.filter (G.Adj a)).card = (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) := by
        rw [hNeq, filter_insert, if_neg (G.loopless.irrefl a),
            filter_insert, filter_singleton]
        by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> simp [h1, h2, hbc]
      have hdeg_b : (N.filter (G.Adj b)).card = (if G.Adj a b then 1 else 0) + (if G.Adj b c then 1 else 0) := by
        rw [hNeq, filter_insert, filter_insert, if_neg (G.loopless.irrefl b), filter_singleton]
        have hba : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
        by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj b c <;>
          simp [hba, h1, h2, hac]
      have hdeg_c : (N.filter (G.Adj c)).card = (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) := by
        rw [hNeq, filter_insert, filter_insert, filter_singleton, if_neg (G.loopless.irrefl c)]
        have hca : G.Adj c a ↔ G.Adj a c := G.adj_comm c a
        have hcb : G.Adj c b ↔ G.Adj b c := G.adj_comm c b
        by_cases h1 : G.Adj a c <;> by_cases h2 : G.Adj b c <;>
          simp [hca, hcb, h1, h2, hab]
      have hsum_eq_2 : (∑ u ∈ F, chg G F u x) = 2 := by
        have h11 : ¬ (P.card = 1 ∧ N.card = 1) := by omega
        have h12 : ¬ (P.card = 1 ∧ N.card = 2) := by omega
        have h02 : ¬ (P.card = 0 ∧ N.card = 2) := by omega
        have h03 : P.card = 0 ∧ N.card = 3 := ⟨hP0, hN3⟩
        have hsumN : (∑ u ∈ F, chg G F u x) = ∑ u ∈ N, chg G F u x := by
          symm
          apply Finset.sum_subset hNF
          intro u _ huN
          simp [chg, N, P, hP0, hN3, huN]
        rw [hsumN, hNeq, Finset.sum_insert (by simp [hab, hac]),
            Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]
        by_cases hex : ∃ u ∈ N, (N.filter (G.Adj u)).card = 2
        · have heval : ∀ u ∈ N, chg G F u x = if (N.filter (G.Adj u)).card = 2 then 2 else 0 := by
            intro u hu
            unfold chg; dsimp only
            change (if 4 ≤ N.card + P.card then 0
              else if P.card = 1 ∧ N.card = 1 then _
              else if P.card = 1 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 3 then
                if ∃ t ∈ N, (N.filter (G.Adj t)).card = 2 then
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 2 then 2 else 0)
                else
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 1 then 1 else 0)
              else 0) = _
            rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_pos hex]
            simp only [hu, true_and]
          rw [heval a (by rw [hNeq]; simp), heval b (by rw [hNeq]; simp),
              heval c (by rw [hNeq]; simp)]
          by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
          · exact (hnot_tri ⟨h1, h2, h3⟩).elim
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exfalso
            obtain ⟨u, huN, hu2⟩ := hex
            rw [hNeq] at huN
            simp only [mem_insert, mem_singleton] at huN
            rcases huN with rfl | rfl | rfl <;>
              simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3] at hu2
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exfalso
            obtain ⟨u, huN, hu2⟩ := hex
            rw [hNeq] at huN
            simp only [mem_insert, mem_singleton] at huN
            rcases huN with rfl | rfl | rfl <;>
              simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3] at hu2
          · exfalso
            obtain ⟨u, huN, hu2⟩ := hex
            rw [hNeq] at huN
            simp only [mem_insert, mem_singleton] at huN
            rcases huN with rfl | rfl | rfl <;>
              simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3] at hu2
          · exact (hhas_edge.elim h1 (fun h => h.elim h2 h3)).elim
        · have heval : ∀ u ∈ N, chg G F u x = if (N.filter (G.Adj u)).card = 1 then 1 else 0 := by
            intro u hu
            unfold chg; dsimp only
            change (if 4 ≤ N.card + P.card then 0
              else if P.card = 1 ∧ N.card = 1 then _
              else if P.card = 1 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 2 then _
              else if P.card = 0 ∧ N.card = 3 then
                if ∃ t ∈ N, (N.filter (G.Adj t)).card = 2 then
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 2 then 2 else 0)
                else
                  (if u ∈ N ∧ (N.filter (G.Adj u)).card = 1 then 1 else 0)
              else 0) = _
            rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_neg hex]
            simp only [hu, true_and]
          rw [heval a (by rw [hNeq]; simp), heval b (by rw [hNeq]; simp),
              heval c (by rw [hNeq]; simp)]
          have hno2a : (N.filter (G.Adj a)).card ≠ 2 := fun h => hex ⟨a, by rw [hNeq]; simp, h⟩
          have hno2b : (N.filter (G.Adj b)).card ≠ 2 := fun h => hex ⟨b, by rw [hNeq]; simp, h⟩
          have hno2c : (N.filter (G.Adj c)).card ≠ 2 := fun h => hex ⟨c, by rw [hNeq]; simp, h⟩
          by_cases h1 : G.Adj a b <;> by_cases h2 : G.Adj a c <;> by_cases h3 : G.Adj b c
          · exact (hnot_tri ⟨h1, h2, h3⟩).elim
          · exact (hno2a (by simp [hdeg_a, h1, h2])).elim
          · exact (hno2b (by simp [hdeg_b, h1, h3])).elim
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exact (hno2c (by simp [hdeg_c, h2, h3])).elim
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · simp [hdeg_a, hdeg_b, hdeg_c, h1, h2, h3]
          · exact (hhas_edge.elim h1 (fun h => h.elim h2 h3)).elim
      omega

private theorem chg_props {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) {F : Finset V} (hF : FreeSet G F)
    (hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F))
    {a x : V} (hx : x ∉ F) (hpos : 0 < chg G F a x) :
    G.Adj a x ∧ FreeSet G (insert x (F.erase a)) ∧ chg G F a x ≤ 4 ∧
      (2 ≤ chg G F a x → ∀ y : V, y ∉ F → G.Adj a y → G.Adj x y →
        ∀ z ∈ F.erase a, ¬ (G.Adj x z ∧ G.Adj y z)) := by
  let N := F.filter (G.Adj x)
  let P := F.filter (Lone G x)
  have hkey_of_del :
      (∀ u ∈ F.erase a, ¬ Lone G x u) →
      (∀ u ∈ F.erase a, ∀ w ∈ F.erase a, G.Adj x u → G.Adj x w → ¬ G.Adj u w) →
      FreeSet G (insert x (F.erase a)) := fun hl ht =>
    free_insert (free_subset (erase_subset a F) hF) hl ht
  by_cases hge : 4 ≤ N.card + P.card
  · simp [chg, N, P, hge] at hpos
  by_cases h11 : P.card = 1 ∧ N.card = 1
  · have hchg : chg G F a x = if a ∈ P then 4 else 0 := by
      unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
      rw [if_neg hge, if_pos h11]
    rw [hchg] at hpos
    have haP : a ∈ P := by by_contra h; simp [h] at hpos
    have hax : G.Adj a x := (mem_filter.mp haP).2.1.symm
    have hPeq : P = {a} := (Finset.card_eq_one.mp h11.1).elim fun u hu => by
      have hau : a = u := mem_singleton.mp (hu ▸ haP)
      rw [hu, hau]
    have hNeq : N = {a} := (Finset.card_eq_one.mp h11.2).elim fun u hu => by
      have haN : a ∈ N := mem_filter.mpr ⟨(mem_filter.mp haP).1, hax.symm⟩
      have hau : a = u := mem_singleton.mp (hu ▸ haN)
      rw [hu, hau]
    refine ⟨hax, ?_, by rw [hchg]; simp [haP], ?_⟩
    · apply hkey_of_del
      · intro u hu hlu
        have huP : u ∈ P := mem_filter.mpr ⟨mem_of_mem_erase hu, hlu⟩
        rw [hPeq] at huP; exact (mem_erase.mp hu).1 (mem_singleton.mp huP)
      · intro u hu w _ hxu _ _
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        rw [hNeq] at huN; exact (mem_erase.mp hu).1 (mem_singleton.mp huN)
    · intro _ y _ hay hxy _ _ _
      exact (mem_filter.mp haP).2.2 ⟨y, hxy, hay⟩
  by_cases h12 : P.card = 1 ∧ N.card = 2
  · have hchg : chg G F a x = if a ∈ P then 2 else 0 := by
      unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
      rw [if_neg hge, if_neg h11, if_pos h12]
    rw [hchg] at hpos
    have haP : a ∈ P := by by_contra h; simp [h] at hpos
    have hax : G.Adj a x := (mem_filter.mp haP).2.1.symm
    have hPeq : P = {a} := (Finset.card_eq_one.mp h12.1).elim fun u hu => by
      have hau : a = u := mem_singleton.mp (hu ▸ haP)
      rw [hu, hau]
    refine ⟨hax, ?_, by rw [hchg]; simp [haP], ?_⟩
    · apply hkey_of_del
      · intro u hu hlu
        have huP : u ∈ P := mem_filter.mpr ⟨mem_of_mem_erase hu, hlu⟩
        rw [hPeq] at huP; exact (mem_erase.mp hu).1 (mem_singleton.mp huP)
      · intro u hu w hw hxu hxw huw
        have haN : a ∈ N := mem_filter.mpr ⟨(mem_filter.mp haP).1, hax.symm⟩
        have huN : u ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hu, hxu⟩
        have hwN : w ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hw, hxw⟩
        have hsub : ({a, u, w} : Finset V) ⊆ N := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact haN
          rcases mem_insert.mp ht with rfl | ht
          · exact huN
          obtain rfl := mem_singleton.mp ht; exact hwN
        have h3 := card_le_card hsub
        have hua := (mem_erase.mp hu).1
        have hwa := (mem_erase.mp hw).1
        rw [card_insert_of_notMem (by simp [hua.symm, hwa.symm]),
            card_insert_of_notMem (by simp [huw.ne]), card_singleton] at h3
        omega
    · intro _ y _ hay hxy _ _ _
      exact (mem_filter.mp haP).2.2 ⟨y, hxy, hay⟩
  by_cases h02 : P.card = 0 ∧ N.card = 2
  · have hchg : chg G F a x = if a ∈ N then 2 else 0 := by
      unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
      rw [if_neg hge, if_neg h11, if_neg h12, if_pos h02]
    rw [hchg] at hpos
    have haN : a ∈ N := by by_contra h; simp [h] at hpos
    have hax : G.Adj a x := (mem_filter.mp haN).2.symm
    have hnoLone : ∀ u ∈ F, ¬ Lone G x u := by
      intro u hu hl
      have : u ∈ P := mem_filter.mpr ⟨hu, hl⟩
      rw [card_eq_zero.mp h02.1] at this; exact notMem_empty _ this
    obtain ⟨u, v, huv, hNeq⟩ := Finset.card_eq_two.mp h02.2
    have hother : ∃ b ∈ N, b ≠ a ∧ N = {a, b} := by
      have ha' := haN; rw [hNeq] at ha'
      rcases mem_insert.mp ha' with rfl | ha'
      · exact ⟨v, by rw [hNeq]; simp, huv.symm, hNeq⟩
      · obtain rfl := mem_singleton.mp ha'
        exact ⟨u, by rw [hNeq]; simp, huv, by rw [hNeq, Finset.pair_comm]⟩
    obtain ⟨b, hbN, hba, hNab⟩ := hother
    have hab : G.Adj a b := by
      by_contra hnab
      apply hins_max x hx
      apply free_insert hF hnoLone
      intro s hs t ht hxs hxt hst
      have hsN : s ∈ N := mem_filter.mpr ⟨hs, hxs⟩
      have htN : t ∈ N := mem_filter.mpr ⟨ht, hxt⟩
      rw [hNab] at hsN htN
      rcases mem_insert.mp hsN with rfl | hs' <;> rcases mem_insert.mp htN with rfl | ht'
      · exact hst.ne rfl
      · obtain rfl := mem_singleton.mp ht'; exact hnab hst
      · obtain rfl := mem_singleton.mp hs'; exact hnab hst.symm
      · obtain rfl := mem_singleton.mp hs'; obtain rfl := mem_singleton.mp ht'; exact hst.ne rfl
    refine ⟨hax, ?_, by rw [hchg]; simp [haN], ?_⟩
    · apply hkey_of_del (fun s hs => hnoLone s (mem_of_mem_erase hs))
      intro s hs t ht hxs hxt hst
      have hsN : s ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hs, hxs⟩
      have htN : t ∈ N := mem_filter.mpr ⟨mem_of_mem_erase ht, hxt⟩
      rw [hNab] at hsN htN
      have hsa := (mem_erase.mp hs).1
      have hta := (mem_erase.mp ht).1
      simp [hsa, hta] at hsN htN
      exact hst.ne (hsN.trans htN.symm)
    · intro _ y _ hay hxy z hz ⟨hxz, hyz⟩
      have hzN : z ∈ N := mem_filter.mpr ⟨mem_of_mem_erase hz, hxz⟩
      rw [hNab] at hzN
      have hza := (mem_erase.mp hz).1
      simp [hza] at hzN
      subst hzN
      exact not_k4 hG hab hax hay hxz.symm hyz.symm hxy
  by_cases h03 : P.card = 0 ∧ N.card = 3
  · have hnoLone : ∀ u ∈ F, ¬ Lone G x u := by
      intro u hu hl
      have : u ∈ P := mem_filter.mpr ⟨hu, hl⟩
      rw [card_eq_zero.mp h03.1] at this; exact notMem_empty _ this
    obtain ⟨u, v, w, huv, huw, hvw, hNeq⟩ := Finset.card_eq_three.mp h03.2
    by_cases hex : ∃ t ∈ N, (N.filter (G.Adj t)).card = 2
    · have hchg : chg G F a x = if a ∈ N ∧ (N.filter (G.Adj a)).card = 2 then 2 else 0 := by
        unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
        rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_pos hex]
      rw [hchg] at hpos
      have ⟨haN, ha2⟩ : a ∈ N ∧ (N.filter (G.Adj a)).card = 2 := by
        by_contra h; simp [h] at hpos
      have hax : G.Adj a x := (mem_filter.mp haN).2.symm
      have hsub_all : N.filter (G.Adj a) = N.erase a := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          exact mem_erase.mpr ⟨(mem_filter.mp hz).2.ne', (mem_filter.mp hz).1⟩
        · rw [card_erase_of_mem haN, h03.2, ha2]
      have hall_adj : ∀ z ∈ N.erase a, G.Adj a z := fun z hz =>
        (mem_filter.mp (hsub_all.symm ▸ hz)).2
      refine ⟨hax, ?_, by rw [hchg]; simp [haN, ha2], ?_⟩
      · apply hkey_of_del (fun s hs => hnoLone s (mem_of_mem_erase hs))
        intro s hs t ht hxs hxt hst
        have hsN : s ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp hs).1, mem_filter.mpr ⟨mem_of_mem_erase hs, hxs⟩⟩
        have htN : t ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_filter.mpr ⟨mem_of_mem_erase ht, hxt⟩⟩
        exact hF.2 a (mem_filter.mp haN).1 s (mem_of_mem_erase hs) t (mem_of_mem_erase ht)
          ⟨hall_adj s hsN, hall_adj t htN, hst⟩
      · intro _ y _ hay hxy z hz ⟨hxz, hyz⟩
        have hzN : z ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp hz).1, mem_filter.mpr ⟨mem_of_mem_erase hz, hxz⟩⟩
        exact not_k4 hG (hall_adj z hzN) hax hay hxz.symm hyz.symm hxy
    · have hchg : chg G F a x = if a ∈ N ∧ (N.filter (G.Adj a)).card = 1 then 1 else 0 := by
        unfold chg; dsimp only; change (if 4 ≤ N.card + P.card then _ else _) = _
        rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_pos h03, if_neg hex]
      rw [hchg] at hpos
      have ⟨haN, ha1⟩ : a ∈ N ∧ (N.filter (G.Adj a)).card = 1 := by
        by_contra h; simp [h] at hpos
      have hax : G.Adj a x := (mem_filter.mp haN).2.symm
      obtain ⟨b, hbEq⟩ := Finset.card_eq_one.mp ha1
      have hbM : b ∈ N.filter (G.Adj a) := by rw [hbEq]; simp
      have hbN : b ∈ N := (mem_filter.mp hbM).1
      have hab : G.Adj a b := (mem_filter.mp hbM).2
      have hrem : (N.erase a).card = 2 := by rw [card_erase_of_mem haN, h03.2]
      obtain ⟨p, q, hpq, hErEq⟩ := Finset.card_eq_two.mp hrem
      have hbEr : b ∈ N.erase a := mem_erase.mpr ⟨hab.ne', hbN⟩
      have hother : ∃ c ∈ N.erase a, c ≠ b ∧ N.erase a = {b, c} := by
        rw [hErEq] at hbEr
        rcases mem_insert.mp hbEr with rfl | hbEr
        · exact ⟨q, by rw [hErEq]; simp, hpq.symm, hErEq⟩
        · obtain rfl := mem_singleton.mp hbEr
          exact ⟨p, by rw [hErEq]; simp, hpq, by rw [hErEq, Finset.pair_comm]⟩
      obtain ⟨c, hcEr, hcb, hErBC⟩ := hother
      have hbc : ¬ G.Adj b c := by
        intro hadj
        have hba : G.Adj b a := hab.symm
        have hac_ne : a ≠ c := (mem_erase.mp hcEr).1.symm
        have hsub2 : ({a, c} : Finset V) ⊆ N.filter (G.Adj b) := by
          intro t ht
          rcases mem_insert.mp ht with rfl | ht
          · exact mem_filter.mpr ⟨haN, hba⟩
          · obtain rfl := mem_singleton.mp ht
            exact mem_filter.mpr ⟨mem_of_mem_erase hcEr, hadj⟩
        have hge2 := card_le_card hsub2
        rw [card_pair hac_ne] at hge2
        have hle2 : (N.filter (G.Adj b)).card ≤ 2 := by
          have hsub' : N.filter (G.Adj b) ⊆ N.erase b := fun t ht =>
            mem_erase.mpr ⟨(mem_filter.mp ht).2.ne', (mem_filter.mp ht).1⟩
          have := card_le_card hsub'
          rw [card_erase_of_mem hbN, h03.2] at this
          omega
        exact hex ⟨b, hbN, by omega⟩
      refine ⟨hax, ?_, by rw [hchg]; simp [haN, ha1], ?_⟩
      · apply hkey_of_del (fun s hs => hnoLone s (mem_of_mem_erase hs))
        intro s hs t ht hxs hxt hst
        have hsEr : s ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp hs).1, mem_filter.mpr ⟨mem_of_mem_erase hs, hxs⟩⟩
        have htEr : t ∈ N.erase a :=
          mem_erase.mpr ⟨(mem_erase.mp ht).1, mem_filter.mpr ⟨mem_of_mem_erase ht, hxt⟩⟩
        rw [hErBC] at hsEr htEr
        rcases mem_insert.mp hsEr with rfl | hs' <;> rcases mem_insert.mp htEr with rfl | ht'
        · exact hst.ne rfl
        · obtain rfl := mem_singleton.mp ht'; exact hbc hst
        · obtain rfl := mem_singleton.mp hs'; exact hbc hst.symm
        · obtain rfl := mem_singleton.mp hs'; obtain rfl := mem_singleton.mp ht'; exact hst.ne rfl
      · intro h2; rw [hchg] at h2; simp [haN, ha1] at h2
  · unfold chg at hpos; dsimp only at hpos
    change 0 < (if 4 ≤ N.card + P.card then _ else _) at hpos
    rw [if_neg hge, if_neg h11, if_neg h12, if_neg h02, if_neg h03] at hpos
    omega

private theorem row_chg_le {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.CliqueFree 4) {B F : Finset V} (hF : FreeSet G F) (hBF : B ⊆ F)
    (hFmax : ∀ F', FreeSet G F' → B ⊆ F' → F'.card ≤ F.card)
    {D : ℕ} (hcap : ∀ F', FreeSet G F' → F'.card ≤ D)
    (ht4 : D - F.card ≤ 4) {a : V} (ha : a ∈ F) :
    (∑ x ∈ Fᶜ, chg G F a x) ≤ 4 * (if a ∈ B then 1 + (D - F.card) else 1) := by
  have hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F) := by
    intro x hx hins
    have hle := hFmax (insert x F) hins (hBF.trans (subset_insert x F))
    rw [card_insert_of_notMem hx] at hle
    omega
  let R : V → V → Prop := fun x y => G.Adj x y ∧ ∃ z ∈ F.erase a, G.Adj x z ∧ G.Adj y z
  have hRsym : ∀ x y, R x y → R y x := fun _ _ ⟨h1, z, hz, h2, h3⟩ => ⟨h1.symm, z, hz, h3, h2⟩
  have hRirr : ∀ x, ¬ R x x := fun _ ⟨h1, _⟩ => h1.ne rfl
  let X := Fᶜ.filter (fun x => 0 < chg G F a x)
  let H := X.filter (fun x => 2 ≤ chg G F a x)
  let L := X.filter (fun x => chg G F a x = 1)
  have hX_prop : ∀ x ∈ X, G.Adj a x ∧ FreeSet G (insert x (F.erase a)) ∧ chg G F a x ≤ 4 := by
    intro x hx
    have ⟨hxF, hpos⟩ := mem_filter.mp hx
    have h := chg_props hG hF hins_max (mem_compl.mp hxF) hpos
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  have hH_iso : ∀ x ∈ H, ∀ y ∈ X, ¬ R x y := by
    intro x hx y hy ⟨hxy, z, hz, hxz, hyz⟩
    have hxX := (mem_filter.mp hx).1
    have hx2 := (mem_filter.mp hx).2
    have ⟨hxF, hpos⟩ := mem_filter.mp hxX
    have hyF := (mem_filter.mp hy).1
    have hay := (hX_prop y hy).1
    exact (chg_props hG hF hins_max (mem_compl.mp hxF) hpos).2.2.2 hx2 y
      (mem_compl.mp hyF) hay hxy z hz ⟨hxz, hyz⟩
  let r : ℕ := if a ∈ B then 1 + (D - F.card) else 1
  have hr5 : r ≤ 5 := by dsimp [r]; split_ifs <;> omega
  have hInd_le : ∀ U ⊆ X, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) → U.card ≤ r := by
    intro U hUX hUind
    have hU_free : FreeSet G ((F.erase a) ∪ U) := by
      constructor
      · intro u hu v hv hl
        rcases mem_union.mp hu with huF | huU <;> rcases mem_union.mp hv with hvF | hvU
        · exact hF.1 u (mem_of_mem_erase huF) v (mem_of_mem_erase hvF) hl
        · exact (hX_prop v (hUX hvU)).2.1.1 u (mem_insert_of_mem huF) v (mem_insert_self _ _) hl
        · exact (hX_prop u (hUX huU)).2.1.1 u (mem_insert_self _ _) v (mem_insert_of_mem hvF) hl
        · exact hl.2 ⟨a, (hX_prop u (hUX huU)).1.symm, (hX_prop v (hUX hvU)).1.symm⟩
      · intro u hu v hv w hw ⟨huv, huw, hvw⟩
        rcases mem_union.mp hu with huF | huU <;>
          rcases mem_union.mp hv with hvF | hvU <;>
          rcases mem_union.mp hw with hwF | hwU
        · exact hF.2 u (mem_of_mem_erase huF) v (mem_of_mem_erase hvF) w (mem_of_mem_erase hwF)
            ⟨huv, huw, hvw⟩
        · exact (hX_prop w (hUX hwU)).2.1.2 u (mem_insert_of_mem huF) v (mem_insert_of_mem hvF)
            w (mem_insert_self _ _) ⟨huv, huw, hvw⟩
        · exact (hX_prop v (hUX hvU)).2.1.2 u (mem_insert_of_mem huF) v (mem_insert_self _ _)
            w (mem_insert_of_mem hwF) ⟨huv, huw, hvw⟩
        · exact hUind v hvU w hwU ⟨hvw, u, huF, huv.symm, huw.symm⟩
        · exact (hX_prop u (hUX huU)).2.1.2 u (mem_insert_self _ _) v (mem_insert_of_mem hvF)
            w (mem_insert_of_mem hwF) ⟨huv, huw, hvw⟩
        · exact hUind u huU w hwU ⟨huw, v, hvF, huv, hvw.symm⟩
        · exact hUind u huU v hvU ⟨huv, w, hwF, huw, hvw⟩
        · exact not_k4 hG (hX_prop u (hUX huU)).1 (hX_prop v (hUX hvU)).1 (hX_prop w (hUX hwU)).1
            huv huw hvw
    have hdisj : Disjoint (F.erase a) U :=
      Finset.disjoint_left.mpr fun z hzF hzU =>
        (mem_compl.mp (mem_filter.mp (hUX hzU)).1) (mem_of_mem_erase hzF)
    have hcard_u : ((F.erase a) ∪ U).card = F.card - 1 + U.card := by
      rw [card_union_of_disjoint hdisj, card_erase_of_mem ha]
    have hFpos : 1 ≤ F.card := Finset.card_pos.mpr ⟨a, ha⟩
    by_cases haB : a ∈ B
    · have hle := hcap _ hU_free
      dsimp [r]; rw [if_pos haB]; omega
    · have hBsub : B ⊆ (F.erase a) ∪ U := fun z hz =>
        mem_union_left _ (mem_erase.mpr ⟨fun h => haB (h ▸ hz), hBF hz⟩)
      have hle := hFmax _ hU_free hBsub
      dsimp [r]; rw [if_neg haB]; omega
  have hH_le : H.card ≤ r :=
    hInd_le H (filter_subset _ X) (fun x hx y hy => hH_iso x hx y (filter_subset _ X hy))
  have hL_tf : ∀ x ∈ L, ∀ y ∈ L, ∀ z ∈ L, ¬ (R x y ∧ R x z ∧ R y z) := by
    intro x hx y hy z hz ⟨hxy, hxz, hyz⟩
    exact not_k4 hG (hX_prop x (filter_subset _ X hx)).1
      (hX_prop y (filter_subset _ X hy)).1 (hX_prop z (filter_subset _ X hz)).1
      hxy.1 hxz.1 hyz.1
  have hL_ind : ∀ U ⊆ L, (∀ x ∈ U, ∀ y ∈ U, ¬ R x y) → U.card ≤ r - H.card := by
    intro U hUL hUind
    have hUX : U ⊆ X := hUL.trans (filter_subset _ X)
    have hdisj : Disjoint H U :=
      Finset.disjoint_left.mpr fun z hzH hzU => by
        have h2 := (mem_filter.mp hzH).2
        have h1 := (mem_filter.mp (hUL hzU)).2
        omega
    have hHU_ind : ∀ x ∈ H ∪ U, ∀ y ∈ H ∪ U, ¬ R x y := by
      intro x hx y hy
      rcases mem_union.mp hx with hxH | hxU <;> rcases mem_union.mp hy with hyH | hyU
      · exact hH_iso x hxH y (filter_subset _ X hyH)
      · exact hH_iso x hxH y (hUX hyU)
      · exact fun h => hH_iso y hyH x (hUX hxU) (hRsym _ _ h)
      · exact hUind x hxU y hyU
    have hle := hInd_le (H ∪ U) (union_subset (filter_subset _ X) hUX) hHU_ind
    rw [card_union_of_disjoint hdisj] at hle
    omega
  let q := r - H.card
  have hq5 : q ≤ 5 := by omega
  have hL_2 : 2 * L.card ≤ q * (q + 3) := triangleFree_card_le R hRsym hRirr q L hL_tf hL_ind
  have hL_4q : L.card ≤ 4 * q := by
    have hpoly : q * (q + 3) ≤ 8 * q := by
      have : q * q ≤ 5 * q := Nat.mul_le_mul_right q hq5
      linarith
    omega
  have hX_split : X = H ∪ L := by
    ext x
    simp only [mem_union, H, L, mem_filter]
    constructor
    · intro hxX
      have hpos := (mem_filter.mp hxX).2
      by_cases h2 : 2 ≤ chg G F a x
      · exact Or.inl ⟨hxX, h2⟩
      · exact Or.inr ⟨hxX, by omega⟩
    · rintro (⟨hxX, _⟩ | ⟨hxX, _⟩) <;> exact hxX
  have hHL_disj : Disjoint H L :=
    Finset.disjoint_left.mpr fun z hzH hzL => by
      have h2 := (mem_filter.mp hzH).2
      have h1 := (mem_filter.mp hzL).2
      omega
  have hsum_eq : (∑ x ∈ Fᶜ, chg G F a x) = ∑ x ∈ X, chg G F a x := by
    symm
    apply Finset.sum_subset (filter_subset _ Fᶜ)
    intro x hx hxX
    simp only [mem_filter] at hxX
    have : ¬ 0 < chg G F a x := fun h => hxX ⟨hx, h⟩
    omega
  rw [hsum_eq, hX_split, Finset.sum_union hHL_disj]
  have hH_sum : (∑ x ∈ H, chg G F a x) ≤ 4 * H.card := by
    calc
      (∑ x ∈ H, chg G F a x) ≤ ∑ _x ∈ H, (4 : ℕ) :=
        Finset.sum_le_sum fun x hx => (hX_prop x (filter_subset _ X hx)).2.2
      _ = 4 * H.card := by simp [Nat.mul_comm]
  have hL_sum : (∑ x ∈ L, chg G F a x) = L.card := by
    calc
      (∑ x ∈ L, chg G F a x) = ∑ _x ∈ L, (1 : ℕ) :=
        Finset.sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = L.card := by simp
  change (∑ x ∈ H, chg G F a x) + (∑ x ∈ L, chg G F a x) ≤ 4 * r
  omega

private theorem anchored_release_bound {n : ℕ} {G : SimpleGraph (Fin n)}
    (hG : G.CliqueFree 4) {B F : Finset (Fin n)} (hF : FreeSet G F) (hBF : B ⊆ F)
    (hFmax : ∀ F', FreeSet G F' → B ⊆ F' → F'.card ≤ F.card)
    {D : ℕ} (hcap : ∀ F', FreeSet G F' → F'.card ≤ D) (ht4 : D - F.card ≤ 4) :
    4 * (n - F.card) + (∑ x ∈ Fᶜ, (wInc G F x - 4)) + (∑ a ∈ F, (F.filter (G.Adj a)).card) ≤
      (∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card)) +
        2 * F.card + 2 * (D - F.card) * B.card := by
  have hins_max : ∀ x ∉ F, ¬ FreeSet G (insert x F) := by
    intro x hx hins
    have hle := hFmax (insert x F) hins (hBF.trans (subset_insert x F))
    rw [card_insert_of_notMem hx] at hle
    omega
  have hsum_out :
      8 * Fᶜ.card + 2 * (∑ x ∈ Fᶜ, (wInc G F x - 4)) ≤
        2 * (∑ x ∈ Fᶜ, wInc G F x) + ∑ x ∈ Fᶜ, ∑ a ∈ F, chg G F a x := by
    calc
      8 * Fᶜ.card + 2 * (∑ x ∈ Fᶜ, (wInc G F x - 4))
          = ∑ x ∈ Fᶜ, (8 + 2 * (wInc G F x - 4)) := by
            simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
      _ ≤ ∑ x ∈ Fᶜ, (2 * wInc G F x + ∑ a ∈ F, chg G F a x) :=
            Finset.sum_le_sum fun x hx => chg_sum_outsider hF hins_max (mem_compl.mp hx)
      _ = 2 * (∑ x ∈ Fᶜ, wInc G F x) + ∑ x ∈ Fᶜ, ∑ a ∈ F, chg G F a x := by
            simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hsum_chg : (∑ x ∈ Fᶜ, ∑ a ∈ F, chg G F a x) ≤ 4 * F.card + 4 * (D - F.card) * B.card := by
    rw [Finset.sum_comm]
    calc
      (∑ a ∈ F, ∑ x ∈ Fᶜ, chg G F a x)
          ≤ ∑ a ∈ F, (4 * (if a ∈ B then 1 + (D - F.card) else 1)) :=
            Finset.sum_le_sum fun a ha => row_chg_le hG hF hBF hFmax hcap ht4 ha
      _ = ∑ a ∈ F, (4 + if a ∈ B then 4 * (D - F.card) else 0) := by
            apply Finset.sum_congr rfl; intro a _; split_ifs <;> ring
      _ = 4 * F.card + ∑ a ∈ F.filter (· ∈ B), (4 * (D - F.card)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_filter]; simp [Nat.mul_comm]
      _ = 4 * F.card + 4 * (D - F.card) * B.card := by
            have heq : F.filter (· ∈ B) = B := by
              ext a; simp only [mem_filter]; exact ⟨fun h => h.2, fun h => ⟨hBF h, h⟩⟩
            rw [heq]; simp [Nat.mul_comm]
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
    congr 1; ext y; simp only [mem_union, mem_filter, mem_compl, mem_univ, true_and]; tauto
  have hlone_dc :
      (∑ x ∈ Fᶜ, (F.filter (Lone G x)).card) = ∑ a ∈ F, (univ.filter (Lone G a)).card := by
    rw [sum_filter_counts (Lone G) (fun _ _ => ⟨lone_symm, lone_symm⟩) Fᶜ F]
    apply Finset.sum_congr rfl
    intro a ha
    congr 1; ext y; simp only [mem_filter, mem_compl, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨fun hyF => hF.1 a ha y hyF h, h⟩⟩
  have hW : (∑ x ∈ Fᶜ, wInc G F x) + (∑ a ∈ F, (F.filter (G.Adj a)).card) =
      ∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card) := by
    have h1 : (∑ x ∈ Fᶜ, wInc G F x) =
        (∑ x ∈ Fᶜ, (F.filter (G.Adj x)).card) + ∑ x ∈ Fᶜ, (F.filter (Lone G x)).card :=
      Finset.sum_add_distrib
    rw [h1, Finset.sum_add_distrib]
    omega
  have hcard : Fᶜ.card = n - F.card := by rw [Finset.card_compl, Fintype.card_fin]
  have h2t : 4 * (D - F.card) * B.card = 2 * (2 * (D - F.card) * B.card) := by ring
  omega

private theorem sum_common_eq_six_triangles {n : ℕ} (C : SimpleGraph (Fin n)) :
    (∑ v : Fin n, ∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) =
      6 * (C.cliqueFinset 3).card := by
  let S : Finset (Fin n × Fin n × Fin n) :=
    univ.filter (fun p => C.Adj p.1 p.2.1 ∧ C.Adj p.1 p.2.2 ∧ C.Adj p.2.1 p.2.2)
  have hLHS :
      (∑ v : Fin n, ∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) =
        S.card := by
    have h1 : S.card = ∑ v : Fin n, ∑ a : Fin n, ∑ b : Fin n,
        if C.Adj v a ∧ C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0 := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type]
    rw [h1]
    apply Finset.sum_congr rfl
    intro v _
    have hfv : (univ.filter (fun a => C.Adj v a)) = C.neighborFinset v := by
      ext a; simp [SimpleGraph.mem_neighborFinset]
    calc
      (∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card)
          = ∑ a ∈ C.neighborFinset v, ∑ b : Fin n,
              if C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl; intro a _
            rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
            congr 1; ext b; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ a : Fin n, if C.Adj v a then
            (∑ b : Fin n, if C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0) else 0 := by
            rw [← hfv, Finset.sum_filter]
      _ = ∑ a : Fin n, ∑ b : Fin n,
            if C.Adj v a ∧ C.Adj v b ∧ C.Adj a b then (1 : ℕ) else 0 := by
            apply Finset.sum_congr rfl; intro a _
            by_cases hva : C.Adj v a <;> simp [hva]
  have hRHS : S.card = 6 * (C.cliqueFinset 3).card := by
    let f : Fin n × Fin n × Fin n → Finset (Fin n) := fun p => {p.1, p.2.1, p.2.2}
    have hmaps : ∀ p ∈ S, f p ∈ C.cliqueFinset 3 := by
      intro p hp
      obtain ⟨h1, h2, h3⟩ := (mem_filter.mp hp).2
      rw [SimpleGraph.mem_cliqueFinset_iff]
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [f, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact h1
        · exact h2
        · exact h1.symm
        · exact (hxy rfl).elim
        · exact h3
        · exact h2.symm
        · exact h3.symm
        · exact (hxy rfl).elim
      · dsimp [f]
        rw [card_insert_of_notMem (by simp [h1.ne, h2.ne]),
            card_insert_of_notMem (by simp [h3.ne]), card_singleton]
    have hfib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hfib]
    calc
      (∑ t ∈ C.cliqueFinset 3, (S.filter (fun p => f p = t)).card)
          = ∑ _t ∈ C.cliqueFinset 3, (6 : ℕ) := by
            apply Finset.sum_congr rfl
            intro t ht
            obtain ⟨htcl, ht3⟩ := SimpleGraph.mem_cliqueFinset_iff.mp ht
            obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht3
            have h1 : C.Adj x y := htcl (by simp) (by simp) hxy
            have h2 : C.Adj x z := htcl (by simp) (by simp) hxz
            have h3 : C.Adj y z := htcl (by simp) (by simp) hyz
            have heq : S.filter (fun p => f p = {x, y, z}) =
                {(x, y, z), (x, z, y), (y, x, z), (y, z, x), (z, x, y), (z, y, x)} := by
              ext ⟨u, v, w⟩
              simp only [S, f, mem_filter, mem_univ, true_and, mem_insert, mem_singleton,
                Prod.mk.injEq]
              constructor
              · rintro ⟨⟨huv, huw, hvw⟩, hset⟩
                have hu : u ∈ ({x, y, z} : Finset (Fin n)) := hset ▸ by simp
                have hv : v ∈ ({x, y, z} : Finset (Fin n)) := hset ▸ by simp
                have hw : w ∈ ({x, y, z} : Finset (Fin n)) := hset ▸ by simp
                simp only [mem_insert, mem_singleton] at hu hv hw
                rcases hu with rfl | rfl | rfl <;>
                  rcases hv with rfl | rfl | rfl <;>
                  rcases hw with rfl | rfl | rfl <;>
                  first
                  | exact (huv.ne rfl).elim
                  | exact (huw.ne rfl).elim
                  | exact (hvw.ne rfl).elim
                  | simp
              · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
                · exact ⟨⟨h1, h2, h3⟩, rfl⟩
                · refine ⟨⟨h2, h1, h3.symm⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h1.symm, h3, h2⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h3, h1.symm, h2.symm⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h2.symm, h3.symm, h1⟩, ?_⟩; ext t; simp; tauto
                · refine ⟨⟨h3.symm, h2.symm, h1.symm⟩, ?_⟩; ext t; simp; tauto
            rw [heq]
            rw [card_insert_of_notMem (by simp [hxy, hxz, hyz]),
                card_insert_of_notMem (by simp [hxy, hxz, hyz]),
                card_insert_of_notMem (by simp [hxy, hxz, hyz, hxz.symm, hyz.symm]),
                card_insert_of_notMem (by simp [hxy, hyz, hyz.symm]),
                card_insert_of_notMem (by simp [hxy]),
                card_singleton]
      _ = 6 * (C.cliqueFinset 3).card := by simp [Nat.mul_comm]
  rw [hLHS, hRHS]

private theorem core_moment_bound {n : ℕ} (G C : SimpleGraph (Fin n))
    (hG : G.CliqueFree 4) (hCG : C ≤ G)
    (hno : ∀ U : Finset (Fin n), (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12)
    (hdeg : ∀ v, G.degree v ≤ 12)
    (hCdens : C.edgeFinset.card ≤ (C.cliqueFinset 3).card)
    (hCdeg : ∀ v, 0 < C.degree v → 8 ≤ C.degree v)
    (hCbad : ¬ ∃ c, Good C c)
    (hCdel : ∀ e ∈ C.edgeSet, ∃ c, Good (C.deleteEdges {e}) c) :
    let A := univ.filter (fun v : Fin n => 0 < C.degree v)
    4 * n * A.card + ∑ v ∈ A, (C.degree v * (C.degree v + 2) +
      2 * (C.degree v - 1) * (12 - G.degree v)) ≤ 340 * A.card := by
  intro A
  have hcap : ∀ F : Finset (Fin n), FreeSet G F → F.card ≤ 12 :=
    fun F hF => hno F (free_no_bigMaxClique hF)
  have hCtri : ∀ a b : Fin n, C.Adj a b → ∃ w : Fin n, C.Adj a w ∧ C.Adj b w :=
    fun a b hab => single_common hCbad hCdel hab
  have hCnotLone : ∀ a b : Fin n, C.Adj a b → ¬ Lone G a b := by
    intro a b hab hl
    obtain ⟨w, haw, hbw⟩ := hCtri a b hab
    exact hl.2 ⟨w, hCG haw, hCG hbw⟩
  have hdeg_eq : ∀ v : Fin n, (univ.filter (G.Adj v)).card = G.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  have hCdeg_eq : ∀ v : Fin n, (univ.filter (C.Adj v)).card = C.degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset]
  have hper_v : ∀ v ∈ A,
      (4 * n + 24) + (∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) +
        (∑ a ∈ C.neighborFinset v, (C.degree a + 2 * (12 - G.degree a))) ≤
        364 + C.degree v + 2 * (12 - G.degree v) := by
    intro v hvA
    have hvpos : 0 < C.degree v := (mem_filter.mp hvA).2
    have hcv8 : 8 ≤ C.degree v := hCdeg v hvpos
    have hdv12 : G.degree v ≤ 12 := hdeg v
    let B := univ.filter (G.Adj v)
    have hB_free : FreeSet G B := free_neighbors hG v
    have hB_card : B.card = G.degree v := hdeg_eq v
    let cands := (univ : Finset (Fin n)).powerset.filter (fun S => FreeSet G S ∧ B ⊆ S)
    have hcands : cands.Nonempty :=
      ⟨B, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hB_free, Subset.refl _⟩⟩
    obtain ⟨F, hFm, hFmax⟩ := Finset.exists_max_image cands Finset.card hcands
    obtain ⟨hF, hBF⟩ := (mem_filter.mp hFm).2
    have hFmax' : ∀ F', FreeSet G F' → B ⊆ F' → F'.card ≤ F.card :=
      fun F' hF' hBF' => hFmax F' (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hF', hBF'⟩)
    have hF_le : F.card ≤ 12 := hcap F hF
    have hF_le_n : F.card ≤ n := by simpa using Finset.card_le_univ F
    have hCsubB : C.neighborFinset v ⊆ B := fun a ha =>
      mem_filter.mpr ⟨mem_univ a, hCG ((C.mem_neighborFinset v a).mp ha)⟩
    have hC_le_B : C.degree v ≤ B.card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact card_le_card hCsubB
    have hB_le_F : B.card ≤ F.card := card_le_card hBF
    have ht4 : 12 - F.card ≤ 4 := by omega
    have hrel := anchored_release_bound hG hF hBF hFmax' hcap ht4
    have hv_not_F : v ∉ F := by
      intro hvF
      have hne : (C.neighborFinset v).Nonempty := by
        rw [← Finset.card_pos, SimpleGraph.card_neighborFinset_eq_degree]; exact hvpos
      obtain ⟨a, ha⟩ := hne
      have hva : C.Adj v a := (C.mem_neighborFinset v a).mp ha
      obtain ⟨w, hvw, haw⟩ := hCtri v a hva
      have haF : a ∈ F := hBF (hCsubB ha)
      have hwF : w ∈ F := hBF (hCsubB ((C.mem_neighborFinset v w).mpr hvw))
      exact hF.2 v hvF a haF w hwF ⟨hCG hva, hCG hvw, hCG haw⟩
    let g := (univ.filter (Lone G v)).card
    have hw_v : wInc G F v = G.degree v + g := by
      dsimp [wInc, g]
      have h1 : F.filter (G.Adj v) = B := by
        ext u; simp only [B, mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hBF (mem_filter.mpr ⟨mem_univ u, h⟩), h⟩⟩
      have h2 : F.filter (Lone G v) = univ.filter (Lone G v) := by
        ext u; simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨hBF (mem_filter.mpr ⟨mem_univ u, h.1⟩), h⟩⟩
      rw [h1, h2, hB_card]
    have hsur_v : G.degree v + g - 4 ≤ ∑ x ∈ Fᶜ, (wInc G F x - 4) := by
      rw [← hw_v]
      exact Finset.single_le_sum (f := fun x => wInc G F x - 4)
        (fun _ _ => Nat.zero_le _) (mem_compl.mpr hv_not_F)
    have hLv_sub : univ.filter (Lone G v) ⊆ B \ C.neighborFinset v := by
      intro u hu
      have hl := (mem_filter.mp hu).2
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ u, hl.1⟩, fun huC => ?_⟩
      exact hCnotLone v u ((C.mem_neighborFinset v u).mp huC) hl
    have hg_le : g + C.degree v ≤ G.degree v := by
      have h1 := card_le_card hLv_sub
      rw [card_sdiff_of_subset hCsubB, hB_card, SimpleGraph.card_neighborFinset_eq_degree] at h1
      omega
    let T := (B \ C.neighborFinset v) \ univ.filter (Lone G v)
    have hT_card : T.card = G.degree v - C.degree v - g := by
      rw [card_sdiff_of_subset hLv_sub, card_sdiff_of_subset hCsubB,
          hB_card, SimpleGraph.card_neighborFinset_eq_degree]
    have hC_F : C.neighborFinset v ⊆ F := hCsubB.trans hBF
    have hT_F : T ⊆ F := ((sdiff_subset).trans (sdiff_subset)).trans hBF
    have hCT_disj : Disjoint (C.neighborFinset v) T :=
      Finset.disjoint_left.mpr fun u huC huT =>
        (mem_sdiff.mp (mem_sdiff.mp huT).1).2 huC
    have hCT_sub : C.neighborFinset v ∪ T ⊆ F := union_subset hC_F hT_F
    have hrow_all : ∀ u ∈ F, (univ.filter (G.Adj u)).card + (univ.filter (Lone G u)).card ≤ 24 := by
      intro u _
      have h1 : (univ.filter (G.Adj u)).card ≤ 12 := by rw [hdeg_eq]; exact hdeg u
      have h2 : (univ.filter (Lone G u)).card ≤ (univ.filter (G.Adj u)).card :=
        card_le_card (fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩)
      omega
    have hrow_C : ∀ a ∈ C.neighborFinset v,
        (univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card +
          (C.degree a + 2 * (12 - G.degree a)) ≤ 24 := by
      intro a _
      have hdis : Disjoint (univ.filter (Lone G a)) (univ.filter (C.Adj a)) :=
        Finset.disjoint_left.mpr fun y hyL hyC =>
          hCnotLone a y (mem_filter.mp hyC).2 (mem_filter.mp hyL).2
      have hsub : univ.filter (Lone G a) ∪ univ.filter (C.Adj a) ⊆ univ.filter (G.Adj a) :=
        union_subset
          (fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩)
          (fun y hy => mem_filter.mpr ⟨mem_univ y, hCG (mem_filter.mp hy).2⟩)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdis, hdeg_eq, hCdeg_eq] at hle
      have hd12 := hdeg a
      rw [hdeg_eq]
      omega
    have hrow_T : ∀ b ∈ T,
        (univ.filter (G.Adj b)).card + (univ.filter (Lone G b)).card + 2 ≤ 24 := by
      intro b hb
      have hbB : b ∈ B := (mem_sdiff.mp (mem_sdiff.mp hb).1).1
      have hvb : G.Adj v b := (mem_filter.mp hbB).2
      have hnl : ¬ Lone G v b := fun hl => (mem_sdiff.mp hb).2 (mem_filter.mpr ⟨mem_univ b, hl⟩)
      have hex : ∃ u, G.Adj v u ∧ G.Adj b u := by
        by_contra hno'
        exact hnl ⟨hvb, hno'⟩
      obtain ⟨u, hvu, hbu⟩ := hex
      have hnl_bv : ¬ Lone G b v := fun hl => hl.2 ⟨u, hbu, hvu⟩
      have hnl_bu : ¬ Lone G b u := fun hl => hl.2 ⟨v, hvb.symm, hvu.symm⟩
      have hdis : Disjoint (univ.filter (Lone G b)) ({v, u} : Finset (Fin n)) :=
        Finset.disjoint_left.mpr fun y hyL hyP => by
          rcases mem_insert.mp hyP with hy | hy
          · rw [hy] at hyL; exact hnl_bv (mem_filter.mp hyL).2
          · rw [mem_singleton.mp hy] at hyL; exact hnl_bu (mem_filter.mp hyL).2
      have hsub : univ.filter (Lone G b) ∪ ({v, u} : Finset (Fin n)) ⊆ univ.filter (G.Adj b) :=
        union_subset
          (fun y hy => mem_filter.mpr ⟨mem_univ y, (mem_filter.mp hy).2.1⟩)
          (fun y hy => by
            rcases mem_insert.mp hy with hy | hy
            · rw [hy]; exact mem_filter.mpr ⟨mem_univ v, hvb.symm⟩
            · rw [mem_singleton.mp hy]; exact mem_filter.mpr ⟨mem_univ u, hbu⟩)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hdis, card_pair hvu.ne, hdeg_eq] at hle
      have hd12 := hdeg b
      rw [hdeg_eq]
      omega
    have hsum_dl :
        (∑ a ∈ F, ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card)) +
          (∑ a ∈ C.neighborFinset v, (C.degree a + 2 * (12 - G.degree a))) + 2 * T.card ≤
            24 * F.card := by
      have hsplit1 := Finset.sum_sdiff hCT_sub
        (f := fun a => (univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card)
      have hrest : (∑ a ∈ F \ (C.neighborFinset v ∪ T),
          ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card)) ≤
          24 * (F \ (C.neighborFinset v ∪ T)).card := by
        calc
          _ ≤ ∑ _a ∈ F \ (C.neighborFinset v ∪ T), (24 : ℕ) :=
            Finset.sum_le_sum fun u hu => hrow_all u (sdiff_subset hu)
          _ = 24 * (F \ (C.neighborFinset v ∪ T)).card := by simp [Nat.mul_comm]
      have hCsum : (∑ a ∈ C.neighborFinset v,
          ((univ.filter (G.Adj a)).card + (univ.filter (Lone G a)).card)) +
          (∑ a ∈ C.neighborFinset v, (C.degree a + 2 * (12 - G.degree a))) ≤
          24 * (C.neighborFinset v).card := by
        rw [← Finset.sum_add_distrib]
        calc
          _ ≤ ∑ _a ∈ C.neighborFinset v, (24 : ℕ) := Finset.sum_le_sum hrow_C
          _ = 24 * (C.neighborFinset v).card := by simp [Nat.mul_comm]
      have hTsum : (∑ b ∈ T, ((univ.filter (G.Adj b)).card + (univ.filter (Lone G b)).card)) +
          2 * T.card ≤ 24 * T.card := by
        have h2 : 2 * T.card = ∑ _b ∈ T, (2 : ℕ) := by simp [Nat.mul_comm]
        rw [h2, ← Finset.sum_add_distrib]
        calc
          _ ≤ ∑ _b ∈ T, (24 : ℕ) := Finset.sum_le_sum hrow_T
          _ = 24 * T.card := by simp [Nat.mul_comm]
      rw [← hsplit1, Finset.sum_union hCT_disj]
      have hcards : (F \ (C.neighborFinset v ∪ T)).card + (C.neighborFinset v).card + T.card = F.card := by
        have h1 := Finset.card_sdiff_add_card_eq_card hCT_sub
        rw [card_union_of_disjoint hCT_disj] at h1
        omega
      omega
    have hj_le :
        (∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) ≤
          ∑ a ∈ F, (F.filter (G.Adj a)).card := by
      calc
        (∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card)
            ≤ ∑ a ∈ C.neighborFinset v, (F.filter (G.Adj a)).card := by
              apply Finset.sum_le_sum; intro a _
              apply card_le_card; intro w hw
              rw [mem_inter] at hw
              exact mem_filter.mpr ⟨hC_F hw.1, hCG ((C.mem_neighborFinset a w).mp hw.2)⟩
        _ ≤ ∑ a ∈ F, (F.filter (G.Adj a)).card :=
              Finset.sum_le_sum_of_subset hC_F
    have ht_nonneg : 2 * (12 - F.card) * B.card ≤ 30 * (12 - F.card) := by
      have : 2 * B.card ≤ 30 := by omega
      calc
        2 * (12 - F.card) * B.card = (2 * B.card) * (12 - F.card) := by ring
        _ ≤ 30 * (12 - F.card) := Nat.mul_le_mul_right _ this
    omega
  have hsum_v :
      (4 * n + 24) * A.card +
        (∑ v ∈ A, ∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) +
        (∑ v ∈ A, ∑ a ∈ C.neighborFinset v, (C.degree a + 2 * (12 - G.degree a))) ≤
        364 * A.card + (∑ v ∈ A, C.degree v) + 2 * (∑ v ∈ A, (12 - G.degree v)) := by
    calc
      _ = ∑ v ∈ A, ((4 * n + 24) +
            (∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) +
            (∑ a ∈ C.neighborFinset v, (C.degree a + 2 * (12 - G.degree a)))) := by
          simp [Finset.sum_add_distrib, Nat.mul_comm]
      _ ≤ ∑ v ∈ A, (364 + C.degree v + 2 * (12 - G.degree v)) := Finset.sum_le_sum hper_v
      _ = 364 * A.card + (∑ v ∈ A, C.degree v) + 2 * (∑ v ∈ A, (12 - G.degree v)) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, Nat.mul_comm]
  have hj_total :
      (∑ v ∈ A, ∑ a ∈ C.neighborFinset v, (C.neighborFinset v ∩ C.neighborFinset a).card) =
        6 * (C.cliqueFinset 3).card := by
    rw [← sum_common_eq_six_triangles C]
    apply Finset.sum_subset (subset_univ A)
    intro v _ hvA
    have hv0 : C.degree v = 0 := by
      have : ¬ 0 < C.degree v := fun h => hvA (mem_filter.mpr ⟨mem_univ v, h⟩)
      omega
    have hempty : C.neighborFinset v = ∅ := by
      rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]; exact hv0
    simp [hempty]
  have hdeg_total : (∑ v ∈ A, C.degree v) = 2 * C.edgeFinset.card := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges C]
    apply Finset.sum_subset (subset_univ A)
    intro v _ hvA
    have : ¬ 0 < C.degree v := fun h => hvA (mem_filter.mpr ⟨mem_univ v, h⟩)
    omega
  have hnb_swap :
      (∑ v ∈ A, ∑ a ∈ C.neighborFinset v, (C.degree a + 2 * (12 - G.degree a))) =
        ∑ a ∈ A, C.degree a * (C.degree a + 2 * (12 - G.degree a)) := by
    let w : Fin n → ℕ := fun a => C.degree a + 2 * (12 - G.degree a)
    calc
      (∑ v ∈ A, ∑ a ∈ C.neighborFinset v, w a)
          = ∑ v ∈ univ, ∑ a ∈ C.neighborFinset v, w a := by
            apply Finset.sum_subset (subset_univ A)
            intro v _ hvA
            have hv0 : C.degree v = 0 := by
              have : ¬ 0 < C.degree v := fun h => hvA (mem_filter.mpr ⟨mem_univ v, h⟩)
              omega
            have hempty : C.neighborFinset v = ∅ := by
              rw [← Finset.card_eq_zero, SimpleGraph.card_neighborFinset_eq_degree]; exact hv0
            simp [hempty]
      _ = ∑ v : Fin n, ∑ a : Fin n, if C.Adj v a then w a else 0 := by
            apply Finset.sum_congr rfl; intro v _
            rw [← Finset.sum_filter]
            congr 1; ext a; simp [SimpleGraph.mem_neighborFinset]
      _ = ∑ a : Fin n, ∑ v : Fin n, if C.Adj a v then w a else 0 := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro a _
            apply Finset.sum_congr rfl; intro v _
            rw [C.adj_comm]
      _ = ∑ a : Fin n, C.degree a * w a := by
            apply Finset.sum_congr rfl; intro a _
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hCdeg_eq]
      _ = ∑ a ∈ A, C.degree a * w a := by
            symm
            apply Finset.sum_subset (subset_univ A)
            intro a _ haA
            have ha0 : C.degree a = 0 := by
              have : ¬ 0 < C.degree a := fun h => haA (mem_filter.mpr ⟨mem_univ a, h⟩)
              omega
            simp [ha0]
  have hmoment_id :
      (∑ v ∈ A, (C.degree v * (C.degree v + 2) + 2 * (C.degree v - 1) * (12 - G.degree v))) +
        (∑ v ∈ A, C.degree v) + 2 * (∑ v ∈ A, (12 - G.degree v)) =
        3 * (∑ v ∈ A, C.degree v) + ∑ v ∈ A, C.degree v * (C.degree v + 2 * (12 - G.degree v)) := by
    have hpt : ∀ v ∈ A,
        (C.degree v * (C.degree v + 2) + 2 * (C.degree v - 1) * (12 - G.degree v)) +
          C.degree v + 2 * (12 - G.degree v) =
          3 * C.degree v + C.degree v * (C.degree v + 2 * (12 - G.degree v)) := by
      intro v hvA
      have hc1 : 1 ≤ C.degree v := (mem_filter.mp hvA).2
      have hsub : C.degree v - 1 + 1 = C.degree v := Nat.sub_add_cancel hc1
      nlinarith
    calc
      _ = ∑ v ∈ A, ((C.degree v * (C.degree v + 2) + 2 * (C.degree v - 1) * (12 - G.degree v)) +
            C.degree v + 2 * (12 - G.degree v)) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ v ∈ A, (3 * C.degree v + C.degree v * (C.degree v + 2 * (12 - G.degree v))) :=
          Finset.sum_congr rfl hpt
      _ = 3 * (∑ v ∈ A, C.degree v) + ∑ v ∈ A, C.degree v * (C.degree v + 2 * (12 - G.degree v)) := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]
  have h4n_mul : (4 * n + 24) * A.card = 4 * n * A.card + 24 * A.card := by ring
  omega

end AnchoredMoment

theorem main :
    H1 → H2 → OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  classical
  intro h61nf hfull n hn61 hn64 hH G hG
  by_cases hdeg : ∀ v, G.degree v ≤ 12
  · by_cases hcol : ∃ c, Good G c
    · obtain ⟨c, hc⟩ := hcol
      exact Erdos151.Pack_FullNeighborhood_Threshold13Support_bound_of_good_coloring G c hc
    by_cases hfree : ∃ U : Finset (Fin n),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) ∧ 13 ≤ U.card
    · obtain ⟨U, hU, hcard⟩ := hfree
      simpa [hH] using
        Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G U hcard hU
    have hno : ∀ U : Finset (Fin n),
        (∀ K, G.IsBigMaximalClique K → ¬ K ⊆ U) → U.card ≤ 12 := by
      intro U hU
      by_contra! hcard
      exact hfree ⟨U, hU, hcard⟩
    obtain ⟨C, hCG, hCedge, _, _, hCdens, hCdeg, hCbad, hCdel⟩ :=
      Erdos151.Pack_FullNeighborhood_Threshold13Support_core_with_two_triangles
        Erdos151.Pack_FullNeighborhood_Threshold13Support_certified_link7 G hG hcol
    have hmom := core_moment_bound G C hG hCG hno hdeg hCdens hCdeg hCbad hCdel
    exfalso
    by_cases hall : ∀ v, 0 < C.degree v → G.degree v < 12
    · by_cases hn61eq : n = 61
      · subst hn61eq
        exact h61nf G C hG hCG hno hdeg hCedge hCdens hCdeg hCbad hCdel hall hmom
      · have hn62 : 62 ≤ n := by omega
        let A := univ.filter (fun v : Fin n => 0 < C.degree v)
        have hA_pos : 1 ≤ A.card := by
          obtain ⟨u, v, huv⟩ := hCedge
          apply Finset.card_pos.mpr
          refine ⟨u, mem_filter.mpr ⟨mem_univ u, ?_⟩⟩
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_pos.mpr ⟨v, (C.mem_neighborFinset u v).mpr huv⟩
        have hlb : 94 * A.card ≤
            ∑ v ∈ A, (C.degree v * (C.degree v + 2) + 2 * (C.degree v - 1) * (12 - G.degree v)) := by
          calc
            94 * A.card = ∑ _v ∈ A, (94 : ℕ) := by simp [Nat.mul_comm]
            _ ≤ ∑ v ∈ A, (C.degree v * (C.degree v + 2) + 2 * (C.degree v - 1) * (12 - G.degree v)) := by
              apply Finset.sum_le_sum
              intro v hvA
              have hvpos : 0 < C.degree v := (mem_filter.mp hvA).2
              have hc : 8 ≤ C.degree v := hCdeg v hvpos
              have hd : G.degree v ≤ 11 := by have := hall v hvpos; omega
              have hs : 1 ≤ 12 - G.degree v := by omega
              have hsub : C.degree v - 1 + 1 = C.degree v := Nat.sub_add_cancel (by omega)
              nlinarith
        have h4n_lb : 248 * A.card ≤ 4 * n * A.card :=
          Nat.mul_le_mul_right A.card (by omega)
        change 4 * n * A.card +
          ∑ v ∈ A, (C.degree v * (C.degree v + 2) + 2 * (C.degree v - 1) * (12 - G.degree v)) ≤
          340 * A.card at hmom
        omega
    · push Not at hall
      obtain ⟨v, hvpos, hvfull⟩ := hall
      have hv12 : G.degree v = 12 := by have := hdeg v; omega
      exact hfull n hn61 hn64 G C hG hCG hno hdeg hCedge hCdens hCdeg hCbad hCdel ⟨v, hvpos, hv12⟩ hmom
  · push Not at hdeg
    obtain ⟨v, hv⟩ := hdeg
    have hcard : 13 ≤ (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree]
      omega
    simpa [hH] using
      Erdos151.Pack_FullNeighborhood_Threshold13Support_transversal_le_of_free G
        (G.neighborFinset v) hcard
        (Erdos151.Pack_FullNeighborhood_Threshold13Support_free_of_neighbor_subset
          (fun u hu => (G.mem_neighborFinset v u).mp hu))

end OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
