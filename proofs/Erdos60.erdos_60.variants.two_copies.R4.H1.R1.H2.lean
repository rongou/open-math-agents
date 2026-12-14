import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Operations

-- Credit: @aleph-rho
-- Reuses `OMA.FriendshipBound` (by @sashaMSU, commit 4f790aba58, from
-- `proofs/Erdos60.erdos_60.variants.two_copies.R4.H2.R1.H2.lean`) and `deletion_bound`
-- (from `reductions/Erdos60.erdos_60.variants.two_copies.R4.H1.R1.lean`, which uses PR #235515).

/-
Proof of `OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1.H2`:
Deleting `b` removes two edges and reduces every off-diagonal common-neighbor count to at most `1`.
Combined with the hypothesis that every non-`b` pair retains at least one common neighbor in
`D = G.deleteIncidenceSet b`, `D` satisfies the exact friendship condition on `V \ {b}`.
Then `OMA.FriendshipBound.solve` yields a `C₄`-free graph `F` with at least `|E(D)| + 2 ≥ |E(G)|`
edges for all sufficiently large `n`.
-/

namespace Erdos60R4H1R1H2

open SimpleGraph Finset Filter Function
open scoped BigOperators

private theorem common_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    ((G.neighborFinset u).filter (G.Adj v)).card = Fintype.card (G.commonNeighbors u v) :=
  (Fintype.card_of_finset' ((G.neighborFinset u).filter (G.Adj v))
    (fun x => by simp [SimpleGraph.mem_commonNeighbors])).symm

private theorem square_entry {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [Semiring R]
    (hone : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) = 1) (u v : V) :
    (G.adjMatrix R * G.adjMatrix R) u v = if u = v then (G.degree u : R) else 1 := by
  by_cases huv : u = v
  · subst v
    rw [if_pos rfl, adjMatrix_mul_self_apply_self]
  · rw [if_neg huv, adjMatrix_mul_apply]
    simp only [adjMatrix_apply]
    have he (x : V) : G.Adj x v = G.Adj v x := propext (G.adj_comm x v)
    simp only [he, Finset.sum_boole]
    rw [common_card_filter G, hone u v huv, Nat.cast_one]

private theorem degree_eq_of_not_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hone : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) = 1)
    {u v : V} (hn : ¬ G.Adj u v) : G.degree u = G.degree v := by
  let A := G.adjMatrix ℕ
  have hr : (A * (A * A)) u v = G.degree u := by
    change (G.adjMatrix ℕ * (A * A)) u v = _
    rw [adjMatrix_mul_apply]
    calc
      _ = ∑ _w ∈ G.neighborFinset u, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro w hw
        have ha : G.Adj u w := (mem_neighborFinset G u w).mp hw
        have hne : w ≠ v := fun h => hn (h ▸ ha)
        exact (square_entry (R := ℕ) G hone w v).trans (if_neg hne)
      _ = _ := by simp
  have hc : ((A * A) * A) u v = G.degree v := by
    change ((A * A) * G.adjMatrix ℕ) u v = _
    rw [mul_adjMatrix_apply]
    calc
      _ = ∑ _w ∈ G.neighborFinset v, (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro w hw
        have ha : G.Adj v w := (mem_neighborFinset G v w).mp hw
        have hne : u ≠ w := fun h => hn (h.symm ▸ ha.symm)
        exact (square_entry (R := ℕ) G hone u w).trans (if_neg hne)
      _ = _ := by simp
  rw [Matrix.mul_assoc, hr] at hc
  exact hc

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/da526503d3f38c235460633ca3602316c2babba/proofs/Erdos552.erdos_552.parts.ii.R1.H1.lean#L190-L233 (via LTS Wiki)
-- The modular trace argument is adapted from OMA.Helpers.no_friendship. The vertex count
-- modulo p here follows from J² = J, using A² = A J = J.
private theorem degree_le_two_of_regular {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] {d : ℕ}
    (hreg : ∀ v, G.degree v = d)
    (hone : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) = 1) :
    d ≤ 2 := by
  by_contra! hd
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show d - 1 ≠ 1 by omega)
  have : Fact p.Prime := ⟨hp⟩
  let A := G.adjMatrix (ZMod p)
  let J : Matrix V V (ZMod p) := Matrix.of fun _ _ => 1
  have hd1 : ((d - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  have hdeq : (d : ZMod p) = 1 := by
    have h : d = d - 1 + 1 := by omega
    rw [h, Nat.cast_add, hd1, Nat.cast_one, zero_add]
  have hAA : A * A = J := by
    ext i j
    rw [square_entry G hone, hreg, hdeq]
    simp [J]
  have hAJ : A * J = J := by
    ext i j
    change (G.adjMatrix (ZMod p) * J) i j = J i j
    rw [adjMatrix_mul_apply]
    simp [J, hreg, hdeq]
  have hJJ : J * J = J := by
    calc
      J * J = (A * A) * J := congrArg (· * J) hAA.symm
      _ = A * (A * J) := Matrix.mul_assoc _ _ _
      _ = J := by rw [hAJ, hAJ]
  have hcard : (Fintype.card V : ZMod p) = 1 := by
    let x : V := Classical.choice inferInstance
    have entry := congrArg (fun M : Matrix V V (ZMod p) => M x x) hJJ
    simpa [J, Matrix.mul_apply] using entry
  have hpow : ∀ k : ℕ, A ^ (k + 2) = J := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_two, hAA]
    | succ k ih => rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ', ih, hAJ]
  have htr : Matrix.trace (A ^ p) = 0 := by
    rw [ZMod.trace_pow_card, trace_adjMatrix, zero_pow hp.ne_zero]
  have hAp := hpow (p - 2)
  rw [show p - 2 + 2 = p by have := hp.two_le; omega] at hAp
  rw [hAp] at htr
  have htrace : Matrix.trace J = 1 := by simpa [J, Matrix.trace] using hcard
  exact one_ne_zero (htrace.symm.trans htr)

private theorem edge_bound {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Nonempty V]
    (hone : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) = 1) :
    2 * G.edgeFinset.card ≤ 3 * Fintype.card V := by
  classical
  rw [← sum_degrees_eq_twice_card_edges]
  by_cases h : ∀ u v, G.degree u = G.degree v
  · let x : V := Classical.choice inferInstance
    have hd := degree_le_two_of_regular G (fun v => h v x) hone
    calc
      _ ≤ ∑ _v : V, (3 : ℕ) :=
        Finset.sum_le_sum (fun v _ => (h v x).trans_le (hd.trans (by decide)))
      _ = _ := by simp [Nat.mul_comm]
  · push Not at h
    obtain ⟨u, v, huv⟩ := h
    have huniv : ∃ c : V, ∀ w, w ≠ c → G.Adj c w := by
      by_contra! hnone
      obtain ⟨u', huu', hnu⟩ := hnone u
      obtain ⟨v', hvv', hnv⟩ := hnone v
      have hud := degree_eq_of_not_adj G hone hnu
      have hvd := degree_eq_of_not_adj G hone hnv
      have hadj {x y : V} (hxy : G.degree x ≠ G.degree y) : G.Adj x y := by
        by_contra hn
        exact hxy (degree_eq_of_not_adj G hone hn)
      let a : G.commonNeighbors u u' := ⟨v, hadj huv, hadj (hud ▸ huv)⟩
      let b : G.commonNeighbors u u' :=
        ⟨v', hadj (hvd ▸ huv), hadj (hud ▸ hvd ▸ huv)⟩
      have hs := Fintype.card_le_one_iff.mp
        ((hone u u' huu'.symm).le) a b
      exact hvv' (congrArg Subtype.val hs).symm
    obtain ⟨c, hc⟩ := huniv
    have hdeg (w : V) (hw : w ≠ c) : G.degree w = 2 := by
      have hmem : c ∈ G.neighborFinset w := (mem_neighborFinset G w c).mpr (hc w hw).symm
      have he :
          (G.neighborFinset w).erase c = (G.neighborFinset w).filter (G.Adj c) := by
        ext t
        simp only [mem_erase, mem_filter, mem_neighborFinset]
        exact ⟨fun h => ⟨h.2, hc t h.1⟩, fun h => ⟨h.2.ne.symm, h.1⟩⟩
      have hc' := congrArg Finset.card he
      simp only [card_erase_of_mem hmem, card_neighborFinset_eq_degree,
        common_card_filter G, hone w c hw] at hc'
      omega
    have hrest : ∑ w ∈ (univ : Finset V).erase c, G.degree w ≤ 2 * Fintype.card V := by
      calc
        _ = ∑ _w ∈ (univ : Finset V).erase c, (2 : ℕ) :=
          Finset.sum_congr rfl (fun w hw => hdeg w (mem_erase.mp hw).1)
        _ ≤ _ := by
          simp only [sum_const, nsmul_eq_mul, Nat.mul_comm 2]
          exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
    have hdc := G.degree_lt_card_verts c
    have hpart := Finset.sum_erase_add (univ : Finset V) (fun w => G.degree w) (mem_univ c)
    omega

private theorem free_of_unique_common {W : Type*} (F : SimpleGraph W)
    (h : ∀ {a b x y : W}, a ≠ b → F.Adj a x → F.Adj b x → F.Adj a y → F.Adj b y → x = y) :
    (cycleGraph 4).Free F := by
  rintro ⟨f⟩
  have ha := f.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide)
  have hb := f.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide)
  have hc := f.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide)
  have hd := f.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide)
  exact (by decide : (1 : Fin 4) ≠ 3)
    (f.injective (h (f.injective.ne (by decide : (0 : Fin 4) ≠ 2)) ha hb hc hd))

private def point (x : Fin 13) : ℕ × ℕ × ℕ :=
  if x.val < 9 then (1, x.val / 3, x.val % 3)
  else if x.val < 12 then (0, 1, x.val - 9)
  else (0, 0, 1)

private def dot (p q : ℕ × ℕ × ℕ) : ℕ :=
  p.1 * q.1 + p.2.1 * q.2.1 + p.2.2 * q.2.2

private def gadget : SimpleGraph (Fin 13) where
  Adj u v := u ≠ v ∧ dot (point u) (point v) % 3 = 0
  symm.symm u v h := ⟨h.1.symm, by simpa only [dot, Nat.mul_comm] using h.2⟩
  loopless.irrefl _ h := h.1 rfl

private instance gadgetDecidable : DecidableRel gadget.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ dot (point u) (point v) % 3 = 0))

private theorem gadget_unique (a b : Fin 13) (hab : a ≠ b) :
    ∀ x y, gadget.Adj a x → gadget.Adj b x → gadget.Adj a y → gadget.Adj b y → x = y := by
  have hc : ∀ u v : Fin 13, u ≠ v →
      Fintype.card (gadget.commonNeighbors u v) ≤ 1 := by decide +kernel
  intro x y hax hbx hay hby
  exact congrArg Subtype.val
    (Fintype.card_le_one_iff.mp (hc a b hab)
      (⟨x, hax, hbx⟩ : gadget.commonNeighbors a b) ⟨y, hay, hby⟩)

private theorem gadget_degree_sum : ∑ v : Fin 13, gadget.degree v = 48 := by
  decide +kernel

private def copies (k : ℕ) : SimpleGraph (Fin k × Fin 13) where
  Adj u v := u.1 = v.1 ∧ gadget.Adj u.2 v.2
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.2.ne rfl

private instance copiesDecidable (k : ℕ) : DecidableRel (copies k).Adj := fun u v =>
  inferInstanceAs (Decidable (u.1 = v.1 ∧ gadget.Adj u.2 v.2))

private theorem copies_unique {k : ℕ} {a b x y : Fin k × Fin 13}
    (hab : a ≠ b) (hax : (copies k).Adj a x) (hbx : (copies k).Adj b x)
    (hay : (copies k).Adj a y) (hby : (copies k).Adj b y) : x = y := by
  have hab₁ : a.1 = b.1 := hax.1.trans hbx.1.symm
  have hab₂ : a.2 ≠ b.2 := fun h => hab (Prod.ext hab₁ h)
  exact Prod.ext (hax.1.symm.trans hay.1) (gadget_unique a.2 b.2 hab₂ _ _ hax.2 hbx.2 hay.2 hby.2)

private theorem copies_edge_count (k : ℕ) : (copies k).edgeFinset.card = k * 24 := by
  have hdeg (u : Fin k × Fin 13) : (copies k).degree u = gadget.degree u.2 := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
    exact Fintype.card_congr
      { toFun := fun v => ⟨v.val.2, v.property.2⟩
        invFun := fun v => ⟨(u.1, v.val), rfl, v.property⟩
        left_inv := fun v => Subtype.ext (Prod.ext v.property.1 rfl)
        right_inv := fun _ => rfl }
  have hs := sum_degrees_eq_twice_card_edges (copies k)
  simp_rw [hdeg] at hs
  rw [← Finset.univ_product_univ, Finset.sum_product] at hs
  simp only [gadget_degree_sum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

private theorem map_unique {U W : Type*} (F : SimpleGraph U) (e : U ↪ W)
    (h : ∀ {a b x y : U}, a ≠ b → F.Adj a x → F.Adj b x → F.Adj a y → F.Adj b y → x = y)
    {a b x y : W} (hab : a ≠ b) (hax : (F.map e).Adj a x) (hbx : (F.map e).Adj b x)
    (hay : (F.map e).Adj a y) (hby : (F.map e).Adj b y) : x = y := by
  obtain ⟨a', x', hax', rfl, rfl⟩ := (map_adj e F _ _).mp hax
  obtain ⟨b', x'', hbx', rfl, hx⟩ := (map_adj e F _ _).mp hbx
  obtain ⟨a'', y', hay', ha, rfl⟩ := (map_adj e F _ _).mp hay
  cases e.injective hx
  cases e.injective ha
  have hby' := (map_adj_apply (f := e)).mp hby
  exact congrArg e (h (fun he => hab (congrArg e he)) hax' hbx' hay' hby')

private theorem edge_bound_isolated {n : ℕ} (hn : 65 ≤ n) (D : SimpleGraph (Fin n))
    [DecidableRel D.Adj] {b : Fin n} (hb : ∀ z, ¬ D.Adj b z)
    (hone : ∀ u v, u ≠ b → v ≠ b → u ≠ v → Fintype.card (D.commonNeighbors u v) = 1) :
    2 * D.edgeSet.ncard ≤ 3 * n := by
  classical
  let S : Set (Fin n) := {v | v ≠ b}
  let H := D.induce S
  let e : S ↪ Fin n := Function.Embedding.subtype _
  have : Nonempty S := by
    let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    by_cases h : x = b
    · exact ⟨⟨y, fun hy => (by decide : (1 : ℕ) ≠ 0)
          (congrArg Fin.val (hy.trans h.symm))⟩⟩
    · exact ⟨⟨x, h⟩⟩
  have hH (u v : S) (huv : u ≠ v) : Fintype.card (H.commonNeighbors u v) = 1 := by
    let f : H.commonNeighbors u v ≃ D.commonNeighbors u.val v.val :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, fun he => hb u.val (he ▸ x.property.1.symm)⟩, x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact (Fintype.card_congr f).trans
      (hone u.val v.val u.property v.property (fun h => huv (Subtype.ext h)))
  have he : D = H.map e := by
    ext u v
    rw [map_adj]
    constructor
    · intro huv
      exact ⟨⟨u, fun h => hb v (h ▸ huv)⟩, ⟨v, fun h => hb u (h ▸ huv.symm)⟩, huv, rfl, rfl⟩
    · rintro ⟨u', v', h, rfl, rfl⟩
      exact h
  have hs : Fintype.card S ≤ n := by simpa using Fintype.card_le_of_injective e e.injective
  calc
    2 * D.edgeSet.ncard = 2 * H.edgeFinset.card := by
      rw [congrArg (fun G : SimpleGraph (Fin n) => G.edgeSet.ncard) he, Set.ncard_eq_toFinset_card']
      change 2 * (H.map e).edgeFinset.card = _
      rw [card_edgeFinset_map]
    _ ≤ 3 * Fintype.card S := edge_bound H hH
    _ ≤ 3 * n := Nat.mul_le_mul_left _ hs

private theorem friendship_solve :
    ∀ᶠ n : ℕ in atTop, ∀ (D : SimpleGraph (Fin n)) [DecidableRel D.Adj], ∀ b : Fin n,
    (∀ z, ¬ D.Adj b z) →
    (∀ u v, u ≠ b → v ≠ b → u ≠ v → Fintype.card (D.commonNeighbors u v) = 1) →
    ∃ F : SimpleGraph (Fin n), (cycleGraph 4).Free F ∧ D.edgeSet.ncard + 2 ≤ F.edgeSet.ncard := by
  filter_upwards [eventually_ge_atTop (65 : ℕ)] with n hn
  intro D _ b hb hones
  let k := n / 13
  have hle : k * 13 ≤ n := Nat.div_mul_le_self _ _
  let e : Fin k × Fin 13 ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb hle)
  let F := (copies k).map e
  have hF : F.edgeSet.ncard = k * 24 := by
    rw [Set.ncard_eq_toFinset_card']
    change ((copies k).map e).edgeFinset.card = _
    rw [card_edgeFinset_map, copies_edge_count]
  refine ⟨F, free_of_unique_common F (map_unique (copies k) e copies_unique), ?_⟩
  have hD := edge_bound_isolated hn D hb hones
  have hdiv : n % 13 + 13 * k = n := Nat.mod_add_div n 13
  have hrem : n % 13 < 13 := Nat.mod_lt n (by decide)
  rw [hF]
  omega

set_option maxHeartbeats 1500000 in
private theorem deletion_bound {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (bound : ∀ u v, u ≠ v → Fintype.card (G.commonNeighbors u v) ≤ 2)
    (four : (∑ u : V, ∑ v : {v : V // v ≠ u},
      if Fintype.card (G.commonNeighbors u v.1) = 2 then 1 else 0) = 4)
    {a b c : V} (hac : a ≠ c) (hab : G.Adj a b) (hcb : G.Adj c b)
    (hac₂ : Fintype.card (G.commonNeighbors a c) = 2) :
    ∀ u v, u ≠ v → Fintype.card ((G.deleteIncidenceSet b).commonNeighbors u v) ≤ 1 := by
  classical
  let D := G.deleteIncidenceSet b
  let j (u v : V) : D.commonNeighbors u v → G.commonNeighbors u v :=
    fun z => ⟨z.1, G.deleteIncidenceSet_le b z.2.1, G.deleteIncidenceSet_le b z.2.2⟩
  have ji (u v : V) : Injective (j u v) := by
    intro x y he
    exact Subtype.ext (congrArg (fun z : G.commonNeighbors u v => (z : V)) he)
  have decrease : Fintype.card (D.commonNeighbors a c) < 2 := by
    rw [← hac₂]
    apply Fintype.card_lt_of_injective_not_surjective (j a c) (ji a c)
    intro hs
    obtain ⟨z, hz⟩ := hs ⟨b, hab, hcb⟩
    have hz' : z.1 = b := congrArg Subtype.val hz
    exact (deleteIncidenceSet_adj.mp z.2.1).2.2 hz'
  let d (u v : V) := (Fintype.card (D.commonNeighbors u v)).choose 2
  let g (u v : V) := (Fintype.card (G.commonNeighbors u v)).choose 2
  have le (u v : V) : d u v ≤ g u v :=
    Nat.choose_le_choose 2 (Fintype.card_le_of_injective _ (ji u v))
  have lt : d a c < g a c := by
    have hd : d a c = 0 := by
      dsimp [d]
      interval_cases Fintype.card (D.commonNeighbors a c) <;> decide
    rw [hd]
    change 0 < (Fintype.card (G.commonNeighbors a c)).choose 2
    rw [hac₂]
    decide
  have budget : (∑ u : V, ∑ v : {v : V // v ≠ u}, g u v.1) = 4 := by
    rw [← four]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    have h := bound u v.1 v.2.symm
    dsimp [g]
    interval_cases Fintype.card (G.commonNeighbors u v.1) <;> decide
  have small : (∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1) < 4 := by
    rw [← budget]
    apply sum_lt_sum
    · exact fun u _ => sum_le_sum (fun v _ => le u v.1)
    · refine ⟨a, mem_univ a, ?_⟩
      exact sum_lt_sum (fun v _ => le a v.1) ⟨⟨c, hac.symm⟩, mem_univ _, lt⟩
  have hc := OMA.R_Erdos60_erdos_60_variants_two_copies_R4.count_codegrees D
  change 4 * D.copyCount (cycleGraph 4) =
    ∑ u : V, ∑ v : {v : V // v ≠ u}, d u v.1 at hc
  have hz : D.copyCount (cycleGraph 4) = 0 := by omega
  intro u v huv
  change Fintype.card (D.commonNeighbors u v) ≤ 1
  by_contra! h
  have hp : 1 ≤ d u v := Nat.choose_le_choose 2 (show 2 ≤ Fintype.card (D.commonNeighbors u v) by omega)
  have hr : d u v ≤ ∑ t : {t : V // t ≠ u}, d u t.1 :=
    single_le_sum (fun (t : {w : V // w ≠ u}) _ => Nat.zero_le (d u t.1))
      (mem_univ (⟨v, huv.symm⟩ : {t : V // t ≠ u}))
  have hs : (∑ t : {t : V // t ≠ u}, d u t.1) ≤
      ∑ w : V, ∑ t : {t : V // t ≠ w}, d w t.1 := by
    let f (w : V) : ℕ := ∑ t : {t : V // t ≠ w}, d w t.1
    change f u ≤ ∑ w : V, f w
    exact single_le_sum (fun (w : V) _ => Nat.zero_le (f w)) (mem_univ u)
  omega

end Erdos60R4H1R1H2

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1.H2 := by
  filter_upwards [Erdos60R4H1R1H2.friendship_solve] with n hsolve
  intro G inst c bound four _plain a b d had had₂ hab hdb deg full
  classical
  let D := G.deleteIncidenceSet b
  have hb : ∀ z, ¬ D.Adj b z := fun z h => (SimpleGraph.deleteIncidenceSet_adj.mp h).2.1 rfl
  have hle := Erdos60R4H1R1H2.deletion_bound G bound four had hab hdb had₂
  have hones : ∀ u v, u ≠ b → v ≠ b → u ≠ v →
      Fintype.card (D.commonNeighbors u v) = 1 := by
    intro u v hub hvb huv
    obtain ⟨z, hzu, hzv⟩ := full u v hub hvb huv
    have hpos : 0 < Fintype.card (D.commonNeighbors u v) :=
      Fintype.card_pos_iff.mpr ⟨⟨z, hzu, hzv⟩⟩
    exact le_antisymm (hle u v huv) hpos
  obtain ⟨F, hfree, hcard⟩ := hsolve D b hb hones
  have hG_le : G.edgeSet.ncard ≤ D.edgeSet.ncard + 2 := by
    rw [Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
    change G.edgeFinset.card ≤ D.edgeFinset.card + 2
    have hD : D.edgeFinset.card = G.edgeFinset.card - 2 := by
      rw [SimpleGraph.card_edgeFinset_deleteIncidenceSet, deg]
    have h2 : 2 ≤ G.edgeFinset.card := deg ▸ G.degree_le_card_edgeFinset b
    omega
  exact ⟨F, hfree, hG_le.trans hcard⟩
