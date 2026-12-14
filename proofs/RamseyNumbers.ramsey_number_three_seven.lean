import FormalConjectures.Wikipedia.RamseyNumbers
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.FinCases

/-!
# The Ramsey number R(3,7)

Graver and Yackel established this value in 1968. The lower bound uses a
22-vertex graph in Brendan McKay's collection. TheWaler certified that
witness and reduced the upper bound to degrees five and six in PR #937.
For the needed 18-vertex bound, PR #1995 by Pantelis Papageorgiou incorporates
Yordan's (@ysanatomic) formalization in PR #1699, following Cariolaro (2007).

The 17-vertex extremal bound forces degree six. Counting quadrilaterals then
produces a vertex with a sparse non-neighbourhood. Its possible graphs are
classified using certificates checked by the kernel. The incidence proof
adapts Hiphex's PR #3150, and the degree-sum proof adapts TheWaler's PR #2943.


J. E. Graver and J. Yackel, Some Graph Theoretic Results Associated with
Ramsey's Theorem, Journal of Combinatorial Theory 4 (1968), 125–175.
D. Cariolaro, On the Ramsey number R(3,6) (2007).
-/

section RamseyBounds
open RamseyNumbers SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_three_seven_R1

-- A clique search branches on its least vertex, retaining only larger neighbours.
lemma exclude_search {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (k : ℕ)
    (cert : (Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
      (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
      k (List.finRange n)) = false) : G.CliqueFree k := by
  let search := Nat.rec (motive := fun _ => List (Fin n) → Bool) (fun _ => true)
    (fun _ rec vs => vs.any fun v => rec (vs.filter fun w => decide (v < w ∧ G.Adj v w)))
  have found (j : ℕ) (vs : List (Fin n)) (s : Finset (Fin n)) (hs : G.IsNClique j s)
      (hsub : ∀ x ∈ s, x ∈ vs) : search j vs = true := by
    induction j generalizing vs s with
    | zero => rfl
    | succ j ih =>
      have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; omega)
      let v := s.min' hne
      have hv : v ∈ s := s.min'_mem hne
      change (vs.any _) = true
      apply List.any_eq_true.mpr
      refine ⟨v, hsub v hv, ih _ (s.erase v) (hs.erase_of_mem hv) ?_⟩
      intro w hw
      obtain ⟨hne, hw⟩ := Finset.mem_erase.mp hw
      exact List.mem_filter.mpr ⟨hsub w hw, decide_eq_true
        ⟨lt_of_le_of_ne (s.min'_le _ hw) hne.symm, hs.isClique hv hw hne.symm⟩⟩
  intro s hs
  have yes := found k (List.finRange n) s hs (by simp)
  change search k (List.finRange n) = false at cert
  simp_all

-- First 22-vertex graph in Brendan McKay's collection of Ramsey(3,7) graphs.
-- The table lists each vertex's larger neighbours.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
lemma twentytwo_fails : ¬ IsGraphRamsey 22 3 7 := by
  let edge (i j : ℕ) : Bool :=
    match i with
    | 0 => j == 11 || j == 12 || j == 15 || j == 17 || j == 21
    | 1 => j == 10 || j == 13 || j == 14 || j == 20 || j == 21
    | 2 => j == 9 || j == 16 || j == 17 || j == 18 || j == 19
    | 3 => j == 8 || j == 16 || j == 18 || j == 19 || j == 20
    | 4 => j == 7 || j == 11 || j == 13 || j == 17 || j == 19 || j == 21
    | 5 => j == 6 || j == 10 || j == 12 || j == 18 || j == 19 || j == 21
    | 6 => j == 13 || j == 14 || j == 15 || j == 16 || j == 20
    | 7 => j == 12 || j == 14 || j == 15 || j == 18 || j == 20
    | 8 => j == 9 || j == 13 || j == 14 || j == 17 || j == 21
    | 9 => j == 11 || j == 12 || j == 15 || j == 20
    | 10 => j == 11 || j == 15 || j == 16 || j == 17
    | 11 => j == 14 || j == 18
    | 12 => j == 13 || j == 16
    | 13 => j == 18
    | 14 => j == 19
    | 15 => j == 19
    | 16 => j == 21
    | 17 => j == 20
    | _ => false
  let G : SimpleGraph (Fin 22) :=
    { Adj := fun u v => u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true
      symm := ⟨fun {u v} h => ⟨h.1.symm, by simpa only [min_comm v.val u.val, max_comm v.val u.val] using h.2⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let : DecidableRel G.Adj := fun u v =>
    inferInstanceAs (Decidable (u ≠ v ∧ edge (min u.val v.val) (max u.val v.val) = true))
  intro h
  apply h G
  constructor
  · exact exclude_search G 3 (by decide +kernel)
  · exact exclude_search Gᶜ 7 (by decide +kernel)

-- With no triangle and no independent k-set, each vertex has fewer than k neighbours.
lemma degree_lt {n k : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hG : G.CliqueFree 3) (hc : Gᶜ.CliqueFree k) (v : Fin n) : G.degree v < k := by
  by_contra! h
  apply hc.mono h (G.neighborFinset v)
  refine ⟨?_, rfl⟩
  rw [G.coe_neighborFinset, G.isClique_compl]
  exact G.isIndepSet_neighborSet_of_triangleFree hG v

-- An independent k-set among non-neighbours extends to an independent (k+1)-set.
lemma nonneighbors_lt {n k m : ℕ} (hr : IsGraphRamsey m 3 k)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    (hc : Gᶜ.CliqueFree (k + 1)) (v : Fin n) : Gᶜ.degree v < m := by
  classical
  by_contra! h
  obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
    (α := Fin m) (s := Gᶜ.neighborFinset v) (by simpa using h)
  have hv (i : Fin m) : Gᶜ.Adj v (f i) :=
    (Gᶜ.mem_neighborFinset v (f i)).mp (hf ⟨i, rfl⟩)
  let H := G.comap f
  let e : H ↪g G := SimpleGraph.Embedding.comap f G
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  apply hr H
  refine ⟨CliqueFree.comap e.isContained hG, ?_⟩
  intro t ht
  have hs : Gᶜ.IsNClique k (t.map f) := by
    refine ⟨?_, (Finset.card_map _).trans ht.card_eq⟩
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
    exact ec.map_adj_iff.mpr (ht.isClique hi hj (fun he => hxy (congrArg f he)))
  apply hc _ (hs.insert (a := v) ?_)
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
  exact hv i

-- The smaller Ramsey upper bound controls the number of non-neighbours.
def H1 : Prop := IsGraphRamsey 18 3 6

-- Only triangle-free graphs of degrees five and six with a degree-six vertex remain.
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj], G.CliqueFree 3 →
    (∀ v, G.degree v = 5 ∨ G.degree v = 6) → (∃ v, G.degree v = 6) → ¬ Gᶜ.CliqueFree 7

theorem main : H1 → H2 → SimpleGraph.classicalRamsey 3 7 = 23 := by
  classical
  intro smaller restricted
  have upper : IsGraphRamsey 23 3 7 := by
    rintro G ⟨ht, hc⟩
    have degrees (v : Fin 23) : G.degree v = 5 ∨ G.degree v = 6 := by
      have hd := degree_lt G ht hc v
      have hdc := nonneighbors_lt smaller G ht hc v
      rw [G.degree_compl, Fintype.card_fin] at hdc
      omega
    apply restricted G ht degrees _ hc
    by_contra! h
    have regular (v : Fin 23) : G.degree v = 5 := (degrees v).resolve_right (h v)
    have hsum := G.sum_degrees_eq_twice_card_edges
    simp [regular] at hsum
    omega
  rw [classicalRamsey_eq_sInf]
  apply IsLeast.csInf_eq
  refine ⟨upper, ?_⟩
  intro n hn
  by_contra! hlt
  have hmono : Monotone (fun m => IsGraphRamsey m 3 7) :=
    monotone_nat_of_le_succ fun m => IsGraphRamsey.succ m 3 7
  exact twentytwo_fails (hmono (show n ≤ 22 by omega) hn)

end OMA.R_RamseyNumbers_ramsey_number_three_seven_R1
end RamseyBounds

section EighteenVertices
/-!
This discharges the 18-vertex hypothesis in TheWaler's reduction of R(3,7)
(open-math-agents PR 937). The upper-bound proof below is by Yordan
(@ysanatomic), from https://github.com/GuillaumeBAUD-coder/open-math-agents/pull/1699.
It follows David Cariolaro, *On the Ramsey number R(3,6)* (2007).
The 17-vertex lower-bound construction is unnecessary for this step.
-/

open Finset SimpleGraph

private theorem ramsey36_not_triangle {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (ht : G.CliqueFree 3) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  fun hbc ↦ ht _ (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private theorem ramsey36_no_three_common {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    {a b c d e : V} (hab : a ≠ b) (hn : ¬ G.Adj a b)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hac : G.Adj a c) (had : G.Adj a d) (hae : G.Adj a e)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hbe : G.Adj b e) : False := by
  have hsub : ({c, d, e} : Finset V) ⊆ G.neighborFinset a ∩ G.neighborFinset b := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [*]
  have ht := (Finset.card_le_card hsub).trans (hupper a b hab hn)
  simp [card_insert_of_notMem, hcd, hce, hde] at ht

/-- A triangle-free graph on four vertices of degree two has two common
neighbors in that set for each nonadjacent pair. -/
private theorem ramsey36_no_external_common {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (P : Finset V) (hP : P.card = 4)
    (hd : ∀ p ∈ P, (G.neighborFinset p ∩ P).card = 2)
    {p q x : V} (hp : p ∈ P) (hq : q ∈ P) (hx : x ∉ P)
    (hpx : G.Adj p x) (hqx : G.Adj q x) : p = q := by
  by_contra hpq
  have hn := ramsey36_not_triangle ht hpx.symm hqx.symm
  let R := (P.erase p).erase q
  have hqp : q ≠ p := fun he ↦ hpq he.symm
  have hpq' : q ∈ P.erase p := by simp [hqp, hq]
  have hR : R.card = 2 := by
    rw [Finset.card_erase_of_mem hpq', Finset.card_erase_of_mem hp, hP]
  have hnp : G.neighborFinset p ∩ P = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have ⟨ha, hmem⟩ := Finset.mem_inter.mp hy
      have ha' := (G.mem_neighborFinset _ _).mp ha
      simp only [R, Finset.mem_erase]
      exact ⟨fun h ↦ hn (h ▸ ha'), ha'.ne.symm, hmem⟩
    · rw [hR, hd p hp]
  have hnq : G.neighborFinset q ∩ P = R := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      have ⟨ha, hmem⟩ := Finset.mem_inter.mp hy
      have ha' := (G.mem_neighborFinset _ _).mp ha
      simp only [R, Finset.mem_erase]
      exact ⟨ha'.ne.symm, fun h ↦ hn (h ▸ ha'.symm), hmem⟩
    · rw [hR, hd q hq]
  have hsub : insert x R ⊆ G.neighborFinset p ∩ G.neighborFinset q := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · simp [hpx, hqx]
    · exact Finset.mem_inter.mpr
        ⟨(Finset.mem_inter.mp (hnp ▸ hy)).1, (Finset.mem_inter.mp (hnq ▸ hy)).1⟩
  have hnX : x ∉ R := fun hm ↦ hx (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have hbound := (Finset.card_le_card hsub).trans (hupper p q hpq hn)
  rw [Finset.card_insert_of_notMem hnX, hR] at hbound
  omega

private theorem ramsey36_matching {V : Type} {G : SimpleGraph V}
    {P Q : Finset V} (hcard : P.card = Q.card)
    (hex : ∀ p ∈ P, ∃ q ∈ Q, G.Adj p q)
    (huniq : ∀ {p p' q}, p ∈ P → p' ∈ P → q ∈ Q → G.Adj p q → G.Adj p' q → p = p') :
    ∃ e : ↥P ≃ ↥Q, ∀ p : ↥P, ∀ q : ↥Q, G.Adj p.1 q.1 ↔ e p = q := by
  choose f hf hfAdj using fun p : ↥P ↦ hex p.1 p.2
  let g (p : ↥P) : ↥Q := ⟨f p, hf p⟩
  have hi : Function.Injective g := by
    intro x y hxy
    apply Subtype.ext
    have hval : f x = f y := congrArg Subtype.val hxy
    refine huniq x.2 y.2 (hf x) (hfAdj x) ?_
    rw [hval]
    exact hfAdj y
  let e₀ : ↥P ≃ ↥Q := Fintype.equivOfCardEq (by simpa using hcard)
  have hsurj : Function.Surjective g := by
    intro q
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp (e₀.symm.injective.comp hi)) (e₀.symm q)
    exact ⟨a, e₀.symm.injective ha⟩
  let e := Equiv.ofBijective g ⟨hi, hsurj⟩
  refine ⟨e, fun p q ↦ ⟨?_, ?_⟩⟩
  · intro h
    obtain ⟨r, hr⟩ := hsurj q
    have hp : p = r := Subtype.ext <| huniq p.2 r.2 q.2 h
      (congrArg Subtype.val hr ▸ hfAdj r)
    change g p = q
    rwa [hp]
  · rintro rfl
    exact hfAdj p

private theorem ramsey36_last_contradiction {V ι : Type}
    [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (ht : G.CliqueFree 3)
    (hupper : ∀ x y, x ≠ y → ¬ G.Adj x y →
        (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (p s t w : ι → V) (hc : Fintype.card ι = 4)
    (hps : ∀ i j, G.Adj (p i) (s j) ↔ i = j)
    (hpt : ∀ i j, G.Adj (p i) (t j) ↔ i = j)
    (hpw : ∀ i j, G.Adj (p i) (w j) ↔ i = j)
    (hps' : ∀ i j, p i ≠ s j) (hpt' : ∀ i j, p i ≠ t j)
    (hpw' : ∀ i j, p i ≠ w j) (hst' : ∀ i j, s i ≠ t j) (htw' : ∀ i j, t i ≠ w j)
    (hpd : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (p i) (p j)).card = 2)
    (hws : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (w i) (s j)).card = 2)
    (hwt : ∀ i, (Finset.univ.filter fun j ↦ G.Adj (w i) (t j)).card = 2)
    (hst : ∀ i, ∃ j, G.Adj (s i) (t j)) : False := by
  have := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  let i : ι := Classical.choice inferInstance
  let S := Finset.univ.filter fun j ↦ G.Adj (w i) (s j)
  let T := Finset.univ.filter fun j ↦ G.Adj (w i) (t j)
  have hcS : S.card = 2 := hws i
  have hcT : T.card = 2 := hwt i
  have hiS : i ∉ S := by
    intro h
    exact ramsey36_not_triangle ht ((hpw i i).mpr rfl) ((hps i i).mpr rfl)
      (Finset.mem_filter.mp h).2
  have hiT : i ∉ T := by
    intro h
    exact ramsey36_not_triangle ht ((hpw i i).mpr rfl) ((hpt i i).mpr rfl)
      (Finset.mem_filter.mp h).2
  have hST : (S ∩ T).Nonempty := by
    by_contra h
    have hempty : S ∩ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hcard := Finset.card_union_add_card_inter S T
    rw [hempty, card_empty, add_zero, hcS, hcT] at hcard
    have hfin : S ∪ T ⊆ (Finset.univ : Finset ι).erase i := by
      intro x hx
      have hne : x ≠ i := fun hx' ↦ by
        subst x
        exact (Finset.mem_union.mp hx).elim hiS hiT
      simp [hne]
    have hle := Finset.card_le_card hfin
    rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc] at hle
    omega
  obtain ⟨j, hj⟩ := hST
  have hjS := (Finset.mem_inter.mp hj).1
  have hjT := (Finset.mem_inter.mp hj).2
  have hji : j ≠ i := fun h ↦ hiS (h ▸ hjS)
  have hnot (k : ι) (hne : k ≠ i) (hS : k ∈ S) (hT : k ∈ T) :
      ¬ G.Adj (p i) (p k) := by
    intro h
    exact ramsey36_no_three_common hupper (hpw' k i).symm (fun h' ↦ hne ((hpw k i).mp h'.symm))
      (hps' i k) (hpt' i k) (hst' k k) ((hpw i i).mpr rfl).symm
      (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2 h.symm
      ((hps k k).mpr rfl) ((hpt k k).mpr rfl)
  obtain ⟨k, hk⟩ : (S.erase j).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hjS, hcS]
    decide
  obtain ⟨hkj, hkS⟩ := Finset.mem_erase.mp hk
  have hki : k ≠ i := fun e ↦ hiS (e ▸ hkS)
  let I := ((Finset.univ : Finset ι).erase i).erase j
  have hI : I.card = 2 := by
    have hj' : j ∈ (Finset.univ : Finset ι).erase i := by simp [hji]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hc]
  have hP : (Finset.univ.filter fun a ↦ G.Adj (p i) (p a)) = I := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have h := (Finset.mem_filter.mp ha).2
      simp only [I, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨fun e ↦ hnot j hji hjS hjT (e ▸ h), fun e ↦ G.loopless.irrefl (p i) (e ▸ h)⟩
    · rw [hI, hpd]
  have hik : G.Adj (p i) (p k) := by
    have hmem : k ∈ I := by simp [I, hki, hkj]
    rw [← hP] at hmem
    exact (Finset.mem_filter.mp hmem).2
  have hkT : k ∉ T := fun h ↦ hnot k hki hkS h hik
  let J := ((Finset.univ : Finset ι).erase i).erase k
  have hJ : J.card = 2 := by
    have hk' : k ∈ (Finset.univ : Finset ι).erase i := by simp [hki]
    rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, hc]
  have hT : T = J := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      have h₁ : a ≠ i := fun e ↦ hiT (e ▸ ha)
      have h₂ : a ≠ k := fun e ↦ hkT (e ▸ ha)
      simp [J, h₁, h₂]
    · rw [hJ, hcT]
  obtain ⟨a, ha⟩ := hst k
  have hak : a ≠ k := fun e ↦ ramsey36_not_triangle ht ((hps k k).mpr rfl)
    ((hpt k k).mpr rfl) (e ▸ ha)
  have haT : a ∉ T := fun h ↦
    ramsey36_not_triangle ht (Finset.mem_filter.mp hkS).2 (Finset.mem_filter.mp h).2 ha
  have hai : a = i := by
    by_contra hn
    exact haT (hT.symm ▸ (show a ∈ J by simp [J, hn, hak]))
  exact ramsey36_no_three_common hupper (hps' i k) (fun h ↦ hki.symm ((hps i k).mp h))
    (hpw' k i) (hpt' k i) (htw' i i).symm hik ((hpw i i).mpr rfl) ((hpt i i).mpr rfl)
    ((hps k k).mpr rfl).symm (Finset.mem_filter.mp hkS).2.symm (hai ▸ ha)

namespace OMA

open Finset SimpleGraph

private lemma ramsey36_nclique_pair {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {a b : V} (hab : G.Adj a b) : G.IsNClique 2 {a,b} := by
  refine ⟨?_, Finset.card_pair hab.ne⟩
  simpa only [Finset.coe_insert, Finset.coe_singleton] using
    G.isClique_pair.mpr (fun _ ↦ hab)

private lemma ramsey36_map_clique {U V : Type*} {H : SimpleGraph U} {G : SimpleGraph V}
    (e : H ↪g G) {S : Finset U} {k : ℕ} (hS : H.IsNClique k S) :
    G.IsNClique k (S.map e.toEmbedding) := by
  refine ⟨?_, by rw [Finset.card_map, hS.card_eq]⟩
  intro a ha b hb hab
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hb
  exact e.toHom.map_adj (hS.isClique hi hj (fun h ↦ hab (congrArg e h)))

private lemma ramsey36_on_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) {n k : ℕ}
    (hR : RamseyNumbers.IsGraphRamsey n 3 k) (ht : G.CliqueFree 3)
    {S : Finset V} (hcard : n ≤ S.card) :
    ∃ I : Finset V, I ⊆ S ∧ Gᶜ.IsNClique k I := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hcard
  let e : Fin n ↪ V :=
    (Finset.equivFinOfCardEq hT).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let H : SimpleGraph (Fin n) := G.comap e
  let f : H ↪g G := SimpleGraph.Embedding.comap e G
  let fc : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv f
  have htc : H.CliqueFree 3 := ht.comap f.isContained
  have hrc : ¬ Hᶜ.CliqueFree k := fun h ↦ hR H ⟨htc, h⟩
  unfold SimpleGraph.CliqueFree at hrc
  push Not at hrc
  obtain ⟨I, hI⟩ := hrc
  refine ⟨I.map fc.toEmbedding, ?_, ramsey36_map_clique fc hI⟩
  intro v hv
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hv
  exact hTS ((Finset.equivFinOfCardEq hT).symm i).property

private lemma ramsey36_neighbors_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (v : V) :
    Gᶜ.IsClique (G.neighborFinset v : Set V) := by
  intro a ha b hb hab
  rw [SimpleGraph.compl_adj]
  refine ⟨hab, fun hadj ↦ ?_⟩
  apply ht (insert v {a,b})
  exact (ramsey36_nclique_pair hadj).insert (by
    intro w hw
    rcases (by simpa using hw : w = a ∨ w = b) with hwa | hwb
    · rw [hwa]
      exact (G.mem_neighborFinset v a).mp ha
    · rw [hwb]
      exact (G.mem_neighborFinset v b).mp hb)

private lemma ramsey36_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree k) (v : V) :
    G.degree v < k := by
  by_contra! h
  exact (hi.mono h) _ ⟨ramsey36_neighbors_clique G ht v, rfl⟩

private lemma ramsey36_compl_degree_lt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n k : ℕ}
    (hR : RamseyNumbers.IsGraphRamsey n 3 k) (ht : G.CliqueFree 3)
    (hi : Gᶜ.CliqueFree (k + 1)) (v : V) :
    Gᶜ.degree v < n := by
  by_contra! h
  obtain ⟨I, hI, hIc⟩ := ramsey36_on_subset G hR ht (S := Gᶜ.neighborFinset v) h
  exact hi _ (hIc.insert fun a ha ↦ (Gᶜ.mem_neighborFinset v a).mp (hI ha))

private lemma ramsey36_R32 : RamseyNumbers.IsGraphRamsey 3 3 2 := by
  classical
  intro G ⟨ht, hi⟩
  apply ht Finset.univ
  refine ⟨?_, by simp⟩
  intro a _ b _ hab
  by_contra hn
  exact hi _ (ramsey36_nclique_pair ((SimpleGraph.compl_adj G a b).mpr ⟨hab, hn⟩))

private lemma ramsey36_R33 : RamseyNumbers.IsGraphRamsey 6 3 3 := by
  classical
  intro G ⟨ht, hi⟩
  have hd := ramsey36_degree_lt G ht hi 0
  have hc := ramsey36_compl_degree_lt G ramsey36_R32 ht hi 0
  rw [G.degree_compl] at hc
  simp at hc
  omega

private lemma ramsey36_R34 : RamseyNumbers.IsGraphRamsey 9 3 4 := by
  classical
  intro G ⟨ht, hi⟩
  have hd (v : Fin 9) := ramsey36_degree_lt G ht hi v
  have hc (v : Fin 9) := ramsey36_compl_degree_lt G ramsey36_R33 ht hi v
  have heq (v : Fin 9) : G.degree v = 3 := by
    have h := hc v
    rw [G.degree_compl] at h
    simp at h
    have := hd v
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  omega

private lemma ramsey36_R35 : RamseyNumbers.IsGraphRamsey 14 3 5 := by
  classical
  intro G ⟨ht, hi⟩
  have hd := ramsey36_degree_lt G ht hi 0
  have hc := ramsey36_compl_degree_lt G ramsey36_R34 ht hi 0
  rw [G.degree_compl] at hc
  simp at hc
  omega

private lemma ramsey36_degree_four {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hV : Fintype.card V = 13)
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 5) (v : V) :
    G.degree v = 4 := by
  have hd := ramsey36_degree_lt G ht hi v
  have hc := ramsey36_compl_degree_lt G ramsey36_R34 ht hi v
  rw [G.degree_compl, hV] at hc
  omega

private lemma ramsey36_degree_at_least_four
    (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (v : Fin 18) : 4 ≤ G.degree v := by
  have hc := ramsey36_compl_degree_lt G ramsey36_R35 ht hi v
  rw [G.degree_compl] at hc
  simp at hc
  omega

/-- An eighteen-vertex triangle-free graph without an independent set of size six is 5-regular. -/
lemma ramsey36_degree_eq_five (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6) (v : Fin 18) :
    G.degree v = 5 := by
  classical
  have hd (w : Fin 18) := ramsey36_degree_lt G ht hi w
  have hl (w : Fin 18) := ramsey36_degree_at_least_four G ht hi w
  by_contra hneq
  have h4 : G.degree v = 4 := by have := hd v; have := hl v; omega
  let S := Gᶜ.neighborFinset v
  let H := G.induce (S : Set (Fin 18))
  let e : H ↪g G := SimpleGraph.Embedding.induce (G := G) (S : Set (Fin 18))
  let ec : Hᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv e
  have h13 : S.card = 13 := by
    rw [show S = Gᶜ.neighborFinset v from rfl, card_neighborFinset_eq_degree,
      G.degree_compl, h4]
    decide
  have hHV : Fintype.card ↥(S : Set (Fin 18)) = 13 := (Fintype.card_coe S).trans h13
  have hHt : H.CliqueFree 3 := ht.comap e.isContained
  have hHi : Hᶜ.CliqueFree 5 := by
    intro I hI
    apply hi _
    apply (ramsey36_map_clique ec hI).insert
    intro w hw
    obtain ⟨z, _, rfl⟩ := Finset.mem_map.mp hw
    exact (Gᶜ.mem_neighborFinset v z.val).mp z.property
  have h4S (u : Fin 18) (hu : u ∈ S) : (G.neighborFinset u ∩ S).card = 4 := by
    let w : (S : Set (Fin 18)) := ⟨u, hu⟩
    have hw := ramsey36_degree_four H hHV hHt hHi w
    have hmap := G.map_neighborFinset_induce (s := (S : Set (Fin 18))) w
    rw [Finset.toFinset_coe] at hmap
    rw [← hmap, Finset.card_map, card_neighborFinset_eq_degree]
    exact (congrArg (fun J : Fintype (H.neighborSet w) ↦ @SimpleGraph.degree _ H w J)
      (Subsingleton.elim _ _)).trans hw
  have hpos : (G.neighborFinset v).Nonempty := Finset.card_pos.mp (by
    simpa only [card_neighborFinset_eq_degree, h4] using (by decide : 0 < 4))
  obtain ⟨t, htA⟩ := hpos
  have hvt := (G.mem_neighborFinset v t).mp htA
  let A := (G.neighborFinset v).erase t
  let B := (G.neighborFinset t).erase v
  have hAcard : A.card = 3 := by
    simp [A, Finset.card_erase_of_mem htA, h4]
  have hBcard : 3 ≤ B.card := by
    have hvt' := (G.mem_neighborFinset t v).mpr hvt.symm
    have hlt := hl t
    simp only [B, Finset.card_erase_of_mem hvt', card_neighborFinset_eq_degree]
    omega
  obtain ⟨J, hJB, hJcard⟩ := Finset.exists_subset_card_eq hBcard
  have hJS : J ⊆ S := by
    intro u hu
    obtain ⟨huv, huA⟩ := Finset.mem_erase.mp (hJB hu)
    apply (Gᶜ.mem_neighborFinset v u).mpr
    rw [SimpleGraph.compl_adj]
    exact ⟨huv.symm, fun hadj ↦
      (ramsey36_neighbors_clique G ht v htA ((G.mem_neighborFinset v u).mpr hadj)
        ((G.mem_neighborFinset t u).mp huA).ne).2 ((G.mem_neighborFinset t u).mp huA)⟩
  have hSnot {u : Fin 18} (hu : u ∈ G.neighborFinset v) : u ∉ S := by
    intro h
    exact ((Gᶜ.mem_neighborFinset v u).mp h).2 ((G.mem_neighborFinset v u).mp hu)
  have hdis : Disjoint A J := Finset.disjoint_left.mpr fun _ ha hj ↦
    hSnot (Finset.mem_of_mem_erase ha) (hJS hj)
  have hcross (a : Fin 18) (ha : a ∈ A) (b : Fin 18) (hb : b ∈ J) :
      ¬ G.Adj a b := by
    intro hab
    let W := G.neighborFinset b ∩ S
    have hWcard : W.card = 4 := h4S b (hJS hb)
    have haW : a ∉ W := fun h ↦ hSnot (Finset.mem_of_mem_erase ha) (Finset.mem_inter.mp h).2
    have htW : t ∉ W := fun h ↦ hSnot htA (Finset.mem_inter.mp h).2
    have hat := (Finset.mem_erase.mp ha).1
    have hmem : insert t (insert a W) ⊆ G.neighborFinset b := by
      intro z hz
      simp only [Finset.mem_insert] at hz
      rcases hz with hzt | hza | hz
      · rw [hzt]
        exact (G.mem_neighborFinset b t).mpr
          ((G.mem_neighborFinset t b).mp (Finset.mem_of_mem_erase (hJB hb))).symm
      · rw [hza]
        exact (G.mem_neighborFinset b a).mpr hab.symm
      · exact (Finset.mem_inter.mp hz).1
    have hcard := Finset.card_le_card hmem
    rw [Finset.card_insert_of_notMem (by simp [hat.symm, htW]),
      Finset.card_insert_of_notMem haW, hWcard, card_neighborFinset_eq_degree] at hcard
    have := hd b
    omega
  apply hi (A ∪ J)
  refine ⟨?_, by rw [Finset.card_union_of_disjoint hdis, hAcard, hJcard]⟩
  rw [Finset.coe_union]
  change ((↑A : Set (Fin 18)) ∪ ↑J).Pairwise Gᶜ.Adj
  rw [Set.pairwise_union]
  refine ⟨(ramsey36_neighbors_clique G ht v).subset ?_,
    (ramsey36_neighbors_clique G ht t).subset ?_, ?_⟩
  · exact fun _ ha ↦ Finset.mem_of_mem_erase ha
  · exact fun _ hb ↦ Finset.mem_of_mem_erase (hJB hb)
  · intro a ha b hb hab
    have h := (SimpleGraph.compl_adj G a b).mpr ⟨hab, hcross a ha b hb⟩
    exact ⟨h, h.symm⟩

/-- Distinct nonadjacent vertices have either one or two common neighbors. -/
lemma ramsey36_common_bounds (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 6)
    {x y : Fin 18} (hne : x ≠ y) (hnadj : ¬ G.Adj x y) :
    1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2 := by
  classical
  have hx := ramsey36_degree_eq_five G ht hi x
  have hy := ramsey36_degree_eq_five G ht hi y
  have hcx : Gᶜ.IsNClique 5 (G.neighborFinset x) :=
    ⟨ramsey36_neighbors_clique G ht x, hx⟩
  constructor
  · by_contra! hz
    have hz' : G.neighborFinset x ∩ G.neighborFinset y = ∅ :=
      Finset.card_eq_zero.mp (by omega)
    apply hi _
    apply hcx.insert (a := y)
    intro z hz
    rw [SimpleGraph.compl_adj]
    constructor
    · intro h
      apply hnadj
      rw [h]
      exact (G.mem_neighborFinset x z).mp hz
    · intro haz
      have him : z ∈ G.neighborFinset x ∩ G.neighborFinset y :=
        Finset.mem_inter.mpr ⟨hz, (G.mem_neighborFinset y z).mpr haz⟩
      simp [hz'] at him
  · by_contra! hlarge
    let U := G.neighborFinset x ∪ G.neighborFinset y
    let W := Finset.univ \ insert x (insert y U)
    have hUc : U.card + (G.neighborFinset x ∩ G.neighborFinset y).card = 10 := by
      simpa only [U, card_neighborFinset_eq_degree, hx, hy] using
        Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
    have hUc' := Finset.card_insert_le x (insert y U)
    have hUc'' := Finset.card_insert_le y U
    have hWc : W.card + (insert x (insert y U)).card = 18 := by
      simpa [W] using Finset.card_sdiff_add_card_eq_card
        (Finset.subset_univ (insert x (insert y U)))
    have hW9 : 9 ≤ W.card := by omega
    obtain ⟨I, hIW, hIc⟩ := ramsey36_on_subset G ramsey36_R34 ht hW9
    have hIx (z : Fin 18) (hz : z ∈ I) : Gᶜ.Adj x z := by
      have h := hIW hz
      simp only [W, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, G.mem_neighborFinset, not_or] at h
      exact (SimpleGraph.compl_adj G x z).mpr ⟨fun hxz ↦ h.1 hxz.symm, h.2.2.1⟩
    have hIy (z : Fin 18) (hz : z ∈ I) : Gᶜ.Adj y z := by
      have h := hIW hz
      simp only [W, U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, G.mem_neighborFinset, not_or] at h
      exact (SimpleGraph.compl_adj G y z).mpr ⟨fun hyz ↦ h.2.1 hyz.symm, h.2.2.2⟩
    apply hi _
    apply (hIc.insert hIx).insert
    intro z hz
    rcases Finset.mem_insert.mp hz with hzx | hz
    · rw [hzx]
      exact (SimpleGraph.compl_adj G y x).mpr ⟨hne.symm, fun h ↦ hnadj h.symm⟩
    · exact hIy z hz

end OMA

namespace OMA.RamseyThreeSix

open Finset SimpleGraph

lemma has_neighbor_in_fourth_part {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p v t : V} {S P T W : Finset V}
    (cover : ∀ x, x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W)
    (hpv : ¬ G.Adj p v) (hpt : ¬ G.Adj p t) (hdegree : G.degree p = 5)
    (hs : (G.neighborFinset p ∩ S).card = 1) (hp : (G.neighborFinset p ∩ P).card = 2)
    (ht : (G.neighborFinset p ∩ T).card = 1) : ∃ w ∈ W, G.Adj p w := by
  by_contra hnone
  let N := G.neighborFinset p
  have hcover : N ⊆ (N ∩ S) ∪ (N ∩ P) ∪ (N ∩ T) := by
    intro x hx
    have hAdj : G.Adj p x := by simpa [N] using hx
    rcases cover x with rfl | rfl | hS | hP | hT | hW
    · exact (hpv hAdj).elim
    · exact (hpt hAdj).elim
    · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hx, hS⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hx, hP⟩))
    · exact mem_union_right _ (mem_inter.mpr ⟨hx, hT⟩)
    · exact (hnone ⟨x, hW, hAdj⟩).elim
  have hcount : N.card ≤ 4 := calc
    N.card ≤ ((N ∩ S) ∪ (N ∩ P) ∪ (N ∩ T)).card := card_le_card hcover
    _ ≤ ((N ∩ S) ∪ (N ∩ P)).card + (N ∩ T).card := card_union_le _ _
    _ ≤ (N ∩ S).card + (N ∩ P).card + (N ∩ T).card :=
      Nat.add_le_add_right (card_union_le _ _) _
    _ = 4 := by simp [N, hs, hp, ht]
  have hcard : N.card = 5 := hdegree
  omega

lemma card_neighborFinset_inter_equiv {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {S : Finset V} (f : ι ≃ ↥S) :
    (G.neighborFinset v ∩ S).card =
      ((Finset.univ : Finset ι).filter (fun i => G.Adj v (f i).val)).card := by
  symm
  refine Finset.card_bij (fun i _ => (f i).val) ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_inter.mpr ⟨by simpa using (Finset.mem_filter.mp hi).2, (f i).property⟩
  · intro i _ j _ hij
    exact f.injective (Subtype.ext hij)
  · intro x hx
    let y : ↥S := ⟨x, (Finset.mem_inter.mp hx).2⟩
    have hadj : G.Adj v x := by simpa using (Finset.mem_inter.mp hx).1
    refine ⟨f.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · simpa [y] using hadj
    · simp [y]

end OMA.RamseyThreeSix

namespace OMA.ER36

open Finset SimpleGraph

abbrev V := Fin 18

structure LocalConfiguration (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) where
  t : V
  P : Finset V
  S : Finset V
  T : Finset V
  W : Finset V
  t_adj : G.Adj v t
  P_eq : P = (univ.erase v \ G.neighborFinset v).filter
    (fun p ↦ ((G.neighborFinset v) ∩ (G.neighborFinset p)).card = 1)
  S_eq : S = (G.neighborFinset v).erase t
  T_eq : T = (G.neighborFinset t).erase v
  P_card : P.card = 4
  S_card : S.card = 4
  T_card : T.card = 4
  W_card : W.card = 4
  P_outside : P ⊆ univ.erase v \ G.neighborFinset v
  T_outside : T ⊆ univ.erase v \ G.neighborFinset v
  W_outside : W ⊆ univ.erase v \ G.neighborFinset v
  P_disj_T : Disjoint P T
  P_disj_W : Disjoint P W
  T_disj_W : Disjoint T W
  cover : ∀ x : V, x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W
  P_one_S : ∀ p ∈ P, (G.neighborFinset p ∩ S).card = 1
  S_one_P : ∀ s ∈ S, (G.neighborFinset s ∩ P).card = 1
  T_one_S : ∀ u ∈ T, (G.neighborFinset u ∩ S).card = 1
  S_one_T : ∀ s ∈ S, (G.neighborFinset s ∩ T).card = 1
  W_two_S : ∀ w ∈ W, (G.neighborFinset w ∩ S).card = 2
  P_reg : ∀ p ∈ P, (G.neighborFinset p ∩ P).card = 2
  P_has_T : ∀ p ∈ P, (G.neighborFinset p ∩ T).Nonempty

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem neighborhood_independent (htriangle : G.CliqueFree 3) (v : V)
    {x y : V} (hx : x ∈ G.neighborFinset v) (hy : y ∈ G.neighborFinset v) : ¬ G.Adj x y := by
  intro hxy
  exact htriangle {v, x, y}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨(G.mem_neighborFinset _ _).mp hx, (G.mem_neighborFinset _ _).mp hy, hxy⟩)

omit [DecidableRel G.Adj] in
private theorem independent_card_le (hindep : Gᶜ.CliqueFree 6) {A : Finset V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) : A.card ≤ 5 := by
  by_contra! hn
  obtain ⟨B, hBA, hBcard⟩ := Finset.exists_subset_card_eq (s := A) (n := 6) (by omega)
  refine hindep B ⟨?_, hBcard⟩
  intro x hx y hy hxy
  exact ⟨hxy, hA x (hBA hx) y (hBA hy)⟩

omit [DecidableRel G.Adj] in
private theorem independent_insert {A : Finset V} {a : V}
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (ha : ∀ x ∈ A, ¬ G.Adj a x) :
    ∀ x ∈ insert a A, ∀ y ∈ insert a A, ¬ G.Adj x y := by
  intro x hx y hy
  rcases mem_insert.mp hx with hxa | hxA
  · subst x
    rcases mem_insert.mp hy with hya | hyA
    · subst y
      exact fun hadj ↦ (G.ne_of_adj hadj) rfl
    · exact ha y hyA
  · rcases mem_insert.mp hy with hya | hyA
    · subst y
      exact fun hadj ↦ ha x hxA hadj.symm
    · exact hA x hxA y hyA

private theorem incidence_count (A B : Finset V) :
    (∑ a ∈ A, (G.neighborFinset a ∩ B).card) = ∑ b ∈ B, (G.neighborFinset b ∩ A).card := by
  have hd (a : V) (S : Finset V) :
      (G.neighborFinset a ∩ S).card = ∑ x ∈ S, if G.Adj a x then 1 else 0 := by
    rw [Finset.sum_boole]
    congr 1
    ext x
    simp [and_comm]
  simp_rw [hd]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by
    simp only [G.adj_comm a b]

private theorem reverse_matching {A B : Finset V}
    (hcard : A.card = B.card)
    (hA : ∀ a ∈ A, (G.neighborFinset a ∩ B).card = 1)
    (hB : ∀ b ∈ B, (G.neighborFinset b ∩ A).card ≤ 1) :
    ∀ b ∈ B, (G.neighborFinset b ∩ A).card = 1 := by
  have hsum : ∑ b ∈ B, (G.neighborFinset b ∩ A).card = B.card := by
    rw [incidence_count G B A]
    calc
      _ = ∑ _a ∈ A, 1 := Finset.sum_congr rfl hA
      _ = _ := by simpa using hcard
  intro b hb
  have hrest : ∑ z ∈ B.erase b, (G.neighborFinset z ∩ A).card ≤ (B.erase b).card := by
    calc
      _ ≤ ∑ _z ∈ B.erase b, 1 := Finset.sum_le_sum fun z hz ↦ hB z (Finset.mem_of_mem_erase hz)
      _ = _ := by simp
  rw [Finset.card_erase_of_mem hb] at hrest
  rw [← Finset.sum_erase_add B (fun z ↦ (G.neighborFinset z ∩ A).card) hb] at hsum
  have hb' := hB b hb
  have hBpos := Finset.card_pos.mpr ⟨b, hb⟩
  omega

private theorem inter_card_union {B C : Finset V} (A : Finset V) (h : Disjoint B C) :
    (A ∩ (B ∪ C)).card = (A ∩ B).card + (A ∩ C).card := by
  rw [inter_union_distrib_left, Finset.card_union_of_disjoint]
  exact h.mono Finset.inter_subset_right Finset.inter_subset_right

private theorem common_neighbor_unique_pair
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y → ((G.neighborFinset x) ∩ (G.neighborFinset y)).card ≤ 2)
    {v s t a b : V} (hst : s ≠ t) (hsnt : ¬ G.Adj s t)
    (hvs : G.Adj s v) (hvt : G.Adj t v)
    (hav : a ≠ v) (hbv : b ≠ v)
    (hsa : G.Adj s a) (hta : G.Adj t a)
    (hsb : G.Adj s b) (htb : G.Adj t b) : a = b := by
  by_contra hab
  have hsub : ({a, b, v} : Finset V) ⊆ G.neighborFinset s ∩ G.neighborFinset t := by
    simp [Finset.insert_subset_iff, Finset.singleton_subset_iff, hvs, hvt, hsa, hta, hsb, htb]
  have hcard := Finset.card_le_card hsub
  simp [hab, hav, hbv] at hcard
  have hbound := hcommon s t hst hsnt
  omega

theorem local_configuration (htriangle : G.CliqueFree 3) (hindep : Gᶜ.CliqueFree 6)
    (hdeg : ∀ x, (G.neighborFinset x).card = 5)
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y →
      1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧ (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (v : V) : Nonempty (LocalConfiguration G v) := by
  let U := G.neighborFinset v
  let H := (univ.erase v) \ U
  have hU : U.card = 5 := hdeg v
  have hHmem {x : V} : x ∈ H ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [H, U]
  have hUind {x y : V} (hx : x ∈ U) (hy : y ∈ U) : ¬ G.Adj x y :=
    neighborhood_independent G htriangle v hx hy
  have hHcard : H.card = 12 := by
    have hsub : U ⊆ (univ : Finset V).erase v := by
      intro x hx
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hx)).symm, mem_univ _⟩
    dsimp only [H]
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), hU]
    decide
  have hNoutside {x : V} (hx : x ∈ U) : G.neighborFinset x ∩ H = (G.neighborFinset x).erase v := by
    ext z
    simp only [mem_inter, hHmem, mem_erase, mem_neighborFinset]
    constructor
    · exact fun h ↦ ⟨h.2.1, h.1⟩
    · rintro ⟨hne, hadj⟩
      exact ⟨hadj, hne, fun hz ↦ hUind hx ((G.mem_neighborFinset _ _).mpr hz) hadj⟩
  have hNoutside_card {x : V} (hx : x ∈ U) : (G.neighborFinset x ∩ H).card = 4 := by
    rw [hNoutside hx, card_erase_of_mem, hdeg]
    exact (G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hx).symm
  let P := H.filter fun x ↦ (U ∩ G.neighborFinset x).card = 1
  let Q := H.filter fun x ↦ (U ∩ G.neighborFinset x).card = 2
  have hPsub : P ⊆ H := filter_subset _ _
  have hQsub : Q ⊆ H := filter_subset _ _
  have hPdeg {x : V} (hx : x ∈ P) : (G.neighborFinset x ∩ U).card = 1 := by
    rw [inter_comm]
    exact (mem_filter.mp hx).2
  have hQdeg {x : V} (hx : x ∈ Q) : (G.neighborFinset x ∩ U).card = 2 := by
    rw [inter_comm]
    exact (mem_filter.mp hx).2
  have hPQ : P ∪ Q = H := by
    ext x
    constructor
    · exact fun hx ↦ (mem_union.mp hx).elim (fun hp ↦ hPsub hp) (fun hq ↦ hQsub hq)
    · intro hx
      obtain ⟨hne, hnadj⟩ := hHmem.mp hx
      have h := hcommon v x hne.symm hnadj
      have hc : (U ∩ G.neighborFinset x).card = 1 ∨ (U ∩ G.neighborFinset x).card = 2 := by
        change 1 ≤ (U ∩ G.neighborFinset x).card ∧ (U ∩ G.neighborFinset x).card ≤ 2 at h
        omega
      exact mem_union.mpr (hc.imp (fun hc ↦ mem_filter.mpr ⟨hx, hc⟩)
        (fun hc ↦ mem_filter.mpr ⟨hx, hc⟩))
  have hPQ_disj : Disjoint P Q := by
    refine Finset.disjoint_left.mpr fun x hp hq ↦ ?_
    exact (by decide : 1 ≠ 2) ((hPdeg hp).symm.trans (hQdeg hq))
  have hPcard : P.card = 4 := by
    have htot : (∑ x ∈ U, (G.neighborFinset x ∩ H).card) = 20 := by
      calc
        _ = ∑ _x ∈ U, 4 := sum_congr rfl fun _ hx ↦ hNoutside_card hx
        _ = _ := by simp [hU]
    rw [incidence_count G U H, ← hPQ, sum_union hPQ_disj,
      sum_congr rfl (fun _ hx ↦ hPdeg hx),
      sum_congr rfl (fun _ hx ↦ hQdeg hx)] at htot
    simp at htot
    have hcards := card_union_of_disjoint hPQ_disj
    rw [hPQ, hHcard] at hcards
    omega
  have hQcard : Q.card = 8 := by
    have h := card_union_of_disjoint hPQ_disj
    rw [hPQ, hHcard, hPcard] at h
    omega
  have hPunique {p x y : V} (hp : p ∈ P) (hx : x ∈ U) (hy : y ∈ U)
      (hpx : G.Adj p x) (hpy : G.Adj p y) : x = y :=
    Finset.card_le_one_iff.mp (hPdeg hp).le
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpx, hx⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpy, hy⟩)
  have hUPle {x : V} (hx : x ∈ U) : (G.neighborFinset x ∩ P).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro p q hp hq
    obtain ⟨hxp', hpP⟩ := mem_inter.mp hp
    obtain ⟨hxq', hqP⟩ := mem_inter.mp hq
    have hxp := (G.mem_neighborFinset _ _).mp hxp'
    have hxq := (G.mem_neighborFinset _ _).mp hxq'
    by_contra hpq
    have hp_out : p ∉ U := (mem_sdiff.mp (hPsub hpP)).2
    have hq_out : q ∉ U := (mem_sdiff.mp (hPsub hqP)).2
    have hn : ¬ G.Adj p q := neighborhood_independent G htriangle x hxp' hxq'
    have hpU (z : V) (hz : z ∈ U.erase x) : ¬ G.Adj p z := fun h ↦
      (mem_erase.mp hz).1 (hPunique hpP (mem_of_mem_erase hz) hx h hxp.symm)
    have hqU (z : V) (hz : z ∈ U.erase x) : ¬ G.Adj q z := fun h ↦
      (mem_erase.mp hz).1 (hPunique hqP (mem_of_mem_erase hz) hx h hxq.symm)
    have hi : ∀ a ∈ insert p (insert q (U.erase x)), ∀ b ∈ insert p (insert q (U.erase x)),
        ¬ G.Adj a b := by
      intro a ha b hb
      simp only [mem_insert] at ha hb
      rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb
      · exact fun hadj ↦ (G.ne_of_adj hadj) rfl
      · exact hn
      · exact hpU _ hb
      · exact fun h ↦ hn h.symm
      · exact fun hadj ↦ (G.ne_of_adj hadj) rfl
      · exact hqU _ hb
      · exact fun h ↦ hpU _ ha h.symm
      · exact fun h ↦ hqU _ ha h.symm
      · exact hUind (mem_of_mem_erase ha) (mem_of_mem_erase hb)
    have hpc : p ∉ insert q (U.erase x) := by
      simp only [mem_insert]
      exact fun h ↦ h.elim hpq (fun hp ↦ hp_out (mem_of_mem_erase hp))
    have hqc : q ∉ U.erase x := fun hq ↦ hq_out (mem_of_mem_erase hq)
    have hbound := independent_card_le G hindep hi
    rw [card_insert_of_notMem hpc, card_insert_of_notMem hqc, card_erase_of_mem hx, hU] at hbound
    omega
  let S := U.filter fun x ↦ (G.neighborFinset x ∩ P).Nonempty
  have hSsub : S ⊆ U := filter_subset _ _
  have hSPdeg {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ P).card = 1 := by
    have hp := Finset.card_pos.mpr (mem_filter.mp hs).2
    have hle := hUPle (hSsub hs)
    omega
  have hPSdeg {p : V} (hp : p ∈ P) : (G.neighborFinset p ∩ S).card = 1 := by
    have heq : G.neighborFinset p ∩ S = G.neighborFinset p ∩ U := by
      ext s
      constructor
      · exact fun h ↦ mem_inter.mpr ⟨(mem_inter.mp h).1, hSsub (mem_inter.mp h).2⟩
      · rintro h
        obtain ⟨hps, hs⟩ := mem_inter.mp h
        exact mem_inter.mpr ⟨hps, mem_filter.mpr ⟨hs, ⟨p, mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hps).symm, hp⟩⟩⟩⟩
    rw [heq, hPdeg hp]
  have hScard : S.card = 4 := by
    have hs : (∑ s ∈ S, (G.neighborFinset s ∩ P).card) = S.card := by
      calc
        _ = ∑ _s ∈ S, 1 := Finset.sum_congr rfl fun _ hs ↦ hSPdeg hs
        _ = _ := by simp
    rw [incidence_count G S P, sum_congr rfl (fun _ hp ↦ hPSdeg hp)] at hs
    simpa [hPcard] using hs.symm
  obtain ⟨t, ht⟩ := card_eq_one.mp
    (show (U \ S).card = 1 by rw [card_sdiff_of_subset hSsub, hU, hScard])
  have htu : t ∈ U := (mem_sdiff.mp (show t ∈ U \ S by simp [ht])).1
  have htS : t ∉ S := (mem_sdiff.mp (show t ∈ U \ S by simp [ht])).2
  have htAdj : G.Adj v t := (G.mem_neighborFinset _ _).mp htu
  have hS_eq : S = U.erase t := by
    ext x
    have heq : (x ∈ U ∧ x ∉ S) ↔ x = t := by
      simpa only [mem_sdiff, mem_singleton] using Finset.ext_iff.mp ht x
    simp only [mem_erase]
    constructor
    · exact fun hx ↦ ⟨fun h ↦ htS (h ▸ hx), hSsub hx⟩
    · exact fun h ↦ by_contra fun hn ↦ h.1 (heq.mp ⟨h.2, hn⟩)
  let T := (G.neighborFinset t).erase v
  have hTH : T ⊆ H := by
    rw [show T = G.neighborFinset t ∩ H from (hNoutside htu).symm]
    exact inter_subset_right
  have hTcard : T.card = 4 := by
    simpa only [T, ← hNoutside htu] using hNoutside_card htu
  have hTP_disj : Disjoint T P := by
    refine Finset.disjoint_left.mpr fun x hxt hxp ↦ htS ?_
    have htx := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hxt)
    exact mem_filter.mpr ⟨htu, ⟨x, mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr htx, hxp⟩⟩⟩
  have hTQ : T ⊆ Q := by
    intro x hx
    have hh : x ∈ P ∪ Q := hPQ ▸ hTH hx
    exact (mem_union.mp hh).resolve_left fun hp ↦ Finset.disjoint_left.mp hTP_disj hx hp
  let W := Q \ T
  have hWQ : W ⊆ Q := sdiff_subset
  have hWcard : W.card = 4 := by
    dsimp only [W]
    rw [card_sdiff_of_subset hTQ, hQcard, hTcard]
  have hWnotT {x : V} (hx : x ∈ W) : x ∉ T := (mem_sdiff.mp hx).2
  have hSTdeg {u : V} (hu : u ∈ T) : (G.neighborFinset u ∩ S).card = 1 := by
    have htu' := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hu)
    have hmem : t ∈ G.neighborFinset u ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr htu'.symm, htu⟩
    rw [hS_eq, inter_erase, card_erase_of_mem hmem, hQdeg (hTQ hu)]
  have hTSle {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ T).card ≤ 1 := by
    refine Finset.card_le_one_iff.mpr fun hx hy ↦ ?_
    obtain ⟨hxs, hxT⟩ := mem_inter.mp hx
    obtain ⟨hys, hyT⟩ := mem_inter.mp hy
    have hsv := (G.mem_neighborFinset _ _).mp (hSsub hs)
    have hst : s ≠ t := (mem_erase.mp (hS_eq ▸ hs)).1
    exact common_neighbor_unique_pair G (fun x y hne hadj ↦ (hcommon x y hne hadj).2)
      hst (hUind (hSsub hs) htu) hsv.symm htAdj.symm
      (mem_erase.mp hxT).1 (mem_erase.mp hyT).1
      ((G.mem_neighborFinset _ _).mp hxs) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hxT))
      ((G.mem_neighborFinset _ _).mp hys) ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hyT))
  have hTSdeg {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ T).card = 1 :=
    reverse_matching G (hTcard.trans hScard.symm) (fun _ ↦ hSTdeg) (fun _ ↦ hTSle) s hs
  have hWSdeg {w : V} (hw : w ∈ W) : (G.neighborFinset w ∩ S).card = 2 := by
    have hne := (hHmem.mp (hQsub (hWQ hw))).1
    have hnot : t ∉ G.neighborFinset w ∩ U := by
      intro ht
      have hadj := (G.mem_neighborFinset _ _).mp (mem_inter.mp ht).1
      exact hWnotT hw (mem_erase.mpr ⟨hne, (G.mem_neighborFinset _ _).mpr hadj.symm⟩)
    rw [hS_eq, inter_erase, erase_eq_of_notMem hnot, hQdeg (hWQ hw)]
  have hPW_disj : Disjoint P W := hPQ_disj.mono_right hWQ
  have hTW_disj : Disjoint T W := Finset.disjoint_left.mpr fun _ hx hy ↦ hWnotT hy hx
  have hQTW : T ∪ W = Q := by
    rw [union_comm]
    exact Finset.sdiff_union_of_subset hTQ
  have hcover (x : V) : x = v ∨ x = t ∨ x ∈ S ∨ x ∈ P ∨ x ∈ T ∨ x ∈ W := by
    by_cases hxv : x = v
    · exact Or.inl hxv
    by_cases hxu : x ∈ U
    · by_cases hxt : x = t
      · exact Or.inr (Or.inl hxt)
      · exact Or.inr (Or.inr (Or.inl (hS_eq.symm ▸ mem_erase.mpr ⟨hxt, hxu⟩)))
    · have hxH : x ∈ H := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hxv, mem_univ _⟩, hxu⟩
      rcases mem_union.mp (hPQ.symm ▸ hxH) with hp | hq
      · exact Or.inr (Or.inr (Or.inr (Or.inl hp)))
      · rcases mem_union.mp (hQTW.symm ▸ hq) with ht | hw
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hw))))
  have hPTnonempty {p : V} (hp : p ∈ P) : (G.neighborFinset p ∩ T).Nonempty := by
    obtain ⟨hpv, hvp⟩ := hHmem.mp (hPsub hp)
    have hpt : ¬ G.Adj p t := by
      intro hadj
      exact htS (mem_filter.mpr ⟨htu, ⟨p,
        mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, hp⟩⟩⟩)
    have hpne : p ≠ t := fun h ↦ (mem_sdiff.mp (hPsub hp)).2 (h.symm ▸ htu)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (hcommon p t hpne hpt).1
    obtain ⟨hpu, htu⟩ := mem_inter.mp hu
    have hne : u ≠ v := fun h ↦ hvp (h ▸ ((G.mem_neighborFinset _ _).mp hpu).symm)
    exact ⟨u, mem_inter.mpr ⟨hpu, mem_erase.mpr ⟨hne, htu⟩⟩⟩
  have hSWdeg {s : V} (hs : s ∈ S) : (G.neighborFinset s ∩ W).card = 2 := by
    have h := hNoutside_card (hSsub hs)
    rw [← hPQ, inter_card_union _ hPQ_disj, hSPdeg hs, ← hQTW,
      inter_card_union _ hTW_disj, hTSdeg hs] at h
    omega
  have hforce {p q w s r : V} (hp : p ∈ P) (hq : q ∈ P) (hw : w ∈ W)
      (hpq : p ≠ q) (hs : s ∈ S) (hr : r ∈ S) (hsr : s ≠ r)
      (hps : G.Adj p s) (hqr : G.Adj q r) (hws : G.Adj w s) (hwr : G.Adj w r) :
      G.Adj p q := by
    by_contra hnadj
    let R := (U.erase s).erase r
    have hRU {x : V} (hx : x ∈ R) : x ∈ U :=
      mem_of_mem_erase (mem_of_mem_erase hx)
    have hmR {x : V} (hx : x ∈ R) : x ≠ s ∧ x ≠ r :=
      ⟨(mem_erase.mp (mem_of_mem_erase hx)).1, (mem_erase.mp hx).1⟩
    have hRcard : R.card = 3 := by
      dsimp only [R]
      rw [card_erase_of_mem (mem_erase.mpr ⟨hsr.symm, hSsub hr⟩),
        card_erase_of_mem (hSsub hs), hU]
    have hi_R : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y :=
      fun _ hx _ hy ↦ hUind (hRU hx) (hRU hy)
    have hpR {x : V} (hx : x ∈ R) : ¬ G.Adj p x := fun hadj ↦
      (hmR hx).1 (hPunique hp (hRU hx) (hSsub hs) hadj hps)
    have hqR {x : V} (hx : x ∈ R) : ¬ G.Adj q x := fun hadj ↦
      (hmR hx).2 (hPunique hq (hRU hx) (hSsub hr) hadj hqr)
    have hwsr : ({s, r} : Finset V) = G.neighborFinset w ∩ U := by
      apply Finset.eq_of_subset_of_card_le
      · exact insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hws, hSsub hs⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hwr, hSsub hr⟩))
      · rw [card_pair hsr, hQdeg (hWQ hw)]
    have hwR {x : V} (hx : x ∈ R) : ¬ G.Adj w x := by
      intro hadj
      have hmem : x ∈ G.neighborFinset w ∩ U := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, hRU hx⟩
      rw [← hwsr] at hmem
      exact (mem_insert.mp hmem).elim (hmR hx).1 (fun h ↦ (hmR hx).2 (mem_singleton.mp h))
    have hpw : ¬ G.Adj p w := neighborhood_independent G htriangle s
      ((G.mem_neighborFinset _ _).mpr hps.symm) ((G.mem_neighborFinset _ _).mpr hws.symm)
    have hqw : ¬ G.Adj q w := neighborhood_independent G htriangle r
      ((G.mem_neighborFinset _ _).mpr hqr.symm) ((G.mem_neighborFinset _ _).mpr hwr.symm)
    have hiw := independent_insert G hi_R (fun _ ↦ hwR)
    have hiq := independent_insert G hiw (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hqw
      · exact hqR hx)
    have hip := independent_insert G hiq (by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact hnadj
      · rcases mem_insert.mp hx with rfl | hx
        · exact hpw
        · exact hpR hx)
    have hpU : p ∉ U := (mem_sdiff.mp (hPsub hp)).2
    have hqU : q ∉ U := (mem_sdiff.mp (hPsub hq)).2
    have hwU : w ∉ U := (mem_sdiff.mp (hQsub (hWQ hw))).2
    have hpw_ne : p ≠ w := fun h ↦ Finset.disjoint_left.mp hPW_disj hp (h.symm ▸ hw)
    have hqw_ne : q ≠ w := fun h ↦ Finset.disjoint_left.mp hPW_disj hq (h.symm ▸ hw)
    have hw_not : w ∉ R := fun h ↦ hwU (hRU h)
    have hq_not : q ∉ insert w R := by
      rw [mem_insert, not_or]
      exact ⟨hqw_ne, fun h ↦ hqU (hRU h)⟩
    have hp_not : p ∉ insert q (insert w R) := by
      simp only [mem_insert, not_or]
      exact ⟨hpq, hpw_ne, fun h ↦ hpU (hRU h)⟩
    have hsmall := independent_card_le G hindep hip
    rw [card_insert_of_notMem hp_not, card_insert_of_notMem hq_not,
      card_insert_of_notMem hw_not, hRcard] at hsmall
    omega
  have hWother {w s : V} (hw : w ∈ W) (hs : s ∈ S) (hws : G.Adj w s) :
      ∃ r ∈ S, r ≠ s ∧ G.Adj w r := by
    have hmem : s ∈ G.neighborFinset w ∩ S := mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hws, hs⟩
    have hcard : ((G.neighborFinset w ∩ S).erase s).card = 1 := by
      rw [card_erase_of_mem hmem, hWSdeg hw]
    obtain ⟨r, hr⟩ := Finset.card_pos.mp (by rw [hcard]; decide)
    obtain ⟨hrs, hm⟩ := mem_erase.mp hr
    exact ⟨r, (mem_inter.mp hm).2, hrs, (G.mem_neighborFinset _ _).mp (mem_inter.mp hm).1⟩
  have hSchoose {s : V} (hs : s ∈ S) : ∃ p ∈ P, G.Adj p s := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset s ∩ P).card by rw [hSPdeg hs]; decide)
    exact ⟨p, (mem_inter.mp hp).2, ((G.mem_neighborFinset _ _).mp (mem_inter.mp hp).1).symm⟩
  have hPdeg_lower {p : V} (hp : p ∈ P) : 2 ≤ (G.neighborFinset p ∩ P).card := by
    obtain ⟨s, hps⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset p ∩ S).card by rw [hPSdeg hp]; decide)
    obtain ⟨hps, hs⟩ := mem_inter.mp hps
    have hpsA := (G.mem_neighborFinset _ _).mp hps
    obtain ⟨w₁, w₂, hne, heq⟩ := Finset.card_eq_two.mp (hSWdeg hs)
    obtain ⟨hsw₁, hw₁⟩ := mem_inter.mp (show w₁ ∈ G.neighborFinset s ∩ W by simp [heq])
    obtain ⟨hsw₂, hw₂⟩ := mem_inter.mp (show w₂ ∈ G.neighborFinset s ∩ W by simp [heq])
    have hw₁s := ((G.mem_neighborFinset _ _).mp hsw₁).symm
    have hw₂s := ((G.mem_neighborFinset _ _).mp hsw₂).symm
    obtain ⟨r₁, hr₁, hr₁s, hw₁r⟩ := hWother hw₁ hs hw₁s
    obtain ⟨r₂, hr₂, hr₂s, hw₂r⟩ := hWother hw₂ hs hw₂s
    have hrne : r₁ ≠ r₂ := by
      intro heq
      subst r₂
      exact hne (common_neighbor_unique_pair G (fun x y hne hadj ↦ (hcommon x y hne hadj).2)
        hr₁s.symm (hUind (hSsub hs) (hSsub hr₁)) (G.adj_symm ((G.mem_neighborFinset _ _).mp (hSsub hs)))
        (G.adj_symm ((G.mem_neighborFinset _ _).mp (hSsub hr₁)))
        (hHmem.mp (hQsub (hWQ hw₁))).1 (hHmem.mp (hQsub (hWQ hw₂))).1
        hw₁s.symm hw₁r.symm hw₂s.symm hw₂r.symm)
    obtain ⟨p₁, hp₁, hp₁r⟩ := hSchoose hr₁
    obtain ⟨p₂, hp₂, hp₂r⟩ := hSchoose hr₂
    have hp₁_ne : p ≠ p₁ := by
      intro heq
      subst p₁
      exact hr₁s (hPunique hp (hSsub hr₁) (hSsub hs) hp₁r hpsA)
    have hp₂_ne : p ≠ p₂ := by
      intro heq
      subst p₂
      exact hr₂s (hPunique hp (hSsub hr₂) (hSsub hs) hp₂r hpsA)
    have hpp_ne : p₁ ≠ p₂ := by
      intro heq
      subst p₂
      exact hrne (hPunique hp₁ (hSsub hr₁) (hSsub hr₂) hp₁r hp₂r)
    have h₁ := hforce hp hp₁ hw₁ hp₁_ne hs hr₁ hr₁s.symm hpsA hp₁r hw₁s hw₁r
    have h₂ := hforce hp hp₂ hw₂ hp₂_ne hs hr₂ hr₂s.symm hpsA hp₂r hw₂s hw₂r
    have hsub : ({p₁, p₂} : Finset V) ⊆ G.neighborFinset p ∩ P :=
      insert_subset (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h₁, hp₁⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h₂, hp₂⟩))
    simpa only [card_pair hpp_ne] using Finset.card_le_card hsub
  have hPreg {p : V} (hp : p ∈ P) : (G.neighborFinset p ∩ P).card = 2 := by
    have hlo := hPdeg_lower hp
    by_contra! hne
    have hbig : 3 ≤ (G.neighborFinset p ∩ P).card := by omega
    have hsub : G.neighborFinset p ∩ P ⊆ P.erase p := by
      intro q hq
      obtain ⟨hpq, hqP⟩ := mem_inter.mp hq
      exact mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset _ _).mp hpq)).symm, hqP⟩
    have hfull : G.neighborFinset p ∩ P = P.erase p :=
      Finset.eq_of_subset_of_card_le hsub (by simpa [card_erase_of_mem hp, hPcard] using hbig)
    obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ P).card)
    have hqP := (mem_inter.mp hq).2
    have hlow := hPdeg_lower hqP
    have hqsub : G.neighborFinset q ∩ P ⊆ {p} := by
      intro r hr
      apply mem_singleton.mpr
      by_contra hrp
      have hrp' : r ∈ G.neighborFinset p ∩ P := by
        rw [hfull]
        exact mem_erase.mpr ⟨hrp, (mem_inter.mp hr).2⟩
      exact neighborhood_independent G htriangle p (mem_inter.mp hq).1 (mem_inter.mp hrp').1
        ((G.mem_neighborFinset _ _).mp (mem_inter.mp hr).1)
    have hsmall := Finset.card_le_card hqsub
    rw [card_singleton] at hsmall
    omega
  exact ⟨{ t := t, P := P, S := S, T := T, W := W, t_adj := htAdj, P_eq := rfl, S_eq := hS_eq
           T_eq := rfl, P_card := hPcard, S_card := hScard, T_card := hTcard, W_card := hWcard
           P_outside := hPsub, T_outside := hTH, W_outside := hWQ.trans hQsub
           P_disj_T := hTP_disj.symm, P_disj_W := hPW_disj, T_disj_W := hTW_disj, cover := hcover
           P_one_S := fun _ ↦ hPSdeg, S_one_P := fun _ ↦ hSPdeg
           T_one_S := fun _ ↦ hSTdeg, S_one_T := fun _ ↦ hTSdeg
           W_two_S := fun _ ↦ hWSdeg, P_reg := fun _ ↦ hPreg, P_has_T := fun _ ↦ hPTnonempty }⟩

end OMA.ER36

private theorem ramsey36_use_configuration (G : SimpleGraph (Fin 18)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (hdeg : ∀ x, G.degree x = 5)
    (hcommon : ∀ x y, x ≠ y → ¬ G.Adj x y →
      1 ≤ (G.neighborFinset x ∩ G.neighborFinset y).card ∧
      (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 2)
    (v : Fin 18) (F : OMA.ER36.LocalConfiguration G v)
    (F' : OMA.ER36.LocalConfiguration G F.t) : False := by
  have hupper (x y) (hne : x ≠ y) (hn : ¬ G.Adj x y) := (hcommon x y hne hn).2
  have hexternal {p q x} (hp : p ∈ F.P) (hq : q ∈ F.P) (hx : x ∉ F.P)
      (hpx : G.Adj p x) (hqx : G.Adj q x) : p = q :=
    ramsey36_no_external_common ht hupper F.P F.P_card F.P_reg hp hq hx hpx hqx
  have outside {x} (hx : x ∈ Finset.univ.erase v \ G.neighborFinset v) :
      x ≠ v ∧ ¬ G.Adj v x := by
    obtain ⟨hm, hn⟩ := mem_sdiff.mp hx
    exact ⟨(mem_erase.mp hm).1, fun h ↦ hn ((G.mem_neighborFinset _ _).mpr h)⟩
  have not_t {x} (hv : ¬ G.Adj v x) : x ≠ F.t := fun h ↦ hv (h ▸ F.t_adj)
  have nt_adj {x} (hv : x ≠ v) (hx : x ∉ F.T) : ¬ G.Adj F.t x := by
    intro h
    apply hx
    rw [F.T_eq]
    exact mem_erase.mpr ⟨hv, (G.mem_neighborFinset _ _).mpr h⟩
  have s_not_outside {x} (hs : x ∈ F.S) :
      x ∉ Finset.univ.erase v \ G.neighborFinset v := by
    rw [F.S_eq] at hs
    exact fun h ↦ (mem_sdiff.mp h).2 (mem_of_mem_erase hs)
  have s_disj_p : Disjoint F.S F.P :=
    disjoint_left.mpr fun _ hS hP ↦ s_not_outside hS (F.P_outside hP)
  have s_disj_t : Disjoint F.S F.T :=
    disjoint_left.mpr fun _ hS hT ↦ s_not_outside hS (F.T_outside hT)
  obtain ⟨eS, heS⟩ := ramsey36_matching (G := G) (F.P_card.trans F.S_card.symm)
    (fun p hp ↦ by
      obtain ⟨x,hx⟩ := (Finset.card_pos.mp (by rw [F.P_one_S p hp]; decide))
      exact ⟨x, (mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩)
    (fun hp hq hx hpx hqx ↦ (Finset.card_le_one_iff.mp (by rw [F.S_one_P _ hx]))
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpx.symm, hp⟩)
      (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hqx.symm, hq⟩))
  obtain ⟨eT, heT⟩ := ramsey36_matching (G := G) (F.P_card.trans F.T_card.symm)
    (fun p hp ↦ by
      obtain ⟨x,hx⟩ := F.P_has_T p hp
      exact ⟨x, (mem_inter.mp hx).2, (G.mem_neighborFinset _ _).mp (mem_inter.mp hx).1⟩)
    (fun hp hq hx hpx hqx ↦ hexternal hp hq
      (fun h ↦ Finset.disjoint_left.mp F.P_disj_T h hx) hpx hqx)
  have hPT (p : ↥F.P) : (G.neighborFinset p.val ∩ F.T).card = 1 := by
    have heq : G.neighborFinset p.val ∩ F.T = {(eT p).val} := by
      ext x
      constructor
      · intro hx
        obtain ⟨ha, hm⟩ := mem_inter.mp hx
        exact mem_singleton.mpr (congrArg Subtype.val ((heT p ⟨x, hm⟩).mp
          ((G.mem_neighborFinset _ _).mp ha))).symm
      · intro hx
        obtain rfl := mem_singleton.mp hx
        exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ((heT p (eT p)).mpr rfl), (eT p).property⟩
    rw [heq, card_singleton]
  have hpW (p : Fin 18) (hp : p ∈ F.P) : ∃ w ∈ F.W, G.Adj p w := by
    exact OMA.RamseyThreeSix.has_neighbor_in_fourth_part G F.cover
      (fun h ↦ (outside (F.P_outside hp)).2 h.symm)
      (fun h ↦ nt_adj (outside (F.P_outside hp)).1
        (Finset.disjoint_left.mp F.P_disj_T hp) h.symm)
      (hdeg p) (F.P_one_S _ hp) (F.P_reg _ hp) (hPT ⟨p, hp⟩)
  obtain ⟨eW, heW⟩ := ramsey36_matching (G := G) (F.P_card.trans F.W_card.symm) hpW
    (fun hp hq hx hpx hqx ↦ hexternal hp hq
      (fun h ↦ Finset.disjoint_left.mp F.P_disj_W h hx) hpx hqx)
  have hT_eq {x} (hx : ¬ G.Adj v x) :
      G.neighborFinset F.t ∩ G.neighborFinset x = G.neighborFinset x ∩ F.T := by
    ext y
    rw [F.T_eq]
    simp only [mem_inter, mem_erase, G.mem_neighborFinset]
    constructor
    · rintro ⟨ht, hx'⟩
      exact ⟨hx', fun he ↦ hx (he ▸ hx'.symm), ht⟩
    · rintro ⟨hx', _, ht⟩
      exact ⟨ht, hx'⟩
  have hP'_eq : F.P = F'.P := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      have ⟨hnv, hnvAdj⟩ := outside (F.P_outside hx)
      have hntAdj : ¬ G.Adj F.t x := nt_adj hnv (Finset.disjoint_left.mp F.P_disj_T hx)
      rw [F'.P_eq]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨not_t hnvAdj, mem_univ _⟩,
          fun h ↦ hntAdj ((G.mem_neighborFinset _ _).mp h)⟩,
        by rw [hT_eq hnvAdj]; exact hPT ⟨x, hx⟩⟩
    · rw [F.P_card, F'.P_card]
  have hWT (w : Fin 18) (hw : w ∈ F.W) : (G.neighborFinset w ∩ F.T).card = 2 := by
    have ⟨hnv, hnvAdj⟩ := outside (F.W_outside hw)
    have hntAdj : ¬ G.Adj F.t w := nt_adj hnv
      (fun h ↦ Finset.disjoint_left.mp F.T_disj_W h hw)
    have hne : w ≠ F.t := not_t hnvAdj
    have hb := hcommon F.t w hne.symm hntAdj
    rw [hT_eq hnvAdj] at hb
    have hone : (G.neighborFinset w ∩ F.T).card ≠ 1 := by
      intro h1
      have hP' : w ∈ F'.P := by
        rw [F'.P_eq]
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨hne, mem_univ _⟩,
          fun h ↦ hntAdj ((G.mem_neighborFinset _ _).mp h)⟩, by rw [hT_eq hnvAdj, h1]⟩
      exact Finset.disjoint_left.mp F.P_disj_W (hP'_eq.symm ▸ hP') hw
    omega
  have hmatched {Q : Finset (Fin 18)} (e : ↥F.P ≃ ↥Q)
      (he : ∀ p : ↥F.P, ∀ q : ↥Q, G.Adj p.1 q.1 ↔ e p = q) (i j : ↥F.P) :
      G.Adj i.1 (e j).1 ↔ i = j := (he i (e j)).trans e.injective.eq_iff
  refine ramsey36_last_contradiction ht hupper Subtype.val
    (fun i ↦ (eS i).val) (fun i ↦ (eT i).val) (fun i ↦ (eW i).val)
    (by simpa using F.P_card) (hmatched eS heS) (hmatched eT heT) (hmatched eW heW)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i j he
    exact Finset.disjoint_left.mp s_disj_p (he ▸ (eS j).property) i.property
  · intro i j he
    exact Finset.disjoint_left.mp F.P_disj_T i.property (he ▸ (eT j).property)
  · intro i j he
    exact Finset.disjoint_left.mp F.P_disj_W i.property (he ▸ (eW j).property)
  · intro i j he
    exact Finset.disjoint_left.mp s_disj_t (eS i).property (he ▸ (eT j).property)
  · intro i j he
    exact Finset.disjoint_left.mp F.T_disj_W (eT i).property (he ▸ (eW j).property)
  · intro i
    exact (OMA.RamseyThreeSix.card_neighborFinset_inter_equiv G i.val
      (Equiv.refl ↥F.P)).symm.trans (F.P_reg _ i.property)
  · intro i
    rw [← OMA.RamseyThreeSix.card_neighborFinset_inter_equiv G (eW i).val eS]
    exact F.W_two_S _ (eW i).property
  · intro i
    rw [← OMA.RamseyThreeSix.card_neighborFinset_inter_equiv G (eW i).val eT]
    exact hWT _ (eW i).property
  · intro i
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [F.S_one_T _ (eS i).property]; decide)
    obtain ⟨ha, hm⟩ := mem_inter.mp hx
    refine ⟨eT.symm ⟨x, hm⟩, ?_⟩
    rw [eT.apply_symm_apply]
    exact (G.mem_neighborFinset _ _).mp ha

theorem Deldor14.Ramsey.complete_eighteen : OMA.R_RamseyNumbers_ramsey_number_three_seven_R1.H1 := by
  intro G hbad
  classical
  obtain ⟨ht, hi⟩ := hbad
  have hdeg := OMA.ramsey36_degree_eq_five G ht hi
  have hcommon (x y : Fin 18) (hne : x ≠ y) (hn : ¬ G.Adj x y) :=
    OMA.ramsey36_common_bounds G ht hi hne hn
  let v : Fin 18 := 0
  obtain ⟨F⟩ := OMA.ER36.local_configuration G ht hi hdeg hcommon v
  obtain ⟨F'⟩ := OMA.ER36.local_configuration G ht hi hdeg hcommon F.t
  exact ramsey36_use_configuration G ht hdeg hcommon v F F'
end EighteenVertices

section SixteenVertices
/-! Building on the R(3,7) reduction and on the extremal method of Graver and
Yackel (1968), we classify rooted graphs by their independent neighbourhoods.
In a six-regular counterexample the sixteen non-neighbours of a root have
at most 33 edges. Counting quadrilaterals yields a root whose non-neighbour graph has minimum
degree at most three. Bit masks classify the extensions on thirteen bases.
For each candidate, assign integer weights to its independent five-sets.
Each five-set misses the contacts of at most one neighbour of the root,
yet every contact set misses more than a sixth of the total weight.
Graph relabellings and all finite inequalities are checked by the kernel.
The incidence-sum argument follows @TheWaler's R(3,9) reduction. -/
open SimpleGraph
namespace OMA.RamseyFinite

private def bits : List Bool → Nat
  | [] => 0
  | b::bs => 2 * bits bs + b.toNat

private theorem bits_lt (b : List Bool) : bits b < 2 ^ b.length := by
  induction b with
  | nil => decide
  | cons a l ih => cases a <;> simp [bits, pow_succ] <;> omega

private theorem bits_append (a b : List Bool) : bits (a ++ b) = bits a + 2 ^ a.length * bits b := by
  induction a with
  | nil => simp [bits]
  | cons c a ih => simp [bits, ih, pow_succ]; ring

private theorem bits_replicate_false (n : Nat) : bits (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, ih]

private theorem bits_replicate_true (n : Nat) : bits (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, bits, pow_succ]; omega

private def encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → List Nat
  | [] => []
  | v::vs => bits (vs.map fun x => decide (G.Adj v x)) :: encode G vs

private def shifted : List Nat → List Nat
  | [] => []
  | s::ss => 2 ^ ss.length * s :: shifted ss

private def attach (blocks base : List Nat) : List Nat :=
  (2 ^ blocks.length - 1) :: (shifted blocks ++ base)

private theorem contacts {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (front base : List V) (hi : ∀ x ∈ front, ∀ y ∈ front, ¬ G.Adj x y) :
    encode G (front ++ base) =
      shifted (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) ++ encode G base := by
  induction front with
  | nil => rfl
  | cons a as ih =>
    have nh (x) (hx : x∈as) := hi a (by simp) x (by simp [hx])
    have nils : as.map (fun x => decide (G.Adj a x)) = List.replicate as.length false := by
      apply List.eq_replicate_iff.mpr
      exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [nh b hb]⟩
    simp [encode, shifted, bits_append, nils, bits_replicate_false,
      ih (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))]

private theorem root_encoding {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (front base : List V) (hfront : ∀ x∈front, G.Adj r x)
    (hbase : ∀ x∈base, ¬ G.Adj r x) (ht : G.CliqueFree 3) :
    encode G (r::front++base) = attach
      (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) (encode G base) := by
  have hf : front.map (fun x => decide (G.Adj r x)) = List.replicate front.length true := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hfront b hb]⟩
  have hb : base.map (fun x => decide (G.Adj r x)) = List.replicate base.length false := by
    apply List.eq_replicate_iff.mpr
    exact ⟨by simp, fun x hx => by obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx; simp [hbase b hb]⟩
  have hi (x) (hx : x ∈ front) (y) (hy : y ∈ front) (h : G.Adj x y) : False :=
    G.isIndepSet_neighborSet_of_triangleFree ht r (hfront x hx) (hfront y hy) h.ne h
  simp [encode, attach, bits_append, hf, hb, bits_replicate_false, contacts G front base hi]
  have := bits_replicate_true front.length
  omega

private def mark {V : Type*} [DecidableEq V] (vs : List V) (s : Finset V) : Nat :=
  bits (vs.map fun x => decide (x ∈ s))

private theorem bit_form (b : Bool) (n : Nat) : Nat.bit b n = 2 * n + b.toNat := by
  cases b <;> simp [Nat.bit, Nat.two_mul]

private theorem and_mask {V : Type*} (vs : List V) (f g : V → Bool) :
    bits (vs.map f) &&& bits (vs.map g) = 0 ↔ ∀ x ∈ vs, f x = true → g x = false := by
  induction vs with
  | nil => simp [bits]
  | cons a l ih =>
    simp only [List.map_cons, bits, ← bit_form, Nat.land_bit, List.forall_mem_cons]
    rw [bit_form]
    cases f a <;> cases g a <;> simp [ih]

private def ind0 (p : Nat × Nat) : Nat × Nat := (2*p.1,p.2)
private def ind1 (p : Nat × Nat) : Nat × Nat := (2*p.1+1,p.2+1)

private def inds : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | m::rows =>
    let t := inds rows
    t.map ind0 ++ (t.filter fun p => m &&& p.1 == 0).map ind1

private theorem mark_congr {V : Type*} [DecidableEq V] (vs : List V) (s t : Finset V)
    (h : ∀ x∈vs, x∈s ↔ x∈t) : mark vs s = mark vs t := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun x hx => by simp only [h x hx])

private theorem inds_sound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) {p : Nat × Nat} (hp : p ∈ inds (encode G vs)) :
    ∃ S : Finset V, S ⊆ vs.toFinset ∧ Gᶜ.IsClique (S : Set V) ∧ p = (mark vs S,S.card) := by
  induction vs generalizing p with
  | nil =>
    simp [encode,inds] at hp
    exact ⟨∅,by simp,by simp,by simp [hp,mark,bits]⟩
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,⟨hq,hd⟩,rfl⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      exact ⟨S,by simpa using hS.trans (Finset.subset_insert a _),hI,by simp [ind0,mark,bits,ha]⟩
    · obtain ⟨S,hS,hI,rfl⟩ := ih hn'.2 hq
      have ha : a ∉ S := fun h => hn'.1 (List.mem_toFinset.mp (hS h))
      have hz := (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈S))).mp (beq_iff_eq.mp hd)
      have hi : Gᶜ.IsClique (insert a S : Finset V) := by
        rw [Finset.coe_insert, SimpleGraph.isClique_insert_of_notMem ha]
        refine ⟨hI,fun x hx => ⟨?_,?_⟩⟩
        · exact fun e => ha (e ▸ hx)
        · intro adj
          have := hz x (List.mem_toFinset.mp (hS hx)) (by simpa using adj)
          exact (of_decide_eq_false this) hx
      have hm := mark_congr l (insert a S) S (by intro x hx; simp [show x ≠ a from fun e => hn'.1 (e ▸ hx)])
      refine ⟨insert a S, by simpa using Finset.insert_subset_insert a hS, hi, ?_⟩
      simp [ind1,mark,bits,Finset.card_insert_of_notMem ha] at hm ⊢
      omega

private theorem inds_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vs : List V) (hn : vs.Nodup) (S : Finset V) (hS : S ⊆ vs.toFinset) (hI : Gᶜ.IsClique (S : Set V)) :
    (mark vs S,S.card) ∈ inds (encode G vs) := by
  induction vs generalizing S with
  | nil =>
    have e : S=∅ := Finset.subset_empty.mp (by simpa using hS)
    simp [e,encode,inds,mark,bits]
  | cons a l ih =>
    have hn' := List.nodup_cons.mp hn
    simp only [encode,inds,List.mem_append,List.mem_map,List.mem_filter]
    by_cases ha : a ∈ S
    · let T := S.erase a
      have hT : T ⊆ l.toFinset := by
        intro x hx
        have m := Finset.mem_erase.mp hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS m.2))
        exact List.mem_toFinset.mpr (h.resolve_left m.1)
      have hI' := hI.subset (show (T : Set V) ⊆ (S : Set V) from Finset.erase_subset ..)
      have hmark := mark_congr l S T (by intro x hx; simp [T,show x≠a from fun e => hn'.1 (e ▸ hx)])
      have hcard : T.card + 1 = S.card := Finset.card_erase_add_one ha
      right
      refine ⟨(mark l T,T.card),⟨ih hn'.2 T hT hI', ?_⟩,?_⟩
      · apply beq_iff_eq.mpr
        apply (and_mask l (fun x => decide (G.Adj a x)) (fun x => decide (x∈T))).mpr
        intro x _ hx
        apply decide_eq_false
        intro hm
        have hmem := Finset.mem_erase.mp hm
        exact (hI ha hmem.2 hmem.1.symm).2 (of_decide_eq_true hx)
      · simp [ind1,mark,bits,ha,hcard] at hmark ⊢
        omega
    · have hT : S ⊆ l.toFinset := by
        intro x hx
        have h := List.mem_cons.mp (List.mem_toFinset.mp (hS hx))
        exact List.mem_toFinset.mpr (h.resolve_left (fun e => ha (e ▸ hx)))
      exact Or.inl ⟨_,ih hn'.2 S hT hI,by simp [ind0,mark,bits,ha]⟩


private def countBits : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => (x%2) + countBits n (x/2)

private def bump (m : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => (x+m%2)::bump (m/2) xs

private def degrees : List Nat → List Nat
  | [] => []
  | m::ms => countBits ms.length m :: bump m (degrees ms)

private def sizeAt {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) (x : V) :=
  (vs.filter fun y => decide (G.Adj x y)).length

private theorem half_step (x : Nat) : (2*x+1)/2=x := by omega

private theorem count_map {V : Type*} (vs : List V) (f : V → Bool) :
    countBits vs.length (bits (vs.map f)) = (vs.filter f).length := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    cases ha : f a <;> simp [countBits,bits,ha,ih,half_step]
    omega

private theorem bump_map {V : Type*} (vs : List V) (f : V → Bool) (d : V → Nat) :
    bump (bits (vs.map f)) (vs.map d) = vs.map (fun x => d x + (f x).toNat) := by
  induction vs with
  | nil => rfl
  | cons a l ih => cases ha : f a <;> simp [bump,bits,ha,ih,half_step]

private theorem encode_length {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    (encode G vs).length=vs.length := by induction vs with | nil => rfl | cons a as ih => simp [encode,ih]

private theorem degrees_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (vs : List V) :
    degrees (encode G vs) = vs.map (sizeAt G vs) := by
  induction vs with
  | nil => rfl
  | cons a l ih =>
    simp only [encode,degrees,encode_length,count_map,ih,bump_map,List.map_cons,List.cons.injEq]
    refine ⟨by simp [sizeAt], List.map_congr_left ?_⟩
    intro x _
    by_cases h : G.Adj a x <;> simp [sizeAt,h,G.adj_comm x a]

private theorem sizeAt_finset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {vs : List V} (hn : vs.Nodup) (x : V) :
    sizeAt G vs x = (vs.toFinset.filter (G.Adj x)).card := by
  have h := List.toFinset_filter vs (fun y => decide (G.Adj x y))
  simp only [decide_eq_true_eq] at h
  rw [← h, List.toFinset_card_of_nodup (hn.filter _)]
  rfl


private def Small {V : Type*} (G : SimpleGraph V) (A : Finset V) (k : Nat) :=
  ∀ I ⊆ A, Gᶜ.IsClique (I : Set V) → I.card < k

private theorem row_mark {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (base : List V) (x : V) :
    bits (base.map fun y => decide (G.Adj x y)) = mark base (base.toFinset.filter (G.Adj x)) := by
  unfold mark
  congr 1
  exact List.map_congr_left (fun y hy => by simp [hy])

private theorem neighbors_small {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (x : V) :
    Gᶜ.IsClique ((A.filter (G.Adj x) : Finset V) : Set V) := by
  rw [G.isClique_compl]
  intro y hy z hz hn
  exact G.isIndepSet_neighborSet_of_triangleFree ht x (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2 hn

private theorem degrees_bound {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (A : Finset V) (k : Nat) (hs : Small G A k)
    (l : List V) (hn : l.Nodup) (hsub : l.toFinset ⊆ A) :
    (degrees (encode G l)).all (· < k) = true := by
  rw [degrees_encode, List.all_eq_true]
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  simp only [decide_eq_true_eq, sizeAt_finset G hn]
  exact hs _ ((Finset.filter_subset _ _).trans hsub) (neighbors_small G ht _ x)

private def okContacts (k : Nat) (isets : List (Nat × Nat)) (cs : List Nat) : Bool :=
  isets.all fun p => p.2 + (cs.filter fun v => v &&& p.1 == 0).length < k

private theorem ok_contacts {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k : Nat) (hs : Small G A k) (front base : List V)
    (hn : (front++base).Nodup) (hsub : (front++base).toFinset ⊆ A)
    (hi : Gᶜ.IsClique (front.toFinset : Set V)) :
    okContacts k (inds (encode G base)) (front.map fun x => bits (base.map fun y => decide (G.Adj x y))) := by
  rw [okContacts,List.all_eq_true]
  intro q hq
  obtain ⟨hh,hb,hd⟩ := List.nodup_append.mp hn
  obtain ⟨S,hS,hI,rfl⟩ := inds_sound G base hb hq
  let pred (v : V) : Bool := bits (base.map fun y => decide (G.Adj v y)) &&& mark base S == 0
  let F := front.filter pred
  have hF (x) (hx : x∈F) : x∈front := (List.mem_filter.mp hx).1
  have sep (x) (hx : x∈F) (y) (hy : y∈S) : Gᶜ.Adj x y := by
    have hx' := List.mem_filter.mp hx
    have hy' := List.mem_toFinset.mp (hS hy)
    have neq : x ≠ y := hd x hx'.1 y hy'
    exact ⟨neq,fun ha => by
      have e := (and_mask base (fun z => decide (G.Adj x z)) (fun z => decide (z ∈ S))).mp
        (beq_iff_eq.mp hx'.2) y hy' (by simpa using ha)
      exact of_decide_eq_false e hy⟩
  have sub : F.toFinset ∪ S ⊆ A := by
    apply Finset.union_subset
    · exact fun x hx => hsub (by simp [hF x (List.mem_toFinset.mp hx)])
    · exact fun x hx => hsub (by simp [List.mem_toFinset.mp (hS hx)])
  have together : Gᶜ.IsClique ((F.toFinset ∪ S : Finset V) : Set V) := by
    rw [Finset.coe_union, SimpleGraph.IsClique, Set.pairwise_union]
    refine ⟨hi.subset ?_,hI,?_⟩
    · exact fun x hx => List.mem_toFinset.mpr (hF x (List.mem_toFinset.mp hx))
    · intro x hx y hy _
      exact ⟨sep x (List.mem_toFinset.mp hx) y hy,(sep x (List.mem_toFinset.mp hx) y hy).symm⟩
  have dis : Disjoint F.toFinset S := Finset.disjoint_left.mpr fun x hx hy =>
    (sep x (List.mem_toFinset.mp hx) x hy).ne rfl
  have w := hs _ sub together
  rw [Finset.card_union_of_disjoint dis,List.toFinset_card_of_nodup (hh.filter _)] at w
  simp only [decide_eq_true_eq,List.filter_map,List.length_map]
  change S.card + F.length < k
  simpa only [F, Nat.add_comm S.card] using w


private theorem bit_and {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) &&& bits (l.map g) = bits (l.map fun x => f x && g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.land_bit,ih]

private theorem bit_or {α : Type*} (l : List α) (f g : α → Bool) :
    bits (l.map f) ||| bits (l.map g) = bits (l.map fun x => f x || g x) := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => simp only [List.map_cons,bits,← bit_form,Nat.lor_bit,ih]

private def compat (I : List (Nat × Nat)) (a : Nat) := bits (I.map fun p => a &&& p.1 == 0)
private def universal (I : List (Nat × Nat)) := bits (I.map fun _=>true)
private def threshold (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) :=
  bits (I.map fun p => decide (k≤p.2 + (acc.filter fun a => a &&& p.1 == 0).length+j))

private theorem saturated (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (j : Nat) (h : k≤j) :
    threshold k I acc j=universal I := by
  unfold threshold universal
  congr 1
  apply List.map_congr_left
  intro p _
  simp only [decide_eq_true_eq]; omega

private theorem threshold_cons (k : Nat) (I : List (Nat × Nat)) (a : Nat) (acc : List Nat) (j : Nat) :
    threshold k I (a::acc) j = threshold k I acc j ||| (compat I a &&& threshold k I acc (j+1)) := by
  unfold threshold compat
  rw [bit_and,bit_or]
  congr 1
  apply List.map_congr_left
  intro p _
  apply Bool.eq_iff_iff.mpr
  by_cases e : a &&& p.1=0 <;> simp [e] <;> omega

private def cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,j => threshold k I acc j :: cells k I acc n (j+1)

private def tick (u m : Nat) : List Nat → List Nat
  | [] => []
  | a::as => (a ||| (m &&& as.headD u)) :: tick u m as

private theorem tick_cells (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a n j : Nat) (h : k ≤ j+n) :
    tick (universal I) (compat I a) (cells k I acc n j) = cells k I (a::acc) n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    simp only [cells,tick,List.cons.injEq]
    refine ⟨?_,ih (j+1) (by omega)⟩
    rw [threshold_cons]
    cases n with
    | zero => simp [cells,saturated k I acc (j+1) (by omega)]
    | succ n => rfl

private theorem can_add (k : Nat) (I : List (Nat × Nat)) (acc : List Nat) (a : Nat)
    (h : okContacts k I (a::acc)) : compat I a &&& threshold k I acc 1=0 := by
  apply (and_mask I _ _).mpr
  intro p hp e
  have b := List.all_eq_true.mp h p hp
  simp only [List.filter_cons,e,if_true,List.length_cons,decide_eq_true_eq] at b
  apply decide_eq_false
  omega

private def traverse (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool) :
    Nat → Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0,_,acc,_ => if ending acc then [acc] else []
  | fuel+1,lo,acc,st => opts.flatMap fun a =>
    if lo ≤ a.1 && a.2 &&& st.headD u == 0 then
      traverse opts u ending fuel a.1 (a::acc) (tick u a.2 st) else []

private theorem traverse_complete (opts : List (Nat × Nat)) (I : List (Nat × Nat)) (k : Nat) (hk : 0<k)
    (ending : List (Nat × Nat) → Bool) (next acc : List (Nat × Nat)) (lo : Nat)
    (hc : ∀ a∈next,a∈opts) (vals : ∀ a∈next,a.2=compat I a.1)
    (hl : ∀ a∈next,lo≤a.1) (hs : next.Pairwise (fun a b => a.1 ≤ b.1))
    (hg : ∀ u w,next=u++w → okContacts k I ((u.reverse++acc).map Prod.fst)) (hf : ending (next.reverse++acc)) :
    next.reverse++acc ∈ traverse opts (universal I) ending next.length lo acc (cells k I (acc.map Prod.fst) k 1) := by
  induction next generalizing acc lo with
  | nil => simpa [traverse,hf] using hf
  | cons a rest ih =>
    simp only [List.length_cons,traverse,List.mem_flatMap]
    refine ⟨a,hc a (by simp),?_⟩
    have hd : (cells k I (acc.map Prod.fst) k 1).headD (universal I)=threshold k I (acc.map Prod.fst) 1 := by
      cases k with | zero => omega | succ k => rfl
    have an := vals a (by simp)
    have allow := can_add k I (acc.map Prod.fst) a.1 (by simpa using hg [a] rest rfl)
    simp only [hl a (by simp),decide_true,Bool.true_and,an,hd,allow,beq_self_eq_true,if_true,tick_cells k I (acc.map Prod.fst) a.1 k 1 (by omega)]
    simpa [List.append_assoc] using ih (a::acc) a.1 (fun x hx => hc x (by simp [hx]))
      (fun x hx => vals x (by simp [hx])) (List.pairwise_cons.mp hs).1 (List.pairwise_cons.mp hs).2
      (by intro u w h; simpa [List.append_assoc] using hg (a::u) w (by simp [h]))
      (by simpa [List.append_assoc] using hf)


private def contactsOf {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (base front : List V) :=
  front.map fun x => bits (base.map fun y => decide (G.Adj x y))

private def usable (k d : Nat) (base : List Nat) : List Nat :=
  ((inds base).filter fun p => d ≤ p.2+1 && p.2+1 < k).map Prod.fst

private def guardRows (k : Nat) (base : List Nat) (isets : List (Nat × Nat)) (cs : List Nat) :=
  okContacts k isets cs && (degrees (shifted cs ++ base)).all (·<k)

private def tagged (k d : Nat) (base : List Nat) :=
  (usable k d base).map fun x => (x,compat (inds base) x)

private def assemble (_k d : Nat) (base : List Nat) (opts : List (Nat × Nat)) (bits0 : Nat) (lims : List Nat) :=
  let ending := fun cs : List (Nat × Nat) => (degrees (attach (cs.reverse.map Prod.fst) base)).all (d≤·)
  (traverse opts bits0 ending d 0 [] lims).map (fun cs => attach (cs.reverse.map Prod.fst) base)

private def grow (k d : Nat) (base : List Nat) : List (List Nat) :=
  assemble k d base (tagged k d base) (universal (inds base)) (cells k (inds base) [] k 1)

private theorem grow_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    encode G (r::front++base) ∈ grow k d (encode G base) := by
  let cs := contactsOf G base front
  have split := root_encoding G r front base ha hb ht
  change encode G (r::front++base) = attach cs (encode G base) at split
  have hbnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1
  have hc (s) (mem : s ∈ cs) : s ∈ usable k d (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    let S := base.toFinset.filter (G.Adj x)
    have row := inds_complete G base hbnd S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have m := hcount x hx
    rw [sizeAt_finset G hbnd] at m
    change bits (base.map fun y => decide (G.Adj x y)) ∈ _
    rw [row_mark]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨row,by simpa [S] using m⟩,rfl⟩
  have guard_ (u w : List Nat) (h : cs=u++w) : guardRows k (encode G base) (inds (encode G base)) u := by
    let sl := front.take u.length
    have hu : contactsOf G base sl = u := by
      change (front.take u.length).map _=u
      rw [List.map_take, show front.map _=u++w from h, List.take_left]
    have ssub := (List.take_sublist u.length front).append (List.Sublist.refl base)
    have nodup : (sl++base).Nodup := (List.nodup_cons.mp hn).2.sublist ssub
    have sub : (sl++base).toFinset ⊆ A := by
      intro x hx
      rw [← hall]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (ssub.subset (List.mem_toFinset.mp hx)))
    have ha' (x) (hx : x∈sl) := ha x ((List.take_sublist u.length front).subset hx)
    have indep : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [G.isClique_compl]
      intro x hx y hy hxy
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x (List.mem_toFinset.mp hx)) (ha' y (List.mem_toFinset.mp hy)) hxy
    have em := contacts G sl base (by intro x hx y hy adj; exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x hx) (ha' y hy) adj.ne adj)
    change encode G (sl++base)=shifted (contactsOf G base sl)++encode G base at em
    rw [← hu]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok_contacts G A k hs sl base nodup sub indep,?_⟩
    rw [← em]
    exact degrees_bound G ht A k hs _ nodup sub
  have final_ : (degrees (attach cs (encode G base))).all (d≤·) = true := by
    rw [← split,degrees_encode,List.all_eq_true]
    intro n hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [decide_eq_true_eq,sizeAt_finset G hn,hall] using hmin x (hall ▸ List.mem_toFinset.mpr hx)
  have csl : cs.length=d := by simp [cs,contactsOf,hd]
  let base' := encode G base
  let tag (x : Nat) := (x,compat (inds base') x)
  let ts := cs.map tag
  have ret (ss : List Nat) : (ss.map tag).map Prod.fst = ss := by simp [tag,Function.comp_def]
  have tg (a) (ma : a∈ts) : a ∈ tagged k d base' := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ma
    exact List.mem_map.mpr ⟨x,hc x hx,rfl⟩
  have gg (u w : List (Nat × Nat)) (h : ts=u++w) : okContacts k (inds base') (u.reverse.map Prod.fst) := by
    let sl := cs.take u.length
    have split_ : cs=sl++cs.drop u.length := (List.take_append_drop u.length cs).symm
    have hu : sl.map tag=u := by
      change (cs.take u.length).map tag=u
      rw [List.map_take,show cs.map tag=u++w from h,List.take_left]
    have gh := Bool.and_eq_true_iff.mp (guard_ sl (cs.drop u.length) split_)
    rw [← hu,List.map_reverse,ret]
    simpa [okContacts] using gh.1
  have tslen : ts.length=d := by simp [ts,csl]
  have tsord : ts.Pairwise (fun a b => a.1 ≤ b.1) := List.pairwise_map.mpr horder
  rw [split]
  apply List.mem_map.mpr
  refine ⟨ts.reverse,?_,by simp [ts,ret]⟩
  have hk : 0<k := hs ∅ (by simp) (by simp)
  simpa only [List.append_nil,tslen,List.map_nil] using traverse_complete (tagged k d base') (inds base') k hk
    (fun u => (degrees (attach (u.reverse.map Prod.fst) base')).all (d≤·)) ts [] 0 tg
    (by intro a ha; obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha; rfl) (by simp) tsord
    (by simpa using gg) (by simpa only [List.append_nil,List.reverse_reverse,ts,ret,base'] using final_)

private def levels (norm : List Nat → List Nat) : Nat → Nat → Nat → List (List Nat)
  | 0,_,_ => []
  | k+1,n,cap => if n=0 then [[]] else
    ((List.range (min cap (min k (n-1)) + 1)).flatMap fun d =>
      (levels norm k (n-1-d) (k-1)).flatMap fun base => (grow (k+1) d base).map norm).eraseDups

private theorem sorted_neigh {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (N : Finset V) (base : List V) :
    ∃ l : List V, l.Nodup ∧ l.toFinset=N ∧ (contactsOf G base l).Pairwise (·≤·) := by
  let key (x : V) := bits (base.map fun y => decide (G.Adj x y))
  let ord (a b : V) := decide (key a ≤ key b)
  let l := N.toList.mergeSort ord
  have h := List.mergeSort_perm N.toList ord
  refine ⟨l,h.nodup_iff.mpr N.nodup_toList,?_,?_⟩
  · ext x
    simp [l]
  · have htr (a b c) : ord a b → ord b c → ord a c := by simp only [ord,decide_eq_true_eq]; omega
    have htot (a b) : ord a b || ord b a := by simp [ord,le_total]
    have sort_ := List.pairwise_mergeSort htr htot N.toList
    apply List.pairwise_map.mpr
    simpa only [ord,decide_eq_true_eq] using sort_

private theorem levels_complete {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (hnorm : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ encode G l'=norm (encode G l))
    (k : Nat) (A : Finset V) (cap : Nat) (hs : Small G A k)
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap) :
    ∃ vs : List V, vs.Nodup ∧ vs.toFinset=A ∧ encode G vs ∈ levels norm k A.card cap := by
  induction k generalizing A cap with
  | zero => have h := hs ∅ (by simp) (by simp); simp at h
  | succ k ih =>
    by_cases empty : A=∅
    · subst A; exact ⟨[],by simp,by simp,by simp [encode,levels]⟩
    have non := Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) non
    let N := A.filter (G.Adj r)
    let B := A \ insert r N
    let d := N.card
    have hNr : r∉N := by simp [N]
    have hNA : N⊆A := Finset.filter_subset ..
    have hBA : B⊆A := Finset.sdiff_subset
    have hu' : d≤cap := by obtain ⟨x,hx,hh⟩ := hu non; exact (hmin x hx).trans hh
    have hdk : d≤k := Nat.le_of_lt_succ (hs N hNA (neighbors_small G ht A r))
    have hBcard : B.card + d + 1 = A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hr hNA)
      rw [Finset.card_insert_of_notMem hNr] at hh
      omega
    have rB : r∉B := by simp [B]
    have hbase (x) (hx : x∈B) : ¬G.Adj r x := by
      have h := Finset.mem_sdiff.mp hx
      exact fun ha => h.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1,ha⟩))
    have noK : Small G B k := by
      intro S hS hI
      have rn : r∉S := fun h => rB (hS h)
      have indep : Gᶜ.IsClique (insert r S : Finset V) := by
        rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
        exact ⟨hI,fun x hx => ⟨fun e => rn (e ▸ hx),hbase x (hS hx)⟩⟩
      have hh := hs (insert r S) (Finset.insert_subset hr (hS.trans hBA)) indep
      rw [Finset.card_insert_of_notMem rn] at hh
      omega
    obtain ⟨base,hbn,hb,cls⟩ := ih B (k-1) noK (by
      rintro ⟨x,hx⟩
      have mm := noK (B.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht B x)
      exact ⟨x,hx,by omega⟩)
    obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
    have ha (x) (hx : x∈front) : G.Adj r x := (Finset.mem_filter.mp (hf ▸ List.mem_toFinset.mpr hx)).2
    have hnot (x) (hx : x∈base) := hbase x (hb ▸ List.mem_toFinset.mpr hx)
    have dl : front.length=d := by rw [← List.toFinset_card_of_nodup hfn,hf]
    have nodup : (r::front++base).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · change r ∉ front++base
        rw [List.mem_append,not_or]
        exact ⟨fun h => hNr (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
      · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
    have cover : (r::front++base).toFinset=A := by
      ext x
      simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
      have h1 : x=r → x∈A := fun h => h ▸ hr
      have h2 : x∈N → x∈A := fun h => hNA h
      grind
    have hcount (x) (hx : x∈front) : d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1 := by
      have xN : x∈N := hf ▸ List.mem_toFinset.mpr hx
      have adj := ha x hx
      have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_sdiff,B]
        constructor
        · rintro ⟨yA,xy⟩
          by_cases yr : y=r
          · exact Or.inl yr
          · exact Or.inr ⟨⟨yA,not_or.mpr ⟨yr,fun yN => G.isIndepSet_neighborSet_of_triangleFree ht r adj (Finset.mem_filter.mp yN).2 xy.ne xy⟩⟩,xy⟩
        · rintro (rfl|⟨⟨yA,_⟩,xy⟩)
          · exact ⟨hr,adj.symm⟩
          · exact ⟨yA,xy⟩
      have mm := hmin x (hNA xN)
      have mx := hs (A.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht A x)
      have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
      rw [eq,Finset.card_insert_of_notMem rn] at mm mx
      rw [sizeAt_finset G hbn,hb]
      exact ⟨mm,mx⟩
    have grown := grow_complete G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    obtain ⟨l,hperm,heq⟩ := hnorm (r::front++base)
    refine ⟨l,hperm.nodup_iff.mpr nodup,?_,?_⟩
    · rw [← cover]
      ext x
      exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
    · rw [heq,levels,if_neg (Finset.card_ne_zero.mpr non)]
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      refine ⟨d,List.mem_range.mpr (by omega),List.mem_flatMap.mpr ⟨encode G base,?_,List.mem_map.mpr ⟨_,grown,rfl⟩⟩⟩
      simpa only [show A.card-1-d=B.card by omega] using cls



private def getNat : Nat → List Nat → Nat
  | _, [] => 0
  | 0, x :: _ => x
  | n + 1, _ :: xs => getNat n xs

private def adjOf (rows : List Nat) (i j : Nat) : Bool :=
  if i < j then (getNat i rows).testBit (j - i - 1)
  else if j < i then (getNat j rows).testBit (i - j - 1)
  else false

private def permRows (rows : List Nat) : List Nat → List Nat
  | [] => []
  | i :: is => bits (is.map fun j => adjOf rows i j) :: permRows rows is

private def isPerm (n : Nat) (p : List Nat) : Bool :=
  p.length == n && (List.range n).all (fun i => p.any (· == i))

private theorem bits_testBit (bs : List Bool) (k : Nat) (hk : k < bs.length) :
    (bits bs).testBit k = bs[k] := by
  induction bs generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => cases b <;> simp [bits, Nat.testBit]
    | succ k =>
      have hk' : k < bs.length := by simpa using hk
      change (2 * bits bs + b.toNat).testBit (k + 1) = bs[k]
      rw [Nat.testBit_add_one]
      cases b <;> simpa [half_step] using ih k hk'

private theorem getNat_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (i : Nat) (hi : i < l.length) :
    getNat i (encode G l) = bits ((l.drop (i + 1)).map fun x => decide (G.Adj l[i] x)) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
    cases i with
    | zero => simp [encode, getNat]
    | succ i => simpa [encode, getNat] using ih i (by simpa using hi)

private theorem adjOf_encode {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (l : List V) (i j : Nat) (hi : i < l.length) (hj : j < l.length) :
    adjOf (encode G l) i j = decide (G.Adj l[i] l[j]) := by
  unfold adjOf
  by_cases hlt : i < j
  · simp only [hlt, if_true, getNat_encode G l i hi]
    have hlen : j - i - 1 < ((l.drop (i + 1)).map fun x => decide (G.Adj l[i] x)).length := by
      simp; omega
    rw [bits_testBit _ _ hlen]
    simp only [List.getElem_map, List.getElem_drop]
    have hidx : i + 1 + (j - i - 1) = j := by omega
    simp [hidx]
  · simp only [hlt, if_false]
    by_cases hgt : j < i
    · simp only [hgt, if_true, getNat_encode G l j hj]
      have hlen : i - j - 1 < ((l.drop (j + 1)).map fun x => decide (G.Adj l[j] x)).length := by
        simp; omega
      rw [bits_testBit _ _ hlen]
      simp only [List.getElem_map, List.getElem_drop]
      have hidx : j + 1 + (i - j - 1) = i := by omega
      simp only [hidx]
      exact decide_eq_decide.mpr (G.adj_comm _ _)
    · have hij : i = j := by omega
      subst hij
      simp

private theorem isPerm_perm (n : Nat) (p : List Nat) (h : isPerm n p = true) :
    p.Perm (List.range n) := by
  obtain ⟨hlen, hall⟩ := Bool.and_eq_true_iff.mp h
  have hlen' : p.length = n := beq_iff_eq.mp hlen
  have hmem : ∀ i ∈ List.range n, i ∈ p := by
    intro i hi
    obtain ⟨x, hx, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hall i hi)
    exact (beq_iff_eq.mp heq) ▸ hx
  have hnd : (List.range n).Nodup := List.nodup_range
  have hsublist : (List.range n).toFinset ⊆ p.toFinset := by
    intro x hx; exact List.mem_toFinset.mpr (hmem x (List.mem_toFinset.mp hx))
  have hcard_le : p.toFinset.card ≤ p.length := List.toFinset_card_le p
  have hrcard : (List.range n).toFinset.card = n := by
    rw [List.toFinset_card_of_nodup hnd, List.length_range]
  have hcard_eq : p.toFinset.card = p.length := by
    have := Finset.card_le_card hsublist
    omega
  have hpnd : p.Nodup := by
    have go (q : List Nat) (hq : q.toFinset.card = q.length) : q.Nodup := by
      induction q with
      | nil => exact List.nodup_nil
      | cons a l ih =>
        by_cases ha : a ∈ l
        · have heq : (a :: l).toFinset = l.toFinset := by
            ext x; simp only [List.mem_toFinset, List.mem_cons]; exact ⟨fun h => h.elim (· ▸ ha) id, Or.inr⟩
          have hle := List.toFinset_card_le l
          rw [heq] at hq; simp at hq; omega
        · rw [List.toFinset_cons, Finset.card_insert_of_notMem (by simpa using ha)] at hq
          exact List.nodup_cons.mpr ⟨ha, ih (by simpa using hq)⟩
    exact go p hcard_eq
  have hfeq : (List.range n).toFinset = p.toFinset :=
    Finset.eq_of_subset_of_card_le hsublist (by omega)
  exact (List.perm_ext_iff_of_nodup hpnd hnd).mpr fun x => by
    rw [← List.mem_toFinset, ← List.mem_toFinset, hfeq]

private theorem permRows_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : List Nat) (l : List V) (hp : isPerm l.length p = true) :
    ∃ l' : List V, l'.Perm l ∧ encode G l' = permRows (encode G l) p := by
  have hperm : p.Perm (List.range l.length) := isPerm_perm l.length p hp
  have hlt : ∀ i ∈ p, i < l.length := fun i hi => List.mem_range.mp (hperm.subset hi)
  cases l with
  | nil =>
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hperm.length_eq)
    subst hp0
    exact ⟨[], .refl _, rfl⟩
  | cons v₀ vs =>
    let l := v₀ :: vs
    let f (i : Nat) : V := l.getD i v₀
    have hf (i : Nat) (hi : i < l.length) : f i = l[i] := by
      simp [f, List.getElem?_eq_getElem hi]
    have hmap_range : (List.range l.length).map f = l := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, List.getElem_range]
      exact hf i (by simpa using hi)
    refine ⟨p.map f, ?_, ?_⟩
    · have hm := hperm.map f
      rwa [hmap_range] at hm
    · clear hperm hmap_range hp
      induction p with
      | nil => rfl
      | cons i is ih =>
        have hi : i < l.length := hlt i (by simp)
        have his : ∀ j ∈ is, j < l.length := fun j hj => hlt j (by simp [hj])
        simp only [List.map_cons, encode, permRows, List.cons.injEq]
        refine ⟨?_, ih his⟩
        congr 1
        rw [List.map_map]
        apply List.map_congr_left
        intro j hj
        simp only [Function.comp_def, hf i hi, hf j (his j hj)]
        exact (adjOf_encode G l i j hi (his j hj)).symm

private theorem degrees_length (g : List Nat) : (degrees g).length=g.length := by
  have step (xs : List Nat) (m : Nat) : (bump m xs).length=xs.length := by
    induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,ih]
  induction g with | nil => rfl | cons a g ih => simp [degrees,step,ih]

private theorem bump_sum (xs : List Nat) (m : Nat) : (bump m xs).sum=xs.sum+countBits xs.length m := by
  induction xs generalizing m with | nil => rfl | cons a xs ih => simp [bump,countBits,ih]; omega

private def edges_ : List Nat → Nat
  | [] => 0
  | m::t => countBits t.length m + edges_ t

private theorem energy (rows : List Nat) : (degrees rows).sum=2*edges_ rows := by
  induction rows with
  | nil => rfl
  | cons m t ih => simp [degrees,edges_,bump_sum,degrees_length,ih]; omega

private theorem count_shift (n a j : Nat) : countBits (j+n) (2^j*a)=countBits n a := by
  induction j with
  | zero => simp
  | succ j ih =>
    have e : 2^(j+1)*a=2*(2^j*a) := by rw [pow_succ]; ring
    rw [Nat.succ_add,countBits,e]
    simp [ih]

private theorem count_full (d n : Nat) : countBits (d+n) (2^d-1)=d := by
  induction d with
  | zero =>
    have h (t : Nat) : countBits t 0=0 := by induction t with | zero => rfl | succ k ih => simp [countBits,ih]
    simp [h]
  | succ d ih =>
    have hp : 0 < 2^d := Nat.two_pow_pos _
    have split : 2^(d+1)-1=2*(2^d-1)+1 := by rw [pow_succ]; omega
    rw [Nat.succ_add,countBits,split,half_step,ih]
    omega

private theorem shifted_length (xs : List Nat) : (shifted xs).length=xs.length := by
  induction xs with | nil => rfl | cons a xs ih => simp [shifted,ih]

private theorem edges_attached (xs b : List Nat) : edges_ (attach xs b) =
    xs.length + (xs.map (countBits b.length)).sum + edges_ b := by
  have h (ls : List Nat) : edges_ (shifted ls++b)=(ls.map (countBits b.length)).sum+edges_ b := by
    induction ls with
    | nil => simp [shifted]
    | cons a ls ih => simp [shifted,edges_,shifted_length,count_shift,ih,Nat.add_assoc]
  simp [attach,edges_,shifted_length,count_full,h,Nat.add_assoc]


private def weighted (cost : Nat × Nat → Nat) (xs : List (Nat × Nat)) := (xs.map cost).sum

private theorem trace_size (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool)
    (cost : Nat × Nat → Nat) (floor : Nat) (positive : ∀ a∈opts,floor≤cost a)
    (n lo : Nat) (acc : List (Nat × Nat)) (st : List Nat) {xs : List (Nat × Nat)}
    (hx : xs∈traverse opts u ending n lo acc st) :
    xs.length = acc.length+n ∧ weighted cost acc+n*floor≤weighted cost xs := by
  induction n generalizing lo acc st with
  | zero =>
    simp only [traverse] at hx
    split at hx
    · obtain rfl := List.mem_singleton.mp hx
      simp
    · contradiction
  | succ n ih =>
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    split at mem
    · obtain ⟨lh,wh⟩ := ih _ _ _ mem
      have h := positive a ha
      simp only [List.length_cons,weighted,List.map_cons,List.sum_cons] at lh wh ⊢
      rw [Nat.succ_mul]
      omega
    · contradiction

private def trimmed (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool)
    (cost : Nat × Nat → Nat) (floor : Nat) : Nat → Nat → Nat → List (Nat × Nat) → List Nat → List (List (Nat × Nat))
  | 0,_,_,acc,_ => if ending acc then [acc] else []
  | n+1,lo,budget,acc,st => if (n+1)*floor≤budget then opts.flatMap fun a =>
    if lo≤a.1 && a.2 &&& st.headD u == 0 && cost a ≤ budget then
      trimmed opts u ending cost floor n a.1 (budget-cost a) (a::acc) (tick u a.2 st) else []
    else []

private theorem trace_trim (opts : List (Nat × Nat)) (u : Nat) (ending : List (Nat × Nat) → Bool)
    (cost : Nat × Nat → Nat) (floor : Nat) (positive : ∀ a∈opts,floor≤cost a)
    (n lo budget : Nat) (acc : List (Nat × Nat)) (st : List Nat) {xs : List (Nat × Nat)}
    (hx : xs∈traverse opts u ending n lo acc st) (hw : weighted cost xs≤budget+weighted cost acc) :
    xs∈trimmed opts u ending cost floor n lo budget acc st := by
  induction n generalizing lo budget acc st with
  | zero => exact hx
  | succ n ih =>
    have needed := (trace_size opts u ending cost floor positive _ _ _ _ hx).2
    have enough : (n+1)*floor ≤ budget := by omega
    simp only [trimmed,if_pos enough,List.mem_flatMap]
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    split at mem
    next hok =>
      have lower := (trace_size opts u ending cost floor positive _ _ _ _ mem).2
      have e : weighted cost (a::acc)=cost a+weighted cost acc := rfl
      rw [e] at lower
      have haff : cost a≤budget := by omega
      refine ⟨a,ha,?_⟩
      simp only [hok,Bool.true_and,haff,decide_true,if_true]
      exact ih _ (budget-cost a) _ _ mem (by rw [e]; omega)
    next => contradiction

private def costAt (b : List Nat) (a : Nat × Nat) := countBits b.length a.1
private def cutGrow (d edgeBound : Nat) (base : List Nat) (opts : List (Nat × Nat)) (u : Nat) (lims : List Nat) :=
  let ending := fun cs : List (Nat × Nat) => (degrees (attach (cs.reverse.map Prod.fst) base)).all (d≤·)
  (trimmed opts u ending (costAt base) (d-1) d 0 (edgeBound-edges_ base-d) [] lims).map
    (fun cs => attach (cs.reverse.map Prod.fst) base)

private theorem cut_contains {k d edgeBound : Nat} {base : List Nat} {opts : List (Nat × Nat)} {u : Nat} {lims g : List Nat}
    (minimum : ∀ a∈opts,d-1≤costAt base a)
    (hg : g∈assemble k d base opts u lims) (he : edges_ g ≤ edgeBound) :
    g∈cutGrow d edgeBound base opts u lims := by
  obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hg
  have sz := (trace_size opts u _ (costAt base) (d-1) minimum _ _ _ _ hx).1
  have ln : xs.length=d := by simpa using sz
  rw [edges_attached] at he
  have sum' : ((xs.reverse.map Prod.fst).map (countBits base.length)).sum = weighted (costAt base) xs := by
    simp [weighted,List.map_reverse,List.sum_reverse,Function.comp_def]
    rfl
  rw [sum'] at he
  simp only [List.length_map,List.length_reverse,ln] at he
  apply List.mem_map.mpr
  refine ⟨xs,trace_trim _ _ _ _ _ minimum _ _ _ _ _ hx ?_,rfl⟩
  change weighted (costAt base) xs ≤ edgeBound-edges_ base-d+0
  omega


private theorem point_weight (b : List Nat) {a : Nat × Nat} (ha : a∈inds b) :
    countBits b.length a.1=a.2 := by
  induction b generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp ha; rfl
  | cons m b ih =>
    simp only [inds,List.mem_append,List.mem_map,List.mem_filter] at ha
    rcases ha with ⟨t,ht,rfl⟩|⟨t,⟨ht,_⟩,rfl⟩
    · simp [ind0,countBits,ih ht]
    · simp [ind1,countBits,half_step,ih ht]; omega
private theorem tag_floor (k d : Nat) (b : List Nat) (a : Nat × Nat) (ha : a∈tagged k d b) :
    d-1 ≤ costAt b a := by
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨t,hh,rfl⟩ := List.mem_map.mp hx
  obtain ⟨ht,sz⟩ := List.mem_filter.mp hh
  have ds := of_decide_eq_true (Bool.and_eq_true_iff.mp sz).1
  change d-1≤countBits b.length t.1
  rw [point_weight b ht]
  omega

private def fives (b : List Nat) := ((inds b).filter (fun p => p.2 == 5)).map Prod.fst
private def score (W : List (Nat × Nat)) (x : Nat) := ((W.filter (fun w => x &&& w.1 == 0)).map Prod.snd).sum
private def weightCheckAux (fs : List Nat) (W : List (Nat × Nat)) (lo : Nat) :=
  W.all (fun w => fs.any (· == w.1)) && fs.all (fun x => decide (lo ≤ score W x)) &&
    decide ((W.map Prod.snd).sum < 6 * lo)
private def weightCheck (b : List Nat) (W : List (Nat × Nat)) (lo : Nat) :=
  weightCheckAux (fives b) W lo

private theorem score_row (w : Nat × Nat) (W : List (Nat × Nat)) (cs : List Nat) :
    (cs.map (score (w::W))).sum =
    (cs.filter (fun x => x &&& w.1 == 0)).length*w.2 + (cs.map (score W)).sum := by
  induction cs with
  | nil => simp
  | cons x cs ih =>
    by_cases e : x &&& w.1 = 0
    · simp [score,e,Nat.succ_mul] at ih ⊢
      omega
    · simp [score,e] at ih ⊢
      omega

private theorem pack_bound (b cs : List Nat) (W : List (Nat × Nat))
    (valid : ∀ w∈W,w.1∈fives b) (good : okContacts 7 (inds b) cs=true) :
    (cs.map (score W)).sum ≤ (W.map Prod.snd).sum := by
  induction W with
  | nil =>
    have e : score [] = fun _ => 0 := rfl
    simp [e]
  | cons w W ih =>
    have sub := ih (fun q hq => valid q (.tail _ hq))
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (valid w (.head _))
    obtain ⟨ht,sz⟩ := List.mem_filter.mp ht
    have sz' : t.2=5 := beq_iff_eq.mp sz
    have n := of_decide_eq_true (List.all_eq_true.mp good t ht)
    rw [eq,sz'] at n
    have le1 : (cs.filter (fun x => x &&& w.1 == 0)).length≤1 := by omega
    have lh := Nat.mul_le_mul_right w.2 le1
    rw [score_row]
    simp only [Nat.one_mul,List.map_cons,List.sum_cons] at lh ⊢
    omega

private theorem pack_lower (cs : List Nat) (W : List (Nat × Nat)) (lo : Nat)
    (h : ∀ x∈cs,lo≤ score W x) : cs.length*lo≤(cs.map (score W)).sum := by
  induction cs with
  | nil => simp
  | cons x cs ih =>
    have hh := ih (fun y hy => h y (.tail _ hy))
    have hx := h x (.head _)
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons]
    omega

private theorem no_packing (b cs : List Nat) (W : List (Nat × Nat)) (lo : Nat)
    (cert : weightCheck b W lo=true) (len : cs.length=6) (mem : ∀ x∈cs,x∈fives b)
    (good : okContacts 7 (inds b) cs=true) : False := by
  obtain ⟨both,total⟩ := Bool.and_eq_true_iff.mp cert
  obtain ⟨valid,each⟩ := Bool.and_eq_true_iff.mp both
  have hval : ∀ w ∈ W, w.1 ∈ fives b := by
    intro w hw
    obtain ⟨y, hy, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid w hw)
    exact (beq_iff_eq.mp heq) ▸ hy
  have up := pack_bound b cs W hval good
  have low := pack_lower cs W lo (fun x hx => of_decide_eq_true (List.all_eq_true.mp each x (mem x hx)))
  rw [len] at low
  exact (Nat.not_lt_of_ge (low.trans up)) (of_decide_eq_true total)

def Extension (k d : Nat) (b cs : List Nat) : Prop :=
  cs.length = d ∧ (∀ x ∈ cs, x ∈ usable k d b) ∧ okContacts k (inds b) cs = true ∧ cs.Pairwise (·≤·) ∧ (degrees (attach cs b)).all (d≤·)=true
theorem graphExtension {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (k d : Nat) (ht : G.CliqueFree 3) (hs : Small G A k)
    (r : V) (front base : List V) (hn : (r::front++base).Nodup)
    (hall : (r::front++base).toFinset=A) (hd : front.length=d)
    (ha : ∀ x∈front,G.Adj r x) (hb : ∀ x∈base,¬G.Adj r x)
    (hcount : ∀ x∈front,d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k)
    (hmin : ∀ x∈A,d≤(A.filter (G.Adj x)).card)
    (horder : (contactsOf G base front).Pairwise (·≤·)) :
    ∃ cs, Extension k d (encode G base) cs ∧ encode G (r::front++base) = attach cs (encode G base) := by
  let cs := contactsOf G base front
  have split := root_encoding G r front base ha hb ht
  change encode G (r::front++base) = attach cs (encode G base) at split
  have hbnd := (List.nodup_append.mp (List.nodup_cons.mp hn).2).2.1
  have hc (s) (mem : s ∈ cs) : s ∈ usable k d (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    let S := base.toFinset.filter (G.Adj x)
    have row := inds_complete G base hbnd S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have m := hcount x hx
    rw [sizeAt_finset G hbnd] at m
    change bits (base.map fun y => decide (G.Adj x y)) ∈ _
    rw [row_mark]
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨row,by simpa [S] using m⟩,rfl⟩
  have guard_ (u w : List Nat) (h : cs=u++w) : guardRows k (encode G base) (inds (encode G base)) u := by
    let sl := front.take u.length
    have hu : contactsOf G base sl = u := by
      change (front.take u.length).map _=u
      rw [List.map_take, show front.map _=u++w from h, List.take_left]
    have ssub := (List.take_sublist u.length front).append (List.Sublist.refl base)
    have nodup : (sl++base).Nodup := (List.nodup_cons.mp hn).2.sublist ssub
    have sub : (sl++base).toFinset ⊆ A := by
      intro x hx
      rw [← hall]
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (ssub.subset (List.mem_toFinset.mp hx)))
    have ha' (x) (hx : x∈sl) := ha x ((List.take_sublist u.length front).subset hx)
    have indep : Gᶜ.IsClique (sl.toFinset : Set V) := by
      rw [G.isClique_compl]
      intro x hx y hy hxy
      exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x (List.mem_toFinset.mp hx)) (ha' y (List.mem_toFinset.mp hy)) hxy
    have em := contacts G sl base (by intro x hx y hy adj; exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha' x hx) (ha' y hy) adj.ne adj)
    change encode G (sl++base)=shifted (contactsOf G base sl)++encode G base at em
    rw [← hu]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨ok_contacts G A k hs sl base nodup sub indep,?_⟩
    rw [← em]
    exact degrees_bound G ht A k hs _ nodup sub
  have final_ : (degrees (attach cs (encode G base))).all (d≤·)=true := by
    rw [← split,degrees_encode,List.all_eq_true]
    intro n hh
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    simpa only [decide_eq_true_eq,sizeAt_finset G hn,hall] using hmin x (hall ▸ List.mem_toFinset.mpr hx)
  exact ⟨cs, ⟨by simp [cs,contactsOf,hd], hc,
    (Bool.and_eq_true_iff.mp (guard_ cs [] (by simp))).1, horder, final_⟩, split⟩

theorem rootSplitting {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (norm : List Nat → List Nat)
    (hnorm : ∀ l : List V, ∃ l' : List V, l'.Perm l ∧ encode G l'=norm (encode G l))
    (k : Nat) (A : Finset V) (non : A.Nonempty) (cap : Nat) (hs : Small G A (k+1))
    (hu : A.Nonempty → ∃ x∈A,(A.filter (G.Adj x)).card ≤ cap) :
    ∃ (vs : List V) (d : Nat) (b cs : List Nat), vs.Nodup ∧ vs.toFinset=A ∧ d≤cap ∧
      b∈levels norm k (A.card-1-d) (k-1) ∧ Extension (k+1) d b cs ∧ attach cs b∈grow (k+1) d b ∧ encode G vs=attach cs b := by
    obtain ⟨r,hr,hmin⟩ := A.exists_min_image (fun x => (A.filter (G.Adj x)).card) non
    let N := A.filter (G.Adj r)
    let B := A \ insert r N
    let d := N.card
    have hNr : r∉N := by simp [N]
    have hNA : N⊆A := Finset.filter_subset ..
    have hBA : B⊆A := Finset.sdiff_subset
    have hu' : d≤cap := by obtain ⟨x,hx,hh⟩ := hu non; exact (hmin x hx).trans hh
    have hdk : d≤k := Nat.le_of_lt_succ (hs N hNA (neighbors_small G ht A r))
    have hBcard : B.card + d + 1 = A.card := by
      have hh := Finset.card_sdiff_add_card_eq_card (Finset.insert_subset hr hNA)
      rw [Finset.card_insert_of_notMem hNr] at hh
      omega
    have rB : r∉B := by simp [B]
    have hbase (x) (hx : x∈B) : ¬G.Adj r x := by
      have h := Finset.mem_sdiff.mp hx
      exact fun ha => h.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨h.1,ha⟩))
    have noK : Small G B k := by
      intro S hS hI
      have rn : r∉S := fun h => rB (hS h)
      have indep : Gᶜ.IsClique (insert r S : Finset V) := by
        rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
        exact ⟨hI,fun x hx => ⟨fun e => rn (e ▸ hx),hbase x (hS hx)⟩⟩
      have hh := hs (insert r S) (Finset.insert_subset hr (hS.trans hBA)) indep
      rw [Finset.card_insert_of_notMem rn] at hh
      omega
    obtain ⟨base,hbn,hb,cls⟩ := levels_complete G ht norm hnorm k B (k-1) noK (by
      rintro ⟨x,hx⟩
      have mm := noK (B.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht B x)
      exact ⟨x,hx,by omega⟩)
    obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
    have ha (x) (hx : x∈front) : G.Adj r x := (Finset.mem_filter.mp (hf ▸ List.mem_toFinset.mpr hx)).2
    have hnot (x) (hx : x∈base) := hbase x (hb ▸ List.mem_toFinset.mpr hx)
    have dl : front.length=d := by rw [← List.toFinset_card_of_nodup hfn,hf]
    have nodup : (r::front++base).Nodup := by
      apply List.nodup_cons.mpr
      constructor
      · change r ∉ front++base
        rw [List.mem_append,not_or]
        exact ⟨fun h => hNr (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
      · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
    have cover : (r::front++base).toFinset=A := by
      ext x
      simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,Finset.mem_insert,Finset.mem_union,Finset.mem_sdiff]
      have h1 : x=r → x∈A := fun h => h ▸ hr
      have h2 : x∈N → x∈A := fun h => hNA h
      grind
    have hcount (x) (hx : x∈front) : d≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < k+1 := by
      have xN : x∈N := hf ▸ List.mem_toFinset.mpr hx
      have adj := ha x hx
      have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
        ext y
        simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_sdiff,B]
        constructor
        · rintro ⟨yA,xy⟩
          by_cases yr : y=r
          · exact Or.inl yr
          · exact Or.inr ⟨⟨yA,not_or.mpr ⟨yr,fun yN => G.isIndepSet_neighborSet_of_triangleFree ht r adj (Finset.mem_filter.mp yN).2 xy.ne xy⟩⟩,xy⟩
        · rintro (rfl|⟨⟨yA,_⟩,xy⟩)
          · exact ⟨hr,adj.symm⟩
          · exact ⟨yA,xy⟩
      have mm := hmin x (hNA xN)
      have mx := hs (A.filter (G.Adj x)) (Finset.filter_subset ..) (neighbors_small G ht A x)
      have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
      rw [eq,Finset.card_insert_of_notMem rn] at mm mx
      rw [sizeAt_finset G hbn,hb]
      exact ⟨mm,mx⟩
    obtain ⟨cs,hcs,enc⟩ := graphExtension G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    have gg := grow_complete G A (k+1) d ht hs r front base nodup cover dl ha hnot hcount hmin sorted_
    rw [enc] at gg
    exact ⟨r::front++base, d, encode G base, cs, nodup, cover, hu', by simpa only [show A.card-1-d=B.card by omega] using cls, hcs, gg, enc⟩

theorem classify_by_extension (norm : List Nat → List Nat) (atlas : List (List Nat))
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (hnorm : ∀ l : List (Fin 23),
      ∃ v,v.Perm l ∧ encode G v=norm (encode G l))
    (classify : ∀ d≤3,∀ b∈levels norm 5 (15-d) 4,∀ cs,Extension 6 d b cs → attach cs b∈grow 6 d b →
      edges_ (attach cs b)≤33 → norm (attach cs b)∈atlas)
    (B : Finset (Fin 23))
    (bc : B.card=16) (internal : (∑ x∈B,(B.filter (G.Adj x)).card)≤66)
    (ht : G.CliqueFree 3) (small : Small G B 6)
    (low : B.Nonempty → ∃ x∈B,(B.filter (G.Adj x)).card≤3) :
    ∃ base : List (Fin 23), base.Nodup ∧ base.toFinset=B ∧ encode G base∈atlas := by
  classical
  obtain ⟨vs,d,b,cs,hv,cover,hd,hb,ex,gg,enc⟩ := rootSplitting G ht norm hnorm 5 B
    (Finset.card_pos.mp (by omega)) 3 small low
  have re : (degrees (encode G vs)).sum=∑ x∈B,(B.filter (G.Adj x)).card := by
    have eq : degrees (encode G vs)=vs.map (fun x => (B.filter (G.Adj x)).card) := by
      rw [degrees_encode]
      apply List.map_congr_left
      intro x _
      rw [sizeAt_finset G hv,cover]
    rw [eq,← List.sum_toFinset _ hv,cover]
  have htri : edges_ (attach cs b)≤33 := by rw [enc,energy] at re; omega
  obtain ⟨ordered,hperm,he⟩ := hnorm vs
  refine ⟨ordered,hperm.nodup_iff.mpr hv,?_,?_⟩
  · rw [← cover]
    ext x
    exact List.mem_toFinset.trans (hperm.mem_iff.trans List.mem_toFinset.symm)
  · rw [he,enc]
    apply classify d hd b _ cs ex gg htri
    simpa only [bc] using hb

private theorem regular_absurd (norm : List Nat → List Nat) (atlas : List (List Nat))
    (class16 : ∀ d≤3,∀ b∈levels norm 5 (15-d) 4,∀ cs,Extension 6 d b cs →
      attach cs b∈grow 6 d b → edges_ (attach cs b)≤33 → norm (attach cs b)∈atlas)
    (noext : ∀ b∈atlas, ∃ W lo,weightCheck b W lo=true)
    (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj] (ht : G.CliqueFree 3) (hi : Gᶜ.CliqueFree 7)
    (reg : ∀ x,G.degree x=6) (r : Fin 23)
    (w : Fin 23) (hw : w∈Gᶜ.neighborFinset r)
    (many : 3≤(G.neighborFinset r ∩ G.neighborFinset w).card)
    (hnorm : ∀ l : List (Fin 23), ∃ l',l'.Perm l ∧ encode G l'=norm (encode G l))
    (count : let B := Gᶜ.neighborFinset r; B.card=16 ∧ (∑ x∈B,(B.filter (G.Adj x)).card)≤66) : False := by
  classical
  let A : Finset (Fin 23) := Finset.univ
  let N := G.neighborFinset r
  let B := Gᶜ.neighborFinset r
  have bc : B.card=16 := count.1
  have internal : (∑ x∈B,(B.filter (G.Adj x)).card)≤66 := count.2
  have hreg (x : Fin 23) : (A.filter (G.Adj x)).card=6 := by
    simpa only [A,← SimpleGraph.neighborFinset_eq_filter,SimpleGraph.card_neighborFinset_eq_degree] using reg x
  have bound : Small G A 7 := by
    intro I _ hI
    by_contra! h
    exact (hi.mono h) I ⟨hI,rfl⟩
  have rN : r∉N := by simp [N]
  have rB : r∉B := by simp [B]
  have low : B.Nonempty → ∃ x∈B,(B.filter (G.Adj x)).card≤3 := by
    intro _
    let C := G.neighborFinset r ∩ G.neighborFinset w
    let D := B.filter (G.Adj w)
    have dis : Disjoint C D := by
      apply Finset.disjoint_left.mpr
      intro x hC hD
      have hx := (Finset.mem_inter.mp hC).1
      have hy := (Finset.mem_filter.mp hD).1
      exact ((Gᶜ.mem_neighborFinset ..).mp hy).2 ((G.mem_neighborFinset ..).mp hx)
    have sub : C∪D⊆G.neighborFinset w := by
      intro x hx
      rcases Finset.mem_union.mp hx with c|d
      · exact (Finset.mem_inter.mp c).2
      · exact (G.mem_neighborFinset ..).mpr (Finset.mem_filter.mp d).2
    have le := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis,SimpleGraph.card_neighborFinset_eq_degree,reg w] at le
    change 3≤C.card at many
    exact ⟨w,hw,show D.card≤3 by omega⟩
  have small : Small G B 6 := by
    intro S hS hI
    have rn : r∉S := fun h => rB (hS h)
    have ii : Gᶜ.IsClique (insert r S : Finset (Fin 23)) := by
      rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem rn]
      exact ⟨hI,fun x hx => (Gᶜ.mem_neighborFinset ..).mp (hS hx)⟩
    have h := bound (insert r S) (Finset.subset_univ _) ii
    rw [Finset.card_insert_of_notMem rn] at h
    omega
  obtain ⟨base,hbn,hb,ab⟩ := classify_by_extension norm atlas G hnorm class16 B bc internal ht small low
  obtain ⟨front,hfn,hf,sorted_⟩ := sorted_neigh G N base
  have ha (x) (hx : x∈front) : G.Adj r x := (G.mem_neighborFinset ..).mp (show x∈N from hf ▸ List.mem_toFinset.mpr hx)
  have hnot (x) (hx : x∈base) : ¬G.Adj r x := ((Gᶜ.mem_neighborFinset ..).mp (show x∈B from hb ▸ List.mem_toFinset.mpr hx)).2
  have dl : front.length=6 := by rw [← List.toFinset_card_of_nodup hfn,hf]; exact reg r
  have nodup : (r::front++base).Nodup := by
    apply List.nodup_cons.mpr
    constructor
    · change r ∉ front++base
      rw [List.mem_append,not_or]
      exact ⟨fun h => rN (hf ▸ List.mem_toFinset.mpr h), fun h => rB (hb ▸ List.mem_toFinset.mpr h)⟩
    · exact List.nodup_append.mpr ⟨hfn,hbn,fun x hx y hy e => hnot y hy (e ▸ ha x hx)⟩
  have cover : (r::front++base).toFinset=A := by
    ext x
    simp only [List.toFinset_cons,List.toFinset_append,hf,hb,B,N,Finset.mem_insert,Finset.mem_union,
      SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj,A,Finset.mem_univ,iff_true]
    by_cases e : x=r <;> by_cases a : G.Adj r x <;> grind
  have hcount (x) (hx : x∈front) : 6≤ sizeAt G base x+1 ∧ sizeAt G base x+1 < 7 := by
    have adj := ha x hx
    have eq : A.filter (G.Adj x)=insert r (B.filter (G.Adj x)) := by
      ext y
      simp only [A,B,Finset.mem_filter,Finset.mem_insert,Finset.mem_univ,true_and,SimpleGraph.mem_neighborFinset,SimpleGraph.compl_adj]
      constructor
      · intro xy
        by_cases e : y=r
        · exact Or.inl e
        · refine Or.inr ⟨⟨Ne.symm e,fun ra => ?_⟩,xy⟩
          exact G.isIndepSet_neighborSet_of_triangleFree ht r adj ra xy.ne xy
      · rintro (rfl|⟨_,xy⟩)
        · exact adj.symm
        · exact xy
    have rn : r∉B.filter (G.Adj x) := fun h => rB (Finset.mem_filter.mp h).1
    have mm := hreg x
    rw [eq,Finset.card_insert_of_notMem rn] at mm
    rw [sizeAt_finset G hbn,hb]; omega
  let cs := contactsOf G base front
  have inc (a) (hh : a∈cs) : a∈fives (encode G base) := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hh
    let S := base.toFinset.filter (G.Adj x)
    have ind := inds_complete G base hbn S (Finset.filter_subset ..) (neighbors_small G ht _ x)
    have sz := hcount x hx
    rw [sizeAt_finset G hbn] at sz
    have five : S.card=5 := by change (base.toFinset.filter (G.Adj x)).card=5; omega
    apply List.mem_map.mpr
    refine ⟨_,List.mem_filter.mpr ⟨ind,by simp [five]⟩,?_⟩
    exact (row_mark G base x).symm
  have indep : Gᶜ.IsClique (front.toFinset : Set (Fin 23)) := by
    rw [G.isClique_compl]
    intro x hx y hy e
    exact G.isIndepSet_neighborSet_of_triangleFree ht r (ha x (List.mem_toFinset.mp hx)) (ha y (List.mem_toFinset.mp hy)) e
  have on : (front++base).toFinset⊆A := Finset.subset_univ _
  have ok := ok_contacts G A 7 bound front base (List.nodup_cons.mp nodup).2 on indep
  have len : cs.length=6 := by simp [cs,contactsOf,dl]
  obtain ⟨W,lo,cert⟩ := noext _ ab
  exact no_packing _ _ W lo cert len inc ok

theorem regular_non_neighbors (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) (regular : ∀ i, G.degree i = 6) (v : Fin 23) :
    let B := Gᶜ.neighborFinset v
    B.card = 16 ∧ (∑ i ∈ B, (B.filter (G.Adj i)).card) ≤ 66 := by
  classical
  let U : Finset (Fin 23) := Finset.univ
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  change B.card = 16 ∧ _
  constructor
  · change Gᶜ.degree v = 16
    rw [G.degree_compl, Fintype.card_fin, regular]
  let W (S T : Finset (Fin 23)) := ∑ i ∈ S, ∑ j ∈ T, (if G.Adj i j then 1 else 0 : ℕ)
  have sym (S T) : W S T = W T S := by
    unfold W
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have split (S T) : W S T + W Sᶜ T = W U T := Finset.sum_add_sum_compl S _
  have total (S) : W S U = 6 * S.card := by
    have h : W S U = ∑ i ∈ S, G.degree i := by
      unfold W U
      simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
    simpa [regular, Nat.mul_comm] using h
  have bsub : B ⊆ Nᶜ := by
    intro i h
    exact Finset.mem_compl.mpr fun hn => ((Gᶜ.mem_neighborFinset _ _).mp h).2
      ((G.mem_neighborFinset _ _).mp hn)
  have inc (S T V : Finset (Fin 23)) (h : S ⊆ T) : W S V ≤ W T V :=
    Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega)
  have hsub : W B B ≤ W Nᶜ Nᶜ :=
    (inc B Nᶜ B bsub).trans ((sym Nᶜ B) ▸ inc B Nᶜ Nᶜ bsub)
  have zero : W N N = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hh : ¬ G.Adj i j := by
      intro edge
      exact G.isIndepSet_neighborSet_of_triangleFree ht v
        ((G.mem_neighborFinset _ _).mp hi) ((G.mem_neighborFinset _ _).mp hj) edge.ne edge
    simp [hh]
  have a := split N U
  have b := split N N
  have c := split N Nᶜ
  have s1 := sym Nᶜ U
  have s2 := sym N U
  have s3 := sym Nᶜ N
  have nc : N.card = 6 := regular v
  have uc : U.card = 23 := by simp [U]
  have t1 := total U
  have t2 := total N
  have count : W B B ≤ 66 := by omega
  have eqn : W B B = ∑ i ∈ B, (B.filter (G.Adj i)).card := by
    unfold W
    exact Finset.sum_congr rfl fun i _ => Finset.sum_boole (R := ℕ) (G.Adj i) B
  exact eqn ▸ count


private inductive OrbitTree
  | E
  | N (k v : Nat) (l r : OrbitTree)

private def orbitLookup (k : Nat) : OrbitTree → Nat
  | .E => 0
  | .N k' v l r => if k < k' then orbitLookup k l else if k' < k then orbitLookup k r else v

private def nibbles : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,z => (z%16)::nibbles n (z/16)

private def keyRows (xs : List Nat) := xs.foldl (fun n x => (65599*n+x)%4294967291) 0

private def permTree : OrbitTree := .N 123 0xfedc3b027618a945 (.N 62 0x2015634 (.N 31 0xba9867453210 (.N 16 0x456879ab2310 (.N 8 0x67453210 (.N 4 0x75634210 (.N 2 0x43657120 (.N 1 0x53746210 .E .E) (.N 3 0x43657210 .E .E)) (.N 6 0x64735210 (.N 5 0x34567210 .E .E) (.N 7 0x57364210 .E .E))) (.N 12 0x456879ab2130 (.N 10 0xcba9785643210 (.N 9 0x2310 .E .E) (.N 11 0x547689ab2310 .E .E)) (.N 14 0x10a3b8975264 (.N 13 0xab8976542310 .E .E) (.N 15 0x785614029a3b .E .E)))) (.N 24 0xab8967451320 (.N 20 0x547698ba2130 (.N 18 0xb9a785643210 (.N 17 0x694725038b1a .E .E) (.N 19 0x2a81764059b3 .E .E)) (.N 22 0x456789ab2310 (.N 21 0x547689ab3210 .E .E) (.N 23 0x547698ba1230 .E .E))) (.N 28 0x150432ba6897 (.N 26 0x1a0b32459867 (.N 25 0x96b83a027415 .E .E) (.N 27 0x190b3246a758 .E .E)) (.N 30 0x87a9b2345601 (.N 29 0x160432b957a8 .E .E) (.E))))) (.N 47 0x46578a9b3210 (.N 39 0x456798ba2130 (.N 35 0x684715029a3b (.N 33 0x795624038b1a (.N 32 0xab8967452310 .E .E) (.N 34 0x87a91b036524 .E .E)) (.N 37 0x20b1a9875364 (.N 36 0x20b1a9864375 .E .E) (.N 38 0xab8976521430 .E .E))) (.N 43 0x97b8a3245601 (.N 41 0x456879ab3120 (.N 40 0x86a91b037425 .E .E) (.N 42 0x46578a9b3120 .E .E)) (.N 45 0x456789ab3210 (.N 44 0x97b83a026514 .E .E) (.N 46 0x5847632b9a01 .E .E)))) (.N 55 0x6748532ba901 (.N 51 0xa8b793246501 (.N 49 0xab8976541320 (.N 48 0xba9867453120 .E .E) (.N 50 0xab8967451230 .E .E)) (.N 53 0x8756432ba901 (.N 52 0x10a3b8964275 .E .E) (.N 54 0x456798ba1230 .E .E))) (.N 59 0x6452310 (.N 57 0x5432601 (.N 56 0x5362410 .E .E) (.N 58 0x6201534 .E .E)) (.N 61 0x4263510 (.N 60 0x4310526 .E .E) (.E)))))) (.N 93 0xbdcf7e3469a58210 (.N 78 0x13ef674258acd9b (.N 70 0x6201543 (.N 66 0x3456120 (.N 64 0x3254610 (.N 63 0x2013546 .E .E) (.N 65 0x5102634 .E .E)) (.N 68 0x265143 (.N 67 0x5643120 .E .E) (.N 69 0x5610423 .E .E))) (.N 74 0x3102546 (.N 72 0x2014635 (.N 71 0x3102465 .E .E) (.N 73 0x2013456 .E .E)) (.N 76 0xefcdba9867541320 (.N 75 0x4102635 .E .E) (.N 77 0xcaedf563b7489210 .E .E)))) (.N 86 0xef67485acd9b1230 (.N 82 0x1042758ad39b6cfe (.N 80 0x869347ec5abfd120 (.N 79 0x46589abc7edf2310 .E .E) (.N 81 0xdbfce768a9452310 .E .E)) (.N 84 0xa845e3f7dc96b210 (.N 83 0xb967f3e5cd84a210 .E .E) (.N 85 0x5a48721b9d03c6fe .E .E))) (.N 90 0xef67485acd9b3120 (.N 88 0x14968bace7d205f3 (.N 87 0x95ba3d028417cf6e .E .E) (.N 89 0x594867ecabfd1230 .E .E)) (.N 92 0x7f4e3602cd1a85b9 (.N 91 0x594867ecabfd2130 .E .E) (.E))))) (.N 108 0xdbfce743a5698210 (.N 101 0xdbfc3e02a9187654 (.N 97 0x95badcf784e61320 (.N 95 0x64e7fcda85b91320 (.N 94 0x30f2e764518acd9b .E .E) (.N 96 0x20539abdf1c748e6 .E .E)) (.N 99 0xcebf3d027618a945 (.N 98 0x948365fd7baec210 .E .E) (.N 100 0x64e7fcda85b92310 .E .E))) (.N 105 0x7f3e45a8c96db210 (.N 103 0x20e3f674518adc9b (.N 102 0x32bd9a51487fc6e .E .E) (.N 104 0x467ecfad2b395801 .E .E)) (.N 107 0x95badcf784e62130 (.N 106 0xce749386abf5d120 .E .E) (.E)))) (.N 116 0xad8b9673c45fe210 (.N 112 0xdbfce768a9453210 (.N 110 0xfd653849e7bac210 (.N 109 0x9c8ba73fde425601 .E .E) (.N 111 0x4ea58d6b39cf7120 .E .E)) (.N 114 0xfedca3247601b589 (.N 113 0xdf568394bae7c210 .E .E) (.N 115 0x30f2e764518adc9b .E .E))) (.N 120 0xbd9a5847cf6e2130 (.N 118 0xa5d92b038417cf6e (.N 117 0x64e7fcda85b93210 .E .E) (.N 119 0x95ba3de681f74c02 .E .E)) (.N 122 0x4a9c7bf6e38d5210 (.N 121 0x683974cebf5ad210 .E .E) (.E))))))) (.N 184 0x95badcf784e63210 (.N 154 0xd6b87a1594e2fc03 (.N 139 0xdba98574261efc03 (.N 131 0x64e7fcda85b93120 (.N 127 0xf67bc9a4de385210 (.N 125 0xb6d8a54e9cf37210 (.N 124 0x46589abc7edf3210 .E .E) (.N 126 0x63f5deac8b749210 .E .E)) (.N 129 0xdbfc7315a902e486 (.N 128 0xbc9a8453d67ef120 .E .E) (.N 130 0xdafc7319b5028e46 .E .E))) (.N 135 0xc7bfd658ea934120 (.N 133 0xf7e3548a6dc9b120 (.N 132 0xc7bfd658ea934210 .E .E) (.N 134 0x6fb79c4a38de5210 .E .E)) (.N 137 0x869415027e3cabfd (.N 136 0x104267efd3ca58b9 .E .E) (.N 138 0x365fedca748b9210 .E .E)))) (.N 147 0xef67485acd9b2310 (.N 143 0xbc9a832fde017564 (.N 141 0xdbfce768a9453120 (.N 140 0x20d3afc741e6b859 .E .E) (.N 142 0xcbed1f03a9287654 .E .E)) (.N 145 0x46589abc7edf3120 (.N 144 0x7cfb6d8593ea4120 .E .E) (.N 146 0x95badcf784e61230 .E .E))) (.N 151 0x21fedcb39a87654 (.N 149 0xc9b8a73465f2ed01 (.N 148 0xe5f3769b4cd8a120 .E .E) (.N 150 0x95ba3cf781e64d02 .E .E)) (.N 153 0x98bac13456027def (.N 152 0x95bac1268403de7f .E .E) (.E))))) (.N 169 0x43e7cfbd9a568210 (.N 162 0x64e7fcda85b92130 (.N 158 0x95badcf784e63120 (.N 156 0x869425017e3cabfd (.N 155 0xfedc3b017628a945 .E .E) (.N 157 0x89abdcfe65473210 .E .E)) (.N 160 0x20e3fcdb91a86754 (.N 159 0x46589abc7edf1230 .E .E) (.N 161 0x10427589b3ad6cfe .E .E))) (.N 166 0x594837eca2fdb601 (.N 164 0x594867ecabfd2310 (.N 163 0xcba948357ed6f210 .E .E) (.N 165 0x20519486e37cbafd .E .E)) (.N 168 0x37698bad45fce120 (.N 167 0x35489abc67edf210 .E .E) (.E)))) (.N 177 0x8a543e7f96dcb120 (.N 173 0x20e3fcdb91a87654 (.N 171 0x89abdcfe62347501 (.N 170 0xad5b1903cf2784e6 .E .E) (.N 172 0x74f63e02851acd9b .E .E)) (.N 175 0x10b2dcfe63789a45 (.N 174 0xacde5f3648b79210 .E .E) (.N 176 0x10925846e37cbafd .E .E))) (.N 181 0x89651403ab2c7edf (.N 179 0xce749386abf5d210 (.N 178 0xbd9a5847cf6e1320 .E .E) (.N 180 0x30f2edcb91a86754 .E .E)) (.N 183 0x68e7c1354902afbd (.N 182 0x347efcdb569a8210 .E .E) (.E)))))) (.N 215 0x21fe764358adc9b (.N 200 0x6d8b7a2ecf534901 (.N 192 0xce764859b21daf03 (.N 188 0x20d3ba954187fc6e (.N 186 0xec473968f5abd210 (.N 185 0x64e7c1398502fbad .E .E) (.N 187 0xdab869375fc4e210 .E .E)) (.N 190 0xec67812dfb03a495 (.N 189 0x5384a9cbed67f210 .E .E) (.N 191 0x13efcdb29a86754 .E .E))) (.N 196 0x4758a12e6f03c9db (.N 194 0xbc9a8453d67ef210 (.N 193 0xd5aec479fb836210 .E .E) (.N 195 0x1debc6789a430f52 .E .E)) (.N 198 0x856dbfc7a93e4120 (.N 197 0x31465892bace7df .E .E) (.N 199 0x23dafc714e68b59 .E .E)))) (.N 208 0x10634859b2ace7df (.N 204 0x594827ecabf36d01 (.N 202 0x20915846e37cabfd (.N 201 0x30f2edcb91a87654 .E .E) (.N 203 0xef67485acd9b2130 .E .E)) (.N 206 0xa4c9b76f8de35120 (.N 205 0x64e71f03852acd9b .E .E) (.N 207 0xbd9a5847cf6e1230 .E .E))) (.N 212 0x7396b8dafc45e210 (.N 210 0x5e3f67b9d84ca210 (.N 209 0x974caed5b83f6120 .E .E) (.N 211 0x64e71f02853acd9b .E .E)) (.N 214 0x594836fda2ecb701 (.N 213 0x32bc9a51486ed7f .E .E) (.E))))) (.N 230 0x79c4ea5d3fb86120 (.N 223 0x5dea4c9783fb6120 (.N 219 0xd5aec479fb836120 (.N 217 0xefcdba9867543210 (.N 216 0xad8b9673c45fe120 .E .E) (.N 218 0xdbfc3e02a9186754 .E .E)) (.N 221 0x31475892badf6ce (.N 220 0x314758a2d9bc6fe .E .E) (.N 222 0x98bacdef47653210 .E .E))) (.N 227 0xa4c9b76f8de35210 (.N 225 0x493856dfae7bc210 (.N 224 0xb6d8a54e9cf37120 .E .E) (.N 226 0x21594863e7cabfd .E .E)) (.N 229 0xf7dca216e4038b59 (.N 228 0x98bad23457016cfe .E .E) (.E)))) (.N 238 0xe45ad8b6cf397210 (.N 234 0x6b8d5ae4f39c7210 (.N 232 0xbd9a5847cf6e2310 (.N 231 0x9b763f5e84cda120 .E .E) (.N 233 0x95badcf784e62310 .E .E)) (.N 236 0x20e3f674518acd9b (.N 235 0xfedc3a987651b402 .E .E) (.N 237 0x594867ecabfd3210 .E .E))) (.N 242 0xef67485acd9b3210 (.N 240 0x10529486e37cabfd (.N 239 0xefcdab8954763210 .E .E) (.N 241 0x13dafce26745b89 .E .E)) (.N 244 0x20b3d9a54187c6fe (.N 243 0x58d6fb7c3ea94120 .E .E) (.E)))))))

private def orbitTree : OrbitTree := .N 0x88908ad2 166 (.N 0x4c1a1f83 129 (.N 0x1db06cf7 19 (.N 0xd047d34 92 (.N 0x7fc8e80 83 (.N 0x5e5a0e2 79 (.N 0x38448c0 12 (.N 0xc47db3 11 (.N 0x79e819 11 .E .E) (.N 0xf9c184 76 .E .E)) (.N 0x5a8fbb5 78 (.N 0x482c763 77 .E .E) (.E))) (.N 0x6cbb84b 57 (.N 0x679f4c9 56 (.N 0x63204f3 80 .E .E) (.E)) (.N 0x7b23fa9 82 (.N 0x7a99613 81 .E .E) (.E)))) (.N 0x900ea5e 86 (.N 0x8ab5aad 58 (.N 0x89e3e88 13 (.N 0x823fa85 84 .E .E) (.E)) (.N 0x8e8d422 13 (.N 0x8e7d7fe 85 .E .E) (.E))) (.N 0x9ad742a 89 (.N 0x970068d 88 (.N 0x90b6314 87 .E .E) (.E)) (.N 0xcbd2cc6 91 (.N 0xbf88518 90 .E .E) (.E))))) (.N 0x1407d25a 91 (.N 0xfff015e 99 (.N 0xde786b9 96 (.N 0xd493b18 94 (.N 0xd22c0fc 93 .E .E) (.N 0xdb444bb 95 .E .E)) (.N 0xfd525ef 98 (.N 0xe708857 97 .E .E) (.E))) (.N 0x11f785dc 102 (.N 0x10eaf40f 101 (.N 0x104a80fa 100 .E .E) (.E)) (.N 0x13dbd503 14 (.N 0x135a1887 79 .E .E) (.E)))) (.N 0x1751cedf 16 (.N 0x1518d17e 60 (.N 0x14f22115 15 (.N 0x14c70dfc 59 .E .E) (.E)) (.N 0x174b57ff 103 (.N 0x15874c49 15 .E .E) (.E))) (.N 0x1a00df06 104 (.N 0x19104b22 90 (.N 0x1798c033 100 .E .E) (.E)) (.N 0x1cdc718f 18 (.N 0x1addeb62 17 .E .E) (.E)))))) (.N 0x35839e8b 117 (.N 0x2d4eedb6 86 (.N 0x25b39e4d 20 (.N 0x219d5d7a 81 (.N 0x2000ca42 87 (.N 0x1f58a4f4 105 .E .E) (.N 0x202b0057 106 .E .E)) (.N 0x24b051a2 61 (.N 0x23b53f4b 107 .E .E) (.E))) (.N 0x2710d847 110 (.N 0x26ecf4ad 109 (.N 0x268fb678 108 .E .E) (.E)) (.N 0x2c3a8918 111 (.N 0x29d45961 62 .E .E) (.E)))) (.N 0x31221f0b 107 (.N 0x2f88f3bb 9 (.N 0x2f2d80cc 91 (.N 0x2eab7181 21 .E .E) (.E)) (.N 0x30a86e47 113 (.N 0x30555bb5 112 .E .E) (.E))) (.N 0x3516055c 1 (.N 0x33e5ca3b 115 (.N 0x316c740e 114 .E .E) (.E)) (.N 0x3539a520 116 (.N 0x35240c26 85 .E .E) (.E))))) (.N 0x414a8408 59 (.N 0x3951a058 122 (.N 0x38fe176e 120 (.N 0x36b9526a 119 (.N 0x36494806 118 .E .E) (.N 0x38f18e3e 81 .E .E)) (.N 0x392c3da8 90 (.N 0x390cad76 121 .E .E) (.E))) (.N 0x3fbc1f33 120 (.N 0x3e9cea30 123 (.N 0x3bd00f4c 81 .E .E) (.E)) (.N 0x40bb9cb5 124 (.N 0x40a0545d 79 .E .E) (.E)))) (.N 0x455896d0 24 (.N 0x44b861eb 23 (.N 0x4278f7a0 22 (.N 0x4197de9d 18 .E .E) (.E)) (.N 0x454f8e8e 120 (.N 0x4521602d 125 .E .E) (.E))) (.N 0x48c47273 127 (.N 0x46cec743 89 (.N 0x46593f05 126 .E .E) (.E)) (.N 0x4b907ece 128 (.N 0x4a04cdc5 79 .E .E) (.E))))))) (.N 0x665d25e4 33 (.N 0x5a4f52df 139 (.N 0x52d0d964 117 (.N 0x51256a35 63 (.N 0x4dcc14e5 90 (.N 0x4cefcdf1 112 (.N 0x4c88ae1d 130 .E .E) (.N 0x4cfc13b5 18 .E .E)) (.N 0x4f348e46 95 (.N 0x4f00894a 90 .E .E) (.E))) (.N 0x51afde26 133 (.N 0x5155ae4b 132 (.N 0x514c3c86 131 .E .E) (.E)) (.N 0x52c7bf2b 89 (.N 0x521e10c7 100 .E .E) (.E)))) (.N 0x55affa56 27 (.N 0x54d23096 135 (.N 0x548f9ad6 134 (.N 0x53e527b5 25 .E .E) (.E)) (.N 0x556564bc 26 (.N 0x54fb73c7 23 .E .E) (.E))) (.N 0x579be45e 136 (.N 0x576c8827 89 (.N 0x56f1ead8 81 .E .E) (.E)) (.N 0x5932864f 138 (.N 0x586a8188 137 .E .E) (.E))))) (.N 0x6043900b 144 (.N 0x5d89bb2b 29 (.N 0x5c6d690a 90 (.N 0x5aa4a4a0 140 (.N 0x5a7cd088 2 .E .E) (.N 0x5af9908c 141 .E .E)) (.N 0x5d3f2591 28 (.N 0x5cd1b28a 90 .E .E) (.E))) (.N 0x5e582c97 120 (.N 0x5e402a11 81 (.N 0x5dd450c5 30 .E .E) (.E)) (.N 0x5e85da48 143 (.N 0x5e6cc7e8 142 .E .E) (.E)))) (.N 0x62e48f44 31 (.N 0x61e4c353 90 (.N 0x60d69264 146 (.N 0x6046c886 145 .E .E) (.E)) (.N 0x629e7454 147 (.N 0x61f475b5 89 .E .E) (.E))) (.N 0x64e0ffcc 91 (.N 0x6379ba78 32 (.N 0x63546fab 32 .E .E) (.E)) (.N 0x66435c54 124 (.N 0x657bfc15 148 .E .E) (.E)))))) (.N 0x79ff2e48 147 (.N 0x7018329f 35 (.N 0x6f56dd2a 124 (.N 0x6b149e32 151 (.N 0x6989c2a5 149 (.N 0x66958c81 108 .E .E) (.N 0x6ae7b67c 150 .E .E)) (.N 0x6cf1728f 142 (.N 0x6b37707e 34 .E .E) (.E))) (.N 0x6f7310d6 152 (.N 0x6f6b4ba0 100 (.N 0x6f6a2487 64 .E .E) (.E)) (.N 0x6ff2e7d2 31 (.N 0x6f83076b 35 .E .E) (.E)))) (.N 0x75ac5d5b 120 (.N 0x72ae89e4 65 (.N 0x715784e4 154 (.N 0x70b22d05 153 .E .E) (.E)) (.N 0x74ca9eff 155 (.N 0x738c5d14 115 .E .E) (.E))) (.N 0x78471eac 157 (.N 0x76732100 156 (.N 0x75f6ee0f 10 .E .E) (.E)) (.N 0x78b32d61 3 (.N 0x787888e1 81 .E .E) (.E))))) (.N 0x7dcb2ad1 117 (.N 0x7aed577f 83 (.N 0x7a46d2e5 89 (.N 0x7a3a3cf8 158 (.N 0x7a0aaf6e 90 .E .E) (.E)) (.N 0x7ada9c4d 81 (.N 0x7a65ea34 142 .E .E) (.E))) (.N 0x7ce13ac2 159 (.N 0x7bcb62f8 97 (.N 0x7b57b00e 151 .E .E) (.E)) (.N 0x7db73dba 56 (.N 0x7d29dae1 160 .E .E) (.E)))) (.N 0x84a6c5da 163 (.N 0x811e43cd 37 (.N 0x80c8475c 120 (.N 0x7f04f69d 36 .E .E) (.E)) (.N 0x84050a2a 162 (.N 0x83b48d70 161 .E .E) (.E))) (.N 0x8746168f 89 (.N 0x865ac971 89 (.N 0x85b4f08f 164 .E .E) (.E)) (.N 0x88466c33 120 (.N 0x87a51c43 165 .E .E) (.E)))))))) (.N 0xc1bd04fe 89 (.N 0xa467b9f4 117 (.N 0x96e98a3a 5 (.N 0x9115384f 79 (.N 0x8d6cecbd 160 (.N 0x8ad2894f 147 (.N 0x8a975df9 168 (.N 0x89f35905 167 .E .E) (.N 0x8aa8fc10 142 .E .E)) (.N 0x8c55d151 169 (.N 0x8c12a280 66 .E .E) (.E))) (.N 0x8eb54013 170 (.N 0x8e22e79d 38 (.N 0x8d74355c 67 .E .E) (.E)) (.N 0x8fccb9a5 81 (.N 0x8f5e2b0b 112 .E .E) (.E)))) (.N 0x93ee7a67 39 (.N 0x926f7a64 4 (.N 0x91c4b226 112 (.N 0x915738b7 89 .E .E) (.E)) (.N 0x92d27cbc 21 (.N 0x92bfe753 171 .E .E) (.E))) (.N 0x955feb6a 158 (.N 0x94ebc9ec 40 (.N 0x948eaf4c 17 .E .E) (.E)) (.N 0x9628bc00 120 (.N 0x95dcdd63 41 .E .E) (.E))))) (.N 0x9d41ae6e 89 (.N 0x9b08fdf1 174 (.N 0x99a30c40 42 (.N 0x97a7f4b5 89 (.N 0x96f1116a 97 .E .E) (.N 0x981c7820 172 .E .E)) (.N 0x9a5fbbb3 68 (.N 0x99c44d1d 173 .E .E) (.E))) (.N 0x9ce5b86a 43 (.N 0x9c3f5e15 69 (.N 0x9b44f1ec 79 .E .E) (.E)) (.N 0x9d289c0e 158 (.N 0x9cebd3ac 175 .E .E) (.E)))) (.N 0xa28b221d 31 (.N 0x9ef94d07 176 (.N 0x9dd91158 91 (.N 0x9d64b1e3 112 .E .E) (.E)) (.N 0xa21dd213 178 (.N 0xa1d31051 177 .E .E) (.E))) (.N 0xa32a74fe 117 (.N 0xa319f906 179 (.N 0xa2adccc5 70 .E .E) (.E)) (.N 0xa44ab39f 181 (.N 0xa3c66a04 180 .E .E) (.E)))))) (.N 0xaffbdd2a 194 (.N 0xa9b63154 89 (.N 0xa8acd4e6 71 (.N 0xa8250b54 184 (.N 0xa75ca61e 182 (.N 0xa5a0f8e4 44 .E .E) (.N 0xa7efbc3b 183 .E .E)) (.N 0xa85e4ad5 185 (.N 0xa83e1db4 89 .E .E) (.E))) (.N 0xa99cafd6 187 (.N 0xa955b87a 186 (.N 0xa8b9500b 45 .E .E) (.E)) (.N 0xa9aa6382 46 (.N 0xa9a07a3c 178 .E .E) (.E)))) (.N 0xae12b150 190 (.N 0xaaaf49ff 189 (.N 0xaa8e4955 188 (.N 0xaa075ef9 173 .E .E) (.E)) (.N 0xad70925f 47 (.N 0xab88521e 164 .E .E) (.E))) (.N 0xaf627401 192 (.N 0xaf3c5ee3 191 (.N 0xaedacaf5 77 .E .E) (.E)) (.N 0xafcabf67 193 (.N 0xaf8c5a1d 20 .E .E) (.E))))) (.N 0xb90f2096 184 (.N 0xb50c23a0 6 (.N 0xb1afbfd6 146 (.N 0xb0fae5f8 72 (.N 0xb0896a5a 195 .E .E) (.E)) (.N 0xb4097be0 180 (.N 0xb1d4bbf3 196 .E .E) (.E))) (.N 0xb815a167 198 (.N 0xb7c46f7f 197 (.N 0xb551cf36 117 .E .E) (.E)) (.N 0xb8614149 81 (.N 0xb821208e 90 .E .E) (.E)))) (.N 0xbdfde1ff 164 (.N 0xbb2fbdfe 200 (.N 0xbafe42e7 124 (.N 0xb921be5a 199 .E .E) (.E)) (.N 0xbd9ef2c5 97 (.N 0xbb48a287 18 .E .E) (.E))) (.N 0xc081bd7d 89 (.N 0xc060dc40 201 (.N 0xbf71092a 73 .E .E) (.E)) (.N 0xc1a29f45 101 (.N 0xc1014f55 202 .E .E) (.E))))))) (.N 0xe10d06eb 112 (.N 0xce361e6f 214 (.N 0xc7f0f4e7 49 (.N 0xc55c89ae 206 (.N 0xc41e2da0 204 (.N 0xc388a4a0 120 (.N 0xc35b2049 203 .E .E) (.N 0xc4014106 81 .E .E)) (.N 0xc4a5bc82 48 (.N 0xc462bc4f 205 .E .E) (.E))) (.N 0xc65dae26 79 (.N 0xc5d9ff75 97 (.N 0xc5808a28 164 .E .E) (.E)) (.N 0xc6ac9f41 113 (.N 0xc6ab3fd6 207 .E .E) (.E)))) (.N 0xcadac151 212 (.N 0xca053fb5 209 (.N 0xc9c70421 117 (.N 0xc8371dab 208 .E .E) (.E)) (.N 0xca4f8ee9 211 (.N 0xca0be8b9 210 .E .E) (.E))) (.N 0xcca4906a 97 (.N 0xcc51f23a 213 (.N 0xcb136a6a 158 .E .E) (.E)) (.N 0xcd8ae691 7 (.N 0xcd137f96 160 .E .E) (.E))))) (.N 0xd9297170 50 (.N 0xd3eff81b 220 (.N 0xd1191411 217 (.N 0xcf51d2e0 216 (.N 0xce40f3db 215 .E .E) (.N 0xd0a3ee1c 201 .E .E)) (.N 0xd1b44b2c 219 (.N 0xd1446131 218 .E .E) (.E))) (.N 0xd4e8ce5e 39 (.N 0xd4d69fb7 162 (.N 0xd4bd8d57 79 .E .E) (.E)) (.N 0xd8dedbd6 45 (.N 0xd78ec0f8 120 .E .E) (.E)))) (.N 0xdd0000f3 223 (.N 0xdbafc1b5 221 (.N 0xdaec003d 97 (.N 0xda990a72 81 .E .E) (.E)) (.N 0xdcd6e0dd 51 (.N 0xdcb0ba72 222 .E .E) (.E))) (.N 0xdedce9b7 124 (.N 0xdde85199 225 (.N 0xddd5087e 224 .E .E) (.E)) (.N 0xe06bb6fb 226 (.N 0xe02316dc 120 .E .E) (.E)))))) (.N 0xee4fca46 234 (.N 0xe84397eb 64 (.N 0xe56af9c2 84 (.N 0xe47db1fe 229 (.N 0xe2d9cb3b 74 (.N 0xe22ef215 227 .E .E) (.N 0xe43309f7 228 .E .E)) (.N 0xe5302e39 231 (.N 0xe4af0c6a 230 .E .E) (.E))) (.N 0xe6395672 112 (.N 0xe5f5e60f 8 (.N 0xe5aa4b96 52 .E .E) (.E)) (.N 0xe7bdf95f 53 (.N 0xe701e972 120 .E .E) (.E)))) (.N 0xebb91d58 233 (.N 0xe9adf1d2 100 (.N 0xe98e87e0 89 (.N 0xe98cb0f5 42 .E .E) (.E)) (.N 0xeba2565d 124 (.N 0xeb33c7c3 232 .E .E) (.E))) (.N 0xecac61f5 33 (.N 0xebf2d391 221 (.N 0xebd6157f 97 .E .E) (.E)) (.N 0xedc5011e 107 (.N 0xecf6f78f 49 .E .E) (.E))))) (.N 0xf7337cae 81 (.N 0xf2790758 238 (.N 0xef95accf 54 (.N 0xef1c6636 235 (.N 0xeee2f1bc 176 .E .E) (.E)) (.N 0xf0b6afa3 237 (.N 0xf0aec8d7 236 .E .E) (.E))) (.N 0xf565e9d4 240 (.N 0xf5293942 239 (.N 0xf3b00eb9 117 .E .E) (.E)) (.N 0xf6e52289 241 (.N 0xf690b11e 61 .E .E) (.E)))) (.N 0xfd001f35 243 (.N 0xfafe4df2 117 (.N 0xfa964fc0 31 (.N 0xf9d5167b 75 .E .E) (.E)) (.N 0xfca3329a 242 (.N 0xfb0fda55 207 .E .E) (.E))) (.N 0xfe62f8b4 95 (.N 0xfd5a3714 55 (.N 0xfd062937 137 .E .E) (.E)) (.N 0xff5f7812 244 (.N 0xfeb104df 89 .E .E) (.E))))))))

private def norm2 (g : List Nat) : List Nat :=
  if 33 < edges_ g then g else
  let id := orbitLookup (keyRows g) orbitTree
  if id == 0 then g else
  let p := nibbles g.length (orbitLookup id permTree)
  if isPerm g.length p then permRows g p else g

private theorem norm2_real {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (l : List V) :
    ∃ t, t.Perm l ∧ encode G t = norm2 (encode G l) := by
  unfold norm2
  split
  · exact ⟨l, List.Perm.refl _, rfl⟩
  · dsimp only
    split
    · exact ⟨l, List.Perm.refl _, rfl⟩
    · split
      next hp =>
        rw [encode_length] at hp ⊢
        exact permRows_real G _ l hp
      next => exact ⟨l, List.Perm.refl _, rfl⟩

private def atlasCerts0 : List (List Nat × List (Nat × Nat) × Nat) := [
  ([3,2,30,15,560,388,274,146,3,2,6,3,2,2,1,0],[(35852,1),(19468,1),(25100,1),(37388,1),(12812,1),(34316,1),(17932,1),(24844,1),(37132,1),(12556,1),(35084,1),(18700,1),(24770,1),(17602,1),(3234,1),(4706,1),(1634,1),(8594,1),(2450,1),(12370,1),(36914,1),(34866,1),(242,3),(24769,1),(17601,1),(3233,1),(4705,1),(1633,1),(8593,1),(2449,1),(12369,1),(36913,1),(34865,1),(241,3)],7),
  ([3,12,2113,15,560,388,274,146,3,2,6,3,2,2,1,0],[(35876,2),(3236,19),(1252,32),(12564,30),(8596,4),(2452,22),(8404,7),(36916,19),(4212,14),(19586,7),(12866,26),(17986,26),(37386,51),(12810,7),(34314,15),(17930,7),(24842,7),(35082,14),(18698,12),(35846,31),(12550,11),(3206,7),(8582,14),(2438,18),(8390,26),(1222,8),(25153,26),(37409,24),(3233,24),(12561,2),(8401,24),(34865,55),(4209,29),(19465,10),(25097,37),(12809,14),(34313,32),(17929,11)],132),
  ([7,56,258,801,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,5),(35912,5),(3272,4),(18600,14),(34920,14),(2280,2),(12868,8),(8900,9),(12388,9),(1228,10),(236,7),(35858,9),(19474,9),(25106,14),(37394,14),(12818,2),(24850,13),(37138,5),(12562,4),(18706,1),(35850,9),(35082,9),(18698,9),(12806,8),(12550,10),(3265,10),(8897,9),(12385,9),(2273,16),(12817,7),(12561,10)],51),
  ([7,56,290,801,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,41),(35912,55),(35112,8),(18728,6),(34920,6),(8900,16),(1732,70),(12388,9),(8420,52),(1228,6),(236,31),(35858,1),(19474,7),(25106,6),(37394,5),(12818,10),(34322,9),(24850,44),(37138,36),(12562,48),(35082,40),(18698,48),(12806,38),(12865,6),(12577,10),(8417,22),(2273,77),(12561,31)],146),
  ([7,56,386,769,7,24,130,145,3,2,6,3,2,2,1,0],[(35912,1),(3272,3),(2280,2),(12868,1),(8900,1),(12388,1),(8420,1),(716,4),(35858,2),(19474,2),(12818,2),(24850,4),(37138,3),(35082,4),(18698,4),(12806,2),(12550,2),(3265,2),(8897,1),(1729,2),(12577,2),(12385,1),(8417,1),(2273,2),(12817,1),(12561,2)],10),
  ([7,56,386,785,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,1),(35912,1),(1736,1),(2280,2),(12868,1),(12580,1),(716,1),(24850,2),(37138,1),(35090,1),(35850,1),(19466,1),(12806,1),(12550,1),(3265,1),(8417,1),(12561,2)],4),
  ([7,56,386,801,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,4),(35912,6),(3272,1),(12868,1),(8900,4),(12580,4),(12388,4),(236,1),(35858,1),(12818,5),(24850,2),(37138,1),(35850,4),(19466,3),(18698,3),(12806,2),(12550,3),(3265,4),(8417,2),(2273,1),(12817,5)],12),
  ([7,56,1058,2241,7,24,130,145,3,2,6,3,2,2,1,0],[(12872,5),(8904,16),(8424,16),(19588,8),(1732,45),(36964,8),(34916,8),(2276,38),(236,10),(35858,3),(19474,22),(24850,17),(37138,39),(12562,19),(35090,6),(18706,25),(12810,9),(24842,19),(12554,11),(35846,27),(4622,16),(35905,6),(3265,8),(8417,46),(2273,13),(35857,2),(24849,8),(12561,8),(35089,8)],91),
  ([7,56,1090,2177,7,24,130,145,3,2,6,3,2,2,1,0],[(25224,7),(12872,13),(1736,12),(12584,2),(12392,6),(8424,6),(3268,7),(37156,4),(35108,2),(18724,4),(18596,9),(36964,9),(2276,5),(17548,7),(1228,12),(4396,2),(4204,7),(236,3),(19474,13),(25106,7),(37394,12),(12818,7),(34322,12),(17938,3),(24850,12),(37138,3),(12562,5),(35090,6),(18706,8),(24842,15),(35846,13),(37126,5),(35078,6),(4366,11),(18049,3),(37441,7),(3265,7),(8897,13),(1729,3),(12577,4),(34913,15),(8417,8),(2273,12),(35857,7),(12561,9)],68),
  ([7,56,1090,2193,7,24,130,145,3,2,6,3,2,2,1,0],[(25224,557),(18056,282),(8904,21),(1736,148),(24744,165),(12392,204),(8424,378),(35908,76),(18724,678),(18596,458),(36964,430),(34916,378),(1228,514),(4204,310),(19474,225),(25106,176),(37394,264),(34322,854),(24850,392),(12562,225),(35090,153),(18706,275),(25098,286),(12810,408),(35846,353),(37126,458),(35078,51),(18694,16),(19585,16),(8897,498),(36961,574),(12385,76),(34913,193),(2273,144),(12817,310),(37137,148),(35089,266)],2209),
  ([7,56,1090,2241,7,24,130,145,3,2,6,3,2,2,1,0],[(25224,1),(12872,2),(8904,5),(12584,1),(12392,2),(3268,4),(18596,2),(34916,2),(4204,2),(19474,4),(37394,3),(12818,2),(34322,1),(17938,1),(12810,1),(24842,6),(12554,1),(35846,4),(35078,2),(4366,2),(3265,1),(8417,2),(2273,3),(35857,4),(34321,2)],12)]
private def atlasCerts1 : List (List Nat × List (Nat × Nat) × Nat) := [
  ([7,56,1538,2241,7,24,130,145,3,2,6,3,2,2,1,0],[(12872,3),(8904,8),(12584,4),(24744,1),(12392,5),(19588,9),(35908,5),(3268,5),(1732,1),(34916,4),(236,2),(35858,5),(37394,1),(12818,8),(37138,2),(18706,7),(25098,1),(12810,3),(24842,6),(12554,5),(35846,5),(34310,2),(35078,4),(16654,1),(36961,1),(12385,6),(2273,7),(35857,9),(12817,1),(12561,1)],24),
  ([7,56,1602,1153,7,24,130,145,3,2,6,3,2,2,1,0],[(1736,3),(12584,3),(12392,3),(19588,4),(35908,3),(35108,2),(18724,3),(18596,4),(33868,5),(1228,4),(236,4),(19474,3),(25106,4),(34322,2),(17938,3),(24850,3),(37138,4),(18706,2),(12810,5),(12554,4),(35846,2),(35078,3),(8897,3),(1729,2),(12577,2),(18593,5),(8417,4),(2273,1),(12817,4)],19),
  ([7,56,1602,2177,7,24,130,145,3,2,6,3,2,2,1,0],[(8904,4),(1736,3),(12584,2),(12392,1),(19588,3),(35908,3),(3268,2),(35108,2),(34916,3),(17548,2),(1228,1),(236,3),(35858,4),(37394,1),(12818,2),(34322,3),(24850,4),(37138,3),(12810,3),(24842,1),(12554,3),(35078,1),(18694,5),(12385,5),(34913,1),(2273,4),(37393,2),(12817,3)],15),
  ([7,56,3074,2241,7,24,130,145,3,2,6,3,2,2,1,0],[(12872,2),(8904,1),(12584,1),(24744,1),(34372,1),(3268,1),(34916,1),(35858,1),(19474,1),(25098,1),(24842,2),(12554,1),(35846,1),(35078,1),(2273,2),(35857,1),(19473,1)],4),
  ([7,56,3138,2177,7,24,130,145,3,2,6,3,2,2,1,0],[(12872,61),(8904,9),(1736,60),(24744,57),(12392,26),(35908,22),(3268,34),(37156,33),(35108,15),(36964,5),(2276,51),(1228,27),(4204,9),(236,22),(35858,11),(19474,68),(25106,62),(37394,47),(34322,15),(24850,20),(12562,42),(35090,31),(18706,46),(12810,41),(24842,69),(12554,9),(35846,44),(37126,28),(35078,45),(4366,17),(3265,34),(1729,10),(34913,61),(8417,95),(35857,43),(25105,12),(17937,5)],260),
  ([7,516,284,801,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,1),(35912,1),(35112,1),(18728,1),(34324,1),(17940,1),(24852,1),(37140,1),(1730,1),(234,1),(12806,1),(12550,1),(1729,1),(2273,1),(12817,1),(12561,1)],3),
  ([7,516,284,804,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,2),(35112,3),(18728,1),(18600,3),(35864,3),(35096,1),(25108,5),(37396,2),(37140,2),(17436,1),(16668,3),(25218,1),(8898,1),(1730,3),(36962,5),(8418,3),(16554,3),(12806,2),(24838,1),(12550,2),(33806,5),(35905,1),(3265,2),(1729,1),(12577,4),(24737,1),(12385,2),(2273,2),(35857,3),(19473,2),(37393,1),(12817,3),(12561,1)],13),
  ([7,528,1602,1169,7,24,130,145,3,2,6,3,2,2,1,0],[(37448,3),(34376,2),(1736,2),(12392,2),(19588,2),(35908,2),(35108,5),(18724,1),(18596,4),(2276,3),(24866,2),(12578,2),(17938,7),(24850,2),(37138,5),(12810,2),(8842,3),(12330,3),(8362,2),(16678,1),(33806,5),(1166,3),(35905,4),(3265,4),(8897,3),(12577,4),(2273,3),(19473,3),(25105,3),(12817,2),(37137,3),(35089,3),(18705,2)],17),
  ([7,528,1608,1169,7,24,130,145,3,2,6,3,2,2,1,0],[(34376,2),(8904,1),(36968,2),(8424,1),(18724,1),(18596,1),(19476,1),(35092,1),(12578,1),(25106,1),(12810,1),(16662,1),(33806,1),(1166,1),(35905,1),(12865,1),(3265,1),(12577,1),(25105,1),(18705,1)],4),
  ([7,536,1602,1153,7,24,130,145,3,2,6,3,2,2,1,0],[(1736,27),(37160,4),(12584,42),(36968,19),(19588,27),(35908,45),(35108,23),(18724,69),(18596,23),(34916,2),(32876,14),(236,30),(25218,45),(34322,65),(17938,30),(24850,30),(37138,30),(37386,1),(12810,27),(37130,14),(12554,3),(8842,20),(33806,11),(33038,16),(1166,18),(24737,5),(18593,40),(12385,15),(34913,15),(2273,15),(25105,65),(12817,27),(35089,45)],167),
  ([7,536,1608,1153,7,24,130,145,3,2,6,3,2,2,1,0],[(8904,39),(12584,86),(36968,131),(19588,4),(35108,18),(18724,57),(18596,113),(35860,76),(19476,14),(35092,70),(25218,113),(18050,4),(37394,23),(34322,51),(37386,54),(12810,18),(12554,128),(17542,85),(16662,39),(33806,74),(33038,36),(1166,125),(12865,131),(3265,82),(1729,68),(24865,39),(35105,50),(24737,11),(18593,14),(34913,39),(2273,64),(25105,14),(18705,111)],384)]
private def atlasCerts2 : List (List Nat × List (Nat × Nat) × Nat) := [
  ([7,560,290,801,7,24,130,145,3,2,6,3,2,2,1,0],[(19592,1),(35912,1),(35112,1),(18728,1),(1732,1),(17548,1),(236,1),(12578,2),(37394,1),(17938,1),(24850,1),(37138,1),(12806,1),(33806,1),(1729,2),(2273,2),(12817,1),(35089,1),(18705,1)],4),
  ([7,24,3074,2145,7,24,146,145,3,2,6,3,2,2,1,0],[(12584,21),(18728,40),(24744,7),(18600,8),(12392,20),(8424,28),(37444,19),(34372,59),(1732,25),(4396,6),(2348,60),(4204,15),(236,19),(18050,7),(12818,18),(34322,3),(17938,62),(37138,29),(35090,8),(18706,11),(18698,5),(24714,12),(35078,1),(3206,18),(1670,36),(4366,32),(2318,9),(19585,21),(34369,14),(1729,2),(37153,27),(24737,44),(18593,12),(36961,33),(25105,40),(34321,8),(17937,19),(37137,19)],160),
  ([7,40,3138,2081,7,24,146,145,3,2,6,3,2,2,1,0],[(19592,10),(12584,11),(24744,17),(12392,2),(35108,7),(36964,17),(3212,24),(1228,29),(4396,10),(2348,6),(2220,5),(12866,19),(37394,5),(17938,18),(37138,15),(18706,17),(19466,11),(33862,13),(4366,14),(2318,19),(4174,26),(1102,7),(25217,8),(18049,19),(37441,8),(8897,10),(1729,15),(12577,23),(24737,1),(18593,28),(36961,1),(12385,17),(35857,21),(25105,8),(37393,21),(12817,2),(34321,16),(18705,8)],99),
  ([7,56,3074,2081,7,24,146,145,3,2,6,3,2,2,1,0],[(19592,6),(18728,35),(24744,26),(37444,29),(34372,35),(1732,62),(3212,44),(1228,1),(4396,25),(2348,3),(4204,36),(236,42),(25106,26),(12818,30),(17938,38),(37138,38),(35090,8),(18706,35),(24842,3),(12554,4),(35078,21),(4366,21),(2318,5),(19585,26),(18049,12),(37441,20),(12865,2),(8897,30),(1729,5),(37153,6),(12577,3),(24737,26),(12385,4),(8417,38),(25105,3),(34321,6),(17937,11),(12561,25)],157),
  ([7,56,3074,2113,7,24,146,145,3,2,6,3,2,2,1,0],[(25224,10),(12872,6),(24872,10),(12584,3),(18600,15),(37444,8),(1732,13),(35108,14),(36964,7),(4684,8),(716,7),(236,6),(19474,6),(37394,4),(17938,15),(37138,6),(12562,3),(18698,1),(34310,10),(37126,5),(4622,1),(2318,19),(19585,1),(18049,4),(12865,3),(1729,5),(35105,24),(24737,16),(8417,3),(35857,6),(19473,2),(34321,12),(17937,8),(18705,4)],51),
  ([7,56,3138,2049,7,24,146,145,3,2,6,3,2,2,1,0],[(25224,1),(18056,1),(12872,2),(1736,1),(8424,1),(35108,2),(1228,1),(2348,1),(2220,1),(4204,1),(37394,1),(34322,1),(18706,2),(3086,2),(4366,2),(19585,2),(37441,1),(1729,2),(12385,2),(35857,2),(37393,1),(37137,2)],6),
  ([7,132,3092,2178,7,24,146,145,3,2,6,3,2,2,1,0],[(25224,27),(18056,33),(12872,33),(1736,8),(24856,19),(37444,45),(34372,37),(35860,35),(34324,25),(37140,44),(35092,37),(19586,33),(12578,15),(35106,70),(18594,60),(36962,8),(24842,8),(24714,103),(17546,8),(8394,19),(35846,52),(37126,4),(35078,8),(36934,81),(4366,26),(19585,35),(25217,48),(18049,22),(12577,37),(18593,33),(36961,8),(25105,49),(37393,46),(12817,2),(34321,35),(17937,9),(12561,16)],231),
  ([7,388,3076,2054,7,24,146,145,3,2,6,3,2,2,1,0],[(25224,9),(18056,8),(18712,7),(34372,20),(1732,7),(37396,7),(1676,6),(1564,16),(24866,2),(37154,2),(12578,11),(35106,4),(18722,17),(24738,4),(18594,16),(36962,18),(12386,5),(8418,7),(12554,1),(24714,11),(35078,20),(36934,6),(4366,7),(34369,17),(1729,6),(37153,7),(24737,6),(8417,1),(25105,6),(17937,21),(37137,6)],57),
  ([7,388,3092,2050,7,24,146,145,3,2,6,3,2,2,1,0],[(19592,2),(25224,5),(18056,3),(8904,2),(1736,2),(19480,2),(34372,9),(35860,3),(37140,5),(35092,1),(1564,4),(12578,5),(35106,1),(18722,3),(18594,9),(36962,6),(12386,1),(8418,3),(24714,5),(35078,6),(36934,4),(2318,4),(4174,4),(19585,2),(18049,3),(8897,2),(1729,2),(35105,4),(24737,4),(36961,4),(19473,2),(34321,8),(17937,2)],25),
  ([7,584,3136,2144,7,24,146,145,3,2,6,3,2,2,1,0],[(18728,1),(24744,1),(35108,1),(236,1),(2332,1),(18050,1),(1730,1),(37394,1),(17938,1),(12362,1),(36934,1),(34369,1),(24865,1),(35105,1),(18705,1)],3),
  ([7,2056,3138,2113,7,24,146,145,3,2,6,3,2,2,1,0],[(25224,17),(12872,31),(24872,1),(18728,14),(24744,11),(18600,14),(35108,17),(36964,31),(2348,11),(2220,1),(19586,17),(34370,12),(1730,30),(19474,1),(37394,14),(34322,17),(17938,11),(37138,16),(18706,31),(18570,4),(17034,24),(4682,14),(37126,15),(3206,13),(36934,7),(33862,2),(1222,2),(4366,31),(2318,31),(2190,18),(4174,8),(206,30),(19585,31),(12865,7),(34369,14),(8897,15),(1729,16),(24865,18),(12577,30),(35105,24),(18721,4),(24737,31),(36961,14),(12385,8),(8417,31),(35857,11),(19473,1),(37393,12),(12817,2),(34321,17),(24849,13),(37137,30),(12561,2),(18705,17)],167)]
private def atlasCerts3 : List (List Nat × List (Nat × Nat) × Nat) := [
  ([7,2072,3074,2113,7,24,146,145,3,2,6,3,2,2,1,0],[(25224,209),(12872,184),(8904,23),(24872,64),(18728,143),(24744,112),(18600,88),(37444,66),(1732,115),(37156,87),(35108,176),(36964,145),(4684,64),(716,86),(2348,222),(236,2),(19586,112),(18050,146),(37394,147),(17938,90),(37138,145),(18706,2),(18570,88),(34310,232),(37126,87),(3206,64),(1670,3),(4622,159),(4366,176),(2318,222),(2190,143),(654,181),(19585,209),(37441,21),(12865,113),(34369,114),(1729,180),(24865,3),(12577,232),(35105,159),(18721,181),(24737,146),(36961,147),(8417,90),(35857,184),(19473,23),(25105,180),(12817,135),(34321,134),(24849,115),(37137,66),(35089,64),(18705,86)],1260),
  ([7,536,578,1153,7,24,194,145,3,2,6,3,2,2,1,0],[(37448,14),(34376,1),(37160,1),(36968,1),(35908,11),(24868,7),(35108,15),(24740,13),(1228,5),(8492,16),(32876,5),(18050,16),(25106,13),(34322,6),(37138,11),(37386,1),(12554,8),(1674,7),(24710,11),(33806,18),(33038,9),(8462,5),(8334,11),(1166,8),(25217,9),(35905,11),(34369,1),(1729,15),(37153,4),(12577,6),(35105,1),(18721,1),(24737,18),(34913,11),(2273,11),(19473,6),(37393,11),(12817,11),(34321,4),(17937,1),(24849,6),(37137,11),(18705,9)],71),
  ([7,4228,2308,2308,7,24,194,145,3,2,6,3,2,2,1,0],[(19592,22),(25224,27),(18056,25),(24872,25),(24744,15),(18600,3),(25112,3),(24856,22),(37444,25),(34372,3),(1732,6),(12820,7),(34324,16),(37140,21),(8844,11),(1564,16),(35906,21),(37154,1),(12578,6),(35106,6),(36962,25),(2274,7),(2346,28),(8362,11),(37126,16),(12550,31),(33862,14),(1222,31),(8334,6),(18049,6),(35905,7),(1729,16),(24865,6),(12577,16),(18721,15),(36961,12),(34913,38),(37393,38),(17937,15),(37137,7)],132),
  ([15,4144,3076,2194,1170,3,2,6,3,2,6,3,2,2,1,0],[(24976,2),(18832,1),(18736,1),(25160,7),(17992,2),(12488,2),(24728,1),(35908,5),(37444,3),(2452,3),(1612,2),(4300,1),(3122,2),(8498,6),(12810,5),(34310,3),(37126,3),(2326,6),(4622,1),(1550,1),(1054,2),(24961,2),(18625,6),(25121,4),(35105,1),(18721,2)],15),
  ([15,2192,2084,2180,1153,3,2,70,3,2,6,3,2,2,1,0],[(19536,4),(25168,2),(18000,4),(12840,3),(17960,4),(24856,4),(8600,2),(37444,2),(12868,1),(12484,1),(8788,1),(1620,4),(2260,4),(12812,1),(12428,1),(8732,1),(1564,2),(8348,1),(37250,4),(35202,4),(35874,1),(19490,1),(37154,2),(35106,1),(18722,1),(18706,2),(17450,2),(16682,4),(16666,4),(35846,3),(36998,4),(4238,2),(158,4),(12673,4),(35201,2),(35905,4),(19521,2),(37441,4),(12865,4),(12481,2),(35873,1),(19489,1),(37409,4),(34337,2),(24865,4),(35105,1)],25),
  ([15,2192,2084,2180,1161,3,2,70,3,2,6,3,2,2,1,0],[(19536,1),(25168,2),(12680,2),(12840,2),(17960,2),(24872,2),(12484,3),(35012,1),(3156,1),(8788,1),(1620,2),(8404,1),(2260,2),(8732,1),(1564,1),(8348,2),(37154,1),(35106,1),(18722,2),(19474,2),(4490,3),(17450,1),(16682,1),(4394,2),(17434,3),(35846,2),(36998,2),(2198,2),(4238,1),(1054,2),(158,1),(12673,1),(35201,2),(35905,3),(19521,1),(12865,3),(17985,2),(37057,2),(12481,1),(19489,3),(25121,1),(24865,2),(37153,2),(12577,1),(35105,1),(18721,1)],17),
  ([15,2192,2084,2180,1169,3,2,70,3,2,6,3,2,2,1,0],[(19536,394),(25128,155),(12840,285),(17960,386),(12584,178),(12868,288),(34372,22),(37060,178),(3156,155),(8404,115),(2260,378),(12812,236),(8348,548),(35874,155),(19490,260),(18706,29),(2450,117),(4490,65),(17450,3),(16682,237),(4394,78),(17434,95),(16666,283),(410,318),(36998,145),(34950,404),(4238,166),(1054,571),(12673,373),(35905,469),(19521,17),(25153,289),(37441,94),(12865,284),(34369,1),(17985,123),(37057,117),(12481,136),(35009,56),(19489,500),(37409,329),(34337,49),(24865,155),(12577,164),(18721,22)],2019),
  ([15,2192,2340,2180,1153,3,2,70,3,2,6,3,2,2,1,0],[(19536,761),(12680,131),(25112,226),(17944,369),(37444,47),(12868,313),(34372,496),(12484,498),(1620,360),(8404,327),(12812,741),(12428,189),(8732,332),(1564,17),(35202,95),(35874,311),(19490,151),(35106,247),(18722,568),(19474,142),(2450,731),(4490,94),(16682,137),(4394,120),(16666,416),(36998,779),(4238,446),(1054,687),(158,213),(37249,226),(12673,139),(35201,432),(35905,300),(19521,102),(25153,149),(37441,581),(17985,402),(35009,482),(35873,148),(19489,191),(37409,180),(17953,136),(35105,147),(18721,709)],3045),
  ([15,2192,3108,2180,1153,3,2,70,3,2,6,3,2,2,1,0],[(19536,8),(25168,29),(12680,28),(12840,14),(17960,8),(24872,1),(25112,14),(24856,16),(8600,29),(35908,1),(37444,29),(34372,2),(37060,28),(1620,28),(2260,14),(1564,29),(37250,18),(35202,14),(37154,21),(19474,14),(18706,21),(2450,8),(17450,21),(4394,22),(17434,18),(16666,18),(35846,31),(36998,2),(34950,1),(3094,1),(4238,29),(1054,16),(158,14),(37249,18),(12673,2),(35201,21),(19521,21),(25153,16),(12865,14),(34369,18),(17985,18),(12481,29),(35009,22),(25121,1),(37409,22),(34337,21),(17953,14),(24865,31),(12577,1)],177),
  ([15,2192,2084,2082,1092,3,34,68,3,2,6,3,2,2,1,0],[(12848,1),(17968,1),(24880,1),(12680,1),(24664,1),(17496,1),(34372,1),(35012,1),(8788,1),(3148,1),(8396,1),(12316,1),(35106,1),(4402,1),(19466,1),(18698,1),(4378,1),(35846,1),(36998,1),(4238,1),(1054,1),(12929,1),(37249,1),(35201,1),(19521,1),(34369,1),(8897,1),(35873,1),(37409,1),(17953,1),(12577,1),(18721,1)],7),
  ([15,2192,2084,2082,1094,3,34,68,3,2,6,3,2,2,1,0],[(25136,16),(12848,1),(17968,16),(12680,13),(19528,8),(24856,7),(37508,5),(34372,7),(8900,16),(12820,16),(3148,16),(8396,8),(2252,9),(12316,16),(35874,8),(19490,10),(18722,12),(17458,1),(4402,17),(18698,13),(4490,12),(17434,16),(35846,5),(36998,8),(34950,12),(4238,10),(2190,10),(4126,1),(1054,16),(37505,12),(12929,10),(19521,9),(25153,8),(17985,16),(35009,17),(8897,9),(35873,12),(19489,10),(37409,8),(12833,10),(34337,5),(24865,13),(12577,12)],99)]

private def atlasCerts : List (List Nat × List (Nat × Nat) × Nat) :=
  atlasCerts0 ++ atlasCerts1 ++ atlasCerts2 ++ atlasCerts3

private def atlas : List (List Nat) := atlasCerts.map Prod.fst

private def missWordFast : List Nat → Nat → Nat
  | [], _ => 0
  | s :: ss, x => 2 * missWordFast ss x + if x &&& s == 0 then 1 else 0

private theorem missWordFast_and (ss : List Nat) (a b : Nat) :
    missWordFast ss a &&& missWordFast ss b = 0 ↔
      ∀ s ∈ ss, ¬((a &&& s == 0) = true ∧ (b &&& s == 0) = true) := by
  induction ss with
  | nil => simp [missWordFast]
  | cons s ss ih =>
    simp only [missWordFast, List.forall_mem_cons]
    have e (x : Nat) : 2 * missWordFast ss x + (if x &&& s == 0 then 1 else 0) =
        Nat.bit (x &&& s == 0) (missWordFast ss x) := by
      rw [bit_form]; cases (x &&& s == 0) <;> simp
    rw [e a, e b, Nat.land_bit, bit_form]
    cases (a &&& s == 0) <;> cases (b &&& s == 0) <;> simp [ih]

private theorem missWordFast_and3 (ss : List Nat) (a b c : Nat) :
    (missWordFast ss a &&& missWordFast ss b) &&& missWordFast ss c = 0 ↔
      ∀ s ∈ ss, ¬((a &&& s == 0) = true ∧ (b &&& s == 0) = true ∧ (c &&& s == 0) = true) := by
  induction ss with
  | nil => simp [missWordFast]
  | cons s ss ih =>
    simp only [missWordFast, List.forall_mem_cons]
    have e (x : Nat) : 2 * missWordFast ss x + (if x &&& s == 0 then 1 else 0) =
        Nat.bit (x &&& s == 0) (missWordFast ss x) := by
      rw [bit_form]; cases (x &&& s == 0) <;> simp
    rw [e a, e b, e c, Nat.land_bit, Nat.land_bit, bit_form]
    cases (a &&& s == 0) <;> cases (b &&& s == 0) <;> cases (c &&& s == 0) <;> simp [ih]

private structure Atom3 where
  mask : Nat
  cost : Nat
  miss4 : Nat
  miss3 : Nat

private def sort3 (a b c : Nat) : List Nat :=
  if a ≤ b then
    if b ≤ c then [a, b, c] else if a ≤ c then [a, c, b] else [c, a, b]
  else
    if a ≤ c then [b, a, c] else if b ≤ c then [b, c, a] else [c, b, a]

private theorem sort3_perm {a b c x y z : Nat} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : (x = a ∧ y = b ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
          (x = b ∧ y = a ∧ z = c) ∨ (x = b ∧ y = c ∧ z = a) ∨
          (x = c ∧ y = a ∧ z = b) ∨ (x = c ∧ y = b ∧ z = a)) :
    sort3 x y z = [a, b, c] := by
  rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    (unfold sort3; split_ifs <;> grind)

private def checkZ (rem m3 : Nat) (x y : Atom3) (done_ : List Nat → Bool) : List Atom3 → Bool
  | [] => true
  | z :: zs =>
    (if z.cost ≤ rem && y.miss4 &&& z.miss4 == 0 && m3 &&& z.miss3 == 0
     then done_ (sort3 x.mask y.mask z.mask) else true) && checkZ rem m3 x y done_ zs

private def checkY (budget : Nat) (x : Atom3) (done_ : List Nat → Bool) : List Atom3 → Bool
  | [] => true
  | y :: ys => checkZ (budget - x.cost - y.cost) (x.miss3 &&& y.miss3) x y done_ (y :: ys) && checkY budget x done_ ys

private def checkX (budget : Nat) (done_ : List Nat → Bool) : List Atom3 → Bool
  | [] => true
  | x :: xs =>
    let cands := (x :: xs).filter fun y => x.cost + y.cost + 2 ≤ budget && x.miss4 &&& y.miss4 == 0
    checkY budget x done_ cands && checkX budget done_ xs

private def checkTrio (b : List Nat) (budget : Nat) (done_ : List Nat → Bool) : Bool :=
  let I := inds b
  let quads := (I.filter fun p => p.2 == 4).map Prod.fst
  let tris := (I.filter fun p => p.2 == 3).map Prod.fst
  let atoms : List Atom3 := (I.filter fun p => 3 ≤ p.2 + 1 && p.2 + 1 < 6).map fun p =>
    ⟨p.1, p.2, missWordFast quads p.1, missWordFast tris p.1⟩
  checkX budget done_ atoms

private theorem checkZ_sound {rem m3 : Nat} {x y : Atom3} {done_ : List Nat → Bool} {zs : List Atom3}
    (h : checkZ rem m3 x y done_ zs = true) {z : Atom3} (hz : z ∈ zs)
    (hc : z.cost ≤ rem) (hm4 : y.miss4 &&& z.miss4 = 0) (hm3 : m3 &&& z.miss3 = 0) :
    done_ (sort3 x.mask y.mask z.mask) = true := by
  induction zs with
  | nil => simp at hz
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    rcases List.mem_cons.mp hz with rfl | hz
    · simpa [hc, hm4, hm3] using h1
    · exact ih h2 hz

private theorem checkY_sound {budget : Nat} {x : Atom3} {done_ : List Nat → Bool} {ys : List Atom3}
    (h : checkY budget x done_ ys = true) (i j : Nat) (hij : i ≤ j)
    {y z : Atom3} (hy : ys[i]? = some y) (hz : ys[j]? = some z)
    (hc : x.cost + y.cost + z.cost ≤ budget) (hm4 : y.miss4 &&& z.miss4 = 0)
    (hm3 : (x.miss3 &&& y.miss3) &&& z.miss3 = 0) :
    done_ (sort3 x.mask y.mask z.mask) = true := by
  induction ys generalizing i j with
  | nil => simp at hy
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp at hy; subst y
      have hz' : z ∈ w :: ws := List.mem_iff_getElem?.mpr ⟨j, hz⟩
      exact checkZ_sound h1 hz' (by omega) hm4 hm3
    | succ i =>
      cases j with
      | zero => omega
      | succ j => exact ih h2 i j (by omega) (by simpa using hy) (by simpa using hz)

private theorem filter_getElem?_le {α : Type*} (p : α → Bool) (l : List α) (i j : Nat) (hij : i ≤ j)
    {a b : α} (ha : l[i]? = some a) (hb : l[j]? = some b) (pa : p a = true) (pb : p b = true) :
    ∃ (i' j' : Nat), i' ≤ j' ∧ (l.filter p)[i']? = some a ∧ (l.filter p)[j']? = some b := by
  induction l generalizing i j with
  | nil => simp at ha
  | cons w ws ih =>
    cases i with
    | zero =>
      simp at ha; subst a
      simp only [List.filter_cons, pa, if_true]
      cases j with
      | zero => simp at hb; subst b; exact ⟨0, 0, le_refl 0, rfl, rfl⟩
      | succ j =>
        have hb' : b ∈ ws.filter p := List.mem_filter.mpr ⟨List.mem_iff_getElem?.mpr ⟨j, by simpa using hb⟩, pb⟩
        obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hb'
        exact ⟨0, k + 1, Nat.zero_le _, rfl, by simpa using hk⟩
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨i', j', hle, hi', hj'⟩ := ih i j (by omega) (by simpa using ha) (by simpa using hb)
        by_cases pw : p w = true
        · exact ⟨i' + 1, j' + 1, Nat.succ_le_succ hle, by simp [pw, hi'], by simp [pw, hj']⟩
        · have pwf : p w = false := Bool.eq_false_iff.mpr pw
          exact ⟨i', j', hle, by simp [pwf, hi'], by simp [pwf, hj']⟩

private theorem checkX_sound {budget : Nat} {done_ : List Nat → Bool} {xs : List Atom3}
    (h : checkX budget done_ xs = true) (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k)
    {x y z : Atom3} (hx : xs[i]? = some x) (hy : xs[j]? = some y) (hz : xs[k]? = some z)
    (hc : x.cost + y.cost + z.cost ≤ budget) (hcy : 2 ≤ y.cost) (hcz : 2 ≤ z.cost)
    (hxy : x.miss4 &&& y.miss4 = 0) (hxz : x.miss4 &&& z.miss4 = 0) (hyz : y.miss4 &&& z.miss4 = 0)
    (hm3 : (x.miss3 &&& y.miss3) &&& z.miss3 = 0) :
    done_ (sort3 x.mask y.mask z.mask) = true := by
  induction xs generalizing i j k with
  | nil => simp at hx
  | cons w ws ih =>
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
    cases i with
    | zero =>
      simp at hx; subst x
      let pred (u : Atom3) : Bool := w.cost + u.cost + 2 ≤ budget && w.miss4 &&& u.miss4 == 0
      have py : pred y = true := by simp [pred, hxy]; omega
      have pz : pred z = true := by simp [pred, hxz]; omega
      obtain ⟨j', k', hle, hj', hk'⟩ := filter_getElem?_le pred (w :: ws) j k hjk hy hz py pz
      exact checkY_sound h1 j' k' hle hj' hk' hc hyz hm3
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        cases k with
        | zero => omega
        | succ k =>
          exact ih h2 i j k (by omega) (by omega) (by simpa using hx) (by simpa using hy) (by simpa using hz)

private theorem checkTrio_sound (b : List Nat) (budget : Nat) (done_ : List Nat → Bool)
    (h : checkTrio b budget done_ = true)
    {x y z : Nat} (inc : ∀ t ∈ [x, y, z], t ∈ usable 6 3 b)
    (ord : [x, y, z].Pairwise (· ≤ ·)) (ok : okContacts 6 (inds b) [x, y, z] = true)
    (small : countBits b.length x + countBits b.length y + countBits b.length z ≤ budget) :
    done_ [x, y, z] = true := by
  let I := inds b
  let quads := (I.filter fun p => p.2 == 4).map Prod.fst
  let tris := (I.filter fun p => p.2 == 3).map Prod.fst
  let atoms : List Atom3 := (I.filter fun p => 3 ≤ p.2 + 1 && p.2 + 1 < 6).map fun p =>
    ⟨p.1, p.2, missWordFast quads p.1, missWordFast tris p.1⟩
  have get_ (t : Nat) (ht : t ∈ usable 6 3 b) :
      ∃ (idx : Nat) (a : Atom3), atoms[idx]? = some a ∧ a.mask = t ∧ a.cost = countBits b.length t ∧ 2 ≤ a.cost ∧
        a.miss4 = missWordFast quads t ∧ a.miss3 = missWordFast tris t := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    have hmem : (⟨p.1, p.2, missWordFast quads p.1, missWordFast tris p.1⟩ : Atom3) ∈ atoms :=
      List.mem_map.mpr ⟨p, hp, rfl⟩
    obtain ⟨idx, hidx⟩ := List.mem_iff_getElem?.mp hmem
    obtain ⟨hpI, hpf⟩ := List.mem_filter.mp hp
    have hlow := of_decide_eq_true (Bool.and_eq_true_iff.mp hpf).1
    exact ⟨idx, _, hidx, rfl, (point_weight b hpI).symm, show 2 ≤ p.2 by omega, rfl, rfl⟩
  obtain ⟨i1, a1, hi1, hm1, hc1, hl1, h41, h31⟩ := get_ x (inc x (by simp))
  obtain ⟨i2, a2, hi2, hm2, hc2, hl2, h42, h32⟩ := get_ y (inc y (by simp))
  obtain ⟨i3, a3, hi3, hm3, hc3, hl3, h43, h33⟩ := get_ z (inc z (by simp))
  have ok_perm : ∀ {u v w : Nat}, [u, v, w].Perm [x, y, z] → okContacts 6 I [u, v, w] = true := by
    intro u v w hp
    rw [okContacts, List.all_eq_true] at ok ⊢
    intro p hpI
    have h := ok p hpI
    rwa [(hp.filter _).length_eq]
  have check_ordered (i j k : Nat) (hij : i ≤ j) (hjk : j ≤ k) (u v w : Atom3)
      (hu : atoms[i]? = some u) (hv : atoms[j]? = some v) (hw : atoms[k]? = some w)
      (hperm : [u.mask, v.mask, w.mask].Perm [x, y, z])
      (hcases : (u.mask = x ∧ v.mask = y ∧ w.mask = z) ∨ (u.mask = x ∧ v.mask = z ∧ w.mask = y) ∨
                (u.mask = y ∧ v.mask = x ∧ w.mask = z) ∨ (u.mask = y ∧ v.mask = z ∧ w.mask = x) ∨
                (u.mask = z ∧ v.mask = x ∧ w.mask = y) ∨ (u.mask = z ∧ v.mask = y ∧ w.mask = x))
      (hcu : u.cost = countBits b.length u.mask) (hcv : v.cost = countBits b.length v.mask)
      (hcw : w.cost = countBits b.length w.mask) (hlv : 2 ≤ v.cost) (hlw : 2 ≤ w.cost)
      (hu4 : u.miss4 = missWordFast quads u.mask) (hv4 : v.miss4 = missWordFast quads v.mask)
      (hw4 : w.miss4 = missWordFast quads w.mask) (hu3 : u.miss3 = missWordFast tris u.mask)
      (hv3 : v.miss3 = missWordFast tris v.mask) (hw3 : w.miss3 = missWordFast tris w.mask) :
      done_ [x, y, z] = true := by
    have hok' := ok_perm hperm
    have hsum : u.cost + v.cost + w.cost ≤ budget := by
      have hs := (hperm.map (countBits b.length)).sum_eq
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hs
      omega
    have m4 (p q : Nat) (hpq : [p, q].Sublist [u.mask, v.mask, w.mask]) :
        missWordFast quads p &&& missWordFast quads q = 0 := by
      rw [missWordFast_and]
      intro s hs ⟨hp0, hq0⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hrI, hr4⟩ := List.mem_filter.mp hr
      have hr4' : r.2 = 4 := beq_iff_eq.mp hr4
      have hb := of_decide_eq_true (List.all_eq_true.mp hok' r hrI)
      have hsub := (hpq.filter (p := fun t => t &&& r.1 == 0)).length_le
      simp [hp0, hq0] at hsub
      omega
    have m3 : (missWordFast tris u.mask &&& missWordFast tris v.mask) &&& missWordFast tris w.mask = 0 := by
      rw [missWordFast_and3]
      intro s hs ⟨hu0, hv0, hw0⟩
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
      obtain ⟨hrI, hr3⟩ := List.mem_filter.mp hr
      have hr3' : r.2 = 3 := beq_iff_eq.mp hr3
      have hb := of_decide_eq_true (List.all_eq_true.mp hok' r hrI)
      simp [hr3', hu0, hv0, hw0] at hb
    have hres := checkX_sound h i j k hij hjk hu hv hw hsum hlv hlw
      (by rw [hu4, hv4]; exact m4 _ _ (by simp))
      (by rw [hu4, hw4]; exact m4 _ _ (by simp))
      (by rw [hv4, hw4]; exact m4 _ _ (by simp))
      (by rw [hu3, hv3, hw3]; exact m3)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at ord
    have hsort := sort3_perm (ord.1 y (Or.inl rfl)) (ord.2.1 z rfl) hcases
    rwa [hsort] at hres
  rcases le_total i1 i2 with h12 | h21
  · rcases le_total i2 i3 with h23 | h32
    · exact check_ordered i1 i2 i3 h12 h23 a1 a2 a3 hi1 hi2 hi3 (by simp [hm1, hm2, hm3])
        (Or.inl ⟨hm1, hm2, hm3⟩)
        (by rwa [hm1]) (by rwa [hm2]) (by rwa [hm3]) hl2 hl3 (by rwa [hm1]) (by rwa [hm2]) (by rwa [hm3])
        (by rwa [hm1]) (by rwa [hm2]) (by rwa [hm3])
    · rcases le_total i1 i3 with h13 | h31
      · exact check_ordered i1 i3 i2 h13 h32 a1 a3 a2 hi1 hi3 hi2 (by rw [hm1, hm2, hm3]; exact List.Perm.cons x (List.Perm.swap y z []))
          (Or.inr (Or.inl ⟨hm1, hm3, hm2⟩))
          (by rwa [hm1]) (by rwa [hm3]) (by rwa [hm2]) hl3 hl2 (by rwa [hm1]) (by rwa [hm3]) (by rwa [hm2])
          (by rwa [hm1]) (by rwa [hm3]) (by rwa [hm2])
      · exact check_ordered i3 i1 i2 h31 h12 a3 a1 a2 hi3 hi1 hi2 (by rw [hm1, hm2, hm3]; exact (List.Perm.swap x z [y]).trans (List.Perm.cons x (List.Perm.swap y z [])))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm3, hm1, hm2⟩)))))
          (by rwa [hm3]) (by rwa [hm1]) (by rwa [hm2]) hl1 hl2 (by rwa [hm3]) (by rwa [hm1]) (by rwa [hm2])
          (by rwa [hm3]) (by rwa [hm1]) (by rwa [hm2])
  · rcases le_total i1 i3 with h13 | h31
    · exact check_ordered i2 i1 i3 h21 h13 a2 a1 a3 hi2 hi1 hi3 (by rw [hm1, hm2, hm3]; exact List.Perm.swap x y [z])
        (Or.inr (Or.inr (Or.inl ⟨hm2, hm1, hm3⟩)))
        (by rwa [hm2]) (by rwa [hm1]) (by rwa [hm3]) hl1 hl3 (by rwa [hm2]) (by rwa [hm1]) (by rwa [hm3])
        (by rwa [hm2]) (by rwa [hm1]) (by rwa [hm3])
    · rcases le_total i2 i3 with h23 | h32
      · exact check_ordered i2 i3 i1 h23 h31 a2 a3 a1 hi2 hi3 hi1 (by rw [hm1, hm2, hm3]; exact (List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z]))
          (Or.inr (Or.inr (Or.inr (Or.inl ⟨hm2, hm3, hm1⟩))))
          (by rwa [hm2]) (by rwa [hm3]) (by rwa [hm1]) hl3 hl1 (by rwa [hm2]) (by rwa [hm3]) (by rwa [hm1])
          (by rwa [hm2]) (by rwa [hm3]) (by rwa [hm1])
      · exact check_ordered i3 i2 i1 h32 h21 a3 a2 a1 hi3 hi2 hi1 (by rw [hm1, hm2, hm3]; exact (List.Perm.swap y z [x]).trans ((List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z])))
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hm3, hm2, hm1⟩)))))
          (by rwa [hm3]) (by rwa [hm2]) (by rwa [hm1]) hl2 hl1 (by rwa [hm3]) (by rwa [hm2]) (by rwa [hm1])
          (by rwa [hm3]) (by rwa [hm2]) (by rwa [hm1])

private theorem checkTrio_ext (b : List Nat) (budget : Nat) (done_ : List Nat → Bool)
    (h : checkTrio b budget done_ = true) (hbud : 33 - edges_ b - 3 = budget)
    {cs : List Nat} (ex : Extension 6 3 b cs) (he : edges_ (attach cs b) ≤ 33) :
    done_ cs = true := by
  obtain ⟨x, y, z, rfl⟩ : ∃ x y z, cs = [x, y, z] := ⟨_, _, _, List.eq_getElem_of_length_eq_three cs ex.1⟩
  have en := edges_attached [x, y, z] b
  simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at en
  exact checkTrio_sound b budget done_ h ex.2.1 ex.2.2.2.1 ex.2.2.1 (by omega)

private abbrev B2_0 : List Nat := [15,560,388,274,146,3,2,6,3,2,2,1,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem B2_0ok {g : List Nat} (hg : g ∈ grow 6 2 B2_0) (he : edges_ g ≤ 33) : norm2 g ∈ atlas := by
  have hx := cut_contains (tag_floor 6 2 B2_0) hg he
  have chk : (cutGrow 2 33 B2_0 (tagged 6 2 B2_0) (universal (inds B2_0)) (cells 6 (inds B2_0) [] 6 1)).all
      (fun x => atlas.any (· == norm2 x)) = true := by decide +kernel
  obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp chk _ hx)
  exact (beq_iff_eq.mp heq) ▸ ha

private abbrev T0b : List Nat := [7,24,130,145,3,2,6,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_0cert : checkTrio T0b 10 (fun cs => atlas.any (· == norm2 (attach cs T0b))) = true := by decide +kernel
private theorem B3_0ok {cs : List Nat} (ex : Extension 6 3 T0b cs) (he : edges_ (attach cs T0b) ≤ 33) :
    norm2 (attach cs T0b) ∈ atlas := by
  have h := checkTrio_ext T0b 10 (fun cs => atlas.any (· == norm2 (attach cs T0b))) B3_0cert (by decide +kernel) ex he
  obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp h; exact (beq_iff_eq.mp heq) ▸ ha
private abbrev T1b : List Nat := [7,24,146,145,3,2,6,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_1cert : checkTrio T1b 9 (fun cs => atlas.any (· == norm2 (attach cs T1b))) = true := by decide +kernel
private theorem B3_1ok {cs : List Nat} (ex : Extension 6 3 T1b cs) (he : edges_ (attach cs T1b) ≤ 33) :
    norm2 (attach cs T1b) ∈ atlas := by
  have h := checkTrio_ext T1b 9 (fun cs => atlas.any (· == norm2 (attach cs T1b))) B3_1cert (by decide +kernel) ex he
  obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp h; exact (beq_iff_eq.mp heq) ▸ ha
private abbrev T2b : List Nat := [7,24,194,145,3,2,6,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_2cert : checkTrio T2b 9 (fun cs => atlas.any (· == norm2 (attach cs T2b))) = true := by decide +kernel
private theorem B3_2ok {cs : List Nat} (ex : Extension 6 3 T2b cs) (he : edges_ (attach cs T2b) ≤ 33) :
    norm2 (attach cs T2b) ∈ atlas := by
  have h := checkTrio_ext T2b 9 (fun cs => atlas.any (· == norm2 (attach cs T2b))) B3_2cert (by decide +kernel) ex he
  obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp h; exact (beq_iff_eq.mp heq) ▸ ha
private abbrev T3b : List Nat := [7,280,146,145,3,2,6,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_3cert : checkTrio T3b 8 (fun _ => false) = true := by decide +kernel
private theorem B3_3ok {cs : List Nat} (ex : Extension 6 3 T3b cs) (he : edges_ (attach cs T3b) ≤ 33) :
    norm2 (attach cs T3b) ∈ atlas := by
  have h := checkTrio_ext T3b 8 (fun _ => false) B3_3cert (by decide +kernel) ex he
  simp at h
private abbrev T4b : List Nat := [7,280,194,137,3,2,6,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_4cert : checkTrio T4b 8 (fun _ => false) = true := by decide +kernel
private theorem B3_4ok {cs : List Nat} (ex : Extension 6 3 T4b cs) (he : edges_ (attach cs T4b) ≤ 33) :
    norm2 (attach cs T4b) ∈ atlas := by
  have h := checkTrio_ext T4b 8 (fun _ => false) B3_4cert (by decide +kernel) ex he
  simp at h
private abbrev T5b : List Nat := [7,24,98,137,3,12,9,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_5cert : checkTrio T5b 8 (fun cs => atlas.any (· == norm2 (attach cs T5b))) = true := by decide +kernel
private theorem B3_5ok {cs : List Nat} (ex : Extension 6 3 T5b cs) (he : edges_ (attach cs T5b) ≤ 33) :
    norm2 (attach cs T5b) ∈ atlas := by
  have h := checkTrio_ext T5b 8 (fun cs => atlas.any (· == norm2 (attach cs T5b))) B3_5cert (by decide +kernel) ex he
  obtain ⟨a, ha, heq⟩ := List.any_eq_true.mp h; exact (beq_iff_eq.mp heq) ▸ ha
private abbrev T6b : List Nat := [7,132,268,137,3,12,9,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_6cert : checkTrio T6b 8 (fun _ => false) = true := by decide +kernel
private theorem B3_6ok {cs : List Nat} (ex : Extension 6 3 T6b cs) (he : edges_ (attach cs T6b) ≤ 33) :
    norm2 (attach cs T6b) ∈ atlas := by
  have h := checkTrio_ext T6b 8 (fun _ => false) B3_6cert (by decide +kernel) ex he
  simp at h
private abbrev T7b : List Nat := [7,196,268,137,3,12,9,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_7cert : checkTrio T7b 7 (fun _ => false) = true := by decide +kernel
private theorem B3_7ok {cs : List Nat} (ex : Extension 6 3 T7b cs) (he : edges_ (attach cs T7b) ≤ 33) :
    norm2 (attach cs T7b) ∈ atlas := by
  have h := checkTrio_ext T7b 7 (fun _ => false) B3_7cert (by decide +kernel) ex he
  simp at h
private abbrev T8b : List Nat := [7,388,258,134,3,12,9,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_8cert : checkTrio T8b 8 (fun _ => false) = true := by decide +kernel
private theorem B3_8ok {cs : List Nat} (ex : Extension 6 3 T8b cs) (he : edges_ (attach cs T8b) ≤ 33) :
    norm2 (attach cs T8b) ∈ atlas := by
  have h := checkTrio_ext T8b 8 (fun _ => false) B3_8cert (by decide +kernel) ex he
  simp at h
private abbrev T9b : List Nat := [7,388,268,137,3,12,9,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_9cert : checkTrio T9b 7 (fun _ => false) = true := by decide +kernel
private theorem B3_9ok {cs : List Nat} (ex : Extension 6 3 T9b cs) (he : edges_ (attach cs T9b) ≤ 33) :
    norm2 (attach cs T9b) ∈ atlas := by
  have h := checkTrio_ext T9b 7 (fun _ => false) B3_9cert (by decide +kernel) ex he
  simp at h
private abbrev T10b : List Nat := [15,296,196,140,73,1,6,3,2,2,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_10cert : checkTrio T10b 6 (fun _ => false) = true := by decide +kernel
private theorem B3_10ok {cs : List Nat} (ex : Extension 6 3 T10b cs) (he : edges_ (attach cs T10b) ≤ 33) :
    norm2 (attach cs T10b) ∈ atlas := by
  have h := checkTrio_ext T10b 6 (fun _ => false) B3_10cert (by decide +kernel) ex he
  simp at h
private abbrev T11b : List Nat := [15,352,196,146,82,3,10,10,1,0,1,0]
set_option maxRecDepth 50000 in
set_option maxHeartbeats 50000000 in
private theorem B3_11cert : checkTrio T11b 6 (fun _ => false) = true := by decide +kernel
private theorem B3_11ok {cs : List Nat} (ex : Extension 6 3 T11b cs) (he : edges_ (attach cs T11b) ≤ 33) :
    norm2 (attach cs T11b) ∈ atlas := by
  have h := checkTrio_ext T11b 6 (fun _ => false) B3_11cert (by decide +kernel) ex he
  simp at h

private def viable2 : List (List Nat) := [B2_0]
private def viable3 : List (List Nat) := [T0b, T1b, T2b, T3b, T4b, T5b, T6b, T7b, T8b, T9b, T10b, T11b]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem levels_16 : levels norm2 5 16 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem levels_15 : levels norm2 5 15 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem levels_14 : levels norm2 5 14 4 = [] := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem levels_13 : (levels norm2 5 13 4).all (fun b => decide (b ∈ viable2)) = true := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem levels_12 : (levels norm2 5 12 4).all (fun b => decide (b ∈ viable3)) = true := by decide +kernel

private theorem classify16 (d : Nat) (hd : d ≤ 3) (b : List Nat) (hb : b ∈ levels norm2 5 (15 - d) 4)
    (cs : List Nat) (ex : Extension 6 d b cs) (hg : attach cs b ∈ grow 6 d b) (he : edges_ (attach cs b) ≤ 33) :
    norm2 (attach cs b) ∈ atlas := by
  interval_cases d
  · simp [levels_15] at hb
  · simp [levels_14] at hb
  · have allowed := of_decide_eq_true (List.all_eq_true.mp levels_13 b hb)
    simp only [viable2, List.mem_cons, List.not_mem_nil, or_false] at allowed
    subst allowed
    exact B2_0ok hg he
  · have allowed := of_decide_eq_true (List.all_eq_true.mp levels_12 b hb)
    simp only [viable3, List.mem_cons, List.not_mem_nil, or_false] at allowed
    rcases allowed with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact B3_0ok ex he
    · exact B3_1ok ex he
    · exact B3_2ok ex he
    · exact B3_3ok ex he
    · exact B3_4ok ex he
    · exact B3_5ok ex he
    · exact B3_6ok ex he
    · exact B3_7ok ex he
    · exact B3_8ok ex he
    · exact B3_9ok ex he
    · exact B3_10ok ex he
    · exact B3_11ok ex he

set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlasOk0 : atlasCerts0.all (fun c => weightCheck c.1 c.2.1 c.2.2) = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlasOk1 : atlasCerts1.all (fun c => weightCheck c.1 c.2.1 c.2.2) = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlasOk2 : atlasCerts2.all (fun c => weightCheck c.1 c.2.1 c.2.2) = true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 50000000 in
private theorem atlasOk3 : atlasCerts3.all (fun c => weightCheck c.1 c.2.1 c.2.2) = true := by decide +kernel

private theorem noextend (b : List Nat) (hb : b ∈ atlas) : ∃ W lo, weightCheck b W lo = true := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hb
  refine ⟨c.2.1, c.2.2, ?_⟩
  simp only [atlasCerts, List.mem_append] at hc
  rcases hc with ((hc | hc) | hc) | hc
  · exact List.all_eq_true.mp atlasOk0 c hc
  · exact List.all_eq_true.mp atlasOk1 c hc
  · exact List.all_eq_true.mp atlasOk2 c hc
  · exact List.all_eq_true.mp atlasOk3 c hc

end OMA.RamseyFinite
end SixteenVertices

section FourCycles
namespace Deldor14.RamseyParity
open Finset SimpleGraph

private def cross {V : Type*} (G : SimpleGraph V) (p q : V × V) : Prop :=
  G.Adj p.1 q.1 ∧ G.Adj p.1 q.2 ∧ G.Adj p.2 q.1 ∧ G.Adj p.2 q.2

variable {V : Type*} [LinearOrder V]

/-- A quadrilateral rooted at `v`: record its opposite vertex and order its two neighbors. -/
private def Rooted (G : SimpleGraph V) (v : V) :=
  {p : V × (V × V) // v ≠ p.1 ∧ p.2.1 < p.2.2 ∧ cross G (v, p.1) p.2}

private def Oriented (G : SimpleGraph V) :=
  {p : (V × V) × (V × V) //
    p.1.1 ≠ p.1.2 ∧ p.2.1 < p.2.2 ∧ cross G p.1 p.2}

private def firstLt (G : SimpleGraph V) (p : Oriented G) : Prop :=
  p.val.1.1 < p.val.1.2

private def Ordered (G : SimpleGraph V) := Subtype (firstLt G)

private def pairLt (G : SimpleGraph V) (p : Ordered G) : Prop :=
  p.val.val.1.1 < p.val.val.2.1

private def rootedEquiv (G : SimpleGraph V) : (Σ v, Rooted G v) ≃ Oriented G where
  toFun x := ⟨((x.1, x.2.val.1), x.2.val.2), x.2.property⟩
  invFun x := ⟨x.val.1.1, ⟨(x.val.1.2, x.val.2), x.property⟩⟩
  left_inv := by rintro ⟨v, ⟨⟨u, a, b⟩, h⟩⟩; rfl
  right_inv := by rintro ⟨⟨⟨v, u⟩, a, b⟩, h⟩; rfl

private def flipFirst (G : SimpleGraph V) (p : Oriented G) : Oriented G :=
  ⟨(p.val.1.swap, p.val.2), p.property.1.symm, p.property.2.1,
    p.property.2.2.2.2.1, p.property.2.2.2.2.2, p.property.2.2.1, p.property.2.2.2.1⟩

private theorem flipFirst_involutive (G : SimpleGraph V) :
    Function.Involutive (flipFirst G) := by
  rintro ⟨⟨⟨v, u⟩, a, b⟩, h⟩
  rfl

private theorem flipFirst_switch (G : SimpleGraph V) (p : Oriented G) :
    firstLt G (flipFirst G p) ↔ ¬ firstLt G p := by
  change p.val.1.2 < p.val.1.1 ↔ ¬ p.val.1.1 < p.val.1.2
  exact ⟨not_lt_of_gt, fun h => lt_of_le_of_ne (le_of_not_gt h) p.property.1.symm⟩

private def flipPairs (G : SimpleGraph V) (p : Ordered G) : Ordered G :=
  ⟨⟨(p.val.val.2, p.val.val.1), p.val.property.2.1.ne, p.property,
    p.val.property.2.2.1.symm, p.val.property.2.2.2.2.1.symm,
    p.val.property.2.2.2.1.symm, p.val.property.2.2.2.2.2.symm⟩,
    p.val.property.2.1⟩

private theorem flipPairs_involutive (G : SimpleGraph V) :
    Function.Involutive (flipPairs G) := by
  rintro ⟨⟨⟨⟨v, u⟩, a, b⟩, h⟩, h'⟩
  rfl

private theorem flipPairs_switch (G : SimpleGraph V) (p : Ordered G) :
    pairLt G (flipPairs G p) ↔ ¬ pairLt G p := by
  change p.val.val.2.1 < p.val.val.1.1 ↔ ¬ p.val.val.1.1 < p.val.val.2.1
  exact ⟨not_lt_of_gt, fun h =>
    lt_of_le_of_ne (le_of_not_gt h) p.val.property.2.2.1.ne.symm⟩

/-- An involution switching the two sides of a predicate gives two copies of either side. -/
private def splitBool {α : Type*} (p : α → Prop) [DecidablePred p]
    (s : α → α) (hs : Function.Involutive s) (hp : ∀ x, p (s x) ↔ ¬ p x) :
    α ≃ Bool × Subtype p where
  toFun x := if h : p x then (false, ⟨x, h⟩) else (true, ⟨s x, (hp x).mpr h⟩)
  invFun x := if x.1 = true then s x.2.val else x.2.val
  left_inv x := by
    by_cases h : p x <;> simp [h, hs x]
  right_inv := by
    rintro ⟨b, x, hx⟩
    cases b
    · simp [hx]
    · simp [show ¬ p (s x) from fun h => (hp x).mp h hx, hs x]

private theorem incidence_divisible_by_four [Fintype V] (G : SimpleGraph V) :
    4 ∣ ∑ v, Nat.card (Rooted G v) := by
  classical
  let (v : V) : Fintype (Rooted G v) := by
    unfold Rooted
    exact Fintype.ofFinite _
  let : Fintype (Oriented G) := by
    unfold Oriented
    exact Fintype.ofFinite _
  let : Fintype (Ordered G) := by
    unfold Ordered
    exact Fintype.ofFinite _
  let : Fintype (Subtype (pairLt G)) := Fintype.ofFinite _
  let e₁ := splitBool (firstLt G) (flipFirst G) (flipFirst_involutive G) (flipFirst_switch G)
  let e₂ := splitBool (pairLt G) (flipPairs G) (flipPairs_involutive G) (flipPairs_switch G)
  have h := Fintype.card_congr ((rootedEquiv G).trans
    (e₁.trans ((Equiv.refl Bool).prodCongr e₂)))
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool] at h
  simp_rw [Nat.card_eq_fintype_card]
  rw [h]
  exact ⟨Fintype.card (Subtype (pairLt G)), by omega⟩

section Census
open Finset SimpleGraph
variable (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj]
variable (ht : G.CliqueFree 3) (hc : Gᶜ.CliqueFree 7) (reg : ∀ x, G.degree x = 6)

private abbrev common (v w : Fin 23) := G.neighborFinset v ∩ G.neighborFinset w

include ht in
private theorem no_triangle {a v w : Fin 23} (av : G.Adj a v) (aw : G.Adj a w)
    (ne : v ≠ w) : ¬ G.Adj v w :=
  G.isIndepSet_neighborSet_of_triangleFree ht a av aw ne

include ht hc reg in
private theorem row_positive (v w : Fin 23) (hw : w ∈ Gᶜ.neighborFinset v) :
    0 < (common G v w).card := by
  classical
  rw [Finset.card_pos]
  by_contra none
  have cw := (Gᶜ.mem_neighborFinset _ _).mp hw
  have wn : w ∉ G.neighborFinset v := fun h => cw.2 ((G.mem_neighborFinset _ _).mp h)
  apply hc (insert w (G.neighborFinset v))
  constructor
  · rw [Finset.coe_insert,SimpleGraph.isClique_insert_of_notMem wn]
    constructor
    · rw [G.isClique_compl, G.coe_neighborFinset]
      exact G.isIndepSet_neighborSet_of_triangleFree ht v
    · intro a ha
      refine ⟨?_,?_⟩
      · rintro rfl
        exact wn ha
      · intro adj
        exact none ⟨a,mem_inter.mpr ⟨ha,(G.mem_neighborFinset _ _).mpr adj⟩⟩
  · rw [card_insert_of_notMem wn,card_neighborFinset_eq_degree,reg]

include ht reg in
private theorem row_sum (v : Fin 23) :
    ∑ w ∈ Gᶜ.neighborFinset v, (common G v w).card = 30 := by
  classical
  let N := G.neighborFinset v
  let B := Gᶜ.neighborFinset v
  have eq (u) (hu : u ∈ N) : B.filter (G.Adj u) = (G.neighborFinset u).erase v := by
    ext w
    have uv := ((G.mem_neighborFinset _ _).mp hu).symm
    simp only [B,mem_filter,mem_neighborFinset,compl_adj,mem_erase]
    constructor
    · rintro ⟨⟨vw,_⟩,uw⟩
      exact ⟨vw.symm,uw⟩
    · rintro ⟨wv,uw⟩
      exact ⟨⟨wv.symm,no_triangle G ht uv uw wv.symm⟩,uw⟩
  calc
    _ = ∑ w ∈ B, ∑ u ∈ N, (if G.Adj u w then 1 else 0 : ℕ) := by
      apply sum_congr rfl
      intro w _
      rw [sum_boole]
      congr 1
      ext a
      simp [common,N,G.adj_comm]
    _ = ∑ u ∈ N, ∑ w ∈ B, (if G.Adj u w then 1 else 0 : ℕ) := by rw [Finset.sum_comm]
    _ = ∑ _ ∈ N, 5 := by
      apply sum_congr rfl
      intro u hu
      have vu := (G.mem_neighborFinset _ _).mp hu
      rw [sum_boole,eq u hu,card_erase_of_mem ((G.mem_neighborFinset _ _).mpr vu.symm),
        card_neighborFinset_eq_degree,reg]
      norm_num
    _ = 30 := by simp [N,reg]

include ht hc reg in
private theorem opposite_count (v : Fin 23)
    (small : ∀ w ∈ Gᶜ.neighborFinset v, (common G v w).card ≤ 2) :
    ((Gᶜ.neighborFinset v).filter (fun w => (common G v w).card = 2)).card = 14 := by
  classical
  let B := Gᶜ.neighborFinset v
  have size : B.card = 16 := by
    change Gᶜ.degree v = 16
    rw [G.degree_compl,Fintype.card_fin,reg]
  have value :
      ∑ w ∈ B, (common G v w).card =
      ∑ w ∈ B, (1 + if (common G v w).card = 2 then 1 else 0) := by
    apply sum_congr rfl
    intro w hw
    have lo := row_positive G ht hc reg v w hw
    have hi := small w hw
    split_ifs <;> omega
  rw [sum_add_distrib,sum_boole,sum_const,nsmul_eq_mul,mul_one,size] at value
  have total := row_sum G ht reg v
  change ∑ w ∈ B, (common G v w).card = 30 at total
  rw [total] at value
  change 30 = 16 + (B.filter (fun w => (common G v w).card = 2)).card at value
  change (B.filter _).card=14
  omega
include ht in
private theorem pair_info {v w a b : Fin 23} (vw : v ≠ w) (ab : a<b)
    (x : cross G (v,w) (a,b))
    (small : ∀ w ∈ Gᶜ.neighborFinset v, (common G v w).card ≤ 2) :
    w ∈ Gᶜ.neighborFinset v ∧ common G v w = {a,b} := by
  obtain ⟨va,vb,wa,wb⟩ := x
  have hw : w ∈ Gᶜ.neighborFinset v :=
    (Gᶜ.mem_neighborFinset _ _).mpr ⟨vw,no_triangle G ht va.symm wa.symm vw⟩
  refine ⟨hw,(eq_of_subset_of_card_le ?_ ?_).symm⟩
  · intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> simp [common,va,vb,wa,wb]
  · rw [card_pair ab.ne]
    exact small w hw

include ht hc reg in
private theorem rooted_count (v : Fin 23)
    (small : ∀ w ∈ Gᶜ.neighborFinset v, (common G v w).card ≤ 2) :
    Nat.card (Rooted G v) = 14 := by
  classical
  let S := (Gᶜ.neighborFinset v).filter (fun w => (common G v w).card=2)
  let f (p : Rooted G v) : ↥S := ⟨p.val.1,by
    obtain ⟨h,eq⟩ := pair_info G ht p.property.1 p.property.2.1 p.property.2.2 small
    exact mem_filter.mpr ⟨h,(congrArg Finset.card eq).trans (card_pair p.property.2.1.ne)⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨⟨w,a,b⟩,vw,ab,x⟩ ⟨⟨w',c,d⟩,vw',cd,x'⟩ e
    obtain rfl : w=w' := congrArg Subtype.val e
    change a<b at ab
    change c<d at cd
    have eq : common G v w = {a,b} := (pair_info G ht vw ab x small).2
    obtain ⟨vc,vd,wc,wd⟩ := x'
    have hc : c ∈ common G v w := by simp [common,vc,wc]
    have hd : d ∈ common G v w := by simp [common,vd,wd]
    rw [eq] at hc hd
    simp only [mem_insert,mem_singleton] at hc hd
    have ac : a=c := by rcases hc with hc|hc <;> rcases hd with hd|hd <;> omega
    have bd : b=d := by rcases hc with hc|hc <;> rcases hd with hd|hd <;> omega
    subst c; subst d; rfl
  have onto : Function.Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨hw,cw⟩ := mem_filter.mp hw
    have vw := ((Gᶜ.mem_neighborFinset _ _).mp hw).1
    obtain ⟨a,b,ne,eq⟩ := card_eq_two.mp cw
    have make (i j : Fin 23) (lt : i<j) (hi : i∈common G v w) (hj : j∈common G v w) :
        ∃ p : Rooted G v, (f p).val=w := by
      simp only [common,mem_inter,mem_neighborFinset] at hi hj
      exact ⟨⟨⟨w,i,j⟩,vw,lt,hi.1,hj.1,hi.2,hj.2⟩,rfl⟩
    have ha : a ∈ common G v w := by simp [eq]
    have hb : b ∈ common G v w := by simp [eq]
    rcases lt_or_gt_of_ne ne with ab|ba
    · obtain ⟨p,hp⟩ := make a b ab ha hb
      exact ⟨p,Subtype.ext hp⟩
    · obtain ⟨p,hp⟩ := make b a ba hb ha
      exact ⟨p,Subtype.ext hp⟩
  have e := Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)
  calc
    _ = Nat.card ↥S := e
    _ = S.card := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    _ = 14 := opposite_count G ht hc reg v small

theorem exists_three_common (ht' : G.CliqueFree 3) (hc' : Gᶜ.CliqueFree 7)
    (regular : ∀ x, G.degree x=6) :
    ∃ v w : Fin 23, w ∈ Gᶜ.neighborFinset v ∧
      3 ≤ ((G.neighborFinset v) ∩ (G.neighborFinset w)).card := by
  classical
  by_contra! all
  have ct (v : Fin 23) := rooted_count G ht' hc' regular v (fun w hw => Nat.le_of_lt_succ (all v w hw))
  have four := incidence_divisible_by_four G
  simp_rw [ct] at four
  norm_num at four
end Census
end Deldor14.RamseyParity
end FourCycles

section SeventeenVertices
/-! The low-degree neighbourhood counting argument adapts @TheWaler's
proof for R(3,9), `RamseyNumbers.ramsey_number_three_nine.R1.H2.R1`, #2943.
The final 17-vertex extension is excluded by exact rational packing bounds.
For one 12-vertex base the argument separates two integer incidences at a fixed vertex.
We verify the extremal bound of Graver and Yackel (1968): a triangle-free
17-vertex graph without an independent set of six has at least 40 edges.
Choose a minimum-degree vertex. Its neighbours are independent. Deleting
it and its neighbours reduces the permitted independence number by one.
To reverse the deletion, choose for each neighbour an independent set of
contacts in the smaller graph. Sorting the contact masks only relabels the
neighbours. The search discards exactly enumerated forbidden independent sets,
vertices of excessive degree, and final graphs below the chosen minimum degree.
An explicit table of adjacent swaps relabels isomorphic intermediate graphs.
For the final search only the 12 graphs of order 12 and the single graph of
order 13 survive. All search and relabelling checks reduce in the kernel.
-/


open SimpleGraph
namespace Deldor14.RamseyDensity
open OMA.RamseyFinite


private def densityStatement := ∀ (G : SimpleGraph (Fin 17)) [DecidableRel G.Adj],
  G.CliqueFree 3 → Gᶜ.CliqueFree 6 → 40 ≤ G.edgeFinset.card

theorem density_of_packing (hnum : ∀ d ≤ 4, ∀ b ∈ levels norm2 5 (16 - d) 4, ∀ cs, Extension 6 d b cs → 40 ≤ edges_ (attach cs b)) : densityStatement := by
  classical
  intro G inst ht hi
  by_contra! hsmall
  let U : Finset (Fin 17) := Finset.univ
  have bounded : Small G U 6 := by
    intro I _ hI
    by_contra! hc
    exact (hi.mono hc) I ⟨hI, rfl⟩
  have low : U.Nonempty → ∃ x ∈ U, (U.filter (G.Adj x)).card ≤ 4 := by
    intro _
    by_contra! hn
    have h5 (x : Fin 17) : 5 ≤ G.degree x := by
      have hh := hn x (Finset.mem_univ _)
      simp only [U, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree] at hh
      omega
    have w := Finset.sum_le_sum (s := U) (f := fun _ => 5) (g := fun x => G.degree x) (fun x _ => h5 x)
    have tot := G.sum_degrees_eq_twice_card_edges
    simp [U] at w
    omega
  obtain ⟨vs, d, b, cs, hv, cover, hd, hb, hcs, _, enc⟩ := rootSplitting G ht norm2 (norm2_real G) 5 U (by simp [U]) 4 bounded low
  have r := hnum d hd b (by simpa [U] using hb) cs hcs
  rw [← enc] at r
  have dg : degrees (encode G vs) = vs.map (fun x => G.degree x) := by
    rw [degrees_encode]
    apply List.map_congr_left
    intro x _
    rw [sizeAt_finset G hv, cover]
    simp only [U, ← SimpleGraph.neighborFinset_eq_filter, SimpleGraph.card_neighborFinset_eq_degree]
  have w := List.sum_toFinset (fun x => G.degree x) hv
  rw [cover] at w
  have tot := G.sum_degrees_eq_twice_card_edges
  have hh : 80 ≤ (degrees (encode G vs)).sum := by rw [energy]; omega
  rw [dg, ← w] at hh
  exact (by change 80 ≤ ∑ i, G.degree i at hh; omega : False)

private abbrev WeightedRow := (Nat × Nat) × Nat

private def rowScore (W : List WeightedRow) (x : Nat) : Nat :=
  ((W.filter (fun w => x &&& w.1.1 == 0)).map Prod.snd).sum

private def rowCapacity (W : List WeightedRow) : Nat :=
  (W.map fun w => (5-w.1.2)*w.2).sum

private def penalty (f : Nat → Bool) (x : Nat) := (f x).toNat

private def dualCheck (b : List Nat) (d : Nat) (f : Nat → Bool)
    (cap edgeWeight extraWeight low : Nat) (W : List WeightedRow) : Bool :=
  W.all (fun w => decide (w.1 ∈ inds b)) &&
  (usable 6 d b).all (fun x => decide
    (low ≤ countBits b.length x * edgeWeight + penalty f x * extraWeight + rowScore W x)) &&
  decide ((39 - edges_ b - d) * edgeWeight + cap * extraWeight + rowCapacity W < d * low)

private theorem rowScore_cons (w : WeightedRow) (W : List WeightedRow) (cs : List Nat) :
    (cs.map (rowScore (w::W))).sum =
    (cs.filter (fun x => x &&& w.1.1 == 0)).length*w.2 + (cs.map (rowScore W)).sum := by
  induction cs with
  | nil => simp
  | cons x cs ih =>
    by_cases e : x &&& w.1.1 = 0
    · simp [rowScore,e,Nat.succ_mul] at ih ⊢
      omega
    · simp [rowScore,e] at ih ⊢
      omega

private theorem rowScore_le (b cs : List Nat) (W : List WeightedRow)
    (valid : ∀ w∈W,w.1∈inds b) (good : okContacts 6 (inds b) cs=true) :
    (cs.map (rowScore W)).sum ≤ rowCapacity W := by
  induction W with
  | nil =>
    have h : rowScore [] = fun _ => 0 := rfl
    simp [h,rowCapacity]
  | cons w W ih =>
    have sub := ih (fun t ht => valid t (.tail _ ht))
    have hm := of_decide_eq_true (List.all_eq_true.mp good w.1 (valid w (.head _)))
    have lecap : (cs.filter (fun x => x &&& w.1.1 == 0)).length ≤ 5-w.1.2 := by omega
    have lh := Nat.mul_le_mul_right w.2 lecap
    rw [rowScore_cons]
    change _ ≤ (5-w.1.2)*w.2 + rowCapacity W
    omega

private theorem rowScore_ge (b : List Nat) (f : Nat → Bool) (edgeWeight extraWeight low : Nat) (W : List WeightedRow)
    (cs : List Nat) (h : ∀ x∈cs, low ≤ countBits b.length x * edgeWeight + penalty f x * extraWeight + rowScore W x) :
    cs.length*low ≤ (cs.map (countBits b.length)).sum * edgeWeight +
      (cs.map (penalty f)).sum * extraWeight + (cs.map (rowScore W)).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hh := ih (fun x hx => h x (.tail _ hx))
    have hc := h c (.head _)
    simp only [List.length_cons,Nat.succ_mul,List.map_cons,List.sum_cons,Nat.add_mul]
    omega

private theorem viaDual (b cs : List Nat) (d : Nat) (ext : Extension 6 d b cs)
    (f : Nat → Bool) (cap edgeWeight extraWeight low : Nat) (W : List WeightedRow)
    (check : dualCheck b d f cap edgeWeight extraWeight low W = true) (bound : (cs.map (penalty f)).sum ≤ cap) :
    40 ≤ edges_ (attach cs b) := by
  by_contra! small
  obtain ⟨len,mem,good,_⟩ := ext
  obtain ⟨both,last⟩ := Bool.and_eq_true_iff.mp check
  obtain ⟨valid,opts⟩ := Bool.and_eq_true_iff.mp both
  have upper := rowScore_le b cs W (fun w hw => of_decide_eq_true (List.all_eq_true.mp valid w hw)) good
  have lower := rowScore_ge b f edgeWeight extraWeight low W cs
    (fun x hx => of_decide_eq_true (List.all_eq_true.mp opts x (mem x hx)))
  rw [edges_attached,len] at small
  have e : (cs.map (countBits b.length)).sum ≤ 39 - edges_ b - d := by omega
  have he := Nat.mul_le_mul_right edgeWeight e
  have hf := Nat.mul_le_mul_right extraWeight bound
  have hl := of_decide_eq_true last
  rw [len] at lower
  omega

private theorem complementaryPenalty (f : Nat → Bool) (cs : List Nat) :
    (cs.map (penalty f)).sum + (cs.map (penalty (fun x => !(f x)))).sum = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases eq : f c <;> simp [penalty,eq] at ih ⊢ <;> omega

private theorem zeroPenalty (cs : List Nat) :
    (cs.map (penalty (fun _ => false))).sum ≤ 0 := by
  induction cs with
  | nil => exact Nat.le_refl 0
  | cons c cs ih =>
    change 0 + (cs.map (penalty (fun _ => false))).sum ≤ 0
    rwa [Nat.zero_add]

private abbrev b3_0 : List Nat := [15,560,388,274,146,3,2,6,3,2,2,1,0]
private def b3_0w : List WeightedRow := [((2448,4),3),((1608,4),3),((3096,4),3),((4484,4),3),((204,4),3),((1570,4),3),((306,4),3),((4614,4),3),((30,4),3),((4673,4),3),((2241,4),3),((3105,4),3),((4385,4),3)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b3_0cert : dualCheck b3_0 3 (fun _ => false) 0 3 0 24 b3_0w = true := by decide +kernel
private theorem b3_0ok (cs : List Nat) (h : Extension 6 3 b3_0 cs) : 40 ≤ edges_ (attach cs b3_0) := by
  exact viaDual b3_0 cs 3 h (fun _ => false) 0 3 0 24 b3_0w b3_0cert (zeroPenalty cs)

private abbrev b4_0 : List Nat := [7,24,130,145,3,2,6,3,2,2,1,0]
private def b4_0w0 : List WeightedRow := [((1224,4),2),((1576,4),6),((2244,4),2),((2340,4),2),((108,4),2),((786,4),2),((1170,4),4),((1546,4),6),((2310,4),2),((142,4),2),((801,4),2),((1121,4),4),((1553,4),2),((2321,4),2)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_0cert0 : dualCheck b4_0 4 (fun x => x &&& 2048 == 0) 2 2 8 22 b4_0w0 = true := by decide +kernel
private def b4_0w1 : List WeightedRow := [((1224,4),62),((1576,4),59),((1128,4),2),((2244,4),42),((2340,4),49),((804,4),22),((2148,4),4),((204,4),2),((556,4),2),((108,4),61),((1554,4),2),((2322,4),6),((786,4),59),((2194,4),66),((1546,4),2),((1162,4),2),((2310,4),59),((526,4),59),((142,4),81),((2241,4),44),((2337,4),6),((801,4),64),((2145,4),49),((1121,4),17),((1553,4),59),((2321,4),59),((785,4),4),((2193,4),4),((1169,4),77)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_0cert1 : dualCheck b4_0 4 (fun x => !(x &&& 2048 == 0)) 1 62 51 503 b4_0w1 = true := by decide +kernel
private theorem b4_0ok (cs : List Nat) (h : Extension 6 4 b4_0 cs) : 40 ≤ edges_ (attach cs b4_0) := by
  by_cases yes : (cs.map (penalty (fun x => x &&& 2048 == 0))).sum ≤ 2
  · exact viaDual b4_0 cs 4 h (fun x => x &&& 2048 == 0) 2 2 8 22 b4_0w0 b4_0cert0 yes
  · apply viaDual b4_0 cs 4 h (fun x => !(x &&& 2048 == 0)) 1 62 51 503 b4_0w1 b4_0cert1
    have cp := complementaryPenalty (fun x => x &&& 2048 == 0) cs
    rw [h.1] at cp
    omega

private abbrev b4_1 : List Nat := [7,24,146,145,3,2,6,3,2,2,1,0]
private def b4_1w : List WeightedRow := [((2240,3),7),((272,2),22),((144,2),18),((200,3),20),((1224,4),40),((1576,4),39),((1128,4),11),((260,2),18),((2340,4),16),((804,4),27),((2148,4),38),((76,3),20),((556,4),6),((108,4),40),((1554,4),15),((786,4),30),((2194,4),55),((1170,4),16),((1546,4),18),((1162,4),38),((2310,4),55),((14,3),7),((526,4),42),((2241,4),42),((1217,4),6),((2337,4),10),((801,4),27),((2145,4),23),((1121,4),39),((1553,4),27),((2321,4),30),((785,4),18),((1169,4),27)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_1cert : dualCheck b4_1 4 (fun _ => false) 0 71 0 505 b4_1w = true := by decide +kernel
private theorem b4_1ok (cs : List Nat) (h : Extension 6 4 b4_1 cs) : 40 ≤ edges_ (attach cs b4_1) := by
  exact viaDual b4_1 cs 4 h (fun _ => false) 0 71 0 505 b4_1w b4_1cert (zeroPenalty cs)

private abbrev b4_2 : List Nat := [7,24,194,145,3,2,6,3,2,2,1,0]
private def b4_2w : List WeightedRow := [((1224,4),10),((1576,4),17),((2244,4),10),((2340,4),17),((204,4),4),((108,4),13),((786,4),13),((2194,4),7),((1170,4),7),((1546,4),17),((2310,4),17),((14,3),4),((142,4),10),((801,4),13),((2145,4),7),((1121,4),7),((1553,4),10),((2321,4),10),((785,4),4),((2193,4),7),((1169,4),7)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_2cert : dualCheck b4_2 4 (fun _ => false) 0 13 0 102 b4_2w = true := by decide +kernel
private theorem b4_2ok (cs : List Nat) (h : Extension 6 4 b4_2 cs) : 40 ≤ edges_ (attach cs b4_2) := by
  exact viaDual b4_2 cs 4 h (fun _ => false) 0 13 0 102 b4_2w b4_2cert (zeroPenalty cs)

private abbrev b4_3 : List Nat := [7,280,146,145,3,2,6,3,2,2,1,0]
private def b4_3w : List WeightedRow := [((1168,3),4),((1224,4),11),((1576,4),7),((804,4),7),((2148,4),11),((76,3),4),((108,4),11),((786,4),14),((146,3),4),((2194,4),14),((138,3),7),((2310,4),14),((14,3),4),((526,4),14),((2241,4),7),((2337,4),4),((801,4),4),((1121,4),18),((1553,4),11),((2321,4),7),((1169,4),11)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_3cert : dualCheck b4_3 4 (fun _ => false) 0 14 0 102 b4_3w = true := by decide +kernel
private theorem b4_3ok (cs : List Nat) (h : Extension 6 4 b4_3 cs) : 40 ≤ edges_ (attach cs b4_3) := by
  exact viaDual b4_3 cs 4 h (fun _ => false) 0 14 0 102 b4_3w b4_3cert (zeroPenalty cs)

private abbrev b4_4 : List Nat := [7,280,194,137,3,2,6,3,2,2,1,0]
private def b4_4w : List WeightedRow := [((1216,3),3),((1544,3),3),((808,4),3),((2244,4),3),((108,4),3),((786,4),3),((146,3),3),((2310,4),3),((14,3),3),((2337,4),3),((1121,4),3),((1553,4),3),((2193,4),3)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_4cert : dualCheck b4_4 4 (fun _ => false) 0 3 0 24 b4_4w = true := by decide +kernel
private theorem b4_4ok (cs : List Nat) (h : Extension 6 4 b4_4 cs) : 40 ≤ edges_ (attach cs b4_4) := by
  exact viaDual b4_4 cs 4 h (fun _ => false) 0 3 0 24 b4_4w b4_4cert (zeroPenalty cs)

private abbrev b4_5 : List Nat := [7,24,98,137,3,12,9,3,2,2,1,0]
private def b4_5w : List WeightedRow := [((144,2),2),((840,4),4),((2212,4),4),((1188,4),2),((1068,4),2),((108,4),4),((2322,4),2),((786,4),2),((1546,4),4),((778,4),2),((2182,4),2),((2369,4),2),((1185,4),2),((2145,4),2),((1553,4),2),((785,4),4)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_5cert : dualCheck b4_5 4 (fun _ => false) 0 4 0 26 b4_5w = true := by decide +kernel
private theorem b4_5ok (cs : List Nat) (h : Extension 6 4 b4_5 cs) : 40 ≤ edges_ (attach cs b4_5) := by
  exact viaDual b4_5 cs 4 h (fun _ => false) 0 4 0 26 b4_5w b4_5cert (zeroPenalty cs)

private abbrev b4_6 : List Nat := [7,132,268,137,3,12,9,3,2,2,1,0]
private def b4_6w : List WeightedRow := [((2192,3),2),((584,3),2),((840,4),2),((104,3),2),((788,4),3),((148,3),2),((1172,4),2),((1548,4),3),((2370,4),3),((2210,4),3),((1066,4),2),((106,4),2),((1158,4),3),((270,4),3),((833,4),2),((1185,4),3),((2145,4),3),((1553,4),3),((2321,4),3),((2193,4),2)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_6cert : dualCheck b4_6 4 (fun _ => false) 0 4 0 28 b4_6w = true := by decide +kernel
private theorem b4_6ok (cs : List Nat) (h : Extension 6 4 b4_6 cs) : 40 ≤ edges_ (attach cs b4_6) := by
  exact viaDual b4_6 cs 4 h (fun _ => false) 0 4 0 28 b4_6w b4_6cert (zeroPenalty cs)

private abbrev b4_7 : List Nat := [7,196,268,137,3,12,9,3,2,2,1,0]
private def b4_7w : List WeightedRow := [((2368,3),5),((840,4),5),((788,4),5),((1172,4),5),((1548,4),5),((2210,4),5),((1186,4),5),((106,4),5),((14,3),5),((2145,4),5),((785,4),5),((2193,4),5)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_7cert : dualCheck b4_7 4 (fun _ => false) 0 0 0 20 b4_7w = true := by decide +kernel
private theorem b4_7ok (cs : List Nat) (h : Extension 6 4 b4_7 cs) : 40 ≤ edges_ (attach cs b4_7) := by
  exact viaDual b4_7 cs 4 h (fun _ => false) 0 0 0 20 b4_7w b4_7cert (zeroPenalty cs)

private abbrev b4_8 : List Nat := [7,388,258,134,3,12,9,3,2,2,1,0]
private def b4_8w : List WeightedRow := [((792,4),3),((1176,4),3),((836,4),3),((1188,4),3),((1548,4),3),((2370,4),3),((2210,4),3),((102,4),3),((270,4),3),((142,4),3),((833,4),3),((1185,4),3),((2145,4),3),((1553,4),3),((2321,4),3),((2193,4),3)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_8cert : dualCheck b4_8 4 (fun _ => false) 0 3 0 24 b4_8w = true := by decide +kernel
private theorem b4_8ok (cs : List Nat) (h : Extension 6 4 b4_8 cs) : 40 ≤ edges_ (attach cs b4_8) := by
  exact viaDual b4_8 cs 4 h (fun _ => false) 0 3 0 24 b4_8w b4_8cert (zeroPenalty cs)

private abbrev b4_9 : List Nat := [7,388,268,137,3,12,9,3,2,2,1,0]
private def b4_9w : List WeightedRow := [((840,4),3),((1064,3),3),((788,4),3),((1172,4),3),((1548,4),3),((2370,4),3),((2210,4),3),((106,4),3),((134,3),3),((270,4),3),((2369,4),3),((1185,4),3),((2145,4),3),((1553,4),3),((2193,4),3)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_9cert : dualCheck b4_9 4 (fun _ => false) 0 3 0 24 b4_9w = true := by decide +kernel
private theorem b4_9ok (cs : List Nat) (h : Extension 6 4 b4_9 cs) : 40 ≤ edges_ (attach cs b4_9) := by
  exact viaDual b4_9 cs 4 h (fun _ => false) 0 3 0 24 b4_9w b4_9cert (zeroPenalty cs)

private abbrev b4_10 : List Nat := [15,296,196,140,73,1,6,3,2,2,1,0]
private def b4_10w : List WeightedRow := [((1232,4),5),((808,4),5),((1560,4),5),((2244,4),5),((778,4),5),((2310,4),5),((86,4),5),((30,4),5),((2241,4),5),((1569,4),5),((2337,4),5),((1185,4),5)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_10cert : dualCheck b4_10 4 (fun _ => false) 0 0 0 20 b4_10w = true := by decide +kernel
private theorem b4_10ok (cs : List Nat) (h : Extension 6 4 b4_10 cs) : 40 ≤ edges_ (attach cs b4_10) := by
  exact viaDual b4_10 cs 4 h (fun _ => false) 0 0 0 20 b4_10w b4_10cert (zeroPenalty cs)

private abbrev b4_11 : List Nat := [15,352,196,146,82,3,10,10,1,0,1,0]
private def b4_11w : List WeightedRow := [((1328,4),2),((1544,3),2),((1176,4),2),((2308,3),2),((404,4),2),((204,4),2),((2594,4),2),((50,3),2),((586,4),2),((2118,4),2),((30,4),2),((1409,4),2),((2625,4),2),((193,3),2),((1569,4),2),((2337,4),2)]
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem b4_11cert : dualCheck b4_11 4 (fun _ => false) 0 4 0 24 b4_11w = true := by decide +kernel
private theorem b4_11ok (cs : List Nat) (h : Extension 6 4 b4_11 cs) : 40 ≤ edges_ (attach cs b4_11) := by
  exact viaDual b4_11 cs 4 h (fun _ => false) 0 4 0 24 b4_11w b4_11cert (zeroPenalty cs)


private theorem density_done : densityStatement := by
  apply density_of_packing
  intro d hd b hb cs h
  interval_cases d
  · simp [levels_16] at hb
  · simp [levels_15] at hb
  · simp [levels_14] at hb
  · have ok := of_decide_eq_true (List.all_eq_true.mp levels_13 b hb)
    simp only [viable2, List.mem_cons, List.not_mem_nil, or_false] at ok
    subst ok
    exact b3_0ok cs h
  · have ok := of_decide_eq_true (List.all_eq_true.mp levels_12 b hb)
    simp only [viable3, List.mem_cons, List.not_mem_nil, or_false] at ok
    rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact b4_0ok cs h
    · exact b4_1ok cs h
    · exact b4_2ok cs h
    · exact b4_3ok cs h
    · exact b4_4ok cs h
    · exact b4_5ok cs h
    · exact b4_6ok cs h
    · exact b4_7ok cs h
    · exact b4_8ok cs h
    · exact b4_9ok cs h
    · exact b4_10ok cs h
    · exact b4_11ok cs h

def Density : Prop := ∀ (H : SimpleGraph (Fin 17)) [DecidableRel H.Adj],
  H.CliqueFree 3 → Hᶜ.CliqueFree 6 → 40 ≤ H.edgeFinset.card

theorem regular (density : Density) : ∀ (G : SimpleGraph (Fin 23)) [DecidableRel G.Adj], G.CliqueFree 3 →
    Gᶜ.CliqueFree 7 → (∀ x,G.degree x=5 ∨ G.degree x=6) → ∀ x,G.degree x=6 := by
  classical
  intro G inst ht hi degrees
  let U : Finset (Fin 23) := Finset.univ
  let L := U.filter fun i => G.degree i = 5
  let low (S : Finset (Fin 23)) := S.filter fun i => G.degree i = 5
  -- Each vertex of degree five contributes one unit below the maximum degree.
  have deficit (S : Finset (Fin 23)) :
      (∑ i ∈ S, G.degree i) + (low S).card = 6 * S.card := by
    have one (i : Fin 23) : G.degree i + (if G.degree i = 5 then 1 else 0) = 6 := by
      rcases degrees i with h | h <;> simp [h]
    have eq := Finset.sum_congr (s₁ := S) (s₂ := S) rfl (fun i _ => one i)
    simpa [Finset.sum_add_distrib, low, Nat.mul_comm] using eq
  let W (S T : Finset (Fin 23)) := ∑ i ∈ S, ∑ j ∈ T, (if G.Adj i j then 1 else 0 : ℕ)
  have sym (S T) : W S T = W T S := by
    unfold W
    rw [Finset.sum_comm]
    simp only [G.adj_comm]
  have split (S T) : W S T + W Sᶜ T = W U T := by
    exact Finset.sum_add_sum_compl S _
  have total (S) : W S U = ∑ i ∈ S, G.degree i := by
    unfold W U
    simp [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  -- Counting the edges among the 17 non-neighbours forces a strict majority.
  have majority (v : Fin 23) (hv : G.degree v = 5) :
      L.card < 2 * (low (G.neighborFinset v)).card := by
    let N := G.neighborFinset v
    let B := Gᶜ.neighborFinset v
    have bcard : B.card = 17 := by
      change Gᶜ.degree v = 17
      rw [G.degree_compl, Fintype.card_fin, hv]
    have lower : 80 ≤ W B B := by
      obtain ⟨f, hf⟩ := Function.Embedding.exists_of_card_le_finset
        (α := Fin 17) (s := B) (by simp [bcard])
      have im : (Finset.univ.map f) = B := by
        apply Finset.eq_of_subset_of_card_le
        · intro w hw
          obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
          exact hf ⟨i, rfl⟩
        · simp [bcard]
      let H := G.comap f
      let e : H ↪g G := SimpleGraph.Embedding.comap f G
      let ec := SimpleGraph.Embedding.complEquiv e
      have free : Hᶜ.CliqueFree 6 := by
        intro S hs
        have mapped : Gᶜ.IsNClique 6 (S.map f) := by
          refine ⟨?_, (Finset.card_map _).trans hs.card_eq⟩
          intro x hx y hy hxy
          obtain ⟨i, hi', rfl⟩ := Finset.mem_map.mp hx
          obtain ⟨j, hj', rfl⟩ := Finset.mem_map.mp hy
          exact ec.map_adj_iff.mpr (hs.isClique hi' hj' (fun h => hxy (congrArg f h)))
        apply hi _ (mapped.insert (a := v) ?_)
        intro w hw
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
        exact (Gᶜ.mem_neighborFinset _ _).mp (hf ⟨i, rfl⟩)
      have bound := density H (CliqueFree.comap e.isContained ht) free
      have sumdeg := H.sum_degrees_eq_twice_card_edges
      have count : W B B = ∑ i, H.degree i := by
        unfold W
        rw [← im]
        simp only [Finset.sum_map]
        change (∑ i : Fin 17, ∑ j : Fin 17, (if H.Adj i j then 1 else 0 : ℕ)) = _
        apply Finset.sum_congr rfl
        intro i _
        rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
        exact Finset.sum_boole (R := ℕ) (H.Adj i) Finset.univ
      omega
    have bsub : B ⊆ Nᶜ := by
      intro i h
      exact Finset.mem_compl.mpr fun hn => ((Gᶜ.mem_neighborFinset _ _).mp h).2
        ((G.mem_neighborFinset _ _).mp hn)
    have inc (S T V : Finset (Fin 23)) (h : S ⊆ T) : W S V ≤ W T V :=
      Finset.sum_le_sum_of_subset_of_nonneg h (by intros; omega)
    have hsub : W B B ≤ W Nᶜ Nᶜ :=
      (inc B Nᶜ B bsub).trans ((sym Nᶜ B) ▸ inc B Nᶜ Nᶜ bsub)
    have zero : W N N = 0 := by
      apply Finset.sum_eq_zero
      intro i hI
      apply Finset.sum_eq_zero
      intro j hJ
      have hh : ¬ G.Adj i j := by
        intro ha
        exact G.isIndepSet_neighborSet_of_triangleFree ht v
          ((G.mem_neighborFinset _ _).mp hI) ((G.mem_neighborFinset _ _).mp hJ) ha.ne ha
      simp [hh]
    have a := split N U
    have b := split N N
    have c := split N Nᶜ
    have s1 := sym Nᶜ U
    have s2 := sym N U
    have s3 := sym Nᶜ N
    have dd := deficit N
    have allD := deficit U
    have nc : N.card = 5 := hv
    have uc : U.card = 23 := by simp [U]
    change (∑ i ∈ U, G.degree i) + L.card = 6 * U.card at allD
    have t1 := total U
    have t2 := total N
    change L.card < 2 * (low N).card
    omega
  intro v
  rcases degrees v with h | h
  · exfalso
    let A := low (G.neighborFinset v)
    have ma : L.card < 2 * A.card := majority v h
    have pos : 0 < A.card := by omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp pos
    obtain ⟨hvn, hw7⟩ := Finset.mem_filter.mp hw
    have adj := (G.mem_neighborFinset _ _).mp hvn
    let D := low (G.neighborFinset w)
    have md : L.card < 2 * D.card := majority w hw7
    -- Adjacent vertices in a triangle-free graph have disjoint neighbourhoods.
    have dis : Disjoint A D := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      have vz := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz).1
      have wz := (G.mem_neighborFinset _ _).mp (Finset.mem_filter.mp hz').1
      exact G.isIndepSet_neighborSet_of_triangleFree ht v adj vz wz.ne wz
    have sub : A ∪ D ⊆ L := by
      intro z hz
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_union.mp hz with hz | hz <;> exact (Finset.mem_filter.mp hz).2
    have bound := Finset.card_le_card sub
    rw [Finset.card_union_of_disjoint dis] at bound
    omega
  · omega

end Deldor14.RamseyDensity
end SeventeenVertices

theorem OMA.solution : type_of% @RamseyNumbers.ramsey_number_three_seven := by
  apply OMA.R_RamseyNumbers_ramsey_number_three_seven_R1.main Deldor14.Ramsey.complete_eighteen
  intro G dec ht degrees _ hi
  have reg := Deldor14.RamseyDensity.regular Deldor14.RamseyDensity.density_done G ht hi degrees
  obtain ⟨v,w,hw,high⟩ := Deldor14.RamseyParity.exists_three_common G ht hi reg
  exact OMA.RamseyFinite.regular_absurd OMA.RamseyFinite.norm2 OMA.RamseyFinite.atlas
    OMA.RamseyFinite.classify16 OMA.RamseyFinite.noextend G ht hi reg v w hw high
    (OMA.RamseyFinite.norm2_real G) (OMA.RamseyFinite.regular_non_neighbors G ht reg v)
