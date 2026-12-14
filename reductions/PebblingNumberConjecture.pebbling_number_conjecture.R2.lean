import FormalConjectures.Wikipedia.PebblingNumberConjecture

-- Reduction PebblingNumberConjecture.pebbling_number_conjecture.R2 of PebblingNumberConjecture.pebbling_number_conjecture
-- Credit: @danwahl

/-!
# Trivial-Factor, Complete-Product, and Symmetry Reduction for Graham's Pebbling Conjecture

Eliminates trivial factors and all complete-graph products directly from
`PebblingNumberConjecture.pebbling_number_conjecture`:
1. **Graph isomorphism invariance and product commutativity** (`pebblingNumber_iso`,
   `pebblingNumber_boxProd_comm`): `PebblingNumber (G □ H) = PebblingNumber (H □ G)`.
2. **Trivial factors** (`pebbling_boxProd_card_one`): if `Fintype.card V = 1` (or `Fintype.card W = 1`),
   then `PebblingNumber (G □ H) = PebblingNumber G * PebblingNumber H`, forcing
   `2 ≤ Fintype.card V` and `2 ≤ Fintype.card W`.
3. **Complete × complete products** (`pebbling_complete_boxProd_complete`): for all complete graphs
   `K_m` and `K_n`, `PebblingNumber (K_m □ K_n) ≤ m * n = PebblingNumber K_m * PebblingNumber K_n`
   (Chung 1989), proved via a matching bound on vertices carrying at least 2 pebbles. Since every
   connected graph on 2 vertices is complete, this also forces at least one factor to have `≥ 3`
   vertices.

Using product commutativity to orient the factors, splits the remaining connected pairs into:
- `H1`: one factor is complete (`G = completeGraph V`, `H` non-complete, `2 ≤ |V|`, `3 ≤ |W|`);
- `H2`: neither factor is complete, with `3 ≤ |V| ≤ |W|`.
-/

namespace OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R2

open SimpleGraph PebblingNumberConjecture Finset
open scoped Classical

private lemma isPebblingMove_iso {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {A B : PebbleDistribution V₁} (h : IsPebblingMove G₁ A B) :
    IsPebblingMove G₂ (fun u => A (e.symm u)) (fun u => B (e.symm u)) := by
  obtain ⟨v, w, hv, hvw, rfl⟩ := h
  refine ⟨e v, e w, by simpa using hv, e.map_rel_iff.mpr hvw, ?_⟩
  funext u
  dsimp only
  have h1 : e.symm u = w ↔ u = e w := by
    constructor
    · intro h; rw [← h, e.apply_symm_apply]
    · intro h; rw [h, e.symm_apply_apply]
  have h2 : e.symm u = v ↔ u = e v := by
    constructor
    · intro h; rw [← h, e.apply_symm_apply]
    · intro h; rw [h, e.symm_apply_apply]
  by_cases huw : u = e w
  · rw [if_pos (h1.mpr huw), if_pos huw]
  · rw [if_neg (fun h => huw (h1.mp h)), if_neg huw]
    by_cases huv : u = e v
    · rw [if_pos (h2.mpr huv), if_pos huv]
    · rw [if_neg (fun h => huv (h2.mp h)), if_neg huv]

private lemma isReachable_iso {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {A B : PebbleDistribution V₁} (h : IsReachable G₁ A B) :
    IsReachable G₂ (fun u => A (e.symm u)) (fun u => B (e.symm u)) := by
  obtain ⟨p⟩ := h
  induction p with
  | refl => exact IsReachable.refl G₂ _
  | step _ hstep ih =>
    obtain ⟨q⟩ := ih
    exact ⟨PebblePath.step q (isPebblingMove_iso e hstep)⟩

private lemma pebblingNumber_iso {V₁ V₂ : Type} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : PebblingNumber G₁ = PebblingNumber G₂ := by
  unfold PebblingNumber
  congr 1
  ext n
  constructor
  · intro h1 D hD v₂
    have hD1 : NumberOfPebbles (fun x => D (e x)) = n := by
      unfold NumberOfPebbles at hD ⊢
      rw [← hD]
      exact Fintype.sum_equiv e.toEquiv (fun x => D (e x)) D (fun _ => rfl)
    obtain ⟨D', hreach, hv⟩ := h1 (fun x => D (e x)) hD1 (e.symm v₂)
    refine ⟨fun u => D' (e.symm u), ?_, hv⟩
    have hcomp : (fun u => D (e (e.symm u))) = D := by funext u; simp
    simpa [hcomp] using isReachable_iso e hreach
  · intro h2 D hD v₁
    have hD2 : NumberOfPebbles (fun x => D (e.symm x)) = n := by
      unfold NumberOfPebbles at hD ⊢
      rw [← hD]
      exact Fintype.sum_equiv e.symm.toEquiv (fun x => D (e.symm x)) D (fun _ => rfl)
    obtain ⟨D', hreach, hv⟩ := h2 (fun x => D (e.symm x)) hD2 (e v₁)
    refine ⟨fun u => D' (e u), ?_, hv⟩
    have hcomp : (fun u => D (e.symm (e u))) = D := by funext u; simp
    simpa [hcomp] using isReachable_iso e.symm hreach

private lemma pebblingNumber_boxProd_comm {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W) :
    PebblingNumber (G □ H) = PebblingNumber (H □ G) := by
  refine pebblingNumber_iso
    { toEquiv := Equiv.prodComm V W
      map_rel_iff' := by
        intro a b
        simp only [Equiv.prodComm_apply, SimpleGraph.boxProd_adj, Prod.fst_swap, Prod.snd_swap]
        tauto }

private lemma eq_completeGraph_of_forall_adj {V : Type} {G : SimpleGraph V}
    (h : ∀ u v : V, u ≠ v → G.Adj u v) : G = SimpleGraph.completeGraph V := by
  ext u v
  simp only [SimpleGraph.top_adj]
  exact ⟨G.ne_of_adj, h u v⟩

private lemma pebbling_boxProd_card_one {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (G : SimpleGraph V) (H : SimpleGraph W)
    (h1 : Fintype.card V = 1) :
    PebblingNumber (G □ H) ≤ PebblingNumber G * PebblingNumber H := by
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp h1
  have hG_top : G = SimpleGraph.completeGraph V :=
    eq_completeGraph_of_forall_adj fun u v huv => (huv ((hv₀ u).trans (hv₀ v).symm)).elim
  have hpiG : PebblingNumber G = 1 := by
    rw [hG_top, PebblingNumber_completeGraph, h1]
  have hiso : (G □ H) ≃g H :=
    { toFun := fun p => p.2
      invFun := fun w => (v₀, w)
      left_inv := fun p => Prod.ext (hv₀ p.1).symm rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro a b
        simp only [SimpleGraph.boxProd_adj]
        have ha : a.1 = v₀ := hv₀ a.1
        have hb : b.1 = v₀ := hv₀ b.1
        rw [ha, hb]
        simp }
  rw [pebblingNumber_iso hiso, hpiG, one_mul]

private lemma pebbling_complete_boxProd_complete {V W : Type} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] :
    PebblingNumber (SimpleGraph.completeGraph V □ SimpleGraph.completeGraph W) ≤
      PebblingNumber (SimpleGraph.completeGraph V) * PebblingNumber (SimpleGraph.completeGraph W) := by
  rw [PebblingNumber_completeGraph, PebblingNumber_completeGraph]
  let K : SimpleGraph (V × W) := SimpleGraph.completeGraph V □ SimpleGraph.completeGraph W
  refine Nat.sInf_le ?_
  intro D hD target
  rcases target with ⟨rV, rW⟩
  have hstep : ∀ (A : PebbleDistribution (V × W)) (x y : V × W),
      2 ≤ A x → K.Adj x y →
      IsReachable K A (fun u => if u = y then A u + 1 else if u = x then A u - 2 else A u) :=
    fun A x y hx hxy => ⟨PebblePath.step (PebblePath.refl A) (IsPebblingMove.refl K A hx hxy)⟩
  have htrans : ∀ {A B C : PebbleDistribution (V × W)},
      IsReachable K A B → IsReachable K B C → IsReachable K A C := by
    intro A B C ⟨p⟩ ⟨q⟩
    induction q with
    | refl => exact ⟨p⟩
    | step _ hs ih =>
      obtain ⟨r⟩ := ih
      exact ⟨PebblePath.step r hs⟩
  by_cases h0 : 1 ≤ D (rV, rW)
  · exact ⟨D, IsReachable.refl K D, h0⟩
  by_cases h1 : ∃ v : V, v ≠ rV ∧ 2 ≤ D (v, rW)
  · obtain ⟨v, hv, hDv⟩ := h1
    have hadj : K.Adj (v, rW) (rV, rW) := Or.inl ⟨hv, rfl⟩
    refine ⟨_, hstep D (v, rW) (rV, rW) hDv hadj, by simp⟩
  by_cases h2 : ∃ w : W, w ≠ rW ∧ 2 ≤ D (rV, w)
  · obtain ⟨w, hw, hDw⟩ := h2
    have hadj : K.Adj (rV, w) (rV, rW) := Or.inr ⟨hw, rfl⟩
    refine ⟨_, hstep D (rV, w) (rV, rW) hDw hadj, by simp⟩
  by_cases h4 : ∃ v : V, ∃ w : W, v ≠ rV ∧ w ≠ rW ∧ 4 ≤ D (v, w)
  · obtain ⟨v, w, hv, hw, hD4⟩ := h4
    have hadj1 : K.Adj (v, w) (v, rW) := Or.inr ⟨hw, rfl⟩
    have hadj2 : K.Adj (v, rW) (rV, rW) := Or.inl ⟨hv, rfl⟩
    let D1 : PebbleDistribution (V × W) :=
      fun u => if u = (v, rW) then D u + 1 else if u = (v, w) then D u - 2 else D u
    have hD1_vw : 2 ≤ D1 (v, w) := by
      have hne : (v, w) ≠ (v, rW) := fun h => hw (congrArg Prod.snd h)
      simp only [D1, hne, ↓reduceIte]; omega
    let D2 : PebbleDistribution (V × W) :=
      fun u => if u = (v, rW) then D1 u + 1 else if u = (v, w) then D1 u - 2 else D1 u
    have hD2_vrW : 2 ≤ D2 (v, rW) := by simp only [D2, D1, ↓reduceIte]; omega
    refine ⟨_, htrans (htrans (hstep D (v, w) (v, rW) (by omega) hadj1)
      (hstep D1 (v, w) (v, rW) hD1_vw hadj1))
      (hstep D2 (v, rW) (rV, rW) hD2_vrW hadj2), by simp⟩
  by_cases hrow : ∃ v : V, ∃ w₁ w₂ : W, v ≠ rV ∧ w₁ ≠ rW ∧ w₂ ≠ rW ∧ w₁ ≠ w₂ ∧
      2 ≤ D (v, w₁) ∧ 2 ≤ D (v, w₂)
  · obtain ⟨v, w₁, w₂, hv, hw1, hw2, hw12, hDw1, hDw2⟩ := hrow
    have hadj1 : K.Adj (v, w₁) (v, rW) := Or.inr ⟨hw1, rfl⟩
    have hadj2 : K.Adj (v, w₂) (v, rW) := Or.inr ⟨hw2, rfl⟩
    have hadj3 : K.Adj (v, rW) (rV, rW) := Or.inl ⟨hv, rfl⟩
    let D1 : PebbleDistribution (V × W) :=
      fun u => if u = (v, rW) then D u + 1 else if u = (v, w₁) then D u - 2 else D u
    have hD1_w2 : 2 ≤ D1 (v, w₂) := by
      have hne1 : (v, w₂) ≠ (v, rW) := fun h => hw2 (congrArg Prod.snd h)
      have hne2 : (v, w₂) ≠ (v, w₁) := fun h => hw12 (congrArg Prod.snd h).symm
      simp only [D1, hne1, hne2, ↓reduceIte]; exact hDw2
    let D2 : PebbleDistribution (V × W) :=
      fun u => if u = (v, rW) then D1 u + 1 else if u = (v, w₂) then D1 u - 2 else D1 u
    have hD2_vrW : 2 ≤ D2 (v, rW) := by simp only [D2, D1, ↓reduceIte]; omega
    refine ⟨_, htrans (htrans (hstep D (v, w₁) (v, rW) hDw1 hadj1)
      (hstep D1 (v, w₂) (v, rW) hD1_w2 hadj2))
      (hstep D2 (v, rW) (rV, rW) hD2_vrW hadj3), by simp⟩
  by_cases hcol : ∃ v₁ v₂ : V, ∃ w : W, v₁ ≠ rV ∧ v₂ ≠ rV ∧ v₁ ≠ v₂ ∧ w ≠ rW ∧
      2 ≤ D (v₁, w) ∧ 2 ≤ D (v₂, w)
  · obtain ⟨v₁, v₂, w, hv1, hv2, hv12, hw, hDv1, hDv2⟩ := hcol
    have hadj1 : K.Adj (v₁, w) (rV, w) := Or.inl ⟨hv1, rfl⟩
    have hadj2 : K.Adj (v₂, w) (rV, w) := Or.inl ⟨hv2, rfl⟩
    have hadj3 : K.Adj (rV, w) (rV, rW) := Or.inr ⟨hw, rfl⟩
    let D1 : PebbleDistribution (V × W) :=
      fun u => if u = (rV, w) then D u + 1 else if u = (v₁, w) then D u - 2 else D u
    have hD1_v2 : 2 ≤ D1 (v₂, w) := by
      have hne1 : (v₂, w) ≠ (rV, w) := fun h => hv2 (congrArg Prod.fst h)
      have hne2 : (v₂, w) ≠ (v₁, w) := fun h => hv12 (congrArg Prod.fst h).symm
      simp only [D1, hne1, hne2, ↓reduceIte]; exact hDv2
    let D2 : PebbleDistribution (V × W) :=
      fun u => if u = (rV, w) then D1 u + 1 else if u = (v₂, w) then D1 u - 2 else D1 u
    have hD2_rVw : 2 ≤ D2 (rV, w) := by simp only [D2, D1, ↓reduceIte]; omega
    refine ⟨_, htrans (htrans (hstep D (v₁, w) (rV, w) hDv1 hadj1)
      (hstep D1 (v₂, w) (rV, w) hD1_v2 hadj2))
      (hstep D2 (rV, w) (rV, rW) hD2_rVw hadj3), by simp⟩
  by_cases hrhit : ∃ v : V, ∃ w : W, v ≠ rV ∧ w ≠ rW ∧ 2 ≤ D (v, w) ∧ 1 ≤ D (v, rW)
  · obtain ⟨v, w, hv, hw, hDvw, hDvr⟩ := hrhit
    have hadj1 : K.Adj (v, w) (v, rW) := Or.inr ⟨hw, rfl⟩
    have hadj2 : K.Adj (v, rW) (rV, rW) := Or.inl ⟨hv, rfl⟩
    let D1 : PebbleDistribution (V × W) :=
      fun u => if u = (v, rW) then D u + 1 else if u = (v, w) then D u - 2 else D u
    have hD1_vrW : 2 ≤ D1 (v, rW) := by simp only [D1, ↓reduceIte]; omega
    refine ⟨_, htrans (hstep D (v, w) (v, rW) hDvw hadj1)
      (hstep D1 (v, rW) (rV, rW) hD1_vrW hadj2), by simp⟩
  by_cases hchit : ∃ v : V, ∃ w : W, v ≠ rV ∧ w ≠ rW ∧ 2 ≤ D (v, w) ∧ 1 ≤ D (rV, w)
  · obtain ⟨v, w, hv, hw, hDvw, hDrw⟩ := hchit
    have hadj1 : K.Adj (v, w) (rV, w) := Or.inl ⟨hv, rfl⟩
    have hadj2 : K.Adj (rV, w) (rV, rW) := Or.inr ⟨hw, rfl⟩
    let D1 : PebbleDistribution (V × W) :=
      fun u => if u = (rV, w) then D u + 1 else if u = (v, w) then D u - 2 else D u
    have hD1_rVw : 2 ≤ D1 (rV, w) := by simp only [D1, ↓reduceIte]; omega
    refine ⟨_, htrans (hstep D (v, w) (rV, w) hDvw hadj1)
      (hstep D1 (rV, w) (rV, rW) hD1_rVw hadj2), by simp⟩
  -- Matching counting contradiction: total pebbles ≤ |V| * |W| - 1
  exfalso
  let S : Finset (V × W) := Finset.univ.filter fun p => p.1 ≠ rV ∧ p.2 ≠ rW ∧ 2 ≤ D p
  let SR : Finset (V × W) := S.image fun p => (p.1, rW)
  let SC : Finset (V × W) := S.image fun p => (rV, p.2)
  let R0 : Finset (V × W) := {(rV, rW)}
  let Z : Finset (V × W) := SR ∪ SC ∪ R0
  let U : Finset (V × W) := Finset.univ \ (S ∪ Z)
  have hSR_card : SR.card = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hf : p1.1 = p2.1 := by simpa using heq
    by_contra hne
    have hs : p1.2 ≠ p2.2 := fun hs' => hne (Prod.ext hf hs')
    exact hrow ⟨p1.1, p1.2, p2.2, h1.1, h1.2.1, h2.2.1, hs, h1.2.2, by rw [hf]; exact h2.2.2⟩
  have hSC_card : SC.card = S.card := by
    refine Finset.card_image_of_injOn ?_
    intro p1 hp1 p2 hp2 heq
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    have hs : p1.2 = p2.2 := by simpa using heq
    by_contra hne
    have hf : p1.1 ≠ p2.1 := fun hf' => hne (Prod.ext hf' hs)
    exact hcol ⟨p1.1, p2.1, p1.2, h1.1, h2.1, hf, h1.2.1, h1.2.2, by rw [hs]; exact h2.2.2⟩
  have hdisj_SR_SC : Disjoint SR SC := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    obtain ⟨p1, hp1, rfl⟩ := Finset.mem_image.mp hq1
    obtain ⟨p2, _, hpeq⟩ := Finset.mem_image.mp hq2
    exact (Finset.mem_filter.mp hp1).2.1 (congrArg Prod.fst hpeq).symm
  have hdisj_SRSC_R0 : Disjoint (SR ∪ SC) R0 := by
    rw [Finset.disjoint_left]; intro q hq1 hq2
    have hqeq : q = (rV, rW) := Finset.mem_singleton.mp hq2
    rcases Finset.mem_union.mp hq1 with hqr | hqc
    · obtain ⟨p1, hp1, hpeq⟩ := Finset.mem_image.mp hqr
      exact (Finset.mem_filter.mp hp1).2.1 (congrArg Prod.fst (hpeq.trans hqeq))
    · obtain ⟨p2, hp2, hpeq⟩ := Finset.mem_image.mp hqc
      exact (Finset.mem_filter.mp hp2).2.2.1 (congrArg Prod.snd (hpeq.trans hqeq))
  have hdisj_S_Z : Disjoint S Z := by
    rw [Finset.disjoint_left]; intro q hqS hqZ
    have hq := (Finset.mem_filter.mp hqS).2
    rcases Finset.mem_union.mp hqZ with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · obtain ⟨p1, _, hpeq⟩ := Finset.mem_image.mp h1'
        exact hq.2.1 (congrArg Prod.snd hpeq).symm
      · obtain ⟨p2, _, hpeq⟩ := Finset.mem_image.mp h2'
        exact hq.1 (congrArg Prod.fst hpeq).symm
    · exact hq.1 (congrArg Prod.fst (Finset.mem_singleton.mp h3))
  have hZ_card : Z.card = 2 * S.card + 1 := by
    dsimp only [Z]
    rw [Finset.card_union_of_disjoint hdisj_SRSC_R0, Finset.card_union_of_disjoint hdisj_SR_SC,
      hSR_card, hSC_card, Finset.card_singleton]
    omega
  have hpart : S ∪ Z ∪ U = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have hdisj_SZ_U : Disjoint (S ∪ Z) U := Finset.disjoint_sdiff
  have hcard_tot : 3 * S.card + 1 + U.card = Fintype.card V * Fintype.card W := by
    have hc := congrArg Finset.card hpart
    rw [Finset.card_union_of_disjoint hdisj_SZ_U, Finset.card_union_of_disjoint hdisj_S_Z,
      hZ_card, Finset.card_univ, Fintype.card_prod] at hc
    omega
  have hD_S : ∀ p ∈ S, D p ≤ 3 := fun p hp => by
    have h := (Finset.mem_filter.mp hp).2
    rcases p with ⟨pv, pw⟩
    by_contra hgt
    exact h4 ⟨pv, pw, h.1, h.2.1, by omega⟩
  have hD_Z : ∀ p ∈ Z, D p = 0 := fun p hp => by
    rcases Finset.mem_union.mp hp with h12 | h3
    · rcases Finset.mem_union.mp h12 with h1' | h2'
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1'
        have hqf := (Finset.mem_filter.mp hq).2
        by_contra hne
        exact hrhit ⟨q.1, q.2, hqf.1, hqf.2.1, hqf.2.2, by omega⟩
      · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2'
        have hqf := (Finset.mem_filter.mp hq).2
        by_contra hne
        exact hchit ⟨q.1, q.2, hqf.1, hqf.2.1, hqf.2.2, by omega⟩
    · rw [Finset.mem_singleton.mp h3]; omega
  have hD_U : ∀ p ∈ U, D p ≤ 1 := fun p hp => by
    have hnot : p ∉ S ∪ Z := (Finset.mem_sdiff.mp hp).2
    have hnotS : p ∉ S := fun h => hnot (Finset.mem_union_left Z h)
    have hnotR0 : p ≠ (rV, rW) := fun h =>
      hnot (Finset.mem_union_right S (Finset.mem_union_right _ (Finset.mem_singleton.mpr h)))
    rcases p with ⟨pv, pw⟩
    by_contra hgt
    by_cases hp1 : pv = rV
    · have hp2 : pw ≠ rW := fun h => hnotR0 (Prod.ext hp1 h)
      exact h2 ⟨pw, hp2, by rw [← hp1]; omega⟩
    · by_cases hp2 : pw = rW
      · exact h1 ⟨pv, hp1, by rw [← hp2]; omega⟩
      · exact hnotS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp2, by omega⟩)
  have hsum : NumberOfPebbles D ≤ 3 * S.card + U.card := by
    change ∑ p ∈ (Finset.univ : Finset (V × W)), (D p : ℕ) ≤ 3 * S.card + U.card
    rw [← hpart, Finset.sum_union hdisj_SZ_U (f := fun p => (D p : ℕ)),
      Finset.sum_union hdisj_S_Z (f := fun p => (D p : ℕ))]
    have hs1 : ∑ p ∈ S, (D p : ℕ) ≤ 3 * S.card := by
      calc ∑ p ∈ S, (D p : ℕ) ≤ ∑ _p ∈ S, 3 := Finset.sum_le_sum hD_S
        _ = 3 * S.card := by simp [mul_comm]
    have hs2 : ∑ p ∈ Z, (D p : ℕ) = 0 := Finset.sum_eq_zero hD_Z
    have hs3 : ∑ p ∈ U, (D p : ℕ) ≤ U.card := by
      calc ∑ p ∈ U, (D p : ℕ) ≤ ∑ _p ∈ U, 1 := Finset.sum_le_sum hD_U
        _ = U.card := by simp
    omega
  omega

private lemma three_le_card_of_not_complete {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : G.Connected) (hnc : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) :
    3 ≤ Fintype.card V := by
  obtain ⟨u, v, huv, hna⟩ := hnc
  obtain ⟨p⟩ := hG u v
  cases p with
  | nil => exact (huv rfl).elim
  | @cons _ w _ huw p' =>
    have hwu : w ≠ u := (G.ne_of_adj huw).symm
    have hwv : w ≠ v := fun h => hna (h ▸ huw)
    have h3 : ({u, v, w} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, hwu.symm]),
        Finset.card_insert_of_notMem (by simp [hwv.symm]), Finset.card_singleton]
    have hle : ({u, v, w} : Finset V).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
    omega

/-- One factor is a complete graph (`|V| ≥ 2`) and the other is connected and non-complete (`|W| ≥ 3`). -/
def H1 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph W),
    H.Connected → 2 ≤ Fintype.card V → 3 ≤ Fintype.card W →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v) →
    PebblingNumber (SimpleGraph.completeGraph V □ H) ≤
      Fintype.card V * PebblingNumber H

/-- Neither factor is complete, with `3 ≤ |V| ≤ |W|`. -/
def H2 : Prop :=
  ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W),
    G.Connected → H.Connected →
    3 ≤ Fintype.card V → Fintype.card V ≤ Fintype.card W →
    (∃ u v : V, u ≠ v ∧ ¬ G.Adj u v) →
    (∃ u v : W, u ≠ v ∧ ¬ H.Adj u v) →
    PebblingNumber (G □ H) ≤ PebblingNumber G * PebblingNumber H

theorem main : H1 → H2 → type_of% @PebblingNumberConjecture.pebbling_number_conjecture := by
  intro h1 h2 V _ W _ _ _ G H hG hH
  have hVpos : 1 ≤ Fintype.card V := by
    have : Nonempty V := hG.nonempty; exact Fintype.card_pos
  have hWpos : 1 ≤ Fintype.card W := by
    have : Nonempty W := hH.nonempty; exact Fintype.card_pos
  by_cases hV1 : Fintype.card V = 1
  · exact pebbling_boxProd_card_one G H hV1
  by_cases hW1 : Fintype.card W = 1
  · rw [pebblingNumber_boxProd_comm, mul_comm]
    exact pebbling_boxProd_card_one H G hW1
  have hV2 : 2 ≤ Fintype.card V := by omega
  have hW2 : 2 ≤ Fintype.card W := by omega
  by_cases hGc : ∀ u v : V, u ≠ v → G.Adj u v
  · have hGtop : G = SimpleGraph.completeGraph V := eq_completeGraph_of_forall_adj hGc
    subst hGtop
    by_cases hHc : ∀ u v : W, u ≠ v → H.Adj u v
    · have hHtop : H = SimpleGraph.completeGraph W := eq_completeGraph_of_forall_adj hHc
      subst hHtop
      exact pebbling_complete_boxProd_complete
    · push Not at hHc
      have hW3 : 3 ≤ Fintype.card W := three_le_card_of_not_complete hH hHc
      rw [PebblingNumber_completeGraph]
      exact h1 H hH hV2 hW3 hHc
  · push Not at hGc
    have hV3 : 3 ≤ Fintype.card V := three_le_card_of_not_complete hG hGc
    by_cases hHc : ∀ u v : W, u ≠ v → H.Adj u v
    · have hHtop : H = SimpleGraph.completeGraph W := eq_completeGraph_of_forall_adj hHc
      subst hHtop
      rw [pebblingNumber_boxProd_comm, PebblingNumber_completeGraph, mul_comm]
      exact h1 G hG hW2 hV3 hGc
    · push Not at hHc
      have hW3 : 3 ≤ Fintype.card W := three_le_card_of_not_complete hH hHc
      by_cases hle : Fintype.card V ≤ Fintype.card W
      · exact h2 G H hG hH hV3 hle hGc hHc
      · rw [pebblingNumber_boxProd_comm, mul_comm]
        exact h2 H G hH hG hW3 (by omega) hHc hGc

end OMA.R_PebblingNumberConjecture_pebbling_number_conjecture_R2
