import OMAReductions.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
import Mathlib

namespace OMA_AlonTarsi_N12_Aux

open Finset SimpleGraph

/-! ### Part 1: Tait colorability, graph transport, and Hamiltonian cycle coloring -/

private def TaitColorable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : Prop :=
  ∃ c : Sym2 (Fin n) → Fin 3, ∀ v, Set.InjOn c ↑(G.incidenceFinset v)

private def NoC4 {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ a b c d : Fin n, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → ¬ G.Adj d a

private lemma tait_of_comap {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (e : Equiv.Perm (Fin n)) (h : TaitColorable (G.comap e)) : TaitColorable G := by
  obtain ⟨c', hc'⟩ := h
  refine ⟨fun s => c' (Sym2.map e.symm s), fun v a ha b hb heq => ?_⟩
  have hmem : ∀ s ∈ (G.incidenceFinset v : Set (Sym2 (Fin n))),
      Sym2.map e.symm s ∈ ((G.comap e).incidenceFinset (e.symm v) : Set (Sym2 (Fin n))) := by
    intro s hs
    simp only [Finset.mem_coe, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet] at hs ⊢
    induction s using Sym2.ind with
    | h x y =>
      rcases hs with ⟨hadj, hvxy⟩
      refine ⟨?_, ?_⟩
      · change G.Adj (e (e.symm x)) (e (e.symm y))
        simpa using hadj
      · simp only [Sym2.map_pair_eq, Sym2.mem_iff] at hvxy ⊢
        rcases hvxy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
  have hsym := hc' (e.symm v) (hmem a ha) (hmem b hb) heq
  induction a using Sym2.ind with
  | h x₁ y₁ =>
    induction b using Sym2.ind with
    | h x₂ y₂ =>
      simp only [Sym2.map_pair_eq, Sym2.eq_iff] at hsym ⊢
      rcases hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨e.symm.injective h1, e.symm.injective h2⟩
      · exact Or.inr ⟨e.symm.injective h1, e.symm.injective h2⟩

private lemma degree_comap {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (e : Equiv.Perm (Fin n)) (v : Fin n) :
    (G.comap e).degree v = G.degree (e v) := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ => e w) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hw
  · intro w₁ _ w₂ _ h
    exact e.injective h
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    rw [SimpleGraph.mem_neighborFinset]
    change G.Adj (e v) (e (e.symm w))
    simpa using hw

private lemma cliqueFree_comap {n : ℕ} {G : SimpleGraph (Fin n)} (htri : G.CliqueFree 3)
    (e : Equiv.Perm (Fin n)) : (G.comap e).CliqueFree 3 := by
  intro s hs
  obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  exact htri {e a, e b, e c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private lemma connected_comap {n : ℕ} {G : SimpleGraph (Fin n)} (hconn : G.Connected)
    (e : Equiv.Perm (Fin n)) : (G.comap e).Connected :=
  (SimpleGraph.Iso.comap e G).connected_iff.mpr hconn

private lemma noC4_comap {n : ℕ} {G : SimpleGraph (Fin n)} (hno4 : NoC4 G)
    (e : Equiv.Perm (Fin n)) : NoC4 (G.comap e) := by
  intro a b c d hac hbd hab hbc hcd hda
  exact hno4 (e a) (e b) (e c) (e d) (e.injective.ne hac) (e.injective.ne hbd) hab hbc hcd hda

private def stdCycleColor (e : Sym2 (Fin 12)) : Fin 3 :=
  Sym2.lift ⟨fun x y : Fin 12 =>
    if (x.val + 1) % 12 = y.val then ⟨x.val % 2, by omega⟩
    else if (y.val + 1) % 12 = x.val then ⟨y.val % 2, by omega⟩
    else 2,
    fun x y => by
      have hx := x.isLt
      have hy := y.isLt
      by_cases h1 : (x.val + 1) % 12 = y.val
      · have h2 : ¬ (y.val + 1) % 12 = x.val := by omega
        simp [h1, h2]
      · by_cases h2 : (y.val + 1) % 12 = x.val
        · simp [h1, h2]
        · simp [h1, h2]⟩ e

private lemma tait_of_std_hamCycle (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3)
    (hcyc : ∀ k : Fin 12, G.Adj k ⟨(k.val + 1) % 12, by omega⟩) :
    TaitColorable G := by
  refine ⟨stdCycleColor, fun v a ha b hb heq => ?_⟩
  simp only [Finset.mem_coe, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet] at ha hb
  obtain ⟨wa, hwa_adj, rfl⟩ : ∃ w : Fin 12, G.Adj v w ∧ a = s(v, w) := by
    induction a using Sym2.ind with
    | h x y =>
      rcases ha with ⟨hadj, hvxy⟩
      simp only [Sym2.mem_iff] at hvxy
      rcases hvxy with rfl | rfl
      · exact ⟨y, hadj, rfl⟩
      · exact ⟨x, SimpleGraph.Adj.symm hadj, Sym2.eq_swap⟩
  obtain ⟨wb, hwb_adj, rfl⟩ : ∃ w : Fin 12, G.Adj v w ∧ b = s(v, w) := by
    induction b using Sym2.ind with
    | h x y =>
      rcases hb with ⟨hadj, hvxy⟩
      simp only [Sym2.mem_iff] at hvxy
      rcases hvxy with rfl | rfl
      · exact ⟨y, hadj, rfl⟩
      · exact ⟨x, SimpleGraph.Adj.symm hadj, Sym2.eq_swap⟩
  let vN : Fin 12 := ⟨(v.val + 1) % 12, by omega⟩
  let vP : Fin 12 := ⟨(v.val + 11) % 12, by omega⟩
  have hv_lt := v.isLt
  have hN_adj : G.Adj v vN := hcyc v
  have hP_adj : G.Adj v vP := by
    have h1 := hcyc vP
    have h2 : (⟨(vP.val + 1) % 12, by omega⟩ : Fin 12) = v := Fin.ext (by dsimp [vP]; omega)
    rw [h2] at h1
    exact SimpleGraph.Adj.symm h1
  have hNP_ne : vN ≠ vP := by intro h; have := congrArg Fin.val h; dsimp [vN, vP] at this; omega
  have hcol_N : stdCycleColor s(v, vN) = ⟨v.val % 2, by omega⟩ := by
    dsimp only [stdCycleColor, vN]
    rw [Sym2.lift_mk]; dsimp only
    rw [if_pos rfl]
  have hcol_P : stdCycleColor s(v, vP) = ⟨(v.val + 11) % 2, by omega⟩ := by
    have h1 : ¬ (v.val + 1) % 12 = vP.val := by dsimp [vP]; omega
    have h2 : (vP.val + 1) % 12 = v.val := by dsimp [vP]; omega
    dsimp only [stdCycleColor]
    rw [Sym2.lift_mk]; dsimp only
    rw [if_neg h1, if_pos h2]
    exact Fin.ext (by dsimp [vP]; omega)
  have hcol_other : ∀ w : Fin 12, w ≠ vN → w ≠ vP → stdCycleColor s(v, w) = 2 := by
    intro w h1 h2
    have hw_lt := w.isLt
    have hne1 : ¬ (v.val + 1) % 12 = w.val := fun e => h1 (Fin.ext (by dsimp [vN]; omega))
    have hne2 : ¬ (w.val + 1) % 12 = v.val := fun e => h2 (Fin.ext (by dsimp [vP]; omega))
    dsimp only [stdCycleColor]
    rw [Sym2.lift_mk]; dsimp only
    rw [if_neg hne1, if_neg hne2]
  have hcol_NP_ne : stdCycleColor s(v, vN) ≠ stdCycleColor s(v, vP) := by
    rw [hcol_N, hcol_P]
    intro h
    have := congrArg Fin.val h
    dsimp at this
    omega
  have hcol_N_ne2 : stdCycleColor s(v, vN) ≠ 2 := by
    rw [hcol_N]; intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hcol_P_ne2 : stdCycleColor s(v, vP) ≠ 2 := by
    rw [hcol_P]; intro h; have := congrArg Fin.val h; dsimp at this; omega
  have huniq : ∀ w₁ w₂ : Fin 12, G.Adj v w₁ → G.Adj v w₂ →
      w₁ ≠ vN → w₁ ≠ vP → w₂ ≠ vN → w₂ ≠ vP → w₁ = w₂ := by
    intro w₁ w₂ h1 h2 h1N h1P h2N h2P
    by_contra hne
    have hsub : ({vN, vP, w₁, w₂} : Finset (Fin 12)) ⊆ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [SimpleGraph.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl | rfl
      · exact hN_adj
      · exact hP_adj
      · exact h1
      · exact h2
    have hcard := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg v] at hcard
    have h4 : ({vN, vP, w₁, w₂} : Finset (Fin 12)).card = 4 := by
      simp [hNP_ne, h1N.symm, h2N.symm, h1P.symm, h2P.symm, hne]
    omega
  by_cases haN : wa = vN
  · rw [haN] at heq ⊢
    by_cases hbN : wb = vN
    · rw [hbN]
    · by_cases hbP : wb = vP
      · rw [hbP] at heq; exact (hcol_NP_ne heq).elim
      · rw [hcol_other wb hbN hbP] at heq; exact (hcol_N_ne2 heq).elim
  · by_cases haP : wa = vP
    · rw [haP] at heq ⊢
      by_cases hbN : wb = vN
      · rw [hbN] at heq; exact (hcol_NP_ne heq.symm).elim
      · by_cases hbP : wb = vP
        · rw [hbP]
        · rw [hcol_other wb hbN hbP] at heq; exact (hcol_P_ne2 heq).elim
    · rw [hcol_other wa haN haP] at heq
      by_cases hbN : wb = vN
      · rw [hbN] at heq; exact (hcol_N_ne2 heq.symm).elim
      · by_cases hbP : wb = vP
        · rw [hbP] at heq; exact (hcol_P_ne2 heq.symm).elim
        · rw [huniq wa wb hwa_adj hwb_adj haN haP hbN hbP]

/-! ### Part 2: Pure Nat certificate verifier and soundness proof -/

private def hasPair (L : List (Nat × Nat)) (u v : Nat) : Bool :=
  L.any (fun p => (p.1 == u && p.2 == v) || (p.1 == v && p.2 == u))

private def degOf (E : List (Nat × Nat)) (u : Nat) : Nat :=
  ((List.range 12).filter (fun w => hasPair E u w)).length

private def shareNbr (E : List (Nat × Nat)) (u w : Nat) : Bool :=
  (List.range 12).any (fun z => hasPair E u z && hasPair E w z)

private def hasPath3 (E : List (Nat × Nat)) (u w : Nat) : Bool :=
  (List.range 12).any (fun a =>
    hasPair E u a && (List.range 12).any (fun b => b != u && hasPair E a b && hasPair E b w))

private def isCand (noC4 : Bool) (E NE : List (Nat × Nat)) (u w : Nat) : Bool :=
  w != u && !hasPair E u w && !hasPair NE u w && degOf E w < 3 &&
    !shareNbr E u w && (!noC4 || !hasPath3 E u w)

private inductive Cert where
  | Ham (cyc : List Nat)
  | DeadDeg (u : Nat)
  | DeadDisc (S : List Nat)
  | Fresh (u : Nat) (sub : Cert)
  | Force (u w : Nat) (sub : Cert)
  | Split (u w : Nat) (yes no : Cert)

private def getAt : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: xs, k + 1 => getAt xs k

private lemma getAt_mem : ∀ (L : List Nat) (k : Nat), k < L.length → getAt L k ∈ L
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => List.mem_cons.mpr (Or.inl rfl)
  | _ :: xs, k + 1, hk =>
    List.mem_cons.mpr (Or.inr (getAt_mem xs k (by simp only [List.length_cons] at hk; omega)))

private lemma exists_getAt_of_mem : ∀ {L : List Nat} {x : Nat}, x ∈ L →
    ∃ k < L.length, getAt L k = x
  | [], _, hx => by simp at hx
  | a :: xs, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨0, by simp, rfl⟩
    · obtain ⟨k, hk, hkx⟩ := exists_getAt_of_mem hmem
      exact ⟨k + 1, by simp only [List.length_cons]; omega, hkx⟩

private def checkCert (noC4 : Bool) (nf : Nat) (E NE : List (Nat × Nat)) : Cert → Bool
  | .Ham cyc =>
    (cyc.length == 12) &&
    (List.range 12).all (fun v => cyc.any (fun x => x == v)) &&
    (List.range 12).all (fun k => hasPair E (getAt cyc k) (getAt cyc ((k + 1) % 12)))
  | .DeadDeg u =>
    (u < nf) &&
    (degOf E u + ((List.range nf).filter (fun w => isCand noC4 E NE u w)).length + (12 - nf) < 3)
  | .DeadDisc S =>
    (0 < S.length) && (S.length < 12) &&
    S.all (fun u => u < 12) &&
    (List.range 12).all (fun u =>
      !(S.any (fun x => x == u)) ||
      (degOf E u == 3 && (List.range 12).all (fun w => !hasPair E u w || S.any (fun x => x == w))))
  | .Fresh u sub =>
    (nf < 12) && (u < nf) && (degOf E u < 3) &&
    (List.range nf).all (fun w => !isCand noC4 E NE u w) &&
    checkCert noC4 (nf + 1) ((u, nf) :: E) NE sub
  | .Force u w sub =>
    (u < nf) && (w < nf) &&
    (degOf E u + ((List.range nf).filter (fun z => isCand noC4 E ((u, w) :: NE) u z)).length +
      (12 - nf) < 3) &&
    checkCert noC4 nf ((u, w) :: E) NE sub
  | .Split u w yes no =>
    (u < nf) && (w < nf) &&
    checkCert noC4 nf ((u, w) :: E) NE yes &&
    checkCert noC4 nf E ((u, w) :: NE) no

private def Matches (G : SimpleGraph (Fin 12)) (noC4 : Bool) (nf : Nat)
    (E NE : List (Nat × Nat)) : Prop :=
  nf ≤ 12 ∧
  (noC4 = true → NoC4 G) ∧
  (∀ p ∈ E, ∃ (h1 : p.1 < min nf 12) (h2 : p.2 < min nf 12),
    G.Adj ⟨p.1, lt_of_lt_of_le h1 (Nat.min_le_right _ _)⟩
      ⟨p.2, lt_of_lt_of_le h2 (Nat.min_le_right _ _)⟩) ∧
  (∀ p ∈ NE, ∃ (h1 : p.1 < min nf 12) (h2 : p.2 < min nf 12),
    ¬ G.Adj ⟨p.1, lt_of_lt_of_le h1 (Nat.min_le_right _ _)⟩
      ⟨p.2, lt_of_lt_of_le h2 (Nat.min_le_right _ _)⟩)

private lemma hasPair_adj {G : SimpleGraph (Fin 12)} {noC4 : Bool} {nf : Nat}
    {E NE : List (Nat × Nat)} (hm : Matches G noC4 nf E NE)
    {u v : Fin 12} (h : hasPair E u.val v.val = true) : G.Adj u v := by
  simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hpE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · obtain ⟨hp1, hp2, hadj⟩ := hm.2.2.1 p hpE
    have hu : (⟨p.1, by omega⟩ : Fin 12) = u := Fin.ext h1
    have hv : (⟨p.2, by omega⟩ : Fin 12) = v := Fin.ext h2
    rwa [hu, hv] at hadj
  · obtain ⟨hp1, hp2, hadj⟩ := hm.2.2.1 p hpE
    have hu : (⟨p.2, by omega⟩ : Fin 12) = u := Fin.ext h2
    have hv : (⟨p.1, by omega⟩ : Fin 12) = v := Fin.ext h1
    rw [hv, hu] at hadj
    exact SimpleGraph.Adj.symm hadj

private lemma hasPair_not_adj {G : SimpleGraph (Fin 12)} {noC4 : Bool} {nf : Nat}
    {E NE : List (Nat × Nat)} (hm : Matches G noC4 nf E NE)
    {u v : Fin 12} (h : hasPair NE u.val v.val = true) : ¬ G.Adj u v := by
  simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, hpNE, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
  · obtain ⟨hp1, hp2, hnad⟩ := hm.2.2.2 p hpNE
    have hu : (⟨p.1, by omega⟩ : Fin 12) = u := Fin.ext h1
    have hv : (⟨p.2, by omega⟩ : Fin 12) = v := Fin.ext h2
    rwa [hu, hv] at hnad
  · obtain ⟨hp1, hp2, hnad⟩ := hm.2.2.2 p hpNE
    have hu : (⟨p.2, by omega⟩ : Fin 12) = u := Fin.ext h2
    have hv : (⟨p.1, by omega⟩ : Fin 12) = v := Fin.ext h1
    rw [hv, hu] at hnad
    exact fun hadj => hnad (SimpleGraph.Adj.symm hadj)

private lemma card_fin_filter_eq_range_filter (k : Nat) (hk : k ≤ 12) (p : Nat → Bool) :
    ((Finset.univ : Finset (Fin 12)).filter (fun w => w.val < k ∧ p w.val = true)).card =
      ((List.range k).filter p).length := by
  have hnd : ((List.range k).filter p).Nodup := (List.nodup_range).filter p
  have heq : ((Finset.univ : Finset (Fin 12)).filter (fun w => w.val < k ∧ p w.val = true)).image
      Fin.val = ((List.range k).filter p).toFinset := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      List.mem_toFinset, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact hw
    · rintro ⟨hxk, hpx⟩; exact ⟨⟨x, by omega⟩, ⟨hxk, hpx⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, List.toFinset_card_of_nodup hnd]

private lemma card_knownNbrs_eq_degOf (E : List (Nat × Nat)) (u : Nat) :
    ((Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E u w.val = true)).card =
      degOf E u := by
  have h := card_fin_filter_eq_range_filter 12 le_rfl (fun w => hasPair E u w)
  have hsimp : (Finset.univ : Finset (Fin 12)).filter (fun w => w.val < 12 ∧ hasPair E u w.val = true) =
      (Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E u w.val = true) := by
    ext w; simp [w.isLt]
  rw [hsimp] at h
  exact h

private lemma card_freshVerts (nf : Nat) (hnf : nf ≤ 12) :
    ((Finset.univ : Finset (Fin 12)).filter (fun w => nf ≤ w.val)).card = 12 - nf := by
  have heq : ((Finset.univ : Finset (Fin 12)).filter (fun w => nf ≤ w.val)).image Fin.val =
      Finset.Ico nf 12 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨hw, w.isLt⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

private lemma adj_of_not_known_isCand {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    (hm : Matches G noC4 nf E NE) {u v : Fin 12}
    (hadj : G.Adj u v) (hvnf : v.val < nf) (hnotE : hasPair E u.val v.val = false) :
    isCand noC4 E NE u.val v.val = true := by
  have hne : v.val ≠ u.val := fun e => G.ne_of_adj hadj (Fin.ext e.symm)
  have hnotNE : hasPair NE u.val v.val = false := by
    cases h : hasPair NE u.val v.val
    · rfl
    · exact (hasPair_not_adj hm h hadj).elim
  have hdeg_v : degOf E v.val < 3 := by
    by_contra hge
    have hsub : insert u ((Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E v.val w.val = true)) ⊆
        G.neighborFinset v := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [SimpleGraph.mem_neighborFinset]
      rcases hw with rfl | hE
      · exact SimpleGraph.Adj.symm hadj
      · exact hasPair_adj hm hE
    have hnot_mem : u ∉ (Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E v.val w.val = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro hEv
      have hEu : hasPair E u.val v.val = true := by
        simp only [hasPair, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hEv ⊢
        rcases hEv with ⟨p, hp, h1 | h2⟩
        · exact ⟨p, hp, Or.inr h1⟩
        · exact ⟨p, hp, Or.inl h2⟩
      rw [hnotE] at hEu
      exact Bool.noConfusion hEu
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot_mem, card_knownNbrs_eq_degOf,
      SimpleGraph.card_neighborFinset_eq_degree, hdeg v] at hc
    omega
  have hnotShare : shareNbr E u.val v.val = false := by
    cases h : shareNbr E u.val v.val
    · rfl
    · exfalso
      simp only [shareNbr, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
      obtain ⟨z, hz12, huz, hvz⟩ := h
      exact htri {u, v, ⟨z, hz12⟩} (SimpleGraph.is3Clique_triple_iff.mpr
        ⟨hadj, hasPair_adj hm huz, hasPair_adj hm hvz⟩)
  have hnotP3 : (!noC4 || !hasPath3 E u.val v.val) = true := by
    cases hnc : noC4
    · rfl
    · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true']
      cases hp : hasPath3 E u.val v.val
      · rfl
      · exfalso
        simp only [hasPath3, List.any_eq_true, List.mem_range, Bool.and_eq_true, bne_iff_ne,
          ne_eq] at hp
        obtain ⟨a, ha12, hua, b, hb12, ⟨hbu, hab⟩, hbv⟩ := hp
        have ha_adj : G.Adj u ⟨a, ha12⟩ := hasPair_adj hm hua
        have hb_adj : G.Adj ⟨a, ha12⟩ ⟨b, hb12⟩ := hasPair_adj hm hab
        have hv_adj : G.Adj ⟨b, hb12⟩ v := hasPair_adj hm hbv
        have hub_ne : u ≠ ⟨b, hb12⟩ := fun e => hbu (congrArg Fin.val e).symm
        have hav_ne : (⟨a, ha12⟩ : Fin 12) ≠ v := by
          intro e
          have hav : a = v.val := congrArg Fin.val e
          rw [hav, hnotE] at hua
          exact Bool.noConfusion hua
        exact hm.2.1 hnc u ⟨a, ha12⟩ ⟨b, hb12⟩ v hub_ne hav_ne ha_adj hb_adj hv_adj (SimpleGraph.Adj.symm hadj)
  simp only [isCand, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true', decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨hne, hnotE⟩, hnotNE⟩, hdeg_v⟩, hnotShare⟩, hnotP3⟩

private lemma neighbor_cover_card_le {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    (hm : Matches G noC4 nf E NE) (u : Fin 12) :
    3 ≤ degOf E u.val + ((List.range nf).filter (fun w => isCand noC4 E NE u.val w)).length +
      (12 - nf) := by
  let S1 : Finset (Fin 12) := Finset.univ.filter (fun w => hasPair E u.val w.val = true)
  let S2 : Finset (Fin 12) := Finset.univ.filter (fun w => w.val < nf ∧ isCand noC4 E NE u.val w.val = true)
  let S3 : Finset (Fin 12) := Finset.univ.filter (fun w => nf ≤ w.val)
  have hsub : G.neighborFinset u ⊆ (S1 ∪ S2) ∪ S3 := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S1, S2, S3]
    by_cases hvnf : v.val < nf
    · by_cases hE : hasPair E u.val v.val = true
      · exact Or.inl (Or.inl hE)
      · have hEf : hasPair E u.val v.val = false := Bool.eq_false_iff.mpr hE
        exact Or.inl (Or.inr ⟨hvnf, adj_of_not_known_isCand hdeg htri hm hv hvnf hEf⟩)
    · exact Or.inr (by omega)
  have hc := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u] at hc
  have hu1 := Finset.card_union_le (S1 ∪ S2) S3
  have hu2 := Finset.card_union_le S1 S2
  have hc1 : S1.card = degOf E u.val := card_knownNbrs_eq_degOf E u.val
  have hc2 : S2.card = ((List.range nf).filter (fun w => isCand noC4 E NE u.val w)).length :=
    card_fin_filter_eq_range_filter nf hm.1 (fun w => isCand noC4 E NE u.val w)
  have hc3 : S3.card = 12 - nf := card_freshVerts nf hm.1
  omega

private lemma exists_fresh_neighbor {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3)
    {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    (hm : Matches G noC4 nf E NE) (u : Fin 12)
    (hdlt : degOf E u.val < 3)
    (hnoCand : ∀ w < nf, isCand noC4 E NE u.val w = false) :
    ∃ v : Fin 12, nf ≤ v.val ∧ G.Adj u v := by
  by_contra hall
  push_neg at hall
  have hsub : G.neighborFinset u ⊆ Finset.univ.filter (fun w : Fin 12 => hasPair E u.val w.val = true) := by
    intro v hv
    rw [SimpleGraph.mem_neighborFinset] at hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hnotE
    have hEf : hasPair E u.val v.val = false := Bool.eq_false_iff.mpr hnotE
    have hvnf : v.val < nf := by
      by_contra hge
      exact hall v (by omega) hv
    have hc := adj_of_not_known_isCand hdeg htri hm hv hvnf hEf
    rw [hnoCand v.val hvnf] at hc
    exact Bool.noConfusion hc
  have hc := Finset.card_le_card hsub
  rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg u, card_knownNbrs_eq_degOf] at hc
  omega

private lemma deadDisc_sound {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 3)
    {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    (hm : Matches G noC4 nf E NE) (S : List Nat)
    (hpos : 0 < S.length) (hlt : S.length < 12)
    (hbound : ∀ u ∈ S, u < 12)
    (hclosed : ∀ u < 12, u ∈ S → degOf E u = 3 ∧ ∀ w < 12, hasPair E u w = true → w ∈ S) :
    False := by
  let Sfin : Finset (Fin 12) := Finset.univ.filter (fun x => x.val ∈ S)
  have hSne : Sfin.Nonempty := by
    cases S with
    | nil => simp at hpos
    | cons a rest =>
      have ha : a < 12 := hbound a (List.mem_cons.mpr (Or.inl rfl))
      exact ⟨⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.mem_cons.mpr (Or.inl rfl)⟩⟩
  have hSlt : Sfin.card < 12 := by
    have hsub : Sfin.image Fin.val ⊆ S.toFinset := by
      intro x hx
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp hv).2
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Fin.val_injective] at h1
    have h2 := List.toFinset_card_le S
    omega
  have hnotUniv : ∃ y : Fin 12, y ∉ Sfin := by
    by_contra hall
    push_neg at hall
    have hu : Sfin = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [hu, Finset.card_univ, Fintype.card_fin] at hSlt
    omega
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨y, hy⟩ := hnotUniv
  have hadj_closed : ∀ a b : Fin 12, a ∈ Sfin → G.Adj a b → b ∈ Sfin := by
    intro a b ha hab
    have haS : a.val ∈ S := (Finset.mem_filter.mp ha).2
    obtain ⟨hdega, hcl⟩ := hclosed a.val a.isLt haS
    have hsub : (Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E a.val w.val = true) ⊆
        G.neighborFinset a := by
      intro w hw
      rw [SimpleGraph.mem_neighborFinset]
      exact hasPair_adj hm (Finset.mem_filter.mp hw).2
    have heq : (Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E a.val w.val = true) =
        G.neighborFinset a := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [card_knownNbrs_eq_degOf, SimpleGraph.card_neighborFinset_eq_degree, hdeg a, hdega]
    have hb_mem : b ∈ (Finset.univ : Finset (Fin 12)).filter (fun w => hasPair E a.val w.val = true) := by
      rw [heq, SimpleGraph.mem_neighborFinset]
      exact hab
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcl b.val b.isLt (Finset.mem_filter.mp hb_mem).2⟩
  have hwalk : ∀ {a b : Fin 12}, G.Walk a b → a ∈ Sfin → b ∈ Sfin := by
    intro a b p
    induction p with
    | nil => exact id
    | cons hadj _ ih => intro ha; exact ih (hadj_closed _ _ ha hadj)
  obtain ⟨p⟩ := hconn x y
  exact hy (hwalk p hx)

private lemma checkCert_sound (noC4 : Bool) (c : Cert) :
    ∀ (nf : Nat) (E NE : List (Nat × Nat)) (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj],
      G.Connected → (∀ v, G.degree v = 3) → G.CliqueFree 3 →
      Matches G noC4 nf E NE →
      checkCert noC4 nf E NE c = true →
      TaitColorable G := by
  induction c with
  | Ham cyc =>
    intro nf E NE G _ _ hdeg _ hm hcheck
    simp only [checkCert, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
      List.any_eq_true] at hcheck
    obtain ⟨⟨hlen, hsurj⟩, hedg⟩ := hcheck
    have hlt_cyc : ∀ k : Fin 12, getAt cyc k.val < 12 := by
      intro k
      have hk : k.val < cyc.length := by omega
      have hmem : getAt cyc k.val ∈ cyc := getAt_mem cyc k.val hk
      have hsub : Finset.range 12 ⊆ cyc.toFinset := by
        intro v hv
        rw [Finset.mem_range] at hv
        obtain ⟨x, hx, hxv⟩ := hsurj v hv
        rw [List.mem_toFinset, ← hxv]
        exact hx
      have hcard_eq : cyc.toFinset = Finset.range 12 := by
        symm
        apply Finset.eq_of_subset_of_card_le hsub
        have := List.toFinset_card_le cyc
        rw [Finset.card_range]
        omega
      have hv_mem : getAt cyc k.val ∈ Finset.range 12 := by
        rw [← hcard_eq, List.mem_toFinset]
        exact hmem
      exact Finset.mem_range.mp hv_mem
    let f : Fin 12 → Fin 12 := fun k => ⟨getAt cyc k.val, hlt_cyc k⟩
    have hf_surj : Function.Surjective f := by
      intro v
      obtain ⟨x, hx, hxv⟩ := hsurj v.val v.isLt
      obtain ⟨k, hk, hkx⟩ := exists_getAt_of_mem hx
      refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
      change getAt cyc k = v.val
      rw [hkx, hxv]
    let e : Equiv.Perm (Fin 12) := Equiv.ofBijective f (Finite.surjective_iff_bijective.mp hf_surj)
    apply tait_of_comap e
    apply tait_of_std_hamCycle (G.comap e) (fun v => by rw [degree_comap, hdeg])
    intro k
    change G.Adj (f k) (f ⟨(k.val + 1) % 12, by omega⟩)
    exact hasPair_adj hm (hedg k.val k.isLt)
  | DeadDeg u =>
    intro nf E NE G _ _ hdeg htri hm hcheck
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    have hnf12 := hm.1
    have hu12 : u < 12 := by omega
    have h3 := neighbor_cover_card_le hdeg htri hm ⟨u, hu12⟩
    have huv : (⟨u, hu12⟩ : Fin 12).val = u := rfl
    rw [huv] at h3
    omega
  | DeadDisc S =>
    intro nf E NE G _ hconn hdeg _ hm hcheck
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, beq_iff_eq] at hcheck
    obtain ⟨⟨⟨hpos, hlt⟩, hbound⟩, hcl⟩ := hcheck
    exfalso
    apply deadDisc_sound hconn hdeg hm S hpos hlt hbound
    intro u hu12 huS
    have h1 := hcl u hu12
    have hnot : ¬ (S.any (fun x => x == u) = false) := by
      intro hf
      have ht : S.any (fun x => x == u) = true := List.any_eq_true.mpr ⟨u, huS, beq_self_eq_true u⟩
      rw [hf] at ht
      exact Bool.noConfusion ht
    rcases h1 with hf | ⟨hdegu, hnbr⟩
    · exact (hnot hf).elim
    · refine ⟨hdegu, fun w hw12 hEw => ?_⟩
      rcases hnbr w hw12 with hne | ⟨x, hxS, hxw⟩
      · rw [hEw] at hne; exact Bool.noConfusion hne
      · rwa [← hxw]
  | Fresh u sub ih =>
    intro nf E NE G _ hconn hdeg htri hm hcheck
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
      Bool.not_eq_true'] at hcheck
    obtain ⟨⟨⟨⟨hnf12, hunf⟩, hdlt⟩, hnoCand⟩, hsub⟩ := hcheck
    obtain ⟨v, hvnf, hadj⟩ := exists_fresh_neighbor hdeg htri hm ⟨u, by omega⟩ hdlt hnoCand
    let nfFin : Fin 12 := ⟨nf, hnf12⟩
    let sw : Equiv.Perm (Fin 12) := Equiv.swap v nfFin
    have hsw_lt : ∀ x : Fin 12, x.val < nf → sw x = x := by
      intro x hx
      apply Equiv.swap_apply_of_ne_of_ne
      · intro e; rw [e] at hx; omega
      · intro e; have := congrArg Fin.val e; dsimp [nfFin] at this; omega
    apply tait_of_comap sw
    refine ih (nf + 1) ((u, nf) :: E) NE (G.comap sw)
      (connected_comap hconn sw) (fun x => by rw [degree_comap, hdeg])
      (cliqueFree_comap htri sw) ?_ hsub
    refine ⟨by omega, fun h => noC4_comap (hm.2.1 h) sw, ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpE
      · refine ⟨by omega, by omega, ?_⟩
        change G.Adj (sw ⟨u, by omega⟩) (sw nfFin)
        rw [hsw_lt ⟨u, by omega⟩ hunf, Equiv.swap_apply_right]
        exact hadj
      · obtain ⟨hp1, hp2, hpa⟩ := hm.2.2.1 p hpE
        refine ⟨by omega, by omega, ?_⟩
        change G.Adj (sw ⟨p.1, by omega⟩) (sw ⟨p.2, by omega⟩)
        rw [hsw_lt ⟨p.1, by omega⟩ (by show p.1 < nf; omega), hsw_lt ⟨p.2, by omega⟩ (by show p.2 < nf; omega)]
        exact hpa
    · intro p hpNE
      obtain ⟨hp1, hp2, hpa⟩ := hm.2.2.2 p hpNE
      refine ⟨by omega, by omega, ?_⟩
      change ¬ G.Adj (sw ⟨p.1, by omega⟩) (sw ⟨p.2, by omega⟩)
      rw [hsw_lt ⟨p.1, by omega⟩ (by show p.1 < nf; omega), hsw_lt ⟨p.2, by omega⟩ (by show p.2 < nf; omega)]
      exact hpa
  | Force u w sub ih =>
    intro nf E NE G _ hconn hdeg htri hm hcheck
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hunf, hwnf⟩, hdead⟩, hsub⟩ := hcheck
    have hnf12 := hm.1
    have hu12 : u < 12 := by omega
    have hw12 : w < 12 := by omega
    by_cases hadj : G.Adj ⟨u, hu12⟩ ⟨w, hw12⟩
    · refine ih nf ((u, w) :: E) NE G hconn hdeg htri ?_ hsub
      refine ⟨hm.1, hm.2.1, ?_, hm.2.2.2⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpE
      · exact ⟨by omega, by omega, hadj⟩
      · exact hm.2.2.1 p hpE
    · exfalso
      have hmNE : Matches G noC4 nf E ((u, w) :: NE) := by
        refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hpNE
        · exact ⟨by omega, by omega, hadj⟩
        · exact hm.2.2.2 p hpNE
      have h3 := neighbor_cover_card_le hdeg htri hmNE ⟨u, hu12⟩
      have huv : (⟨u, hu12⟩ : Fin 12).val = u := rfl
      rw [huv] at h3
      omega
  | Split u w yes no ihy ihn =>
    intro nf E NE G _ hconn hdeg htri hm hcheck
    simp only [checkCert, Bool.and_eq_true, decide_eq_true_eq] at hcheck
    obtain ⟨⟨⟨hunf, hwnf⟩, hyes⟩, hno⟩ := hcheck
    have hnf12 := hm.1
    have hu12 : u < 12 := by omega
    have hw12 : w < 12 := by omega
    by_cases hadj : G.Adj ⟨u, hu12⟩ ⟨w, hw12⟩
    · refine ihy nf ((u, w) :: E) NE G hconn hdeg htri ?_ hyes
      refine ⟨hm.1, hm.2.1, ?_, hm.2.2.2⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpE
      · exact ⟨by omega, by omega, hadj⟩
      · exact hm.2.2.1 p hpE
    · refine ihn nf E ((u, w) :: NE) G hconn hdeg htri ?_ hno
      refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hpNE
      · exact ⟨by omega, by omega, hadj⟩
      · exact hm.2.2.2 p hpNE

private lemma perm_four_distinct {a b c d : Fin 12}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ e : Equiv.Perm (Fin 12), e 0 = a ∧ e 1 = b ∧ e 2 = c ∧ e 3 = d := by
  let e0 : Equiv.Perm (Fin 12) := Equiv.swap 0 a
  let b1 := e0.symm b
  let c1 := e0.symm c
  let d1 := e0.symm d
  have hb1 : b1 ≠ 0 := fun h => hab (by have := congrArg e0 h; simpa [b1, e0] using this.symm)
  have hc1 : c1 ≠ 0 := fun h => hac (by have := congrArg e0 h; simpa [c1, e0] using this.symm)
  have hd1 : d1 ≠ 0 := fun h => had (by have := congrArg e0 h; simpa [d1, e0] using this.symm)
  let e1 : Equiv.Perm (Fin 12) := Equiv.swap 1 b1
  let c2 := e1.symm c1
  let d2 := e1.symm d1
  have hc2_0 : c2 ≠ 0 := by
    intro h; have := congrArg e1 h
    have h0 : e1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hb1.symm
    rw [Equiv.apply_symm_apply, h0] at this; exact hc1 this
  have hd2_0 : d2 ≠ 0 := by
    intro h; have := congrArg e1 h
    have h0 : e1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hb1.symm
    rw [Equiv.apply_symm_apply, h0] at this; exact hd1 this
  have hc2_1 : c2 ≠ 1 := by
    intro h; have := congrArg e1 h
    rw [Equiv.apply_symm_apply] at this
    have : c1 = b1 := by simpa [e1] using this
    exact hbc (e0.symm.injective this.symm)
  have hd2_1 : d2 ≠ 1 := by
    intro h; have := congrArg e1 h
    rw [Equiv.apply_symm_apply] at this
    have : d1 = b1 := by simpa [e1] using this
    exact hbd (e0.symm.injective this.symm)
  let e2 : Equiv.Perm (Fin 12) := Equiv.swap 2 c2
  let d3 := e2.symm d2
  have hd3_0 : d3 ≠ 0 := by
    intro h; have := congrArg e2 h
    have h0 : e2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hc2_0.symm
    rw [Equiv.apply_symm_apply, h0] at this; exact hd2_0 this
  have hd3_1 : d3 ≠ 1 := by
    intro h; have := congrArg e2 h
    have h1 : e2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hc2_1.symm
    rw [Equiv.apply_symm_apply, h1] at this; exact hd2_1 this
  have hd3_2 : d3 ≠ 2 := by
    intro h; have := congrArg e2 h
    rw [Equiv.apply_symm_apply] at this
    have : d2 = c2 := by simpa [e2] using this
    exact hcd (e0.symm.injective (e1.symm.injective this.symm))
  let e3 : Equiv.Perm (Fin 12) := Equiv.swap 3 d3
  refine ⟨e3.trans (e2.trans (e1.trans e0)), ?_, ?_, ?_, ?_⟩
  · simp only [Equiv.trans_apply]
    have h3 : e3 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hd3_0.symm
    have h2 : e2 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hc2_0.symm
    have h1 : e1 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hb1.symm
    rw [h3, h2, h1]; simp [e0]
  · simp only [Equiv.trans_apply]
    have h3 : e3 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hd3_1.symm
    have h2 : e2 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) hc2_1.symm
    rw [h3, h2]; simp [e1, b1]
  · simp only [Equiv.trans_apply]
    have h3 : e3 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) hd3_2.symm
    rw [h3]; simp [e2, c2, c1]
  · simp only [Equiv.trans_apply, e3, Equiv.swap_apply_left, d3, d2, d1, Equiv.apply_symm_apply]

/-! ### Part 3: Pruned certificates for n = 12 (NoC4 and HasC4) -/

private def cert_noc4 : Cert :=
  (.Fresh 0 (.Fresh 0 (.Fresh 0 (.Fresh 1 (.Fresh 1 (.Fresh 2 (.Fresh 2 (.Fresh 3 (.Fresh 3 (.Split 4 6
  (.Split 4 8 (.Split 6 9 (.Split 8 7 (.Split 7 5 (.Split 5 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  (.Fresh 5 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 7 (.Split 5 9 (.Force 10 5 (.Fresh 10
  (.DeadDeg 11))) (.Force 5 10 (.Fresh 5 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 8 (.Split 9 5 (.Split 5
  7 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 5 (.DeadDeg 11))))) (.Fresh
  9 (.Split 5 7 (.Split 5 10 (.Force 7 11 (.Ham [0, 1, 5, 10, 8, 4, 6, 2, 7, 11, 9, 3])) (.Force 5 11
  (.Force 7 10 (.DeadDeg 10)))) (.Force 5 10 (.Force 5 11 (.Force 7 10 (.DeadDeg 7))))))))) (.Fresh 6
  (.Split 8 7 (.Split 7 5 (.Split 5 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9
  (.Force 10 5 (.DeadDeg 11))))) (.Fresh 7 (.Split 5 9 (.Split 5 10 (.Force 9 11 (.Ham [0, 1, 5, 10, 6,
  4, 8, 3, 9, 11, 7, 2])) (.Force 5 11 (.Force 9 10 (.DeadDeg 10)))) (.Force 5 10 (.Force 5 11 (.Force 9
  10 (.DeadDeg 9))))))) (.Fresh 8 (.Split 7 5 (.Split 7 9 (.Force 9 10 (.Force 5 11 (.Ham [0, 1, 4, 6,
  10, 9, 3, 8, 11, 5, 7, 2]))) (.Force 7 11 (.Force 9 5 (.Force 9 10 (.Force 10 11 (.Ham [0, 1, 4, 6, 2,
  7, 5, 9, 10, 11, 8, 3])))))) (.Force 7 9 (.Force 7 11 (.Split 9 5 (.Force 5 10 (.Ham [0, 1, 4, 6, 10,
  5, 9, 3, 8, 11, 7, 2])) (.Force 5 10 (.Ham [0, 2, 6, 10, 5, 1, 4, 8, 11, 7, 9, 3])))))))))) (.Split 4 9
  (.Split 6 8 (.Split 8 5 (.Split 5 7 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7
  (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 5 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11)))
  (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 8 (.Split 9 7 (.Split 5 7 (.Force 10 5
  (.Fresh 10 (.DeadDeg 11))) (.Force 5 10 (.Fresh 5 (.Force 10 7 (.DeadDeg 11))))) (.Fresh 9 (.Split 5 7
  (.Split 5 10 (.Force 7 11 (.DeadDeg 10)) (.Force 5 11 (.Force 7 10 (.Ham [0, 1, 5, 11, 9, 4, 6, 2, 7,
  10, 8, 3])))) (.Force 5 10 (.Force 5 11 (.Force 7 10 (.Ham [0, 1, 4, 6, 8, 3, 9, 11, 5, 10, 7,
  2]))))))))) (.Fresh 6 (.Split 9 7 (.Split 7 5 (.Split 5 8 (.Force 10 8 (.Fresh 10 (.DeadDeg 11)))
  (.Force 8 10 (.Fresh 8 (.Force 10 5 (.DeadDeg 11))))) (.Fresh 7 (.Split 5 8 (.Split 5 10 (.Force 8 11
  (.Ham [0, 1, 5, 10, 6, 4, 9, 3, 8, 11, 7, 2])) (.Force 5 11 (.Force 8 10 (.DeadDeg 10)))) (.Force 5 10
  (.Force 5 11 (.Force 8 10 (.DeadDeg 8))))))) (.Fresh 9 (.Split 7 5 (.Split 7 8 (.Force 8 10 (.Force 5
  11 (.Ham [0, 1, 4, 6, 10, 8, 3, 9, 11, 5, 7, 2]))) (.Force 7 11 (.Force 8 5 (.Force 8 10 (.Force 10 11
  (.Ham [0, 1, 4, 6, 2, 7, 5, 8, 10, 11, 9, 3])))))) (.Force 7 8 (.Force 7 11 (.Split 8 5 (.Force 5 10
  (.Ham [0, 1, 4, 6, 10, 5, 8, 3, 9, 11, 7, 2])) (.Force 5 10 (.Ham [0, 2, 6, 10, 5, 1, 4, 9, 11, 7, 8,
  3])))))))))) (.Fresh 4 (.Split 6 8 (.Split 8 5 (.Split 5 7 (.Split 7 9 (.Force 10 9 (.Fresh 10
  (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Fresh 5 (.Split 7 9 (.Split 7
  10 (.Force 9 11 (.Ham [0, 1, 4, 10, 7, 2, 6, 8, 5, 11, 9, 3])) (.Force 7 11 (.Force 9 10 (.DeadDeg
  10)))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.DeadDeg 9))))))) (.Fresh 8 (.Split 5 7 (.Split 5 9
  (.Force 9 10 (.Force 7 11 (.Ham [0, 1, 5, 7, 11, 8, 3, 9, 10, 4, 6, 2]))) (.Force 5 11 (.Force 9 7
  (.Force 9 10 (.Force 10 11 (.Ham [0, 1, 4, 6, 8, 3, 9, 10, 11, 5, 7, 2])))))) (.Force 5 9 (.Force 5 11
  (.Split 9 7 (.Force 7 10 (.Ham [0, 1, 4, 10, 7, 2, 6, 8, 11, 5, 9, 3])) (.Force 7 10 (.Ham [0, 1, 4,
  10, 7, 2, 6, 8, 11, 5, 9, 3])))))))) (.Split 6 9 (.Split 9 5 (.Split 5 7 (.Split 7 8 (.Force 10 8
  (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 7 (.DeadDeg 11))))) (.Fresh 5 (.Split 7 8
  (.Split 7 10 (.Force 8 11 (.Ham [0, 1, 4, 10, 7, 2, 6, 9, 5, 11, 8, 3])) (.Force 7 11 (.Force 8 10
  (.DeadDeg 10)))) (.Force 7 10 (.Force 7 11 (.Force 8 10 (.DeadDeg 8))))))) (.Fresh 9 (.Split 5 7
  (.Split 5 8 (.Force 8 10 (.Force 7 11 (.Ham [0, 1, 5, 7, 11, 9, 3, 8, 10, 4, 6, 2]))) (.Force 5 11
  (.Force 8 7 (.Force 8 10 (.Force 10 11 (.Ham [0, 1, 4, 6, 9, 3, 8, 10, 11, 5, 7, 2])))))) (.Force 5 8
  (.Force 5 11 (.Split 8 7 (.Force 7 10 (.Ham [0, 1, 4, 10, 7, 2, 6, 9, 11, 5, 8, 3])) (.Force 7 10 (.Ham
  [0, 1, 4, 10, 7, 2, 6, 9, 11, 5, 8, 3])))))))) (.Fresh 6 (.Split 10 7 (.Split 10 8 (.Split 7 5 (.Force
  8 11 (.DeadDeg 9)) (.Force 7 9 (.Split 8 5 (.Force 5 11 (.Ham [0, 1, 4, 10, 7, 9, 3, 8, 5, 11, 6, 2]))
  (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 4, 6, 11, 5, 9, 3, 8, 10, 7, 2])))))) (.Force 10 9 (.Split 7 5
  (.Force 8 5 (.Force 8 11 (.DeadDeg 9))) (.Force 7 8 (.Split 8 5 (.Force 5 11 (.Ham [0, 1, 4, 6, 11, 5,
  8, 3, 9, 10, 7, 2])) (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 4, 10, 7, 8, 3, 9, 5, 11, 6, 2]))))))))
  (.Force 10 8 (.DeadDeg 10))))))))) (.Split 4 7 (.Split 4 8 (.Split 7 9 (.Split 8 6 (.Split 6 5 (.Split
  5 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 5 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))))
  (.Fresh 6 (.Split 5 9 (.Force 10 5 (.Fresh 10 (.DeadDeg 11))) (.Force 5 10 (.Fresh 5 (.Force 10 9
  (.DeadDeg 11))))))) (.Fresh 8 (.Split 9 5 (.Split 5 6 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6
  10 (.Fresh 6 (.Force 10 5 (.DeadDeg 11))))) (.Fresh 9 (.Split 5 6 (.Split 5 10 (.Force 6 11 (.Ham [0,
  1, 5, 10, 8, 4, 7, 2, 6, 11, 9, 3])) (.Force 5 11 (.Force 6 10 (.DeadDeg 10)))) (.Force 5 10 (.Force 5
  11 (.Force 6 10 (.DeadDeg 6))))))))) (.Fresh 7 (.Split 8 6 (.Split 6 5 (.Split 5 9 (.Force 10 9 (.Fresh
  10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 5 (.DeadDeg 11))))) (.Fresh 6 (.Split 5 9 (.Split
  5 10 (.Force 9 11 (.Ham [0, 1, 5, 10, 7, 4, 8, 3, 9, 11, 6, 2])) (.Force 5 11 (.Force 9 10 (.DeadDeg
  10)))) (.Force 5 10 (.Force 5 11 (.Force 9 10 (.DeadDeg 9))))))) (.Fresh 8 (.Split 6 5 (.Split 6 9
  (.Force 9 10 (.Force 5 11 (.Ham [0, 1, 4, 7, 10, 9, 3, 8, 11, 5, 6, 2]))) (.Force 6 11 (.Force 9 5
  (.Force 9 10 (.Force 10 11 (.Ham [0, 1, 4, 7, 2, 6, 5, 9, 10, 11, 8, 3])))))) (.Force 6 9 (.Force 6 11
  (.Split 9 5 (.Force 5 10 (.Ham [0, 1, 4, 7, 10, 5, 9, 3, 8, 11, 6, 2])) (.Force 5 10 (.Ham [0, 2, 7,
  10, 5, 1, 4, 8, 11, 6, 9, 3])))))))))) (.Split 4 9 (.Split 7 8 (.Split 8 5 (.Split 5 6 (.Split 6 9
  (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 6 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh
  5 (.Split 6 9 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 9 (.DeadDeg
  11))))))) (.Fresh 8 (.Split 9 6 (.Split 5 6 (.Force 10 5 (.Fresh 10 (.DeadDeg 11))) (.Force 5 10
  (.Fresh 5 (.Force 10 6 (.DeadDeg 11))))) (.Fresh 9 (.Split 5 6 (.Split 5 10 (.Force 6 11 (.DeadDeg 10))
  (.Force 5 11 (.Force 6 10 (.Ham [0, 1, 5, 11, 9, 4, 7, 2, 6, 10, 8, 3])))) (.Force 5 10 (.Force 5 11
  (.Force 6 10 (.Ham [0, 1, 4, 7, 8, 3, 9, 11, 5, 10, 6, 2]))))))))) (.Fresh 7 (.Split 9 6 (.Split 6 5
  (.Split 5 8 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 5 (.DeadDeg
  11))))) (.Fresh 6 (.Split 5 8 (.Split 5 10 (.Force 8 11 (.Ham [0, 1, 5, 10, 7, 4, 9, 3, 8, 11, 6, 2]))
  (.Force 5 11 (.Force 8 10 (.DeadDeg 10)))) (.Force 5 10 (.Force 5 11 (.Force 8 10 (.DeadDeg 8)))))))
  (.Fresh 9 (.Split 6 5 (.Split 6 8 (.Force 8 10 (.Force 5 11 (.Ham [0, 1, 4, 7, 10, 8, 3, 9, 11, 5, 6,
  2]))) (.Force 6 11 (.Force 8 5 (.Force 8 10 (.Force 10 11 (.Ham [0, 1, 4, 7, 2, 6, 5, 8, 10, 11, 9,
  3])))))) (.Force 6 8 (.Force 6 11 (.Split 8 5 (.Force 5 10 (.Ham [0, 1, 4, 7, 10, 5, 8, 3, 9, 11, 6,
  2])) (.Force 5 10 (.Ham [0, 2, 7, 10, 5, 1, 4, 9, 11, 6, 8, 3])))))))))) (.Fresh 4 (.Split 7 8 (.Split
  8 5 (.Split 5 6 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 6
  (.DeadDeg 11))))) (.Fresh 5 (.Split 6 9 (.Split 6 10 (.Force 9 11 (.Ham [0, 1, 4, 10, 6, 2, 7, 8, 5,
  11, 9, 3])) (.Force 6 11 (.Force 9 10 (.DeadDeg 10)))) (.Force 6 10 (.Force 6 11 (.Force 9 10 (.DeadDeg
  9))))))) (.Fresh 8 (.Split 5 6 (.Split 5 9 (.Force 9 10 (.Force 6 11 (.Ham [0, 1, 5, 6, 11, 8, 3, 9,
  10, 4, 7, 2]))) (.Force 5 11 (.Force 9 6 (.Force 9 10 (.Force 10 11 (.Ham [0, 1, 4, 7, 8, 3, 9, 10, 11,
  5, 6, 2])))))) (.Force 5 9 (.Force 5 11 (.Split 9 6 (.Force 6 10 (.Ham [0, 1, 4, 10, 6, 2, 7, 8, 11, 5,
  9, 3])) (.Force 6 10 (.Ham [0, 1, 4, 10, 6, 2, 7, 8, 11, 5, 9, 3])))))))) (.Split 7 9 (.Split 9 5
  (.Split 5 6 (.Split 6 8 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 6
  (.DeadDeg 11))))) (.Fresh 5 (.Split 6 8 (.Split 6 10 (.Force 8 11 (.Ham [0, 1, 4, 10, 6, 2, 7, 9, 5,
  11, 8, 3])) (.Force 6 11 (.Force 8 10 (.DeadDeg 10)))) (.Force 6 10 (.Force 6 11 (.Force 8 10 (.DeadDeg
  8))))))) (.Fresh 9 (.Split 5 6 (.Split 5 8 (.Force 8 10 (.Force 6 11 (.Ham [0, 1, 5, 6, 11, 9, 3, 8,
  10, 4, 7, 2]))) (.Force 5 11 (.Force 8 6 (.Force 8 10 (.Force 10 11 (.Ham [0, 1, 4, 7, 9, 3, 8, 10, 11,
  5, 6, 2])))))) (.Force 5 8 (.Force 5 11 (.Split 8 6 (.Force 6 10 (.Ham [0, 1, 4, 10, 6, 2, 7, 9, 11, 5,
  8, 3])) (.Force 6 10 (.Ham [0, 1, 4, 10, 6, 2, 7, 9, 11, 5, 8, 3])))))))) (.Fresh 7 (.Split 10 6
  (.Split 10 8 (.Split 6 5 (.Force 8 11 (.DeadDeg 9)) (.Force 6 9 (.Split 8 5 (.Force 5 11 (.Ham [0, 1,
  4, 10, 6, 9, 3, 8, 5, 11, 7, 2])) (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 4, 7, 11, 5, 9, 3, 8, 10, 6,
  2])))))) (.Force 10 9 (.Split 6 5 (.Force 8 5 (.Force 8 11 (.DeadDeg 9))) (.Force 6 8 (.Split 8 5
  (.Force 5 11 (.Ham [0, 1, 4, 7, 11, 5, 8, 3, 9, 10, 6, 2])) (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 4,
  10, 6, 8, 3, 9, 5, 11, 7, 2])))))))) (.Force 10 8 (.DeadDeg 10))))))))) (.Split 4 8 (.Fresh 4 (.Split 8
  6 (.Split 6 5 (.Split 5 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7
  (.Force 10 9 (.DeadDeg 11))))) (.Fresh 5 (.Split 7 9 (.Split 7 10 (.Force 9 11 (.DeadDeg 10)) (.Force 7
  11 (.Force 9 10 (.Ham [0, 1, 4, 10, 9, 3, 8, 6, 5, 11, 7, 2])))) (.Force 7 10 (.Force 7 11 (.Force 9 10
  (.Ham [0, 1, 4, 8, 3, 9, 10, 7, 11, 5, 6, 2]))))))) (.Fresh 6 (.Split 5 7 (.Split 5 9 (.Force 7 10
  (.Force 9 11 (.Ham [0, 1, 5, 7, 10, 4, 8, 3, 9, 11, 6, 2]))) (.Force 5 11 (.Split 7 9 (.Force 9 10
  (.Ham [0, 1, 4, 10, 9, 3, 8, 6, 11, 5, 7, 2])) (.Force 7 10 (.Force 9 10 (.Ham [0, 1, 4, 8, 3, 9, 10,
  7, 5, 11, 6, 2])))))) (.Force 5 9 (.Force 5 11 (.Force 7 9 (.Force 7 10 (.Force 10 11 (.Ham [0, 1, 4,
  8, 6, 2, 7, 10, 11, 5, 9, 3]))))))))) (.Split 8 7 (.Split 7 5 (.Split 5 9 (.Split 6 9 (.Force 10 6
  (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 5 (.Split 6 9
  (.Split 6 10 (.Force 9 11 (.DeadDeg 10)) (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 4, 10, 9, 3, 8, 7, 5,
  11, 6, 2])))) (.Force 6 10 (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 4, 8, 3, 9, 10, 6, 11, 5, 7,
  2]))))))) (.Fresh 7 (.Split 5 6 (.Split 5 9 (.Force 6 10 (.Force 9 11 (.Ham [0, 1, 5, 6, 10, 4, 8, 3,
  9, 11, 7, 2]))) (.Force 5 11 (.Split 6 9 (.Force 9 10 (.Ham [0, 1, 4, 10, 9, 3, 8, 7, 11, 5, 6, 2]))
  (.Force 6 10 (.Force 9 10 (.Ham [0, 1, 4, 8, 3, 9, 10, 6, 5, 11, 7, 2])))))) (.Force 5 9 (.Force 5 11
  (.Force 6 9 (.Force 6 10 (.Force 10 11 (.Ham [0, 1, 4, 8, 7, 2, 6, 10, 11, 5, 9, 3]))))))))) (.Fresh 8
  (.Split 10 6 (.Force 10 9 (.Split 6 5 (.Force 5 11 (.Force 7 9 (.Ham [0, 1, 4, 10, 6, 5, 11, 8, 3, 9,
  7, 2]))) (.Force 6 11 (.Force 7 5 (.Ham [0, 1, 5, 7, 2, 6, 11, 8, 4, 10, 9, 3]))))) (.Force 10 7
  (.Force 10 9 (.Split 7 5 (.Force 5 11 (.Force 6 9 (.Ham [0, 1, 4, 10, 7, 5, 11, 8, 3, 9, 6, 2])))
  (.Force 7 11 (.Force 6 5 (.Ham [0, 1, 5, 6, 2, 7, 11, 8, 4, 10, 9, 3]))))))))))) (.Split 4 9 (.Fresh 4
  (.Split 9 6 (.Split 6 5 (.Split 5 8 (.Split 7 8 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10
  (.Fresh 7 (.Force 10 8 (.DeadDeg 11))))) (.Fresh 5 (.Split 7 8 (.Split 7 10 (.Force 8 11 (.DeadDeg 10))
  (.Force 7 11 (.Force 8 10 (.Ham [0, 1, 4, 10, 8, 3, 9, 6, 5, 11, 7, 2])))) (.Force 7 10 (.Force 7 11
  (.Force 8 10 (.Ham [0, 1, 4, 9, 3, 8, 10, 7, 11, 5, 6, 2]))))))) (.Fresh 6 (.Split 5 7 (.Split 5 8
  (.Force 7 10 (.Force 8 11 (.Ham [0, 1, 5, 7, 10, 4, 9, 3, 8, 11, 6, 2]))) (.Force 5 11 (.Split 7 8
  (.Force 8 10 (.Ham [0, 1, 4, 10, 8, 3, 9, 6, 11, 5, 7, 2])) (.Force 7 10 (.Force 8 10 (.Ham [0, 1, 4,
  9, 3, 8, 10, 7, 5, 11, 6, 2])))))) (.Force 5 8 (.Force 5 11 (.Force 7 8 (.Force 7 10 (.Force 10 11
  (.Ham [0, 1, 4, 9, 6, 2, 7, 10, 11, 5, 8, 3]))))))))) (.Split 9 7 (.Split 7 5 (.Split 5 8 (.Split 6 8
  (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 8 (.DeadDeg 11))))) (.Fresh 5
  (.Split 6 8 (.Split 6 10 (.Force 8 11 (.DeadDeg 10)) (.Force 6 11 (.Force 8 10 (.Ham [0, 1, 4, 10, 8,
  3, 9, 7, 5, 11, 6, 2])))) (.Force 6 10 (.Force 6 11 (.Force 8 10 (.Ham [0, 1, 4, 9, 3, 8, 10, 6, 11, 5,
  7, 2]))))))) (.Fresh 7 (.Split 5 6 (.Split 5 8 (.Force 6 10 (.Force 8 11 (.Ham [0, 1, 5, 6, 10, 4, 9,
  3, 8, 11, 7, 2]))) (.Force 5 11 (.Split 6 8 (.Force 8 10 (.Ham [0, 1, 4, 10, 8, 3, 9, 7, 11, 5, 6, 2]))
  (.Force 6 10 (.Force 8 10 (.Ham [0, 1, 4, 9, 3, 8, 10, 6, 5, 11, 7, 2])))))) (.Force 5 8 (.Force 5 11
  (.Force 6 8 (.Force 6 10 (.Force 10 11 (.Ham [0, 1, 4, 9, 7, 2, 6, 10, 11, 5, 8, 3]))))))))) (.Fresh 9
  (.Split 10 6 (.Force 10 8 (.Split 6 5 (.Force 5 11 (.Force 7 8 (.Ham [0, 1, 4, 10, 6, 5, 11, 9, 3, 8,
  7, 2]))) (.Force 6 11 (.Force 7 5 (.Ham [0, 1, 5, 7, 2, 6, 11, 9, 4, 10, 8, 3]))))) (.Force 10 7
  (.Force 10 8 (.Split 7 5 (.Force 5 11 (.Force 6 8 (.Ham [0, 1, 4, 10, 7, 5, 11, 9, 3, 8, 6, 2])))
  (.Force 7 11 (.Force 6 5 (.Ham [0, 1, 5, 6, 2, 7, 11, 9, 4, 10, 8, 3]))))))))))) (.Fresh 4 (.Fresh 4
  (.Split 5 6 (.Split 5 8 (.Split 6 9 (.Split 9 10 (.Force 10 7 (.Force 7 8 (.DeadDeg 11))) (.Force 9 11
  (.Force 10 7 (.Force 7 8 (.DeadDeg 10))))) (.Split 6 10 (.Force 10 9 (.Force 9 7 (.Force 7 11 (.Ham [0,
  1, 5, 8, 3, 9, 7, 11, 4, 10, 6, 2])))) (.Force 6 11 (.Force 11 9 (.Force 9 7 (.Force 7 10 (.Ham [0, 1,
  5, 8, 3, 9, 7, 10, 4, 11, 6, 2]))))))) (.Force 5 9 (.Split 6 8 (.Split 8 10 (.Force 10 7 (.Force 7 9
  (.DeadDeg 11))) (.Force 8 11 (.Force 10 7 (.Force 7 9 (.DeadDeg 10))))) (.Split 6 10 (.Force 10 8
  (.Force 8 7 (.Force 7 11 (.Ham [0, 1, 5, 9, 3, 8, 7, 11, 4, 10, 6, 2])))) (.Force 6 11 (.Force 11 8
  (.Force 8 7 (.Force 7 10 (.Ham [0, 1, 5, 9, 3, 8, 7, 10, 4, 11, 6, 2]))))))))) (.Split 5 7 (.Split 5 8
  (.Split 7 9 (.Split 9 10 (.Force 10 6 (.Force 6 8 (.DeadDeg 11))) (.Force 9 11 (.Force 10 6 (.Force 6 8
  (.DeadDeg 10))))) (.Split 7 10 (.Force 10 9 (.Force 9 6 (.Force 6 11 (.Ham [0, 1, 5, 8, 3, 9, 6, 11, 4,
  10, 7, 2])))) (.Force 7 11 (.Force 11 9 (.Force 9 6 (.Force 6 10 (.Ham [0, 1, 5, 8, 3, 9, 6, 10, 4, 11,
  7, 2]))))))) (.Force 5 9 (.Split 7 8 (.Split 8 10 (.Force 10 6 (.Force 6 9 (.DeadDeg 11))) (.Force 8 11
  (.Force 10 6 (.Force 6 9 (.DeadDeg 10))))) (.Split 7 10 (.Force 10 8 (.Force 8 6 (.Force 6 11 (.Ham [0,
  1, 5, 9, 3, 8, 6, 11, 4, 10, 7, 2])))) (.Force 7 11 (.Force 11 8 (.Force 8 6 (.Force 6 10 (.Ham [0, 1,
  5, 9, 3, 8, 6, 10, 4, 11, 7, 2]))))))))) (.Force 5 8 (.DeadDeg 5)))))))))))))))))))

private lemma check_noc4 : checkCert true 1 [] [] cert_noc4 = true := rfl

private def cert_c4_24 : Cert :=
  (.Split 3 5 (.Split 4 5 (.DeadDisc [0, 1, 2, 3, 4, 5]) (.Fresh 4 (.Split 5 6 (.Fresh 6 (.Fresh 7
  (.Fresh 7 (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 5 (.Split 6 7
  (.Fresh 6 (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10
  (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 6 (.Fresh 6 (.Split 8 7 (.Fresh 8 (.Force 10 9 (.Fresh 10
  (.Force 9 7 (.DeadDeg 11))))) (.Fresh 8 (.Fresh 8 (.Force 10 7 (.Force 10 9 (.Force 7 11 (.Ham [0, 1,
  2, 3, 5, 7, 11, 8, 10, 9, 6, 4])))))))))))))) (.Fresh 3 (.Split 4 5 (.Split 5 6 (.Fresh 6 (.Fresh 7
  (.Fresh 7 (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 5 (.Split 6 7
  (.Fresh 6 (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10
  (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 6 (.Fresh 6 (.Split 8 7 (.Fresh 8 (.Force 10 9 (.Fresh 10
  (.Force 9 7 (.DeadDeg 11))))) (.Fresh 8 (.Fresh 8 (.Force 10 7 (.Force 10 9 (.Force 7 11 (.Ham [0, 1,
  2, 3, 6, 9, 10, 8, 11, 7, 5, 4])))))))))))) (.Split 4 6 (.Split 5 6 (.Fresh 5 (.Fresh 7 (.Fresh 7
  (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 5 (.Fresh 5 (.Split 7 6
  (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11
  (.DeadDeg 10))))))) (.Fresh 7 (.Fresh 7 (.Split 9 6 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg
  11)))) (.Force 9 8 (.Fresh 9 (.Force 11 6 (.Force 8 10 (.Ham [0, 1, 5, 7, 10, 8, 9, 11, 6, 3, 2,
  4])))))))))))) (.Fresh 4 (.Split 5 6 (.Split 5 7 (.Fresh 6 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9
  (.DeadDeg 10)))) (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force
  9 10 (.Force 9 11 (.DeadDeg 10))))))))) (.Fresh 5 (.Split 6 7 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9
  (.DeadDeg 10)))) (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force
  9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 6 (.Split 7 8 (.Split 7 9 (.Fresh 8 (.Force 10 9 (.Fresh
  10 (.DeadDeg 11)))) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 7 9
  (.Fresh 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11))))) (.Fresh 7 (.Fresh 7 (.Force 10 8
  (.Force 10 9 (.Force 8 11 (.Ham [0, 1, 5, 6, 9, 10, 8, 11, 7, 4, 2, 3])))))))))))) (.Split 5 7 (.Fresh
  5 (.Split 7 6 (.Split 6 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 6 (.Split 8 9 (.Fresh
  8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh
  7 (.Split 6 8 (.Split 6 9 (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))) (.Fresh 6 (.Force 10 9
  (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 6 9 (.Fresh 6 (.Force 10 8 (.Fresh 10 (.Force 8 9
  (.DeadDeg 11))))) (.Fresh 6 (.Fresh 6 (.Force 10 8 (.Force 10 9 (.Force 8 11 (.Ham [0, 1, 5, 7, 9, 10,
  8, 11, 6, 3, 2, 4]))))))))))) (.Fresh 5 (.Fresh 5 (.Split 8 6 (.Split 8 7 (.Split 6 9 (.Split 7 9
  (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh
  6 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg
  11))))))) (.Fresh 8 (.Split 6 7 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10
  (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Split 6 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg
  11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 6 (.Split 7 9 (.Split 7 10 (.Force
  9 11 (.Ham [0, 1, 2, 3, 6, 11, 9, 5, 8, 10, 7, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 5, 8, 10, 9,
  7, 11, 6, 3, 2, 4])))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 5, 9, 10, 8, 6, 11, 7, 4, 2,
  3])))))))))) (.Split 8 7 (.Fresh 8 (.Split 7 6 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))
  (.Force 9 10 (.Fresh 9 (.Force 10 6 (.DeadDeg 11))))) (.Split 7 9 (.Split 6 9 (.Force 10 6 (.Fresh 10
  (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 7 (.Split 6 9 (.Split 6
  10 (.Force 9 11 (.Ham [0, 1, 2, 3, 6, 10, 8, 5, 9, 11, 7, 4])) (.Force 6 11 (.Force 9 10 (.Ham [0, 1,
  5, 8, 10, 9, 6, 11, 7, 4, 2, 3])))) (.Force 6 10 (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 5, 9, 10, 8, 7,
  11, 6, 3, 2, 4]))))))))) (.Fresh 8 (.Fresh 8 (.Split 10 6 (.Split 10 7 (.Split 6 9 (.Force 11 7 (.Ham
  [0, 1, 5, 9, 6, 10, 8, 11, 7, 4, 2, 3])) (.Force 6 11 (.Force 9 7 (.Ham [0, 1, 5, 9, 7, 10, 8, 11, 6,
  3, 2, 4])))) (.Force 10 9 (.Split 6 7 (.Force 11 7 (.Ham [0, 1, 2, 3, 6, 10, 9, 5, 8, 11, 7, 4]))
  (.Force 6 11 (.Force 7 9 (.Ham [0, 1, 5, 8, 11, 6, 10, 9, 7, 4, 2, 3])))))) (.Force 10 7 (.Force 10 9
  (.Split 7 6 (.Force 11 6 (.Ham [0, 1, 2, 3, 6, 11, 8, 5, 9, 10, 7, 4])) (.Force 6 9 (.Force 6 11 (.Ham
  [0, 1, 2, 3, 6, 11, 8, 5, 9, 10, 7, 4]))))))))))))))))))))

private lemma check_c4_24 : checkCert false 6 [(2, 4), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [] cert_c4_24 = true := rfl

private def cert_c4_35 : Cert :=
  (.Split 4 5 (.Split 4 6 (.Fresh 6 (.Fresh 7 (.Fresh 7 (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11
  (.DeadDeg 10)))))))) (.Fresh 4 (.Split 6 7 (.Fresh 6 (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9
  (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Fresh 6 (.Fresh 6
  (.Split 8 7 (.Fresh 8 (.Force 10 9 (.Fresh 10 (.Force 9 7 (.DeadDeg 11))))) (.Fresh 8 (.Fresh 8 (.Force
  10 7 (.Force 10 9 (.Force 7 11 (.Ham [0, 1, 2, 6, 9, 10, 8, 11, 7, 4, 5, 3])))))))))))) (.Split 4 6
  (.Fresh 4 (.Split 6 5 (.Fresh 7 (.Fresh 7 (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg
  10))))))) (.Fresh 6 (.Split 5 7 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7
  (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg
  10)))))))) (.Split 5 8 (.Split 7 8 (.Fresh 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Fresh 7
  (.Force 9 8 (.Fresh 9 (.DeadDeg 10)))))) (.Fresh 5 (.Split 7 8 (.Split 7 9 (.Fresh 8 (.Force 10 9
  (.Fresh 10 (.DeadDeg 11)))) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 7
  9 (.Fresh 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11))))) (.Fresh 7 (.Fresh 7 (.Force 10 8
  (.Force 10 9 (.Force 8 11 (.Ham [0, 1, 2, 3, 5, 9, 10, 7, 11, 8, 6, 4])))))))))))))) (.Fresh 4 (.Fresh
  4 (.Split 7 5 (.Split 7 6 (.Split 6 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 6 (.Split
  8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg
  10)))))))) (.Fresh 7 (.Split 6 8 (.Split 6 9 (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))) (.Fresh
  6 (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 6 9 (.Fresh 6 (.Force 10 8 (.Fresh 10
  (.Force 8 9 (.DeadDeg 11))))) (.Fresh 6 (.Fresh 6 (.Force 10 8 (.Force 10 9 (.Force 8 11 (.Ham [0, 1,
  2, 3, 5, 7, 9, 10, 6, 11, 8, 4])))))))))) (.Split 7 6 (.Fresh 7 (.Split 6 5 (.Split 8 9 (.Fresh 8
  (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))) (.Split 6 8
  (.Split 5 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Split 5 9 (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5,
  6, 7, 8, 9]) (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 5 (.Split 8 9 (.Force 10 9
  (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg 11)))))))) (.Fresh 6 (.Split 5
  8 (.Split 8 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg
  11))))) (.Split 5 9 (.Split 8 9 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force
  10 9 (.DeadDeg 11))))) (.Split 5 10 (.Split 8 9 (.Split 8 10 (.Fresh 9 (.DeadDeg 11)) (.Fresh 8 (.Force
  9 10 (.DeadDeg 11)))) (.Force 8 10 (.Fresh 8 (.DeadDeg 9)))) (.Fresh 5 (.Split 8 9 (.Split 8 10 (.Force
  9 11 (.Ham [0, 1, 2, 3, 5, 11, 9, 7, 6, 10, 8, 4])) (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 5, 11,
  8, 9, 10, 6, 7, 4])))) (.Force 8 10 (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 2, 6, 10, 9, 7, 4, 8, 11, 5,
  3]))))))))))))) (.Fresh 7 (.Fresh 7 (.Split 9 5 (.Split 9 6 (.Split 6 8 (.Force 10 8 (.Fresh 10
  (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 6 (.DeadDeg 11))))) (.Split 9 8 (.Split 6 8 (.Force
  10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 8 (.DeadDeg 11))))) (.Fresh 9 (.Split
  6 8 (.Split 6 10 (.Force 8 11 (.Ham [0, 1, 2, 3, 5, 9, 11, 8, 6, 10, 7, 4])) (.Force 6 11 (.Force 8 10
  (.Ham [0, 1, 2, 3, 5, 9, 11, 6, 8, 10, 7, 4])))) (.Force 6 10 (.Force 6 11 (.Force 8 10 (.Ham [0, 1, 5,
  3, 2, 6, 11, 9, 7, 10, 8, 4])))))))) (.Split 9 6 (.Split 9 8 (.Split 6 5 (.Force 10 8 (.Fresh 10
  (.DeadDeg 11))) (.Split 6 10 (.Split 5 8 (.Fresh 10 (.DeadDeg 11)) (.Split 5 10 (.Fresh 8 (.DeadDeg
  11)) (.Fresh 5 (.Force 11 8 (.Ham [0, 1, 2, 3, 5, 11, 8, 9, 6, 10, 7, 4]))))) (.Fresh 6 (.Split 5 8
  (.DeadDeg 10) (.Split 5 10 (.Force 11 8 (.Ham [0, 1, 2, 3, 5, 10, 7, 9, 6, 11, 8, 4])) (.Force 5 11
  (.Force 10 8 (.Ham [0, 1, 2, 3, 5, 11, 6, 9, 7, 10, 8, 4])))))))) (.Fresh 9 (.Split 6 5 (.Force 8 10
  (.Force 8 11 (.Ham [0, 1, 2, 3, 5, 6, 9, 11, 8, 10, 7, 4]))) (.Split 6 8 (.Split 5 8 (.DeadDeg 10)
  (.Split 5 10 (.Force 11 8 (.Ham [0, 1, 2, 6, 9, 11, 8, 4, 7, 10, 5, 3])) (.Force 5 11 (.Force 10 8
  (.Ham [0, 1, 2, 3, 5, 11, 9, 6, 8, 10, 7, 4]))))) (.Force 6 10 (.Split 5 8 (.Force 11 8 (.Ham [0, 1, 2,
  3, 5, 8, 11, 9, 6, 10, 7, 4])) (.Force 8 10 (.Force 5 11 (.Ham [0, 1, 2, 6, 10, 8, 4, 7, 9, 11, 5,
  3]))))))))) (.Force 9 8 (.Fresh 9 (.Split 8 5 (.Force 6 10 (.Force 6 11 (.Ham [0, 1, 2, 3, 5, 8, 9, 11,
  6, 10, 7, 4]))) (.Split 8 6 (.Split 5 6 (.DeadDeg 10) (.Split 5 10 (.Force 11 6 (.Ham [0, 1, 2, 3, 5,
  10, 7, 9, 11, 6, 8, 4])) (.Force 5 11 (.Force 10 6 (.Ham [0, 1, 2, 3, 5, 11, 9, 7, 10, 6, 8, 4])))))
  (.Force 8 10 (.Split 5 6 (.Force 11 6 (.Ham [0, 1, 2, 3, 5, 6, 11, 9, 7, 10, 8, 4])) (.Force 6 10
  (.Force 5 11 (.Ham [0, 1, 2, 6, 10, 7, 4, 8, 9, 11, 5, 3])))))))))))))))))))

private lemma check_c4_35 : checkCert false 7 [(3, 5), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(2, 4)] cert_c4_35 = true := rfl

private def cert_c4_45 : Cert :=
  (.Split 4 6 (.Split 5 7 (.Split 6 7 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7]) (.Fresh 6 (.Split 7 8 (.Fresh
  8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10)))
  (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))))) (.Fresh 5 (.Split 6 7 (.Split 7 8
  (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg
  10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 6 8 (.Split 7 8
  (.Fresh 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Fresh 7 (.Force 9 8 (.Fresh 9 (.DeadDeg
  10)))))) (.Fresh 6 (.Split 7 8 (.Split 7 9 (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))) (.Fresh 7
  (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 7 9 (.Fresh 7 (.Force 10 8 (.Fresh 10
  (.Force 8 9 (.DeadDeg 11))))) (.Fresh 7 (.Fresh 7 (.Force 10 8 (.Force 10 9 (.Force 8 11 (.Ham [0, 3,
  2, 1, 5, 8, 11, 7, 10, 9, 6, 4]))))))))))))) (.Split 4 7 (.Split 5 6 (.Split 6 7 (.DeadDisc [0, 1, 2,
  3, 4, 5, 6, 7]) (.Fresh 6 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Split
  8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg
  10)))))))))) (.Fresh 5 (.Split 6 7 (.Split 6 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 6
  (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg
  10)))))))) (.Split 6 8 (.Fresh 6 (.Split 8 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Split 7 9
  (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))))))
  (.Fresh 6 (.Fresh 6 (.Split 9 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11)))) (.Force 9 8
  (.Fresh 9 (.Force 11 7 (.Force 8 10 (.Ham [0, 1, 2, 3, 7, 11, 9, 6, 10, 8, 5, 4])))))))))))) (.Fresh 4
  (.Split 5 6 (.Split 6 7 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Split 8
  9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg
  10)))))))) (.Split 6 8 (.Split 7 8 (.Fresh 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Fresh 7
  (.Force 9 8 (.Fresh 9 (.DeadDeg 10)))))) (.Fresh 6 (.Split 7 8 (.Split 7 9 (.Fresh 8 (.Force 10 9
  (.Fresh 10 (.DeadDeg 11)))) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 7
  9 (.Fresh 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11))))) (.Fresh 7 (.Fresh 7 (.Force 10 8
  (.Force 10 9 (.Force 8 11 (.Ham [0, 1, 2, 3, 7, 11, 8, 10, 9, 6, 5, 4]))))))))))) (.Split 5 7 (.Split 6
  7 (.Split 6 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 6 (.Split 8 9 (.Fresh 8 (.Fresh 9
  (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 6 8 (.Fresh
  6 (.Split 8 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Split 7 9 (.Force 10 9 (.Fresh 10
  (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11)))))))) (.Fresh 6 (.Fresh 6 (.Split 9
  7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11)))) (.Force 9 8 (.Fresh 9 (.Force 11 7 (.Force 8 10
  (.Ham [0, 3, 2, 1, 5, 7, 11, 9, 6, 10, 8, 4])))))))))) (.Fresh 5 (.Split 6 7 (.Split 6 8 (.Split 7 9
  (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg
  11))))) (.Fresh 7 (.Split 8 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10
  8 (.DeadDeg 11))))))) (.Split 6 9 (.Split 7 8 (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9])
  (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 7 (.Split 8 9 (.Force 10 8 (.Fresh 10
  (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 6 (.Split 7 8 (.Split 8
  9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg 11))))) (.Split
  7 9 (.Split 8 9 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 9 (.DeadDeg
  11))))) (.Fresh 7 (.Split 8 9 (.Split 8 10 (.Force 9 11 (.Ham [0, 1, 2, 6, 10, 8, 4, 5, 9, 11, 7, 3]))
  (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 2, 6, 10, 9, 5, 4, 8, 11, 7, 3])))) (.Force 8 10 (.Force 8 11
  (.Force 9 10 (.Ham [0, 1, 2, 6, 10, 9, 5, 4, 8, 11, 7, 3]))))))))))) (.Split 6 8 (.Split 6 9 (.Split 8
  7 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg
  11))))) (.Fresh 8 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10
  9 (.DeadDeg 11))))))) (.Fresh 6 (.Split 8 7 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force
  9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Split 8 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg
  11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 8 (.Split 7 9 (.Split 7 10 (.Force
  9 11 (.Ham [0, 1, 2, 3, 7, 10, 6, 8, 11, 9, 5, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11,
  8, 6, 10, 9, 5, 4])))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 8, 6, 10, 9, 5,
  4])))))))))) (.Split 6 9 (.Fresh 6 (.Split 9 7 (.Split 7 8 (.Force 10 8 (.Fresh 10 (.DeadDeg 11)))
  (.Force 8 10 (.Fresh 8 (.Force 10 7 (.DeadDeg 11))))) (.Split 9 8 (.Split 7 8 (.Force 10 7 (.Fresh 10
  (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 8 (.DeadDeg 11))))) (.Fresh 9 (.Split 7 8 (.Split 7
  10 (.Force 8 11 (.Ham [0, 3, 7, 10, 6, 2, 1, 5, 9, 11, 8, 4])) (.Force 7 11 (.Force 8 10 (.Ham [0, 1,
  2, 6, 10, 8, 4, 5, 9, 11, 7, 3])))) (.Force 7 10 (.Force 7 11 (.Force 8 10 (.Ham [0, 1, 2, 6, 10, 8, 4,
  5, 9, 11, 7, 3]))))))))) (.Fresh 6 (.Fresh 6 (.Split 10 7 (.Split 10 8 (.Split 7 9 (.Force 11 8 (.Ham
  [0, 3, 2, 1, 5, 9, 7, 10, 6, 11, 8, 4])) (.Force 7 11 (.Force 9 8 (.Ham [0, 1, 2, 3, 7, 11, 6, 10, 8,
  9, 5, 4])))) (.Force 10 9 (.Split 7 8 (.Force 11 8 (.Ham [0, 1, 2, 3, 7, 8, 11, 6, 10, 9, 5, 4]))
  (.Force 7 11 (.Force 8 9 (.Ham [0, 1, 5, 4, 8, 9, 10, 7, 11, 6, 2, 3])))))) (.Force 10 8 (.Force 10 9
  (.Split 8 7 (.Force 11 7 (.Ham [0, 3, 2, 1, 5, 9, 10, 6, 11, 7, 8, 4])) (.Force 7 9 (.Force 7 11 (.Ham
  [0, 1, 5, 4, 8, 10, 9, 7, 11, 6, 2, 3]))))))))))))))))))

private lemma check_c4_45 : checkCert false 8 [(4, 5), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(3, 5), (2, 4)] cert_c4_45 = true := rfl

private lemma checkCert_fresh_step {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    {u : Nat} {sub : Cert}
    (hguard : ((nf < 12) && (u < nf) && (degOf E u < 3) &&
      (List.range nf).all (fun w => !isCand noC4 E NE u w)) = true)
    (hsub : checkCert noC4 (nf + 1) ((u, nf) :: E) NE sub = true) :
    checkCert noC4 nf E NE (.Fresh u sub) = true := by
  simp only [checkCert, hguard, hsub, Bool.and_self]

private lemma checkCert_force_step {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    {u w : Nat} {sub : Cert}
    (hguard : ((u < nf) && (w < nf) &&
      (degOf E u + ((List.range nf).filter (fun z => isCand noC4 E ((u, w) :: NE) u z)).length +
        (12 - nf) < 3)) = true)
    (hsub : checkCert noC4 nf ((u, w) :: E) NE sub = true) :
    checkCert noC4 nf E NE (.Force u w sub) = true := by
  simp only [checkCert, hguard, hsub, Bool.and_self]

private lemma checkCert_split_step {noC4 : Bool} {nf : Nat} {E NE : List (Nat × Nat)}
    {u w : Nat} {yes no : Cert}
    (hguard : ((u < nf) && (w < nf)) = true)
    (hy : checkCert noC4 nf ((u, w) :: E) NE yes = true)
    (hn : checkCert noC4 nf E ((u, w) :: NE) no = true) :
    checkCert noC4 nf E NE (.Split u w yes no) = true := by
  simp only [checkCert, hguard, hy, hn, Bool.and_self]

private def c4_no45_0 : Cert := (.Split 6 5 (.Split 5 7 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7]) (.Fresh 5 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))))) (.Fresh 6 (.Split 5 7 (.Split 5 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 5 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 5 8 (.Fresh 5 (.Split 8 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11)))))))) (.Fresh 5 (.Fresh 5 (.Split 9 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11)))) (.Force 9 8 (.Fresh 9 (.Force 11 7 (.Force 8 10 (.Ham [0, 1, 2, 3, 7, 11, 9, 5, 10, 8, 6, 4]))))))))))))
private lemma check_c4_no45_0 : checkCert false 8 [(4, 7), (4, 6), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(4, 5), (3, 5), (2, 4)] c4_no45_0 = true := rfl
private def c4_no45_1 : Cert := (.Fresh 4 (.Split 6 5 (.Split 5 7 (.Split 7 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 5 8 (.Split 7 8 (.Fresh 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 7 (.Fresh 7 (.Force 9 8 (.Fresh 9 (.DeadDeg 10)))))) (.Fresh 5 (.Split 7 8 (.Split 7 9 (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 7 9 (.Fresh 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11))))) (.Fresh 7 (.Fresh 7 (.Force 10 8 (.Force 10 9 (.Force 8 11 (.Ham [0, 1, 2, 3, 7, 11, 8, 10, 9, 5, 6, 4]))))))))))) (.Split 6 7 (.Split 5 7 (.Split 5 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 5 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 5 8 (.Fresh 5 (.Split 8 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11)))))))) (.Fresh 5 (.Fresh 5 (.Split 9 7 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11)))) (.Force 9 8 (.Fresh 9 (.Force 11 7 (.Force 8 10 (.Ham [0, 1, 2, 6, 4, 8, 10, 5, 9, 11, 7, 3])))))))))) (.Fresh 6 (.Split 5 7 (.Split 5 8 (.Split 7 9 (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 7 (.Split 8 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg 11))))))) (.Split 5 9 (.Split 7 8 (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 7 (.Split 8 9 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 5 (.Split 7 8 (.Split 8 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg 11))))) (.Split 7 9 (.Split 8 9 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 7 (.Split 8 9 (.Split 8 10 (.Force 9 11 (.Ham [0, 1, 5, 10, 8, 9, 11, 7, 3, 2, 6, 4])) (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 5, 10, 9, 6, 2, 3, 7, 11, 8, 4])))) (.Force 8 10 (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 5, 10, 9, 6, 2, 3, 7, 11, 8, 4]))))))))))) (.Split 5 8 (.Split 5 9 (.Split 8 7 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 8 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 5 (.Split 8 7 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Split 8 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 8 (.Split 7 9 (.Split 7 10 (.Force 9 11 (.Ham [0, 1, 2, 3, 7, 10, 5, 8, 11, 9, 6, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 8, 5, 10, 9, 6, 4])))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 8, 5, 10, 9, 6, 4])))))))))) (.Split 5 9 (.Fresh 5 (.Split 9 7 (.Split 7 8 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 7 (.DeadDeg 11))))) (.Split 9 8 (.Split 7 8 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 8 (.DeadDeg 11))))) (.Fresh 9 (.Split 7 8 (.Split 7 10 (.Force 8 11 (.Ham [0, 1, 2, 6, 4, 8, 11, 9, 5, 10, 7, 3])) (.Force 7 11 (.Force 8 10 (.Ham [0, 1, 2, 6, 4, 8, 10, 5, 9, 11, 7, 3])))) (.Force 7 10 (.Force 7 11 (.Force 8 10 (.Ham [0, 1, 2, 6, 4, 8, 10, 5, 9, 11, 7, 3]))))))))) (.Fresh 5 (.Fresh 5 (.Split 10 7 (.Split 10 8 (.Split 7 9 (.Force 11 8 (.Ham [0, 3, 2, 1, 5, 11, 8, 10, 7, 9, 6, 4])) (.Force 7 11 (.Force 9 8 (.Ham [0, 1, 2, 3, 7, 11, 5, 10, 8, 9, 6, 4])))) (.Force 10 9 (.Split 7 8 (.Force 11 8 (.Ham [0, 1, 2, 3, 7, 8, 11, 5, 10, 9, 6, 4])) (.Force 7 11 (.Force 8 9 (.Ham [0, 1, 2, 6, 4, 8, 9, 10, 5, 11, 7, 3])))))) (.Force 10 8 (.Force 10 9 (.Split 8 7 (.Force 11 7 (.Ham [0, 1, 5, 11, 7, 3, 2, 6, 9, 10, 8, 4])) (.Force 7 9 (.Force 7 11 (.Ham [0, 1, 5, 11, 7, 3, 2, 6, 9, 10, 8, 4]))))))))))))))))
private lemma check_c4_no45_1 : checkCert false 8 [(4, 6), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(4, 7), (4, 5), (3, 5), (2, 4)] c4_no45_1 = true := rfl
private def c4_no45_2 : Cert := (.Fresh 4 (.Split 7 5 (.Split 5 6 (.Split 6 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 6 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 5 8 (.Split 6 8 (.Fresh 6 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 6 (.Fresh 6 (.Force 9 8 (.Fresh 9 (.DeadDeg 10)))))) (.Fresh 5 (.Split 6 8 (.Split 6 9 (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11)))) (.Fresh 6 (.Force 10 9 (.Fresh 10 (.Force 9 8 (.DeadDeg 11)))))) (.Split 6 9 (.Fresh 6 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11))))) (.Fresh 6 (.Fresh 6 (.Force 10 8 (.Force 10 9 (.Force 8 11 (.Ham [0, 1, 2, 3, 7, 5, 9, 10, 6, 11, 8, 4]))))))))))) (.Split 7 6 (.Split 5 6 (.Split 5 8 (.Fresh 8 (.Fresh 9 (.Fresh 9 (.DeadDeg 10)))) (.Fresh 5 (.Split 8 9 (.Fresh 8 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Fresh 8 (.Force 9 10 (.Force 9 11 (.DeadDeg 10)))))))) (.Split 5 8 (.Fresh 5 (.Split 8 6 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Fresh 8 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 6 (.DeadDeg 11)))))))) (.Fresh 5 (.Fresh 5 (.Split 9 6 (.Force 10 8 (.Fresh 10 (.Force 8 9 (.DeadDeg 11)))) (.Force 9 8 (.Fresh 9 (.Force 11 6 (.Force 8 10 (.Ham [0, 1, 2, 3, 7, 6, 11, 9, 5, 10, 8, 4])))))))))) (.Fresh 7 (.Split 5 6 (.Split 5 8 (.Split 6 9 (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 6 (.Split 8 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg 11))))))) (.Split 5 9 (.Split 6 8 (.Split 8 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 8 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 6 (.Split 8 9 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 5 (.Split 6 8 (.Split 8 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 8 (.DeadDeg 11))))) (.Split 6 9 (.Split 8 9 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 6 (.Split 8 9 (.Split 8 10 (.Force 9 11 (.Ham [0, 1, 2, 3, 7, 9, 11, 6, 5, 10, 8, 4])) (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 9, 10, 5, 6, 11, 8, 4])))) (.Force 8 10 (.Force 8 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 9, 10, 5, 6, 11, 8, 4]))))))))))) (.Split 5 8 (.Split 5 9 (.Split 8 6 (.Split 6 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 6 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 8 (.Split 6 9 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 5 (.Split 8 6 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 6 (.DeadDeg 11))))) (.Split 8 9 (.Split 6 9 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 9 (.DeadDeg 11))))) (.Fresh 8 (.Split 6 9 (.Split 6 10 (.Force 9 11 (.Ham [0, 1, 5, 10, 6, 2, 3, 7, 9, 11, 8, 4])) (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 5, 10, 9, 7, 3, 2, 6, 11, 8, 4])))) (.Force 6 10 (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 5, 10, 9, 7, 3, 2, 6, 11, 8, 4])))))))))) (.Split 5 9 (.Fresh 5 (.Split 9 6 (.Split 6 8 (.Force 10 8 (.Fresh 10 (.DeadDeg 11))) (.Force 8 10 (.Fresh 8 (.Force 10 6 (.DeadDeg 11))))) (.Split 9 8 (.Split 6 8 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 8 (.DeadDeg 11))))) (.Fresh 9 (.Split 6 8 (.Split 6 10 (.Force 8 11 (.Ham [0, 1, 2, 6, 10, 5, 9, 11, 8, 4, 7, 3])) (.Force 6 11 (.Force 8 10 (.Ham [0, 1, 2, 6, 11, 9, 5, 10, 8, 4, 7, 3])))) (.Force 6 10 (.Force 6 11 (.Force 8 10 (.Ham [0, 1, 2, 6, 11, 9, 5, 10, 8, 4, 7, 3]))))))))) (.Fresh 5 (.Fresh 5 (.Split 10 6 (.Split 10 8 (.Split 6 9 (.Force 11 8 (.Ham [0, 1, 2, 3, 7, 9, 6, 10, 5, 11, 8, 4])) (.Force 6 11 (.Force 9 8 (.Ham [0, 3, 2, 1, 5, 11, 6, 10, 8, 9, 7, 4])))) (.Force 10 9 (.Split 6 8 (.Force 11 8 (.Ham [0, 1, 5, 11, 8, 4, 7, 9, 10, 6, 2, 3])) (.Force 6 11 (.Force 8 9 (.Ham [0, 1, 2, 6, 11, 5, 10, 9, 8, 4, 7, 3])))))) (.Force 10 8 (.Force 10 9 (.Split 8 6 (.Force 11 6 (.Ham [0, 1, 2, 3, 7, 9, 10, 5, 11, 6, 8, 4])) (.Force 6 9 (.Force 6 11 (.Ham [0, 1, 2, 3, 7, 9, 6, 11, 5, 10, 8, 4]))))))))))))))))
private lemma check_c4_no45_2 : checkCert false 8 [(4, 7), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(4, 6), (4, 5), (3, 5), (2, 4)] c4_no45_2 = true := rfl
private def c4_no45_3 : Cert := (.Split 8 6 (.Split 5 7 (.Split 6 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Split 6 9 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 6 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11)))))))) (.Split 5 9 (.Split 6 7 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Split 6 9 (.Fresh 7 (.Fresh 7 (.DeadDeg 10))) (.Fresh 6 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11)))))))) (.Fresh 5 (.Split 6 7 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Split 6 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))) (.Split 6 10 (.Split 7 9 (.Split 7 10 (.Fresh 9 (.DeadDeg 11)) (.Fresh 7 (.Force 9 10 (.DeadDeg 11)))) (.Force 7 10 (.Fresh 7 (.DeadDeg 9)))) (.Fresh 6 (.Split 7 9 (.Split 7 10 (.Force 9 11 (.Ham [0, 1, 2, 3, 7, 10, 5, 8, 6, 11, 9, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 6, 8, 5, 10, 9, 4])))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 6, 8, 5, 10, 9, 4])))))))))))) (.Split 8 7 (.Split 5 6 (.Split 6 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Split 6 9 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 6 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11)))))))) (.Split 5 9 (.Split 6 7 (.Split 6 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 6 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Split 6 9 (.Fresh 6 (.Force 10 7 (.Fresh 10 (.DeadDeg 11)))) (.Fresh 6 (.Fresh 6 (.Force 10 7 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 5 (.Split 6 7 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 6 (.DeadDeg 11))))) (.Split 6 9 (.Split 6 10 (.Split 9 7 (.Fresh 10 (.DeadDeg 11)) (.Fresh 9 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 9, 6, 10, 5, 8, 4])))) (.Fresh 6 (.Force 11 7 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 6, 9, 10, 5, 8, 4]))))) (.Force 6 10 (.Fresh 6 (.Force 11 7 (.Force 9 10 (.Ham [0, 1, 5, 10, 9, 4, 8, 7, 11, 6, 2, 3])))))))))) (.Fresh 8 (.Split 5 6 (.Split 6 7 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Split 6 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))) (.Split 6 10 (.Split 7 9 (.Split 7 10 (.Fresh 9 (.DeadDeg 11)) (.Fresh 7 (.Force 9 10 (.DeadDeg 11)))) (.Force 7 10 (.Fresh 7 (.DeadDeg 9)))) (.Fresh 6 (.Split 7 9 (.Split 7 10 (.Force 9 11 (.Ham [0, 1, 2, 3, 7, 10, 8, 5, 6, 11, 9, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 6, 5, 8, 10, 9, 4])))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 6, 5, 8, 10, 9, 4]))))))))) (.Split 5 7 (.Split 6 7 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 6 (.DeadDeg 11))))) (.Split 6 9 (.Split 6 10 (.Split 9 7 (.Fresh 10 (.DeadDeg 11)) (.Fresh 9 (.Force 11 7 (.Ham [0, 1, 5, 7, 11, 9, 4, 8, 10, 6, 2, 3])))) (.Fresh 6 (.Force 11 7 (.Force 9 10 (.Ham [0, 3, 2, 1, 5, 7, 11, 6, 9, 10, 8, 4]))))) (.Force 6 10 (.Fresh 6 (.Force 11 7 (.Force 9 10 (.Ham [0, 3, 7, 11, 6, 2, 1, 5, 8, 10, 9, 4]))))))) (.Split 5 9 (.Split 6 7 (.Split 6 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Split 6 10 (.Split 7 9 (.Fresh 10 (.DeadDeg 11)) (.Fresh 7 (.Force 11 9 (.Ham [0, 1, 5, 8, 10, 6, 2, 3, 7, 11, 9, 4])))) (.Fresh 6 (.Force 11 9 (.Force 7 10 (.Ham [0, 1, 5, 8, 10, 7, 3, 2, 6, 11, 9, 4])))))) (.Split 6 9 (.Force 7 10 (.Fresh 7 (.Force 10 6 (.DeadDeg 11)))) (.Force 6 10 (.Fresh 6 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 6, 10, 8, 5, 9, 4])))))) (.Fresh 5 (.Split 6 7 (.Split 6 9 (.Split 7 10 (.Force 11 9 (.Ham [0, 1, 5, 11, 9, 4, 8, 10, 7, 6, 2, 3])) (.Force 7 11 (.Force 10 9 (.Ham [0, 1, 5, 11, 7, 3, 2, 6, 9, 10, 8, 4])))) (.Split 6 10 (.Split 7 9 (.Force 11 9 (.Ham [0, 1, 2, 3, 7, 6, 10, 8, 5, 11, 9, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 6, 10, 9, 4, 8, 5, 11, 7, 3])))) (.Force 6 11 (.Split 7 9 (.Force 10 9 (.Ham [0, 1, 2, 3, 7, 6, 11, 5, 8, 10, 9, 4])) (.Force 7 10 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 6, 11, 5, 8, 10, 9, 4]))))))) (.Split 6 9 (.Split 6 10 (.Split 9 7 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 5, 8, 10, 6, 9, 4])) (.Force 7 10 (.Force 7 11 (.Ham [0, 1, 2, 3, 7, 11, 5, 8, 10, 6, 9, 4])))) (.Force 6 11 (.Split 9 7 (.Force 10 7 (.Ham [0, 1, 2, 3, 7, 10, 8, 5, 11, 6, 9, 4])) (.Force 7 10 (.Ham [0, 1, 2, 3, 7, 10, 8, 5, 11, 6, 9, 4]))))) (.Force 6 10 (.Force 6 11 (.Split 10 7 (.Force 9 7 (.Force 9 11 (.Ham [0, 1, 5, 8, 10, 7, 3, 2, 6, 11, 9, 4]))) (.Force 7 9 (.Force 7 11 (.Ham [0, 1, 5, 11, 7, 9, 4, 8, 10, 6, 2, 3])))))))))))))))
private lemma check_c4_no45_3 : checkCert false 10 [(8, 5), (4, 9), (4, 8), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(4, 7), (4, 6), (4, 5), (3, 5), (2, 4)] c4_no45_3 = true := rfl
private def c4_no45_4 : Cert := (.Split 8 7 (.Split 6 5 (.Split 5 7 (.Fresh 9 (.Fresh 9 (.DeadDeg 10))) (.Split 5 9 (.Split 7 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 7 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Fresh 5 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11)))))))) (.Split 6 9 (.Split 5 7 (.Split 5 9 (.DeadDisc [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]) (.Fresh 5 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))))) (.Split 5 9 (.Fresh 5 (.Force 10 7 (.Fresh 10 (.DeadDeg 11)))) (.Fresh 5 (.Fresh 5 (.Force 10 7 (.Force 10 9 (.DeadDeg 11))))))) (.Fresh 6 (.Split 5 7 (.Split 5 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 5 (.DeadDeg 11))))) (.Split 5 9 (.Split 5 10 (.Split 9 7 (.Fresh 10 (.DeadDeg 11)) (.Fresh 9 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 9, 5, 10, 6, 8, 4])))) (.Fresh 5 (.Force 11 7 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 5, 9, 10, 6, 8, 4]))))) (.Force 5 10 (.Fresh 5 (.Force 11 7 (.Force 9 10 (.Ham [0, 1, 2, 6, 8, 4, 9, 10, 5, 11, 7, 3])))))))))) (.Fresh 8 (.Split 6 5 (.Split 5 7 (.Split 7 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 7 (.DeadDeg 11))))) (.Split 5 9 (.Split 7 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Force 7 10 (.Fresh 7 (.Force 10 9 (.DeadDeg 11))))) (.Split 5 10 (.Split 7 9 (.Split 7 10 (.Fresh 9 (.DeadDeg 11)) (.Fresh 7 (.Force 9 10 (.DeadDeg 11)))) (.Force 7 10 (.Fresh 7 (.DeadDeg 9)))) (.Fresh 5 (.Split 7 9 (.Split 7 10 (.Force 9 11 (.Ham [0, 1, 2, 3, 7, 10, 8, 6, 5, 11, 9, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 5, 6, 8, 10, 9, 4])))) (.Force 7 10 (.Force 7 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 11, 5, 6, 8, 10, 9, 4]))))))))) (.Split 6 7 (.Split 5 7 (.Split 5 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 5 (.DeadDeg 11))))) (.Split 5 9 (.Split 5 10 (.Split 9 7 (.Fresh 10 (.DeadDeg 11)) (.Fresh 9 (.Force 11 7 (.Ham [0, 1, 5, 10, 8, 4, 9, 11, 7, 6, 2, 3])))) (.Fresh 5 (.Force 11 7 (.Force 9 10 (.Ham [0, 1, 5, 11, 7, 3, 2, 6, 8, 10, 9, 4]))))) (.Force 5 10 (.Fresh 5 (.Force 11 7 (.Force 9 10 (.Ham [0, 1, 2, 6, 8, 4, 9, 10, 5, 11, 7, 3]))))))) (.Split 6 9 (.Split 5 7 (.Split 5 9 (.Force 10 7 (.Fresh 10 (.DeadDeg 11))) (.Split 5 10 (.Split 7 9 (.Fresh 10 (.DeadDeg 11)) (.Fresh 7 (.Force 11 9 (.Ham [0, 1, 5, 10, 8, 6, 2, 3, 7, 11, 9, 4])))) (.Fresh 5 (.Force 11 9 (.Force 7 10 (.Ham [0, 1, 5, 11, 9, 6, 2, 3, 7, 10, 8, 4])))))) (.Split 5 9 (.Force 7 10 (.Fresh 7 (.Force 10 5 (.DeadDeg 11)))) (.Force 5 10 (.Fresh 5 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 5, 10, 8, 6, 9, 4])))))) (.Fresh 6 (.Split 5 7 (.Split 5 9 (.Split 7 10 (.Force 11 9 (.Ham [0, 1, 5, 7, 10, 8, 4, 9, 11, 6, 2, 3])) (.Force 7 11 (.Force 10 9 (.Ham [0, 3, 2, 1, 5, 7, 11, 6, 8, 10, 9, 4])))) (.Split 5 10 (.Split 7 9 (.Force 11 9 (.Ham [0, 1, 2, 3, 7, 5, 10, 8, 6, 11, 9, 4])) (.Force 7 11 (.Force 9 10 (.Ham [0, 3, 2, 1, 5, 7, 11, 6, 8, 10, 9, 4])))) (.Force 5 11 (.Split 7 9 (.Force 10 9 (.Ham [0, 1, 2, 3, 7, 5, 11, 6, 8, 10, 9, 4])) (.Force 7 10 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 5, 11, 6, 8, 10, 9, 4]))))))) (.Split 5 9 (.Split 5 10 (.Split 9 7 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 6, 8, 10, 5, 9, 4])) (.Force 7 10 (.Force 7 11 (.Ham [0, 1, 2, 3, 7, 11, 6, 8, 10, 5, 9, 4])))) (.Force 5 11 (.Split 9 7 (.Force 10 7 (.Ham [0, 1, 2, 3, 7, 10, 8, 6, 11, 5, 9, 4])) (.Force 7 10 (.Ham [0, 1, 2, 3, 7, 10, 8, 6, 11, 5, 9, 4]))))) (.Force 5 10 (.Force 5 11 (.Split 10 7 (.Force 9 7 (.Ham [0, 1, 2, 6, 11, 5, 10, 8, 4, 9, 7, 3])) (.Force 7 9 (.Ham [0, 1, 2, 6, 11, 5, 10, 8, 4, 9, 7, 3])))))))))))))
private lemma check_c4_no45_4 : checkCert false 10 [(8, 6), (4, 9), (4, 8), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(8, 5), (4, 7), (4, 6), (4, 5), (3, 5), (2, 4)] c4_no45_4 = true := rfl
private def c4_no45_5 : Cert := (.Split 8 7 (.Fresh 8 (.Split 7 5 (.Split 5 6 (.Split 6 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 6 (.DeadDeg 11))))) (.Split 5 9 (.Split 6 9 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Force 6 10 (.Fresh 6 (.Force 10 9 (.DeadDeg 11))))) (.Split 5 10 (.Split 6 9 (.Split 6 10 (.Fresh 9 (.DeadDeg 11)) (.Fresh 6 (.Force 9 10 (.DeadDeg 11)))) (.Force 6 10 (.Fresh 6 (.DeadDeg 9)))) (.Fresh 5 (.Split 6 9 (.Split 6 10 (.Force 9 11 (.Ham [0, 1, 2, 3, 7, 5, 11, 9, 6, 10, 8, 4])) (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 5, 11, 6, 9, 10, 8, 4])))) (.Force 6 10 (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 5, 11, 6, 2, 3, 7, 8, 10, 9, 4]))))))))) (.Split 7 6 (.Split 5 6 (.Split 5 9 (.Force 10 9 (.Fresh 10 (.DeadDeg 11))) (.Force 9 10 (.Fresh 9 (.Force 10 5 (.DeadDeg 11))))) (.Split 5 9 (.Split 5 10 (.Split 9 6 (.Fresh 10 (.DeadDeg 11)) (.Fresh 9 (.Force 11 6 (.Ham [0, 1, 2, 3, 7, 6, 11, 9, 5, 10, 8, 4])))) (.Fresh 5 (.Force 11 6 (.Force 9 10 (.Ham [0, 1, 2, 3, 7, 6, 11, 5, 9, 10, 8, 4]))))) (.Force 5 10 (.Fresh 5 (.Force 11 6 (.Force 9 10 (.Ham [0, 1, 2, 6, 11, 5, 10, 9, 4, 8, 7, 3]))))))) (.Split 7 9 (.Split 5 6 (.Split 5 9 (.Force 10 6 (.Fresh 10 (.DeadDeg 11))) (.Split 5 10 (.Split 6 9 (.Fresh 10 (.DeadDeg 11)) (.Fresh 6 (.Force 11 9 (.Ham [0, 1, 2, 3, 7, 8, 10, 5, 6, 11, 9, 4])))) (.Fresh 5 (.Force 11 9 (.Force 6 10 (.Ham [0, 1, 2, 3, 7, 8, 10, 6, 5, 11, 9, 4])))))) (.Split 5 9 (.Force 6 10 (.Fresh 6 (.Force 10 5 (.DeadDeg 11)))) (.Force 5 10 (.Fresh 5 (.Force 11 6 (.Ham [0, 1, 2, 6, 11, 5, 10, 8, 4, 9, 7, 3])))))) (.Fresh 7 (.Split 5 6 (.Split 5 9 (.Split 6 10 (.Force 11 9 (.Ham [0, 1, 2, 3, 7, 11, 9, 5, 6, 10, 8, 4])) (.Force 6 11 (.Force 10 9 (.Ham [0, 1, 2, 3, 7, 11, 6, 5, 9, 10, 8, 4])))) (.Split 5 10 (.Split 6 9 (.Force 11 9 (.Ham [0, 1, 2, 3, 7, 11, 9, 6, 5, 10, 8, 4])) (.Force 6 11 (.Force 9 10 (.Ham [0, 1, 5, 10, 9, 4, 8, 7, 11, 6, 2, 3])))) (.Force 5 11 (.Split 6 9 (.Force 10 9 (.Ham [0, 1, 2, 3, 7, 11, 5, 6, 9, 10, 8, 4])) (.Force 6 10 (.Force 9 10 (.Ham [0, 1, 5, 11, 7, 8, 4, 9, 10, 6, 2, 3]))))))) (.Split 5 9 (.Split 5 10 (.Split 9 6 (.Force 11 6 (.Ham [0, 1, 2, 3, 7, 11, 6, 9, 5, 10, 8, 4])) (.Force 6 10 (.Force 6 11 (.Force 9 11 (.Ham [0, 1, 5, 9, 11, 7, 3, 2, 6, 10, 8, 4]))))) (.Force 5 11 (.Split 9 6 (.Force 10 6 (.Ham [0, 1, 2, 3, 7, 11, 5, 9, 6, 10, 8, 4])) (.Force 6 10 (.Ham [0, 1, 2, 6, 10, 8, 4, 9, 5, 11, 7, 3]))))) (.Force 5 10 (.Force 5 11 (.Split 10 6 (.Force 9 6 (.Ham [0, 1, 2, 6, 9, 4, 8, 10, 5, 11, 7, 3])) (.Force 6 9 (.Ham [0, 1, 2, 6, 9, 4, 8, 10, 5, 11, 7, 3])))))))))))) (.Fresh 8 (.Fresh 8 (.Split 10 5 (.Split 10 6 (.Split 5 7 (.Split 6 7 (.DeadDeg 9) (.Split 6 9 (.Force 11 7 (.Ham [0, 1, 5, 10, 8, 11, 7, 3, 2, 6, 9, 4])) (.Force 6 11 (.Force 9 7 (.Ham [0, 1, 5, 10, 8, 11, 6, 2, 3, 7, 9, 4]))))) (.Split 5 9 (.Split 6 7 (.Force 11 7 (.Ham [0, 1, 2, 6, 10, 5, 9, 4, 8, 11, 7, 3])) (.Force 7 9 (.Force 6 11 (.Ham [0, 1, 2, 3, 7, 9, 5, 10, 6, 11, 8, 4])))) (.Force 5 11 (.Split 6 7 (.Force 9 7 (.Ham [0, 1, 2, 6, 10, 5, 11, 8, 4, 9, 7, 3])) (.Force 7 9 (.Ham [0, 1, 2, 6, 10, 5, 11, 8, 4, 9, 7, 3])))))) (.Split 10 7 (.Split 5 6 (.Split 6 7 (.DeadDeg 9) (.Split 6 9 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 8, 10, 5, 6, 9, 4])) (.Force 6 11 (.Force 9 7 (.Ham [0, 1, 5, 10, 7, 9, 4, 8, 11, 6, 2, 3]))))) (.Split 5 9 (.Split 6 7 (.Force 11 6 (.Ham [0, 1, 2, 3, 7, 6, 11, 8, 10, 5, 9, 4])) (.Force 6 9 (.Force 6 11 (.Ham [0, 1, 2, 3, 7, 10, 5, 9, 6, 11, 8, 4])))) (.Force 5 11 (.Split 6 7 (.Force 9 6 (.Ham [0, 1, 2, 6, 9, 4, 8, 11, 5, 10, 7, 3])) (.Force 6 9 (.Ham [0, 1, 2, 6, 9, 4, 8, 11, 5, 10, 7, 3])))))) (.Force 10 9 (.Split 5 6 (.Split 6 7 (.Force 11 7 (.Ham [0, 1, 2, 6, 5, 10, 9, 4, 8, 11, 7, 3])) (.Force 7 9 (.Force 6 11 (.Ham [0, 1, 2, 3, 7, 9, 10, 5, 6, 11, 8, 4])))) (.Split 5 7 (.Split 6 7 (.Force 11 6 (.Ham [0, 1, 2, 6, 11, 8, 4, 9, 10, 5, 7, 3])) (.Force 6 9 (.Force 6 11 (.Ham [0, 1, 2, 3, 7, 5, 10, 8, 11, 6, 9, 4])))) (.Force 5 11 (.Split 6 7 (.Ham [0, 3, 7, 6, 2, 1, 5, 11, 8, 10, 9, 4]) (.Force 6 9 (.Force 6 11 (.DeadDeg 7)))))))))) (.Split 10 6 (.Split 10 7 (.Split 6 5 (.Split 5 7 (.DeadDeg 9) (.Split 5 9 (.Force 11 7 (.Ham [0, 1, 2, 3, 7, 11, 8, 10, 6, 5, 9, 4])) (.Force 5 11 (.Force 9 7 (.Ham [0, 1, 5, 11, 8, 4, 9, 7, 10, 6, 2, 3]))))) (.Split 6 9 (.Split 5 7 (.Force 11 5 (.Ham [0, 1, 2, 3, 7, 5, 11, 8, 10, 6, 9, 4])) (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 2, 3, 7, 10, 6, 9, 5, 11, 8, 4])))) (.Force 6 11 (.Split 5 7 (.Force 9 5 (.Ham [0, 3, 7, 10, 8, 11, 6, 2, 1, 5, 9, 4])) (.Force 5 9 (.Ham [0, 3, 7, 10, 8, 11, 6, 2, 1, 5, 9, 4])))))) (.Force 10 9 (.Split 6 5 (.Split 5 7 (.Force 11 7 (.Ham [0, 1, 5, 6, 2, 3, 7, 11, 8, 10, 9, 4])) (.Force 7 9 (.Force 5 11 (.Ham [0, 1, 2, 3, 7, 9, 10, 6, 5, 11, 8, 4])))) (.Split 6 7 (.Split 5 7 (.Force 11 5 (.Ham [0, 1, 2, 6, 10, 9, 4, 8, 11, 5, 7, 3])) (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 2, 3, 7, 6, 10, 8, 11, 5, 9, 4])))) (.Force 6 11 (.Split 5 7 (.Ham [0, 1, 5, 7, 3, 2, 6, 11, 8, 10, 9, 4]) (.Force 5 9 (.Force 5 11 (.DeadDeg 7))))))))) (.Force 10 7 (.Force 10 9 (.Split 7 5 (.Split 5 6 (.Force 11 6 (.Ham [0, 1, 2, 3, 7, 5, 6, 11, 8, 10, 9, 4])) (.Force 6 9 (.Force 5 11 (.Ham [0, 1, 5, 11, 8, 10, 7, 3, 2, 6, 9, 4])))) (.Split 7 6 (.Split 5 6 (.Force 11 5 (.Ham [0, 1, 2, 3, 7, 6, 5, 11, 8, 10, 9, 4])) (.Force 5 9 (.Force 5 11 (.Ham [0, 1, 5, 11, 8, 4, 9, 10, 7, 6, 2, 3])))) (.Force 7 11 (.Split 5 6 (.Ham [0, 1, 5, 6, 2, 3, 7, 11, 8, 10, 9, 4]) (.Force 5 9 (.Force 5 11 (.DeadDeg 6))))))))))))))
private lemma check_c4_no45_5 : checkCert false 10 [(4, 9), (4, 8), (3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(8, 6), (8, 5), (4, 7), (4, 6), (4, 5), (3, 5), (2, 4)] c4_no45_5 = true := rfl
private def cert_c4_no45 : Cert := (.Split 4 6 (.Split 4 7 c4_no45_0 c4_no45_1) (.Split 4 7 c4_no45_2 (.Fresh 4 (.Fresh 4 (.Split 8 5 c4_no45_3 (.Split 8 6 c4_no45_4 c4_no45_5))))))
private lemma check_c4_no45 : checkCert false 8 [(3, 7), (2, 6), (1, 5), (0, 4), (0, 1), (1, 2), (2, 3), (3, 0)] [(4, 5), (3, 5), (2, 4)] cert_c4_no45 = true := (checkCert_split_step rfl (checkCert_split_step rfl check_c4_no45_0 check_c4_no45_1) (checkCert_split_step rfl check_c4_no45_2 (checkCert_fresh_step rfl (checkCert_fresh_step rfl (checkCert_split_step rfl check_c4_no45_3 (checkCert_split_step rfl check_c4_no45_4 check_c4_no45_5))))))

private lemma check_c4_top :
    checkCert false 4 [(0, 1), (1, 2), (2, 3), (3, 0)] []
      (.Fresh 0 (.Fresh 1 (.Split 2 4 cert_c4_24
        (.Fresh 2 (.Split 3 5 cert_c4_35
          (.Fresh 3 (.Split 4 5 cert_c4_45 cert_c4_no45))))))) = true :=
  checkCert_fresh_step rfl (checkCert_fresh_step rfl (checkCert_split_step rfl check_c4_24
    (checkCert_fresh_step rfl (checkCert_split_step rfl check_c4_35
      (checkCert_fresh_step rfl (checkCert_split_step rfl check_c4_45 check_c4_no45))))))

private theorem solve_12 (G : SimpleGraph (Fin 12)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, G.degree v = 3) (htri : G.CliqueFree 3) :
    TaitColorable G := by
  by_cases hno4 : NoC4 G
  · exact checkCert_sound true cert_noc4 1 [] [] G hconn hdeg htri
      ⟨by omega, fun _ => hno4, fun _ h => by simp at h, fun _ h => by simp at h⟩ check_noc4
  · unfold NoC4 at hno4
    push_neg at hno4
    obtain ⟨a, b, c, d, hac, hbd, hab, hbc, hcd, hda⟩ := hno4
    obtain ⟨e, he0, he1, he2, he3⟩ := perm_four_distinct
      (G.ne_of_adj hab) hac (G.ne_of_adj hda).symm
      (G.ne_of_adj hbc) hbd (G.ne_of_adj hcd)
    apply tait_of_comap e
    refine checkCert_sound false _ 4 [(0, 1), (1, 2), (2, 3), (3, 0)] [] (G.comap e)
      (connected_comap hconn e) (fun v => by rw [degree_comap, hdeg])
      (cliqueFree_comap htri e) ?_ check_c4_top
    refine ⟨by omega, fun h => by simp at h, ?_, fun _ h => by simp at h⟩
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · refine ⟨by omega, by omega, ?_⟩; change G.Adj (e 0) (e 1); rw [he0, he1]; exact hab
    · refine ⟨by omega, by omega, ?_⟩; change G.Adj (e 1) (e 2); rw [he1, he2]; exact hbc
    · refine ⟨by omega, by omega, ?_⟩; change G.Adj (e 2) (e 3); rw [he2, he3]; exact hcd
    · refine ⟨by omega, by omega, ?_⟩; change G.Adj (e 3) (e 0); rw [he3, he0]; exact hda

end OMA_AlonTarsi_N12_Aux

theorem OMA.solution :
    OMA.R_Arxiv_2607_06396_alon_tarsi_short_cycle_cover_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro n hn G _ hconn hdeg htri
  subst hn
  exact OMA_AlonTarsi_N12_Aux.solve_12 G hconn hdeg htri
