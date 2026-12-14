import OMAReductions.R_arxiv_2302_11668_R1

namespace OMA.P_arxiv_2302_11668_R1_H2
open OMA.S_arxiv_2302_11668 OMA.R_arxiv_2302_11668_R1

section PackingHelpers

def maskToFinset (n : ℕ) (m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun v : Fin n => m.testBit v.val)

lemma mem_maskToFinset {n m : ℕ} {v : Fin n} :
    v ∈ maskToFinset n m ↔ m.testBit v.val = true := by
  simp [maskToFinset]

def checkBitCert (n : ℕ) (adj : Fin n → Fin n → Bool) (D : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (0 < D) &&
  decide (7 * D ≤ 3 * (L.map Prod.snd).sum) &&
  L.all (fun p =>
    (List.finRange n).all (fun v =>
      p.1.testBit v.val || (List.finRange n).any (fun u => p.1.testBit u.val && adj u v))) &&
  (List.finRange n).all (fun v =>
    decide ((L.map (fun p => if p.1.testBit v.val then p.2 else 0)).sum ≤ D))

lemma fdn_bddAbove {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) :
    BddAbove {t : ℝ | ∃ w : Finset V → ℝ, (∀ S, 0 ≤ w S) ∧ (∀ S, ¬ IsDominating G S → w S = 0) ∧
      (∀ v, ∑ S : Finset V, (if v ∈ S then w S else 0) ≤ 1) ∧ t = ∑ S : Finset V, w S} := by
  refine ⟨(Fintype.card V : ℝ), ?_⟩
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  have h1 : ∀ S : Finset V, w S ≤ ∑ v : V, (if v ∈ S then w S else 0) := by
    intro S
    by_cases hS : IsDominating G S
    · obtain ⟨v₀⟩ := ‹Nonempty V›
      have hne : S.Nonempty := by
        rcases hS v₀ with h | ⟨u, hu, _⟩
        · exact ⟨v₀, h⟩
        · exact ⟨u, hu⟩
      obtain ⟨u, hu⟩ := hne
      calc w S = (if u ∈ S then w S else 0) := by simp [hu]
        _ ≤ ∑ v : V, (if v ∈ S then w S else 0) :=
          Finset.single_le_sum (f := fun v => if v ∈ S then w S else 0)
            (fun v _ => by by_cases hv : v ∈ S <;> simp [hv, hw0 S]) (Finset.mem_univ u)
    · rw [hwd S hS]
      exact Finset.sum_nonneg (fun v _ => by split_ifs <;> simp)
  calc ∑ S : Finset V, w S
      ≤ ∑ S : Finset V, ∑ v : V, (if v ∈ S then w S else 0) := Finset.sum_le_sum (fun S _ => h1 S)
    _ = ∑ v : V, ∑ S : Finset V, (if v ∈ S then w S else 0) := Finset.sum_comm
    _ ≤ ∑ _v : V, (1 : ℝ) := Finset.sum_le_sum (fun v _ => hcov v)
    _ = (Fintype.card V : ℝ) := by simp

lemma sum_list_ite_eq {α : Type*} [Fintype α] [DecidableEq α] (L : List (α × ℝ)) (f : α → ℝ) :
    ∑ S : α, f S * (L.map (fun p => if p.1 = S then p.2 else 0)).sum =
      (L.map (fun p => f p.1 * p.2)).sum := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib, ih]
    congr 1
    have : ∀ S : α, f S * (if hd.1 = S then hd.2 else 0) = if S = hd.1 then f hd.1 * hd.2 else 0 := by
      intro S
      by_cases h : S = hd.1
      · subst h; simp
      · have h' : hd.1 ≠ S := Ne.symm h
        simp [h, h']
    simp [this]

lemma fdn_ge_of_bitCert {n : ℕ} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (D : ℕ) (L : List (ℕ × ℕ))
    (hcert : checkBitCert n (fun u v => decide (G.Adj u v)) D L = true) :
    (7 : ℝ) / 3 ≤ fdn G := by
  simp only [checkBitCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.any_eq_true, Bool.or_eq_true] at hcert
  obtain ⟨⟨⟨hD, hval⟩, hdom⟩, hcov⟩ := hcert
  have hDpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  let LR : List (Finset (Fin n) × ℝ) := L.map (fun p => (maskToFinset n p.1, (p.2 : ℝ) / (D : ℝ)))
  let w : Finset (Fin n) → ℝ := fun S => (LR.map (fun p => if p.1 = S then p.2 else 0)).sum
  have hw0 : ∀ S, 0 ≤ w S := by
    intro S
    apply List.sum_nonneg
    intro x hx
    simp only [LR, List.mem_map] at hx
    rcases hx with ⟨⟨S', r⟩, ⟨⟨m, c⟩, _, hpair⟩, rfl⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl
  have hwd : ∀ S, ¬ IsDominating G S → w S = 0 := by
    intro S hS
    apply List.sum_eq_zero
    intro x hx
    simp only [LR, List.mem_map] at hx
    rcases hx with ⟨⟨S', r⟩, ⟨⟨m, c⟩, hmem, hpair⟩, rfl⟩
    simp only [Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩
    split_ifs with heq
    · exfalso
      apply hS
      rw [← heq]
      intro v
      have hv := hdom (m, c) hmem v (List.mem_finRange v)
      rcases hv with hm | ⟨u, _, hmu, hadj⟩
      · exact Or.inl (mem_maskToFinset.2 hm)
      · exact Or.inr ⟨u, mem_maskToFinset.2 hmu, hadj⟩
    · rfl
  have hcov' : ∀ v : Fin n, ∑ S : Finset (Fin n), (if v ∈ S then w S else 0) ≤ 1 := by
    intro v
    have hrew : ∑ S : Finset (Fin n), (if v ∈ S then w S else 0) =
        ∑ S : Finset (Fin n), (if v ∈ S then (1 : ℝ) else 0) * w S := by
      congr 1; ext S; split_ifs <;> simp
    rw [hrew, sum_list_ite_eq]
    have hmap : (LR.map (fun p => (if v ∈ p.1 then (1 : ℝ) else 0) * p.2)).sum =
        (((L.map (fun p => if p.1.testBit v.val then p.2 else (0 : ℕ))).sum : ℕ) : ℝ) / (D : ℝ) := by
      rw [List.map_map]
      have : ∀ (K : List (ℕ × ℕ)),
          (K.map (fun p => (if v ∈ maskToFinset n p.1 then (1 : ℝ) else 0) * ((p.2 : ℝ) / (D : ℝ)))).sum =
          (((K.map (fun p => if p.1.testBit v.val then p.2 else (0 : ℕ))).sum : ℕ) : ℝ) / (D : ℝ) := by
        intro K
        induction K with
        | nil => simp
        | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, add_div]
          congr 1
          by_cases hb : hd.1.testBit v.val = true
          · simp [mem_maskToFinset, hb]
          · simp [mem_maskToFinset, hb]
      exact this L
    rw [hmap, div_le_one hDpos]
    have hcov_nat : (L.map (fun p => if p.1.testBit v.val then p.2 else (0 : ℕ))).sum ≤ D :=
      hcov v (List.mem_finRange v)
    exact (Nat.cast_le (α := ℝ)).2 hcov_nat
  have hsum : ∑ S : Finset (Fin n), w S = ((L.map Prod.snd).sum : ℝ) / (D : ℝ) := by
    have hrew : ∑ S : Finset (Fin n), w S = ∑ S : Finset (Fin n), (1 : ℝ) * w S := by simp
    rw [hrew, sum_list_ite_eq]
    have : ∀ (K : List (ℕ × ℕ)),
        ((K.map (fun p => (maskToFinset n p.1, (p.2 : ℝ) / (D : ℝ)))).map (fun p => (1 : ℝ) * p.2)).sum =
        ((K.map Prod.snd).sum : ℝ) / (D : ℝ) := by
      intro K
      induction K with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
        rw [ih, one_mul]
    exact this L
  have hge : (7 : ℝ) / 3 ≤ ∑ S : Finset (Fin n), w S := by
    rw [hsum, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hDpos]
    have hvalR : (7 : ℝ) * (D : ℝ) ≤ 3 * ((L.map Prod.snd).sum : ℝ) := by exact_mod_cast hval
    linarith
  exact hge.trans (le_csSup (fdn_bddAbove G) ⟨w, hw0, hwd, hcov', rfl⟩)

lemma fdn_le_of_comap {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    [Nonempty W] (G : SimpleGraph W) (e : V ≃ W) :
    fdn (G.comap e) ≤ fdn G := by
  apply csSup_le (fdn_set_nonempty (G.comap e))
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  let f : Finset V ≃ Finset W := Equiv.finsetCongr e
  let w' : Finset W → ℝ := fun S => w (f.symm S)
  have hdom_iff : ∀ S : Finset W, IsDominating G S ↔ IsDominating (G.comap e) (f.symm S) := by
    intro S
    constructor
    · intro hS v
      rcases hS (e v) with hv | ⟨u, hu, huv⟩
      · left; simpa [f] using hv
      · right
        refine ⟨e.symm u, ?_, by simpa using huv⟩
        simpa [f] using hu
    · intro hS u
      rcases hS (e.symm u) with hv | ⟨v, hv, hvu⟩
      · left; simpa [f] using hv
      · right
        refine ⟨e v, ?_, by simpa using hvu⟩
        simpa [f] using hv
  have hsum : ∑ S : Finset W, w' S = ∑ S : Finset V, w S := by
    simpa [w'] using Equiv.sum_comp f.symm w
  refine le_csSup (fdn_bddAbove G) ⟨w', fun S => hw0 _, fun S hS => hwd _ (mt (hdom_iff S).2 hS), ?_, hsum.symm⟩
  intro u
  have hcov_u := hcov (e.symm u)
  have hrew : ∑ S : Finset W, (if u ∈ S then w' S else 0) =
      ∑ S : Finset V, (if e.symm u ∈ S then w S else 0) := by
    refine Fintype.sum_equiv f.symm _ _ (fun S => ?_)
    have : u ∈ S ↔ e.symm u ∈ f.symm S := by
      simp [f]
    simp [w', this]
  rw [hrew]
  exact hcov_u

lemma fdn_mono {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] {H G : SimpleGraph V}
    (hle : H ≤ G) : fdn H ≤ fdn G := by
  apply csSup_le (fdn_set_nonempty H)
  rintro t ⟨w, hw0, hwd, hcov, rfl⟩
  refine le_csSup (fdn_bddAbove G) ⟨w, hw0, ?_, hcov, rfl⟩
  intro S hS
  apply hwd S
  intro hH
  apply hS
  intro v
  rcases hH v with hv | ⟨u, hu, huv⟩
  · exact Or.inl hv
  · exact Or.inr ⟨u, hu, hle huv⟩

end PackingHelpers

section Structural

variable {n : ℕ}

lemma comap_connected {V W : Type} (G : SimpleGraph W) (e : V ≃ W) (hG : G.Connected) :
    (G.comap e).Connected := by
  haveI : Nonempty V := ⟨e.symm hG.nonempty.some⟩
  have hreach : ∀ {a b : W} (_ : G.Walk a b), (G.comap e).Reachable (e.symm a) (e.symm b) := by
    intro a b p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj _ ih =>
      exact SimpleGraph.Adj.reachable (by simpa using hadj) |>.trans ih
  refine ⟨fun u v => ?_⟩
  obtain ⟨p⟩ := hG (e u) (e v)
  simpa using hreach p

end Structural

section SmallN

lemma h2_n3 (G : SimpleGraph (Fin 3)) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) : (7 : ℝ) / 3 ≤ fdn G := by
  have hK3 : ∀ u v : Fin 3, u ≠ v → G.Adj u v := by
    intro u v huv
    have hcard : (G.neighborFinset u).card = 2 := by
      have h1 := hdeg u
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
      have h2 : G.neighborFinset u ⊆ Finset.univ.erase u := by
        intro w hw
        rw [Finset.mem_erase]
        exact ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).1 hw)).symm, Finset.mem_univ w⟩
      have h3 := Finset.card_le_card h2
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin] at h3
      omega
    have heq : G.neighborFinset u = Finset.univ.erase u := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        rw [Finset.mem_erase]
        exact ⟨(G.ne_of_adj ((G.mem_neighborFinset u w).1 hw)).symm, Finset.mem_univ w⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin, hcard]
    have hv : v ∈ G.neighborFinset u := by
      rw [heq, Finset.mem_erase]
      exact ⟨huv.symm, Finset.mem_univ v⟩
    exact (G.mem_neighborFinset u v).1 hv
  have hcert : checkBitCert 3 (fun u v => decide (G.Adj u v)) 1 [(1, 1), (2, 1), (4, 1)] = true := by
    have hfun : (fun u v : Fin 3 => decide (G.Adj u v)) = (fun u v : Fin 3 => decide (u ≠ v)) := by
      funext u v
      by_cases h : u = v
      · subst h; simp [G.loopless]
      · simp [h, hK3 u v h]
    rw [hfun]
    decide
  exact fdn_ge_of_bitCert G 1 [(1, 1), (2, 1), (4, 1)] hcert

lemma h2_n4 (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v) (hnot2 : ¬ ∀ v, G.degree v = 2) :
    (7 : ℝ) / 3 ≤ fdn G := by
  have hex : ∃ v₀ : Fin 4, G.degree v₀ = 3 := by
    by_contra hall
    push Not at hall
    apply hnot2
    intro v
    have h1 := hdeg v
    have h2 : G.degree v ≤ 3 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
        intro w hw
        exact Finset.mem_erase.2 ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).1 hw)).symm, Finset.mem_univ w⟩
      have := Finset.card_le_card hsub
      simp at this
      exact this
    have h3 := hall v
    omega
  obtain ⟨v₀, hv₀⟩ := hex
  let e : Fin 4 ≃ Fin 4 := Equiv.swap 0 v₀
  suffices h : (7 : ℝ) / 3 ≤ fdn (G.comap e) by exact h.trans (fdn_le_of_comap G e)
  set G' := G.comap e
  have hdeg' : ∀ v : Fin 4, G'.degree v = G.degree (e v) := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
    · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu
    · intro a _ b _ hab; exact e.injective hab
    · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
      refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
      rw [SimpleGraph.mem_neighborFinset]; simpa [G'] using hu
  have h0all : ∀ v : Fin 4, v ≠ 0 → G'.Adj 0 v := by
    have hcard : (G'.neighborFinset 0).card = 3 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg' 0, show e 0 = v₀ from Equiv.swap_apply_left 0 v₀]
      exact hv₀
    have heq : G'.neighborFinset 0 = Finset.univ.erase 0 := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        exact Finset.mem_erase.2 ⟨(G'.ne_of_adj ((G'.mem_neighborFinset 0 w).1 hw)).symm, Finset.mem_univ w⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin, hcard]
    intro v hv
    have : v ∈ G'.neighborFinset 0 := by rw [heq]; exact Finset.mem_erase.2 ⟨hv, Finset.mem_univ v⟩
    exact (G'.mem_neighborFinset 0 v).1 this
  have hdeg1 : 2 ≤ G'.degree 1 := by rw [hdeg']; exact hdeg _
  have hdeg2 : 2 ≤ G'.degree 2 := by rw [hdeg']; exact hdeg _
  have hdeg3 : 2 ≤ G'.degree 3 := by rw [hdeg']; exact hdeg _
  have h12_or_13 : G'.Adj 1 2 ∨ G'.Adj 1 3 := by
    by_contra h
    push Not at h
    have hsub : G'.neighborFinset 1 ⊆ {0} := by
      intro w hw
      have hadj := (G'.mem_neighborFinset 1 w).1 hw
      fin_cases w
      · simp
      · exact absurd rfl (G'.ne_of_adj hadj)
      · exact absurd hadj h.1
      · exact absurd hadj h.2
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    simp at this; omega
  have h21_or_23 : G'.Adj 2 1 ∨ G'.Adj 2 3 := by
    by_contra h
    push Not at h
    have hsub : G'.neighborFinset 2 ⊆ {0} := by
      intro w hw
      have hadj := (G'.mem_neighborFinset 2 w).1 hw
      fin_cases w
      · simp
      · exact absurd hadj h.1
      · exact absurd rfl (G'.ne_of_adj hadj)
      · exact absurd hadj h.2
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    simp at this; omega
  have h31_or_32 : G'.Adj 3 1 ∨ G'.Adj 3 2 := by
    by_contra h
    push Not at h
    have hsub : G'.neighborFinset 3 ⊆ {0} := by
      intro w hw
      have hadj := (G'.mem_neighborFinset 3 w).1 hw
      fin_cases w
      · simp
      · exact absurd hadj h.1
      · exact absurd hadj h.2
      · exact absurd rfl (G'.ne_of_adj hadj)
    have := Finset.card_le_card hsub
    rw [SimpleGraph.card_neighborFinset_eq_degree] at this
    simp at this; omega
  -- At least one of 1, 2, 3 is adjacent to both others!
  have hpair : (G'.Adj 1 2 ∧ G'.Adj 1 3) ∨ (G'.Adj 2 1 ∧ G'.Adj 2 3) ∨ (G'.Adj 3 1 ∧ G'.Adj 3 2) := by
    rcases h12_or_13 with h12 | h13 <;> rcases h21_or_23 with h21 | h23 <;> rcases h31_or_32 with h31 | h32
    · exact Or.inl ⟨h12, h31.symm⟩
    · exact Or.inr (Or.inl ⟨h21, h32.symm⟩)
    · exact Or.inl ⟨h12, h31.symm⟩
    · exact Or.inr (Or.inl ⟨h12.symm, h23⟩)
    · exact Or.inl ⟨h21.symm, h13⟩
    · exact Or.inr (Or.inr ⟨h13.symm, h32⟩)
    · exact Or.inr (Or.inr ⟨h13.symm, h23.symm⟩)
    · exact Or.inr (Or.inr ⟨h13.symm, h23.symm⟩)
  -- Each of the 3 cases has 3 pairwise disjoint dominating sets!
  rcases hpair with ⟨h12, h13⟩ | ⟨h21, h23⟩ | ⟨h31, h32⟩
  · -- {0}, {1}, {2, 3}
    apply fdn_ge_of_bitCert G' 1 [(1, 1), (2, 1), (12, 1)]
    simp only [checkBitCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, by decide⟩
    intro p hp v _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases v
    · left; decide
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 1 (by decide)⟩
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 2 (by decide)⟩
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 3 (by decide)⟩
    · right; exact ⟨1, List.mem_finRange 1, by decide, (h0all 1 (by decide)).symm⟩
    · left; decide
    · right; exact ⟨1, List.mem_finRange 1, by decide, h12⟩
    · right; exact ⟨1, List.mem_finRange 1, by decide, h13⟩
    · right; exact ⟨2, List.mem_finRange 2, by decide, (h0all 2 (by decide)).symm⟩
    · right; exact ⟨2, List.mem_finRange 2, by decide, h12.symm⟩
    · left; decide
    · left; decide
  · -- {0}, {2}, {1, 3}
    apply fdn_ge_of_bitCert G' 1 [(1, 1), (4, 1), (10, 1)]
    simp only [checkBitCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, by decide⟩
    intro p hp v _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases v
    · left; decide
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 1 (by decide)⟩
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 2 (by decide)⟩
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 3 (by decide)⟩
    · right; exact ⟨2, List.mem_finRange 2, by decide, (h0all 2 (by decide)).symm⟩
    · right; exact ⟨2, List.mem_finRange 2, by decide, h21⟩
    · left; decide
    · right; exact ⟨2, List.mem_finRange 2, by decide, h23⟩
    · right; exact ⟨1, List.mem_finRange 1, by decide, (h0all 1 (by decide)).symm⟩
    · left; decide
    · right; exact ⟨1, List.mem_finRange 1, by decide, h21.symm⟩
    · left; decide
  · -- {0}, {3}, {1, 2}
    apply fdn_ge_of_bitCert G' 1 [(1, 1), (8, 1), (6, 1)]
    simp only [checkBitCert, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true, Bool.or_eq_true]
    refine ⟨⟨⟨by decide, by decide⟩, ?_⟩, by decide⟩
    intro p hp v _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl <;> fin_cases v
    · left; decide
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 1 (by decide)⟩
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 2 (by decide)⟩
    · right; exact ⟨0, List.mem_finRange 0, by decide, h0all 3 (by decide)⟩
    · right; exact ⟨3, List.mem_finRange 3, by decide, (h0all 3 (by decide)).symm⟩
    · right; exact ⟨3, List.mem_finRange 3, by decide, h31⟩
    · right; exact ⟨3, List.mem_finRange 3, by decide, h32⟩
    · left; decide
    · right; exact ⟨1, List.mem_finRange 1, by decide, (h0all 1 (by decide)).symm⟩
    · left; decide
    · left; decide
    · right; exact ⟨1, List.mem_finRange 1, by decide, h31.symm⟩

end SmallN

section MinimalReduction

lemma deleteEdge_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {a b : V} (hab : G.Adj a b) :
    let G' := G.deleteEdges {s(a, b)}
    (∀ w, w ≠ a → w ≠ b → G'.degree w = G.degree w) ∧
    G'.degree a = G.degree a - 1 ∧
    G'.degree b = G.degree b - 1 := by
  classical
  intro G'
  have hnb : ∀ w, G'.neighborFinset w =
      if w = a then (G.neighborFinset a).erase b
      else if w = b then (G.neighborFinset b).erase a
      else G.neighborFinset w := by
    intro w
    ext x
    by_cases hwa : w = a
    · subst hwa
      simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Sym2.eq_iff,
        G.ne_of_adj hab]
      tauto
    · by_cases hwb : w = b
      · subst hwb
        simp [G', SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Sym2.eq_iff,
          (G.ne_of_adj hab).symm]
        tauto
      · simp [G', hwa, hwb, SimpleGraph.mem_neighborFinset, SimpleGraph.deleteEdges_adj, Sym2.eq_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro w hwa hwb
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnb w]
    simp [hwa, hwb]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnb a]
    simp [Finset.card_erase_of_mem ((G.mem_neighborFinset a b).2 hab)]
  · rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree, hnb b]
    have hba : b ≠ a := (G.ne_of_adj hab).symm
    simp [hba, Finset.card_erase_of_mem ((G.mem_neighborFinset b a).2 hab.symm)]

lemma bridge_split {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) {a b : V} (hab : G.Adj a b)
    (hdisc : ¬ (G.deleteEdges {s(a, b)}).Connected) :
    let G' := G.deleteEdges {s(a, b)}
    let A := Finset.univ.filter (fun v => G'.Reachable a v)
    a ∈ A ∧ b ∉ A ∧
    (∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = a ∧ y = b) ∧
    (∀ x ∉ A, ∀ y ∈ A, G.Adj x y → x = b ∧ y = a) := by
  classical
  intro G' A
  have ha : a ∈ A := by simp [A]
  have hnab : ¬ G'.Reachable a b := by
    intro hr
    apply hdisc
    haveI : Nonempty V := hconn.nonempty
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := hconn u v
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy _ ih =>
      have hstep : (G.deleteEdges {s(a, b)}).Reachable x y := by
        by_cases h : s(x, y) = s(a, b)
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hr
          · exact hr.symm
        · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.deleteEdges_adj, hxy, h])
      exact hstep.trans ih
  have hb : b ∉ A := by simpa [A] using hnab
  have hcut1 : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = a ∧ y = b := by
    intro x hx y hy hxy
    by_contra hne
    have hnot : s(x, y) ≠ s(a, b) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne ⟨rfl, rfl⟩
      · exact hb hx
    have hadj' : G'.Adj x y := by simp [G', SimpleGraph.deleteEdges_adj, hxy, hnot]
    have hax : G'.Reachable a x := (Finset.mem_filter.1 hx).2
    have hay : G'.Reachable a y := hax.trans hadj'.reachable
    exact hy (Finset.mem_filter.2 ⟨Finset.mem_univ _, hay⟩)
  refine ⟨ha, hb, hcut1, fun x hx y hy hxy => ?_⟩
  have ⟨h1, h2⟩ := hcut1 y hy x hx hxy.symm
  exact ⟨h2, h1⟩

lemma forest_deg_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (T : Finset V)
    (hbr : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ¬ (G.deleteEdges {s(u, v)}).Connected) :
    ∀ U : Finset V, U ⊆ T → U.Nonempty →
      ∑ u ∈ U, (G.neighborFinset u ∩ U).card ≤ 2 * (U.card - 1) := by
  classical
  intro U
  induction hcard : U.card using Nat.strong_induction_on generalizing U with
  | h k ih =>
    intro hUT hne
    by_cases hedge : ∃ u ∈ U, ∃ v ∈ U, G.Adj u v
    · obtain ⟨u, huU, v, hvU, huv⟩ := hedge
      have hdisc := hbr u (hUT huU) v (hUT hvU) huv
      obtain ⟨huA, hvA, hcut1, hcut2⟩ := bridge_split G hconn huv hdisc
      set G' := G.deleteEdges {s(u, v)}
      set A := Finset.univ.filter (fun x => G'.Reachable u x)
      set U₁ := U ∩ A
      set U₂ := U \ A
      have hU₁ne : U₁.Nonempty := ⟨u, Finset.mem_inter.2 ⟨huU, huA⟩⟩
      have hU₂ne : U₂.Nonempty := ⟨v, Finset.mem_sdiff.2 ⟨hvU, hvA⟩⟩
      have hdisj : Disjoint U₁ U₂ := Finset.disjoint_left.2 fun x hx1 hx2 =>
        (Finset.mem_sdiff.1 hx2).2 (Finset.mem_inter.1 hx1).2
      have hunion : U₁ ∪ U₂ = U := by
        ext x; simp only [U₁, U₂, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      have hsumcard : U₁.card + U₂.card = U.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hlt1 : U₁.card < k := by
        have := hU₂ne.card_pos; omega
      have hlt2 : U₂.card < k := by
        have := hU₁ne.card_pos; omega
      have ih1 := ih U₁.card hlt1 U₁ rfl (Finset.inter_subset_left.trans hUT) hU₁ne
      have ih2 := ih U₂.card hlt2 U₂ rfl (Finset.sdiff_subset.trans hUT) hU₂ne
      have hsplit : ∀ x ∈ U, (G.neighborFinset x ∩ U).card =
          (G.neighborFinset x ∩ U₁).card + (G.neighborFinset x ∩ U₂).card := by
        intro x _
        rw [← Finset.card_union_of_disjoint]
        · rw [← Finset.inter_union_distrib_left, hunion]
        · exact Finset.disjoint_left.2 fun y hy1 hy2 =>
            Finset.disjoint_left.1 hdisj (Finset.mem_inter.1 hy1).2 (Finset.mem_inter.1 hy2).2
      have hcross1 : ∑ x ∈ U₁, (G.neighborFinset x ∩ U₂).card = 1 := by
        have h1 : ∀ x ∈ U₁, (G.neighborFinset x ∩ U₂).card = if x = u then 1 else 0 := by
          intro x hx
          have hxA : x ∈ A := (Finset.mem_inter.1 hx).2
          by_cases hxu : x = u
          · rw [hxu, if_pos rfl]
            have heq : G.neighborFinset u ∩ U₂ = {v} := by
              ext y; simp only [U₂, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
                Finset.mem_singleton]
              constructor
              · rintro ⟨huy, _, hyA⟩; exact (hcut1 u huA y hyA huy).2
              · rintro rfl; exact ⟨huv, hvU, hvA⟩
            rw [heq]; simp
          · simp only [hxu, ↓reduceIte, Finset.card_eq_zero]
            ext y; simp only [U₂, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_sdiff,
              Finset.notMem_empty, iff_false, not_and]
            intro hxy _ hyA
            exact hxu (hcut1 x hxA y hyA hxy).1
        rw [Finset.sum_congr rfl h1]
        simp [U₁, Finset.mem_inter.2 ⟨huU, huA⟩]
      have hcross2 : ∑ x ∈ U₂, (G.neighborFinset x ∩ U₁).card = 1 := by
        have h2 : ∀ x ∈ U₂, (G.neighborFinset x ∩ U₁).card = if x = v then 1 else 0 := by
          intro x hx
          have hxA : x ∉ A := (Finset.mem_sdiff.1 hx).2
          by_cases hxv : x = v
          · rw [hxv, if_pos rfl]
            have heq : G.neighborFinset v ∩ U₁ = {u} := by
              ext y; simp only [U₁, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
                Finset.mem_singleton]
              constructor
              · rintro ⟨hvy, _, hyA⟩; exact (hcut2 v hvA y hyA hvy).2
              · rintro rfl; exact ⟨huv.symm, huU, huA⟩
            rw [heq]; simp
          · simp only [hxv, ↓reduceIte, Finset.card_eq_zero]
            ext y; simp only [U₁, Finset.mem_inter, SimpleGraph.mem_neighborFinset,
              Finset.notMem_empty, iff_false, not_and]
            intro hxy _ hyA
            exact hxv (hcut2 x hxA y hyA hxy).1
        rw [Finset.sum_congr rfl h2]
        simp [U₂, Finset.mem_sdiff.2 ⟨hvU, hvA⟩]
      have hU_sum : ∑ x ∈ U, (G.neighborFinset x ∩ U).card =
          (∑ x ∈ U₁, (G.neighborFinset x ∩ U).card) + (∑ x ∈ U₂, (G.neighborFinset x ∩ U).card) := by
        rw [← Finset.sum_union hdisj, hunion]
      rw [hU_sum,
          Finset.sum_congr rfl (fun x hx => hsplit x (hunion ▸ Finset.mem_union_left _ hx)),
          Finset.sum_congr rfl (fun x hx => hsplit x (hunion ▸ Finset.mem_union_right _ hx)),
          Finset.sum_add_distrib, Finset.sum_add_distrib, hcross1, hcross2]
      have hpos1 := hU₁ne.card_pos
      have hpos2 := hU₂ne.card_pos
      omega
    · push Not at hedge
      have h0 : ∑ u ∈ U, (G.neighborFinset u ∩ U).card = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finset.card_eq_zero]
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro huv hv
        exact hedge u hu v hv huv
      omega

lemma bipartite_deg_sum {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    ∑ u ∈ A, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, (G.neighborFinset v ∩ A).card := by
  have h1 : ∀ u, (G.neighborFinset u ∩ B).card = ∑ v ∈ B, if G.Adj u v then 1 else 0 := by
    intro u
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v, (G.neighborFinset v ∩ A).card = ∑ u ∈ A, if G.Adj u v then 1 else 0 := by
    intro v
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm, and_comm]
  simp_rw [h1, h2]
  exact Finset.sum_comm

lemma cut_side_size {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v)
    (hmin : ∀ u v, G.Adj u v →
      ¬ ((G.deleteEdges {s(u, v)}).Connected ∧ ∀ w, 2 ≤ (G.deleteEdges {s(u, v)}).degree w))
    (X : Finset V) (x₀ y₀ : V) (hx₀ : x₀ ∈ X) (hy₀ : y₀ ∉ X) (hxy₀ : G.Adj x₀ y₀)
    (hcut : ∀ x ∈ X, ∀ y ∉ X, G.Adj x y → x = x₀ ∧ y = y₀)
    (hx₀T : 3 ≤ G.degree x₀) :
    let T := Finset.univ.filter (fun v => 3 ≤ G.degree v)
    3 ≤ X.card ∧ (2 ≤ (X ∩ T).card → 5 ≤ X.card) := by
  classical
  intro T
  set S := Finset.univ.filter (fun v => G.degree v = 2)
  set XT := X ∩ T
  set XS := X ∩ S
  have hbr : ∀ u ∈ T, ∀ v ∈ T, G.Adj u v → ¬ (G.deleteEdges {s(u, v)}).Connected := by
    intro u hu v hv huv hc
    apply hmin u v huv
    refine ⟨hc, ?_⟩
    obtain ⟨hother, ha, hb⟩ := deleteEdge_degree G huv
    have hu3 : 3 ≤ G.degree u := (Finset.mem_filter.1 hu).2
    have hv3 : 3 ≤ G.degree v := (Finset.mem_filter.1 hv).2
    intro w
    by_cases hwu : w = u
    · subst hwu; omega
    · by_cases hwv : w = v
      · subst hwv; omega
      · rw [hother w hwu hwv]; exact hdeg w
  have hpart : XT ∪ XS = X ∧ Disjoint XT XS := by
    constructor
    · ext v; simp only [XT, XS, T, S, Finset.mem_union, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and]
      have := hdeg v
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; by_cases h3 : 3 ≤ G.degree v
        · exact Or.inl ⟨hv, h3⟩
        · exact Or.inr ⟨hv, by omega⟩
    · exact Finset.disjoint_left.2 fun v h1 h2 => by
        have h3 := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
        have h4 := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).2).2
        omega
  have hXcard : XT.card + XS.card = X.card := by
    rw [← Finset.card_union_of_disjoint hpart.2, hpart.1]
  have hout : ∀ u ∈ X, (G.neighborFinset u \ X).card = if u = x₀ then 1 else 0 := by
    intro u hu
    by_cases hux : u = x₀
    · rw [hux, if_pos rfl]
      have heq : G.neighborFinset x₀ \ X = {y₀} := by
        ext y; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hxy, hy⟩; exact (hcut x₀ hx₀ y hy hxy).2
        · rintro rfl; exact ⟨hxy₀, hy₀⟩
      rw [heq]; simp
    · simp only [hux, ↓reduceIte, Finset.card_eq_zero]
      ext y; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
        iff_false, not_and]
      intro huy hy
      exact hux (hcut u hu y hy huy).1
  have hdeg_split : ∀ u ∈ X, G.degree u =
      (G.neighborFinset u ∩ XT).card + (G.neighborFinset u ∩ XS).card + (if u = x₀ then 1 else 0) := by
    intro u hu
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← hout u hu]
    have h1 : (G.neighborFinset u ∩ X).card + (G.neighborFinset u \ X).card = (G.neighborFinset u).card :=
      Finset.card_inter_add_card_sdiff _ _
    have h2 : (G.neighborFinset u ∩ XT).card + (G.neighborFinset u ∩ XS).card =
        (G.neighborFinset u ∩ X).card := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.inter_union_distrib_left, hpart.1]
      · exact Finset.disjoint_left.2 fun y hy1 hy2 =>
          Finset.disjoint_left.1 hpart.2 (Finset.mem_inter.1 hy1).2 (Finset.mem_inter.1 hy2).2
    omega
  have hXge3 : 3 ≤ X.card := by
    have h1 : (G.neighborFinset x₀ ∩ X).card + (G.neighborFinset x₀ \ X).card = G.degree x₀ := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      exact Finset.card_inter_add_card_sdiff _ _
    rw [hout x₀ hx₀, if_pos rfl] at h1
    have hsub : insert x₀ (G.neighborFinset x₀ ∩ X) ⊆ X := by
      intro v hv
      rcases Finset.mem_insert.1 hv with rfl | hv'
      · exact hx₀
      · exact (Finset.mem_inter.1 hv').2
    have hnotmem : x₀ ∉ G.neighborFinset x₀ ∩ X := by
      simp [SimpleGraph.mem_neighborFinset, G.loopless]
    have := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnotmem] at this
    omega
  refine ⟨hXge3, fun hXT2 => ?_⟩
  have hxs_bound : ∑ u ∈ XT, (G.neighborFinset u ∩ XS).card ≤ 2 * XS.card := by
    rw [bipartite_deg_sum]
    calc ∑ v ∈ XS, (G.neighborFinset v ∩ XT).card
        ≤ ∑ v ∈ XS, G.degree v := Finset.sum_le_sum fun v _ => by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card Finset.inter_subset_left
      _ = ∑ _v ∈ XS, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 (Finset.mem_inter.1 hv).2).2
      _ = 2 * XS.card := by simp [mul_comm]
  have hsum_xt : 3 * XT.card ≤
      (∑ u ∈ XT, (G.neighborFinset u ∩ XT).card) + (∑ u ∈ XT, (G.neighborFinset u ∩ XS).card) + 1 := by
    have hge : 3 * XT.card ≤ ∑ u ∈ XT, G.degree u := by
      calc 3 * XT.card = ∑ _u ∈ XT, 3 := by simp [mul_comm]
        _ ≤ ∑ u ∈ XT, G.degree u := Finset.sum_le_sum fun u hu =>
          (Finset.mem_filter.1 (Finset.mem_inter.1 hu).2).2
    have heq : ∑ u ∈ XT, G.degree u =
        (∑ u ∈ XT, (G.neighborFinset u ∩ XT).card) + (∑ u ∈ XT, (G.neighborFinset u ∩ XS).card) +
        ∑ u ∈ XT, (if u = x₀ then 1 else 0) := by
      rw [Finset.sum_congr rfl fun u hu => hdeg_split u (Finset.mem_inter.1 hu).1,
        Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hx₀XT : x₀ ∈ XT := Finset.mem_inter.2 ⟨hx₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀T⟩⟩
    have h1 : ∑ u ∈ XT, (if u = x₀ then 1 else 0) = 1 := by simp [hx₀XT]
    omega
  by_cases hXT3 : 3 ≤ XT.card
  · have hfor := forest_deg_sum G hconn T hbr XT Finset.inter_subset_right
      (Finset.card_pos.1 (by omega))
    omega
  · have hXT_eq2 : XT.card = 2 := by omega
    have hx₀XT : x₀ ∈ XT := Finset.mem_inter.2 ⟨hx₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀T⟩⟩
    obtain ⟨y, hyXT, hyne⟩ : ∃ y ∈ XT, y ≠ x₀ := by
      have hpos : 0 < (XT.erase x₀).card := by rw [Finset.card_erase_of_mem hx₀XT]; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
      exact ⟨y, Finset.mem_of_mem_erase hy, Finset.ne_of_mem_erase hy⟩
    have hXT_pair : XT = {x₀, y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rcases Finset.mem_insert.1 hz with rfl | hz'
        · exact hx₀XT
        · rw [Finset.mem_singleton.1 hz']; exact hyXT
      · rw [Finset.card_pair hyne.symm]; omega
    by_cases hadj : G.Adj x₀ y
    · -- Bridge s(y, x₀) splits X!
      have hyT : y ∈ T := (Finset.mem_inter.1 hyXT).2
      have hx₀T' : x₀ ∈ T := Finset.mem_filter.2 ⟨Finset.mem_univ _, hx₀T⟩
      have hdisc := hbr y hyT x₀ hx₀T' hadj.symm
      obtain ⟨hyY, hx₀Y, hcutY1, _⟩ := bridge_split G hconn hadj.symm hdisc
      set Gy := G.deleteEdges {s(y, x₀)}
      set Y := Finset.univ.filter (fun v => Gy.Reachable y v)
      have hYX : Y ⊆ X := by
        intro v hv
        have hstep : ∀ {a b : V} (q : Gy.Walk a b), Gy.Reachable y a → a ∈ X → b ∈ X := by
          intro a b q
          induction q with
          | nil => intro _ haX; exact haX
          | @cons u w z hab' _ ih =>
            intro hyu huX
            have hwy : Gy.Reachable y w := hyu.trans hab'.reachable
            have hwX : w ∈ X := by
              by_contra hwX
              have hu_eq : u = x₀ := (hcut u huX w hwX hab'.1).1
              subst hu_eq
              exact hx₀Y (Finset.mem_filter.2 ⟨Finset.mem_univ _, hyu⟩)
            exact ih hwy hwX
        obtain ⟨p⟩ := (Finset.mem_filter.1 hv).2
        exact hstep p (SimpleGraph.Reachable.refl y) (Finset.mem_inter.1 hyXT).1
      have hYge3 : 3 ≤ Y.card := by
        have hy3 : 3 ≤ G.degree y := (Finset.mem_filter.1 hyT).2
        have hyout : G.neighborFinset y \ Y = {x₀} := by
          ext z; simp only [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hyz, hzY⟩; exact (hcutY1 y hyY z hzY hyz).2
          · rintro rfl; exact ⟨hadj.symm, hx₀Y⟩
        have h1 : (G.neighborFinset y ∩ Y).card + (G.neighborFinset y \ Y).card = G.degree y := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_inter_add_card_sdiff _ _
        rw [hyout, Finset.card_singleton] at h1
        have hsub : insert y (G.neighborFinset y ∩ Y) ⊆ Y := by
          intro v hv
          rcases Finset.mem_insert.1 hv with rfl | hv'
          · exact hyY
          · exact (Finset.mem_inter.1 hv').2
        have hnotmem : y ∉ G.neighborFinset y ∩ Y := by
          simp [SimpleGraph.mem_neighborFinset, G.loopless]
        have := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnotmem] at this
        omega
      have hXYge2 : 2 ≤ (X \ Y).card := by
        have hx₀XY : x₀ ∈ X \ Y := Finset.mem_sdiff.2 ⟨hx₀, hx₀Y⟩
        have hx₀inY : G.neighborFinset x₀ ∩ Y = {y} := by
          ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hx₀z, hzY⟩; exact (hcutY1 z hzY x₀ hx₀Y hx₀z.symm).1
          · rintro rfl; exact ⟨hadj, hyY⟩
        have h1 : (G.neighborFinset x₀ ∩ X).card + (G.neighborFinset x₀ \ X).card = G.degree x₀ := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_inter_add_card_sdiff _ _
        rw [hout x₀ hx₀, if_pos rfl] at h1
        have h2 : (G.neighborFinset x₀ ∩ Y).card + (G.neighborFinset x₀ ∩ (X \ Y)).card =
            (G.neighborFinset x₀ ∩ X).card := by
          rw [← Finset.card_union_of_disjoint]
          · rw [← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset hYX]
          · exact Finset.disjoint_left.2 fun z hz1 hz2 =>
              (Finset.mem_sdiff.1 (Finset.mem_inter.1 hz2).2).2 (Finset.mem_inter.1 hz1).2
        rw [hx₀inY, Finset.card_singleton] at h2
        have hpos : 0 < (G.neighborFinset x₀ ∩ (X \ Y)).card := by omega
        obtain ⟨w, hw⟩ := Finset.card_pos.1 hpos
        have hwXY : w ∈ X \ Y := (Finset.mem_inter.1 hw).2
        have hwne : w ≠ x₀ := (G.ne_of_adj ((G.mem_neighborFinset x₀ w).1 (Finset.mem_inter.1 hw).1)).symm
        have hpair_sub : ({x₀, w} : Finset V) ⊆ X \ Y := by
          intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz'
          · exact hx₀XY
          · rw [Finset.mem_singleton.1 hz']; exact hwXY
        have := Finset.card_le_card hpair_sub
        rw [Finset.card_pair hwne.symm] at this
        exact this
      have hcard_eq : Y.card + (X \ Y).card = X.card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hYX]
      omega
    · -- No edge inside XT = {x₀, y}!
      have h0 : ∑ u ∈ XT, (G.neighborFinset u ∩ XT).card = 0 := by
        apply Finset.sum_eq_zero
        intro u hu
        rw [Finset.card_eq_zero]
        ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.notMem_empty,
          iff_false, not_and]
        intro huv hv
        rw [hXT_pair] at hu hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact G.ne_of_adj huv rfl
        · exact hadj huv
        · exact hadj huv.symm
        · exact G.ne_of_adj huv rfl
      omega

lemma card_T_le_two {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v) (hcard : Fintype.card V ≤ 7)
    (hmin : ∀ u v, G.Adj u v →
      ¬ ((G.deleteEdges {s(u, v)}).Connected ∧ ∀ w, 2 ≤ (G.deleteEdges {s(u, v)}).degree w)) :
    (Finset.univ.filter (fun v => 3 ≤ G.degree v)).card ≤ 2 := by
  classical
  set T := Finset.univ.filter (fun v => 3 ≤ G.degree v)
  set S := Finset.univ.filter (fun v => G.degree v = 2)
  have hTS : T.card + S.card = Fintype.card V := by
    have hunion : T ∪ S = Finset.univ := by
      ext v; simp only [T, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have := hdeg v; omega
    have hdisj : Disjoint T S := Finset.disjoint_left.2 fun v h1 h2 => by
      have := (Finset.mem_filter.1 h1).2
      have := (Finset.mem_filter.1 h2).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  by_contra hT3
  push Not at hT3
  by_cases hedge : ∃ a ∈ T, ∃ b ∈ T, G.Adj a b
  · obtain ⟨a, haT, b, hbT, hab⟩ := hedge
    have ha3 : 3 ≤ G.degree a := (Finset.mem_filter.1 haT).2
    have hb3 : 3 ≤ G.degree b := (Finset.mem_filter.1 hbT).2
    have hdisc : ¬ (G.deleteEdges {s(a, b)}).Connected := by
      intro hc
      apply hmin a b hab
      refine ⟨hc, ?_⟩
      obtain ⟨hother, hda, hdb⟩ := deleteEdge_degree G hab
      intro w
      by_cases hwa : w = a
      · subst hwa; omega
      · by_cases hwb : w = b
        · subst hwb; omega
        · rw [hother w hwa hwb]; exact hdeg w
    obtain ⟨haA, hbA, hcut1, hcut2⟩ := bridge_split G hconn hab hdisc
    set G' := G.deleteEdges {s(a, b)}
    set A := Finset.univ.filter (fun v => G'.Reachable a v)
    set B := Aᶜ
    have hbB : b ∈ B := Finset.mem_compl.2 hbA
    have haB : a ∉ B := by simp [B, haA]
    have hcutB : ∀ x ∈ B, ∀ y ∉ B, G.Adj x y → x = b ∧ y = a := by
      intro x hx y hy hxy
      exact hcut2 x (Finset.mem_compl.1 hx) y (by simpa [B] using hy) hxy
    have hA := cut_side_size G hconn hdeg hmin A a b haA hbA hab hcut1 ha3
    have hB := cut_side_size G hconn hdeg hmin B b a hbB haB hab.symm hcutB hb3
    have hAB_card : A.card + B.card = Fintype.card V := by
      rw [← Finset.card_union_of_disjoint disjoint_compl_right, Finset.union_compl, Finset.card_univ]
    have hAB_T : (A ∩ T).card + (B ∩ T).card = T.card := by
      rw [← Finset.card_union_of_disjoint]
      · rw [← Finset.union_inter_distrib_right, Finset.union_compl, Finset.univ_inter]
      · exact Finset.disjoint_left.2 fun v h1 h2 =>
          (Finset.mem_compl.1 (Finset.mem_inter.1 h2).1) (Finset.mem_inter.1 h1).1
    by_cases hAT2 : 2 ≤ (A ∩ T).card
    · have := hA.2 hAT2; have := hB.1; omega
    · have hBT2 : 2 ≤ (B ∩ T).card := by omega
      have := hA.1; have := hB.2 hBT2; omega
  · push Not at hedge
    have hdeg_in_S : ∀ u ∈ T, G.degree u = (G.neighborFinset u ∩ S).card := by
      intro u hu
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext v; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huv
        refine ⟨huv, ?_⟩
        have hv2 := hdeg v
        by_contra hne2
        exact hedge u hu v (Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩) huv
      · exact And.left
    have hsum1 : 3 * T.card ≤ ∑ u ∈ T, (G.neighborFinset u ∩ S).card := by
      calc 3 * T.card = ∑ _u ∈ T, 3 := by simp [mul_comm]
        _ ≤ ∑ u ∈ T, G.degree u := Finset.sum_le_sum fun u hu => (Finset.mem_filter.1 hu).2
        _ = ∑ u ∈ T, (G.neighborFinset u ∩ S).card := Finset.sum_congr rfl hdeg_in_S
    have hsum2 : ∑ u ∈ T, (G.neighborFinset u ∩ S).card ≤ 2 * S.card := by
      rw [bipartite_deg_sum]
      calc ∑ v ∈ S, (G.neighborFinset v ∩ T).card
          ≤ ∑ v ∈ S, G.degree v := Finset.sum_le_sum fun v _ => by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card Finset.inter_subset_left
        _ = ∑ _v ∈ S, 2 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.1 hv).2
        _ = 2 * S.card := by simp [mul_comm]
    omega

end MinimalReduction

section ComputableCanon

def pairs3 : List (Nat × Nat) := [(0, 1), (0, 2), (1, 2)]
def pairs4 : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
def pairs5 : List (Nat × Nat) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

def canonMasks3 : List Nat := [0, 1, 5]
def canonMasks4 : List Nat := [0, 1, 33, 9, 41]
def canonMasks5 : List Nat := [0, 1, 129, 17, 529, 145, 657]

def maskAdj (pairs : List (Nat × Nat)) (mask : Nat) (u v : Nat) : Bool :=
  pairs.zipIdx.any (fun ((a, b), k) => mask.testBit k && ((a == u && b == v) || (a == v && b == u)))

def isAcyclicDeg2 (m : Nat) (adj : Nat → Nat → Bool) : Bool :=
  (List.range m).all (fun u => ((List.range m).filter (fun v => adj u v)).length ≤ 2) &&
  (List.range (2 ^ m)).all (fun c =>
    c == 0 || (List.range m).any (fun u =>
      c.testBit u && ((List.range m).filter (fun v => c.testBit v && adj u v)).length ≤ 1))

def walkPath (m : Nat) (adj : Nat → Nat → Bool) : Nat → Nat → Nat → List Nat
  | 0, _, curr => [curr]
  | fuel + 1, prev, curr =>
    match (List.range m).find? (fun w => w != prev && adj curr w) with
    | none => [curr]
    | some nxt => curr :: walkPath m adj fuel curr nxt

def insertByLenDesc (p : List Nat) : List (List Nat) → List (List Nat)
  | [] => [p]
  | q :: qs => if q.length ≤ p.length then p :: q :: qs else q :: insertByLenDesc p qs

def canonize (m : Nat) (adj : Nat → Nat → Bool) : List Nat :=
  let deg (u : Nat) := ((List.range m).filter (fun v => adj u v)).length
  let paths2 := ((List.range m).filter (fun u => deg u == 1)).filterMap (fun u =>
    let p := walkPath m adj m m u
    if p.headD 0 < p.getLastD 0 then some p else none)
  let isol := ((List.range m).filter (fun u => deg u == 0)).map (fun u => [u])
  ((paths2 ++ isol).foldr insertByLenDesc []).flatten

def isPermList (m : Nat) (L : List Nat) : Bool :=
  L.length == m && (List.range m).all (fun v => L.contains v)

def relabelMask (pairs : List (Nat × Nat)) (L : List Nat) (adj : Nat → Nat → Bool) : Nat :=
  pairs.zipIdx.foldl (fun acc x =>
    if adj (L.getD x.1.1 0) (L.getD x.1.2 0) then acc ||| (1 <<< x.2) else acc) 0

def sdeg (m : Nat) (pairs : List (Nat × Nat)) (cm : Nat) (i : Nat) : Nat :=
  ((List.range m).filter (fun j => maskAdj pairs cm i j)).length

def fullAdj (m : Nat) (pairs : List (Nat × Nat)) (cm : Nat) (e01 : Bool) (b : Nat)
    (u v : Fin (m + 2)) : Bool :=
  let ui := u.val
  let vi := v.val
  if ui == vi then false
  else if ui == 0 && vi == 1 then e01
  else if ui == 1 && vi == 0 then e01
  else if ui == 0 then
    let d := sdeg m pairs cm (vi - 2)
    if d == 0 then true else if d == 1 then b.testBit (vi - 2) else false
  else if vi == 0 then
    let d := sdeg m pairs cm (ui - 2)
    if d == 0 then true else if d == 1 then b.testBit (ui - 2) else false
  else if ui == 1 then
    let d := sdeg m pairs cm (vi - 2)
    if d == 0 then true else if d == 1 then !(b.testBit (vi - 2)) else false
  else if vi == 1 then
    let d := sdeg m pairs cm (ui - 2)
    if d == 0 then true else if d == 1 then !(b.testBit (ui - 2)) else false
  else
    maskAdj pairs cm (ui - 2) (vi - 2)

def bfsMask (n : Nat) (adj : Fin n → Fin n → Bool) : Nat → Nat → Nat
  | 0, vis => vis
  | k + 1, vis =>
    let vis' := (List.finRange n).foldl (fun acc v =>
      if (List.finRange n).any (fun u => vis.testBit u.val && adj u v) then acc ||| (1 <<< v.val) else acc) vis
    bfsMask n adj k vis'

def isValidFull (m : Nat) (adj : Fin (m + 2) → Fin (m + 2) → Bool) : Bool :=
  decide (2 ≤ ((List.finRange (m + 2)).filter (fun v => adj ⟨0, by omega⟩ v)).length) &&
  decide (2 ≤ ((List.finRange (m + 2)).filter (fun v => adj ⟨1, by omega⟩ v)).length) &&
  (List.finRange (m + 2)).all (fun v => (bfsMask (m + 2) adj (m + 2) 1).testBit v.val)

def certs5 : List (Nat × List (Nat × Nat)) := [
  (3, [(9, 1), (6, 2), (28, 1), (10, 1), (17, 2)]),
  (2, [(9, 1), (6, 1), (20, 1), (24, 1), (3, 1)]),
  (2, [(5, 1), (10, 1), (20, 1), (24, 1), (3, 1)]),
  (2, [(5, 1), (10, 1), (20, 1), (9, 1), (18, 1)]),
]

def certs6 : List (Nat × List (Nat × Nat)) := [
  (2, [(33, 1), (6, 1), (60, 1), (10, 1), (17, 1)]),
  (2, [(9, 1), (6, 1), (52, 1), (56, 1), (3, 1)]),
  (2, [(5, 1), (10, 1), (52, 1), (56, 1), (3, 1)]),
  (2, [(5, 1), (18, 1), (52, 1), (9, 1), (34, 1)]),
  (1, [(3, 1), (36, 1), (24, 1)]),
  (1, [(3, 1), (20, 1), (40, 1)]),
  (2, [(3, 1), (36, 2), (17, 1), (26, 1)]),
  (2, [(3, 1), (38, 1), (20, 1), (24, 1), (33, 1)]),
  (2, [(38, 1), (5, 1), (24, 2), (3, 1)]),
  (2, [(3, 1), (10, 1), (20, 1), (36, 1), (25, 1)]),
  (2, [(3, 1), (26, 1), (20, 1), (36, 1), (9, 1)]),
  (2, [(37, 1), (6, 1), (24, 2), (3, 1)]),
  (2, [(3, 1), (34, 1), (20, 1), (24, 1), (37, 1)]),
  (2, [(18, 1), (36, 2), (3, 1), (25, 1)]),
  (1, [(17, 1), (6, 1), (40, 1)]),
  (1, [(5, 1), (18, 1), (40, 1)]),
  (2, [(5, 1), (10, 1), (22, 1), (40, 1), (17, 1)]),
  (2, [(9, 1), (6, 1), (21, 1), (40, 1), (18, 1)]),
  (1, [(17, 1), (10, 1), (36, 1)]),
  (1, [(9, 1), (18, 1), (36, 1)]),
]

def certs7 : List (Nat × List (Nat × Nat)) := [
  (5, [(33, 2), (6, 2), (124, 3), (10, 2), (17, 1), (18, 1), (65, 2)]),
  (3, [(17, 1), (6, 1), (116, 2), (10, 2), (33, 1), (65, 1)]),
  (2, [(9, 1), (6, 1), (116, 1), (120, 1), (3, 1)]),
  (2, [(5, 1), (10, 1), (116, 1), (120, 1), (3, 1)]),
  (3, [(5, 1), (18, 1), (116, 2), (9, 2), (34, 1), (66, 1)]),
  (2, [(33, 1), (3, 1), (84, 2), (42, 1)]),
  (2, [(100, 1), (84, 1), (17, 1), (42, 1), (3, 1)]),
  (2, [(9, 1), (84, 2), (42, 1), (3, 1)]),
  (2, [(88, 1), (84, 1), (3, 1), (38, 1), (41, 1)]),
  (2, [(88, 1), (84, 1), (5, 1), (3, 1), (42, 1)]),
  (2, [(42, 1), (84, 2), (41, 1), (3, 1)]),
  (2, [(37, 1), (3, 1), (42, 1), (88, 1), (84, 1)]),
  (2, [(100, 1), (18, 1), (84, 1), (41, 1), (3, 1)]),
  (3, [(26, 1), (22, 1), (37, 1), (104, 2), (19, 1), (69, 1)]),
  (1, [(17, 1), (6, 1), (104, 1)]),
  (3, [(25, 1), (38, 1), (21, 1), (104, 2), (19, 1), (70, 1)]),
  (3, [(38, 1), (56, 1), (52, 1), (70, 1), (19, 1), (73, 2)]),
  (3, [(19, 1), (44, 2), (74, 1), (81, 2), (38, 1)]),
  (3, [(19, 1), (82, 2), (44, 2), (73, 1), (37, 1)]),
  (3, [(37, 1), (74, 2), (52, 1), (69, 1), (19, 1), (56, 1)]),
  (3, [(69, 1), (42, 2), (76, 1), (19, 1), (84, 1), (49, 1)]),
  (3, [(70, 1), (50, 1), (76, 1), (19, 1), (84, 1), (41, 2)]),
  (3, [(49, 1), (22, 1), (84, 1), (41, 1), (74, 2), (37, 1)]),
  (3, [(50, 1), (84, 2), (11, 1), (42, 1), (73, 1), (37, 1)]),
  (2, [(9, 1), (38, 1), (84, 1), (42, 1), (17, 1)]),
  (2, [(37, 1), (10, 1), (84, 1), (41, 1), (18, 1)]),
  (3, [(19, 1), (76, 2), (50, 2), (37, 1), (73, 1)]),
]

theorem canonize3_ok :
    (List.range 8).all (fun mask =>
      let adj := maskAdj pairs3 mask
      !isAcyclicDeg2 3 adj ||
      (let L := canonize 3 adj
       isPermList 3 L && canonMasks3.contains (relabelMask pairs3 L adj))) = true := by
  decide

theorem canonize4_ok :
    (List.range 64).all (fun mask =>
      let adj := maskAdj pairs4 mask
      !isAcyclicDeg2 4 adj ||
      (let L := canonize 4 adj
       isPermList 4 L && canonMasks4.contains (relabelMask pairs4 L adj))) = true := by
  decide

def checkCanon5Range (start len : Nat) : Bool :=
  (List.range len).all (fun d =>
    let mask := start + d
    let adj := maskAdj pairs5 mask
    !isAcyclicDeg2 5 adj ||
    (let L := canonize 5 adj
     isPermList 5 L && canonMasks5.contains (relabelMask pairs5 L adj)))

theorem canon5_c0 : checkCanon5Range 0 128 = true := by decide
theorem canon5_c1 : checkCanon5Range 128 128 = true := by decide
theorem canon5_c2 : checkCanon5Range 256 128 = true := by decide
theorem canon5_c3 : checkCanon5Range 384 128 = true := by decide
theorem canon5_c4 : checkCanon5Range 512 128 = true := by decide
theorem canon5_c5 : checkCanon5Range 640 128 = true := by decide
theorem canon5_c6 : checkCanon5Range 768 128 = true := by decide
theorem canon5_c7 : checkCanon5Range 896 128 = true := by decide

lemma canonize3_forall : ∀ mask < 2 ^ pairs3.length,
    isAcyclicDeg2 3 (maskAdj pairs3 mask) = true →
    isPermList 3 (canonize 3 (maskAdj pairs3 mask)) = true ∧
      canonMasks3.contains (relabelMask pairs3 (canonize 3 (maskAdj pairs3 mask)) (maskAdj pairs3 mask)) = true := by
  intro mask hlt hacyc
  have h := List.all_eq_true.1 canonize3_ok mask (List.mem_range.2 hlt)
  dsimp only at h
  rw [hacyc] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h

lemma canonize4_forall : ∀ mask < 2 ^ pairs4.length,
    isAcyclicDeg2 4 (maskAdj pairs4 mask) = true →
    isPermList 4 (canonize 4 (maskAdj pairs4 mask)) = true ∧
      canonMasks4.contains (relabelMask pairs4 (canonize 4 (maskAdj pairs4 mask)) (maskAdj pairs4 mask)) = true := by
  intro mask hlt hacyc
  have h := List.all_eq_true.1 canonize4_ok mask (List.mem_range.2 hlt)
  dsimp only at h
  rw [hacyc] at h
  simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
  exact h

lemma canonize5_forall : ∀ mask < 2 ^ pairs5.length,
    isAcyclicDeg2 5 (maskAdj pairs5 mask) = true →
    isPermList 5 (canonize 5 (maskAdj pairs5 mask)) = true ∧
      canonMasks5.contains (relabelMask pairs5 (canonize 5 (maskAdj pairs5 mask)) (maskAdj pairs5 mask)) = true := by
  intro mask hlt hacyc
  have hlt' : mask < 1024 := hlt
  have hcheck : ∀ start, checkCanon5Range start 128 = true → start ≤ mask → mask < start + 128 →
      isPermList 5 (canonize 5 (maskAdj pairs5 mask)) = true ∧
      canonMasks5.contains (relabelMask pairs5 (canonize 5 (maskAdj pairs5 mask)) (maskAdj pairs5 mask)) = true := by
    intro start hc hlo hhi
    have h := List.all_eq_true.1 hc (mask - start) (List.mem_range.2 (by omega))
    dsimp only at h
    have hadd : start + (mask - start) = mask := by omega
    rw [hadd, hacyc] at h
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at h
    exact h
  by_cases h1 : mask < 128
  · exact hcheck 0 canon5_c0 (by omega) h1
  · by_cases h2 : mask < 256
    · exact hcheck 128 canon5_c1 (by omega) h2
    · by_cases h3 : mask < 384
      · exact hcheck 256 canon5_c2 (by omega) h3
      · by_cases h4 : mask < 512
        · exact hcheck 384 canon5_c3 (by omega) h4
        · by_cases h5 : mask < 640
          · exact hcheck 512 canon5_c4 (by omega) h5
          · by_cases h6 : mask < 768
            · exact hcheck 640 canon5_c5 (by omega) h6
            · by_cases h7 : mask < 896
              · exact hcheck 768 canon5_c6 (by omega) h7
              · exact hcheck 896 canon5_c7 (by omega) (by omega)

theorem certs5_ok :
    canonMasks3.all (fun cm =>
      [false, true].all (fun e01 =>
        (List.range 8).all (fun b =>
          let adj := fullAdj 3 pairs3 cm e01 b
          !isValidFull 3 adj || certs5.any (fun c => checkBitCert 5 adj c.1 c.2)))) = true := by
  decide

theorem certs6_ok :
    canonMasks4.all (fun cm =>
      [false, true].all (fun e01 =>
        (List.range 16).all (fun b =>
          let adj := fullAdj 4 pairs4 cm e01 b
          !isValidFull 4 adj || certs6.any (fun c => checkBitCert 6 adj c.1 c.2)))) = true := by
  decide

theorem certs7_ok :
    canonMasks5.all (fun cm =>
      [false, true].all (fun e01 =>
        (List.range 32).all (fun b =>
          let adj := fullAdj 5 pairs5 cm e01 b
          !isValidFull 5 adj || certs7.any (fun c => checkBitCert 7 adj c.1 c.2)))) = true := by
  decide

end ComputableCanon

section GlueAndMain

lemma comap_degree {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (e : V ≃ W) [DecidableRel (G.comap e).Adj] (v : V) :
    (G.comap e).degree v = G.degree (e v) := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
  · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact hu
  · intro a _ b _ hab; exact e.injective hab
  · intro u hu; rw [SimpleGraph.mem_neighborFinset] at hu
    refine ⟨e.symm u, ?_, e.apply_symm_apply u⟩
    rw [SimpleGraph.mem_neighborFinset]; simpa using hu

lemma relabel_T_to_01 {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hdeg : ∀ v, 2 ≤ G.degree v)
    (hT : (Finset.univ.filter (fun v : Fin n => 3 ≤ G.degree v)).card ≤ 2) :
    ∃ e : Fin n ≃ Fin n, ∀ v : Fin n, 2 ≤ v.val → G.degree (e v) = 2 := by
  classical
  set T := Finset.univ.filter (fun v : Fin n => 3 ≤ G.degree v)
  have hex_ab : ∃ a b : Fin n, a ≠ b ∧ ∀ v ∈ T, v = a ∨ v = b := by
    by_cases h0 : T.card = 0
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], fun v hv => ?_⟩
      have := Finset.card_pos.2 ⟨v, hv⟩; omega
    · obtain ⟨a, ha⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h0)
      by_cases h1 : (T.erase a).card = 0
      · have hex_b : ∃ b : Fin n, b ≠ a := by
          by_cases ha0 : a = ⟨0, by omega⟩
          · exact ⟨⟨1, by omega⟩, by rw [ha0]; simp [Fin.ext_iff]⟩
          · exact ⟨⟨0, by omega⟩, Ne.symm ha0⟩
        obtain ⟨b, hba⟩ := hex_b
        refine ⟨a, b, hba.symm, fun v hv => ?_⟩
        by_cases hva : v = a
        · exact Or.inl hva
        · exfalso
          have := Finset.card_pos.2 ⟨v, Finset.mem_erase.2 ⟨hva, hv⟩⟩
          omega
      · obtain ⟨b, hb⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero h1)
        have hba : b ≠ a := Finset.ne_of_mem_erase hb
        have hbT : b ∈ T := Finset.mem_of_mem_erase hb
        refine ⟨a, b, hba.symm, fun v hv => ?_⟩
        by_cases hva : v = a
        · exact Or.inl hva
        · by_cases hvb : v = b
          · exact Or.inr hvb
          · exfalso
            have hsub : ({a, b, v} : Finset (Fin n)) ⊆ T := by
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hcard3 : ({a, b, v} : Finset (Fin n)).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hvb)]
              simp [hba.symm, Ne.symm hva]
            have := Finset.card_le_card hsub
            omega
  obtain ⟨a, b, hab, hTab⟩ := hex_ab
  let e₁ : Fin n ≃ Fin n := Equiv.swap ⟨0, by omega⟩ a
  let b' : Fin n := e₁.symm b
  have hb'0 : b' ≠ ⟨0, by omega⟩ := by
    intro h
    have : e₁ b' = e₁ ⟨0, by omega⟩ := congrArg e₁ h
    simp [b', e₁] at this
    exact hab this.symm
  let e₂ : Fin n ≃ Fin n := Equiv.swap ⟨1, by omega⟩ b'
  refine ⟨e₂.trans e₁, fun v hv => ?_⟩
  have hv0 : v ≠ ⟨0, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hv1 : v ≠ ⟨1, by omega⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
  have hne_a : e₁ (e₂ v) ≠ a := by
    intro h
    have h1 : e₂ v = ⟨0, by omega⟩ := by
      apply e₁.injective
      simpa [e₁] using h
    have h2 : v = e₂.symm ⟨0, by omega⟩ := by rw [← h1]; simp
    have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    have h3 : e₂.symm ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
      simp [e₂, Equiv.swap_apply_of_ne_of_ne h01 hb'0.symm]
    exact hv0 (h2.trans h3)
  have hne_b : e₁ (e₂ v) ≠ b := by
    intro h
    have h1 : e₂ v = b' := by
      apply e₁.injective
      simpa [b'] using h
    have h2 : v = ⟨1, by omega⟩ := by
      apply e₂.injective
      simpa [e₂] using h1
    exact hv1 h2
  have hnotT : e₁ (e₂ v) ∉ T := by
    intro hmem
    rcases hTab _ hmem with h | h
    · exact hne_a h
    · exact hne_b h
  have hd := hdeg (e₁ (e₂ v))
  have hlt3 : G.degree (e₁ (e₂ v)) < 3 := by
    by_contra hge3
    push Not at hge3
    exact hnotT (Finset.mem_filter.2 ⟨Finset.mem_univ _, hge3⟩)
  change G.degree (e₁ (e₂ v)) = 2
  omega

lemma foldl_or_bit (L : List (Nat × Nat)) (f : Nat × Nat → Bool) (k : Nat) (acc : Nat) :
    (L.zipIdx.foldl (fun a x => if f x.1 then a ||| (1 <<< x.2) else a) acc).testBit k =
    (acc.testBit k || (match L[k]? with | some p => f p | none => false)) := by
  have hgen : ∀ (K : List (Nat × Nat)) (start : Nat) (acc : Nat),
      (K.zipIdx start |>.foldl (fun a x => if f x.1 then a ||| (1 <<< x.2) else a) acc).testBit k =
      (acc.testBit k || (if start ≤ k then match K[k - start]? with | some p => f p | none => false else false)) := by
    intro K
    induction K with
    | nil =>
      intro start acc
      simp
    | cons hd tl ih =>
      intro start acc
      simp only [List.zipIdx_cons, List.foldl_cons]
      rw [ih (start + 1)]
      by_cases hks : k = start
      · subst hks
        have hlt : ¬ (k + 1 ≤ k) := by omega
        simp only [hlt, ↓reduceIte, le_refl, Nat.sub_self, List.getElem?_cons_zero, Bool.or_false]
        by_cases hf : f hd = true
        · simp [hf, Nat.testBit_or, Nat.testBit_shiftLeft]
        · simp [hf]
      · by_cases hle : start ≤ k
        · have hle1 : start + 1 ≤ k := by omega
          have hsub : k - start = (k - (start + 1)) + 1 := by omega
          simp only [hle, hle1, ↓reduceIte, hsub, List.getElem?_cons_succ]
          by_cases hf : f hd = true
          · simp only [hf, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have hbit : (1 : Nat).testBit (k - start) = false := by
              rw [hsub]; exact Nat.testBit_one_eq_true_iff_self_eq_zero.not.2 (by omega) |> Bool.eq_false_iff.2
            simp [hbit]
          · simp [hf]
        · have hle1 : ¬ (start + 1 ≤ k) := by omega
          simp only [hle, hle1, ↓reduceIte, Bool.or_false]
          by_cases hf : f hd = true
          · simp only [hf, ↓reduceIte, Nat.testBit_or, Nat.testBit_shiftLeft]
            have : ¬ (start ≤ k) := hle
            simp [this]
          · simp [hf]
  simpa using hgen L 0 acc

lemma relabelMask_lt (pairs : List (Nat × Nat)) (L : List Nat) (adj : Nat → Nat → Bool) :
    relabelMask pairs L adj < 2 ^ pairs.length := by
  have hgen : ∀ (K : List (Nat × Nat)) (start : Nat) (acc : Nat),
      acc < 2 ^ start →
      (K.zipIdx start |>.foldl (fun a x =>
        if adj (L.getD x.1.1 0) (L.getD x.1.2 0) then a ||| (1 <<< x.2) else a) acc) < 2 ^ (start + K.length) := by
    intro K
    induction K with
    | nil => intro start acc h; simpa using h
    | cons hd tl ih =>
      intro start acc hacc
      simp only [List.zipIdx_cons, List.foldl_cons, List.length_cons]
      have hstep : (if adj (L.getD hd.1 0) (L.getD hd.2 0) then acc ||| (1 <<< start) else acc) < 2 ^ (start + 1) := by
        split_ifs
        · apply Nat.or_lt_two_pow
          · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))
          · rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
        · exact lt_of_lt_of_le hacc (Nat.pow_le_pow_right (by omega) (by omega))
      have := ih (start + 1) _ hstep
      rwa [show start + 1 + tl.length = start + (tl.length + 1) by omega] at this
  simpa [relabelMask] using hgen pairs 0 0 (by omega)

lemma maskAdj_relabel_eq (m : Nat) (pairs : List (Nat × Nat))
    (hspec : ∀ u v : Nat, u < m → v < m → u < v → ∃ k < pairs.length, pairs[k]? = some (u, v))
    (hvalid : ∀ (k : Nat) (p : Nat × Nat), pairs[k]? = some p → p.1 < p.2 ∧ p.2 < m)
    (L : List Nat) (adj : Nat → Nat → Bool)
    (hsym : ∀ u v, adj u v = adj v u) (hirr : ∀ u, adj u u = false) :
    ∀ u v : Nat, u < m → v < m →
      maskAdj pairs (relabelMask pairs L adj) u v = adj (L.getD u 0) (L.getD v 0) := by
  intro u v hu hv
  have hbit : ∀ k, (relabelMask pairs L adj).testBit k =
      match pairs[k]? with | some p => adj (L.getD p.1 0) (L.getD p.2 0) | none => false := by
    intro k
    have hf := foldl_or_bit pairs (fun p => adj (L.getD p.1 0) (L.getD p.2 0)) k 0
    simp only [Nat.zero_testBit, Bool.false_or] at hf
    exact hf
  apply Bool.eq_iff_iff.2
  simp only [maskAdj, List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨a, b⟩, k⟩, hmem, htk, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · have hget : pairs[k]? = some (a, b) := by
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi, heq⟩ := hmem
        simp only [List.length_zipIdx] at hi
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        rcases heq with ⟨hp, rfl⟩
        rw [← hp]
        exact List.getElem?_eq_getElem hi
      rw [hbit k, hget] at htk
      exact htk
    · have hget : pairs[k]? = some (a, b) := by
        rw [List.mem_iff_getElem] at hmem
        obtain ⟨i, hi, heq⟩ := hmem
        simp only [List.length_zipIdx] at hi
        simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
        rcases heq with ⟨hp, rfl⟩
        rw [← hp]
        exact List.getElem?_eq_getElem hi
      rw [hbit k, hget] at htk
      dsimp only at htk ⊢
      rw [hsym] at htk
      exact htk
  · intro hadj
    by_cases huv : u = v
    · subst huv; rw [hirr] at hadj; exact absurd hadj Bool.false_ne_true
    · by_cases hlt : u < v
      · obtain ⟨k, hk, hget⟩ := hspec u v hu hv hlt
        refine ⟨((u, v), k), ?_, ?_, Or.inl ⟨rfl, rfl⟩⟩
        · rw [List.mem_iff_getElem]
          refine ⟨k, by simpa using hk, ?_⟩
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq, and_true]
          have := List.getElem?_eq_getElem hk
          rw [hget] at this
          exact Option.some.inj this.symm
        · rw [hbit k, hget]; exact hadj
      · have hgt : v < u := by omega
        obtain ⟨k, hk, hget⟩ := hspec v u hv hu hgt
        refine ⟨((v, u), k), ?_, ?_, Or.inr ⟨rfl, rfl⟩⟩
        · rw [List.mem_iff_getElem]
          refine ⟨k, by simpa using hk, ?_⟩
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq, and_true]
          have := List.getElem?_eq_getElem hk
          rw [hget] at this
          exact Option.some.inj this.symm
        · rw [hbit k, hget]; dsimp only; rw [hsym]; exact hadj

lemma equiv_of_isPermList {m : Nat} (L : List Nat) (hperm : isPermList m L = true) :
    ∃ e : Fin m ≃ Fin m, ∀ i : Fin m, (e i).val = L.getD i.val 0 := by
  simp only [isPermList, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_eq_mem,
    decide_eq_true_eq] at hperm
  obtain ⟨hlen, hmem⟩ := hperm
  have hlt : ∀ i : Fin m, L.getD i.val 0 < m := by
    intro i
    have hnodup_range : (List.range m).Nodup := List.nodup_range
    have hsub : ∀ x ∈ List.range m, x ∈ L := fun x hx => hmem x hx
    have hsub_fin : (List.range m).toFinset ⊆ L.toFinset := by
      intro x hx; exact List.mem_toFinset.2 (hsub x (List.mem_toFinset.1 hx))
    have hcard_le : m ≤ L.toFinset.card := by
      have := Finset.card_le_card hsub_fin
      rw [List.toFinset_card_of_nodup hnodup_range, List.length_range] at this
      exact this
    have hcard_ge : L.toFinset.card ≤ m := by
      calc L.toFinset.card ≤ L.length := List.toFinset_card_le L
        _ = m := hlen
    have heq_set : (List.range m).toFinset = L.toFinset :=
      Finset.eq_of_subset_of_card_le hsub_fin (by rw [List.toFinset_card_of_nodup hnodup_range, List.length_range]; omega)
    have hi_mem : L.getD i.val 0 ∈ L := by
      have hi : i.val < L.length := by omega
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem hi
    have : L.getD i.val 0 ∈ List.range m := List.mem_toFinset.1 (heq_set ▸ List.mem_toFinset.2 hi_mem)
    exact List.mem_range.1 this
  let f : Fin m → Fin m := fun i => ⟨L.getD i.val 0, hlt i⟩
  have hsurj : Function.Surjective f := by
    intro y
    have hy : y.val ∈ L := hmem y.val (List.mem_range.2 y.isLt)
    rw [List.mem_iff_getElem] at hy
    obtain ⟨k, hk, hget⟩ := hy
    refine ⟨⟨k, by omega⟩, Fin.ext ?_⟩
    simp only [f]
    rw [List.getD_eq_getElem _ _ hk, hget]
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  exact ⟨Equiv.ofBijective f hbij, fun i => rfl⟩

lemma bfsMask_mono (n : Nat) (adj : Fin n → Fin n → Bool) (k : Nat) (vis : Nat) (v : Fin n) :
    vis.testBit v.val = true → (bfsMask n adj k vis).testBit v.val = true := by
  have hstep : ∀ (vis' : Nat) (L : List (Fin n)) (a : Nat),
      a.testBit v.val = true →
      (L.foldl (fun acc w =>
        if (List.finRange n).any (fun u => vis'.testBit u.val && adj u w) then acc ||| (1 <<< w.val) else acc) a).testBit v.val = true := by
    intro vis' L
    induction L with
    | nil => intro a ha; exact ha
    | cons hd tl ih =>
      intro a ha
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · simp [Nat.testBit_or, ha]
      · exact ha
  induction k generalizing vis with
  | zero => exact id
  | succ k ih =>
    intro h
    exact ih _ (hstep vis (List.finRange n) vis h)

lemma bfsMask_step (n : Nat) (adj : Fin n → Fin n → Bool) (vis : Nat) (u v : Fin n)
    (hu : vis.testBit u.val = true) (huv : adj u v = true) :
    (bfsMask n adj 1 vis).testBit v.val = true := by
  simp only [bfsMask]
  have hgen : ∀ (L : List (Fin n)) (a : Nat),
      (v ∈ L ∨ a.testBit v.val = true) →
      (L.foldl (fun acc w =>
        if (List.finRange n).any (fun x => vis.testBit x.val && adj x w) then acc ||| (1 <<< w.val) else acc) a).testBit v.val = true := by
    intro L
    induction L with
    | nil =>
      intro a h; rcases h with h | h
      · simp at h
      · exact h
    | cons hd tl ih =>
      intro a h
      simp only [List.foldl_cons]
      rcases h with hmem | ha
      · simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htl
        · apply ih
          right
          have hany : (List.finRange n).any (fun x => vis.testBit x.val && adj x v) = true := by
            rw [List.any_eq_true]
            exact ⟨u, List.mem_finRange u, by simp [hu, huv]⟩
          simp [hany, Nat.testBit_or, Nat.testBit_shiftLeft]
        · exact ih _ (Or.inl htl)
      · apply ih; right
        split_ifs
        · simp [Nat.testBit_or, ha]
        · exact ha
  exact hgen (List.finRange n) vis (Or.inl (List.mem_finRange v))

lemma bfsMask_add (n : Nat) (adj : Fin n → Fin n → Bool) (k₁ k₂ vis : Nat) :
    bfsMask n adj (k₁ + k₂) vis = bfsMask n adj k₂ (bfsMask n adj k₁ vis) := by
  induction k₁ generalizing vis with
  | zero => simp [bfsMask]
  | succ k₁ ih =>
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega]
    simp only [bfsMask]
    exact ih _

lemma bfsMask_of_walk {n : Nat} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∀ {u v : Fin n} (p : G.Walk u v) (vis : Nat),
      vis.testBit u.val = true →
      (bfsMask n (fun a b => decide (G.Adj a b)) p.length vis).testBit v.val = true := by
  intro u v p
  induction p with
  | nil => intro vis h; simpa [bfsMask] using h
  | cons hadj rest ih =>
    intro vis hu
    rename_i a b c
    have h1 : (bfsMask n (fun x y => decide (G.Adj x y)) 1 vis).testBit b.val = true :=
      bfsMask_step n (fun x y => decide (G.Adj x y)) vis a b hu (by simpa using hadj)
    rw [SimpleGraph.Walk.length_cons, show rest.length + 1 = 1 + rest.length by omega, bfsMask_add]
    exact ih _ h1

lemma bfsMask_connected {n : Nat} [NeZero n] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (v : Fin n) :
    (bfsMask n (fun a b => decide (G.Adj a b)) n 1).testBit v.val = true := by
  let v0 : Fin n := ⟨0, NeZero.pos n⟩
  obtain ⟨p⟩ := hconn v0 v
  let q := p.toPath
  have hlen : q.1.length ≤ n := by
    have hlt := q.2.length_lt
    simp only [Fintype.card_fin] at hlt
    omega
  have h0bit : (1 : Nat).testBit v0.val = true := by simp [v0]
  have h1 : (bfsMask n (fun a b => decide (G.Adj a b)) q.1.length 1).testBit v.val = true :=
    bfsMask_of_walk G q.1 1 h0bit
  have hsplit : n = q.1.length + (n - q.1.length) := by omega
  have h2 : bfsMask n (fun a b => decide (G.Adj a b)) n 1 =
      bfsMask n (fun a b => decide (G.Adj a b)) (q.1.length + (n - q.1.length)) 1 :=
    congrArg (fun k => bfsMask n (fun a b => decide (G.Adj a b)) k 1) hsplit
  rw [h2, bfsMask_add]
  exact bfsMask_mono n _ (n - q.1.length) _ v h1

lemma isAcyclicDeg2_of_graph {m : Nat} (G : SimpleGraph (Fin (m + 2))) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg2 : ∀ v : Fin (m + 2), 2 ≤ v.val → G.degree v = 2) :
    let adj : Nat → Nat → Bool := fun i j =>
      if hi : i < m then if hj : j < m then decide (G.Adj ⟨i + 2, by omega⟩ ⟨j + 2, by omega⟩) else false else false
    isAcyclicDeg2 m adj = true := by
  classical
  intro adj
  simp only [isAcyclicDeg2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
  constructor
  · intro u hu
    rw [List.mem_range] at hu
    let u' : Fin (m + 2) := ⟨u + 2, by omega⟩
    have hlen : ((List.range m).filter (fun v => adj u v)).length ≤ (G.neighborFinset u').card := by
      have hnd : ((List.range m).filter (fun v => adj u v)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_le_card_of_injOn
        (fun v => if hv : v < m then (⟨v + 2, by omega⟩ : Fin (m + 2)) else ⟨0, by omega⟩) ?_ ?_
      · intro v hv
        have hv' : v ∈ (List.range m).filter (fun v => adj u v) := List.mem_toFinset.1 hv
        rw [List.mem_filter, List.mem_range] at hv'
        rcases hv' with ⟨hvm, hadj⟩
        simp only [adj, hu, hvm, ↓reduceDIte, decide_eq_true_eq] at hadj
        dsimp only
        rw [dif_pos hvm]
        exact Finset.mem_coe.2 ((G.mem_neighborFinset u' ⟨v + 2, by omega⟩).2 hadj)
      · intro a ha b hb hab
        have ha' : a ∈ (List.range m).filter (fun v => adj u v) := List.mem_toFinset.1 ha
        have hb' : b ∈ (List.range m).filter (fun v => adj u v) := List.mem_toFinset.1 hb
        rw [List.mem_filter, List.mem_range] at ha' hb'
        dsimp only at hab
        rw [dif_pos ha'.1, dif_pos hb'.1] at hab
        have := congrArg Fin.val hab
        dsimp at this; omega
    rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 u' (by simp [u'])] at hlen
    exact hlen
  · intro c hc
    rw [List.mem_range] at hc
    by_cases hc0 : c = 0
    · exact Or.inl hc0
    · right
      let C : Finset (Fin (m + 2)) :=
        Finset.univ.filter (fun v : Fin (m + 2) => 2 ≤ v.val ∧ c.testBit (v.val - 2) = true)
      have hCne : C.Nonempty := by
        have hex : ∃ u < m, c.testBit u = true := by
          by_contra hall
          push Not at hall
          have hc_eq0 : c = 0 := by
            apply Nat.eq_of_testBit_eq
            intro k
            simp only [Nat.zero_testBit]
            by_cases hkm : k < m
            · exact Bool.eq_false_iff.2 (hall k hkm)
            · have hle : m ≤ k := by omega
              have hpow : 2 ^ m ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hc hpow)
          exact hc0 hc_eq0
        obtain ⟨u, hum, hcu⟩ := hex
        exact ⟨⟨u + 2, by omega⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, by simpa using hcu⟩⟩
      obtain ⟨v₀, hv₀⟩ := hCne
      have h0notC : (⟨0, by omega⟩ : Fin (m + 2)) ∉ C := by
        simp [C]
      obtain ⟨p⟩ := hconn v₀ ⟨0, by omega⟩
      have hex_edge : ∀ {a b : Fin (m + 2)} (q : G.Walk a b), a ∈ C → b ∉ C →
          ∃ x ∈ C, ∃ y ∉ C, G.Adj x y := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd ha hb
        | @cons x y z hadj _ ih =>
          intro hx hz
          by_cases hy : y ∈ C
          · exact ih hy hz
          · exact ⟨x, hx, y, hy, hadj⟩
      obtain ⟨x, hxC, y, hyC, hxy⟩ := hex_edge p hv₀ h0notC
      have hx_info := (Finset.mem_filter.1 hxC).2
      refine ⟨x.val - 2, List.mem_range.2 (by omega), hx_info.2, ?_⟩
      have hsub : ((List.range m).filter (fun v => c.testBit v && adj (x.val - 2) v)).length ≤
          (G.neighborFinset x ∩ C).card := by
        have hnd : ((List.range m).filter (fun v => c.testBit v && adj (x.val - 2) v)).Nodup :=
          List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnd]
        refine Finset.card_le_card_of_injOn
          (fun v => if hv : v < m then (⟨v + 2, by omega⟩ : Fin (m + 2)) else ⟨0, by omega⟩) ?_ ?_
        · intro v hv
          have hv' : v ∈ (List.range m).filter (fun v => c.testBit v && adj (x.val - 2) v) := List.mem_toFinset.1 hv
          rw [List.mem_filter, List.mem_range] at hv'
          rcases hv' with ⟨hvm, hband⟩
          rw [Bool.and_eq_true] at hband
          rcases hband with ⟨hcv, hadj⟩
          have hxm : x.val - 2 < m := by omega
          simp only [adj, hxm, hvm, ↓reduceDIte, decide_eq_true_eq] at hadj
          have hx_eq : (⟨x.val - 2 + 2, by omega⟩ : Fin (m + 2)) = x := Fin.ext (by dsimp; omega)
          rw [hx_eq] at hadj
          dsimp only
          rw [dif_pos hvm]
          exact Finset.mem_coe.2 (Finset.mem_inter.2 ⟨(G.mem_neighborFinset x _).2 hadj,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega, by simpa using hcv⟩⟩)
        · intro a ha b hb hab
          have ha' : a ∈ (List.range m).filter (fun v => c.testBit v && adj (x.val - 2) v) := List.mem_toFinset.1 ha
          have hb' : b ∈ (List.range m).filter (fun v => c.testBit v && adj (x.val - 2) v) := List.mem_toFinset.1 hb
          rw [List.mem_filter, List.mem_range] at ha' hb'
          dsimp only at hab
          rw [dif_pos ha'.1, dif_pos hb'.1] at hab
          have := congrArg Fin.val hab
          dsimp at this; omega
      have hcard_lt : (G.neighborFinset x ∩ C).card < (G.neighborFinset x).card := by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.inter_subset_left, fun heq => ?_⟩
        have hy_nb : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).2 hxy
        rw [← heq] at hy_nb
        exact hyC (Finset.mem_inter.1 hy_nb).2
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2 x hx_info.1] at hcard_lt
      omega

lemma solve_deg2_case (m : Nat) (pairs : List (Nat × Nat)) (canonMasks : List Nat)
    (certs : List (Nat × List (Nat × Nat)))
    (hspec : ∀ u v : Nat, u < m → v < m → u < v → ∃ k < pairs.length, pairs[k]? = some (u, v))
    (hvalid : ∀ (k : Nat) (p : Nat × Nat), pairs[k]? = some p → p.1 < p.2 ∧ p.2 < m)
    (hcanon : ∀ mask < 2 ^ pairs.length,
      let adj := maskAdj pairs mask
      isAcyclicDeg2 m adj = true →
      isPermList m (canonize m adj) = true ∧
        canonMasks.contains (relabelMask pairs (canonize m adj) adj) = true)
    (hcerts : canonMasks.all (fun cm =>
      [false, true].all (fun e01 =>
        (List.range (2 ^ m)).all (fun b =>
          let adj := fullAdj m pairs cm e01 b
          !isValidFull m adj || certs.any (fun c => checkBitCert (m + 2) adj c.1 c.2)))) = true)
    (G : SimpleGraph (Fin (m + 2))) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v)
    (hdeg2 : ∀ v : Fin (m + 2), 2 ≤ v.val → G.degree v = 2) :
    (7 : ℝ) / 3 ≤ fdn G := by
  classical
  let adjS : Nat → Nat → Bool := fun i j =>
    if hi : i < m then if hj : j < m then decide (G.Adj ⟨i + 2, by omega⟩ ⟨j + 2, by omega⟩) else false else false
  have hsymS : ∀ u v, adjS u v = adjS v u := by
    intro u v
    by_cases hu : u < m <;> by_cases hv : v < m
    · simp only [adjS, hu, hv, ↓reduceDIte]
      exact decide_eq_decide.2 (G.adj_comm _ _)
    · simp [adjS, hu, hv]
    · simp [adjS, hu, hv]
    · simp [adjS, hu, hv]
  have hirrS : ∀ u, adjS u u = false := by
    intro u
    by_cases hu : u < m
    · simp only [adjS, hu, ↓reduceDIte]
      exact decide_eq_false (G.loopless.irrefl _)
    · simp [adjS, hu]
  let idL : List Nat := List.range m
  let mask0 : Nat := relabelMask pairs idL adjS
  have hmask0_lt : mask0 < 2 ^ pairs.length := relabelMask_lt pairs idL adjS
  have hmaskAdj0 : ∀ u v, u < m → v < m → maskAdj pairs mask0 u v = adjS u v := by
    intro u v hu hv
    have h1 := maskAdj_relabel_eq m pairs hspec hvalid idL adjS hsymS hirrS u v hu hv
    have huL : idL.getD u 0 = u := by
      rw [List.getD_eq_getElem _ _ (by simp [idL, hu])]; simp [idL]
    have hvL : idL.getD v 0 = v := by
      rw [List.getD_eq_getElem _ _ (by simp [idL, hv])]; simp [idL]
    rw [huL, hvL] at h1
    exact h1
  have hacyc0 : isAcyclicDeg2 m (maskAdj pairs mask0) = true := by
    have h1 := isAcyclicDeg2_of_graph G hconn hdeg2
    simp only [isAcyclicDeg2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h1 ⊢
    refine ⟨fun u hu => ?_, fun c hc => ?_⟩
    · have hflt : (List.range m).filter (fun v => maskAdj pairs mask0 u v) =
          (List.range m).filter (fun v => adjS u v) :=
        List.filter_congr fun v hv => hmaskAdj0 u v (List.mem_range.1 hu) (List.mem_range.1 hv)
      rw [hflt]; exact h1.1 u hu
    · rcases h1.2 c hc with h0 | ⟨u, hu, hcu, hlen⟩
      · exact Or.inl h0
      · right
        refine ⟨u, hu, hcu, ?_⟩
        have hflt : (List.range m).filter (fun v => c.testBit v && maskAdj pairs mask0 u v) =
            (List.range m).filter (fun v => c.testBit v && adjS u v) :=
          List.filter_congr fun v hv => by rw [hmaskAdj0 u v (List.mem_range.1 hu) (List.mem_range.1 hv)]
        rw [hflt]; exact hlen
  obtain ⟨hperm, hcm_mem_b⟩ := hcanon mask0 hmask0_lt hacyc0
  have hcm_mem : relabelMask pairs (canonize m (maskAdj pairs mask0)) (maskAdj pairs mask0) ∈ canonMasks := by
    simpa [List.contains_eq_mem] using hcm_mem_b
  set L := canonize m (maskAdj pairs mask0)
  set cm := relabelMask pairs L (maskAdj pairs mask0)
  obtain ⟨eS, heS⟩ := equiv_of_isPermList L hperm
  let e : Fin (m + 2) ≃ Fin (m + 2) :=
    { toFun := fun v => if hv : v.val < 2 then v else ⟨(eS ⟨v.val - 2, by omega⟩).val + 2, by omega⟩
      invFun := fun v => if hv : v.val < 2 then v else ⟨(eS.symm ⟨v.val - 2, by omega⟩).val + 2, by omega⟩
      left_inv := fun v => by
        by_cases hv : v.val < 2
        · simp [hv]
        · have hge : ¬ ((eS ⟨v.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp only [hv, ↓reduceDIte, hge]
          apply Fin.ext; dsimp
          have : (⟨(eS ⟨v.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin m) = eS ⟨v.val - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [this, Equiv.symm_apply_apply]; dsimp; omega
      right_inv := fun v => by
        by_cases hv : v.val < 2
        · simp [hv]
        · have hge : ¬ ((eS.symm ⟨v.val - 2, by omega⟩).val + 2 < 2) := by omega
          simp only [hv, ↓reduceDIte, hge]
          apply Fin.ext; dsimp
          have : (⟨(eS.symm ⟨v.val - 2, by omega⟩).val + 2 - 2, by omega⟩ : Fin m) = eS.symm ⟨v.val - 2, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [this, Equiv.apply_symm_apply]; dsimp; omega }
  suffices hG' : (7 : ℝ) / 3 ≤ fdn (G.comap e) by exact hG'.trans (fdn_le_of_comap G e)
  set G' := G.comap e
  have hconn' : G'.Connected := comap_connected G e hconn
  have hdeg' : ∀ v, 2 ≤ G'.degree v := fun v => by rw [comap_degree]; exact hdeg (e v)
  have hdeg2' : ∀ v : Fin (m + 2), 2 ≤ v.val → G'.degree v = 2 := by
    intro v hv
    rw [comap_degree]
    apply hdeg2
    have hv' : ¬ v.val < 2 := by omega
    dsimp only [e, Equiv.coe_fn_mk]
    rw [dif_neg hv']
    dsimp only; omega
  have hG'S : ∀ i j : Fin m, decide (G'.Adj ⟨i.val + 2, by omega⟩ ⟨j.val + 2, by omega⟩) =
      maskAdj pairs cm i.val j.val := by
    intro i j
    have h1 := maskAdj_relabel_eq m pairs hspec hvalid L (maskAdj pairs mask0)
      (fun u v => by
        simp only [maskAdj]
        apply Bool.eq_iff_iff.2
        simp only [List.any_eq_true, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        constructor <;> rintro ⟨⟨⟨a, b⟩, k⟩, hm, ht, h⟩ <;> exact ⟨⟨⟨a, b⟩, k⟩, hm, ht, h.symm⟩)
      (fun u => by
        simp only [maskAdj]
        apply Bool.eq_false_iff.2
        intro h
        rw [List.any_eq_true] at h
        rcases h with ⟨⟨⟨a, b⟩, k⟩, hm, hband⟩
        rw [Bool.and_eq_true, Bool.or_eq_true] at hband
        have hget : pairs[k]? = some (a, b) := by
          rw [List.mem_iff_getElem] at hm
          obtain ⟨idx, hidx, heq⟩ := hm
          simp only [List.length_zipIdx] at hidx
          simp only [List.getElem_zipIdx, Nat.zero_add, Prod.mk.injEq] at heq
          rcases heq with ⟨hp, rfl⟩
          rw [← hp]
          exact List.getElem?_eq_getElem hidx
        have hlt : a < b := (hvalid k (a, b) hget).1
        rcases hband.2 with h1 | h1
        · dsimp only at h1; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1; omega
        · dsimp only at h1; rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h1; omega)
      i.val j.val i.isLt j.isLt
    rw [show cm = relabelMask pairs L (maskAdj pairs mask0) from rfl, h1]
    rw [← heS i, ← heS j, hmaskAdj0 _ _ (eS i).isLt (eS j).isLt]
    simp only [adjS, (eS i).isLt, (eS j).isLt, ↓reduceDIte, G', SimpleGraph.comap_adj]
    have hi2 : ¬ (i.val + 2 < 2) := by omega
    have hj2 : ¬ (j.val + 2 < 2) := by omega
    simp only [e, Equiv.coe_fn_mk, hi2, hj2, ↓reduceDIte]
    have hi_eq : (⟨(eS ⟨i.val + 2 - 2, by omega⟩).val + 2, by omega⟩ : Fin (m + 2)) =
        ⟨(eS i).val + 2, by omega⟩ := Fin.ext (by simp)
    have hj_eq : (⟨(eS ⟨j.val + 2 - 2, by omega⟩).val + 2, by omega⟩ : Fin (m + 2)) =
        ⟨(eS j).val + 2, by omega⟩ := Fin.ext (by simp)
    rw [hi_eq, hj_eq]
  let e01 : Bool := decide (G'.Adj ⟨0, by omega⟩ ⟨1, by omega⟩)
  let b : Nat := (List.range m).foldl (fun acc i =>
    if hi : i < m then
      if G'.Adj ⟨0, by omega⟩ ⟨i + 2, by omega⟩ then acc ||| (1 <<< i) else acc
    else acc) 0
  have hb_lt : b < 2 ^ m := by
    have hgen : ∀ (k : Nat), ((List.range k).foldl (fun acc i =>
        if hi : i < m then
          if G'.Adj ⟨0, by omega⟩ ⟨i + 2, by omega⟩ then acc ||| (1 <<< i) else acc
        else acc) 0) < 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        split_ifs
        · apply Nat.or_lt_two_pow
          · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))
          · rw [Nat.shiftLeft_eq, one_mul]
            exact Nat.pow_lt_pow_right (by omega) (by omega)
        · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))
        · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by omega) (by omega))
    exact hgen m
  have hb_bit : ∀ i : Fin m, b.testBit i.val = decide (G'.Adj ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩) := by
    have hgen : ∀ (k : Nat) (i : Nat),
        ((List.range k).foldl (fun acc j =>
          if hj : j < m then
            if G'.Adj ⟨0, by omega⟩ ⟨j + 2, by omega⟩ then acc ||| (1 <<< j) else acc
          else acc) 0).testBit i =
        if hi : i < k ∧ i < m then decide (G'.Adj ⟨0, by omega⟩ ⟨i + 2, by omega⟩) else false := by
      intro k
      induction k with
      | zero => intro i; simp
      | succ k ih =>
        intro i
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hlt_k : ¬ (k < k ∧ k < m) := by omega
        by_cases hik : i = k
        · subst hik
          by_cases him : i < m
          · by_cases hadj : G'.Adj ⟨0, by omega⟩ ⟨i + 2, by omega⟩
            · rw [dif_pos him, if_pos hadj, Nat.testBit_or, Nat.testBit_shiftLeft,
                dif_pos ⟨Nat.lt_add_one i, him⟩, decide_eq_true hadj]
              simp
            · rw [dif_pos him, if_neg hadj, ih i, dif_neg hlt_k, dif_pos ⟨Nat.lt_add_one i, him⟩]
              exact (decide_eq_false hadj).symm
          · rw [dif_neg him, ih i, dif_neg (by omega), dif_neg (by omega)]
        · have hne : ∀ (a : Nat), (a ||| (1 <<< k)).testBit i = a.testBit i := by
            intro a
            rw [Nat.testBit_or, Nat.testBit_shiftLeft]
            by_cases hki : k ≤ i
            · have hsub_ne : i - k ≠ 0 := by omega
              have hbit : (1 : Nat).testBit (i - k) = false :=
                Bool.eq_false_iff.2 fun h => hsub_ne (Nat.testBit_one_eq_true_iff_self_eq_zero.1 h)
              simp [hki, hbit]
            · simp [hki]
          have hiff : (i < k + 1 ∧ i < m) ↔ (i < k ∧ i < m) := by omega
          have hstep_eq : (if hk : k < m then
              if G'.Adj ⟨0, by omega⟩ ⟨k + 2, by omega⟩ then
                ((List.range k).foldl (fun acc j =>
                  if hj : j < m then
                    if G'.Adj ⟨0, by omega⟩ ⟨j + 2, by omega⟩ then acc ||| (1 <<< j) else acc
                  else acc) 0) ||| (1 <<< k)
              else
                (List.range k).foldl (fun acc j =>
                  if hj : j < m then
                    if G'.Adj ⟨0, by omega⟩ ⟨j + 2, by omega⟩ then acc ||| (1 <<< j) else acc
                  else acc) 0
            else
              (List.range k).foldl (fun acc j =>
                if hj : j < m then
                  if G'.Adj ⟨0, by omega⟩ ⟨j + 2, by omega⟩ then acc ||| (1 <<< j) else acc
                else acc) 0).testBit i =
            ((List.range k).foldl (fun acc j =>
              if hj : j < m then
                if G'.Adj ⟨0, by omega⟩ ⟨j + 2, by omega⟩ then acc ||| (1 <<< j) else acc
              else acc) 0).testBit i := by
            split_ifs
            · exact hne _
            · rfl
            · rfl
          rw [hstep_eq, ih i]
          by_cases hcond : i < k ∧ i < m
          · have hcond' : i < k + 1 ∧ i < m := hiff.2 hcond
            rw [dif_pos hcond, dif_pos hcond']
          · have hcond' : ¬ (i < k + 1 ∧ i < m) := fun h => hcond (hiff.1 h)
            rw [dif_neg hcond, dif_neg hcond']
    intro i
    simpa [b, i.isLt] using hgen m i.val
  have hattach : ∀ i : Fin m,
      let d := sdeg m pairs cm i.val
      (decide (G'.Adj ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩) =
        (if d == 0 then true else if d == 1 then b.testBit i.val else false)) ∧
      (decide (G'.Adj ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩) =
        (if d == 0 then true else if d == 1 then !(b.testBit i.val) else false)) := by
    intro i
    let v : Fin (m + 2) := ⟨i.val + 2, by omega⟩
    have hdv : G'.degree v = 2 := hdeg2' v (by simp [v])
    have hsdeg_eq : sdeg m pairs cm i.val =
        (G'.neighborFinset v ∩ Finset.univ.filter (fun w : Fin (m + 2) => 2 ≤ w.val)).card := by
      simp only [sdeg]
      have hnd : ((List.range m).filter (fun j => maskAdj pairs cm i.val j)).Nodup :=
        List.Nodup.filter _ List.nodup_range
      rw [← List.toFinset_card_of_nodup hnd]
      refine Finset.card_bij
        (fun j _ => if hj : j < m then (⟨j + 2, by omega⟩ : Fin (m + 2)) else ⟨0, by omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hj
        rcases hj with ⟨hjm, hm⟩
        have hadj := hG'S i ⟨j, hjm⟩
        rw [hm, decide_eq_true_eq] at hadj
        rw [dif_pos hjm]
        exact Finset.mem_inter.2 ⟨(G'.mem_neighborFinset v _).2 hadj,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      · intro a ha b hb hab
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at ha hb
        rw [dif_pos ha.1, dif_pos hb.1] at hab
        have := congrArg Fin.val hab; dsimp at this; omega
      · intro w hw
        obtain ⟨hwnb, hwge⟩ := Finset.mem_inter.1 hw
        have hw2 : 2 ≤ w.val := (Finset.mem_filter.1 hwge).2
        have hwm : w.val - 2 < m := by omega
        refine ⟨w.val - 2, ?_, ?_⟩
        · simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          refine ⟨hwm, ?_⟩
          have hadj := (G'.mem_neighborFinset v w).1 hwnb
          have hw_eq : (⟨w.val - 2 + 2, by omega⟩ : Fin (m + 2)) = w := Fin.ext (by dsimp; omega)
          have hgs := hG'S i ⟨w.val - 2, hwm⟩
          rw [hw_eq] at hgs
          rw [← hgs]
          exact decide_eq_true hadj
        · rw [dif_pos hwm]
          exact Fin.ext (by dsimp; omega)
    have h01_sum : (if G'.Adj ⟨0, by omega⟩ v then 1 else 0) +
        (if G'.Adj ⟨1, by omega⟩ v then 1 else 0) + sdeg m pairs cm i.val = 2 := by
      rw [hsdeg_eq]
      have hsplit : (G'.neighborFinset v ∩ Finset.univ.filter (fun w : Fin (m + 2) => w.val < 2)).card +
          (G'.neighborFinset v ∩ Finset.univ.filter (fun w : Fin (m + 2) => 2 ≤ w.val)).card =
          (G'.neighborFinset v).card := by
        rw [← Finset.card_union_of_disjoint, ← Finset.inter_union_distrib_left]
        · have huniv : Finset.univ.filter (fun w : Fin (m + 2) => w.val < 2) ∪
              Finset.univ.filter (fun w : Fin (m + 2) => 2 ≤ w.val) = Finset.univ := by
            ext w; simp; omega
          rw [huniv, Finset.inter_univ]
        · exact Finset.disjoint_left.2 fun w h1 h2 => by
            have := (Finset.mem_filter.1 (Finset.mem_inter.1 h1).2).2
            have := (Finset.mem_filter.1 (Finset.mem_inter.1 h2).2).2
            omega
      have h01 : (G'.neighborFinset v ∩ Finset.univ.filter (fun w : Fin (m + 2) => w.val < 2)).card =
          (if G'.Adj ⟨0, by omega⟩ v then 1 else 0) + (if G'.Adj ⟨1, by omega⟩ v then 1 else 0) := by
        have hpair : Finset.univ.filter (fun w : Fin (m + 2) => w.val < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Fin.ext_iff]; omega
        rw [hpair]
        have hne01 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
        by_cases h0 : G'.Adj ⟨0, by omega⟩ v <;> by_cases h1 : G'.Adj ⟨1, by omega⟩ v
        · have heq : G'.neighborFinset v ∩ {⟨0, by omega⟩, ⟨1, by omega⟩} = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · exact And.right
            · rintro (rfl | rfl)
              · exact ⟨h0.symm, Or.inl rfl⟩
              · exact ⟨h1.symm, Or.inr rfl⟩
          rw [heq, Finset.card_pair hne01, if_pos h0, if_pos h1]
        · have heq : G'.neighborFinset v ∩ {⟨0, by omega⟩, ⟨1, by omega⟩} = {⟨0, by omega⟩} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl⟩
              · rfl
              · exact absurd hw.symm h1
            · rintro rfl; exact ⟨h0.symm, Or.inl rfl⟩
          rw [heq, Finset.card_singleton, if_pos h0, if_neg h1]
        · have heq : G'.neighborFinset v ∩ {⟨0, by omega⟩, ⟨1, by omega⟩} = {⟨1, by omega⟩} := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · rintro ⟨hw, rfl | rfl⟩
              · exact absurd hw.symm h0
              · rfl
            · rintro rfl; exact ⟨h1.symm, Or.inr rfl⟩
          rw [heq, Finset.card_singleton, if_neg h0, if_pos h1]
        · have heq : G'.neighborFinset v ∩ {⟨0, by omega⟩, ⟨1, by omega⟩} = ∅ := by
            ext w; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
            rintro hw (rfl | rfl)
            · exact h0 hw.symm
            · exact h1 hw.symm
          rw [heq, Finset.card_empty, if_neg h0, if_neg h1]
      have hcard_nb : (G'.neighborFinset v).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, hdv]
      omega
    have hbi := hb_bit i
    dsimp only [v] at h01_sum
    dsimp only
    by_cases h0 : G'.Adj ⟨0, by omega⟩ ⟨i.val + 2, by omega⟩ <;>
      by_cases h1 : G'.Adj ⟨1, by omega⟩ ⟨i.val + 2, by omega⟩
    · have hd0 : sdeg m pairs cm i.val = 0 := by
        rw [if_pos h0, if_pos h1] at h01_sum; omega
      rw [decide_eq_true h0, decide_eq_true h1, hd0]; simp
    · have hd1 : sdeg m pairs cm i.val = 1 := by
        rw [if_pos h0, if_neg h1] at h01_sum; omega
      have hbi' : b.testBit i.val = true := by rw [hbi]; exact decide_eq_true h0
      rw [decide_eq_true h0, decide_eq_false h1, hd1, hbi']; simp
    · have hd1 : sdeg m pairs cm i.val = 1 := by
        rw [if_neg h0, if_pos h1] at h01_sum; omega
      have hbi' : b.testBit i.val = false := by rw [hbi]; exact decide_eq_false h0
      rw [decide_eq_false h0, decide_eq_true h1, hd1, hbi']; simp
    · have hd2 : sdeg m pairs cm i.val = 2 := by
        rw [if_neg h0, if_neg h1] at h01_sum; omega
      rw [decide_eq_false h0, decide_eq_false h1, hd2]; simp
  have hadj_eq : (fun u v : Fin (m + 2) => decide (G'.Adj u v)) = fullAdj m pairs cm e01 b := by
    funext ⟨ui, hui⟩ ⟨vi, hvi⟩
    simp only [fullAdj]
    by_cases huv : ui = vi
    · subst huv; simp
    · have huv' : (ui == vi) = false := beq_false_of_ne huv
      simp only [huv', Bool.false_eq_true, ↓reduceIte]
      by_cases hu0 : ui = 0
      · subst hu0
        by_cases hv1 : vi = 1
        · subst hv1; rfl
        · have hv2 : 2 ≤ vi := by omega
          have h1 := (hattach ⟨vi - 2, by omega⟩).1
          have hv_eq : (⟨vi - 2 + 2, by omega⟩ : Fin (m + 2)) = ⟨vi, hvi⟩ := Fin.ext (by dsimp; omega)
          rw [hv_eq] at h1
          have hv1b : (vi == 1) = false := beq_false_of_ne hv1
          simp only [beq_self_eq_true, hv1b, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Bool.false_and]
          exact h1
      · by_cases hv0 : vi = 0
        · subst hv0
          by_cases hu1 : ui = 1
          · subst hu1
            simp only [e01, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_and,
              Bool.and_true, Bool.false_eq_true, ↓reduceIte, SimpleGraph.adj_comm]
          · have hu2 : 2 ≤ ui := by omega
            have h1 := (hattach ⟨ui - 2, by omega⟩).1
            have hu_eq : (⟨ui - 2 + 2, by omega⟩ : Fin (m + 2)) = ⟨ui, hui⟩ := Fin.ext (by dsimp; omega)
            rw [hu_eq] at h1
            have hu0b : (ui == 0) = false := beq_false_of_ne hu0
            have hu1b : (ui == 1) = false := beq_false_of_ne hu1
            simp only [hu0b, hu1b, beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            rw [← h1]
            exact decide_eq_decide.2 (G'.adj_comm _ _)
        · by_cases hu1 : ui = 1
          · subst hu1
            have hv2 : 2 ≤ vi := by omega
            have h1 := (hattach ⟨vi - 2, by omega⟩).2
            have hv_eq : (⟨vi - 2 + 2, by omega⟩ : Fin (m + 2)) = ⟨vi, hvi⟩ := Fin.ext (by dsimp; omega)
            rw [hv_eq] at h1
            have hv0b : (vi == 0) = false := beq_false_of_ne hv0
            simp only [show (1 == 0) = false from rfl, hv0b, beq_self_eq_true, Bool.false_and,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            exact h1
          · by_cases hv1 : vi = 1
            · subst hv1
              have hu2 : 2 ≤ ui := by omega
              have h1 := (hattach ⟨ui - 2, by omega⟩).2
              have hu_eq : (⟨ui - 2 + 2, by omega⟩ : Fin (m + 2)) = ⟨ui, hui⟩ := Fin.ext (by dsimp; omega)
              rw [hu_eq] at h1
              have hu0b : (ui == 0) = false := beq_false_of_ne hu0
              have hu1b : (ui == 1) = false := beq_false_of_ne hu1
              simp only [hu0b, hu1b, show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte]
              rw [← h1]
              exact decide_eq_decide.2 (G'.adj_comm _ _)
            · have hu2 : 2 ≤ ui := by omega
              have hv2 : 2 ≤ vi := by omega
              have h1 := hG'S ⟨ui - 2, by omega⟩ ⟨vi - 2, by omega⟩
              have hu_eq : (⟨ui - 2 + 2, by omega⟩ : Fin (m + 2)) = ⟨ui, hui⟩ := Fin.ext (by dsimp; omega)
              have hv_eq : (⟨vi - 2 + 2, by omega⟩ : Fin (m + 2)) = ⟨vi, hvi⟩ := Fin.ext (by dsimp; omega)
              rw [hu_eq, hv_eq] at h1
              have hu0b : (ui == 0) = false := beq_false_of_ne hu0
              have hv0b : (vi == 0) = false := beq_false_of_ne hv0
              have hu1b : (ui == 1) = false := beq_false_of_ne hu1
              have hv1b : (vi == 1) = false := beq_false_of_ne hv1
              simp only [hu0b, hv0b, hu1b, hv1b, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              exact h1
  have hvalidFull : isValidFull m (fullAdj m pairs cm e01 b) = true := by
    rw [← hadj_eq]
    simp only [isValidFull, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    have hdeg_list : ∀ u : Fin (m + 2),
        ((List.finRange (m + 2)).filter (fun v => decide (G'.Adj u v))).length = G'.degree u := by
      intro u
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      have hnd : ((List.finRange (m + 2)).filter (fun v => decide (G'.Adj u v))).Nodup :=
        List.Nodup.filter _ (List.nodup_finRange _)
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext v
      simp [SimpleGraph.mem_neighborFinset]
    refine ⟨⟨?_, ?_⟩, fun v _ => bfsMask_connected G' hconn' v⟩
    · rw [hdeg_list]; exact hdeg' _
    · rw [hdeg_list]; exact hdeg' _
  rw [List.all_eq_true] at hcerts
  have hc1 := hcerts cm hcm_mem
  rw [List.all_eq_true] at hc1
  have hc2 := hc1 e01 (by cases e01 <;> simp)
  rw [List.all_eq_true] at hc2
  have hc3 := hc2 b (List.mem_range.2 hb_lt)
  simp only [hvalidFull, Bool.not_true, Bool.false_or, List.any_eq_true] at hc3
  obtain ⟨⟨D, Lcert⟩, _, hcheck⟩ := hc3
  rw [← hadj_eq] at hcheck
  exact fdn_ge_of_bitCert G' D Lcert hcheck

lemma h2_fin_ge5 {n : ℕ} (hn5 : 5 ≤ n) (hn7 : n ≤ 7)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hconn : G.Connected) (hdeg : ∀ v, 2 ≤ G.degree v) :
    (7 : ℝ) / 3 ≤ fdn G := by
  classical
  haveI : NeZero n := ⟨by omega⟩
  induction hm : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h k ih =>
    by_cases hred : ∃ u v : Fin n, G.Adj u v ∧
        (G.deleteEdges {s(u, v)}).Connected ∧ ∀ w, 2 ≤ (G.deleteEdges {s(u, v)}).degree w
    · obtain ⟨u, v, huv, hc', hd'⟩ := hred
      set G' := G.deleteEdges {s(u, v)}
      have hle : G' ≤ G := SimpleGraph.deleteEdges_le _
      have hlt : G'.edgeFinset.card < k := by
        rw [← hm]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, fun heq => ?_⟩
        · intro e he
          rw [SimpleGraph.mem_edgeFinset] at he ⊢
          exact SimpleGraph.edgeSet_mono hle he
        · have hmem : s(u, v) ∈ G.edgeFinset := SimpleGraph.mem_edgeFinset.2 huv
          rw [← heq, SimpleGraph.mem_edgeFinset] at hmem
          simp [G', SimpleGraph.deleteEdges_adj] at hmem
      exact (ih G'.edgeFinset.card hlt G' hc' hd' rfl).trans (fdn_mono hle)
    · push Not at hred
      have hmin : ∀ u v : Fin n, G.Adj u v →
          ¬ ((G.deleteEdges {s(u, v)}).Connected ∧ ∀ w, 2 ≤ (G.deleteEdges {s(u, v)}).degree w) := by
        rintro u v huv ⟨hc, hd⟩
        obtain ⟨w, hw⟩ := hred u v huv hc
        have := hd w
        omega
      have hT : (Finset.univ.filter (fun v : Fin n => 3 ≤ G.degree v)).card ≤ 2 :=
        card_T_le_two G hconn hdeg (by simpa using hn7) hmin
      obtain ⟨e, he⟩ := relabel_T_to_01 (by omega) G hdeg hT
      suffices h : (7 : ℝ) / 3 ≤ fdn (G.comap e) by exact h.trans (fdn_le_of_comap G e)
      set G' := G.comap e
      have hconn' : G'.Connected := comap_connected G e hconn
      have hdeg' : ∀ v, 2 ≤ G'.degree v := fun v => by rw [comap_degree]; exact hdeg (e v)
      have hdeg2' : ∀ v : Fin n, 2 ≤ v.val → G'.degree v = 2 := fun v hv => by
        rw [comap_degree]; exact he v hv
      have hn_cases : n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases hn_cases with rfl | rfl | rfl
      · exact solve_deg2_case 3 pairs3 canonMasks3 certs5
          (by intro u v hu hv hlt; interval_cases u <;> interval_cases v <;> first | omega | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩)
          (by intro k p h; rcases k with _ | _ | _ | k <;> simp [pairs3] at h <;> rcases h with rfl <;> omega)
          canonize3_forall certs5_ok G' hconn' hdeg' hdeg2'
      · exact solve_deg2_case 4 pairs4 canonMasks4 certs6
          (by intro u v hu hv hlt; interval_cases u <;> interval_cases v <;>
              first | omega | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩
                    | exact ⟨3, by decide, rfl⟩ | exact ⟨4, by decide, rfl⟩ | exact ⟨5, by decide, rfl⟩)
          (by intro k p h; rcases k with _ | _ | _ | _ | _ | _ | k <;> simp [pairs4] at h <;> rcases h with rfl <;> omega)
          canonize4_forall certs6_ok G' hconn' hdeg' hdeg2'
      · exact solve_deg2_case 5 pairs5 canonMasks5 certs7
          (by intro u v hu hv hlt; interval_cases u <;> interval_cases v <;>
              first | omega | exact ⟨0, by decide, rfl⟩ | exact ⟨1, by decide, rfl⟩ | exact ⟨2, by decide, rfl⟩
                    | exact ⟨3, by decide, rfl⟩ | exact ⟨4, by decide, rfl⟩ | exact ⟨5, by decide, rfl⟩
                    | exact ⟨6, by decide, rfl⟩ | exact ⟨7, by decide, rfl⟩ | exact ⟨8, by decide, rfl⟩
                    | exact ⟨9, by decide, rfl⟩)
          (by intro k p h; rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k <;> simp [pairs5] at h <;> rcases h with rfl <;> omega)
          canonize5_forall certs7_ok G' hconn' hdeg' hdeg2'

end GlueAndMain

end OMA.P_arxiv_2302_11668_R1_H2

theorem OMA.solution : OMA.R_arxiv_2302_11668_R1.H2 := by
  intro V _ _ G _ hconn hdeg hcard hnotC4
  classical
  haveI : Nonempty V := hconn.nonempty
  obtain ⟨v₀⟩ := hconn.nonempty
  have hcard_ge3 : 3 ≤ Fintype.card V := by
    have h1 := hdeg v₀
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h1
    have hsub : insert v₀ (G.neighborFinset v₀) ⊆ Finset.univ := Finset.subset_univ _
    have hnot : v₀ ∉ G.neighborFinset v₀ := by simp [SimpleGraph.mem_neighborFinset]
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, Finset.card_univ] at h2
    omega
  generalize hn : Fintype.card V = n at hcard hnotC4 hcard_ge3
  let e : Fin n ≃ V := (Fintype.equivFinOfCardEq hn).symm
  suffices h : (7 : ℝ) / 3 ≤ OMA.S_arxiv_2302_11668.fdn (G.comap e) by
    exact h.trans (OMA.P_arxiv_2302_11668_R1_H2.fdn_le_of_comap G e)
  set G' := G.comap e
  have hconn' : G'.Connected := OMA.P_arxiv_2302_11668_R1_H2.comap_connected G e hconn
  have hdeg' : ∀ v, 2 ≤ G'.degree v := fun v => by
    rw [OMA.P_arxiv_2302_11668_R1_H2.comap_degree]; exact hdeg (e v)
  have hn_cases : n = 3 ∨ n = 4 ∨ (5 ≤ n ∧ n ≤ 7) := by omega
  rcases hn_cases with rfl | rfl | ⟨h5, h7⟩
  · exact OMA.P_arxiv_2302_11668_R1_H2.h2_n3 G' hdeg'
  · apply OMA.P_arxiv_2302_11668_R1_H2.h2_n4 G' hdeg'
    intro h2reg
    apply hnotC4
    refine ⟨rfl, fun u => ?_⟩
    have := h2reg (e.symm u)
    rw [OMA.P_arxiv_2302_11668_R1_H2.comap_degree, Equiv.apply_symm_apply] at this
    exact this
  · exact OMA.P_arxiv_2302_11668_R1_H2.h2_fin_ge5 h5 h7 G' hconn' hdeg'
