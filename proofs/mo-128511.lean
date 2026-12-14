import OMAStatements.S_mo_128511

open OMA.S_mo_128511

namespace OMA.P_mo_128511

def outOf : Port → Port
  | .nodeIn v i => .nodeOut v i
  | q => q

abbrev step (D : Diagram) (p r : Port) : Prop :=
  isSource D.nodes D.kind p ∧ r = outOf (D.wire p)

def Good (D : Diagram) : Prop :=
  Relation.ReflTransGen (step D) (.bIn .TL) (.bOut .TR)

theorem liftP {R S : Port → Port → Prop} (φ : Port → Port)
    (h : ∀ p r, R p r → Relation.ReflTransGen S (φ p) (φ r)) {a b : Port}
    (hab : Relation.ReflTransGen R a b) : Relation.ReflTransGen S (φ a) (φ b) := by
  induction hab with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.trans (h _ _ hbc)

theorem out_ne {N : Finset ℕ} {K : ℕ → NodeKind} {u : ℕ} {i : Bool} {q : Port}
    (hq : isTarget N K q) (hu : u ∉ N) : outOf q ≠ .nodeOut u i := by
  rcases q with b | b | ⟨v, j⟩ | ⟨v, j⟩
  · simp [isTarget] at hq
  · simp [outOf]
  · simp only [isTarget] at hq
    intro h
    simp only [outOf, Port.nodeOut.injEq] at h
    exact hu (h.1 ▸ hq.1)
  · simp [isTarget] at hq

theorem out_mem {N : Finset ℕ} {K : ℕ → NodeKind} {q : Port}
    (hq : isTarget N K q) : ∀ w j, outOf q = .nodeOut w j → w ∈ N := by
  intro w j h
  rcases q with b | b | ⟨v, j'⟩ | ⟨v, j'⟩
  · simp [isTarget] at hq
  · simp [outOf] at h
  · simp only [isTarget] at hq
    simp only [outOf, Port.nodeOut.injEq] at h
    exact h.1 ▸ hq.1
  · simp [isTarget] at hq

theorem src_mono {N₁ N₂ : Finset ℕ} {K₁ K₂ : ℕ → NodeKind}
    (H : ∀ w ∈ N₁, w ∈ N₂ ∧ K₂ w = K₁ w) {p : Port} (hp : isSource N₁ K₁ p) :
    isSource N₂ K₂ p := by
  rcases p with b | b | ⟨v, j⟩ | ⟨v, j⟩
  · simp [isSource]
  · simp [isSource] at hp
  · simp [isSource] at hp
  · simp only [isSource] at hp ⊢
    obtain ⟨hv, hk⟩ := hp
    obtain ⟨h1, h2⟩ := H v hv
    rw [h2]
    exact ⟨h1, hk⟩

theorem src_strand {N : Finset ℕ} {K : ℕ → NodeKind} {v : ℕ} (hv : v ∈ N)
    (hk : K v = .strand) : isSource N K (.nodeOut v false) := by
  simp only [isSource]
  rw [hk]
  exact ⟨hv, trivial⟩

theorem src_back {N₁ N₂ : Finset ℕ} {K₁ K₂ : ℕ → NodeKind} {u : ℕ}
    (hN : N₂ = insert u N₁) (hku : K₂ u = .strand) (hK : ∀ w ∈ N₁, K₂ w = K₁ w)
    {p : Port} (hp : isSource N₂ K₂ p) (hne : p ≠ .nodeOut u false) :
    isSource N₁ K₁ p := by
  rcases p with b | b | ⟨v, j⟩ | ⟨v, j⟩
  · simp [isSource]
  · simp [isSource] at hp
  · simp [isSource] at hp
  · simp only [isSource] at hp ⊢
    obtain ⟨hv, hk⟩ := hp
    rw [hN, Finset.mem_insert] at hv
    rcases hv with hvu | hv
    · rw [hvu, hku] at hk
      have hj : j = false := hk
      exact (hne (by rw [hj, hvu])).elim
    · rw [← hK v hv]
      exact ⟨hv, hk⟩

theorem good_subdivide (D₁ D₂ : Diagram) (u : ℕ) (a : Port) (hu : u ∉ D₁.nodes)
    (ha : isSource D₁.nodes D₁.kind a) (hN : D₂.nodes = insert u D₁.nodes)
    (hku : D₂.kind u = .strand) (hK : ∀ w ∈ D₁.nodes, D₂.kind w = D₁.kind w)
    (h1 : D₂.wire a = .nodeIn u false) (h2 : D₂.wire (.nodeOut u false) = D₁.wire a)
    (h3 : ∀ p, isSource D₁.nodes D₁.kind p → p ≠ a → D₂.wire p = D₁.wire p) :
    Good D₁ ↔ Good D₂ := by
  have mono : ∀ p, isSource D₁.nodes D₁.kind p → isSource D₂.nodes D₂.kind p :=
    fun p hp => src_mono (fun w hw => ⟨by rw [hN]; exact Finset.mem_insert_of_mem hw, hK w hw⟩) hp
  have srcu : isSource D₂.nodes D₂.kind (.nodeOut u false) :=
    src_strand (by rw [hN]; exact Finset.mem_insert_self _ _) hku
  constructor
  · intro h
    exact liftP id (S := step D₂) (fun p r hpr => by
      obtain ⟨hp, rfl⟩ := hpr
      simp only [id]
      by_cases hpa : p = a
      · rw [hpa]
        exact Relation.ReflTransGen.head (b := .nodeOut u false)
          ⟨mono _ ha, by simp [h1, outOf]⟩ (.single ⟨srcu, by simp [h2]⟩)
      · exact .single ⟨mono _ hp, by rw [h3 p hp hpa]⟩) h
  · intro h
    have := liftP (fun q => if q = .nodeOut u false then a else q) (S := step D₁)
      (fun p r hpr => by
        obtain ⟨hp, rfl⟩ := hpr
        by_cases hpu : p = .nodeOut u false
        · rw [hpu, h2]
          have hne := out_ne (i := false) (D₁.wire_mem a ha) hu
          simp only [if_neg hne, if_pos]
          exact .single ⟨ha, rfl⟩
        · by_cases hpa : p = a
          · rw [hpa, h1]
            have hau : a ≠ .nodeOut u false := hpa ▸ hpu
            simp only [outOf, if_neg hau, if_pos]
            exact .refl
          · have hp1 := src_back hN hku hK hp hpu
            rw [h3 p hp1 hpa]
            have hne := out_ne (i := false) (D₁.wire_mem p hp1) hu
            simp only [if_neg hpu, if_neg hne]
            exact .single ⟨hp1, rfl⟩) h
    simpa [Good] using this

theorem good_addLoop (D₁ D₂ : Diagram) (u : ℕ) (hu : u ∉ D₁.nodes)
    (hN : D₂.nodes = insert u D₁.nodes)
    (hku : D₂.kind u = .strand) (hK : ∀ w ∈ D₁.nodes, D₂.kind w = D₁.kind w)
    (hl : D₂.wire (.nodeOut u false) = .nodeIn u false)
    (hW : ∀ p, isSource D₁.nodes D₁.kind p → D₂.wire p = D₁.wire p) :
    Good D₁ ↔ Good D₂ := by
  have mono : ∀ p, isSource D₁.nodes D₁.kind p → isSource D₂.nodes D₂.kind p :=
    fun p hp => src_mono (fun w hw => ⟨by rw [hN]; exact Finset.mem_insert_of_mem hw, hK w hw⟩) hp
  constructor
  · intro h
    exact liftP id (S := step D₂) (fun p r hpr => by
      obtain ⟨hp, rfl⟩ := hpr
      simp only [id]
      exact .single ⟨mono _ hp, by rw [hW p hp]⟩) h
  · intro h
    have := liftP (fun q => if q = .nodeOut u false then .bOut .TR else q) (S := step D₁)
      (fun p r hpr => by
        obtain ⟨hp, rfl⟩ := hpr
        by_cases hpu : p = .nodeOut u false
        · rw [hpu, hl]
          simp only [outOf, if_pos]
          exact .refl
        · have hp1 := src_back hN hku hK hp hpu
          rw [hW p hp1]
          have hne := out_ne (i := false) (D₁.wire_mem p hp1) hu
          simp only [if_neg hpu, if_neg hne]
          exact .single ⟨hp1, rfl⟩) h
    simpa [Good] using this

def fO (v uL uR : ℕ) (p : Port) : Port :=
  if p = .nodeOut v false then .nodeOut uL false
  else if p = .nodeOut v true then .nodeOut uR false else p

def fI (v uL uR : ℕ) (q : Port) : Port :=
  if q = .nodeIn v false then .nodeIn uL false
  else if q = .nodeIn v true then .nodeIn uR false else q

def gO (v uL uR : ℕ) (p : Port) : Port :=
  if p = .nodeOut uL false then .nodeOut v false
  else if p = .nodeOut uR false then .nodeOut v true else p

theorem comm_out {N : Finset ℕ} {K : ℕ → NodeKind} (v uL uR : ℕ) {q : Port}
    (hq : isTarget N K q) : fO v uL uR (outOf q) = outOf (fI v uL uR q) := by
  rcases q with b | b | ⟨w, j⟩ | ⟨w, j⟩
  · simp [isTarget] at hq
  · simp [fO, fI, outOf]
  · unfold fO fI
    split_ifs <;> simp_all [outOf]
  · simp [isTarget] at hq

theorem good_splice (D₁ D₂ : Diagram) (s : Bool) (v uL uR : ℕ) (hv : v ∈ D₁.nodes)
    (hkv : D₁.kind v = .crossing s) (hLR : uL ≠ uR) (huL : uL ∉ D₁.nodes.erase v)
    (huR : uR ∉ D₁.nodes.erase v)
    (hN : D₂.nodes = insert uL (insert uR (D₁.nodes.erase v)))
    (hkL : D₂.kind uL = .strand) (hkR : D₂.kind uR = .strand)
    (hK : ∀ w ∈ D₁.nodes.erase v, D₂.kind w = D₁.kind w)
    (hW : ∀ p, isSource D₁.nodes D₁.kind p →
      D₂.wire (fO v uL uR p) = fI v uL uR (D₁.wire p)) :
    Good D₁ ↔ Good D₂ := by
  have srcv : ∀ j, isSource D₁.nodes D₁.kind (.nodeOut v j) := by
    intro j
    simp only [isSource]
    rw [hkv]
    exact ⟨hv, trivial⟩
  have L3 : ∀ p, isSource D₁.nodes D₁.kind p → isSource D₂.nodes D₂.kind (fO v uL uR p) := by
    intro p hp
    rcases p with b | b | ⟨w, j⟩ | ⟨w, j⟩
    · simp [fO, isSource]
    · simp [isSource] at hp
    · simp [isSource] at hp
    · by_cases hwv : w = v
      · subst hwv
        cases j
        · simp only [fO, if_pos]
          exact src_strand (by rw [hN]; simp) hkL
        · simp only [fO, Port.nodeOut.injEq, Bool.true_eq_false, and_false, if_false, if_pos]
          exact src_strand (by rw [hN]; simp) hkR
      · have e : fO v uL uR (.nodeOut w j) = .nodeOut w j := by simp [fO, hwv]
        rw [e]
        simp only [isSource] at hp ⊢
        obtain ⟨hw1, hk⟩ := hp
        have hwe : w ∈ D₁.nodes.erase v := Finset.mem_erase.2 ⟨hwv, hw1⟩
        rw [hK w hwe]
        exact ⟨by rw [hN]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwe), hk⟩
  have L4 : ∀ x : Port, (∀ w j, x = .nodeOut w j → w ∈ D₁.nodes) →
      gO v uL uR (fO v uL uR x) = x := by
    intro x hx
    rcases x with b | b | ⟨w, j⟩ | ⟨w, j⟩
    · simp [fO, gO]
    · simp [fO, gO]
    · simp [fO, gO]
    · have hw := hx w j rfl
      by_cases hwv : w = v
      · subst hwv
        cases j <;> simp [fO, gO, Ne.symm hLR]
      · have hwe : w ∈ D₁.nodes.erase v := Finset.mem_erase.2 ⟨hwv, hw⟩
        have n1 : w ≠ uL := fun h => huL (h ▸ hwe)
        have n2 : w ≠ uR := fun h => huR (h ▸ hwe)
        simp [fO, gO, hwv, n1, n2]
  have L5 : ∀ p, isSource D₂.nodes D₂.kind p →
      isSource D₁.nodes D₁.kind (gO v uL uR p) ∧ fO v uL uR (gO v uL uR p) = p := by
    intro p hp
    rcases p with b | b | ⟨w, j⟩ | ⟨w, j⟩
    · simp [fO, gO, isSource]
    · simp [isSource] at hp
    · simp [isSource] at hp
    · simp only [isSource] at hp
      obtain ⟨hw, hk⟩ := hp
      rw [hN] at hw
      simp only [Finset.mem_insert, Finset.mem_erase] at hw
      rcases hw with hw | hw | ⟨hwv, hw1⟩
      · rw [hw, hkL] at hk
        have hj : j = false := hk
        subst hj hw
        refine ⟨?_, ?_⟩
        · simp only [gO, if_pos]
          exact srcv false
        · simp [gO, fO]
      · rw [hw, hkR] at hk
        have hj : j = false := hk
        subst hj hw
        refine ⟨?_, ?_⟩
        · simp only [gO, Port.nodeOut.injEq, Ne.symm hLR, false_and, if_false, if_pos]
          exact srcv true
        · simp [gO, fO, Ne.symm hLR]
      · have hwe : w ∈ D₁.nodes.erase v := Finset.mem_erase.2 ⟨hwv, hw1⟩
        have n1 : w ≠ uL := fun h => huL (h ▸ hwe)
        have n2 : w ≠ uR := fun h => huR (h ▸ hwe)
        have e : gO v uL uR (.nodeOut w j) = .nodeOut w j := by simp [gO, n1, n2]
        rw [e]
        refine ⟨?_, by simp [fO, hwv]⟩
        simp only [isSource]
        rw [← hK w hwe]
        exact ⟨hw1, hk⟩
  constructor
  · intro h
    have := liftP (fO v uL uR) (S := step D₂) (fun p r hpr => by
      obtain ⟨hp, rfl⟩ := hpr
      exact .single ⟨L3 p hp, by rw [hW p hp, comm_out v uL uR (D₁.wire_mem p hp)]⟩) h
    simpa [Good, fO] using this
  · intro h
    have := liftP (gO v uL uR) (S := step D₁) (fun p r hpr => by
      obtain ⟨hp, rfl⟩ := hpr
      obtain ⟨hp1, hfp⟩ := L5 p hp
      have e := hW _ hp1
      rw [hfp] at e
      rw [e, ← comm_out v uL uR (D₁.wire_mem _ hp1),
        L4 _ (out_mem (D₁.wire_mem _ hp1))]
      exact .single ⟨hp1, rfl⟩) h
    simpa [Good, gO] using this

theorem good_iff {D₁ D₂ : Diagram} (h : Move D₁ D₂) : Good D₁ ↔ Good D₂ := by
  induction h with
  | subdivide D₁ D₂ u a h1 h2 h3 h4 h5 h6 h7 h8 =>
    exact good_subdivide D₁ D₂ u a h1 h2 h3 h4 h5 h6 h7 h8
  | splice D₁ D₂ s v uL uR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    exact good_splice D₁ D₂ s v uL uR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  | addLoop D₁ D₂ u h1 h2 h3 h4 h5 h6 =>
    exact good_addLoop D₁ D₂ u h1 h2 h3 h4 h5 h6
  | symm D₁ D₂ _ ih => exact ih.symm

theorem good_lhs : Good r2dLHS := by
  refine Relation.ReflTransGen.head (b := .nodeOut 0 false) ⟨by simp [isSource], rfl⟩
    (.single ⟨by simp [isSource, r2dLHS, r2dLHSKind], rfl⟩)

theorem not_good_rhs : ¬ Good r2dRHS := by
  intro h
  have key : ∀ x, Relation.ReflTransGen (step r2dRHS) (.bIn .TL) x →
      x = .bIn .TL ∨ x = .bOut .BL := by
    intro x hx
    induction hx with
    | refl => exact Or.inl rfl
    | tail _ hbc ih =>
      obtain ⟨hs, rfl⟩ := hbc
      rcases ih with rfl | rfl
      · exact Or.inr rfl
      · simp [isSource] at hs
  rcases key _ h with h1 | h1 <;> simp at h1

end OMA.P_mo_128511

open OMA.P_mo_128511 in
theorem OMA.solution : type_of% @OMA.S_mo_128511.main := by
  intro h
  have h' : Relation.ReflTransGen Move r2dLHS r2dRHS := h
  have key : ∀ D, Relation.ReflTransGen Move r2dLHS D → Good D := by
    intro D hD
    induction hD with
    | refl => exact good_lhs
    | tail _ hm ih => exact (good_iff hm).1 ih
  exact not_good_rhs (key _ h')
