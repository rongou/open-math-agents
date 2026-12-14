import OMAReductions.R_alspach_hamilton_decomposition_abelian_cayley_R1
-- Credit for `H1` and the reduction: @minimumnz.

namespace AlspachW15
open SimpleGraph

def astep {n m : ℕ} (p : ZMod n × Fin m) : ZMod n × Fin m := (p.1 + 1, p.2)

def bstep {n m : ℕ} (hm : 0 < m) (s : ZMod n) (p : ZMod n × Fin m) : ZMod n × Fin m :=
  if h : p.2.val + 1 < m then (p.1, ⟨p.2.val + 1, h⟩) else (p.1 + s, ⟨0, hm⟩)

def tor (n m : ℕ) (hm : 0 < m) (s : ZMod n) : SimpleGraph (ZMod n × Fin m) :=
  SimpleGraph.fromRel fun p q => q = astep p ∨ q = bstep hm s p

section
variable {A : Type} [AddCommGroup A]

def phi (a b : A) {n m : ℕ} (p : ZMod n × Fin m) : A := p.1.val • a + p.2.val • b

lemma val_smul_eq {a : A} {n : ℕ} [NeZero n] (hn : addOrderOf a = n) (k : ℕ) :
    ((k : ZMod n).val) • a = k • a := by
  rw [ZMod.val_natCast, ← hn, mod_addOrderOf_nsmul]

lemma phi_astep {a b : A} {n m : ℕ} [NeZero n] (hn : addOrderOf a = n) (p : ZMod n × Fin m) :
    phi a b (astep p) = phi a b p + a := by
  obtain ⟨i, j⟩ := p
  simp only [phi, astep]
  have : ((i + 1 : ZMod n)).val • a = (i.val + 1) • a := by
    rw [← val_smul_eq hn (i.val + 1)]
    congr 2
    push_cast
    rw [ZMod.natCast_zmod_val]
  rw [this, add_smul, one_smul]
  abel

lemma phi_bstep {a b : A} {n m : ℕ} [NeZero n] (hn : addOrderOf a = n) (hm : 0 < m) (s : ℕ)
    (hs : m • b = s • a) (p : ZMod n × Fin m) :
    phi a b (bstep hm (s : ZMod n) p) = phi a b p + b := by
  obtain ⟨i, j⟩ := p
  unfold bstep
  split_ifs with h
  · simp only [phi]
    rw [add_smul, one_smul]
    abel
  · simp only [phi]
    have hj : j.val + 1 = m := by
      have := j.isLt
      dsimp only at h
      omega
    have h1 : ((i + (s : ZMod n))).val • a = (i.val + s) • a := by
      rw [← val_smul_eq hn (i.val + s)]
      congr 2
      push_cast
      rw [ZMod.natCast_zmod_val]
    rw [h1, add_smul, ← hs, zero_smul, add_zero]
    have : m • b = j.val • b + b := by
      calc m • b = (j.val + 1) • b := by rw [hj]
        _ = j.val • b + b := by rw [add_smul, one_smul]
    rw [this]
    abel

lemma phi_injective {a b : A} {n m : ℕ} [NeZero n] (hn : addOrderOf a = n)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a) :
    Function.Injective (phi a b (n := n) (m := m)) := by
  have key : ∀ (i i' : ZMod n) (j j' : Fin m), j.val ≤ j'.val →
      phi a b (i, j) = phi a b (i', j') → (i, j) = (i', j') := by
    intro i i' j j' hle h
    simp only [phi] at h
    have hjj : j = j' := by
      by_contra hne
      have hlt : j.val < j'.val := lt_of_le_of_ne hle (fun e => hne (Fin.ext e))
      apply hmin (j'.val - j.val) (by omega) (by have := j'.isLt; omega)
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨(i.val : ℤ) - (i'.val : ℤ), ?_⟩
      have e1 : j'.val • b = j.val • b + (j'.val - j.val) • b := by
        rw [← add_smul]; congr 1; omega
      rw [sub_smul, natCast_zsmul, natCast_zsmul]
      rw [e1] at h
      calc i.val • a - i'.val • a = (i.val • a + j.val • b) - (i'.val • a + j.val • b) := by abel
        _ = (i'.val • a + (j.val • b + (j'.val - j.val) • b)) - (i'.val • a + j.val • b) := by rw [h]
        _ = (j'.val - j.val) • b := by abel
    subst hjj
    have h2 : i.val • a = i'.val • a := add_right_cancel h
    rw [nsmul_eq_nsmul_iff_modEq, hn] at h2
    have : i.val = i'.val := by
      unfold Nat.ModEq at h2
      rwa [Nat.mod_eq_of_lt (ZMod.val_lt i), Nat.mod_eq_of_lt (ZMod.val_lt i')] at h2
    rw [ZMod.val_injective n this]
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  rcases le_total j.val j'.val with hle | hle
  · exact key i i' j j' hle h
  · exact (key i' i j' j hle h.symm).symm

lemma phi_surjective {a b : A} {n m : ℕ} [NeZero n] (hn : addOrderOf a = n) (hm : 0 < m) (s : ℕ)
    (hs : m • b = s • a) (hgen : ∀ x : A, ∃ i j : ℕ, x = i • a + j • b) :
    Function.Surjective (phi a b (n := n) (m := m)) := by
  intro x
  obtain ⟨i, j, rfl⟩ := hgen x
  refine ⟨(((i + j / m * s : ℕ) : ZMod n), (⟨j % m, Nat.mod_lt _ hm⟩ : Fin m)), ?_⟩
  simp only [phi]
  rw [val_smul_eq hn]
  have hj : j • b = (j % m) • b + (j / m * s) • a := by
    conv_lhs => rw [← Nat.mod_add_div j m]
    rw [add_smul, mul_comm m (j / m), mul_smul, hs, ← mul_smul]
  rw [hj, add_smul]
  abel

end

section iso
variable {A : Type} [AddCommGroup A] [DecidableEq A]

lemma tor_step_iff {a b : A} {n m : ℕ} [NeZero n] (hn : addOrderOf a = n) (hm : 0 < m) (s : ℕ)
    (hs : m • b = s • a) (hinj : Function.Injective (phi a b (n := n) (m := m)))
    (p q : ZMod n × Fin m) :
    phi a b q - phi a b p ∈ ({a, -a, b, -b} : Finset A) ↔
      (q = astep p ∨ p = astep q ∨ q = bstep hm (s : ZMod n) p ∨ p = bstep hm (s : ZMod n) q) := by
  classical
  have ha : ∀ x y : ZMod n × Fin m, phi a b y - phi a b x = a ↔ y = astep x := by
    intro x y
    rw [sub_eq_iff_eq_add', ← phi_astep hn x]
    exact hinj.eq_iff
  have hb : ∀ x y : ZMod n × Fin m, phi a b y - phi a b x = b ↔ y = bstep hm (s : ZMod n) x := by
    intro x y
    rw [sub_eq_iff_eq_add', ← phi_bstep hn hm s hs x]
    exact hinj.eq_iff
  have hneg : ∀ (c : A) (x y : ZMod n × Fin m),
      phi a b y - phi a b x = -c ↔ phi a b x - phi a b y = c := by
    intro c x y
    rw [← neg_sub, neg_inj]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [ha, hneg, ha, hb, hneg, hb]

noncomputable def torIso {a b : A} {n m : ℕ} [NeZero n] (hn : addOrderOf a = n) (hm : 0 < m) (s : ℕ)
    (hs : m • b = s • a)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a)
    (hgen : ∀ x : A, ∃ i j : ℕ, x = i • a + j • b) :
    tor n m hm (s : ZMod n) ≃g
      OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A) where
  toEquiv := Equiv.ofBijective (phi a b)
    (show Function.Bijective (phi a b (n := n) (m := m)) from
      ⟨phi_injective hn hmin, phi_surjective hn hm s hs hgen⟩)
  map_rel_iff' := by
    intro p q
    have hinj := phi_injective (b := b) (m := m) hn hmin
    simp only [Equiv.ofBijective_apply, OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley,
      tor, SimpleGraph.fromRel_adj]
    rw [tor_step_iff hn hm s hs hinj p q, tor_step_iff hn hm s hs hinj q p, hinj.ne_iff]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩

end iso

section
variable {A : Type} [AddCommGroup A] [Finite A] [DecidableEq A]

lemma gen_of_connected {a b : A}
    (hc : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A)).Connected) :
    ∀ x : A, ∃ i j : ℕ, x = i • a + j • b := by
  classical
  have hna : -a = (addOrderOf a - 1) • a := by
    have hpos : 0 < addOrderOf a := addOrderOf_pos a
    have h1 : (addOrderOf a - 1) • a + a = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  have hnb : -b = (addOrderOf b - 1) • b := by
    have hpos : 0 < addOrderOf b := addOrderOf_pos b
    have h1 : (addOrderOf b - 1) • b + b = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  let P : A → Prop := fun x => ∃ i j : ℕ, x = i • a + j • b
  have hstep : ∀ x y, P x → y - x ∈ ({a, -a, b, -b} : Finset A) → P y := by
    rintro x y ⟨i, j, rfl⟩ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hy : y = (i • a + j • b) + (y - (i • a + j • b)) := by abel
    rcases h with h | h | h | h <;> rw [h] at hy
    · exact ⟨i + 1, j, by rw [hy, add_smul, one_smul]; abel⟩
    · exact ⟨i + (addOrderOf a - 1), j, by rw [hy, hna, add_smul]; abel⟩
    · exact ⟨i, j + 1, by rw [hy, add_smul, one_smul]; abel⟩
    · exact ⟨i, j + (addOrderOf b - 1), by rw [hy, hnb, add_smul]; abel⟩
  have hstep' : ∀ x y, P x → y - x ∈ ({a, -a, b, -b} : Finset A) ∨ x - y ∈ ({a, -a, b, -b} : Finset A) → P y := by
    intro x y hx h
    rcases h with h | h
    · exact hstep x y hx h
    · apply hstep x y hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      have e : y - x = -(x - y) := by abel
      rcases h with h | h | h | h <;> rw [e, h] <;> simp
  intro x
  obtain ⟨w⟩ := hc.preconnected 0 x
  have : ∀ (u v : A) (w : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, -b} : Finset A)).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, fromRel_adj] at h
      exact hstep' _ _ hu h.2
  exact this 0 x w ⟨0, 0, by simp⟩

end

lemma exists_m_s {A : Type} [AddCommGroup A] [Finite A] (a b : A) :
    ∃ m : ℕ, 0 < m ∧ (∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a) ∧
      ∃ s : ℕ, m • b = s • a := by
  classical
  have hex : ∃ k : ℕ, 0 < k ∧ k • b ∈ AddSubgroup.zmultiples a :=
    ⟨addOrderOf b, addOrderOf_pos b, by rw [addOrderOf_nsmul_eq_zero]; exact zero_mem _⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_⟩
  · intro k hk hkm hmem
    exact Nat.find_min hex hkm ⟨hk, hmem⟩
  · obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 (Nat.find_spec hex).2
    have ho : (0 : ℤ) < (addOrderOf a : ℤ) := by exact_mod_cast addOrderOf_pos a
    refine ⟨(z % (addOrderOf a : ℤ)).toNat, ?_⟩
    rw [← hz, ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ ho.ne'), mod_addOrderOf_zsmul]

open SimpleGraph

def HD2 {V : Type} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (u : Fin 2 → V) (c : ∀ j, G.Walk (u j) (u j)), (∀ j, (c j).IsHamiltonianCycle) ∧
    (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
    (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges)

lemma HD2.of_iso {V W : Type} [DecidableEq V] [DecidableEq W] {G : SimpleGraph V} {G' : SimpleGraph W}
    (φ : G ≃g G') (h : HD2 G) : HD2 G' := by
  obtain ⟨u, c, hH, hdis, hcov⟩ := h
  refine ⟨fun j => φ (u j), fun j => (c j).map φ.toHom, ?_, ?_, ?_⟩
  · intro j
    exact (hH j).map (f := φ.toHom) φ.bijective
  · intro j₁ j₂ hne e he1 he2
    rw [Walk.edges_map] at he1 he2
    obtain ⟨e1, he1', rfl⟩ := List.mem_map.1 he1
    obtain ⟨e2, he2', heq⟩ := List.mem_map.1 he2
    have hinj : Function.Injective (Sym2.map φ) := Sym2.map.injective φ.injective
    have : e2 = e1 := hinj heq
    subst this
    exact hdis j₁ j₂ hne e2 he1' he2'
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : G.Adj (φ.symm x) (φ.symm y) := by
        rw [← φ.map_adj_iff]
        simpa using he
      obtain ⟨j, hj⟩ := hcov s(φ.symm x, φ.symm y) hxy
      refine ⟨j, ?_⟩
      rw [Walk.edges_map]
      refine List.mem_map.2 ⟨s(φ.symm x, φ.symm y), hj, ?_⟩
      simp

lemma caseA_of_tor {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (a b : A)
    (hc : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, -b} : Finset A)).Connected)
    (H : ∀ (n m : ℕ) [NeZero n] (hm : 0 < m) (s : ℕ), addOrderOf a = n → m • b = s • a →
      (∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a) → HD2 (tor n m hm (s : ZMod n))) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A)) := by
  obtain ⟨m, hm, hmin, s, hs⟩ := exists_m_s a b
  haveI : NeZero (addOrderOf a) := ⟨(addOrderOf_pos a).ne'⟩
  exact HD2.of_iso (torIso rfl hm s hs hmin (gen_of_connected hc))
    (H (addOrderOf a) m hm s rfl hs hmin)

lemma ham_of_sub {V : Type} [Fintype V] [DecidableEq V] (G F : SimpleGraph V) [DecidableRel F.Adj]
    (hle : F ≤ G) (hF : ∀ v, F.degree v = 2) (hc : F.Connected) :
    ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle ∧
      (∀ e ∈ c.edges, e ∈ F.edgeSet) ∧ (∀ e ∈ F.edgeSet, e ∈ c.edges) := by
  obtain ⟨u, c, hcH, hcov⟩ :=
    OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.connected_two_regular_hamiltonian_cycle
      F hc hF
  refine ⟨u, c.mapLe hle, ?_, ?_, ?_⟩
  · exact hcH.map (f := SimpleGraph.Hom.ofLE hle) Function.bijective_id
  · intro e he
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    exact c.edges_subset_edgeSet he
  · intro e he
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
    exact hcov e he

lemma sdiff_degree {V : Type} [Fintype V] [DecidableEq V] (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj] (hle : F ≤ G) (v : V) :
    (G \ F).degree v + F.degree v = G.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree]
  have hsub : F.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    rw [mem_neighborFinset] at hw ⊢
    exact hle hw
  have heq : (G \ F).neighborFinset v = G.neighborFinset v \ F.neighborFinset v := by
    ext w
    simp [mem_neighborFinset]
  rw [heq, Finset.card_sdiff_of_subset hsub]
  have := Finset.card_le_card hsub
  omega

lemma decomp_of_sub {V : Type} [Fintype V] [DecidableEq V] (G F : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel F.Adj]
    (hle : F ≤ G) (hG : ∀ v, G.degree v = 4) (hF : ∀ v, F.degree v = 2)
    (hc1 : F.Connected) (hc2 : (G \ F).Connected) :
    ∃ (u : Fin 2 → V) (c : ∀ j, G.Walk (u j) (u j)), (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges) := by
  classical
  have hle2 : G \ F ≤ G := sdiff_le
  have hF2 : ∀ v, (G \ F).degree v = 2 := by
    intro v
    have := sdiff_degree G F hle v
    rw [hG v, hF v] at this
    omega
  obtain ⟨u1, c1, h1H, h1s, h1c⟩ := ham_of_sub G F hle hF hc1
  obtain ⟨u2, c2, h2H, h2s, h2c⟩ := ham_of_sub G (G \ F) hle2 hF2 hc2
  have hdisj : ∀ e ∈ c1.edges, e ∉ c2.edges := by
    intro e he1 he2
    have a1 := h1s e he1
    have a2 := h2s e he2
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet] at a1 a2
      exact ((sdiff_adj _ _ _ _).1 a2).2 a1
  refine ⟨![u1, u2], fun j => Fin.cases (motive := fun j => G.Walk (![u1, u2] j) (![u1, u2] j)) c1
    (fun i => Fin.cases (motive := fun i : Fin 1 => G.Walk (![u1, u2] i.succ) (![u1, u2] i.succ))
      c2 (fun k => k.elim0) i) j, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact h1H
    · exact h2H
  · intro j₁ j₂ hne e he1 he2
    fin_cases j₁ <;> fin_cases j₂
    · exact hne rfl
    · exact hdisj e he1 he2
    · exact hdisj e he2 he1
    · exact hne rfl
  · intro e he
    by_cases hF' : e ∈ F.edgeSet
    · exact ⟨0, h1c e hF'⟩
    · refine ⟨1, h2c e ?_⟩
      induction e using Sym2.ind with
      | _ x y =>
        rw [mem_edgeSet] at he hF' ⊢
        exact (sdiff_adj _ _ _ _).2 ⟨he, hF'⟩

def sqB {n m : ℕ} (c : Fin m → Option (ZMod n)) (p : ZMod n × Fin m) : Prop := c p.2 = some p.1

def band {n m : ℕ} (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n)) :
    SimpleGraph (ZMod n × Fin m) :=
  SimpleGraph.fromRel fun p q =>
    (q = astep p ∧ ¬ sqB c p ∧ ¬ ∃ r, sqB c r ∧ bstep hm s r = p) ∨
    (q = bstep hm s p ∧ (sqB c p ∨ sqB c (p.1 - 1, p.2)))

lemma band_le {n m : ℕ} (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n)) :
    band hm s c ≤ tor n m hm s := by
  intro p q h
  rw [band, SimpleGraph.fromRel_adj] at h
  rw [tor, SimpleGraph.fromRel_adj]
  refine ⟨h.1, ?_⟩
  rcases h.2 with (⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨h1, _⟩)
  · exact Or.inl (Or.inl h1)
  · exact Or.inl (Or.inr h1)
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h1)

lemma band_hd2 {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))
    [DecidableRel (tor n m hm s).Adj] [DecidableRel (band hm s c).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4) (h2 : ∀ v, (band hm s c).degree v = 2)
    (hc1 : (band hm s c).Connected) (hc2 : (tor n m hm s \ band hm s c).Connected) :
    HD2 (tor n m hm s) :=
  decomp_of_sub _ _ (band_le hm s c) h4 h2 hc1 hc2

lemma tor_degree_four {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {a b : A} {n m : ℕ}
    [NeZero n] (hn : addOrderOf a = n) (hm : 0 < m) (s : ℕ) (hs : m • b = s • a)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a)
    (hgen : ∀ x : A, ∃ i j : ℕ, x = i • a + j • b)
    (h0 : (0 : A) ∉ ({a, -a, b, -b} : Finset A))
    (hsym : ∀ x ∈ ({a, -a, b, -b} : Finset A), -x ∈ ({a, -a, b, -b} : Finset A))
    (hcard : ({a, -a, b, -b} : Finset A).card = 4)
    [DecidableRel (tor n m hm (s : ZMod n)).Adj] (p : ZMod n × Fin m) :
    (tor n m hm (s : ZMod n)).degree p = 4 := by
  classical
  have h := (torIso hn hm s hs hmin hgen).degree_eq p
  rw [OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_degree_eq h0 hsym, hcard] at h
  rw [← h]

end AlspachW15

namespace AlspachW15
open SimpleGraph

section steps
variable {n m : ℕ}

def aback (p : ZMod n × Fin m) : ZMod n × Fin m := (p.1 - 1, p.2)

def bback (hm : 0 < m) (s : ZMod n) (p : ZMod n × Fin m) : ZMod n × Fin m :=
  if p.2.val = 0 then (p.1 - s, ⟨m - 1, by omega⟩)
  else (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)

lemma astep_aback (p : ZMod n × Fin m) : astep (aback p) = p := by
  simp [astep, aback]

lemma aback_astep (p : ZMod n × Fin m) : aback (astep p) = p := by
  simp [astep, aback]

lemma bstep_bback (hm : 0 < m) (s : ZMod n) (p : ZMod n × Fin m) :
    bstep hm s (bback hm s p) = p := by
  obtain ⟨i, j⟩ := p
  rcases Nat.eq_zero_or_pos j.val with h | h
  · have hb : bback hm s (i, j) = (i - s, ⟨m - 1, by omega⟩) := by
      unfold bback; rw [if_pos h]
    rw [hb]; unfold bstep; rw [dif_neg (show ¬ (m - 1 + 1 < m) by omega)]
    exact Prod.ext (sub_add_cancel i s) (Fin.ext (by simp only [Fin.val_mk]; omega))
  · have hb : bback hm s (i, j) = (i, ⟨j.val - 1, by omega⟩) := by
      unfold bback; rw [if_neg (show ¬ (j.val = 0) by omega)]
    rw [hb]; unfold bstep; rw [dif_pos (show j.val - 1 + 1 < m by omega)]
    exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega))

lemma bback_bstep (hm : 0 < m) (s : ZMod n) (p : ZMod n × Fin m) :
    bback hm s (bstep hm s p) = p := by
  obtain ⟨i, j⟩ := p
  by_cases h : j.val + 1 < m
  · have hb : bstep hm s (i, j) = (i, ⟨j.val + 1, h⟩) := by unfold bstep; rw [dif_pos h]
    rw [hb]; unfold bback; rw [if_neg (show ¬ (j.val + 1 = 0) by omega)]
    exact Prod.ext rfl (Fin.ext (by simp only [Fin.val_mk]; omega))
  · have hb : bstep hm s (i, j) = (i + s, ⟨0, hm⟩) := by unfold bstep; rw [dif_neg h]
    rw [hb]; unfold bback; rw [if_pos rfl]
    exact Prod.ext (add_sub_cancel_right i s) (Fin.ext (by simp only [Fin.val_mk]; omega))

lemma astep_bstep (hm : 0 < m) (s : ZMod n) (p : ZMod n × Fin m) :
    astep (bstep hm s p) = bstep hm s (astep p) := by
  obtain ⟨i, j⟩ := p
  unfold astep bstep
  by_cases h : j.val + 1 < m
  · simp [h]
  · simp [h]; ring

lemma aback_bback (hm : 0 < m) (s : ZMod n) (p : ZMod n × Fin m) :
    aback (bback hm s p) = bback hm s (aback p) := by
  obtain ⟨i, j⟩ := p
  unfold aback bback
  by_cases h : j.val = 0
  · simp [h]; ring
  · simp [h]

lemma astep_inj {p q : ZMod n × Fin m} (h : astep p = astep q) : p = q := by
  rw [← aback_astep p, h, aback_astep]

lemma bstep_inj {hm : 0 < m} {s : ZMod n} {p q : ZMod n × Fin m}
    (h : bstep hm s p = bstep hm s q) : p = q := by
  rw [← bback_bstep hm s p, h, bback_bstep]

lemma tor_adj_iff (hm : 0 < m) (s : ZMod n) (p q : ZMod n × Fin m) :
    (tor n m hm s).Adj p q ↔
      p ≠ q ∧ (q = astep p ∨ q = aback p ∨ q = bstep hm s p ∨ q = bback hm s p) := by
  rw [tor, fromRel_adj]
  have e1 : p = astep q ↔ q = aback p := by
    constructor
    · rintro rfl; rw [aback_astep]
    · rintro rfl; rw [astep_aback]
  have e2 : p = bstep hm s q ↔ q = bback hm s p := by
    constructor
    · rintro rfl; rw [bback_bstep]
    · rintro rfl; rw [bstep_bback]
  rw [e1, e2]
  tauto

end steps

section four
variable {α : Type} [DecidableEq α]

lemma four_distinct {w x y z : α} (h : ({w, x, y, z} : Finset α).card = 4) :
    w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e
  · rw [Finset.insert_eq_of_mem (by simp)] at h
    have := Finset.card_le_three (a := w) (b := y) (c := z); omega
  · rw [Finset.insert_eq_of_mem (by simp)] at h
    have := Finset.card_le_three (a := x) (b := w) (c := z); omega
  · rw [Finset.insert_eq_of_mem (by simp)] at h
    have := Finset.card_le_three (a := x) (b := y) (c := w); omega
  · rw [show ({w, x, x, z} : Finset α) = {w, x, z} by
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at h
    have := Finset.card_le_three (a := w) (b := x) (c := z); omega
  · rw [show ({w, x, y, x} : Finset α) = {w, y, x} by
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at h
    have := Finset.card_le_three (a := w) (b := y) (c := x); omega
  · rw [show ({w, x, y, y} : Finset α) = {w, x, y} by
      ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto] at h
    have := Finset.card_le_three (a := w) (b := x) (c := y); omega

lemma card_filter_four {w x y z : α} (P : α → Prop) [DecidablePred P]
    (h : w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z) :
    (({w, x, y, z} : Finset α).filter P).card =
      (if P w then 1 else 0) + (if P x then 1 else 0) + (if P y then 1 else 0) +
        (if P z then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  rw [Finset.card_filter, Finset.sum_insert (by simp [h1, h2, h3]),
    Finset.sum_insert (by simp [h4, h5]), Finset.sum_insert (by simp [h6]),
    Finset.sum_singleton]
  ring

end four

section deg
variable {n m : ℕ} [NeZero n]

lemma tor_nbrs_distinct (hm : 0 < m) (s : ZMod n) [DecidableRel (tor n m hm s).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4) (p : ZMod n × Fin m) :
    (astep p ≠ aback p ∧ astep p ≠ bstep hm s p ∧ astep p ≠ bback hm s p ∧
      aback p ≠ bstep hm s p ∧ aback p ≠ bback hm s p ∧ bstep hm s p ≠ bback hm s p) ∧
    (p ≠ astep p ∧ p ≠ aback p ∧ p ≠ bstep hm s p ∧ p ≠ bback hm s p) := by
  classical
  have hsub : (tor n m hm s).neighborFinset p ⊆
      ({astep p, aback p, bstep hm s p, bback hm s p} : Finset _) := by
    intro q hq
    rw [mem_neighborFinset, tor_adj_iff] at hq
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact hq.2
  have hc : (tor n m hm s).neighborFinset p =
      ({astep p, aback p, bstep hm s p, bback hm s p} : Finset _) := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [card_neighborFinset_eq_degree, h4]
    exact Finset.card_le_four
  have hcard : ({astep p, aback p, bstep hm s p, bback hm s p} : Finset _).card = 4 := by
    rw [← hc, card_neighborFinset_eq_degree, h4]
  refine ⟨four_distinct hcard, ?_⟩
  have hnot : p ∉ (tor n m hm s).neighborFinset p := by
    rw [mem_neighborFinset]; exact (tor n m hm s).irrefl
  rw [hc] at hnot
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
  exact hnot

variable (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

lemma sqB_bback_iff (p : ZMod n × Fin m) :
    (∃ r, sqB c r ∧ bstep hm s r = p) ↔ sqB c (bback hm s p) := by
  constructor
  · rintro ⟨r, hr, rfl⟩; rwa [bback_bstep]
  · intro h; exact ⟨_, h, bstep_bback hm s p⟩

lemma band_adj_iff (p q : ZMod n × Fin m) :
    (band hm s c).Adj p q ↔ p ≠ q ∧
      ((q = astep p ∧ (¬ sqB c p ∧ ¬ sqB c (bback hm s p))) ∨
       (q = bstep hm s p ∧ (sqB c p ∨ sqB c (aback p))) ∨
       (p = astep q ∧ (¬ sqB c q ∧ ¬ sqB c (bback hm s q))) ∨
       (p = bstep hm s q ∧ (sqB c q ∨ sqB c (aback q)))) := by
  rw [band, fromRel_adj, sqB_bback_iff hm s c p, sqB_bback_iff hm s c q]
  show _ ∧ (((_ ∧ _ ∧ _) ∨ (_ ∧ (_ ∨ sqB c (aback p)))) ∨
    ((_ ∧ _ ∧ _) ∨ (_ ∧ (_ ∨ sqB c (aback q))))) ↔ _
  tauto

lemma band_adj_nbrs [DecidableRel (tor n m hm s).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4) (p : ZMod n × Fin m) :
    ((band hm s c).Adj p (astep p) ↔ ¬ sqB c p ∧ ¬ sqB c (bback hm s p)) ∧
    ((band hm s c).Adj p (aback p) ↔
      ¬ sqB c (aback p) ∧ ¬ sqB c (bback hm s (aback p))) ∧
    ((band hm s c).Adj p (bstep hm s p) ↔ sqB c p ∨ sqB c (aback p)) ∧
    ((band hm s c).Adj p (bback hm s p) ↔
      sqB c (bback hm s p) ∨ sqB c (aback (bback hm s p))) := by
  obtain ⟨⟨d1, d2, d3, d4, d5, d6⟩, ⟨e1, e2, e3, e4⟩⟩ := tor_nbrs_distinct hm s h4 p
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [band_adj_iff]
  · constructor
    · rintro ⟨_, ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact h
      · exact absurd h d2
      · have := congrArg aback h; rw [aback_astep] at this; exact absurd this.symm d1
      · have := congrArg (bback hm s) h; rw [bback_bstep] at this; exact absurd this.symm d3
    · intro h; exact ⟨e1, Or.inl ⟨rfl, h⟩⟩
  · constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩⟩
      · exact absurd h.symm d1
      · exact absurd h d4
      · exact h
      · have := congrArg (bback hm s) h; rw [bback_bstep] at this; exact absurd this.symm d5
    · intro h
      exact ⟨e2, Or.inr (Or.inr (Or.inl ⟨(astep_aback p).symm, h⟩))⟩
  · constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩
      · exact absurd h.symm d2
      · exact h
      · have := congrArg aback h; rw [aback_astep] at this; exact absurd this d4
      · have := congrArg (bback hm s) h; rw [bback_bstep] at this; exact absurd this.symm d6
    · intro h; exact ⟨e3, Or.inr (Or.inl ⟨rfl, h⟩)⟩
  · constructor
    · rintro ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩⟩
      · exact absurd h.symm d3
      · exact absurd h.symm d6
      · have := congrArg aback h; rw [aback_astep] at this; exact absurd this d5
      · exact h
    · intro h; exact ⟨e4, Or.inr (Or.inr (Or.inr ⟨(bstep_bback hm s p).symm, h⟩))⟩

def ValidSq : Prop := ∀ q, sqB c q → ¬ sqB c (bstep hm s q)

lemma sqB_aback_not (hn : 2 ≤ n) (q : ZMod n × Fin m) : ¬ (sqB c q ∧ sqB c (aback q)) := by
  rintro ⟨h1, h2⟩
  simp only [sqB, aback] at h1 h2
  rw [h1] at h2
  have h3 : q.1 = q.1 - 1 := Option.some_injective _ h2
  have h10 : (1 : ZMod n) = 0 := by linear_combination h3
  haveI : Fact (1 < n) := ⟨by omega⟩
  exact one_ne_zero h10

lemma band_degree_two (hn : 2 ≤ n) [DecidableRel (tor n m hm s).Adj]
    [DecidableRel (band hm s c).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4) (hval : ValidSq hm s c) (p : ZMod n × Fin m) :
    (band hm s c).degree p = 2 := by
  classical
  obtain ⟨hd, _⟩ := tor_nbrs_distinct hm s h4 p
  obtain ⟨a1, a2, a3, a4⟩ := band_adj_nbrs hm s c h4 p
  rw [aback_bback] at a4
  have hnb : (band hm s c).neighborFinset p =
      ({astep p, aback p, bstep hm s p, bback hm s p} : Finset _).filter ((band hm s c).Adj p) := by
    ext q
    simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      refine ⟨?_, h⟩
      exact ((tor_adj_iff hm s p q).1 (band_le hm s c h)).2
    · exact fun h => h.2
  rw [← card_neighborFinset_eq_degree, hnb, card_filter_four _ hd]
  rw [if_congr a1 rfl rfl, if_congr a2 rfl rfl, if_congr a3 rfl rfl, if_congr a4 rfl rfl]
  have v1 := sqB_aback_not c hn p
  have v2 := sqB_aback_not c hn (bback hm s p)
  have v3 := hval (bback hm s p)
  have v4 := hval (bback hm s (aback p))
  rw [bstep_bback] at v3 v4
  rw [aback_bback] at v2
  by_cases b1 : sqB c p <;> by_cases b2 : sqB c (aback p) <;>
    by_cases b3 : sqB c (bback hm s p) <;> by_cases b4 : sqB c (bback hm s (aback p)) <;>
    simp_all

end deg

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma iter_reach {V : Type} (H : SimpleGraph V) (f : V → V) (p : V) (k : ℕ)
    (h : ∀ t < k, H.Adj (f^[t] p) (f^[t+1] p)) : ∀ t ≤ k, H.Reachable p (f^[t] p) := by
  intro t ht
  induction t with
  | zero => exact Reachable.refl _
  | succ t ih => exact (ih (by omega)).trans (h t (by omega)).reachable

section
variable {n m : ℕ}

lemma astep_iter (p : ZMod n × Fin m) (t : ℕ) : astep^[t] p = (p.1 + t, p.2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [astep, Nat.cast_succ]
    ring_nf

lemma bstep_of_lt (hm : 0 < m) (s : ZMod n) (i : ZMod n) (j : ℕ) (h : j + 1 < m) :
    bstep hm s (i, ⟨j, by omega⟩) = (i, ⟨j + 1, h⟩) := by
  unfold bstep
  rw [dif_pos (show j + 1 < m from h)]

lemma bstep_top (hm : 0 < m) (s : ZMod n) (i : ZMod n) :
    bstep hm s (i, ⟨m - 1, by omega⟩) = (i + s, ⟨0, hm⟩) := by
  unfold bstep
  rw [dif_neg (show ¬ (m - 1 + 1 < m) by omega)]

lemma bstep_iter (hm : 0 < m) (s : ZMod n) (i : ZMod n) (j t : ℕ) (h : j + t < m) :
    (bstep hm s)^[t] (i, ⟨j, by omega⟩) = (i, ⟨j + t, h⟩) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih (by omega), bstep_of_lt hm s i (j + t) (by omega)]
    rfl

lemma row_reach (H : SimpleGraph (ZMod n × Fin m)) (x : ZMod n) (j : Fin m) (k : ℕ)
    (hadj : ∀ t < k, H.Adj (x + t, j) (astep (x + t, j))) :
    H.Reachable (x, j) (x + k, j) := by
  have := iter_reach H astep (x, j) k (by
    intro t ht
    rw [Function.iterate_succ_apply', astep_iter]
    exact hadj t ht) k le_rfl
  rwa [astep_iter] at this

lemma col_reach (H : SimpleGraph (ZMod n × Fin m)) (hm : 0 < m) (s : ZMod n) (i : ZMod n)
    (j k : ℕ) (h : j + k < m)
    (hadj : ∀ t, t < k → ∀ (ht : j + t < m),
      H.Adj (i, ⟨j + t, ht⟩) (bstep hm s (i, ⟨j + t, ht⟩))) :
    H.Reachable (i, ⟨j, by omega⟩) (i, ⟨j + k, h⟩) := by
  rw [← bstep_iter hm s i j k h]
  apply iter_reach H (bstep hm s) _ k _ k le_rfl
  intro t ht
  rw [Function.iterate_succ_apply', bstep_iter hm s i j t (by omega)]
  exact hadj t ht _

variable [NeZero n]

lemma natCast_inj_lt {x y : ℕ} (hx : x < n) (hy : y < n) (h : (x : ZMod n) = y) : x = y := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

lemma add_natCast_inj {x : ZMod n} {t u : ℕ} (ht : t < n) (hu : u < n)
    (h : x + t = x + u) : t = u :=
  natCast_inj_lt ht hu (add_left_cancel h)

lemma row_one_gap (H : SimpleGraph (ZMod n × Fin m)) (j : Fin m) (e : ZMod n)
    (hedge : ∀ i : ZMod n, i ≠ e → H.Adj (i, j) (astep (i, j))) :
    ∀ i, H.Reachable (e + 1, j) (i, j) := by
  intro i
  have hk := ZMod.val_lt (i - e - 1)
  have hi : e + 1 + ((i - e - 1).val : ZMod n) = i := by
    rw [ZMod.natCast_zmod_val]; ring
  rw [← hi]
  apply row_reach
  intro t ht
  apply hedge
  intro heq
  have h1 : e + ((t + 1 : ℕ) : ZMod n) = e + ((0 : ℕ) : ZMod n) := by
    push_cast; linear_combination heq
  have := add_natCast_inj (by omega) (by omega) h1
  omega

lemma row_arc (H : SimpleGraph (ZMod n × Fin m)) (j : Fin m) (x y : ZMod n)
    (hed : ∀ i : ZMod n, i ≠ x → i ≠ y → H.Adj (i, j) (astep (i, j))) :
    ∀ t ≤ (y - x - 1).val, H.Reachable (x + 1, j) (x + 1 + t, j) := by
  intro t ht
  have hlt := ZMod.val_lt (y - x - 1)
  apply row_reach
  intro t' ht'
  apply hed
  · intro heq
    have h1 : x + ((t' + 1 : ℕ) : ZMod n) = x + ((0 : ℕ) : ZMod n) := by
      push_cast; linear_combination heq
    have := add_natCast_inj (by omega) (by omega) h1
    omega
  · intro heq
    have h1 : x + 1 + ((t' : ℕ) : ZMod n) = x + 1 + (((y - x - 1).val : ℕ) : ZMod n) := by
      rw [ZMod.natCast_zmod_val, heq]; ring
    have := add_natCast_inj (by omega) hlt h1
    omega

lemma row_two_gaps (H : SimpleGraph (ZMod n × Fin m)) (j : Fin m) (e1 e2 : ZMod n)
    (hne : e1 ≠ e2) (hedge : ∀ i : ZMod n, i ≠ e1 → i ≠ e2 → H.Adj (i, j) (astep (i, j))) :
    ∀ i, (H.Reachable (e1 + 1, j) (i, j) ∧ H.Reachable (e2, j) (i, j)) ∨
      (H.Reachable (e2 + 1, j) (i, j) ∧ H.Reachable (e1, j) (i, j)) := by
  have hedge' : ∀ i : ZMod n, i ≠ e2 → i ≠ e1 → H.Adj (i, j) (astep (i, j)) :=
    fun i h1 h2 => hedge i h2 h1
  intro i
  have hw := ZMod.val_lt (e2 - e1 - 1)
  have hw' := ZMod.val_lt (e1 - e2 - 1)
  have hu := ZMod.val_lt (i - e1 - 1)
  have cw : (((e2 - e1 - 1).val : ℕ) : ZMod n) = e2 - e1 - 1 := ZMod.natCast_zmod_val _
  have cw' : (((e1 - e2 - 1).val : ℕ) : ZMod n) = e1 - e2 - 1 := ZMod.natCast_zmod_val _
  have cu : (((i - e1 - 1).val : ℕ) : ZMod n) = i - e1 - 1 := ZMod.natCast_zmod_val _
  have end1 : e1 + 1 + (((e2 - e1 - 1).val : ℕ) : ZMod n) = e2 := by rw [cw]; ring
  have end2 : e2 + 1 + (((e1 - e2 - 1).val : ℕ) : ZMod n) = e1 := by rw [cw']; ring
  have hsum : (e2 - e1 - 1).val + (e1 - e2 - 1).val + 2 = n := by
    have h0 : (((e2 - e1 - 1).val + (e1 - e2 - 1).val + 2 : ℕ) : ZMod n) = 0 := by
      push_cast; rw [cw, cw']; ring
    rw [ZMod.natCast_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    rcases k with _ | _ | _ | k
    · omega
    · omega
    · exfalso
      have e1' : (e2 - e1 - 1).val = n - 1 := by omega
      have hn1 : (((n - 1 : ℕ)) : ZMod n) = -1 := by
        have : ((n - 1 + 1 : ℕ) : ZMod n) = 0 := by
          rw [Nat.sub_add_cancel (NeZero.pos n), ZMod.natCast_self]
        push_cast at this; linear_combination this
      apply hne
      have := cw; rw [e1', hn1] at this; linear_combination this
    · exfalso; nlinarith
  by_cases hle : (i - e1 - 1).val ≤ (e2 - e1 - 1).val
  · left
    have r1 := row_arc H j e1 e2 hedge _ hle
    have r2 := row_arc H j e1 e2 hedge _ le_rfl
    have hi : e1 + 1 + (((i - e1 - 1).val : ℕ) : ZMod n) = i := by rw [cu]; ring
    rw [hi] at r1; rw [end1] at r2
    exact ⟨r1, r2.symm.trans r1⟩
  · right
    have hle2 : (i - e1 - 1).val - (e2 - e1 - 1).val - 1 ≤ (e1 - e2 - 1).val := by omega
    have r1 := row_arc H j e2 e1 hedge' _ hle2
    have r2 := row_arc H j e2 e1 hedge' _ le_rfl
    have hd : (i - e1 - 1).val = (e2 - e1 - 1).val + 1 +
        ((i - e1 - 1).val - (e2 - e1 - 1).val - 1) := by omega
    have hi : e2 + 1 + ((((i - e1 - 1).val - (e2 - e1 - 1).val - 1 : ℕ)) : ZMod n) = i := by
      have hc := congrArg (fun k : ℕ => (k : ZMod n)) hd
      simp only [Nat.cast_add, Nat.cast_one] at hc
      rw [cu, cw] at hc
      linear_combination -hc
    rw [hi] at r1; rw [end2] at r2
    exact ⟨r1, r2.symm.trans r1⟩

end

section chain
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

lemma bback_of_pos (i : ZMod n) (j : ℕ) (hj : j < m) (h0 : 0 < j) :
    bback hm s (i, ⟨j, hj⟩) = (i, ⟨j - 1, by omega⟩) := by
  unfold bback; rw [if_neg (by simp only; omega)]

lemma bback_zero (i : ZMod n) : bback hm s (i, ⟨0, hm⟩) = (i - s, ⟨m - 1, by omega⟩) := by
  unfold bback; rw [if_pos rfl]

lemma c_congr {a b : ℕ} (ha : a < m) (hb : b < m) (h : a = b) : c ⟨a, ha⟩ = c ⟨b, hb⟩ := by
  subst h; rfl

theorem band_connected_chain (hn : 3 ≤ n) (hm2 : 2 ≤ m) [DecidableRel (tor n m hm s).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4) (hval : ValidSq hm s c)
    (hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, c ⟨j, by omega⟩ = some x)
    (hseam : c ⟨m - 1, by omega⟩ = none) : (band hm s c).Connected := by
  have hH : ∀ (i : ZMod n) (j : ℕ) (hj : j < m), c ⟨j, hj⟩ ≠ some i →
      (∀ (hj0 : 0 < j), c ⟨j - 1, by omega⟩ ≠ some i) →
      (band hm s c).Adj (i, ⟨j, hj⟩) (astep (i, ⟨j, hj⟩)) := by
    intro i j hj h1 h2
    refine ((band_adj_nbrs hm s c h4 (i, ⟨j, hj⟩)).1).2 ⟨h1, ?_⟩
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [bback_zero hm s i]
      show ¬ c ⟨m - 1, _⟩ = some (i - s)
      rw [hseam]; simp
    · rw [bback_of_pos hm s i j hj hj0]
      exact h2 hj0
  have hV : ∀ (x : ZMod n) (j : ℕ) (hj : j + 1 < m), c ⟨j, by omega⟩ = some x →
      (band hm s c).Adj (x, ⟨j, by omega⟩) (x, ⟨j + 1, hj⟩) ∧
      (band hm s c).Adj (x + 1, ⟨j, by omega⟩) (x + 1, ⟨j + 1, hj⟩) := by
    intro x j hj hx
    constructor
    · have := ((band_adj_nbrs hm s c h4 (x, ⟨j, by omega⟩)).2.2.1).2 (Or.inl hx)
      rwa [bstep_of_lt hm s x j hj] at this
    · have := ((band_adj_nbrs hm s c h4 (x + 1, ⟨j, by omega⟩)).2.2.1).2 (Or.inr (by
        show c ⟨j, _⟩ = some (x + 1 - 1)
        rw [add_sub_cancel_right]; exact hx))
      rwa [bstep_of_lt hm s (x + 1) j hj] at this
  obtain ⟨x0, hx0⟩ := hfull 0 (by omega)
  have key : ∀ (j : ℕ) (hj : j < m) (i : ZMod n),
      (band hm s c).Reachable (x0 + 1, ⟨0, hm⟩) (i, ⟨j, hj⟩) := by
    intro j
    induction j with
    | zero =>
      intro hj i
      refine row_one_gap _ ⟨0, hj⟩ x0 (fun i hi => hH i 0 hj ?_ (fun h => absurd h (lt_irrefl 0))) i
      rw [hx0]; exact fun h => hi (Option.some_injective _ h).symm
    | succ j ih =>
      intro hj i
      obtain ⟨xj, hxj⟩ := hfull j hj
      have r1 := (ih (by omega) xj).trans (hV xj j hj hxj).1.reachable
      have r2 := (ih (by omega) (xj + 1)).trans (hV xj j hj hxj).2.reachable
      have hnot : c ⟨j + 1, hj⟩ ≠ some xj := by
        have := hval (xj, ⟨j, by omega⟩) hxj
        rwa [bstep_of_lt hm s xj j hj] at this
      have hprev : ∀ i, xj ≠ i → ∀ (hj0 : 0 < j + 1), c ⟨j + 1 - 1, by omega⟩ ≠ some i := by
        intro i hi _
        rw [c_congr c _ (by omega) (show j + 1 - 1 = j by omega), hxj]
        exact fun h => hi (Option.some_injective _ h)
      by_cases htop : j + 2 < m
      · obtain ⟨y, hy⟩ := hfull (j + 1) htop
        have hne : xj ≠ y := fun h => hnot (by rw [hy, h])
        rcases row_two_gaps _ ⟨j + 1, hj⟩ xj y hne (fun i h1 h2 => hH i (j + 1) hj
          (by rw [hy]; exact fun h => h2 (Option.some_injective _ h).symm)
          (hprev i (Ne.symm h1))) i with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact r2.trans h1
        · exact r1.trans h2
      · have hnone : c ⟨j + 1, hj⟩ = none := by
          rw [c_congr c hj (by omega) (show j + 1 = m - 1 by omega)]; exact hseam
        exact r2.trans (row_one_gap _ ⟨j + 1, hj⟩ xj (fun i h1 => hH i (j + 1) hj
          (by rw [hnone]; simp) (hprev i (Ne.symm h1))) i)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(x0 + 1, ⟨0, hm⟩), ?_⟩
  rintro ⟨i, ⟨j, hj⟩⟩
  exact key j hj i

end chain

end AlspachW15

namespace AlspachW15
open SimpleGraph

section loc
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

lemma f2_adj_astep [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (p : ZMod n × Fin m) :
    (tor n m hm s \ band hm s c).Adj p (astep p) ↔ sqB c p ∨ sqB c (bback hm s p) := by
  obtain ⟨_, ⟨e1, _, _, _⟩⟩ := tor_nbrs_distinct hm s h4 p
  rw [sdiff_adj, (band_adj_nbrs hm s c h4 p).1]
  have : (tor n m hm s).Adj p (astep p) := (tor_adj_iff hm s p _).2 ⟨e1, Or.inl rfl⟩
  tauto

lemma f2_adj_bstep [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (p : ZMod n × Fin m) :
    (tor n m hm s \ band hm s c).Adj p (bstep hm s p) ↔ ¬ sqB c p ∧ ¬ sqB c (aback p) := by
  obtain ⟨_, ⟨_, _, e3, _⟩⟩ := tor_nbrs_distinct hm s h4 p
  rw [sdiff_adj, (band_adj_nbrs hm s c h4 p).2.2.1]
  have : (tor n m hm s).Adj p (bstep hm s p) :=
    (tor_adj_iff hm s p _).2 ⟨e3, Or.inr (Or.inr (Or.inl rfl))⟩
  tauto

end loc

section classes
variable {n : ℕ} [NeZero n] (s : ZMod n) (g : ℕ)

structure IsG : Prop where
  pos : 0 < g
  mem : (g : ZMod n) ∈ AddSubgroup.zmultiples s
  min : ∀ k : ℕ, 0 < k → k < g → (k : ZMod n) ∉ AddSubgroup.zmultiples s

variable {s g}

lemma IsG.le (hg : IsG s g) : g ≤ n := by
  by_contra h
  exact hg.min n (NeZero.pos n) (by omega) (by rw [ZMod.natCast_self]; exact zero_mem _)

lemma zm_nat {x : ZMod n} (h : x ∈ AddSubgroup.zmultiples s) : ∃ k : ℕ, x = k • s := by
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h
  have ho : (0 : ℤ) < (addOrderOf s : ℤ) := by exact_mod_cast addOrderOf_pos s
  refine ⟨(z % (addOrderOf s : ℤ)).toNat, ?_⟩
  rw [← hz, ← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ ho.ne'), mod_addOrderOf_zsmul]

lemma IsG.eq (hg : IsG s g) {x y : ZMod n} (hx : x.val < g) (hy : y.val < g)
    (h : x - y ∈ AddSubgroup.zmultiples s) : x = y := by
  have key : ∀ x y : ZMod n, x.val < g → y.val ≤ x.val →
      x - y ∈ AddSubgroup.zmultiples s → x = y := by
    intro x y hx hle h
    have hc : ((x.val - y.val : ℕ) : ZMod n) = x - y := by
      rw [Nat.cast_sub hle, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    by_contra hne
    have hv : x.val ≠ y.val := fun e => hne (ZMod.val_injective n e)
    exact hg.min (x.val - y.val) (by omega) (by omega) (by rw [hc]; exact h)
  rcases le_total y.val x.val with hle | hle
  · exact key x y hx hle h
  · refine (key y x hy hle ?_).symm
    rw [← neg_sub]; exact neg_mem h

lemma IsG.rep (hg : IsG s g) (i : ZMod n) : ∃ k : ℕ, (i + k • s).val < g := by
  have hgn := hg.le
  have hlt : i.val % g < n := lt_of_lt_of_le (Nat.mod_lt _ hg.pos) hgn
  have hmem : ((i.val % g : ℕ) : ZMod n) - i ∈ AddSubgroup.zmultiples s := by
    have e : ((i.val % g : ℕ) : ZMod n) - i = -((i.val / g) • (g : ZMod n)) := by
      have h1 : ((i.val % g + g * (i.val / g) : ℕ) : ZMod n) = i := by
        rw [Nat.mod_add_div, ZMod.natCast_zmod_val]
      push_cast at h1
      rw [nsmul_eq_mul]
      linear_combination h1
    rw [e]
    exact neg_mem (AddSubgroup.nsmul_mem _ hg.mem _)
  obtain ⟨k, hk⟩ := zm_nat hmem
  refine ⟨k, ?_⟩
  rw [← hk, add_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  exact Nat.mod_lt _ hg.pos

end classes

section ports
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)

def bot (i : ZMod n) : ZMod n × Fin m := (i, ⟨0, hm⟩)
def top (i : ZMod n) : ZMod n × Fin m := (i, ⟨m - 1, by omega⟩)

variable {g : ℕ} (H : SimpleGraph (ZMod n × Fin m))

lemma class_chain (hg : IsG s g) (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, g ≤ i.val → H.Reachable (bot hm i) (top hm i)) :
    ∀ r : ZMod n, r.val < g → H.Reachable (top hm r) (bot hm r) := by
  intro r hr
  have hN := addOrderOf_pos s
  have key : ∀ k : ℕ, 1 ≤ k → k ≤ addOrderOf s → H.Reachable (top hm r) (bot hm (r + k • s)) := by
    intro k hk1 hkN
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simpa using hseam r
      · have h1 := ih hk (by omega)
        have hval : g ≤ (r + k • s).val := by
          by_contra hlt
          have := hg.eq (not_le.mp hlt) hr (by
            rw [add_sub_cancel_left]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) _)
          rw [add_eq_left] at this
          exact (nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by omega)) this
        have h2 := (hthru _ hval).trans (hseam (r + k • s))
        rw [add_assoc, ← succ_nsmul] at h2
        exact h1.trans h2
  have := key (addOrderOf s) hN le_rfl
  rwa [addOrderOf_nsmul_eq_zero, add_zero] at this

lemma to_rep (hg : IsG s g) (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, g ≤ i.val → H.Reachable (bot hm i) (top hm i)) (i : ZMod n) :
    ∃ r : ZMod n, r.val < g ∧ H.Reachable (bot hm i) (bot hm r) := by
  classical
  have hex := hg.rep i
  refine ⟨i + Nat.find hex • s, Nat.find_spec hex, ?_⟩
  have key : ∀ k ≤ Nat.find hex, H.Reachable (bot hm i) (bot hm (i + k • s)) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 := ih (by omega)
      have hval : g ≤ (i + k • s).val := by
        have := Nat.find_min hex (show k < Nat.find hex by omega)
        omega
      have h2 := (hthru _ hval).trans (hseam (i + k • s))
      rw [add_assoc, ← succ_nsmul] at h2
      exact h1.trans h2
  exact key _ le_rfl

lemma ports_connected (hg : IsG s g) (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, g ≤ i.val → H.Reachable (bot hm i) (top hm i))
    (hspec : ∀ r : ZMod n, r.val < g → H.Reachable (bot hm 0) (bot hm r))
    (hcover : ∀ v, ∃ i, H.Reachable v (bot hm i) ∨ H.Reachable v (top hm i)) :
    H.Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨bot hm 0, fun v => ?_⟩
  have hb : ∀ i, H.Reachable (bot hm 0) (bot hm i) := by
    intro i
    obtain ⟨r, hr, h⟩ := to_rep hm s H hg hseam hthru i
    exact (hspec r hr).trans h.symm
  obtain ⟨i, h | h⟩ := hcover v
  · exact (hb i).trans h.symm
  · by_cases hi : g ≤ i.val
    · exact ((hb i).trans (hthru i hi)).trans h.symm
    · exact ((hb i).trans (class_chain hm s H hg hseam hthru i (by omega)).symm).trans h.symm

lemma spec_of_T (hg : IsG s g) (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, g ≤ i.val → H.Reachable (bot hm i) (top hm i))
    (hT1 : 2 ≤ g → H.Reachable (bot hm 0) (bot hm 1))
    (hT2 : ∀ k : ℕ, 2 ≤ k → k < g → H.Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n))) :
    ∀ r : ZMod n, r.val < g → H.Reachable (bot hm 0) (bot hm r) := by
  have hgn := hg.le
  have cc := class_chain hm s H hg hseam hthru
  have hval : ∀ k : ℕ, k < g → ((k : ZMod n)).val = k := fun k hk => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  have P : ∀ k : ℕ, k < g → H.Reachable (bot hm 0) (bot hm (k : ZMod n)) ∧
      H.Reachable (bot hm 0) (top hm (k : ZMod n)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hb : H.Reachable (bot hm 0) (bot hm (k : ZMod n)) := by
        rcases Nat.lt_or_ge k 2 with h2 | h2
        · interval_cases k
          · simp
          · simpa using hT1 (by omega)
        · exact (ih (k - 2) (by omega) (by omega)).2.trans (hT2 k h2 hk).symm
      exact ⟨hb, hb.trans (cc _ (by rw [hval k hk]; exact hk)).symm⟩
  intro r hr
  have := (P r.val hr).1
  rwa [ZMod.natCast_zmod_val] at this

end ports

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma fin_mk_eq {m a b : ℕ} (ha : a < m) (hb : b < m) (h : a = b) :
    (⟨a, ha⟩ : Fin m) = ⟨b, hb⟩ := Fin.ext h

section
variable {n : ℕ} [NeZero n]

lemma natCast_ne_of_lt {a b : ℕ} (ha : a < n) (hb : b < n) (h : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := fun e => h (natCast_inj_lt ha hb e)

lemma add_ne_self_of {x : ZMod n} {k : ℕ} (hk0 : 0 < k) (hk : k < n) : x + k ≠ x := by
  intro h
  have : ((k : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by
    push_cast; linear_combination h
  exact absurd (natCast_inj_lt hk (NeZero.pos n) this) (by omega)

end

section
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

lemma vert_f2 [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (j : Fin m) (x k : ℕ) (hcj : c j = some (x : ZMod n)) (hx : x + 1 < n) (hk : k < n)
    (h1 : k ≠ x) (h2 : k ≠ x + 1) :
    (tor n m hm s \ band hm s c).Adj ((k : ZMod n), j) (bstep hm s ((k : ZMod n), j)) := by
  rw [f2_adj_bstep hm s c h4]
  constructor
  · show ¬ c j = some (k : ZMod n)
    rw [hcj]; intro e
    exact natCast_ne_of_lt (by omega) hk (Ne.symm h1) (Option.some_injective _ e)
  · show ¬ c j = some ((k : ZMod n) - 1)
    rw [hcj]; intro e
    have e2 : ((x + 1 : ℕ) : ZMod n) = (k : ZMod n) := by
      push_cast; linear_combination Option.some_injective _ e
    exact natCast_ne_of_lt hx hk (Ne.symm h2) e2

lemma vert_f2_none [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (j : Fin m) (i : ZMod n) (hcj : c j = none) :
    (tor n m hm s \ band hm s c).Adj (i, j) (bstep hm s (i, j)) := by
  rw [f2_adj_bstep hm s c h4]
  constructor
  · show ¬ c j = some i
    rw [hcj]; simp
  · show ¬ c j = some (i - 1)
    rw [hcj]; simp

lemma horiz_bot_f2 [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (j : Fin m) (x : ZMod n) (hcj : c j = some x) :
    (tor n m hm s \ band hm s c).Adj (x, j) (astep (x, j)) := by
  rw [f2_adj_astep hm s c h4]
  exact Or.inl hcj

lemma horiz_top_f2 [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (j : ℕ) (hj : j + 1 < m) (x : ZMod n) (hcj : c ⟨j, by omega⟩ = some x) :
    (tor n m hm s \ band hm s c).Adj (x, ⟨j + 1, hj⟩) (astep (x, ⟨j + 1, hj⟩)) := by
  rw [f2_adj_astep hm s c h4]
  right
  rw [bback_of_pos hm s x (j + 1) hj (by omega)]
  exact hcj

theorem f2_cover (hn : 3 ≤ n) [DecidableRel (tor n m hm s).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, c ⟨j, by omega⟩ = some x)
    (hpm : ∀ (j : ℕ) (hj : j + 2 < m) (x y : ZMod n), c ⟨j, by omega⟩ = some x →
      c ⟨j + 1, by omega⟩ = some y → y = x + 1 ∨ y = x - 1) :
    ∀ v, ∃ i, (tor n m hm s \ band hm s c).Reachable v (bot hm i) ∨
      (tor n m hm s \ band hm s c).Reachable v (top hm i) := by
  set F := tor n m hm s \ band hm s c
  have h1 : ∀ x : ZMod n, x + 1 ≠ x := fun x => by
    have := add_ne_self_of (x := x) (k := 1) (by omega) (by omega); simpa using this
  have h2 : ∀ x : ZMod n, x + 1 + 1 ≠ x := fun x => by
    have := add_ne_self_of (x := x) (k := 2) (by omega) (by omega)
    intro e; apply this; push_cast; linear_combination e
  have key : ∀ (j : ℕ) (hj : j < m) (i : ZMod n),
      ∃ i', F.Reachable (i, ⟨j, hj⟩) (bot hm i') ∨ F.Reachable (i, ⟨j, hj⟩) (top hm i') := by
    intro j
    induction j with
    | zero => intro hj i; exact ⟨i, Or.inl (Reachable.refl _)⟩
    | succ j ih =>
      intro hj i
      by_cases htop : j + 2 < m
      · obtain ⟨x, hx⟩ := hfull j (by omega)
        have down : ∀ i' : ZMod n, i' ≠ x → i' ≠ x + 1 →
            ∃ i'', F.Reachable (i', ⟨j + 1, hj⟩) (bot hm i'') ∨
              F.Reachable (i', ⟨j + 1, hj⟩) (top hm i'') := by
          intro i' ha hb
          have hadj : F.Adj (i', ⟨j, by omega⟩) (bstep hm s (i', ⟨j, by omega⟩)) := by
            rw [f2_adj_bstep hm s c h4]
            constructor
            · show ¬ c ⟨j, _⟩ = some i'
              rw [hx]; exact fun e => ha (Option.some_injective _ e).symm
            · show ¬ c ⟨j, _⟩ = some (i' - 1)
              rw [hx]; intro e
              exact hb (by rw [Option.some_injective _ e]; ring)
          rw [bstep_of_lt hm s i' j hj] at hadj
          obtain ⟨i'', h⟩ := ih (by omega) i'
          exact ⟨i'', h.imp (fun h' => hadj.symm.reachable.trans h')
            (fun h' => hadj.symm.reachable.trans h')⟩
        by_cases hi : i ≠ x ∧ i ≠ x + 1
        · exact down i hi.1 hi.2
        · -- `i` is a top corner of the square in band `j`
          have htopx : F.Adj (x, ⟨j + 1, hj⟩) (x + 1, ⟨j + 1, hj⟩) :=
            horiz_top_f2 hm s c h4 j hj x hx
          have hix : F.Reachable (i, ⟨j + 1, hj⟩) (x + 1, ⟨j + 1, hj⟩) := by
            have : i = x ∨ i = x + 1 := by tauto
            rcases this with rfl | rfl
            · exact htopx.reachable
            · exact Reachable.refl _
          obtain ⟨y, hy⟩ := hfull (j + 1) htop
          rcases hpm j htop x y hx hy with rfl | rfl
          · have hb : F.Adj (x + 1, ⟨j + 1, hj⟩) (x + 1 + 1, ⟨j + 1, hj⟩) :=
              horiz_bot_f2 hm s c h4 ⟨j + 1, hj⟩ (x + 1) hy
            obtain ⟨i'', h⟩ := down (x + 1 + 1) (h2 x) (h1 (x + 1))
            exact ⟨i'', h.imp (fun h' => (hix.trans hb.reachable).trans h')
              (fun h' => (hix.trans hb.reachable).trans h')⟩
          · have hb : F.Adj (x - 1, ⟨j + 1, hj⟩) (x, ⟨j + 1, hj⟩) := by
              have := horiz_bot_f2 hm s c h4 ⟨j + 1, hj⟩ (x - 1) hy
              have ea : astep ((x - 1, ⟨j + 1, hj⟩) : ZMod n × Fin m) = (x, ⟨j + 1, hj⟩) := by
                simp [astep]
              rwa [ea] at this
            have hix' : F.Reachable (i, ⟨j + 1, hj⟩) (x, ⟨j + 1, hj⟩) :=
              hix.trans htopx.reachable.symm
            obtain ⟨i'', h⟩ := down (x - 1) (by
                intro e; apply h1 (x - 1); rw [sub_add_cancel]; exact e.symm) (by
                intro e; apply h2 (x - 1); rw [sub_add_cancel, ← e])
            exact ⟨i'', h.imp (fun h' => (hix'.trans hb.reachable.symm).trans h')
              (fun h' => (hix'.trans hb.reachable.symm).trans h')⟩
      · refine ⟨i, Or.inr ?_⟩
        have e : (⟨j + 1, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
        rw [e]
        exact Reachable.refl _
  rintro ⟨i, ⟨j, hj⟩⟩
  exact key j hj i

end

end AlspachW15

namespace AlspachW15
open SimpleGraph

def cC (n m K : ℕ) (j : Fin m) : Option (ZMod n) :=
  if j.val < 2 * K then some ((j.val % 2 : ℕ) : ZMod n)
  else if j.val + 1 < m then some ((j.val - 2 * K : ℕ) : ZMod n)
  else none

section cvals
variable {n m K : ℕ}

lemma cC_lo (j : ℕ) (hj : j < m) (hjK : j < 2 * K) :
    cC n m K ⟨j, hj⟩ = some ((j % 2 : ℕ) : ZMod n) := by
  simp only [cC, hjK, if_true]

lemma cC_hi (j : ℕ) (hj : j + 1 < m) (hjK : 2 * K ≤ j) :
    cC n m K ⟨j, by omega⟩ = some ((j - 2 * K : ℕ) : ZMod n) := by
  simp only [cC, show ¬ (j < 2 * K) by omega, hj, if_true, if_false]

lemma cC_seam (hm : 0 < m) (hK : 2 * K < m) : cC n m K ⟨m - 1, by omega⟩ = none := by
  simp only [cC, show ¬ (m - 1 < 2 * K) by omega, show ¬ (m - 1 + 1 < m) by omega, if_false]

lemma cC_mod2 (j : ℕ) (hj : j + 1 < m) (hjK : j ≤ 2 * K + 1) :
    cC n m K ⟨j, by omega⟩ = some ((j % 2 : ℕ) : ZMod n) := by
  by_cases h : j < 2 * K
  · exact cC_lo j _ h
  · rw [cC_hi j hj (by omega)]
    congr 2
    omega

lemma cC_some (j : ℕ) (hj : j + 1 < m) :
    ∃ x : ℕ, cC n m K ⟨j, by omega⟩ = some (x : ZMod n) ∧ (j < 2 * K → x ≤ 1) ∧
      (2 * K ≤ j → x = j - 2 * K) := by
  by_cases h : j < 2 * K
  · exact ⟨j % 2, cC_lo j _ h, fun _ => by omega, fun h' => by omega⟩
  · exact ⟨j - 2 * K, cC_hi j hj (by omega), fun h' => by omega, fun _ => rfl⟩

end cvals

section rule
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

lemma valid_of_pm (hn : 3 ≤ n)
    (hpm : ∀ (j : ℕ) (hj : j + 2 < m) (x y : ZMod n), c ⟨j, by omega⟩ = some x →
      c ⟨j + 1, by omega⟩ = some y → y = x + 1 ∨ y = x - 1)
    (hseam : c ⟨m - 1, by omega⟩ = none) : ValidSq hm s c := by
  rintro ⟨x, ⟨j, hj⟩⟩ hq hq'
  have hj1 : j + 1 < m := by
    by_contra h
    have : (⟨j, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [sqB, this, hseam] at hq
    simp at hq
  rw [bstep_of_lt hm s x j hj1] at hq'
  by_cases hj2 : j + 2 < m
  · rcases hpm j hj2 x x hq hq' with h | h
    · exact add_ne_self_of (x := x) (k := 1) (by omega) (by omega)
        (by push_cast; linear_combination -h)
    · exact add_ne_self_of (x := x) (k := 1) (by omega) (by omega)
        (by push_cast; linear_combination h)
  · have : (⟨j + 1, hj1⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [sqB, this, hseam] at hq'
    simp at hq'

end rule

section ruleC
variable {n m K g : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)

lemma cC_pm (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) :
    ∀ (j : ℕ) (hj : j + 2 < m) (x y : ZMod n), cC n m K ⟨j, by omega⟩ = some x →
      cC n m K ⟨j + 1, by omega⟩ = some y → y = x + 1 ∨ y = x - 1 := by
  intro j hj x y hx hy
  by_cases hjK : j ≤ 2 * K
  · rw [cC_mod2 j (by omega) (by omega)] at hx
    rw [cC_mod2 (j + 1) (by omega) (by omega)] at hy
    have ex := Option.some_injective _ hx
    have ey := Option.some_injective _ hy
    subst ex ey
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · left; rw [h, show (j + 1) % 2 = 1 by omega]; simp
    · right; rw [h, show (j + 1) % 2 = 0 by omega]; simp
  · rw [cC_hi j (by omega) (by omega)] at hx
    rw [cC_hi (j + 1) (by omega) (by omega)] at hy
    have ex := Option.some_injective _ hx
    have ey := Option.some_injective _ hy
    subst ex ey
    left
    rw [show j + 1 - 2 * K = (j - 2 * K) + 1 by omega]
    push_cast; ring

variable [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)

include h4 in
lemma cC_V (j : ℕ) (hj : j + 1 < m) (k x : ℕ)
    (hcj : cC n m K ⟨j, by omega⟩ = some (x : ZMod n)) (hx : x + 1 < n) (hk : k < n)
    (h1 : k ≠ x) (h2 : k ≠ x + 1) :
    ((tor n m hm s \ band hm s (cC n m K))).Adj ((k : ZMod n), ⟨j, by omega⟩) ((k : ZMod n), ⟨j + 1, hj⟩) := by
  have := vert_f2 hm s (cC n m K) h4 ⟨j, by omega⟩ x k hcj hx hk h1 h2
  rwa [bstep_of_lt hm s _ j hj] at this

include h4 in
lemma cC_Hb (j : ℕ) (hj : j < m) (a b : ℕ) (hab : a + 1 = b)
    (hcj : cC n m K ⟨j, hj⟩ = some (a : ZMod n)) :
    ((tor n m hm s \ band hm s (cC n m K))).Adj ((a : ZMod n), ⟨j, hj⟩) ((b : ZMod n), ⟨j, hj⟩) := by
  have := horiz_bot_f2 hm s (cC n m K) h4 ⟨j, hj⟩ (a : ZMod n) hcj
  rw [← hab]
  have ea : astep (((a : ℕ) : ZMod n), (⟨j, hj⟩ : Fin m)) = (((a + 1 : ℕ) : ZMod n), ⟨j, hj⟩) := by
    simp [astep]
  rwa [ea] at this

include h4 in
lemma cC_Ht (j : ℕ) (hj : j + 1 < m) (a b : ℕ) (hab : a + 1 = b)
    (hcj : cC n m K ⟨j, by omega⟩ = some (a : ZMod n)) :
    ((tor n m hm s \ band hm s (cC n m K))).Adj ((a : ZMod n), ⟨j + 1, hj⟩) ((b : ZMod n), ⟨j + 1, hj⟩) := by
  have := horiz_top_f2 hm s (cC n m K) h4 j hj (a : ZMod n) hcj
  rw [← hab]
  have ea : astep (((a : ℕ) : ZMod n), (⟨j + 1, hj⟩ : Fin m)) =
      (((a + 1 : ℕ) : ZMod n), ⟨j + 1, hj⟩) := by
    simp [astep]
  rwa [ea] at this

include h4 in

lemma cC_snake (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) :
    ∀ (k : ℕ) (hk : k ≤ K), ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm ((2 : ℕ) : ZMod n))
      (((2 : ℕ) : ZMod n), ⟨2 * k, by omega⟩) := by
  intro k hk
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    have ih' := ih (by omega)
    have c0 : cC n m K ⟨2 * k, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 (2 * k) (by omega) (by omega)]; congr 2; omega
    have c1 : cC n m K ⟨2 * k + 1, by omega⟩ = some ((1 : ℕ) : ZMod n) := by
      rw [cC_mod2 (2 * k + 1) (by omega) (by omega)]; congr 2; omega
    have c2 : cC n m K ⟨2 * k + 1 + 1, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 (2 * k + 1 + 1) (by omega) (by omega)]; congr 2; omega
    have e1 := cC_V hm s h4 (2 * k) (by omega) 2 0 c0 (by omega) (by omega) (by omega) (by omega)
    have e2 := cC_Hb hm s h4 (2 * k + 1) (by omega) 1 2 rfl c1
    have e3 := cC_Ht hm s h4 (2 * k) (by omega) 0 1 rfl c0
    have e4 := cC_V hm s h4 (2 * k + 1) (by omega) 0 1 c1 (by omega) (by omega) (by omega)
      (by omega)
    have e5 := cC_Hb hm s h4 (2 * k + 1 + 1) (by omega) 0 1 rfl c2
    have e6 := cC_Ht hm s h4 (2 * k + 1) (by omega) 1 2 rfl c1
    have : (⟨2 * (k + 1), by omega⟩ : Fin m) = ⟨2 * k + 1 + 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [this]
    exact ih'.trans (e1.reachable.trans (e2.reachable.symm.trans (e3.reachable.symm.trans
      (e4.reachable.trans (e5.reachable.trans e6.reachable)))))

include h4 in
lemma cC_thru (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) :
    ∀ i : ZMod n, g ≤ i.val → ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm i) (top hm i) := by
  intro i hi
  have hin := ZMod.val_lt i
  rcases (show 3 ≤ i.val ∨ i.val = 2 by omega) with h3 | h2
  · have := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s i 0 (m - 1) (by omega) (fun t ht ht' => by
      obtain ⟨x, hx, hlo, hhi⟩ := cC_some (n := n) (m := m) (K := K) (0 + t) (by omega)
      have hx1 : x + 1 < i.val := by
        by_cases htK : 0 + t < 2 * K
        · have := hlo htK; omega
        · have := hhi (by omega); omega
      have := vert_f2 hm s (cC n m K) h4 ⟨0 + t, ht'⟩ x i.val hx (by omega) hin (by omega)
        (by omega)
      rwa [ZMod.natCast_zmod_val] at this)
    have e : (⟨0 + (m - 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e] at this
    exact this
  · have hg : g = 2 := by omega
    have hi2 : i = ((2 : ℕ) : ZMod n) := by rw [← h2, ZMod.natCast_zmod_val]
    rw [hi2]
    have r1 := cC_snake hm s h4 hn hmK hg2 K le_rfl
    have c0 : cC n m K ⟨2 * K, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 (2 * K) (by omega) (by omega)]; congr 2; omega
    have e1 := cC_V hm s h4 (2 * K) (by omega) 2 0 c0 (by omega) (by omega) (by omega)
      (by omega)
    have e : (⟨2 * K + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e] at e1
    exact r1.trans e1.reachable

include h4 in
lemma cC_T2 (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) (hgn : g ≤ n) :
    ∀ k : ℕ, 2 ≤ k → k < g →
      ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n)) := by
  intro k hk2 hkg
  by_cases hk : k = 2
  · subst hk
    have r1 := cC_snake hm s h4 hn hmK hg2 K le_rfl
    have c0 : cC n m K ⟨2 * K, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 (2 * K) (by omega) (by omega)]; congr 2; omega
    have c1 : cC n m K ⟨2 * K + 1, by omega⟩ = some ((1 : ℕ) : ZMod n) := by
      rw [cC_mod2 (2 * K + 1) (by omega) (by omega)]; congr 2; omega
    have e1 := cC_V hm s h4 (2 * K) (by omega) 2 0 c0 (by omega) (by omega) (by omega)
      (by omega)
    have e2 := cC_Hb hm s h4 (2 * K + 1) (by omega) 1 2 rfl c1
    have e3 := cC_Ht hm s h4 (2 * K) (by omega) 0 1 rfl c0
    have v := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s ((0 : ℕ) : ZMod n) (2 * K + 1) (g - 2) (by omega)
      (fun t ht ht' => by
        obtain ⟨x, hx, _, hhi⟩ := cC_some (n := n) (m := m) (K := K) (2 * K + 1 + t) (by omega)
        have := hhi (by omega)
        exact vert_f2 hm s (cC n m K) h4 ⟨2 * K + 1 + t, ht'⟩ x 0 hx (by omega) (by omega)
          (by omega) (by omega))
    have e : (⟨2 * K + 1 + (g - 2), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [e] at v
    rw [show (2 - 2 : ℕ) = 0 from rfl]
    exact r1.trans (e1.reachable.trans (e2.reachable.symm.trans (e3.reachable.symm.trans v)))
  · have hk3 : 3 ≤ k := by omega
    set r := 2 * K + k - 2 with hr
    have v1 := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s (k : ZMod n) 0 (r + 1) (by omega) (fun t ht ht' => by
      obtain ⟨x, hx, hlo, hhi⟩ := cC_some (n := n) (m := m) (K := K) (0 + t) (by omega)
      have hx1 : x + 1 < k := by
        by_cases htK : 0 + t < 2 * K
        · have := hlo htK; omega
        · have := hhi (by omega); omega
      exact vert_f2 hm s (cC n m K) h4 ⟨0 + t, ht'⟩ x k hx (by omega) (by omega) (by omega)
        (by omega))
    have e0 : (⟨0 + (r + 1), by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e0] at v1
    have cr1 : cC n m K ⟨r + 1, by omega⟩ = some ((k - 1 : ℕ) : ZMod n) := by
      rw [cC_hi (r + 1) (by omega) (by omega)]; congr 2; omega
    have cr : cC n m K ⟨r, by omega⟩ = some ((k - 2 : ℕ) : ZMod n) := by
      rw [cC_hi r (by omega) (by omega)]; congr 2; omega
    have e2 := cC_Hb hm s h4 (r + 1) (by omega) (k - 1) k (by omega) cr1
    have e3 := cC_Ht hm s h4 r (by omega) (k - 2) (k - 1) (by omega) cr
    have v2 := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s ((k - 2 : ℕ) : ZMod n) (r + 1) (m - 1 - (r + 1)) (by omega)
      (fun t ht ht' => by
        obtain ⟨x, hx, _, hhi⟩ := cC_some (n := n) (m := m) (K := K) (r + 1 + t) (by omega)
        have := hhi (by omega)
        exact vert_f2 hm s (cC n m K) h4 ⟨r + 1 + t, ht'⟩ x (k - 2) hx (by omega) (by omega)
          (by omega) (by omega))
    have e : (⟨r + 1 + (m - 1 - (r + 1)), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [e] at v2
    exact v1.trans (e2.reachable.symm.trans (e3.reachable.symm.trans v2))

include h4 in

theorem ruleC_hd2 (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) (hgs : IsG s g) :
    HD2 (tor n m hm s) := by
  classical
  have hgn := hgs.le
  have hseam : cC n m K ⟨m - 1, by omega⟩ = none := cC_seam hm (by omega)
  have hpm := cC_pm (n := n) hn hmK hg2
  have hval := valid_of_pm hm s (cC n m K) hn hpm hseam
  have hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, cC n m K ⟨j, by omega⟩ = some x :=
    fun j hj => by obtain ⟨x, hx, _⟩ := cC_some (n := n) (K := K) j hj; exact ⟨_, hx⟩
  have hseamR : ∀ i, ((tor n m hm s \ band hm s (cC n m K))).Reachable (top hm i) (bot hm (i + s)) := by
    intro i
    have := vert_f2_none hm s (cC n m K) h4 ⟨m - 1, by omega⟩ i hseam
    rw [bstep_top] at this
    exact this.reachable
  have hthru := cC_thru hm s h4 hn hmK hg2
  have hT1 : 2 ≤ g → ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm 0) (bot hm 1) := by
    intro _
    have c0 : cC n m K ⟨0, hm⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 0 (by omega) (by omega)]
    have := cC_Hb hm s h4 0 hm 0 1 rfl c0
    rw [Nat.cast_zero, Nat.cast_one] at this
    exact this.reachable
  refine band_hd2 hm s (cC n m K) h4 (band_degree_two hm s _ (by omega) h4 hval)
    (band_connected_chain hm s _ hn (by omega) h4 hval hfull hseam) ?_
  exact ports_connected hm s _ hgs hseamR hthru
    (spec_of_T hm s _ hgs hseamR hthru hT1 (cC_T2 hm s h4 hn hmK hg2 hgn))
    (f2_cover hm s _ hn h4 hfull hpm)

end ruleC

end AlspachW15

namespace AlspachW15
open SimpleGraph

section chains
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (H : SimpleGraph (ZMod n × Fin m))

lemma chain_gen (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s))) (x : ZMod n) :
    ∀ L : ℕ, 1 ≤ L → (∀ k, 1 ≤ k → k < L →
      H.Reachable (bot hm (x + k • s)) (top hm (x + k • s))) →
      H.Reachable (top hm x) (bot hm (x + L • s)) := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro _ hth
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simpa using hseam x
    · have h1 := ih hL (fun k hk1 hk2 => hth k hk1 (by omega))
      have h2 := (hth L hL (by omega)).trans (hseam (x + L • s))
      rw [add_assoc, ← succ_nsmul] at h2
      exact h1.trans h2

lemma nsmul_inj_lt {k k' : ℕ} (hk : k < addOrderOf s) (hk' : k' < addOrderOf s)
    (h : k • s = k' • s) : k = k' :=
  nsmul_injOn_Iio_addOrderOf hk hk' h

variable {g : ℕ}

lemma IsG.val_ge (hg : IsG s g) {r : ZMod n} (hr : r.val < g) {k : ℕ} (hk0 : 0 < k)
    (hk : k < addOrderOf s) : g ≤ (r + k • s).val := by
  by_contra hlt
  have := hg.eq (not_le.mp hlt) hr (by
    rw [add_sub_cancel_left]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) _)
  rw [add_eq_left] at this
  exact (nsmul_ne_zero_of_lt_addOrderOf hk0.ne' hk) this

lemma IsG.not_class0 (hg : IsG s g) {r : ZMod n} (hr0 : 0 < r.val) (hr : r.val < g) (k : ℕ) :
    r + k • s ≠ (g : ZMod n) := by
  intro h
  have hmem : ((r.val : ℕ) : ZMod n) ∈ AddSubgroup.zmultiples s := by
    rw [ZMod.natCast_zmod_val]
    have : r = (g : ZMod n) - k • s := by rw [← h]; abel
    rw [this]
    exact sub_mem hg.mem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) _)
  exact hg.min r.val hr0 hr hmem

lemma portsA_connected (hg : IsG s g) (hgn : g < n) (hodd : g % 2 = 1)
    (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, g + 1 ≤ i.val → H.Reachable (bot hm i) (top hm i))
    (hT1 : H.Reachable (bot hm 0) (bot hm 1))
    (hT2 : ∀ k : ℕ, 2 ≤ k → k < g + 1 →
      H.Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n)))
    (hU : H.Reachable (top hm ((g - 1 : ℕ) : ZMod n)) (top hm (g : ZMod n)))
    (hcover : ∀ v, ∃ i, H.Reachable v (bot hm i) ∨ H.Reachable v (top hm i)) :
    H.Connected := by
  classical
  have hN := addOrderOf_pos s
  have hval : ∀ k : ℕ, k < n → ((k : ZMod n)).val = k := fun k hk => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have hthru' : ∀ i : ZMod n, g ≤ i.val → i ≠ (g : ZMod n) →
      H.Reachable (bot hm i) (top hm i) := by
    intro i hi hne
    apply hthru i
    by_contra h
    apply hne
    have : i.val = g := by omega
    rw [← this, ZMod.natCast_zmod_val]
  have chr : ∀ r : ℕ, 1 ≤ r → r < g → H.Reachable (top hm (r : ZMod n)) (bot hm (r : ZMod n)) := by
    intro r hr1 hrg
    have hrv := hval r (by omega)
    have := chain_gen hm s H hseam (r : ZMod n) (addOrderOf s) hN (fun k hk1 hk2 => by
      apply hthru' _ (hg.val_ge s (by omega) (by omega) hk2)
      exact hg.not_class0 s (by omega) (by omega) k)
    rwa [addOrderOf_nsmul_eq_zero, add_zero] at this
  obtain ⟨k0, hk0⟩ := zm_nat hg.mem
  obtain ⟨kg, hkgs, hkgN⟩ : ∃ kg : ℕ, kg • s = (g : ZMod n) ∧ kg < addOrderOf s :=
    ⟨k0 % addOrderOf s, by rw [mod_addOrderOf_nsmul, ← hk0], Nat.mod_lt _ hN⟩
  have hkg0 : 0 < kg := by
    rcases Nat.eq_zero_or_pos kg with h | h
    · exfalso
      rw [h, zero_smul] at hkgs
      have := hval g hgn
      rw [← hkgs, ZMod.val_zero] at this
      exact absurd this (by have := hg.pos; omega)
    · exact h
  have ch0 : H.Reachable (top hm 0) (bot hm (g : ZMod n)) := by
    have := chain_gen hm s H hseam 0 kg hkg0 (fun k hk1 hk2 => by
      rw [zero_add]
      apply hthru' _ (by
        have := hg.val_ge s (r := 0) (by rw [ZMod.val_zero]; exact hg.pos) hk1 (by omega)
        rwa [zero_add] at this)
      intro h
      rw [← hkgs] at h
      have := nsmul_inj_lt s (by omega) hkgN h
      omega)
    rwa [zero_add, hkgs] at this
  have hodd_r : ∀ i : ℕ, 2 * i + 1 ≤ g → H.Reachable (bot hm 0) (bot hm ((2 * i + 1 : ℕ) : ZMod n)) ∧
      (2 * i + 1 < g → H.Reachable (bot hm 0) (top hm ((2 * i + 1 : ℕ) : ZMod n))) := by
    intro i
    induction i with
    | zero =>
      intro h
      have hb : H.Reachable (bot hm 0) (bot hm ((2 * 0 + 1 : ℕ) : ZMod n)) := by simpa using hT1
      exact ⟨hb, fun h' => hb.trans (chr 1 le_rfl (by omega)).symm⟩
    | succ i ih =>
      intro h
      have ht := (ih (by omega)).2 (by omega)
      have hb : H.Reachable (bot hm 0) (bot hm ((2 * (i + 1) + 1 : ℕ) : ZMod n)) := by
        have := hT2 (2 * (i + 1) + 1) (by omega) (by omega)
        rw [show 2 * (i + 1) + 1 - 2 = 2 * i + 1 by omega] at this
        exact ht.trans this.symm
      exact ⟨hb, fun h' => hb.trans (chr _ (by omega) h').symm⟩
  have hbg : H.Reachable (bot hm 0) (bot hm (g : ZMod n)) := by
    have := (hodd_r (g / 2) (by omega)).1
    rwa [show 2 * (g / 2) + 1 = g by omega] at this
  have htop0 : H.Reachable (bot hm 0) (top hm 0) := hbg.trans ch0.symm
  have heven : ∀ i : ℕ, 2 * i < g → H.Reachable (bot hm 0) (bot hm ((2 * i : ℕ) : ZMod n)) ∧
      H.Reachable (bot hm 0) (top hm ((2 * i : ℕ) : ZMod n)) := by
    intro i
    induction i with
    | zero =>
      intro _
      exact ⟨by simpa using Reachable.refl (G := H) (bot hm 0), by simpa using htop0⟩
    | succ i ih =>
      intro h
      have ht := (ih (by omega)).2
      have hb : H.Reachable (bot hm 0) (bot hm ((2 * (i + 1) : ℕ) : ZMod n)) := by
        have := hT2 (2 * (i + 1)) (by omega) (by omega)
        rw [show 2 * (i + 1) - 2 = 2 * i by omega] at this
        exact ht.trans this.symm
      exact ⟨hb, hb.trans (chr _ (by omega) h).symm⟩
  have hspec : ∀ r : ZMod n, r.val ≤ g → H.Reachable (bot hm 0) (bot hm r) := by
    intro r hr
    rw [← ZMod.natCast_zmod_val r]
    rcases Nat.even_or_odd r.val with ⟨i, hi⟩ | ⟨i, hi⟩
    · rcases Nat.lt_or_ge r.val g with h | h
      · rw [hi, show i + i = 2 * i by ring]; exact (heven i (by omega)).1
      · have : r.val = g := by omega
        rw [this]; exact hbg
    · rw [hi]; exact (hodd_r i (by omega)).1
  have hspec_top : ∀ r : ZMod n, r.val ≤ g → H.Reachable (bot hm 0) (top hm r) := by
    intro r hr
    rw [← ZMod.natCast_zmod_val r]
    rcases Nat.lt_or_ge r.val g with h | h
    · rcases Nat.eq_zero_or_pos r.val with h0 | h0
      · rw [h0]; simpa using htop0
      · exact (hspec _ (by rw [hval _ (ZMod.val_lt r)]; omega)).trans
          (chr r.val h0 h).symm
    · have : r.val = g := by omega
      rw [this]
      have hu := hU
      have he := (heven ((g - 1) / 2) (by omega)).2
      rw [show 2 * ((g - 1) / 2) = g - 1 by omega] at he
      exact he.trans hu
  have hb : ∀ i, H.Reachable (bot hm 0) (bot hm i) := by
    intro i
    have hex : ∃ k : ℕ, (i + k • s).val ≤ g := by
      obtain ⟨k, hk⟩ := hg.rep i; exact ⟨k, by omega⟩
    have key : ∀ k ≤ Nat.find hex, H.Reachable (bot hm i) (bot hm (i + k • s)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hv : g + 1 ≤ (i + k • s).val := by
          have := Nat.find_min hex (show k < Nat.find hex by omega)
          omega
        have h2 := (hthru _ hv).trans (hseam (i + k • s))
        rw [add_assoc, ← succ_nsmul] at h2
        exact h1.trans h2
    exact (hspec _ (Nat.find_spec hex)).trans (key _ le_rfl).symm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨bot hm 0, fun v => ?_⟩
  obtain ⟨i, h | h⟩ := hcover v
  · exact (hb i).trans h.symm
  · by_cases hi : g + 1 ≤ i.val
    · exact ((hb i).trans (hthru i hi)).trans h.symm
    · exact (hspec_top i (by omega)).trans h.symm

end chains

section ruleA
variable {n m K g : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)
variable [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)

include h4 in

theorem ruleA_hd2 (hn : 3 ≤ n) (hmK : m = 2 * K + g + 1) (hodd : g % 2 = 1) (hgs : IsG s g)
    (hgn : g < n) : HD2 (tor n m hm s) := by
  classical
  have hmK' : m = 2 * K + (g + 1) := by omega
  have hseam : cC n m K ⟨m - 1, by omega⟩ = none := cC_seam hm (by omega)
  have hpm := cC_pm (n := n) hn hmK' (by omega)
  have hval := valid_of_pm hm s (cC n m K) hn hpm hseam
  have hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, cC n m K ⟨j, by omega⟩ = some x :=
    fun j hj => by obtain ⟨x, hx, _⟩ := cC_some (n := n) (K := K) j hj; exact ⟨_, hx⟩
  have hseamR : ∀ i, ((tor n m hm s \ band hm s (cC n m K))).Reachable (top hm i) (bot hm (i + s)) := by
    intro i
    have := vert_f2_none hm s (cC n m K) h4 ⟨m - 1, by omega⟩ i hseam
    rw [bstep_top] at this
    exact this.reachable
  have hthru := cC_thru hm s h4 hn hmK' (by omega)
  have hT1 : ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm 0) (bot hm 1) := by
    have c0 : cC n m K ⟨0, hm⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 0 (by omega) (by omega)]
    have := cC_Hb hm s h4 0 hm 0 1 rfl c0
    rw [Nat.cast_zero, Nat.cast_one] at this
    exact this.reachable
  have hU : ((tor n m hm s \ band hm s (cC n m K))).Reachable (top hm ((g - 1 : ℕ) : ZMod n)) (top hm (g : ZMod n)) := by
    have cg : cC n m K ⟨2 * K + g - 1, by omega⟩ = some ((g - 1 : ℕ) : ZMod n) := by
      rw [cC_hi (2 * K + g - 1) (by omega) (by omega)]; congr 2; omega
    have := cC_Ht hm s h4 (2 * K + g - 1) (by omega) (g - 1) g (by omega) cg
    have e : (⟨2 * K + g - 1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [e] at this
    exact this.reachable
  refine band_hd2 hm s (cC n m K) h4 (band_degree_two hm s _ (by omega) h4 hval)
    (band_connected_chain hm s _ hn (by omega) h4 hval hfull hseam) ?_
  exact portsA_connected hm s _ hgs hgn hodd hseamR hthru hT1
    (cC_T2 hm s h4 hn hmK' (by omega) (by omega)) hU (f2_cover hm s _ hn h4 hfull hpm)

end ruleA

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma three_le_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) (x : ZMod n) (h0 : x ≠ 0) (h1 : x ≠ 1)
    (h2 : x ≠ 2) : 3 ≤ x.val := by
  by_contra h
  have hx : x = ((x.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val x).symm
  interval_cases hv : x.val
  · exact h0 (by rw [hx]; simp)
  · exact h1 (by rw [hx]; simp)
  · exact h2 (by rw [hx]; simp)

section chains
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (H : SimpleGraph (ZMod n × Fin m))

lemma portsC1_connected (hn : 3 ≤ n) (k1 k2 : ℕ) (hk1 : k1 • s = 1) (hk2 : k2 • s = 2)
    (h0 : 0 < k1) (h12 : k1 < k2) (h2N : k2 < addOrderOf s)
    (hseam : ∀ i, H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, 3 ≤ i.val → H.Reachable (bot hm i) (top hm i))
    (hT1 : H.Reachable (bot hm 0) (bot hm 1))
    (hT2 : H.Reachable (bot hm 2) (top hm 0))
    (hU : H.Reachable (top hm 1) (top hm 2))
    (hcover : ∀ v, ∃ i, H.Reachable v (bot hm i) ∨ H.Reachable v (top hm i)) :
    H.Connected := by
  classical
  have hN : 0 < (addOrderOf s) := addOrderOf_pos s
  have big : ∀ k, 0 < k → k < (addOrderOf s) → k ≠ k1 → k ≠ k2 → 3 ≤ (k • s).val := by
    intro k hk0 hkN hk1' hk2'
    apply three_le_val hn
    · intro h
      have := nsmul_inj_lt s hkN hN (by rw [h, zero_smul])
      omega
    · intro h
      rw [← hk1] at h
      exact hk1' (nsmul_inj_lt s hkN (by omega) h)
    · intro h
      rw [← hk2] at h
      exact hk2' (nsmul_inj_lt s hkN h2N h)
  have ch01 : H.Reachable (top hm 0) (bot hm 1) := by
    have := chain_gen hm s H hseam 0 k1 h0 (fun k hk1' hk2' => by
      rw [zero_add]; exact hthru _ (big k hk1' (by omega) (by omega) (by omega)))
    rwa [zero_add, hk1] at this
  have ch12 : H.Reachable (top hm 1) (bot hm 2) := by
    have := chain_gen hm s H hseam 1 (k2 - k1) (by omega) (fun k hk1' hk2' => by
      rw [← hk1, ← add_nsmul]
      exact hthru _ (big _ (by omega) (by omega) (by omega) (by omega)))
    rw [← hk1, ← add_nsmul, show k1 + (k2 - k1) = k2 by omega, hk2, hk1] at this
    exact this
  have ch20 : H.Reachable (top hm 2) (bot hm 0) := by
    have := chain_gen hm s H hseam 2 ((addOrderOf s) - k2) (by omega) (fun k hk1' hk2' => by
      rw [← hk2, ← add_nsmul]
      exact hthru _ (big _ (by omega) (by omega) (by omega) (by omega)))
    rw [← hk2, ← add_nsmul, show k2 + ((addOrderOf s) - k2) = (addOrderOf s) by omega,
      addOrderOf_nsmul_eq_zero, hk2] at this
    exact this
  have b1 : H.Reachable (bot hm 0) (bot hm 1) := hT1
  have t0 : H.Reachable (bot hm 0) (top hm 0) := b1.trans ch01.symm
  have b2 : H.Reachable (bot hm 0) (bot hm 2) := t0.trans hT2.symm
  have t1 : H.Reachable (bot hm 0) (top hm 1) := b2.trans ch12.symm
  have t2 : H.Reachable (bot hm 0) (top hm 2) := t1.trans hU
  have hsmall : ∀ r : ZMod n, r.val < 3 → H.Reachable (bot hm 0) (bot hm r) ∧
      H.Reachable (bot hm 0) (top hm r) := by
    intro r hr
    have : r = 0 ∨ r = 1 ∨ r = 2 := by
      by_contra h
      push_neg at h
      have := three_le_val hn r h.1 h.2.1 h.2.2
      omega
    rcases this with rfl | rfl | rfl
    · exact ⟨Reachable.refl _, t0⟩
    · exact ⟨b1, t1⟩
    · exact ⟨b2, t2⟩
  have hb : ∀ i, H.Reachable (bot hm 0) (bot hm i) := by
    intro i
    have hex : ∃ k : ℕ, (i + k • s).val < 3 := by
      have hmem : -i ∈ AddSubgroup.zmultiples s := by
        have h1 : (1 : ZMod n) ∈ AddSubgroup.zmultiples s := by
          rw [← hk1]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) _
        have : -i = (-i).val • (1 : ZMod n) := by
          rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]
        rw [this]; exact AddSubgroup.nsmul_mem _ h1 _
      obtain ⟨k, hk⟩ := zm_nat hmem
      exact ⟨k, by rw [← hk, add_neg_cancel, ZMod.val_zero]; omega⟩
    have key : ∀ k ≤ Nat.find hex, H.Reachable (bot hm i) (bot hm (i + k • s)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hv : 3 ≤ (i + k • s).val := by
          have := Nat.find_min hex (show k < Nat.find hex by omega)
          omega
        have h2 := (hthru _ hv).trans (hseam (i + k • s))
        rw [add_assoc, ← succ_nsmul] at h2
        exact h1.trans h2
    exact (hsmall _ (Nat.find_spec hex)).1.trans (key _ le_rfl).symm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨bot hm 0, fun v => ?_⟩
  obtain ⟨i, h | h⟩ := hcover v
  · exact (hb i).trans h.symm
  · by_cases hi : 3 ≤ i.val
    · exact ((hb i).trans (hthru i hi)).trans h.symm
    · exact (hsmall i (by omega)).2.trans h.symm

end chains

section ruleC1
variable {n m K : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)
variable [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)

include h4 in

theorem ruleC1_hd2 (hn : 3 ≤ n) (hmK : m = 2 * K + 3) (k1 k2 : ℕ) (hk1 : k1 • s = 1)
    (hk2 : k2 • s = 2) (h0 : 0 < k1) (h12 : k1 < k2) (h2N : k2 < addOrderOf s) :
    HD2 (tor n m hm s) := by
  classical
  have hseam : cC n m K ⟨m - 1, by omega⟩ = none := cC_seam hm (by omega)
  have hpm := cC_pm (n := n) hn hmK (by omega)
  have hval := valid_of_pm hm s (cC n m K) hn hpm hseam
  have hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, cC n m K ⟨j, by omega⟩ = some x :=
    fun j hj => by obtain ⟨x, hx, _⟩ := cC_some (n := n) (K := K) j hj; exact ⟨_, hx⟩
  have hseamR : ∀ i, ((tor n m hm s \ band hm s (cC n m K))).Reachable (top hm i) (bot hm (i + s)) := by
    intro i
    have := vert_f2_none hm s (cC n m K) h4 ⟨m - 1, by omega⟩ i hseam
    rw [bstep_top] at this
    exact this.reachable
  have hthru := cC_thru hm s h4 hn hmK (by omega)
  have hT1 : ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm 0) (bot hm 1) := by
    have c0 : cC n m K ⟨0, hm⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 0 (by omega) (by omega)]
    have := cC_Hb hm s h4 0 hm 0 1 rfl c0
    rw [Nat.cast_zero, Nat.cast_one] at this
    exact this.reachable
  have hT2 : ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm 2) (top hm 0) := by
    have := cC_T2 hm s h4 hn hmK (by omega) (by omega) 2 le_rfl (by omega)
    rw [show ((2 : ℕ) : ZMod n) = 2 by norm_num, show ((2 - 2 : ℕ) : ZMod n) = 0 by simp] at this
    exact this
  have hU : ((tor n m hm s \ band hm s (cC n m K))).Reachable (top hm 1) (top hm 2) := by
    have cg : cC n m K ⟨2 * K + 1, by omega⟩ = some ((1 : ℕ) : ZMod n) := by
      rw [cC_hi (2 * K + 1) (by omega) (by omega)]; congr 2; omega
    have := cC_Ht hm s h4 (2 * K + 1) (by omega) 1 2 rfl cg
    have e : (⟨2 * K + 1 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [e, Nat.cast_one, show ((2 : ℕ) : ZMod n) = 2 by norm_num] at this
    exact this.reachable
  refine band_hd2 hm s (cC n m K) h4 (band_degree_two hm s _ (by omega) h4 hval)
    (band_connected_chain hm s _ hn (by omega) h4 hval hfull hseam) ?_
  exact portsC1_connected hm s _ hn k1 k2 hk1 hk2 h0 h12 h2N hseamR hthru hT1 hT2 hU
    (f2_cover hm s _ hn h4 hfull hpm)

end ruleC1

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma IsG.n_zero {n : ℕ} [NeZero n] {s : ZMod n} (hg : IsG s n) : s = 0 := by
  by_contra h
  have h0 : 0 < s.val := by
    rw [Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero]; exact h
  exact hg.min s.val h0 (ZMod.val_lt s)
    (by rw [ZMod.natCast_zmod_val]; exact AddSubgroup.mem_zmultiples s)

section chains
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (H : SimpleGraph (ZMod n × Fin m))

lemma portsA0_connected (hn : 3 ≤ n) (hodd : n % 2 = 1)
    (hseam : ∀ i, H.Reachable (top hm i) (bot hm i))
    (hT1 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((1 : ℕ) : ZMod n)))
    (hT3 : ∀ k : ℕ, 3 ≤ k → k < n →
      H.Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n)))
    (hsn : H.Reachable (bot hm ((2 : ℕ) : ZMod n)) (top hm ((n - 2 : ℕ) : ZMod n)))
    (hcover : ∀ v, ∃ i, H.Reachable v (bot hm i) ∨ H.Reachable v (top hm i)) :
    H.Connected := by
  have hboth : ∀ i : ℕ, H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm (i : ZMod n)) →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm (i : ZMod n)) :=
    fun i h => h.trans (hseam _).symm
  have hodd_r : ∀ t : ℕ, 2 * t + 1 < n →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((2 * t + 1 : ℕ) : ZMod n)) := by
    intro t
    induction t with
    | zero => intro _; exact hT1
    | succ t ih =>
      intro h
      have := hT3 (2 * (t + 1) + 1) (by omega) h
      rw [show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega] at this
      exact (hboth _ (ih (by omega))).trans this.symm
  have hb2 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((2 : ℕ) : ZMod n)) := by
    have := hodd_r ((n - 3) / 2) (by omega)
    rw [show 2 * ((n - 3) / 2) + 1 = n - 2 by omega] at this
    exact (hboth _ this).trans hsn.symm
  have heven : ∀ t : ℕ, 2 * t < n →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((2 * t : ℕ) : ZMod n)) := by
    intro t
    induction t with
    | zero => intro _; exact Reachable.refl _
    | succ t ih =>
      intro h
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · exact hb2
      · have := hT3 (2 * (t + 1)) (by omega) h
        rw [show 2 * (t + 1) - 2 = 2 * t by omega] at this
        exact (hboth _ (ih (by omega))).trans this.symm
  have hall : ∀ i : ZMod n, H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm i) := by
    intro i
    have hi := ZMod.val_lt i
    rw [← ZMod.natCast_zmod_val i]
    rcases Nat.even_or_odd i.val with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, show t + t = 2 * t by ring]; exact heven t (by omega)
    · rw [ht]; exact hodd_r t (by omega)
  rw [connected_iff_exists_forall_reachable]
  refine ⟨bot hm ((0 : ℕ) : ZMod n), fun v => ?_⟩
  obtain ⟨i, h | h⟩ := hcover v
  · exact (hall i).trans h.symm
  · exact ((hall i).trans (hseam i).symm).trans h.symm

end chains

section loc
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

lemma vert_f2_last [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (j : Fin m) (k : ℕ) (hcj : c j = some ((n - 1 : ℕ) : ZMod n)) (hk0 : 1 ≤ k) (hk : k + 1 < n) :
    (tor n m hm s \ band hm s c).Adj ((k : ZMod n), j) (bstep hm s ((k : ZMod n), j)) := by
  rw [f2_adj_bstep hm s c h4]
  constructor
  · show ¬ c j = some (k : ZMod n)
    rw [hcj]; intro e
    exact natCast_ne_of_lt (by omega) (by omega) (by omega : n - 1 ≠ k) (Option.some_injective _ e)
  · show ¬ c j = some ((k : ZMod n) - 1)
    rw [hcj]; intro e
    have e1 := Option.some_injective _ e
    have e2 : ((k - 1 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hk0, e1, Nat.cast_one]
    exact natCast_ne_of_lt (by omega) (by omega) (by omega : k - 1 ≠ n - 1) e2

end loc

section ruleA0
variable {n m K : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)
variable [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)

include h4 in
lemma cA0_T3 (hn : 3 ≤ n) (hmK : m = 2 * K + n + 1) :
    ∀ k : ℕ, 3 ≤ k → k < n →
      ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n)) := by
  intro k hk3 hkn
  obtain ⟨r, hr⟩ : ∃ r, r = 2 * K + k - 2 := ⟨_, rfl⟩
  have v1 := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s (k : ZMod n) 0 (r + 1) (by omega) (fun t ht ht' => by
    obtain ⟨x, hx, hlo, hhi⟩ := cC_some (n := n) (m := m) (K := K) (0 + t) (by omega)
    have hx1 : x + 1 < k := by
      by_cases htK : 0 + t < 2 * K
      · have := hlo htK; omega
      · have := hhi (by omega); omega
    exact vert_f2 hm s (cC n m K) h4 ⟨0 + t, ht'⟩ x k hx (by omega) (by omega) (by omega)
      (by omega))
  have e0 : (⟨0 + (r + 1), by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ := fin_mk_eq _ _ (by omega)
  rw [e0] at v1
  have cr1 : cC n m K ⟨r + 1, by omega⟩ = some ((k - 1 : ℕ) : ZMod n) := by
    rw [cC_hi (r + 1) (by omega) (by omega)]; congr 2; omega
  have cr : cC n m K ⟨r, by omega⟩ = some ((k - 2 : ℕ) : ZMod n) := by
    rw [cC_hi r (by omega) (by omega)]; congr 2; omega
  have e2 := cC_Hb hm s h4 (r + 1) (by omega) (k - 1) k (by omega) cr1
  have e3 := cC_Ht hm s h4 r (by omega) (k - 2) (k - 1) (by omega) cr
  have v2 := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s ((k - 2 : ℕ) : ZMod n) (r + 1) (m - 1 - (r + 1)) (by omega)
    (fun t ht ht' => by
      obtain ⟨x, hx, _, hhi⟩ := cC_some (n := n) (m := m) (K := K) (r + 1 + t) (by omega)
      have := hhi (by omega)
      by_cases hlast : x + 1 < n
      · exact vert_f2 hm s (cC n m K) h4 ⟨r + 1 + t, ht'⟩ x (k - 2) hx hlast (by omega)
          (by omega) (by omega)
      · have hxn : x = n - 1 := by omega
        rw [hxn] at hx
        exact vert_f2_last hm s (cC n m K) h4 ⟨r + 1 + t, ht'⟩ (k - 2) hx (by omega) (by omega))
  have e : (⟨r + 1 + (m - 1 - (r + 1)), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
    fin_mk_eq _ _ (by omega)
  rw [e] at v2
  exact v1.trans (e2.reachable.symm.trans (e3.reachable.symm.trans v2))

include h4 in
lemma cA0_snake (hn : 3 ≤ n) (hmK : m = 2 * K + n + 1) :
    ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm ((2 : ℕ) : ZMod n)) (top hm ((n - 2 : ℕ) : ZMod n)) := by
  have hmK' : m = 2 * K + (n + 1) := by omega
  have r1 := cC_snake hm s h4 hn hmK' (by omega) K le_rfl
  have c0 : cC n m K ⟨2 * K, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
    rw [cC_mod2 (2 * K) (by omega) (by omega)]; congr 2; omega
  have c1 : cC n m K ⟨2 * K + 1, by omega⟩ = some ((1 : ℕ) : ZMod n) := by
    rw [cC_mod2 (2 * K + 1) (by omega) (by omega)]; congr 2; omega
  have e1 := cC_V hm s h4 (2 * K) (by omega) 2 0 c0 (by omega) (by omega) (by omega) (by omega)
  have e2 := cC_Hb hm s h4 (2 * K + 1) (by omega) 1 2 rfl c1
  have e3 := cC_Ht hm s h4 (2 * K) (by omega) 0 1 rfl c0
  have v := col_reach ((tor n m hm s \ band hm s (cC n m K))) hm s ((0 : ℕ) : ZMod n) (2 * K + 1) (n - 2) (by omega)
    (fun t ht ht' => by
      obtain ⟨x, hx, _, hhi⟩ := cC_some (n := n) (m := m) (K := K) (2 * K + 1 + t) (by omega)
      have := hhi (by omega)
      exact vert_f2 hm s (cC n m K) h4 ⟨2 * K + 1 + t, ht'⟩ x 0 hx (by omega) (by omega)
        (by omega) (by omega))
  have ev : (⟨2 * K + 1 + (n - 2), by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ :=
    fin_mk_eq _ _ (by omega)
  rw [ev] at v
  have cl : cC n m K ⟨m - 2, by omega⟩ = some ((n - 1 : ℕ) : ZMod n) := by
    rw [cC_hi (m - 2) (by omega) (by omega)]; congr 2; omega
  have e4 := horiz_bot_f2 hm s (cC n m K) h4 ⟨m - 2, by omega⟩ _ cl
  have hw : astep ((((n - 1 : ℕ) : ZMod n), (⟨m - 2, by omega⟩ : Fin m))) =
      (((0 : ℕ) : ZMod n), ⟨m - 2, by omega⟩) := by
    simp only [astep]
    rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one, sub_add_cancel, ZMod.natCast_self,
      Nat.cast_zero]
  rw [hw] at e4
  have cl2 : cC n m K ⟨m - 3, by omega⟩ = some ((n - 2 : ℕ) : ZMod n) := by
    rw [cC_hi (m - 3) (by omega) (by omega)]; congr 2; omega
  have e5 := cC_Ht hm s h4 (m - 3) (by omega) (n - 2) (n - 1) (by omega) cl2
  have ee : (⟨m - 3 + 1, by omega⟩ : Fin m) = ⟨m - 2, by omega⟩ := fin_mk_eq _ _ (by omega)
  rw [ee] at e5
  have e6 := vert_f2_last hm s (cC n m K) h4 ⟨m - 2, by omega⟩ (n - 2) cl (by omega) (by omega)
  rw [bstep_of_lt hm s _ (m - 2) (by omega)] at e6
  have et : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
  rw [et] at e6
  exact r1.trans (e1.reachable.trans (e2.reachable.symm.trans (e3.reachable.symm.trans
    (v.trans (e4.reachable.symm.trans (e5.reachable.symm.trans e6.reachable))))))

include h4 in

theorem ruleA0_hd2 (hn : 3 ≤ n) (hmK : m = 2 * K + n + 1) (hodd : n % 2 = 1) (hs0 : s = 0) :
    HD2 (tor n m hm s) := by
  classical
  have hmK' : m = 2 * K + (n + 1) := by omega
  have hseam : cC n m K ⟨m - 1, by omega⟩ = none := cC_seam hm (by omega)
  have hpm := cC_pm (n := n) hn hmK' (by omega)
  have hval := valid_of_pm hm s (cC n m K) hn hpm hseam
  have hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, cC n m K ⟨j, by omega⟩ = some x :=
    fun j hj => by obtain ⟨x, hx, _⟩ := cC_some (n := n) (K := K) j hj; exact ⟨_, hx⟩
  have hseamR : ∀ i, ((tor n m hm s \ band hm s (cC n m K))).Reachable (top hm i) (bot hm i) := by
    intro i
    have := vert_f2_none hm s (cC n m K) h4 ⟨m - 1, by omega⟩ i hseam
    have e : i + s = i := by rw [hs0, add_zero]
    rw [bstep_top, e] at this
    exact this.reachable
  have hT1 : ((tor n m hm s \ band hm s (cC n m K))).Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((1 : ℕ) : ZMod n)) := by
    have c0 : cC n m K ⟨0, hm⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cC_mod2 0 (by omega) (by omega)]
    exact (cC_Hb hm s h4 0 hm 0 1 rfl c0).reachable
  refine band_hd2 hm s (cC n m K) h4 (band_degree_two hm s _ (by omega) h4 hval)
    (band_connected_chain hm s _ hn (by omega) h4 hval hfull hseam) ?_
  exact portsA0_connected hm _ hn hodd hseamR hT1 (cA0_T3 hm s h4 hn hmK)
    (cA0_snake hm s h4 hn hmK) (f2_cover hm s _ hn h4 hfull hpm)

end ruleA0

end AlspachW15

namespace AlspachW15
open SimpleGraph

section bridge
variable {A : Type} [AddCommGroup A]

lemma m_unique {a b : A} {m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (h1 : m • b ∈ AddSubgroup.zmultiples a) (h1' : m' • b ∈ AddSubgroup.zmultiples a)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a)
    (hmin' : ∀ k : ℕ, 0 < k → k < m' → k • b ∉ AddSubgroup.zmultiples a) : m = m' := by
  by_contra h
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact hmin' m hm h h1
  · exact hmin m' hm' h h1'

lemma zm_bridge {a b : A} {n m s : ℕ} [NeZero n] (hn : addOrderOf a = n) (hs : m • b = s • a)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a) (hm : 0 < m) (k : ℕ) :
    (k : ZMod n) ∈ AddSubgroup.zmultiples (s : ZMod n) ↔ k • a ∈ AddSubgroup.zmultiples b := by
  have key : ∀ z : ℤ, (z * m) • b = (z * s) • a := by
    intro z
    rw [mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hs]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    have hc : ((z * s : ℤ) : ZMod n) = ((k : ℤ) : ZMod n) := by
      push_cast; rw [← hz, zsmul_eq_mul]
    rw [ZMod.intCast_eq_intCast_iff] at hc
    have hka : (k : ℤ) • a = (z * s) • a := by
      rw [zsmul_eq_zsmul_iff_modEq, hn]; exact hc.symm
    rw [natCast_zsmul] at hka
    exact AddSubgroup.mem_zmultiples_iff.2 ⟨z * m, by rw [key, hka]⟩
  · intro h
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h
    have hm' : (0 : ℤ) < m := by exact_mod_cast hm
    obtain ⟨q, r, hzq, hr0, hrm⟩ : ∃ q r : ℤ, z = m * q + r ∧ 0 ≤ r ∧ r < m :=
      ⟨z / m, z % m, (Int.mul_ediv_add_emod z m).symm, Int.emod_nonneg _ hm'.ne',
        Int.emod_lt_of_pos _ hm'⟩
    have hzb : z • b = r • b + (q * s) • a := by
      rw [hzq, add_zsmul, mul_comm (m : ℤ) q, key, add_comm]
    have hr : r = 0 := by
      by_contra hne
      apply hmin r.toNat (by omega) (by omega)
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k - q * s, ?_⟩
      rw [← natCast_zsmul, Int.toNat_of_nonneg hr0, sub_zsmul, natCast_zsmul, ← hz, hzb]
      abel
    rw [hr, zero_zsmul, zero_add] at hzb
    rw [hzb] at hz
    have hc : (k : ℤ) • a = (q * s) • a := by rw [natCast_zsmul, hz]
    rw [zsmul_eq_zsmul_iff_modEq, hn] at hc
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨q, ?_⟩
    have := ((ZMod.intCast_eq_intCast_iff _ _ n).2 hc : ((k : ℤ) : ZMod n) = ((q * s : ℤ) : ZMod n))
    push_cast at this
    rw [this, zsmul_eq_mul]

lemma isG_bridge {a b : A} {n m s g : ℕ} [NeZero n] (hn : addOrderOf a = n) (hs : m • b = s • a)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a) (hm : 0 < m)
    (hg : 0 < g) (hgm : g • a ∈ AddSubgroup.zmultiples b)
    (hgmin : ∀ k : ℕ, 0 < k → k < g → k • a ∉ AddSubgroup.zmultiples b) :
    IsG (s : ZMod n) g where
  pos := hg
  mem := (zm_bridge hn hs hmin hm g).2 hgm
  min := fun k hk hkg h => hgmin k hk hkg ((zm_bridge hn hs hmin hm k).1 h)

end bridge

end AlspachW15

namespace AlspachW15
open SimpleGraph

section refl
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)

def reflT (p : ZMod n × Fin m) : ZMod n × Fin m := (-p.1, p.2)

lemma reflT_invol (p : ZMod n × Fin m) : reflT (reflT p) = p := by simp [reflT]

lemma reflT_astep (p : ZMod n × Fin m) : reflT (astep p) = aback (reflT p) := by
  obtain ⟨i, j⟩ := p
  show ((-(i + 1), j) : ZMod n × Fin m) = (-i - 1, j)
  rw [neg_add']

lemma reflT_bstep (p : ZMod n × Fin m) : reflT (bstep hm s p) = bstep hm (-s) (reflT p) := by
  obtain ⟨i, ⟨j, hj⟩⟩ := p
  by_cases h : j + 1 < m
  · rw [bstep_of_lt hm s i j h]
    show ((-i, ⟨j + 1, h⟩) : ZMod n × Fin m) = bstep hm (-s) (-i, ⟨j, hj⟩)
    rw [bstep_of_lt hm (-s) (-i) j h]
  · have e : (⟨j, hj⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e, bstep_top]
    show ((-(i + s), ⟨0, hm⟩) : ZMod n × Fin m) = bstep hm (-s) (-i, ⟨m - 1, by omega⟩)
    rw [bstep_top, neg_add]

lemma reflT_iff_a (p q : ZMod n × Fin m) : reflT q = astep (reflT p) ↔ p = astep q := by
  constructor
  · intro h
    have := congrArg reflT h
    rw [reflT_invol, reflT_astep, reflT_invol] at this
    rw [this, astep_aback]
  · rintro rfl
    rw [reflT_astep, astep_aback]

lemma reflT_iff_b (p q : ZMod n × Fin m) :
    reflT q = bstep hm (-s) (reflT p) ↔ q = bstep hm s p := by
  rw [← reflT_bstep]
  constructor
  · intro h; have := congrArg reflT h; rwa [reflT_invol, reflT_invol] at this
  · rintro rfl; rfl

def torRefl : tor n m hm s ≃g tor n m hm (-s) where
  toFun := reflT
  invFun := reflT
  left_inv := reflT_invol
  right_inv := reflT_invol
  map_rel_iff' := by
    intro p q
    simp only [Equiv.coe_fn_mk, tor, fromRel_adj]
    rw [reflT_iff_a, reflT_iff_a, reflT_iff_b, reflT_iff_b]
    have hinj : reflT p ≠ reflT q ↔ p ≠ q := by
      constructor
      · intro h e; exact h (by rw [e])
      · intro h e; apply h; rw [← reflT_invol p, e, reflT_invol]
    rw [hinj]
    tauto

end refl

section dispatch
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)

lemma ruleC1_any [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (hn : 3 ≤ n) (hm3 : 3 ≤ m) (hmodd : m % 2 = 1) (hgs : IsG s 1) : HD2 (tor n m hm s) := by
  classical
  have hN : 0 < addOrderOf s := addOrderOf_pos s
  have h1mem : (1 : ZMod n) ∈ AddSubgroup.zmultiples s := by
    have := hgs.mem; rwa [Nat.cast_one] at this
  haveI : Fact (1 < n) := ⟨by omega⟩
  obtain ⟨k, hk⟩ := zm_nat h1mem
  obtain ⟨k1, hk1, hk1N⟩ : ∃ k1 : ℕ, k1 • s = 1 ∧ k1 < addOrderOf s :=
    ⟨k % addOrderOf s, by rw [mod_addOrderOf_nsmul, ← hk], Nat.mod_lt _ hN⟩
  obtain ⟨k2, hk2, hk2N⟩ : ∃ k2 : ℕ, k2 • s = 2 ∧ k2 < addOrderOf s :=
    ⟨(2 * k1) % addOrderOf s, by rw [mod_addOrderOf_nsmul, two_mul, add_nsmul, hk1]; norm_num,
      Nat.mod_lt _ hN⟩
  have h20 : (2 : ZMod n) ≠ 0 := by
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_zero, show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by omega)] at this
    omega
  have hk10 : 0 < k1 := by
    rcases Nat.eq_zero_or_pos k1 with h | h
    · rw [h, zero_smul] at hk1; exact absurd hk1.symm one_ne_zero
    · exact h
  have hk20 : 0 < k2 := by
    rcases Nat.eq_zero_or_pos k2 with h | h
    · rw [h, zero_smul] at hk2; exact absurd hk2.symm h20
    · exact h
  have hk12 : k1 ≠ k2 := by
    intro h
    rw [h, hk2] at hk1
    have : (1 : ZMod n) = 0 := by linear_combination hk1
    exact one_ne_zero this
  obtain ⟨K, hK⟩ : ∃ K, m = 2 * K + 3 := ⟨(m - 3) / 2, by omega⟩
  rcases Nat.lt_or_gt_of_ne hk12 with hlt | hgt
  · exact ruleC1_hd2 hm s h4 hn hK k1 k2 hk1 hk2 hk10 hlt hk2N
  · -- use `-s` and the reflection
    have h4' : ∀ v, (tor n m hm (-s)).degree v = 4 := by
      intro v
      have := (torRefl hm s).degree_eq ((torRefl hm s).symm v)
      rw [RelIso.apply_symm_apply] at this
      rw [this, h4]
    have hN' : addOrderOf (-s) = addOrderOf s := addOrderOf_neg s
    have hneg : ∀ j : ℕ, j < addOrderOf s → (addOrderOf s - j) • (-s) = j • s := by
      intro j hj
      rw [smul_neg, ← neg_inj, neg_neg]
      have : (addOrderOf s - j) • s + j • s = 0 := by
        rw [← add_nsmul, Nat.sub_add_cancel hj.le, addOrderOf_nsmul_eq_zero]
      rw [eq_neg_iff_add_eq_zero.mpr this]
    have hd := ruleC1_hd2 hm (-s) h4' hn hK (addOrderOf s - k1) (addOrderOf s - k2) (by rw [hneg k1 hk1N, hk1])
      (by rw [hneg k2 hk2N, hk2]) (by omega) (by omega) (by rw [hN']; omega)
    exact HD2.of_iso (torRefl hm s).symm hd

theorem tor_hd2 [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (hn : 3 ≤ n) {g : ℕ} (hgs : IsG s g)
    (hcase : (m % 2 = g % 2 ∧ 2 ≤ g ∧ g ≤ m) ∨ (m % 2 = 0 ∧ g % 2 = 1 ∧ g < m ∧ g < n) ∨
      (g = 1 ∧ m % 2 = 1 ∧ 3 ≤ m) ∨ (m % 2 = 0 ∧ g % 2 = 1 ∧ g < m ∧ g = n)) :
    HD2 (tor n m hm s) := by
  rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h5⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h5⟩
  · exact ruleC_hd2 (K := (m - g) / 2) hm s h4 hn (by omega) h2 hgs
  · exact ruleA_hd2 (K := (m - g - 1) / 2) hm s h4 hn (by omega) h2 hgs h5
  · subst h1; exact ruleC1_any hm s h4 hn h3 h2 hgs
  · rw [h5] at hgs
    exact ruleA0_hd2 (K := (m - n - 1) / 2) hm s h4 hn (by omega) (by omega) hgs.n_zero

def RestTor : Prop :=
  ∀ (n m : ℕ) [NeZero n] (hm : 0 < m) (s : ZMod n) [DecidableRel (tor n m hm s).Adj],
    (∀ v, (tor n m hm s).degree v = 4) → 3 ≤ n → ∀ g : ℕ, IsG s g →
    (m % 2 = 1 ∧ g % 2 = 0 ∧ g < m) → HD2 (tor n m hm s)

end dispatch

end AlspachW15

namespace AlspachW15

open SimpleGraph

def permGraph {V : Type} (π : Equiv.Perm V) : SimpleGraph V :=
  SimpleGraph.fromRel fun x y => y = π x

lemma permGraph_adj {V : Type} (π : Equiv.Perm V) (x y : V) :
    (permGraph π).Adj x y ↔ x ≠ y ∧ (y = π x ∨ x = π y) := by
  unfold permGraph
  rw [SimpleGraph.fromRel_adj]

lemma perm_reach {V : Type} (π : Equiv.Perm V) (x : V) (k : ℕ) :
    (permGraph π).Reachable x ((π ^ k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    refine ih.trans ?_
    rw [pow_succ', Equiv.Perm.mul_apply]
    by_cases h : (π ^ k) x = π ((π ^ k) x)
    · rw [← h]
    · exact SimpleGraph.Adj.reachable ((permGraph_adj π _ _).2 ⟨h, Or.inl rfl⟩)

lemma perm_sq_ne {V : Type} [Fintype V] (π : Equiv.Perm V) (hcard : 3 ≤ Fintype.card V)
    (hc : ∀ x y, ∃ k : ℕ, (π ^ k) x = y) (x : V) : π (π x) ≠ x := by
  classical
  intro h
  have horb : ∀ k : ℕ, (π ^ k) x = x ∨ (π ^ k) x = π x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h1 | h1 <;> rw [h1]
      · exact Or.inr rfl
      · exact Or.inl h
  have hsub : (Finset.univ : Finset V) ⊆ {x, π x} := by
    intro y _
    obtain ⟨k, rfl⟩ := hc x y
    rcases horb k with h1 | h1 <;> simp [h1]
  have := Finset.card_le_card hsub
  rw [Finset.card_univ] at this
  have h2 := Finset.card_le_two (a := x) (b := π x)
  omega

lemma perm_ne {V : Type} [Fintype V] (π : Equiv.Perm V) (hcard : 3 ≤ Fintype.card V)
    (hc : ∀ x y, ∃ k : ℕ, (π ^ k) x = y) (x : V) : π x ≠ x := by
  intro h
  apply perm_sq_ne π hcard hc x
  rw [h, h]

lemma permGraph_connected {V : Type} [Fintype V] (π : Equiv.Perm V)
    (hc : ∀ x y, ∃ k : ℕ, (π ^ k) x = y) [Nonempty V] : (permGraph π).Connected := by
  refine ⟨fun x y => ?_⟩
  obtain ⟨k, rfl⟩ := hc x y
  exact perm_reach π x k

lemma permGraph_degree {V : Type} [Fintype V] [DecidableEq V] (π : Equiv.Perm V)
    (hcard : 3 ≤ Fintype.card V) (hc : ∀ x y, ∃ k : ℕ, (π ^ k) x = y)
    [DecidableRel (permGraph π).Adj] (x : V) : (permGraph π).degree x = 2 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have h1 := perm_ne π hcard hc x
  have h2 := perm_sq_ne π hcard hc x
  have hn : (permGraph π).neighborFinset x = {π x, π.symm x} := by
    ext y
    simp only [SimpleGraph.mem_neighborFinset, permGraph_adj, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, rfl | rfl⟩
      · exact Or.inl rfl
      · right; simp
    · rintro (rfl | rfl)
      · exact ⟨fun h => h1 h.symm, Or.inl rfl⟩
      · exact ⟨fun h => h1 (by simpa using (congrArg π h)), Or.inr (by simp)⟩
  rw [hn, Finset.card_pair]
  intro h
  apply h2
  rw [h]; simp

lemma ham_of_perm {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (π : Equiv.Perm V)
    (hcard : 3 ≤ Fintype.card V) (hc : ∀ x y, ∃ k : ℕ, (π ^ k) x = y)
    (hπ : ∀ x, G.Adj x (π x)) :
    ∃ (u : V) (c : G.Walk u u), c.IsHamiltonianCycle ∧
      (∀ e ∈ c.edges, ∃ x, e = s(x, π x)) ∧ (∀ x, s(x, π x) ∈ c.edges) := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hle : permGraph π ≤ G := by
    intro x y h
    rcases (permGraph_adj π x y).1 h with ⟨_, rfl | rfl⟩
    · exact hπ x
    · exact (hπ y).symm
  obtain ⟨u, c, hcH, hcov⟩ :=
    OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.connected_two_regular_hamiltonian_cycle
      (permGraph π) (permGraph_connected π hc) (fun v => permGraph_degree π hcard hc v)
  refine ⟨u, c.mapLe hle, ?_, ?_, ?_⟩
  · exact hcH.map (f := SimpleGraph.Hom.ofLE hle) Function.bijective_id
  · intro e he
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges] at he
    have hmem := c.edges_subset_edgeSet he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeSet, permGraph_adj] at hmem
      rcases hmem with ⟨_, rfl | rfl⟩
      · exact ⟨x, rfl⟩
      · exact ⟨y, Sym2.eq_swap⟩
  · intro x
    rw [SimpleGraph.Walk.edges_mapLe_eq_edges]
    apply hcov
    rw [SimpleGraph.mem_edgeSet, permGraph_adj]
    exact ⟨(perm_ne π hcard hc x).symm, Or.inl rfl⟩

lemma decomp_of_two_perms {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (σ τ : Equiv.Perm V) (hcard : 3 ≤ Fintype.card V)
    (hσ : ∀ x, G.Adj x (σ x)) (hτ : ∀ x, G.Adj x (τ x))
    (hσc : ∀ x y, ∃ k : ℕ, (σ ^ k) x = y) (hτc : ∀ x y, ∃ k : ℕ, (τ ^ k) x = y)
    (hdis : ∀ x y, s(x, σ x) ≠ s(y, τ y))
    (hcov : ∀ x y, G.Adj x y → (∃ z, s(x, y) = s(z, σ z)) ∨ (∃ z, s(x, y) = s(z, τ z))) :
    ∃ (u : Fin 2 → V) (c : ∀ j, G.Walk (u j) (u j)), (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ G.edgeSet, ∃ j, e ∈ (c j).edges) := by
  obtain ⟨u1, c1, h1, e1, f1⟩ := ham_of_perm G σ hcard hσc hσ
  obtain ⟨u2, c2, h2, e2, f2⟩ := ham_of_perm G τ hcard hτc hτ
  refine ⟨![u1, u2], fun j => Fin.cases (motive := fun j => G.Walk (![u1, u2] j) (![u1, u2] j)) c1
    (fun i => Fin.cases (motive := fun i : Fin 1 => G.Walk (![u1, u2] i.succ) (![u1, u2] i.succ))
      c2 (fun k => k.elim0) i) j, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact h1
    · exact h2
  · intro j₁ j₂ hj e he1 he2
    fin_cases j₁ <;> fin_cases j₂
    · exact hj rfl
    · obtain ⟨x, rfl⟩ := e1 _ he1
      obtain ⟨y, hy⟩ := e2 _ he2
      exact hdis x y hy
    · obtain ⟨x, rfl⟩ := e2 _ he1
      obtain ⟨y, hy⟩ := e1 _ he2
      exact hdis y x hy.symm
    · exact hj rfl
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rcases hcov x y he with ⟨z, hz⟩ | ⟨z, hz⟩
      · exact ⟨0, by rw [hz]; exact f1 z⟩
      · exact ⟨1, by rw [hz]; exact f2 z⟩

lemma addRight_pow_apply {V : Type} [AddCommGroup V] (a : V) (k : ℕ) (x : V) :
    ((Equiv.addRight a) ^ k) x = x + k • a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.coe_addRight, succ_nsmul]
    abel

lemma triv_decomp {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] (a b : A)
    (ha : ∀ x y : A, ∃ k : ℕ, x + k • a = y) (hb : ∀ x y : A, ∃ k : ℕ, x + k • b = y)
    (h2a : a + a ≠ 0) (hba : b ≠ a) (hbna : b ≠ -a) :
    ∃ (u : Fin 2 → A)
      (c : ∀ j, (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
        ({a, -a, b, -b} : Finset A)).Walk (u j) (u j)),
      (∀ j, (c j).IsHamiltonianCycle) ∧
      (∀ j₁ j₂, j₁ ≠ j₂ → ∀ e ∈ (c j₁).edges, e ∉ (c j₂).edges) ∧
      (∀ e ∈ (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
        ({a, -a, b, -b} : Finset A)).edgeSet, ∃ j, e ∈ (c j).edges) := by
  have ha0 : a ≠ 0 := by intro h; apply h2a; rw [h, add_zero]
  have hcard : 3 ≤ Fintype.card A := by
    have h3 : ({0, a, a + a} : Finset A).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · intro h; apply ha0
        calc a = a + a - a := by abel
          _ = a - a := by rw [← h]
          _ = 0 := sub_self a
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        refine ⟨fun h => ha0 h.symm, fun h => h2a h.symm⟩
    rw [← h3]
    exact Finset.card_le_univ _
  apply decomp_of_two_perms _ (Equiv.addRight a) (Equiv.addRight b) hcard
  · intro x
    rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ?_⟩
    · intro h; apply ha0; simpa using h.symm
    · simp
  · intro x
    have hb0 : b ≠ 0 := by
      intro h; rcases hb 0 a with ⟨k, hk⟩; rw [h, smul_zero, add_zero] at hk; exact ha0 hk.symm
    rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj]
    refine ⟨?_, Or.inl ?_⟩
    · intro h; apply hb0; simpa using h.symm
    · simp
  · intro x y
    obtain ⟨k, hk⟩ := ha x y
    exact ⟨k, by rw [addRight_pow_apply, hk]⟩
  · intro x y
    obtain ⟨k, hk⟩ := hb x y
    exact ⟨k, by rw [addRight_pow_apply, hk]⟩
  · intro x y h
    simp only [Equiv.coe_addRight] at h
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply hba
      rw [h1] at h2
      exact (add_left_cancel h2).symm
    · apply hbna
      have : x + a + b = x := by rw [h2, h1]
      calc b = x + a + b - x - a := by abel
        _ = -a := by rw [this]; abel
  · intro x y hxy
    rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj] at hxy
    obtain ⟨_, h⟩ := hxy
    simp only [Finset.mem_insert, Finset.mem_singleton, Equiv.coe_addRight] at h ⊢
    rcases h with (h | h | h | h) | (h | h | h | h)
    · left; exact ⟨x, by rw [show y = x + a by rw [← h]; abel]⟩
    · left; exact ⟨y, by rw [show x = y + a by rw [← neg_neg a, ← h]; abel]; exact Sym2.eq_swap⟩
    · right; exact ⟨x, by rw [show y = x + b by rw [← h]; abel]⟩
    · right; exact ⟨y, by rw [show x = y + b by rw [← neg_neg b, ← h]; abel]; exact Sym2.eq_swap⟩
    · left; exact ⟨y, by rw [show x = y + a by rw [← h]; abel]; exact Sym2.eq_swap⟩
    · left; exact ⟨x, by rw [show y = x + a by rw [← neg_neg a, ← h]; abel]⟩
    · right; exact ⟨y, by rw [show x = y + b by rw [← h]; abel]; exact Sym2.eq_swap⟩
    · right; exact ⟨x, by rw [show y = x + b by rw [← neg_neg b, ← h]; abel]⟩

end AlspachW15

namespace AlspachW15
open SimpleGraph

def GoodMG (m g : ℕ) : Prop :=
  (m % 2 = g % 2 ∧ 2 ≤ g ∧ g ≤ m) ∨ (g = 1 ∧ m % 2 = 1 ∧ 3 ≤ m) ∨ (m % 2 ≠ g % 2 ∧ g < m)

lemma good_or (x y : ℕ) (hx : 0 < x) (hy : 0 < y) (h : ¬ (x = 1 ∧ y = 1)) :
    GoodMG x y ∨ GoodMG y x := by
  unfold GoodMG; omega

section
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

lemma ord_ge_three {a : A} (ha : a + a ≠ 0) : 3 ≤ addOrderOf a := by
  have hpos := addOrderOf_pos a
  by_contra hlt
  rcases (show addOrderOf a = 1 ∨ addOrderOf a = 2 by omega) with h | h
  · have h0 := addOrderOf_nsmul_eq_zero a
    rw [h, one_nsmul] at h0
    exact ha (by rw [h0, add_zero])
  · apply ha; rw [← two_nsmul, ← h, addOrderOf_nsmul_eq_zero]

lemma setA_facts (a b : A) (ha : a + a ≠ 0) (hb : b + b ≠ 0) (hba : b ≠ a) (hbna : b ≠ -a) :
    (0 : A) ∉ ({a, -a, b, -b} : Finset A) ∧
    (∀ x ∈ ({a, -a, b, -b} : Finset A), -x ∈ ({a, -a, b, -b} : Finset A)) ∧
    ({a, -a, b, -b} : Finset A).card = 4 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (add_zero 0)
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (add_zero 0)
  have hana : a ≠ -a := by
    intro h; apply ha
    calc a + a = a + -a := by rw [← h]
      _ = 0 := add_neg_cancel a
  have hbnb : b ≠ -b := by
    intro h; apply hb
    calc b + b = b + -b := by rw [← h]
      _ = 0 := add_neg_cancel b
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => ha0 h.symm, fun h => ha0 (neg_eq_zero.1 h.symm), fun h => hb0 h.symm,
      fun h => hb0 (neg_eq_zero.1 h.symm)⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  · have h1 : a ∉ ({-a, b, -b} : Finset A) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hana, fun h => hba h.symm, fun h => hbna (by rw [h, neg_neg])⟩
    have h2 : -a ∉ ({b, -b} : Finset A) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hbna h.symm, fun h => hba (neg_inj.1 h).symm⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hbnb]

lemma gen_one {a b : A} (hgen : ∀ x : A, ∃ i j : ℕ, x = i • a + j • b)
    (hb : (1 : ℕ) • b ∈ AddSubgroup.zmultiples a) : ∀ x y : A, ∃ k : ℕ, x + k • a = y := by
  intro x y
  have hbm : b ∈ AddSubgroup.zmultiples a := by rwa [one_nsmul] at hb
  obtain ⟨i, j, hij⟩ := hgen (y - x)
  have hmem : y - x ∈ AddSubgroup.zmultiples a := by
    rw [hij]
    exact add_mem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _)
      (AddSubgroup.nsmul_mem _ hbm _)
  obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
  have ho : (0 : ℤ) < (addOrderOf a : ℤ) := by exact_mod_cast addOrderOf_pos a
  refine ⟨(z % (addOrderOf a : ℤ)).toNat, ?_⟩
  rw [← natCast_zsmul, Int.toNat_of_nonneg (Int.emod_nonneg _ ho.ne'), mod_addOrderOf_zsmul, hz]
  abel

lemma tor_good (hRest : RestTor) (a b : A) (ha : a + a ≠ 0)
    (hgen : ∀ x : A, ∃ i j : ℕ, x = i • a + j • b)
    (h0 : (0 : A) ∉ ({a, -a, b, -b} : Finset A))
    (hsym : ∀ x ∈ ({a, -a, b, -b} : Finset A), -x ∈ ({a, -a, b, -b} : Finset A))
    (hcard : ({a, -a, b, -b} : Finset A).card = 4)
    (g : ℕ) (hg : 0 < g) (hgm : g • a ∈ AddSubgroup.zmultiples b)
    (hgmin : ∀ k : ℕ, 0 < k → k < g → k • a ∉ AddSubgroup.zmultiples b)
    (n m : ℕ) [NeZero n] (hm : 0 < m) (s : ℕ) (hn : addOrderOf a = n) (hs : m • b = s • a)
    (hmin : ∀ k : ℕ, 0 < k → k < m → k • b ∉ AddSubgroup.zmultiples a) (hgood : GoodMG m g) :
    HD2 (tor n m hm (s : ZMod n)) := by
  classical
  have hgs := isG_bridge hn hs hmin hm hg hgm hgmin
  have h4 := tor_degree_four hn hm s hs hmin hgen h0 hsym hcard
  have hn3 : 3 ≤ n := by rw [← hn]; exact ord_ge_three ha
  rcases hgood with h | h | ⟨hpar, hlt⟩
  · exact tor_hd2 hm _ h4 hn3 hgs (Or.inl h)
  · exact tor_hd2 hm _ h4 hn3 hgs (Or.inr (Or.inr (Or.inl h)))
  · rcases Nat.mod_two_eq_zero_or_one m with hm2 | hm2
    · rcases Nat.lt_or_ge g n with hgn | hgn
      · exact tor_hd2 hm _ h4 hn3 hgs (Or.inr (Or.inl ⟨hm2, by omega, hlt, hgn⟩))
      · exact tor_hd2 hm _ h4 hn3 hgs
          (Or.inr (Or.inr (Or.inr ⟨hm2, by omega, hlt, le_antisymm hgs.le hgn⟩)))
    · exact hRest n m hm _ h4 hn3 g hgs ⟨hm2, by omega, hlt⟩

theorem caseA_main (hRest : RestTor) (a b : A) (ha : a + a ≠ 0) (hb : b + b ≠ 0) (hba : b ≠ a)
    (hbna : b ≠ -a)
    (hc : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, -b} : Finset A)).Connected) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A)) := by
  classical
  have hS : ({b, -b, a, -a} : Finset A) = {a, -a, b, -b} := by
    ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hc' : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, -b, a, -a} : Finset A)).Connected := by rw [hS]; exact hc
  obtain ⟨h0, hsym, hcard⟩ := setA_facts a b ha hb hba hbna
  obtain ⟨h0', hsym', hcard'⟩ :=
    setA_facts b a hb ha (Ne.symm hba) (fun h => hbna (by rw [h, neg_neg]))
  have hgen := gen_of_connected hc
  have hgen' := gen_of_connected hc'
  obtain ⟨mA, hmA, hminA, sA, hsA⟩ := exists_m_s a b
  obtain ⟨mB, hmB, hminB, sB, hsB⟩ := exists_m_s b a
  have hmemA : mA • b ∈ AddSubgroup.zmultiples a := by
    rw [hsA]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _
  have hmemB : mB • a ∈ AddSubgroup.zmultiples b := by
    rw [hsB]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples b) _
  by_cases h11 : mA = 1 ∧ mB = 1
  · obtain ⟨h1, h1'⟩ := h11
    subst h1 h1'
    exact triv_decomp a b (gen_one hgen hmemA) (gen_one hgen' hmemB) ha hba hbna
  rcases good_or mA mB hmA hmB h11 with hg | hg
  · apply caseA_of_tor a b hc
    intro n m _ hm s hn hs hmin
    have hmm : m = mA := m_unique hm hmA
      (by rw [hs]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _) hmemA hmin hminA
    subst hmm
    exact tor_good hRest a b ha hgen h0 hsym hcard mB hmB hmemB hminB n m hm s hn hs hmin hg
  · rw [← hS]
    apply caseA_of_tor b a hc'
    intro n m _ hm s hn hs hmin
    have hmm : m = mB := m_unique hm hmB
      (by rw [hs]; exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples b) _) hmemB hmin hminB
    subst hmm
    exact tor_good hRest b a hb hgen' h0' hsym' hcard' mA hmA hmemA hminA n m hm s hn hs hmin hg

end

end AlspachW15

namespace AlspachW15
open SimpleGraph

section cyc
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (c : Fin m → Option (ZMod n))

theorem band_connected_cyc (hmodd : m % 2 = 1) [DecidableRel (tor n m hm s).Adj]
    (h4 : ∀ v, (tor n m hm s).degree v = 4) (hval : ValidSq hm s c)
    (X : Fin m → ZMod n) (hX : ∀ j, c j = some (X j)) : (band hm s c).Connected := by
  have hH : ∀ (i : ZMod n) (j : Fin m), i ≠ X j → ¬ sqB c (bback hm s (i, j)) →
      (band hm s c).Adj (i, j) (astep (i, j)) := by
    intro i j h1 h2
    refine ((band_adj_nbrs hm s c h4 (i, j)).1).2 ⟨?_, h2⟩
    show ¬ c j = some i
    rw [hX]; exact fun h => h1 (Option.some_injective _ h).symm
  have hV1 : ∀ j : Fin m, (band hm s c).Adj (X j, j) (bstep hm s (X j, j)) := fun j =>
    ((band_adj_nbrs hm s c h4 (X j, j)).2.2.1).2 (Or.inl (hX j))
  have hV2 : ∀ j : Fin m, (band hm s c).Adj (X j + 1, j) (bstep hm s (X j + 1, j)) := fun j =>
    ((band_adj_nbrs hm s c h4 (X j + 1, j)).2.2.1).2 (Or.inr (by
      show c j = some (X j + 1 - 1)
      rw [add_sub_cancel_right]; exact hX j))
  have rowfacts : ∀ (j : Fin m) (e2 : ZMod n), X j ≠ e2 →
      (∀ i, i ≠ X j → i ≠ e2 → (band hm s c).Adj (i, j) (astep (i, j))) →
      (band hm s c).Reachable (X j + 1, j) (e2, j) ∧
      (band hm s c).Reachable (e2 + 1, j) (X j, j) ∧
      ∀ i, (band hm s c).Reachable (X j + 1, j) (i, j) ∨ (band hm s c).Reachable (X j, j) (i, j) := by
    intro j e2 hne hed
    refine ⟨?_, ?_, ?_⟩
    · have := row_arc _ j (X j) e2 hed _ le_rfl
      rwa [ZMod.natCast_zmod_val, show X j + 1 + (e2 - X j - 1) = e2 by ring] at this
    · have := row_arc _ j e2 (X j) (fun i h1 h2 => hed i h2 h1) _ le_rfl
      rwa [ZMod.natCast_zmod_val, show e2 + 1 + (X j - e2 - 1) = X j by ring] at this
    · intro i
      rcases row_two_gaps _ j (X j) e2 hne hed i with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
  have hed0 : ∀ i, i ≠ X ⟨0, hm⟩ → i ≠ X ⟨m - 1, by omega⟩ + s →
      (band hm s c).Adj (i, ⟨0, hm⟩) (astep (i, ⟨0, hm⟩)) := by
    intro i h1 h2
    apply hH i _ h1
    rw [bback_zero hm s i]
    show ¬ c ⟨m - 1, _⟩ = some (i - s)
    rw [hX]; intro h
    apply h2
    rw [Option.some_injective _ h]; ring
  have hne0 : X ⟨0, hm⟩ ≠ X ⟨m - 1, by omega⟩ + s := by
    intro h
    have := hval (X ⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩) (hX _)
    rw [bstep_top] at this
    exact this (by show c ⟨0, hm⟩ = some (X ⟨m - 1, _⟩ + s); rw [hX, h])
  have hed_succ : ∀ (j : ℕ) (hj : j + 1 < m) (i : ZMod n), i ≠ X ⟨j + 1, hj⟩ →
      i ≠ X ⟨j, by omega⟩ → (band hm s c).Adj (i, ⟨j + 1, hj⟩) (astep (i, ⟨j + 1, hj⟩)) := by
    intro j hj i h1 h2
    apply hH i _ h1
    rw [bback_of_pos hm s i (j + 1) hj (by omega)]
    show ¬ c ⟨j + 1 - 1, _⟩ = some i
    rw [c_congr c _ (by omega) (show j + 1 - 1 = j by omega), hX]
    exact fun h => h2 (Option.some_injective _ h).symm
  have hne_succ : ∀ (j : ℕ) (hj : j + 1 < m), X ⟨j + 1, hj⟩ ≠ X ⟨j, by omega⟩ := by
    intro j hj h
    have := hval (X ⟨j, by omega⟩, ⟨j, by omega⟩) (hX _)
    rw [bstep_of_lt hm s _ j hj] at this
    exact this (by show c ⟨j + 1, hj⟩ = some (X ⟨j, _⟩); rw [hX, h])
  have chain : ∀ (j : ℕ) (hj : j < m),
      (j % 2 = 0 → (band hm s c).Reachable (X ⟨0, hm⟩, ⟨0, hm⟩) (X ⟨j, hj⟩, ⟨j, hj⟩) ∧
        (band hm s c).Reachable (X ⟨0, hm⟩ + 1, ⟨0, hm⟩) (X ⟨j, hj⟩ + 1, ⟨j, hj⟩)) ∧
      (j % 2 = 1 → (band hm s c).Reachable (X ⟨0, hm⟩ + 1, ⟨0, hm⟩) (X ⟨j, hj⟩, ⟨j, hj⟩) ∧
        (band hm s c).Reachable (X ⟨0, hm⟩, ⟨0, hm⟩) (X ⟨j, hj⟩ + 1, ⟨j, hj⟩)) := by
    intro j
    induction j with
    | zero =>
      intro hj
      exact ⟨fun _ => ⟨Reachable.refl _, Reachable.refl _⟩, fun h => absurd h (by omega)⟩
    | succ j ih =>
      intro hj
      obtain ⟨hA, hB, -⟩ := rowfacts ⟨j + 1, hj⟩ (X ⟨j, by omega⟩) (hne_succ j hj)
        (hed_succ j hj)
      have v1 : (band hm s c).Reachable (X ⟨j, by omega⟩, ⟨j, by omega⟩)
          (X ⟨j, by omega⟩, ⟨j + 1, hj⟩) := by
        have := hV1 ⟨j, by omega⟩
        rw [bstep_of_lt hm s _ j hj] at this
        exact this.reachable
      have v2 : (band hm s c).Reachable (X ⟨j, by omega⟩ + 1, ⟨j, by omega⟩)
          (X ⟨j, by omega⟩ + 1, ⟨j + 1, hj⟩) := by
        have := hV2 ⟨j, by omega⟩
        rw [bstep_of_lt hm s _ j hj] at this
        exact this.reachable
      have uv := v1.trans hA.symm
      have vu := v2.trans hB
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨a1, a2⟩ := ih1 (by omega)
        exact ⟨a2.trans vu, a1.trans uv⟩
      · obtain ⟨a1, a2⟩ := ih0 (by omega)
        exact ⟨a2.trans vu, a1.trans uv⟩
  obtain ⟨hA0, -, hall0⟩ := rowfacts ⟨0, hm⟩ (X ⟨m - 1, by omega⟩ + s) hne0 hed0
  have hseam1 : (band hm s c).Reachable (X ⟨m - 1, by omega⟩, ⟨m - 1, by omega⟩)
      (X ⟨m - 1, by omega⟩ + s, ⟨0, hm⟩) := by
    have := hV1 ⟨m - 1, by omega⟩
    rw [bstep_top] at this
    exact this.reachable
  have hUV : (band hm s c).Reachable (X ⟨0, hm⟩, ⟨0, hm⟩) (X ⟨0, hm⟩ + 1, ⟨0, hm⟩) := by
    obtain ⟨hl, -⟩ := chain (m - 1) (by omega)
    obtain ⟨hu, -⟩ := hl (by omega)
    exact (hu.trans hseam1).trans hA0.symm
  have hrow : ∀ (j : ℕ) (hj : j < m) (i : ZMod n),
      (band hm s c).Reachable (X ⟨j, hj⟩ + 1, ⟨j, hj⟩) (i, ⟨j, hj⟩) ∨
        (band hm s c).Reachable (X ⟨j, hj⟩, ⟨j, hj⟩) (i, ⟨j, hj⟩) := by
    intro j hj i
    rcases j with _ | j
    · exact hall0 i
    · exact (rowfacts ⟨j + 1, hj⟩ _ (hne_succ j hj) (hed_succ j hj)).2.2 i
  have hUall : ∀ (j : ℕ) (hj : j < m),
      (band hm s c).Reachable (X ⟨0, hm⟩, ⟨0, hm⟩) (X ⟨j, hj⟩, ⟨j, hj⟩) ∧
        (band hm s c).Reachable (X ⟨0, hm⟩, ⟨0, hm⟩) (X ⟨j, hj⟩ + 1, ⟨j, hj⟩) := by
    intro j hj
    obtain ⟨h0, h1⟩ := chain j hj
    rcases Nat.mod_two_eq_zero_or_one j with hp | hp
    · obtain ⟨a, b⟩ := h0 hp; exact ⟨a, hUV.trans b⟩
    · obtain ⟨a, b⟩ := h1 hp; exact ⟨hUV.trans a, b⟩
  rw [connected_iff_exists_forall_reachable]
  refine ⟨(X ⟨0, hm⟩, ⟨0, hm⟩), ?_⟩
  rintro ⟨i, ⟨j, hj⟩⟩
  rcases hrow j hj i with h | h
  · exact (hUall j hj).2.trans h
  · exact (hUall j hj).1.trans h

end cyc

end AlspachW15

namespace AlspachW15
open SimpleGraph

section genv
variable {n m K : ℕ} [NeZero n] {c : Fin m → Option (ZMod n)}
variable (hc : ∀ (j : ℕ) (hj : j + 1 < m), c ⟨j, by omega⟩ = cC n m K ⟨j, by omega⟩)
include hc

lemma cG_some (j : ℕ) (hj : j + 1 < m) :
    ∃ x : ℕ, c ⟨j, by omega⟩ = some (x : ZMod n) ∧ (j < 2 * K → x ≤ 1) ∧
      (2 * K ≤ j → x = j - 2 * K) := by
  obtain ⟨x, hx, h1, h2⟩ := cC_some (n := n) (m := m) (K := K) j hj
  exact ⟨x, by rw [hc j hj]; exact hx, h1, h2⟩

lemma cG_mod2 (j : ℕ) (hj : j + 1 < m) (hjK : j ≤ 2 * K + 1) :
    c ⟨j, by omega⟩ = some ((j % 2 : ℕ) : ZMod n) := by
  rw [hc j hj]; exact cC_mod2 j hj hjK

lemma cG_hi (j : ℕ) (hj : j + 1 < m) (hjK : 2 * K ≤ j) :
    c ⟨j, by omega⟩ = some ((j - 2 * K : ℕ) : ZMod n) := by
  rw [hc j hj]; exact cC_hi j hj hjK

lemma cG_pm {g : ℕ} (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) :
    ∀ (j : ℕ) (hj : j + 2 < m) (x y : ZMod n), c ⟨j, by omega⟩ = some x →
      c ⟨j + 1, by omega⟩ = some y → y = x + 1 ∨ y = x - 1 := by
  intro j hj x y hx hy
  rw [hc j (by omega)] at hx
  rw [hc (j + 1) (by omega)] at hy
  exact cC_pm (n := n) hn hmK hg2 j hj x y hx hy

end genv

section gen
variable {n m K g : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) {c : Fin m → Option (ZMod n)}
variable (hc : ∀ (j : ℕ) (hj : j + 1 < m), c ⟨j, by omega⟩ = cC n m K ⟨j, by omega⟩)
variable [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)

include h4 in
lemma cG_V (j : ℕ) (hj : j + 1 < m) (k x : ℕ)
    (hcj : c ⟨j, by omega⟩ = some (x : ZMod n)) (hx : x + 1 < n) (hk : k < n)
    (h1 : k ≠ x) (h2 : k ≠ x + 1) :
    ((tor n m hm s \ band hm s c)).Adj ((k : ZMod n), ⟨j, by omega⟩) ((k : ZMod n), ⟨j + 1, hj⟩) := by
  have := vert_f2 hm s c h4 ⟨j, by omega⟩ x k hcj hx hk h1 h2
  rwa [bstep_of_lt hm s _ j hj] at this

include h4 in
lemma cG_Hb (j : ℕ) (hj : j < m) (a b : ℕ) (hab : a + 1 = b)
    (hcj : c ⟨j, hj⟩ = some (a : ZMod n)) :
    ((tor n m hm s \ band hm s c)).Adj ((a : ZMod n), ⟨j, hj⟩) ((b : ZMod n), ⟨j, hj⟩) := by
  have := horiz_bot_f2 hm s c h4 ⟨j, hj⟩ (a : ZMod n) hcj
  rw [← hab]
  have ea : astep (((a : ℕ) : ZMod n), (⟨j, hj⟩ : Fin m)) = (((a + 1 : ℕ) : ZMod n), ⟨j, hj⟩) := by
    simp [astep]
  rwa [ea] at this

include h4 in
lemma cG_Ht (j : ℕ) (hj : j + 1 < m) (a b : ℕ) (hab : a + 1 = b)
    (hcj : c ⟨j, by omega⟩ = some (a : ZMod n)) :
    ((tor n m hm s \ band hm s c)).Adj ((a : ZMod n), ⟨j + 1, hj⟩) ((b : ZMod n), ⟨j + 1, hj⟩) := by
  have := horiz_top_f2 hm s c h4 j hj (a : ZMod n) hcj
  rw [← hab]
  have ea : astep (((a : ℕ) : ZMod n), (⟨j + 1, hj⟩ : Fin m)) =
      (((a + 1 : ℕ) : ZMod n), ⟨j + 1, hj⟩) := by
    simp [astep]
  rwa [ea] at this

include h4 hc in

lemma cG_snake (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) :
    ∀ (k : ℕ) (hk : k ≤ K), ((tor n m hm s \ band hm s c)).Reachable (bot hm ((2 : ℕ) : ZMod n))
      (((2 : ℕ) : ZMod n), ⟨2 * k, by omega⟩) := by
  intro k hk
  induction k with
  | zero => exact Reachable.refl _
  | succ k ih =>
    have ih' := ih (by omega)
    have c0 : c ⟨2 * k, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cG_mod2 hc (2 * k) (by omega) (by omega)]; congr 2; omega
    have c1 : c ⟨2 * k + 1, by omega⟩ = some ((1 : ℕ) : ZMod n) := by
      rw [cG_mod2 hc (2 * k + 1) (by omega) (by omega)]; congr 2; omega
    have c2 : c ⟨2 * k + 1 + 1, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cG_mod2 hc (2 * k + 1 + 1) (by omega) (by omega)]; congr 2; omega
    have e1 := cG_V hm s h4 (2 * k) (by omega) 2 0 c0 (by omega) (by omega) (by omega) (by omega)
    have e2 := cG_Hb hm s h4 (2 * k + 1) (by omega) 1 2 rfl c1
    have e3 := cG_Ht hm s h4 (2 * k) (by omega) 0 1 rfl c0
    have e4 := cG_V hm s h4 (2 * k + 1) (by omega) 0 1 c1 (by omega) (by omega) (by omega)
      (by omega)
    have e5 := cG_Hb hm s h4 (2 * k + 1 + 1) (by omega) 0 1 rfl c2
    have e6 := cG_Ht hm s h4 (2 * k + 1) (by omega) 1 2 rfl c1
    have : (⟨2 * (k + 1), by omega⟩ : Fin m) = ⟨2 * k + 1 + 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [this]
    exact ih'.trans (e1.reachable.trans (e2.reachable.symm.trans (e3.reachable.symm.trans
      (e4.reachable.trans (e5.reachable.trans e6.reachable)))))

include h4 hc in
lemma cG_thru (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) :
    ∀ i : ZMod n, g ≤ i.val → ((tor n m hm s \ band hm s c)).Reachable (bot hm i) (top hm i) := by
  intro i hi
  have hin := ZMod.val_lt i
  rcases (show 3 ≤ i.val ∨ i.val = 2 by omega) with h3 | h2
  · have := col_reach ((tor n m hm s \ band hm s c)) hm s i 0 (m - 1) (by omega) (fun t ht ht' => by
      obtain ⟨x, hx, hlo, hhi⟩ := cG_some hc (0 + t) (by omega)
      have hx1 : x + 1 < i.val := by
        by_cases htK : 0 + t < 2 * K
        · have := hlo htK; omega
        · have := hhi (by omega); omega
      have := vert_f2 hm s c h4 ⟨0 + t, ht'⟩ x i.val hx (by omega) hin (by omega)
        (by omega)
      rwa [ZMod.natCast_zmod_val] at this)
    have e : (⟨0 + (m - 1), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e] at this
    exact this
  · have hg : g = 2 := by omega
    have hi2 : i = ((2 : ℕ) : ZMod n) := by rw [← h2, ZMod.natCast_zmod_val]
    rw [hi2]
    have r1 := cG_snake hm s hc h4 hn hmK hg2 K le_rfl
    have c0 : c ⟨2 * K, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cG_mod2 hc (2 * K) (by omega) (by omega)]; congr 2; omega
    have e1 := cG_V hm s h4 (2 * K) (by omega) 2 0 c0 (by omega) (by omega) (by omega)
      (by omega)
    have e : (⟨2 * K + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e] at e1
    exact r1.trans e1.reachable

include h4 hc in
lemma cG_T2 (hn : 3 ≤ n) (hmK : m = 2 * K + g) (hg2 : 2 ≤ g) (hgn : g ≤ n) :
    ∀ k : ℕ, 2 ≤ k → k < g →
      ((tor n m hm s \ band hm s c)).Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n)) := by
  intro k hk2 hkg
  by_cases hk : k = 2
  · subst hk
    have r1 := cG_snake hm s hc h4 hn hmK hg2 K le_rfl
    have c0 : c ⟨2 * K, by omega⟩ = some ((0 : ℕ) : ZMod n) := by
      rw [cG_mod2 hc (2 * K) (by omega) (by omega)]; congr 2; omega
    have c1 : c ⟨2 * K + 1, by omega⟩ = some ((1 : ℕ) : ZMod n) := by
      rw [cG_mod2 hc (2 * K + 1) (by omega) (by omega)]; congr 2; omega
    have e1 := cG_V hm s h4 (2 * K) (by omega) 2 0 c0 (by omega) (by omega) (by omega)
      (by omega)
    have e2 := cG_Hb hm s h4 (2 * K + 1) (by omega) 1 2 rfl c1
    have e3 := cG_Ht hm s h4 (2 * K) (by omega) 0 1 rfl c0
    have v := col_reach ((tor n m hm s \ band hm s c)) hm s ((0 : ℕ) : ZMod n) (2 * K + 1) (g - 2) (by omega)
      (fun t ht ht' => by
        obtain ⟨x, hx, _, hhi⟩ := cG_some hc (2 * K + 1 + t) (by omega)
        have := hhi (by omega)
        exact vert_f2 hm s c h4 ⟨2 * K + 1 + t, ht'⟩ x 0 hx (by omega) (by omega)
          (by omega) (by omega))
    have e : (⟨2 * K + 1 + (g - 2), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [e] at v
    rw [show (2 - 2 : ℕ) = 0 from rfl]
    exact r1.trans (e1.reachable.trans (e2.reachable.symm.trans (e3.reachable.symm.trans v)))
  · have hk3 : 3 ≤ k := by omega
    set r := 2 * K + k - 2 with hr
    have v1 := col_reach ((tor n m hm s \ band hm s c)) hm s (k : ZMod n) 0 (r + 1) (by omega) (fun t ht ht' => by
      obtain ⟨x, hx, hlo, hhi⟩ := cG_some hc (0 + t) (by omega)
      have hx1 : x + 1 < k := by
        by_cases htK : 0 + t < 2 * K
        · have := hlo htK; omega
        · have := hhi (by omega); omega
      exact vert_f2 hm s c h4 ⟨0 + t, ht'⟩ x k hx (by omega) (by omega) (by omega)
        (by omega))
    have e0 : (⟨0 + (r + 1), by omega⟩ : Fin m) = ⟨r + 1, by omega⟩ := fin_mk_eq _ _ (by omega)
    rw [e0] at v1
    have cr1 : c ⟨r + 1, by omega⟩ = some ((k - 1 : ℕ) : ZMod n) := by
      rw [cG_hi hc (r + 1) (by omega) (by omega)]; congr 2; omega
    have cr : c ⟨r, by omega⟩ = some ((k - 2 : ℕ) : ZMod n) := by
      rw [cG_hi hc r (by omega) (by omega)]; congr 2; omega
    have e2 := cG_Hb hm s h4 (r + 1) (by omega) (k - 1) k (by omega) cr1
    have e3 := cG_Ht hm s h4 r (by omega) (k - 2) (k - 1) (by omega) cr
    have v2 := col_reach ((tor n m hm s \ band hm s c)) hm s ((k - 2 : ℕ) : ZMod n) (r + 1) (m - 1 - (r + 1)) (by omega)
      (fun t ht ht' => by
        obtain ⟨x, hx, _, hhi⟩ := cG_some hc (r + 1 + t) (by omega)
        have := hhi (by omega)
        exact vert_f2 hm s c h4 ⟨r + 1 + t, ht'⟩ x (k - 2) hx (by omega) (by omega)
          (by omega) (by omega))
    have e : (⟨r + 1 + (m - 1 - (r + 1)), by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ :=
      fin_mk_eq _ _ (by omega)
    rw [e] at v2
    exact v1.trans (e2.reachable.symm.trans (e3.reachable.symm.trans v2))

end gen

end AlspachW15

namespace AlspachW15
open SimpleGraph

def cBv (K j : ℕ) : ℕ := if j < 2 * K then j % 2 else j - 2 * K

def cB (n m K : ℕ) (j : Fin m) : Option (ZMod n) := some ((cBv K j.val : ℕ) : ZMod n)

lemma cB_cC {n m K : ℕ} (j : ℕ) (hj : j + 1 < m) :
    cB n m K ⟨j, by omega⟩ = cC n m K ⟨j, by omega⟩ := by
  show some ((cBv K j : ℕ) : ZMod n) = _
  unfold cBv
  by_cases h : j < 2 * K
  · rw [if_pos h, cC_lo j _ h]
  · rw [if_neg h, cC_hi j hj (by omega)]

lemma cB_cC2 {n m K : ℕ} (hmK : m = 2 * K + 1) (j : ℕ) (hj : j + 1 < m) :
    cB n m K ⟨j, by omega⟩ = cC n m (K - 1) ⟨j, by omega⟩ := by
  show some ((cBv K j : ℕ) : ZMod n) = _
  unfold cBv
  rw [if_pos (by omega : j < 2 * K)]
  by_cases h : j < 2 * (K - 1)
  · rw [cC_lo j _ h]
  · rw [cC_hi j hj (by omega)]; congr 2; omega

section chainsB
variable {n m : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n) (H : SimpleGraph (ZMod n × Fin m))

lemma chain_part (x : ZMod n) : ∀ L : ℕ, 1 ≤ L →
    (∀ k, k < L → H.Reachable (top hm (x + k • s)) (bot hm (x + k • s + s))) →
    (∀ k, 1 ≤ k → k < L → H.Reachable (bot hm (x + k • s)) (top hm (x + k • s))) →
    H.Reachable (top hm x) (bot hm (x + L • s)) := by
  intro L
  induction L with
  | zero => intro h; omega
  | succ L ih =>
    intro _ hse hth
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simpa using hse 0 (by omega)
    · have h1 := ih hL (fun k hk => hse k (by omega)) (fun k hk1 hk2 => hth k hk1 (by omega))
      have h2 := (hth L hL (by omega)).trans (hse L (by omega))
      rw [add_assoc, ← succ_nsmul] at h2
      exact h1.trans h2

lemma val_ne_of {g : ℕ} {i : ZMod n} (hi : g ≤ i.val) {r : ℕ} (hr : r < g) (hrn : r < n) :
    i ≠ (r : ZMod n) := by
  intro h
  rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt hrn] at hi
  omega

lemma portsB4_connected {g : ℕ} (hg : IsG s g) (hg4 : 4 ≤ g) (hge : g % 2 = 0)
    (hseam : ∀ i : ZMod n, i ≠ ((g - 2 : ℕ) : ZMod n) → i ≠ ((g - 1 : ℕ) : ZMod n) →
      H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, g - 1 ≤ i.val → H.Reachable (bot hm i) (top hm i))
    (hT1 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((1 : ℕ) : ZMod n)))
    (hT2 : ∀ k : ℕ, 2 ≤ k → k < g - 1 →
      H.Reachable (bot hm (k : ZMod n)) (top hm ((k - 2 : ℕ) : ZMod n)))
    (hU : H.Reachable (top hm ((g - 3 : ℕ) : ZMod n)) (top hm ((g - 2 : ℕ) : ZMod n)))
    (hS : H.Reachable (top hm ((g - 2 : ℕ) : ZMod n)) (top hm ((g - 1 : ℕ) : ZMod n)))
    (hcover : ∀ v, ∃ i, H.Reachable v (bot hm i) ∨ H.Reachable v (top hm i)) :
    H.Connected := by
  classical
  have hgn := hg.le
  have hN := addOrderOf_pos s
  have hval : ∀ k : ℕ, k < n → ((k : ZMod n)).val = k := fun k hk => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have chr : ∀ r : ℕ, r < g - 2 → H.Reachable (top hm (r : ZMod n)) (bot hm (r : ZMod n)) := by
    intro r hr
    have hrv := hval r (by omega)
    have := chain_part hm s H (r : ZMod n) (addOrderOf s) hN (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · rw [zero_smul, add_zero]
        exact hseam _ (natCast_ne_of_lt (by omega) (by omega) (by omega))
          (natCast_ne_of_lt (by omega) (by omega) (by omega))
      · have hv := hg.val_ge s (r := (r : ZMod n)) (by omega) hk0 hk
        exact hseam _ (val_ne_of hv (by omega) (by omega)) (val_ne_of hv (by omega) (by omega)))
      (fun k hk1 hk2 => hthru _ (by
        have := hg.val_ge s (r := (r : ZMod n)) (by omega) (by omega) hk2; omega))
    rwa [addOrderOf_nsmul_eq_zero, add_zero] at this
  have hodd : ∀ t : ℕ, 2 * t + 1 ≤ g - 3 →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((2 * t + 1 : ℕ) : ZMod n)) ∧
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm ((2 * t + 1 : ℕ) : ZMod n)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨hT1, hT1.trans (chr 1 (by omega)).symm⟩
    | succ t ih =>
      intro h
      have ht := (ih (by omega)).2
      have := hT2 (2 * (t + 1) + 1) (by omega) (by omega)
      rw [show 2 * (t + 1) + 1 - 2 = 2 * t + 1 by omega] at this
      have hb := ht.trans this.symm
      exact ⟨hb, hb.trans (chr _ (by omega)).symm⟩
  have htop3 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm ((g - 3 : ℕ) : ZMod n)) := by
    have := (hodd ((g - 4) / 2) (by omega)).2
    rwa [show 2 * ((g - 4) / 2) + 1 = g - 3 by omega] at this
  have htop2 := htop3.trans hU
  have htop1 := htop2.trans hS
  have hbot1 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((g - 1 : ℕ) : ZMod n)) :=
    htop1.trans (hthru _ (by rw [hval _ (by omega)])).symm
  have heven : ∀ t : ℕ, 2 * t ≤ g - 2 →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((2 * t : ℕ) : ZMod n)) ∧
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm ((2 * t : ℕ) : ZMod n)) := by
    intro t
    induction t with
    | zero => intro _; exact ⟨Reachable.refl _, (chr 0 (by omega)).symm⟩
    | succ t ih =>
      intro h
      have ht := (ih (by omega)).2
      have := hT2 (2 * (t + 1)) (by omega) (by omega)
      rw [show 2 * (t + 1) - 2 = 2 * t by omega] at this
      have hb := ht.trans this.symm
      refine ⟨hb, ?_⟩
      rcases Nat.lt_or_ge (2 * (t + 1)) (g - 2) with h' | h'
      · exact hb.trans (chr _ h').symm
      · rw [show 2 * (t + 1) = g - 2 by omega]; exact htop2
  have hsmall : ∀ r : ℕ, r < g →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm (r : ZMod n)) ∧
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm (r : ZMod n)) := by
    intro r hr
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, show t + t = 2 * t by ring]; exact heven t (by omega)
    · rcases Nat.lt_or_ge r (g - 2) with h' | h'
      · rw [ht]; exact hodd t (by omega)
      · rw [show r = g - 1 by omega]; exact ⟨hbot1, htop1⟩
  have hb : ∀ i, H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm i) := by
    intro i
    have hex : ∃ k : ℕ, (i + k • s).val < g := hg.rep i
    have key : ∀ k ≤ Nat.find hex, H.Reachable (bot hm i) (bot hm (i + k • s)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hv : g ≤ (i + k • s).val := by
          have := Nat.find_min hex (show k < Nat.find hex by omega)
          omega
        have h2 := (hthru _ (by omega)).trans (hseam (i + k • s) (val_ne_of hv (by omega) (by omega))
          (val_ne_of hv (by omega) (by omega)))
        rw [add_assoc, ← succ_nsmul] at h2
        exact h1.trans h2
    have hs := (hsmall _ (Nat.find_spec hex)).1
    rw [ZMod.natCast_zmod_val] at hs
    exact hs.trans (key _ le_rfl).symm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨bot hm ((0 : ℕ) : ZMod n), fun v => ?_⟩
  obtain ⟨i, h | h⟩ := hcover v
  · exact (hb i).trans h.symm
  · by_cases hi : g ≤ i.val
    · exact ((hb i).trans (hthru i (by omega))).trans h.symm
    · have := (hsmall i.val (by omega)).2
      rw [ZMod.natCast_zmod_val] at this
      exact this.trans h.symm

lemma portsB2_connected (hn : 3 ≤ n) (hg : IsG s 2)
    (hseam : ∀ i : ZMod n, i ≠ ((0 : ℕ) : ZMod n) → i ≠ ((1 : ℕ) : ZMod n) →
      H.Reachable (top hm i) (bot hm (i + s)))
    (hthru : ∀ i : ZMod n, 3 ≤ i.val → H.Reachable (bot hm i) (top hm i))
    (hT1 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm ((1 : ℕ) : ZMod n)))
    (hT2 : H.Reachable (bot hm ((2 : ℕ) : ZMod n)) (top hm ((0 : ℕ) : ZMod n)))
    (hU : H.Reachable (top hm ((1 : ℕ) : ZMod n)) (top hm ((2 : ℕ) : ZMod n)))
    (hS : H.Reachable (top hm ((0 : ℕ) : ZMod n)) (top hm ((1 : ℕ) : ZMod n)))
    (hcover : ∀ v, ∃ i, H.Reachable v (bot hm i) ∨ H.Reachable v (top hm i)) :
    H.Connected := by
  classical
  have hN := addOrderOf_pos s
  have hval : ∀ k : ℕ, k < n → ((k : ZMod n)).val = k := fun k hk => by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  have h1nm : ((1 : ℕ) : ZMod n) ∉ AddSubgroup.zmultiples s := hg.min 1 (by omega) (by omega)
  obtain ⟨k0, hk0⟩ := zm_nat hg.mem
  obtain ⟨k2, hk2, hk2N⟩ : ∃ k2 : ℕ, k2 • s = ((2 : ℕ) : ZMod n) ∧ k2 < addOrderOf s :=
    ⟨k0 % addOrderOf s, by rw [mod_addOrderOf_nsmul, ← hk0], Nat.mod_lt _ hN⟩
  have h20 : ((2 : ℕ) : ZMod n) ≠ 0 := by
    rw [← Nat.cast_zero]; exact natCast_ne_of_lt (by omega) (by omega) (by omega)
  have hk20 : 0 < k2 := by
    rcases Nat.eq_zero_or_pos k2 with h | h
    · rw [h, zero_smul] at hk2; exact absurd hk2.symm h20
    · exact h
  have big : ∀ k, 0 < k → k < addOrderOf s → k ≠ k2 → 3 ≤ (k • s).val := by
    intro k hk0' hkN hk2'
    apply three_le_val hn
    · intro h
      have := nsmul_inj_lt s hkN hN (by rw [h, zero_smul])
      omega
    · intro h
      apply h1nm
      rw [Nat.cast_one, ← h]
      exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples s) _
    · intro h
      rw [show (2 : ZMod n) = ((2 : ℕ) : ZMod n) by norm_num, ← hk2] at h
      exact hk2' (nsmul_inj_lt s hkN hk2N h)
  have hne01 : ∀ i : ZMod n, 3 ≤ i.val → i ≠ ((0 : ℕ) : ZMod n) ∧ i ≠ ((1 : ℕ) : ZMod n) :=
    fun i hi => ⟨val_ne_of hi (by omega) (by omega), val_ne_of hi (by omega) (by omega)⟩
  have ch20 : H.Reachable (top hm ((2 : ℕ) : ZMod n)) (bot hm ((0 : ℕ) : ZMod n)) := by
    have := chain_part hm s H ((2 : ℕ) : ZMod n) (addOrderOf s - k2) (by omega) (fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | hkp
      · rw [zero_smul, add_zero]
        exact hseam _ (natCast_ne_of_lt (by omega) (by omega) (by omega))
          (natCast_ne_of_lt (by omega) (by omega) (by omega))
      · rw [← hk2, ← add_nsmul]
        have hv := big (k2 + k) (by omega) (by omega) (by omega)
        exact hseam _ (hne01 _ hv).1 (hne01 _ hv).2)
      (fun k hk1 hk2' => by
        rw [← hk2, ← add_nsmul]
        exact hthru _ (big _ (by omega) (by omega) (by omega)))
    rw [← hk2, ← add_nsmul, show k2 + (addOrderOf s - k2) = addOrderOf s by omega,
      addOrderOf_nsmul_eq_zero, hk2, ← Nat.cast_zero] at this
    exact this
  have b1 := hT1
  have t2 : H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm ((2 : ℕ) : ZMod n)) := ch20.symm
  have t1 := t2.trans hU.symm
  have t0 := t1.trans hS.symm
  have b2 := t0.trans hT2.symm
  have hsmall : ∀ r : ZMod n, r.val < 3 →
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm r) ∧
      H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (top hm r) := by
    intro r hr
    have hr' : r = ((r.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val r).symm
    rcases (show r.val = 0 ∨ r.val = 1 ∨ r.val = 2 by omega) with h | h | h
    · rw [hr', h]; exact ⟨Reachable.refl _, t0⟩
    · rw [hr', h]; exact ⟨b1, t1⟩
    · rw [hr', h]; exact ⟨b2, t2⟩
  have hb : ∀ i, H.Reachable (bot hm ((0 : ℕ) : ZMod n)) (bot hm i) := by
    intro i
    have hex : ∃ k : ℕ, (i + k • s).val < 3 := by
      obtain ⟨k, hk⟩ := hg.rep i; exact ⟨k, by omega⟩
    have key : ∀ k ≤ Nat.find hex, H.Reachable (bot hm i) (bot hm (i + k • s)) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have h1 := ih (by omega)
        have hv : 3 ≤ (i + k • s).val := by
          have := Nat.find_min hex (show k < Nat.find hex by omega)
          omega
        have h2 := (hthru _ hv).trans (hseam (i + k • s) (hne01 _ hv).1 (hne01 _ hv).2)
        rw [add_assoc, ← succ_nsmul] at h2
        exact h1.trans h2
    exact (hsmall _ (Nat.find_spec hex)).1.trans (key _ le_rfl).symm
  rw [connected_iff_exists_forall_reachable]
  refine ⟨bot hm ((0 : ℕ) : ZMod n), fun v => ?_⟩
  obtain ⟨i, h | h⟩ := hcover v
  · exact (hb i).trans h.symm
  · by_cases hi : 3 ≤ i.val
    · exact ((hb i).trans (hthru i hi)).trans h.symm
    · exact (hsmall i (by omega)).2.trans h.symm

end chainsB

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma cBv_eq (K j v : ℕ) (h : (j < 2 * K ∧ v = j % 2) ∨ (2 * K ≤ j ∧ v = j - 2 * K)) :
    cBv K j = v := by
  unfold cBv; split_ifs <;> omega

lemma cBv_succ_ne (K j : ℕ) : cBv K j ≠ cBv K (j + 1) := by
  unfold cBv; split_ifs <;> omega

lemma cBv_le (K j : ℕ) : cBv K j ≤ 1 ∨ cBv K j ≤ j - 2 * K := by
  unfold cBv; split_ifs <;> omega

section ruleB
variable {n m K g : ℕ} [NeZero n] (hm : 0 < m) (s : ZMod n)

lemma cB_valid (hn : 3 ≤ n) (hmK : m = 2 * K + g - 1) (hg2 : 2 ≤ g) (hK : 1 ≤ K) (hgn : g ≤ n)
    (hgs : ((g - 2 : ℕ) : ZMod n) + s ≠ 0) : ValidSq hm s (cB n m K) := by
  rintro ⟨x, ⟨j, hj⟩⟩ hq hq'
  have hq1 : some ((cBv K j : ℕ) : ZMod n) = some x := hq
  have hlt : ∀ j', j' < m → cBv K j' < n := fun j' hj' => by
    rcases cBv_le K j' with h | h <;> omega
  by_cases h1 : j + 1 < m
  · rw [bstep_of_lt hm s x j h1] at hq'
    have hq2 : some ((cBv K (j + 1) : ℕ) : ZMod n) = some x := hq'
    have := natCast_inj_lt (hlt j hj) (hlt (j + 1) h1)
      ((Option.some.inj hq1).trans (Option.some.inj hq2).symm)
    exact cBv_succ_ne K j this
  · obtain rfl : j = m - 1 := by omega
    rw [bstep_top] at hq'
    have hq2 : some ((cBv K 0 : ℕ) : ZMod n) = some (x + s) := hq'
    rw [cBv_eq K 0 0 (Or.inl ⟨by omega, by omega⟩), Nat.cast_zero] at hq2
    rw [cBv_eq K (m - 1) (g - 2) (Or.inr ⟨by omega, by omega⟩)] at hq1
    apply hgs
    rw [Option.some.inj hq1]
    exact (Option.some.inj hq2).symm

theorem ruleB_hd2 [DecidableRel (tor n m hm s).Adj] (h4 : ∀ v, (tor n m hm s).degree v = 4)
    (hn : 3 ≤ n) (hgs : IsG s g) (hmodd : m % 2 = 1) (hge : g % 2 = 0) (hgm : g < m) :
    HD2 (tor n m hm s) := by
  classical
  have hgn := hgs.le
  have hg2 : 2 ≤ g := by have := hgs.pos; omega
  obtain ⟨K, hmK⟩ : ∃ K, m = 2 * K + g - 1 := ⟨(m + 1 - g) / 2, by omega⟩
  have hK : 1 ≤ K := by omega
  have hseamv : ((g - 2 : ℕ) : ZMod n) + s ≠ 0 := by
    intro h
    have hs : s = -((g - 2 : ℕ) : ZMod n) := by linear_combination h
    rcases (show g = 2 ∨ 4 ≤ g by omega) with h2 | h4'
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 hgs.mem
      have h20 : ((g : ℕ) : ZMod n) = 0 := by
        rw [← hk, hs, h2]; simp
      exact natCast_ne_of_lt (n := n) (a := g) (b := 0) (by omega) (by omega) (by omega)
        (by rw [Nat.cast_zero]; exact h20)
    · apply hgs.min (g - 2) (by omega) (by omega)
      rw [show ((g - 2 : ℕ) : ZMod n) = -s by rw [hs, neg_neg]]
      exact neg_mem (AddSubgroup.mem_zmultiples s)
  have hval := cB_valid hm s hn hmK hg2 hK hgn hseamv
  have hF1 := band_connected_cyc hm s (cB n m K) hmodd h4 hval
    (fun j => ((cBv K j.val : ℕ) : ZMod n)) (fun _ => rfl)
  have hdeg := band_degree_two hm s (cB n m K) (by omega) h4 hval
  refine band_hd2 hm s (cB n m K) h4 hdeg hF1 ?_
  have hcv : ∀ (j : ℕ) (hj : j < m) (v : ℕ),
      ((j < 2 * K ∧ v = j % 2) ∨ (2 * K ≤ j ∧ v = j - 2 * K)) →
      cB n m K ⟨j, hj⟩ = some ((v : ℕ) : ZMod n) := fun j hj v h => by
    show some ((cBv K j : ℕ) : ZMod n) = _
    rw [cBv_eq K j v h]
  have hfull : ∀ (j : ℕ) (hj : j + 1 < m), ∃ x, cB n m K ⟨j, by omega⟩ = some x :=
    fun j hj => ⟨_, rfl⟩
  have cm1 : cB n m K ⟨m - 1, by omega⟩ = some ((g - 2 : ℕ) : ZMod n) :=
    hcv (m - 1) (by omega) (g - 2) (Or.inr ⟨by omega, by omega⟩)
  have hseamR : ∀ i : ZMod n, i ≠ ((g - 2 : ℕ) : ZMod n) → i ≠ ((g - 1 : ℕ) : ZMod n) →
      (tor n m hm s \ band hm s (cB n m K)).Reachable (top hm i) (bot hm (i + s)) := by
    intro i h1 h2
    have hadj : (tor n m hm s \ band hm s (cB n m K)).Adj (i, ⟨m - 1, by omega⟩)
        (bstep hm s (i, ⟨m - 1, by omega⟩)) := by
      rw [f2_adj_bstep hm s _ h4]
      refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩
      · have h' : some ((g - 2 : ℕ) : ZMod n) = some i := by rw [← cm1]; exact h
        exact (Option.some.inj h').symm
      · have h' : some ((g - 2 : ℕ) : ZMod n) = some (i - 1) := by rw [← cm1]; exact h
        have := Option.some.inj h'
        rw [show g - 1 = g - 2 + 1 by omega, Nat.cast_succ, this, sub_add_cancel]
    rw [bstep_top] at hadj
    exact hadj.reachable
  have hT1 := (cG_Hb hm s h4 0 hm 0 1 rfl (hcv 0 hm 0 (Or.inl ⟨by omega, by omega⟩))).reachable
  have hS := (cG_Hb hm s h4 (m - 1) (by omega) (g - 2) (g - 1) (by omega) cm1).reachable
  have e : (⟨m - 2 + 1, by omega⟩ : Fin m) = ⟨m - 1, by omega⟩ := fin_mk_eq _ _ (by omega)
  rcases (show g = 2 ∨ 4 ≤ g by omega) with hg | hg4
  · subst hg
    have hmK1 : m = 2 * (K - 1) + 3 := by omega
    have hc : ∀ (j : ℕ) (hj : j + 1 < m),
        cB n m K ⟨j, by omega⟩ = cC n m (K - 1) ⟨j, by omega⟩ :=
      fun j hj => cB_cC2 (by omega) j hj
    have hthru := cG_thru hm s hc h4 hn hmK1 (by norm_num)
    have hT2 := cG_T2 hm s hc h4 hn hmK1 (by norm_num) hn 2 le_rfl (by norm_num)
    have hU := cG_Ht hm s h4 (m - 2) (by omega) 1 2 rfl
      (hcv (m - 2) (by omega) 1 (Or.inl ⟨by omega, by omega⟩))
    rw [e] at hU
    exact portsB2_connected hm s _ hn hgs hseamR hthru hT1 hT2 hU.reachable hS
      (f2_cover hm s _ hn h4 hfull (cG_pm hc hn hmK1 (by norm_num)))
  · have hmK' : m = 2 * K + (g - 1) := by omega
    have hc : ∀ (j : ℕ) (hj : j + 1 < m), cB n m K ⟨j, by omega⟩ = cC n m K ⟨j, by omega⟩ :=
      fun j hj => cB_cC j hj
    have hthru := cG_thru hm s hc h4 hn hmK' (by omega)
    have hT2 := cG_T2 hm s hc h4 hn hmK' (by omega) (by omega)
    have hU := cG_Ht hm s h4 (m - 2) (by omega) (g - 3) (g - 2) (by omega)
      (hcv (m - 2) (by omega) (g - 3) (Or.inr ⟨by omega, by omega⟩))
    rw [e] at hU
    exact portsB4_connected hm s _ hgs hg4 hge hseamR hthru hT1 hT2 hU.reachable hS
      (f2_cover hm s _ hn h4 hfull (cG_pm hc hn hmK' (by omega)))

end ruleB

theorem restTor : RestTor := by
  intro n m _ hm s _ h4 hn g hgs ⟨hmodd, hge, hgm⟩
  exact ruleB_hd2 hm s h4 hn hgs hmodd hge hgm

end AlspachW15

namespace AlspachW15

theorem caseA_holds : ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b : A),
    a + a ≠ 0 → b + b ≠ 0 → b ≠ a → b ≠ -a →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A)).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A)) :=
  fun _ _ _ _ a b ha hb hba hbna hc => caseA_main restTor a b ha hb hba hbna hc

end AlspachW15

namespace AlspachW15

section
variable {A : Type} [AddCommGroup A] [Finite A]

lemma zm_nat_lt {a x : A} (hx : x ∈ AddSubgroup.zmultiples a) :
    ∃ k : ℕ, k < addOrderOf a ∧ x = k • a := by
  obtain ⟨k, hk⟩ := (AddSubmonoid.mem_multiples_iff _ _).1 (mem_multiples_iff_mem_zmultiples.2 hx)
  exact ⟨k % addOrderOf a, Nat.mod_lt _ (addOrderOf_pos a), by rw [mod_addOrderOf_nsmul, hk]⟩

lemma invol_in_cyclic {a x : A} (hx : x ∈ AddSubgroup.zmultiples a) (h2 : x + x = 0)
    (h0 : x ≠ 0) : addOrderOf a % 2 = 0 ∧ x = (addOrderOf a / 2) • a := by
  obtain ⟨k, hkN, rfl⟩ := zm_nat_lt hx
  have hN := addOrderOf_pos a
  have hk0 : k ≠ 0 := by rintro rfl; exact h0 (zero_nsmul _)
  have hdvd : addOrderOf a ∣ 2 * k := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, two_mul, add_nsmul]; exact h2
  obtain ⟨q, hq⟩ := hdvd
  rcases q with _ | _ | q
  · omega
  · refine ⟨by omega, ?_⟩
    congr 1; omega
  · have : addOrderOf a * 2 ≤ addOrderOf a * (q + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
    omega

variable [DecidableEq A]

lemma caseB_split (a b c : A) (hb : b + b = 0) (hc : c + c = 0) (hbc : b ≠ c) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) :
    (b ∉ AddSubgroup.zmultiples a ∧ c ∉ AddSubgroup.zmultiples a ∧
        b + c ∉ AddSubgroup.zmultiples a) ∨
      (b ∉ AddSubgroup.zmultiples a ∧ addOrderOf a % 2 = 0 ∧ c = b + (addOrderOf a / 2) • a) ∨
      (addOrderOf a % 2 = 0 ∧ b = (addOrderOf a / 2) • a) ∨
      (addOrderOf a % 2 = 0 ∧ c = (addOrderOf a / 2) • a) := by
  by_cases hbH : b ∈ AddSubgroup.zmultiples a
  · exact Or.inr (Or.inr (Or.inl (invol_in_cyclic hbH hb hb0)))
  by_cases hcH : c ∈ AddSubgroup.zmultiples a
  · exact Or.inr (Or.inr (Or.inr (invol_in_cyclic hcH hc hc0)))
  by_cases hbcH : b + c ∈ AddSubgroup.zmultiples a
  · have h2 : (b + c) + (b + c) = 0 := by rw [add_add_add_comm, hb, hc, add_zero]
    have h0 : b + c ≠ 0 := by
      intro h
      apply hbc
      have e1 : b = b + (c + c) := by rw [hc, add_zero]
      rw [e1, ← add_assoc, h, zero_add]
    obtain ⟨hev, h⟩ := invol_in_cyclic hbcH h2 h0
    refine Or.inr (Or.inl ⟨hbH, hev, ?_⟩)
    have e : c = (b + c) + b := by rw [add_comm b c, add_assoc, hb, add_zero]
    rw [e, h, add_comm]
  · exact Or.inl ⟨hbH, hcH, hbcH⟩

end

end AlspachW15

namespace AlspachW15
open SimpleGraph

section W
variable {A : Type} [AddCommGroup A] (b c : A)

def wv (i : ℕ) : A :=
  if i % 4 = 0 then 0 else if i % 4 = 1 then b else if i % 4 = 2 then b + c else c

variable {b c}

lemma wv_0 {i : ℕ} (h : i % 4 = 0) : wv b c i = 0 := by
  unfold wv; rw [if_pos h]

lemma wv_1 {i : ℕ} (h : i % 4 = 1) : wv b c i = b := by
  unfold wv; rw [if_neg (show ¬ i % 4 = 0 by omega), if_pos h]

lemma wv_2 {i : ℕ} (h : i % 4 = 2) : wv b c i = b + c := by
  unfold wv
  rw [if_neg (show ¬ i % 4 = 0 by omega), if_neg (show ¬ i % 4 = 1 by omega), if_pos h]

lemma wv_3 {i : ℕ} (h : i % 4 = 3) : wv b c i = c := by
  unfold wv
  rw [if_neg (show ¬ i % 4 = 0 by omega), if_neg (show ¬ i % 4 = 1 by omega),
    if_neg (show ¬ i % 4 = 2 by omega)]

lemma wv_mod (i : ℕ) : wv b c (i % 4) = wv b c i := by
  unfold wv; rw [Nat.mod_mod]

lemma wv_succ (hb : b + b = 0) (hc : c + c = 0) (i : ℕ) :
    wv b c (i + 1) = wv b c i + (if i % 2 = 0 then b else c) := by
  rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h
  · rw [wv_1 (show (i + 1) % 4 = 1 by omega), wv_0 h, if_pos (show i % 2 = 0 by omega), zero_add]
  · rw [wv_2 (show (i + 1) % 4 = 2 by omega), wv_1 h, if_neg (show ¬ i % 2 = 0 by omega)]
  · rw [wv_3 (show (i + 1) % 4 = 3 by omega), wv_2 h, if_pos (show i % 2 = 0 by omega),
      add_comm b c, add_assoc, hb, add_zero]
  · rw [wv_0 (show (i + 1) % 4 = 0 by omega), wv_3 h, if_neg (show ¬ i % 2 = 0 by omega), hc]

lemma wv_add2 (hb : b + b = 0) (hc : c + c = 0) (i : ℕ) :
    wv b c (i + 2) = wv b c i + (b + c) := by
  rw [show i + 2 = i + 1 + 1 by omega, wv_succ hb hc, wv_succ hb hc, add_assoc]
  congr 1
  by_cases h : i % 2 = 0
  · rw [if_pos h, if_neg (show ¬ (i + 1) % 2 = 0 by omega)]
  · rw [if_neg h, if_pos (show (i + 1) % 2 = 0 by omega), add_comm]

lemma wv_shift (hb : b + b = 0) (hc : c + c = 0) (i t : ℕ) (ht : t = 0 ∨ t = 2) :
    wv b c (i + t) = wv b c i + wv b c t := by
  rcases ht with rfl | rfl
  · rw [add_zero, wv_0 (show 0 % 4 = 0 by norm_num), add_zero]
  · rw [wv_add2 hb hc, wv_2 (show 2 % 4 = 2 by norm_num)]

lemma wv_sub_mem (hb : b + b = 0) (hc : c + c = 0) (i i' : ℕ) :
    ∃ u, wv b c i - wv b c i' = wv b c u := by
  have hnb : -b = b := neg_eq_of_add_eq_zero_right hb
  have hnc : -c = c := neg_eq_of_add_eq_zero_right hc
  have hbb : ∀ x : A, b + (b + x) = x := fun x => by rw [← add_assoc, hb, zero_add]
  have hcc : ∀ x : A, c + (c + x) = x := fun x => by rw [← add_assoc, hc, zero_add]
  have e0 : wv b c 0 = 0 := wv_0 (by norm_num)
  have e1 : wv b c 1 = b := wv_1 (by norm_num)
  have e2 : wv b c 2 = b + c := wv_2 (by norm_num)
  have e3 : wv b c 3 = c := wv_3 (by norm_num)
  rw [← wv_mod i, ← wv_mod i']
  rcases (show i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 by omega) with h | h | h | h <;>
  rcases (show i' % 4 = 0 ∨ i' % 4 = 1 ∨ i' % 4 = 2 ∨ i' % 4 = 3 by omega) with h' | h' | h' | h' <;>
  rw [h, h'] <;>
  first
    | (refine ⟨0, ?_⟩; simp only [e0, e1, e2, e3, sub_eq_add_neg, neg_add, hnb, hnc, neg_zero,
        add_zero, zero_add, add_assoc, add_comm, add_left_comm, hb, hc, hbb, hcc]; done)
    | (refine ⟨1, ?_⟩; simp only [e0, e1, e2, e3, sub_eq_add_neg, neg_add, hnb, hnc, neg_zero,
        add_zero, zero_add, add_assoc, add_comm, add_left_comm, hb, hc, hbb, hcc]; done)
    | (refine ⟨2, ?_⟩; simp only [e0, e1, e2, e3, sub_eq_add_neg, neg_add, hnb, hnc, neg_zero,
        add_zero, zero_add, add_assoc, add_comm, add_left_comm, hb, hc, hbb, hcc]; done)
    | (refine ⟨3, ?_⟩; simp only [e0, e1, e2, e3, sub_eq_add_neg, neg_add, hnb, hnc, neg_zero,
        add_zero, zero_add, add_assoc, add_comm, add_left_comm, hb, hc, hbb, hcc]; done)

lemma wv_inj (hc : c + c = 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c) {i i' : ℕ}
    (hi : i < 4) (hi' : i' < 4) (h : wv b c i = wv b c i') : i = i' := by
  have hbc0 : b + c ≠ 0 := by
    intro h0; apply hbc
    have e1 : b = b + (c + c) := by rw [hc, add_zero]
    rw [e1, ← add_assoc, h0, zero_add]
  have hbcb : b + c ≠ b := fun h0 => hc0 (by
    have := congrArg (fun x => x - b) h0; simpa using this)
  have hbcc : b + c ≠ c := fun h0 => hb0 (by
    have := congrArg (fun x => x - c) h0; simpa using this)
  have hb0' : (0 : A) ≠ b := fun h => hb0 h.symm
  have hc0' : (0 : A) ≠ c := fun h => hc0 h.symm
  have hbc' : c ≠ b := fun h => hbc h.symm
  have hbc0' : (0 : A) ≠ b + c := fun h => hbc0 h.symm
  have hbcb' : b ≠ b + c := fun h => hbcb h.symm
  have hbcc' : c ≠ b + c := fun h => hbcc h.symm
  interval_cases i <;> interval_cases i' <;>
    simp only [wv_0 (show 0 % 4 = 0 by norm_num), wv_1 (show 1 % 4 = 1 by norm_num),
      wv_2 (show 2 % 4 = 2 by norm_num), wv_3 (show 3 % 4 = 3 by norm_num)] at h <;>
    first
      | rfl
      | contradiction

end W

section phiW
variable {A : Type} [AddCommGroup A] (a b c : A) {m : ℕ}

def phiW (p : ZMod 4 × Fin m) : A := p.2.val • a + wv b c p.1.val

variable {a b c}

lemma val_add_one4 (i : ZMod 4) : (i + 1).val = (i.val + 1) % 4 := by
  rw [ZMod.val_add, show (1 : ZMod 4).val = 1 from rfl]

lemma phiW_astep (hb : b + b = 0) (hc : c + c = 0) (p : ZMod 4 × Fin m) :
    phiW a b c (astep p) = phiW a b c p + (if p.1.val % 2 = 0 then b else c) := by
  obtain ⟨i, j⟩ := p
  simp only [phiW, astep]
  rw [val_add_one4, wv_mod, wv_succ hb hc, add_assoc]

lemma phiW_bstep (hb : b + b = 0) (hc : c + c = 0) (hm : 0 < m) (s : ZMod 4)
    (hs2 : s.val = 0 ∨ s.val = 2) (hms : m • a = wv b c s.val) (p : ZMod 4 × Fin m) :
    phiW a b c (bstep hm s p) = phiW a b c p + a := by
  obtain ⟨i, j, hj⟩ := p
  by_cases h1 : j + 1 < m
  · rw [bstep_of_lt hm s i j h1]
    simp only [phiW]
    rw [succ_nsmul, add_right_comm]
  · obtain rfl : j = m - 1 := by omega
    rw [bstep_top]
    simp only [phiW]
    rw [ZMod.val_add, wv_mod, wv_shift hb hc _ _ hs2, ← hms, zero_nsmul, zero_add,
      add_right_comm, ← succ_nsmul, show m - 1 + 1 = m by omega, add_comm]

lemma phiW_injective (hb : b + b = 0) (hc : c + c = 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c)
    (hmin : ∀ k : ℕ, 0 < k → k < m → ∀ u : ℕ, k • a ≠ wv b c u) :
    Function.Injective (phiW a b c (m := m)) := by
  have key : ∀ (i i' : ZMod 4) (j j' : Fin m), j.val ≤ j'.val →
      phiW a b c (i, j) = phiW a b c (i', j') → (i, j) = (i', j') := by
    intro i i' j j' hle h
    simp only [phiW] at h
    have hjj : j.val = j'.val := by
      by_contra hne
      obtain ⟨u, hu⟩ := wv_sub_mem hb hc i.val i'.val
      apply hmin (j'.val - j.val) (by omega) (by omega) u
      rw [← hu, eq_sub_iff_add_eq]
      apply add_left_cancel (a := j.val • a)
      have e : j'.val • a = (j'.val - j.val) • a + j.val • a := by
        rw [← add_nsmul, Nat.sub_add_cancel hle]
      rw [h, e]
      generalize (j'.val - j.val) • a = x
      generalize j.val • a = y
      abel
    rw [hjj] at h
    have hw := add_left_cancel h
    have hii := wv_inj hc hb0 hc0 hbc (ZMod.val_lt i) (ZMod.val_lt i') hw
    rw [Prod.mk.injEq]
    exact ⟨ZMod.val_injective 4 hii, Fin.ext hjj⟩
  intro p q h
  rcases le_total p.2.val q.2.val with hle | hle
  · exact key p.1 q.1 p.2 q.2 hle h
  · exact (key q.1 p.1 q.2 p.2 hle h.symm).symm

lemma phiW_surjective (hb : b + b = 0) (hc : c + c = 0) (hm : 0 < m) (s : ZMod 4)
    (hs2 : s.val = 0 ∨ s.val = 2) (hms : m • a = wv b c s.val)
    (hgen : ∀ x : A, ∃ k t : ℕ, x = k • a + wv b c t) :
    Function.Surjective (phiW a b c (m := m)) := by
  have hq : ∀ (q t : ℕ), q • (m • a) + wv b c t = wv b c (t + q * s.val) := by
    intro q
    induction q with
    | zero => intro t; rw [zero_nsmul, zero_add, zero_mul, add_zero]
    | succ q ih =>
      intro t
      rw [succ_nsmul, add_right_comm, ih, hms, ← wv_shift hb hc _ _ hs2]
      congr 1; ring
  intro x
  obtain ⟨k, t, rfl⟩ := hgen x
  refine ⟨(((t + (k / m) * s.val : ℕ) : ZMod 4), ⟨k % m, Nat.mod_lt _ hm⟩), ?_⟩
  simp only [phiW]
  rw [ZMod.val_natCast, wv_mod, ← hq]
  conv_rhs => rw [← Nat.mod_add_div k m]
  rw [add_nsmul, mul_comm, mul_nsmul', add_assoc]

lemma phiW_step_iff [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (hm : 0 < m) (s : ZMod 4)
    (hs2 : s.val = 0 ∨ s.val = 2) (hms : m • a = wv b c s.val)
    (hinj : Function.Injective (phiW a b c (m := m))) (p q : ZMod 4 × Fin m) :
    phiW a b c q - phiW a b c p ∈ ({a, -a, b, c} : Finset A) ↔
      (q = astep p ∨ p = astep q ∨ q = bstep hm s p ∨ p = bstep hm s q) := by
  have hnb : -b = b := neg_eq_of_add_eq_zero_right hb
  have hnc : -c = c := neg_eq_of_add_eq_zero_right hc
  have ha : ∀ x y, phiW a b c y - phiW a b c x = a ↔ y = bstep hm s x := by
    intro x y
    rw [sub_eq_iff_eq_add', ← phiW_bstep hb hc hm s hs2 hms x]
    exact hinj.eq_iff
  have hneg : ∀ (e : A) (x y : ZMod 4 × Fin m),
      phiW a b c y - phiW a b c x = -e ↔ phiW a b c x - phiW a b c y = e := by
    intro e x y; rw [← neg_sub, neg_inj]
  have hd : ∀ x : ZMod 4 × Fin m,
      phiW a b c (astep x) = phiW a b c x + (if x.1.val % 2 = 0 then b else c) :=
    fun x => phiW_astep hb hc x
  have hpar : ∀ x : ZMod 4 × Fin m, (astep x).1.val % 2 ≠ x.1.val % 2 := by
    intro x; simp only [astep]; rw [val_add_one4]; have := ZMod.val_lt x.1; omega
  have hbc_iff : ∀ x y : ZMod 4 × Fin m,
      (phiW a b c y - phiW a b c x = b ∨ phiW a b c y - phiW a b c x = c) ↔
        (y = astep x ∨ x = astep y) := by
    intro x y
    have hzx : astep ((x.1 - 1, x.2) : ZMod 4 × Fin m) = x := by simp [astep]
    have hdz := hd ((x.1 - 1, x.2) : ZMod 4 × Fin m)
    have hpz := hpar ((x.1 - 1, x.2) : ZMod 4 × Fin m)
    rw [hzx] at hdz hpz
    have hdx := hd x
    have hback : ∀ e : A, phiW a b c x = phiW a b c ((x.1 - 1, x.2) : ZMod 4 × Fin m) + e →
        e + e = 0 → (phiW a b c y - phiW a b c x = e ↔ x = astep y) := by
      intro e he hee
      have hne : -e = e := neg_eq_of_add_eq_zero_right hee
      rw [sub_eq_iff_eq_add', he, add_assoc, hee, add_zero, hinj.eq_iff]
      constructor
      · rintro rfl; exact hzx.symm
      · intro h; rw [h]; simp [astep]
    have hfwd : ∀ e : A, phiW a b c (astep x) = phiW a b c x + e →
        (phiW a b c y - phiW a b c x = e ↔ y = astep x) := by
      intro e he
      rw [sub_eq_iff_eq_add', ← he]
      exact hinj.eq_iff
    by_cases hx : x.1.val % 2 = 0
    · rw [if_pos hx] at hdx
      rw [if_neg (by omega)] at hdz
      rw [hfwd b hdx, hback c hdz hc]
    · rw [if_neg hx] at hdx
      rw [if_pos (by omega)] at hdz
      rw [hfwd c hdx, hback b hdz hb, or_comm]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [ha, hneg, ha, ← or_assoc, hbc_iff]
  tauto

noncomputable def torWIso [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) (hbc : b ≠ c) (hm : 0 < m) (s : ZMod 4) (hs2 : s.val = 0 ∨ s.val = 2)
    (hms : m • a = wv b c s.val) (hmin : ∀ k : ℕ, 0 < k → k < m → ∀ u : ℕ, k • a ≠ wv b c u)
    (hgen : ∀ x : A, ∃ k t : ℕ, x = k • a + wv b c t) :
    tor 4 m hm s ≃g
      OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A) where
  toEquiv := Equiv.ofBijective (phiW a b c)
    (show Function.Bijective (phiW a b c (m := m)) from
      ⟨phiW_injective hb hc hb0 hc0 hbc hmin, phiW_surjective hb hc hm s hs2 hms hgen⟩)
  map_rel_iff' := by
    intro p q
    have hinj := phiW_injective (a := a) (m := m) hb hc hb0 hc0 hbc hmin
    simp only [Equiv.ofBijective_apply, OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley,
      tor, SimpleGraph.fromRel_adj]
    rw [phiW_step_iff hb hc hm s hs2 hms hinj p q, phiW_step_iff hb hc hm s hs2 hms hinj q p,
      hinj.ne_iff]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩

lemma genW_of_connected [Finite A] [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, c} : Finset A)).Connected) :
    ∀ x : A, ∃ k t : ℕ, x = k • a + wv b c t := by
  have hna : -a = (addOrderOf a - 1) • a := by
    have hpos : 0 < addOrderOf a := addOrderOf_pos a
    have h1 : (addOrderOf a - 1) • a + a = 0 := by
      rw [← succ_nsmul, Nat.sub_add_cancel hpos, addOrderOf_nsmul_eq_zero]
    exact (eq_neg_of_add_eq_zero_left h1).symm
  have hnb : -b = b := neg_eq_of_add_eq_zero_right hb
  have hnc : -c = c := neg_eq_of_add_eq_zero_right hc
  have hwb : ∀ t, ∃ u, wv b c t + b = wv b c u := by
    intro t
    obtain ⟨u, hu⟩ := wv_sub_mem hb hc t 1
    refine ⟨u, ?_⟩
    rw [← hu, wv_1 (show 1 % 4 = 1 by norm_num), sub_eq_add_neg, hnb]
  have hwc : ∀ t, ∃ u, wv b c t + c = wv b c u := by
    intro t
    obtain ⟨u, hu⟩ := wv_sub_mem hb hc t 3
    refine ⟨u, ?_⟩
    rw [← hu, wv_3 (show 3 % 4 = 3 by norm_num), sub_eq_add_neg, hnc]
  let P : A → Prop := fun x => ∃ k t : ℕ, x = k • a + wv b c t
  have hstep : ∀ x y, P x → y - x ∈ ({a, -a, b, c} : Finset A) → P y := by
    rintro x y ⟨k, t, rfl⟩ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hy : y = (k • a + wv b c t) + (y - (k • a + wv b c t)) := by abel
    rcases h with h | h | h | h <;> rw [h] at hy
    · exact ⟨k + 1, t, by rw [hy, add_smul, one_smul]; abel⟩
    · exact ⟨k + (addOrderOf a - 1), t, by rw [hy, hna, add_smul]; abel⟩
    · obtain ⟨u, hu⟩ := hwb t
      exact ⟨k, u, by rw [hy, ← hu, add_assoc]⟩
    · obtain ⟨u, hu⟩ := hwc t
      exact ⟨k, u, by rw [hy, ← hu, add_assoc]⟩
  have hstep' : ∀ x y, P x → y - x ∈ ({a, -a, b, c} : Finset A) ∨
      x - y ∈ ({a, -a, b, c} : Finset A) → P y := by
    intro x y hx h
    rcases h with h | h
    · exact hstep x y hx h
    · apply hstep x y hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      have e : y - x = -(x - y) := by abel
      rcases h with h | h | h | h <;> rw [e, h]
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (neg_neg a)
      · exact Or.inr (Or.inr (Or.inl hnb))
      · exact Or.inr (Or.inr (Or.inr hnc))
  intro x
  obtain ⟨w⟩ := hcon.preconnected 0 x
  have : ∀ (u v : A) (w : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, c} : Finset A)).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj] at h
      exact hstep' _ _ hu h.2
  exact this 0 x w ⟨0, 0, by rw [zero_smul, zero_add, wv_0 (show 0 % 4 = 0 by norm_num)]⟩

end phiW

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma isG_two4 : IsG (2 : ZMod 4) 2 where
  pos := by norm_num
  mem := by
    rw [show ((2 : ℕ) : ZMod 4) = 2 by decide]; exact AddSubgroup.mem_zmultiples _
  min := by
    intro k hk hk2 hmem
    obtain rfl : k = 1 := by omega
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    rw [zsmul_eq_mul] at hz
    have key : ∀ y : ZMod 4, y * 2 ≠ ((1 : ℕ) : ZMod 4) := by decide
    exact key _ hz

lemma isG_four0 : IsG (0 : ZMod 4) 4 where
  pos := by norm_num
  mem := by
    rw [show ((4 : ℕ) : ZMod 4) = 0 by decide]; exact zero_mem _
  min := by
    intro k hk hk4 hmem
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    rw [zsmul_zero] at hz
    have key : ∀ k < 4, 0 < k → ((k : ℕ) : ZMod 4) ≠ 0 := by decide
    exact key k hk4 hk hz.symm

theorem torW_hd2 (m : ℕ) (hm : 0 < m) (s : ZMod 4) [DecidableRel (tor 4 m hm s).Adj]
    (h4 : ∀ v, (tor 4 m hm s).degree v = 4)
    (hcase : (s = 2 ∧ 2 ≤ m) ∨ (s = 0 ∧ 4 ≤ m)) : HD2 (tor 4 m hm s) := by
  rcases hcase with ⟨rfl, h2⟩ | ⟨rfl, h4m⟩
  · rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact tor_hd2 hm 2 h4 (by norm_num) isG_two4 (Or.inl ⟨by omega, le_rfl, h2⟩)
    · exact restTor 4 m hm 2 h4 (by norm_num) 2 isG_two4 ⟨by omega, by norm_num, by omega⟩
  · rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact tor_hd2 hm 0 h4 (by norm_num) isG_four0 (Or.inl ⟨by omega, by norm_num, h4m⟩)
    · exact restTor 4 m hm 0 h4 (by norm_num) 4 isG_four0 ⟨by omega, by norm_num, by omega⟩

theorem caseB_viaW {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A] {a b c : A}
    (hb : b + b = 0) (hc : c + c = 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, c} : Finset A)).Connected)
    (h0 : (0 : A) ∉ ({a, -a, b, c} : Finset A))
    (hsym : ∀ x ∈ ({a, -a, b, c} : Finset A), -x ∈ ({a, -a, b, c} : Finset A))
    (hcard : ({a, -a, b, c} : Finset A).card = 4)
    (m : ℕ) (hm : 0 < m) (s : ZMod 4) (hs2 : s.val = 0 ∨ s.val = 2)
    (hms : m • a = wv b c s.val) (hmin : ∀ k : ℕ, 0 < k → k < m → ∀ u : ℕ, k • a ≠ wv b c u)
    (hcase : (s = 2 ∧ 2 ≤ m) ∨ (s = 0 ∧ 4 ≤ m)) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)) := by
  classical
  let φ := torWIso hb hc hb0 hc0 hbc hm s hs2 hms hmin (genW_of_connected hb hc hcon)
  have h4 : ∀ v, (tor 4 m hm s).degree v = 4 := by
    intro p
    have h := φ.degree_eq p
    rw [OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_degree_eq h0 hsym, hcard] at h
    rw [← h]
  exact HD2.of_iso φ (torW_hd2 m hm s h4 hcase)

end AlspachW15

namespace AlspachW15
open SimpleGraph

section
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

lemma setB_facts (a b c : A) (ha : a + a ≠ 0) (hb : b + b = 0) (hc : c + c = 0) (hbc : b ≠ c)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) :
    (0 : A) ∉ ({a, -a, b, c} : Finset A) ∧
    (∀ x ∈ ({a, -a, b, c} : Finset A), -x ∈ ({a, -a, b, c} : Finset A)) ∧
    ({a, -a, b, c} : Finset A).card = 4 := by
  have ha0 : a ≠ 0 := by rintro rfl; exact ha (add_zero 0)
  have hana : a ≠ -a := by
    intro h; apply ha
    calc a + a = a + -a := by rw [← h]
      _ = 0 := add_neg_cancel a
  have hnb : -b = b := neg_eq_of_add_eq_zero_right hb
  have hnc : -c = c := neg_eq_of_add_eq_zero_right hc
  have hba : b ≠ a := by rintro rfl; exact ha hb
  have hca : c ≠ a := by rintro rfl; exact ha hc
  have hbna : b ≠ -a := by
    intro h; apply ha
    have : -(a + a) = 0 := by rw [neg_add, ← h, hb]
    exact neg_eq_zero.1 this
  have hcna : c ≠ -a := by
    intro h; apply ha
    have : -(a + a) = 0 := by rw [neg_add, ← h, hc]
    exact neg_eq_zero.1 this
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => ha0 h.symm, fun h => ha0 (neg_eq_zero.1 h.symm), fun h => hb0 h.symm,
      fun h => hc0 h.symm⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (neg_neg a)
    · exact Or.inr (Or.inr (Or.inl hnb))
    · exact Or.inr (Or.inr (Or.inr hnc))
  · have h1 : a ∉ ({-a, b, c} : Finset A) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hana, fun h => hba h.symm, fun h => hca h.symm⟩
    have h2 : -a ∉ ({b, c} : Finset A) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hbna h.symm, fun h => hcna h.symm⟩
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_pair hbc]

theorem caseB3 {a b c : A} (ha : a + a ≠ 0) (hb : b + b = 0) (hc : c + c = 0) (hbc : b ≠ c)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, c} : Finset A)).Connected)
    (hbH : b ∉ AddSubgroup.zmultiples a) (hcH : c ∉ AddSubgroup.zmultiples a)
    (hbcH : b + c ∉ AddSubgroup.zmultiples a) (hn4 : 4 ≤ addOrderOf a) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)) := by
  obtain ⟨h0, hsym, hcard⟩ := setB_facts a b c ha hb hc hbc hb0 hc0
  refine caseB_viaW hb hc hb0 hc0 hbc hcon h0 hsym hcard (addOrderOf a) (addOrderOf_pos a) 0
    (Or.inl ZMod.val_zero) ?_ ?_ (Or.inr ⟨rfl, hn4⟩)
  · rw [addOrderOf_nsmul_eq_zero, ZMod.val_zero, wv_0 (show 0 % 4 = 0 by norm_num)]
  · intro k hk hkn u h
    have hmem : k • a ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) k
    rw [← wv_mod u] at h
    rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
      rw [hu] at h
    · rw [wv_0 (show 0 % 4 = 0 by norm_num)] at h
      have := addOrderOf_le_of_nsmul_eq_zero hk h; omega
    · rw [wv_1 (show 1 % 4 = 1 by norm_num)] at h
      exact hbH (by rw [← h]; exact hmem)
    · rw [wv_2 (show 2 % 4 = 2 by norm_num)] at h
      exact hbcH (by rw [← h]; exact hmem)
    · rw [wv_3 (show 3 % 4 = 3 by norm_num)] at h
      exact hcH (by rw [← h]; exact hmem)

theorem caseB2ii {a b c : A} (ha : a + a ≠ 0) (hb : b + b = 0) (hc : c + c = 0) (hbc : b ≠ c)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({a, -a, b, c} : Finset A)).Connected)
    (hbH : b ∉ AddSubgroup.zmultiples a) (hev : addOrderOf a % 2 = 0)
    (hcb : c = b + (addOrderOf a / 2) • a) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)) := by
  obtain ⟨h0, hsym, hcard⟩ := setB_facts a b c ha hb hc hbc hb0 hc0
  have hN := ord_ge_three ha
  have hbb : ∀ x : A, b + (b + x) = x := fun x => by rw [← add_assoc, hb, zero_add]
  refine caseB_viaW hb hc hb0 hc0 hbc hcon h0 hsym hcard (addOrderOf a / 2) (by omega) 2
    (Or.inr rfl) ?_ ?_ (Or.inl ⟨rfl, by omega⟩)
  · rw [show (2 : ZMod 4).val = 2 from rfl, wv_2 (show 2 % 4 = 2 by norm_num), hcb, hbb]
  · intro k hk hkn u h
    have hmem : k • a ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) k
    rw [← wv_mod u] at h
    rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
      rw [hu] at h
    · rw [wv_0 (show 0 % 4 = 0 by norm_num)] at h
      have := addOrderOf_le_of_nsmul_eq_zero hk h; omega
    · rw [wv_1 (show 1 % 4 = 1 by norm_num)] at h
      exact hbH (by rw [← h]; exact hmem)
    · rw [wv_2 (show 2 % 4 = 2 by norm_num), hcb, hbb] at h
      have := nsmul_injOn_Iio_addOrderOf (show k < addOrderOf a by omega)
        (show addOrderOf a / 2 < addOrderOf a by omega) h
      omega
    · rw [wv_3 (show 3 % 4 = 3 by norm_num)] at h
      apply hbH
      have e : b = k • a - (addOrderOf a / 2) • a := by rw [h, hcb, add_sub_cancel_right]
      rw [e]
      exact sub_mem hmem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _)

end

def MobiusCase : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b c : A),
    a + a ≠ 0 → b + b = 0 → c + c = 0 → b ≠ c → b ≠ 0 → c ≠ 0 →
    addOrderOf a % 2 = 0 → b = (addOrderOf a / 2) • a →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A))

def B3Three : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b c : A),
    a + a ≠ 0 → b + b = 0 → c + c = 0 → b ≠ c → b ≠ 0 → c ≠ 0 →
    b ∉ AddSubgroup.zmultiples a → c ∉ AddSubgroup.zmultiples a →
    b + c ∉ AddSubgroup.zmultiples a → addOrderOf a = 3 →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A))

theorem caseB_of (hM : MobiusCase) (h3 : B3Three) :
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b c : A),
      a + a ≠ 0 → b + b = 0 → c + c = 0 → b ≠ c → b ≠ 0 → c ≠ 0 →
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)).Connected →
      HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)) := by
  intro A _ _ _ a b c ha hb hc hbc hb0 hc0 hcon
  rcases caseB_split a b c hb hc hbc hb0 hc0 with ⟨hbH, hcH, hbcH⟩ | ⟨hbH, hev, hcb⟩ |
      ⟨hev, hbe⟩ | ⟨hev, hce⟩
  · have hN := ord_ge_three ha
    rcases (show addOrderOf a = 3 ∨ 4 ≤ addOrderOf a by omega) with h | h
    · exact h3 A a b c ha hb hc hbc hb0 hc0 hbH hcH hbcH h hcon
    · exact caseB3 ha hb hc hbc hb0 hc0 hcon hbH hcH hbcH h
  · exact caseB2ii ha hb hc hbc hb0 hc0 hcon hbH hev hcb
  · exact hM A a b c ha hb hc hbc hb0 hc0 hev hbe hcon
  · have hS : ({a, -a, c, b} : Finset A) = {a, -a, b, c} := by
      rw [Finset.pair_comm]
    rw [← hS] at hcon ⊢
    exact hM A a c b ha hc hb (Ne.symm hbc) hc0 hb0 hev hce hcon

end AlspachW15

namespace AlspachW15
open SimpleGraph

def tr43 (p : ZMod 4 × Fin 3) : ZMod 3 × Fin 4 := ((p.2.val : ZMod 3), ⟨p.1.val, ZMod.val_lt p.1⟩)

def tr34 (p : ZMod 3 × Fin 4) : ZMod 4 × Fin 3 := ((p.2.val : ZMod 4), ⟨p.1.val, ZMod.val_lt p.1⟩)

lemma tr_left : ∀ p, tr34 (tr43 p) = p := by decide

lemma tr_right : ∀ p, tr43 (tr34 p) = p := by decide

lemma tr_adj : ∀ p q : ZMod 4 × Fin 3,
    (tor 3 4 (by norm_num) 0).Adj (tr43 p) (tr43 q) ↔ (tor 4 3 (by norm_num) 0).Adj p q := by
  simp only [tor, SimpleGraph.fromRel_adj]
  decide

def trIso : tor 4 3 (by norm_num) 0 ≃g tor 3 4 (by norm_num) 0 where
  toFun := tr43
  invFun := tr34
  left_inv := tr_left
  right_inv := tr_right
  map_rel_iff' := fun {p q} => tr_adj p q

lemma isG_three0 : IsG (0 : ZMod 3) 3 where
  pos := by norm_num
  mem := by
    rw [show ((3 : ℕ) : ZMod 3) = 0 by decide]; exact zero_mem _
  min := by
    intro k hk hk3 hmem
    obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 hmem
    rw [zsmul_zero] at hz
    have key : ∀ k < 3, 0 < k → ((k : ℕ) : ZMod 3) ≠ 0 := by decide
    exact key k hk3 hk hz.symm

theorem b3Three : B3Three := by
  intro A _ _ _ a b c ha hb hc hbc hb0 hc0 hbH hcH hbcH h3 hcon
  classical
  obtain ⟨h0, hsym, hcard⟩ := setB_facts a b c ha hb hc hbc hb0 hc0
  have hms : 3 • a = wv b c (0 : ZMod 4).val := by
    rw [← h3, addOrderOf_nsmul_eq_zero, ZMod.val_zero, wv_0 (show 0 % 4 = 0 by norm_num)]
  have hmin : ∀ k : ℕ, 0 < k → k < 3 → ∀ u : ℕ, k • a ≠ wv b c u := by
    intro k hk hkn u h
    have hmem : k • a ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) k
    rw [← wv_mod u] at h
    rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
      rw [hu] at h
    · rw [wv_0 (show 0 % 4 = 0 by norm_num)] at h
      have := addOrderOf_le_of_nsmul_eq_zero hk h; omega
    · rw [wv_1 (show 1 % 4 = 1 by norm_num)] at h
      exact hbH (by rw [← h]; exact hmem)
    · rw [wv_2 (show 2 % 4 = 2 by norm_num)] at h
      exact hbcH (by rw [← h]; exact hmem)
    · rw [wv_3 (show 3 % 4 = 3 by norm_num)] at h
      exact hcH (by rw [← h]; exact hmem)
  let φ := torWIso hb hc hb0 hc0 hbc (m := 3) (by norm_num) 0 (Or.inl ZMod.val_zero) hms hmin
    (genW_of_connected hb hc hcon)
  have h4 : ∀ v, (tor 4 3 (by norm_num) 0).degree v = 4 := by
    intro p
    have h := φ.degree_eq p
    rw [OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_degree_eq h0 hsym, hcard] at h
    rw [← h]
  have h4' : ∀ v, (tor 3 4 (by norm_num) 0).degree v = 4 := by
    intro v
    have h := trIso.degree_eq (trIso.symm v)
    rw [RelIso.apply_symm_apply] at h
    rw [h, h4]
  have hd : HD2 (tor 3 4 (by norm_num) 0) :=
    tor_hd2 (by norm_num) 0 h4' (le_refl 3) isG_three0
      (Or.inr (Or.inr (Or.inr ⟨by norm_num, by norm_num, by norm_num, rfl⟩)))
  exact HD2.of_iso φ (HD2.of_iso trIso.symm hd)

theorem caseB_holds (hM : MobiusCase) :
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b c : A),
      a + a ≠ 0 → b + b = 0 → c + c = 0 → b ≠ c → b ≠ 0 → c ≠ 0 →
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)).Connected →
      HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)) :=
  caseB_of hM b3Three

end AlspachW15

namespace AlspachW15
open SimpleGraph

section phiWW
variable {A : Type} [AddCommGroup A] (b c d e : A) {m : ℕ}

def phiWW (p : ZMod 4 × Fin m) : A := wv b c p.1.val + wv d e p.2.val

variable {b c d e}

lemma phiWW_astep (hb : b + b = 0) (hc : c + c = 0) (p : ZMod 4 × Fin m) :
    phiWW b c d e (astep p) = phiWW b c d e p + (if p.1.val % 2 = 0 then b else c) := by
  obtain ⟨i, j⟩ := p
  simp only [phiWW, astep]
  rw [val_add_one4, wv_mod, wv_succ hb hc, add_right_comm]

lemma phiWW_bstep (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0) (he : e + e = 0)
    (hm : 0 < m) (s : ZMod 4) (hs2 : s.val = 0 ∨ s.val = 2) (hms : wv d e m = wv b c s.val)
    (p : ZMod 4 × Fin m) :
    phiWW b c d e (bstep hm s p) = phiWW b c d e p + (if p.2.val % 2 = 0 then d else e) := by
  obtain ⟨i, j, hj⟩ := p
  by_cases h1 : j + 1 < m
  · rw [bstep_of_lt hm s i j h1]
    simp only [phiWW]
    rw [wv_succ hd he, add_assoc]
  · obtain rfl : j = m - 1 := by omega
    rw [bstep_top]
    simp only [phiWW]
    rw [ZMod.val_add, wv_mod, wv_shift hb hc _ _ hs2, wv_0 (show 0 % 4 = 0 by norm_num), add_zero,
      add_assoc, ← wv_succ hd he, show m - 1 + 1 = m by omega, hms]

lemma bstep_par (hm : 0 < m) (hme : m % 2 = 0) (s : ZMod 4) (p : ZMod 4 × Fin m) :
    (bstep hm s p).2.val % 2 ≠ p.2.val % 2 := by
  obtain ⟨i, j, hj⟩ := p
  by_cases h1 : j + 1 < m
  · rw [bstep_of_lt hm s i j h1]; simp only; omega
  · obtain rfl : j = m - 1 := by omega
    rw [bstep_top]; simp only; omega

lemma wv_sub_lt (hd : d + d = 0) (he : e + e = 0) (hm24 : m = 2 ∨ m = 4) {j j' : ℕ}
    (hj : j < m) (hj' : j' < m) : ∃ t, t < m ∧ wv d e j - wv d e j' = wv d e t := by
  rcases hm24 with rfl | rfl
  · have hnd : -d = d := neg_eq_of_add_eq_zero_right hd
    interval_cases j <;> interval_cases j'
    · exact ⟨0, by norm_num, by rw [sub_self, wv_0 (show 0 % 4 = 0 by norm_num)]⟩
    · refine ⟨1, by norm_num, ?_⟩
      rw [wv_0 (show 0 % 4 = 0 by norm_num), wv_1 (show 1 % 4 = 1 by norm_num), zero_sub, hnd]
    · refine ⟨1, by norm_num, ?_⟩
      rw [wv_0 (show 0 % 4 = 0 by norm_num), sub_zero]
    · exact ⟨0, by norm_num, by rw [sub_self, wv_0 (show 0 % 4 = 0 by norm_num)]⟩
  · obtain ⟨u, hu⟩ := wv_sub_mem hd he j j'
    exact ⟨u % 4, Nat.mod_lt _ (by norm_num), by rw [hu, wv_mod]⟩

lemma phiWW_injective (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0) (he : e + e = 0)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c) (hd0 : d ≠ 0) (he0 : e ≠ 0) (hde : d ≠ e)
    (hm24 : m = 2 ∨ m = 4) (hsep : ∀ t u : ℕ, 0 < t → t < m → wv d e t ≠ wv b c u) :
    Function.Injective (phiWW b c d e (m := m)) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  simp only [phiWW] at h
  obtain ⟨t, htm, ht⟩ := wv_sub_lt hd he hm24 j.isLt j'.isLt
  obtain ⟨u, hu⟩ := wv_sub_mem hb hc i'.val i.val
  have hdiff : wv d e t = wv b c u := by
    rw [← ht, ← hu, sub_eq_sub_iff_add_eq_add, add_comm (wv d e j.val), h, add_comm]
  have ht0 : t = 0 := by
    by_contra hne
    exact hsep t u (by omega) htm hdiff
  rw [ht0, wv_0 (show 0 % 4 = 0 by norm_num), sub_eq_zero] at ht
  have hjj : j.val = j'.val := wv_inj he hd0 he0 hde (by omega) (by omega) ht
  rw [hjj] at h
  have hii := wv_inj hc hb0 hc0 hbc (ZMod.val_lt i) (ZMod.val_lt i') (add_right_cancel h)
  rw [Prod.mk.injEq]
  exact ⟨ZMod.val_injective 4 hii, Fin.ext hjj⟩

lemma alt_step_iff {V : Type} {φ : V → A} (hinj : Function.Injective φ) (f g : V → V)
    (hfg : ∀ x, f (g x) = x) (hgf : ∀ x, g (f x) = x) (P : V → Prop) [DecidablePred P]
    (hφ : ∀ x, φ (f x) = φ x + (if P x then b else c)) (hpar : ∀ x, (P (f x) ↔ ¬ P x))
    (hb : b + b = 0) (hc : c + c = 0) (x y : V) :
    (φ y - φ x = b ∨ φ y - φ x = c) ↔ (y = f x ∨ x = f y) := by
  have hzx := hfg x
  have hdz := hφ (g x)
  have hpz := hpar (g x)
  rw [hzx] at hdz hpz
  have hback : ∀ e : A, φ x = φ (g x) + e → e + e = 0 → (φ y - φ x = e ↔ x = f y) := by
    intro e he hee
    rw [sub_eq_iff_eq_add', he, add_assoc, hee, add_zero, hinj.eq_iff]
    constructor
    · rintro rfl; exact hzx.symm
    · intro h; rw [h, hgf]
  have hfwd : ∀ e : A, φ (f x) = φ x + e → (φ y - φ x = e ↔ y = f x) := by
    intro e he
    rw [sub_eq_iff_eq_add', ← he]
    exact hinj.eq_iff
  by_cases hx : P x
  · have h1 := hφ x
    rw [if_pos hx] at h1
    have hnz : ¬ P (g x) := fun h => hpz.1 hx h
    rw [if_neg hnz] at hdz
    rw [hfwd b h1, hback c hdz hc]
  · have hz : P (g x) := by by_contra h; exact hx (hpz.2 h)
    rw [if_pos hz] at hdz
    have h1 := hφ x
    rw [if_neg hx] at h1
    rw [hfwd c h1, hback b hdz hb, or_comm]

set_option maxHeartbeats 800000 in
lemma phiWW_step_iff [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0)
    (he : e + e = 0) (hm : 0 < m) (hme : m % 2 = 0) (s : ZMod 4) (hs2 : s.val = 0 ∨ s.val = 2)
    (hms : wv d e m = wv b c s.val) (hinj : Function.Injective (phiWW b c d e (m := m)))
    (p q : ZMod 4 × Fin m) :
    phiWW b c d e q - phiWW b c d e p ∈ ({b, c, d, e} : Finset A) ↔
      (q = astep p ∨ p = astep q ∨ q = bstep hm s p ∨ p = bstep hm s q) := by
  have hparA : ∀ x : ZMod 4 × Fin m, ((astep x).1.val % 2 = 0 ↔ ¬ x.1.val % 2 = 0) := by
    intro x
    have h1 : (astep x).1.val = (x.1.val + 1) % 4 := val_add_one4 x.1
    have := ZMod.val_lt x.1
    omega
  have hparB : ∀ x : ZMod 4 × Fin m,
      ((bstep hm s x).2.val % 2 = 0 ↔ ¬ x.2.val % 2 = 0) := by
    intro x
    have := bstep_par hm hme s x
    omega
  have hA := alt_step_iff (b := b) (c := c) hinj astep aback astep_aback aback_astep
    (fun x : ZMod 4 × Fin m => x.1.val % 2 = 0) (phiWW_astep hb hc) hparA hb hc p q
  have hB := alt_step_iff (b := d) (c := e) hinj (bstep hm s) (bback hm s) (bstep_bback hm s)
    (bback_bstep hm s) (fun x : ZMod 4 × Fin m => x.2.val % 2 = 0)
    (phiWW_bstep hb hc hd he hm s hs2 hms) hparB hd he p q
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [← or_assoc, hA, hB, or_assoc]

noncomputable def torWWIso [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0)
    (he : e + e = 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c) (hd0 : d ≠ 0) (he0 : e ≠ 0)
    (hde : d ≠ e) (hm24 : m = 2 ∨ m = 4) (hsep : ∀ t u : ℕ, 0 < t → t < m → wv d e t ≠ wv b c u)
    (hm : 0 < m) (s : ZMod 4) (hs2 : s.val = 0 ∨ s.val = 2) (hms : wv d e m = wv b c s.val)
    (hsurj : Function.Surjective (phiWW b c d e (m := m))) :
    tor 4 m hm s ≃g
      OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({b, c, d, e} : Finset A) where
  toEquiv := Equiv.ofBijective (phiWW b c d e)
    (show Function.Bijective (phiWW b c d e (m := m)) from
      ⟨phiWW_injective hb hc hd he hb0 hc0 hbc hd0 he0 hde hm24 hsep, hsurj⟩)
  map_rel_iff' := by
    intro p q
    have hinj := phiWW_injective hb hc hd he hb0 hc0 hbc hd0 he0 hde hm24 hsep
    have hme : m % 2 = 0 := by rcases hm24 with rfl | rfl <;> rfl
    simp only [Equiv.ofBijective_apply, OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley,
      tor, SimpleGraph.fromRel_adj]
    rw [phiWW_step_iff hb hc hd he hm hme s hs2 hms hinj p q,
      phiWW_step_iff hb hc hd he hm hme s hs2 hms hinj q p, hinj.ne_iff]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩

end phiWW

end AlspachW15

namespace AlspachW15
open SimpleGraph

section
variable {A : Type} [AddCommGroup A] {b c d e : A}

lemma wv_add_gen (hb : b + b = 0) (hc : c + c = 0) (k : ℕ) (u : ℕ) :
    ∃ v, wv b c u + wv b c k = wv b c v := by
  obtain ⟨v, hv⟩ := wv_sub_mem hb hc u k
  refine ⟨v, ?_⟩
  rw [← hv, sub_eq_add_neg]
  congr 1
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h
  · rw [wv_0 h, neg_zero]
  · rw [wv_1 h, neg_eq_of_add_eq_zero_right hb]
  · rw [wv_2 h, neg_add, neg_eq_of_add_eq_zero_right hb, neg_eq_of_add_eq_zero_right hc]
  · rw [wv_3 h, neg_eq_of_add_eq_zero_right hc]

lemma genWW_of_connected [Finite A] [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0)
    (hd : d + d = 0) (he : e + e = 0)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, d, e} : Finset A)).Connected) :
    ∀ x : A, ∃ u t : ℕ, x = wv b c u + wv d e t := by
  have e1b : wv b c 1 = b := wv_1 (show 1 % 4 = 1 by norm_num)
  have e3c : wv b c 3 = c := wv_3 (show 3 % 4 = 3 by norm_num)
  have e1d : wv d e 1 = d := wv_1 (show 1 % 4 = 1 by norm_num)
  have e3e : wv d e 3 = e := wv_3 (show 3 % 4 = 3 by norm_num)
  let P : A → Prop := fun x => ∃ u t : ℕ, x = wv b c u + wv d e t
  have hstep : ∀ x y, P x → y - x ∈ ({b, c, d, e} : Finset A) → P y := by
    rintro x y ⟨u, t, rfl⟩ h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    have hy : y = (wv b c u + wv d e t) + (y - (wv b c u + wv d e t)) := by abel
    rcases h with h | h | h | h <;> rw [h] at hy
    · obtain ⟨v, hv⟩ := wv_add_gen hb hc 1 u
      rw [e1b] at hv
      exact ⟨v, t, by rw [hy, ← hv]; abel⟩
    · obtain ⟨v, hv⟩ := wv_add_gen hb hc 3 u
      rw [e3c] at hv
      exact ⟨v, t, by rw [hy, ← hv]; abel⟩
    · obtain ⟨v, hv⟩ := wv_add_gen hd he 1 t
      rw [e1d] at hv
      exact ⟨u, v, by rw [hy, ← hv]; abel⟩
    · obtain ⟨v, hv⟩ := wv_add_gen hd he 3 t
      rw [e3e] at hv
      exact ⟨u, v, by rw [hy, ← hv]; abel⟩
  have hstep' : ∀ x y, P x → y - x ∈ ({b, c, d, e} : Finset A) ∨
      x - y ∈ ({b, c, d, e} : Finset A) → P y := by
    intro x y hx h
    rcases h with h | h
    · exact hstep x y hx h
    · apply hstep x y hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
      have ex : y - x = -(x - y) := by abel
      rcases h with h | h | h | h <;> rw [ex, h]
      · exact Or.inl (neg_eq_of_add_eq_zero_right hb)
      · exact Or.inr (Or.inl (neg_eq_of_add_eq_zero_right hc))
      · exact Or.inr (Or.inr (Or.inl (neg_eq_of_add_eq_zero_right hd)))
      · exact Or.inr (Or.inr (Or.inr (neg_eq_of_add_eq_zero_right he)))
  intro x
  obtain ⟨w⟩ := hcon.preconnected 0 x
  have : ∀ (u v : A) (w : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, d, e} : Finset A)).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj] at h
      exact hstep' _ _ hu h.2
  exact this 0 x w ⟨0, 0, by
    rw [wv_0 (show 0 % 4 = 0 by norm_num), wv_0 (show 0 % 4 = 0 by norm_num), add_zero]⟩

lemma phiWW_surjective {m : ℕ} (hgen : ∀ x : A, ∃ u t : ℕ, x = wv b c u + wv d e t)
    (hred : ∀ u t : ℕ, ∃ u' t', t' < m ∧ wv b c u + wv d e t = wv b c u' + wv d e t') :
    Function.Surjective (phiWW b c d e (m := m)) := by
  intro x
  obtain ⟨u, t, rfl⟩ := hgen x
  obtain ⟨u', t', ht', h⟩ := hred u t
  refine ⟨((u' : ZMod 4), ⟨t', ht'⟩), ?_⟩
  simp only [phiWW]
  rw [ZMod.val_natCast, wv_mod]
  exact h.symm

lemma hred4 (u t : ℕ) : ∃ u' t', t' < 4 ∧ wv b c u + wv d e t = wv b c u' + wv d e t' :=
  ⟨u, t % 4, Nat.mod_lt _ (by norm_num), by rw [wv_mod]⟩

lemma hred2 (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0) (he : e + e = 0)
    (h22 : wv d e 2 = wv b c 2) (u t : ℕ) :
    ∃ u' t', t' < 2 ∧ wv b c u + wv d e t = wv b c u' + wv d e t' := by
  rcases (show t % 4 < 2 ∨ 2 ≤ t % 4 by omega) with h | h
  · exact ⟨u, t % 4, h, by rw [wv_mod]⟩
  · refine ⟨u + 2, t % 4 - 2, by omega, ?_⟩
    rw [← wv_mod t, show t % 4 = t % 4 - 2 + 2 by omega, wv_shift hd he _ 2 (Or.inr rfl),
      wv_shift hb hc u 2 (Or.inr rfl), h22, show t % 4 - 2 + 2 - 2 = t % 4 - 2 by omega]
    abel

theorem caseC_viaWW [Fintype A] [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0)
    (hd : d + d = 0) (he : e + e = 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hbc : b ≠ c) (hd0 : d ≠ 0)
    (he0 : e ≠ 0) (hde : d ≠ e)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, d, e} : Finset A)).Connected)
    (h0 : (0 : A) ∉ ({b, c, d, e} : Finset A))
    (hsym : ∀ x ∈ ({b, c, d, e} : Finset A), -x ∈ ({b, c, d, e} : Finset A))
    (hcard : ({b, c, d, e} : Finset A).card = 4)
    (m : ℕ) (hm : 0 < m) (hm24 : m = 2 ∨ m = 4) (s : ZMod 4) (hs2 : s.val = 0 ∨ s.val = 2)
    (hms : wv d e m = wv b c s.val) (hsep : ∀ t u : ℕ, 0 < t → t < m → wv d e t ≠ wv b c u)
    (hred : ∀ u t : ℕ, ∃ u' t', t' < m ∧ wv b c u + wv d e t = wv b c u' + wv d e t')
    (hcase : (s = 2 ∧ 2 ≤ m) ∨ (s = 0 ∧ 4 ≤ m)) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({b, c, d, e} : Finset A)) := by
  classical
  let φ := torWWIso hb hc hd he hb0 hc0 hbc hd0 he0 hde hm24 hsep hm s hs2 hms
    (phiWW_surjective (genWW_of_connected hb hc hd he hcon) hred)
  have h4 : ∀ v, (tor 4 m hm s).degree v = 4 := by
    intro p
    have h := φ.degree_eq p
    rw [OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_degree_eq h0 hsym, hcard] at h
    rw [← h]
  exact HD2.of_iso φ (torW_hd2 m hm s h4 hcase)

end

end AlspachW15

namespace AlspachW15
open SimpleGraph

def TripleCase : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (b c d e : A),
    b + b = 0 → c + c = 0 → d + d = 0 → e + e = 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 → e ≠ 0 →
    b ≠ c → b ≠ d → b ≠ e → c ≠ d → c ≠ e → d ≠ e → d = b + c →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({b, c, d, e} : Finset A)).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({b, c, d, e} : Finset A))

section
variable {A : Type} [AddCommGroup A] [Fintype A] [DecidableEq A]

lemma setC_facts {b c d e : A} (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0) (he : e + e = 0)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (he0 : e ≠ 0) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    (0 : A) ∉ ({b, c, d, e} : Finset A) ∧
    (∀ x ∈ ({b, c, d, e} : Finset A), -x ∈ ({b, c, d, e} : Finset A)) ∧
    ({b, c, d, e} : Finset A).card = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hb0 h.symm, fun h => hc0 h.symm, fun h => hd0 h.symm, fun h => he0 h.symm⟩
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with h | h | h | h <;> rw [h]
    · exact Or.inl (neg_eq_of_add_eq_zero_right hb)
    · exact Or.inr (Or.inl (neg_eq_of_add_eq_zero_right hc))
    · exact Or.inr (Or.inr (Or.inl (neg_eq_of_add_eq_zero_right hd)))
    · exact Or.inr (Or.inr (Or.inr (neg_eq_of_add_eq_zero_right he)))
  · rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
      Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]

theorem caseC4 (hT : TripleCase) {b c d e : A} (hb : b + b = 0) (hc : c + c = 0) (hd : d + d = 0)
    (he : e + e = 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0) (hd0 : d ≠ 0) (he0 : e ≠ 0) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, d, e} : Finset A)).Connected) :
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({b, c, d, e} : Finset A)) := by
  obtain ⟨h0, hsym, hcard⟩ := setC_facts hb hc hd he hb0 hc0 hd0 he0 hbc hbd hbe hcd hce hde
  have hnb : -b = b := neg_eq_of_add_eq_zero_right hb
  have hnd : -d = d := neg_eq_of_add_eq_zero_right hd
  have e0 : ∀ (p q : A), wv p q 0 = 0 := fun p q => wv_0 (show 0 % 4 = 0 by norm_num)
  have e1 : ∀ (p q : A), wv p q 1 = p := fun p q => wv_1 (show 1 % 4 = 1 by norm_num)
  have e2 : ∀ (p q : A), wv p q 2 = p + q := fun p q => wv_2 (show 2 % 4 = 2 by norm_num)
  have e3 : ∀ (p q : A), wv p q 3 = q := fun p q => wv_3 (show 3 % 4 = 3 by norm_num)
  by_cases hT1 : d = b + c
  · exact hT A b c d e hb hc hd he hb0 hc0 hd0 he0 hbc hbd hbe hcd hce hde hT1 hcon
  by_cases hT2 : e = b + c
  · have hS : ({b, c, d, e} : Finset A) = {b, c, e, d} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hS] at hcon ⊢
    exact hT A b c e d hb hc he hd hb0 hc0 he0 hd0 hbc hbe hbd hce hcd (Ne.symm hde) hT2 hcon
  by_cases hT3 : e = b + d
  · have hS : ({b, c, d, e} : Finset A) = {b, d, e, c} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hS] at hcon ⊢
    exact hT A b d e c hb hd he hc hb0 hd0 he0 hc0 hbd hbe hbc hde (Ne.symm hcd) (Ne.symm hce)
      hT3 hcon
  by_cases hT4 : e = c + d
  · have hS : ({b, c, d, e} : Finset A) = {c, d, e, b} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hS] at hcon ⊢
    exact hT A c d e b hc hd he hb hc0 hd0 he0 hb0 hcd hce (Ne.symm hbc) hde (Ne.symm hbd)
      (Ne.symm hbe) hT4 hcon
  have hdbc : d ≠ b + c := hT1
  by_cases hK : d + e = b + c
  · -- K44: T(4, 2, 2)
    refine caseC_viaWW hb hc hd he hb0 hc0 hbc hd0 he0 hde hcon h0 hsym hcard 2 (by norm_num)
      (Or.inl rfl) 2 (Or.inr rfl) ?_ ?_ (hred2 hb hc hd he ?_) (Or.inl ⟨rfl, le_rfl⟩)
    · rw [show (2 : ZMod 4).val = 2 from rfl, e2, e2, hK]
    · intro t u ht0 ht2 h
      obtain rfl : t = 1 := by omega
      rw [e1, ← wv_mod u] at h
      rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
        rw [hu] at h
      · exact hd0 (by rw [h, e0])
      · exact hbd (by rw [h, e1])
      · exact hdbc (by rw [h, e2])
      · exact hcd (by rw [h, e3])
    · rw [e2, e2, hK]
  · -- Q4: T(4, 4, 0)
    refine caseC_viaWW hb hc hd he hb0 hc0 hbc hd0 he0 hde hcon h0 hsym hcard 4 (by norm_num)
      (Or.inr rfl) 0 (Or.inl rfl) ?_ ?_ (fun u t => hred4 u t) (Or.inr ⟨rfl, le_rfl⟩)
    · rw [ZMod.val_zero, e0, wv_0 (show 4 % 4 = 0 by norm_num)]
    · intro t u ht0 ht4 h
      rw [← wv_mod u] at h
      have hde0 : d + e ≠ 0 := by
        intro h0'; apply hde
        have : d = d + (e + e) := by rw [he, add_zero]
        rw [this, ← add_assoc, h0', zero_add]
      have hdeb : d + e ≠ b := fun h' => hT3 (by
        rw [← h', add_comm d e, add_assoc, hd, add_zero])
      have hdec : d + e ≠ c := fun h' => hT4 (by
        rw [← h', add_comm d e, add_assoc, hd, add_zero])
      rcases (show t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl <;>
      rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
        rw [hu] at h <;> simp only [e0, e1, e2, e3] at h
      · exact hd0 h
      · exact hbd h.symm
      · exact hdbc h
      · exact hcd h.symm
      · exact hde0 h
      · exact hdeb h
      · exact hK h
      · exact hdec h
      · exact he0 h
      · exact hbe h.symm
      · exact hT2 h
      · exact hce h.symm

end

theorem caseC_of (hT : TripleCase) :
    ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
      (0 : A) ∉ S → S.card = 4 → (∀ s ∈ S, s + s = 0) →
      (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Connected →
      HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S) := by
  intro A _ _ _ S h0 hcard hinv hcon
  obtain ⟨b, t, hbt, rfl, ht⟩ := Finset.card_eq_succ.1 hcard
  obtain ⟨c, d, e, hcd, hce, hde, rfl⟩ := Finset.card_eq_three.1 ht
  have hb := hinv b (by simp)
  have hc := hinv c (by simp)
  have hd := hinv d (by simp)
  have he := hinv e (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hbt h0
  obtain ⟨hbc, hbd, hbe⟩ := hbt
  obtain ⟨h0b, h0c, h0d, h0e⟩ := h0
  exact caseC4 hT hb hc hd he (fun h => h0b h.symm) (fun h => h0c h.symm) (fun h => h0d h.symm)
    (fun h => h0e h.symm) hbc hbd hbe hcd hce hde hcon

end AlspachW15

namespace AlspachW15
open SimpleGraph

abbrev V8 := ZMod 2 × ZMod 2 × ZMod 2

def S8 : Finset V8 := {(1, 0, 0), (0, 1, 0), (1, 1, 0), (0, 0, 1)}

def t1f (p : V8) : V8 :=
  if p = (0, 0, 0) then (0, 0, 1) else if p = (0, 0, 1) then (1, 0, 1)
  else if p = (1, 0, 1) then (0, 1, 1) else if p = (0, 1, 1) then (1, 1, 1)
  else if p = (1, 1, 1) then (1, 1, 0) else if p = (1, 1, 0) then (1, 0, 0)
  else if p = (1, 0, 0) then (0, 1, 0) else (0, 0, 0)

def t1g (p : V8) : V8 :=
  if p = (0, 0, 1) then (0, 0, 0) else if p = (1, 0, 1) then (0, 0, 1)
  else if p = (0, 1, 1) then (1, 0, 1) else if p = (1, 1, 1) then (0, 1, 1)
  else if p = (1, 1, 0) then (1, 1, 1) else if p = (1, 0, 0) then (1, 1, 0)
  else if p = (0, 1, 0) then (1, 0, 0) else (0, 1, 0)

def t2f (p : V8) : V8 :=
  if p = (0, 0, 0) then (1, 1, 0) else if p = (1, 1, 0) then (0, 1, 0)
  else if p = (0, 1, 0) then (0, 1, 1) else if p = (0, 1, 1) then (0, 0, 1)
  else if p = (0, 0, 1) then (1, 1, 1) else if p = (1, 1, 1) then (1, 0, 1)
  else if p = (1, 0, 1) then (1, 0, 0) else (0, 0, 0)

def t2g (p : V8) : V8 :=
  if p = (1, 1, 0) then (0, 0, 0) else if p = (0, 1, 0) then (1, 1, 0)
  else if p = (0, 1, 1) then (0, 1, 0) else if p = (0, 0, 1) then (0, 1, 1)
  else if p = (1, 1, 1) then (0, 0, 1) else if p = (1, 0, 1) then (1, 1, 1)
  else if p = (1, 0, 0) then (1, 0, 1) else (1, 0, 0)

def sig1 : Equiv.Perm V8 :=
  ⟨t1f, t1g, fun p => by revert p; decide, fun p => by revert p; decide⟩

def sig2 : Equiv.Perm V8 :=
  ⟨t2f, t2g, fun p => by revert p; decide, fun p => by revert p; decide⟩

lemma cay8_adj (x y : V8) :
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S8).Adj x y ↔
      x ≠ y ∧ (y - x ∈ S8 ∨ x - y ∈ S8) := by
  rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj]

lemma hd8 : HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S8) := by
  have o1 : ∀ x y : V8, ∃ k < 8, (⇑sig1)^[k] x = y := by decide
  have o2 : ∀ x y : V8, ∃ k < 8, (⇑sig2)^[k] x = y := by decide
  refine decomp_of_two_perms _ sig1 sig2 (by simp [Fintype.card_prod, ZMod.card]) ?_ ?_ ?_ ?_ ?_ ?_
  · intro x; rw [cay8_adj]; revert x; decide
  · intro x; rw [cay8_adj]; revert x; decide
  · intro x y
    obtain ⟨k, -, hk⟩ := o1 x y
    exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩
  · intro x y
    obtain ⟨k, -, hk⟩ := o2 x y
    exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩
  · intro x y; rw [Ne, Sym2.eq_iff]; revert x y; decide
  · intro x y hxy
    rw [cay8_adj] at hxy
    have key : ∀ x y : V8, x ≠ y ∧ (y - x ∈ S8 ∨ x - y ∈ S8) →
        (y = sig1 x ∨ x = sig1 y) ∨ (y = sig2 x ∨ x = sig2 y) := by decide
    rcases key x y hxy with (h | h) | (h | h)
    · exact Or.inl ⟨x, by rw [h]⟩
    · exact Or.inl ⟨y, by rw [h, Sym2.eq_swap]⟩
    · exact Or.inr ⟨x, by rw [h]⟩
    · exact Or.inr ⟨y, by rw [h, Sym2.eq_swap]⟩

section
variable {A : Type} [AddCommGroup A]

lemma zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

def psi8 (b c e : A) (p : V8) : A := p.1.val • b + p.2.1.val • c + p.2.2.val • e

lemma nsmul_mod2 {b : A} (hb : b + b = 0) (k : ℕ) : (k % 2) • b = k • b := by
  conv_rhs => rw [← Nat.mod_add_div k 2]
  rw [add_nsmul, mul_nsmul, two_nsmul, hb, nsmul_zero, add_zero]

lemma val_nsmul_add {b : A} (hb : b + b = 0) (x y : ZMod 2) :
    (x + y).val • b = x.val • b + y.val • b := by
  rw [ZMod.val_add, nsmul_mod2 hb, add_nsmul]

variable {b c e : A}

lemma psi8_add (hb : b + b = 0) (hc : c + c = 0) (he : e + e = 0) (p q : V8) :
    psi8 b c e (p + q) = psi8 b c e p + psi8 b c e q := by
  simp only [psi8, Prod.fst_add, Prod.snd_add, val_nsmul_add hb, val_nsmul_add hc,
    val_nsmul_add he]
  abel

lemma psi8_sub (hb : b + b = 0) (hc : c + c = 0) (he : e + e = 0) (p q : V8) :
    psi8 b c e q - psi8 b c e p = psi8 b c e (q - p) := by
  have h := psi8_add hb hc he (q - p) p
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma v2_0 : (0 : ZMod 2).val = 0 := rfl
lemma v2_1 : (1 : ZMod 2).val = 1 := rfl

lemma psi8_100 : psi8 b c e (1, 0, 0) = b := by
  simp only [psi8, v2_0, v2_1, zero_nsmul, one_nsmul, add_zero]
lemma psi8_010 : psi8 b c e (0, 1, 0) = c := by
  simp only [psi8, v2_0, v2_1, zero_nsmul, one_nsmul, add_zero, zero_add]
lemma psi8_110 : psi8 b c e (1, 1, 0) = b + c := by
  simp only [psi8, v2_0, v2_1, zero_nsmul, one_nsmul, add_zero]
lemma psi8_001 : psi8 b c e (0, 0, 1) = e := by
  simp only [psi8, v2_0, v2_1, zero_nsmul, one_nsmul, add_zero, zero_add]

lemma eq_of_add_inv {x y : A} (hy : y + y = 0) (h : x + y = 0) : x = y :=
  calc x = x + (y + y) := by rw [hy, add_zero]
    _ = (x + y) + y := by rw [add_assoc]
    _ = y := by rw [h, zero_add]

lemma psi8_injective (hb : b + b = 0) (hc : c + c = 0) (he : e + e = 0) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) (he0 : e ≠ 0) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e) (hde : b + c ≠ e) :
    Function.Injective (psi8 b c e) := by
  have key : ∀ u : V8, psi8 b c e u = 0 → u = 0 := by
    rintro ⟨x, y, z⟩ h
    rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
      rcases zmod2_cases z with rfl | rfl <;>
      simp only [psi8, v2_0, v2_1, zero_nsmul, one_nsmul, add_zero, zero_add] at h
    · rfl
    · exact absurd h he0
    · exact absurd h hc0
    · exact absurd (eq_of_add_inv he h) hce
    · exact absurd h hb0
    · exact absurd (eq_of_add_inv he h) hbe
    · exact absurd (eq_of_add_inv hc h) hbc
    · exact absurd (eq_of_add_inv he h) hde
  intro p q h
  have h0 : psi8 b c e (q - p) = 0 := by rw [← psi8_sub hb hc he, h, sub_self]
  exact (sub_eq_zero.1 (key _ h0)).symm

lemma psi8_surjective [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (he : e + e = 0)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, b + c, e} : Finset A)).Connected) :
    Function.Surjective (psi8 b c e) := by
  have hbc2 : (b + c) + (b + c) = 0 := by
    rw [add_add_add_comm, hb, hc, add_zero]
  have hS : ∀ s ∈ ({b, c, b + c, e} : Finset A), (∃ v, psi8 b c e v = s) ∧ s + s = 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · exact ⟨⟨_, psi8_100⟩, hb⟩
    · exact ⟨⟨_, psi8_010⟩, hc⟩
    · exact ⟨⟨_, psi8_110⟩, hbc2⟩
    · exact ⟨⟨_, psi8_001⟩, he⟩
  let P : A → Prop := fun x => ∃ v, psi8 b c e v = x
  have hstep : ∀ x y, P x → y - x ∈ ({b, c, b + c, e} : Finset A) ∨
      x - y ∈ ({b, c, b + c, e} : Finset A) → P y := by
    rintro x y ⟨v, rfl⟩ h
    have h' : y - psi8 b c e v ∈ ({b, c, b + c, e} : Finset A) := by
      rcases h with h | h
      · exact h
      · have hn : -(psi8 b c e v - y) = psi8 b c e v - y :=
          neg_eq_of_add_eq_zero_right (hS _ h).2
        rw [← neg_sub, hn]; exact h
    obtain ⟨w, hw⟩ := (hS _ h').1
    exact ⟨v + w, by rw [psi8_add hb hc he, hw]; abel⟩
  intro x
  obtain ⟨w⟩ := hcon.preconnected 0 x
  have : ∀ (u v : A) (w : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, b + c, e} : Finset A)).Walk u v), P u → P v := by
    intro u v w
    induction w with
    | nil => exact id
    | cons h _ ih =>
      intro hu
      apply ih
      rw [OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley, SimpleGraph.fromRel_adj] at h
      exact hstep _ _ hu h.2
  exact this 0 x w ⟨0, by simp [psi8]⟩

noncomputable def iso8 [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (he : e + e = 0)
    (hb0 : b ≠ 0) (hc0 : c ≠ 0) (he0 : e ≠ 0) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (hde : b + c ≠ e)
    (hcon : (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley
      ({b, c, b + c, e} : Finset A)).Connected) :
    OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S8 ≃g
      OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({b, c, b + c, e} : Finset A) where
  toEquiv := Equiv.ofBijective (psi8 b c e)
    (show Function.Bijective (psi8 b c e) from
      ⟨psi8_injective hb hc he hb0 hc0 he0 hbc hbe hce hde, psi8_surjective hb hc he hcon⟩)
  map_rel_iff' := by
    intro p q
    have hinj := psi8_injective hb hc he hb0 hc0 he0 hbc hbe hce hde
    have hk : ∀ (u v : V8) (s : A), psi8 b c e v = s → (psi8 b c e u = s ↔ u = v) := by
      intro u v s hv
      exact ⟨fun h => hinj (h.trans hv.symm), fun h => by rw [h, hv]⟩
    have hmem : ∀ u : V8, psi8 b c e u ∈ ({b, c, b + c, e} : Finset A) ↔ u ∈ S8 := by
      intro u
      simp only [S8, Finset.mem_insert, Finset.mem_singleton]
      rw [hk u _ b psi8_100, hk u _ c psi8_010, hk u _ (b + c) psi8_110, hk u _ e psi8_001]
    simp only [Equiv.ofBijective_apply, OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley,
      SimpleGraph.fromRel_adj]
    rw [psi8_sub hb hc he p q, psi8_sub hb hc he q p, hinj.ne_iff, hmem, hmem]

end

theorem tripleCase : TripleCase := by
  intro A _ _ _ b c d e hb hc hd he hb0 hc0 hd0 he0 hbc hbd hbe hcd hce hde hdbc hcon
  subst hdbc
  exact HD2.of_iso (iso8 hb hc he hb0 hc0 he0 hbc hbe hce hde hcon) hd8

end AlspachW15

namespace AlspachW15
open SimpleGraph

def kstep {h : ℕ} (p : ZMod 4 × Fin h) : ZMod 4 × Fin h :=
  if hj : p.2.val + 1 < h then (p.1, ⟨p.2.val + 1, hj⟩)
  else (1 - p.1, ⟨0, by have := p.2.isLt; omega⟩)

def kgrid (h : ℕ) : SimpleGraph (ZMod 4 × Fin h) :=
  SimpleGraph.fromRel fun p q => q = astep p ∨ q = kstep p

lemma kstep_of_lt {h : ℕ} (i : ZMod 4) (j : ℕ) (hj : j + 1 < h) :
    kstep (i, (⟨j, by omega⟩ : Fin h)) = (i, ⟨j + 1, hj⟩) := by
  unfold kstep; rw [dif_pos hj]

lemma kstep_top {h : ℕ} (i : ZMod 4) (hh : 0 < h) :
    kstep (i, (⟨h - 1, by omega⟩ : Fin h)) = (1 - i, ⟨0, hh⟩) := by
  unfold kstep; rw [dif_neg (by simp only; omega)]

def KleinHalf (r : ℕ) : Prop :=
  ∀ (h : ℕ) [DecidableRel (kgrid h).Adj], 2 ≤ h → h % 2 = r →
    (∀ v, (kgrid h).degree v = 4) → HD2 (kgrid h)

section
variable {A : Type} [AddCommGroup A] {a b c : A} {h : ℕ}

lemma wv_refl (hb : b + b = 0) (hc : c + c = 0) (i : ZMod 4) :
    b + wv b c i.val = wv b c (1 - i).val := by
  have key : ∀ i : ZMod 4, (i.val = 0 ∧ (1 - i).val = 1) ∨ (i.val = 1 ∧ (1 - i).val = 0) ∨
      (i.val = 2 ∧ (1 - i).val = 3) ∨ (i.val = 3 ∧ (1 - i).val = 2) := by decide
  rcases key i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · rw [wv_0 (show 0 % 4 = 0 by norm_num), wv_1 (show 1 % 4 = 1 by norm_num), add_zero]
  · rw [wv_0 (show 0 % 4 = 0 by norm_num), wv_1 (show 1 % 4 = 1 by norm_num), hb]
  · rw [wv_2 (show 2 % 4 = 2 by norm_num), wv_3 (show 3 % 4 = 3 by norm_num), ← add_assoc, hb,
      zero_add]
  · rw [wv_2 (show 2 % 4 = 2 by norm_num), wv_3 (show 3 % 4 = 3 by norm_num)]

lemma phiK_kstep (hb : b + b = 0) (hc : c + c = 0) (hha : h • a = b) (p : ZMod 4 × Fin h) :
    phiW a b c (kstep p) = phiW a b c p + a := by
  obtain ⟨i, j, hj⟩ := p
  by_cases h1 : j + 1 < h
  · rw [kstep_of_lt i j h1]
    simp only [phiW]
    rw [succ_nsmul, add_right_comm]
  · obtain rfl : j = h - 1 := by omega
    rw [kstep_top i (by omega)]
    simp only [phiW]
    have e : (h - 1) • a + a = b := by rw [← succ_nsmul, show h - 1 + 1 = h by omega, hha]
    rw [zero_nsmul, zero_add, ← wv_refl hb hc i, add_right_comm, e]

lemma wv_nsmul_b (hb : b + b = 0) (hc : c + c = 0) (q t : ℕ) :
    ∃ u : ℕ, q • b + wv b c t = wv b c u := by
  have hnb : -b = b := neg_eq_of_add_eq_zero_right hb
  induction q generalizing t with
  | zero => exact ⟨t, by rw [zero_nsmul, zero_add]⟩
  | succ q ih =>
    obtain ⟨u, hu⟩ := wv_sub_mem hb hc t 1
    obtain ⟨v, hv⟩ := ih u
    refine ⟨v, ?_⟩
    rw [← hv, ← hu, wv_1 (show 1 % 4 = 1 by norm_num), succ_nsmul, sub_eq_add_neg, hnb]
    abel

lemma phiK_surjective (hb : b + b = 0) (hc : c + c = 0) (hh : 0 < h) (hha : h • a = b)
    (hgen : ∀ x : A, ∃ k t : ℕ, x = k • a + wv b c t) :
    Function.Surjective (phiW a b c (m := h)) := by
  intro x
  obtain ⟨k, t, rfl⟩ := hgen x
  obtain ⟨u, hu⟩ := wv_nsmul_b hb hc (k / h) t
  refine ⟨((u : ZMod 4), ⟨k % h, Nat.mod_lt _ hh⟩), ?_⟩
  have e : k • a = (k % h) • a + (k / h) • b := by
    conv_lhs => rw [← Nat.mod_add_div k h]
    rw [add_nsmul, mul_nsmul, hha]
  simp only [phiW]
  rw [ZMod.val_natCast, wv_mod, ← hu, e]
  abel

lemma phiK_step_iff [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0)
    (hK : ∀ p : ZMod 4 × Fin h, phiW a b c (kstep p) = phiW a b c p + a)
    (hinj : Function.Injective (phiW a b c (m := h))) (p q : ZMod 4 × Fin h) :
    phiW a b c q - phiW a b c p ∈ ({a, -a, b, c} : Finset A) ↔
      (q = astep p ∨ p = astep q ∨ q = kstep p ∨ p = kstep q) := by
  have ha : ∀ x y : ZMod 4 × Fin h, phiW a b c y - phiW a b c x = a ↔ y = kstep x := by
    intro x y
    rw [sub_eq_iff_eq_add', ← hK x]
    exact hinj.eq_iff
  have hneg : ∀ (e : A) (x y : ZMod 4 × Fin h),
      phiW a b c y - phiW a b c x = -e ↔ phiW a b c x - phiW a b c y = e := by
    intro e x y; rw [← neg_sub, neg_inj]
  have hbc_iff : ∀ x y : ZMod 4 × Fin h,
      (phiW a b c y - phiW a b c x = b ∨ phiW a b c y - phiW a b c x = c) ↔
        (y = astep x ∨ x = astep y) := by
    intro x y
    refine alt_step_iff hinj astep (fun z => (z.1 - 1, z.2)) (fun z => by simp [astep])
      (fun z => by simp [astep]) (fun z => z.1.val % 2 = 0) (fun z => phiW_astep hb hc z) ?_ hb hc x y
    intro z
    simp only [astep]
    rw [val_add_one4]
    have := ZMod.val_lt z.1
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [ha, hneg, ha, ← or_assoc, hbc_iff]
  tauto

noncomputable def kIso [DecidableEq A] (hb : b + b = 0) (hc : c + c = 0) (hb0 : b ≠ 0)
    (hc0 : c ≠ 0) (hbc : b ≠ c) (hh : 0 < h) (hha : h • a = b)
    (hmin : ∀ k : ℕ, 0 < k → k < h → ∀ u : ℕ, k • a ≠ wv b c u)
    (hgen : ∀ x : A, ∃ k t : ℕ, x = k • a + wv b c t) :
    kgrid h ≃g
      OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A) where
  toEquiv := Equiv.ofBijective (phiW a b c)
    (show Function.Bijective (phiW a b c (m := h)) from
      ⟨phiW_injective hb hc hb0 hc0 hbc hmin, phiK_surjective hb hc hh hha hgen⟩)
  map_rel_iff' := by
    intro p q
    have hinj := phiW_injective (a := a) (m := h) hb hc hb0 hc0 hbc hmin
    have hK := phiK_kstep (a := a) hb hc hha
    simp only [Equiv.ofBijective_apply, OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley,
      kgrid, SimpleGraph.fromRel_adj]
    rw [phiK_step_iff hb hc hK hinj p q, phiK_step_iff hb hc hK hinj q p, hinj.ne_iff]
    constructor
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, by tauto⟩

end

theorem mobius_of_halves (hE : KleinHalf 0) (hO : KleinHalf 1) : MobiusCase := by
  intro A _ _ _ a b c ha hb hc hbc hb0 hc0 hev hbn hcon
  classical
  obtain ⟨h0, hsym, hcard⟩ := setB_facts a b c ha hb hc hbc hb0 hc0
  have hN := ord_ge_three ha
  have hh2 : 2 ≤ addOrderOf a / 2 := by omega
  have hha : (addOrderOf a / 2) • a = b := hbn.symm
  have hcH : c ∉ AddSubgroup.zmultiples a := by
    intro hm
    exact hbc ((invol_in_cyclic hm hc hc0).2.trans hbn.symm).symm
  have hmin : ∀ k : ℕ, 0 < k → k < addOrderOf a / 2 → ∀ u : ℕ, k • a ≠ wv b c u := by
    intro k hk hkn u h
    have hmem : k • a ∈ AddSubgroup.zmultiples a :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) k
    rw [← wv_mod u] at h
    rcases (show u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 2 ∨ u % 4 = 3 by omega) with hu | hu | hu | hu <;>
      rw [hu] at h
    · rw [wv_0 (show 0 % 4 = 0 by norm_num)] at h
      have := addOrderOf_le_of_nsmul_eq_zero hk h; omega
    · rw [wv_1 (show 1 % 4 = 1 by norm_num), ← hha] at h
      have := nsmul_injOn_Iio_addOrderOf (show k < addOrderOf a by omega)
        (show addOrderOf a / 2 < addOrderOf a by omega) h
      omega
    · rw [wv_2 (show 2 % 4 = 2 by norm_num)] at h
      apply hcH
      have e : c = k • a - (addOrderOf a / 2) • a := by rw [h, hha]; abel
      rw [e]
      exact sub_mem hmem (AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples a) _)
    · rw [wv_3 (show 3 % 4 = 3 by norm_num)] at h
      exact hcH (by rw [← h]; exact hmem)
  let φ := kIso hb hc hb0 hc0 hbc (by omega) hha hmin (genW_of_connected hb hc hcon)
  have h4 : ∀ v, (kgrid (addOrderOf a / 2)).degree v = 4 := by
    intro p
    have h := φ.degree_eq p
    rw [OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.cayley_degree_eq h0 hsym, hcard] at h
    rw [← h]
  rcases Nat.mod_two_eq_zero_or_one (addOrderOf a / 2) with hp | hp
  · exact HD2.of_iso φ (hE _ hh2 hp h4)
  · exact HD2.of_iso φ (hO _ hh2 hp h4)

end AlspachW15

namespace AlspachW15
open SimpleGraph

section kstep
variable {h : ℕ}

lemma kstep_top' (i : ZMod 4) (j : ℕ) (hj : j + 1 = h) :
    kstep (i, (⟨j, by omega⟩ : Fin h)) = (1 - i, ⟨0, by omega⟩) := by
  unfold kstep; rw [dif_neg (by simp only; omega)]

lemma kstep_row_ne (hh : 2 ≤ h) (p : ZMod 4 × Fin h) : (kstep p).2 ≠ p.2 := by
  obtain ⟨i, j, hj⟩ := p
  intro heq
  by_cases h1 : j + 1 < h
  · rw [kstep_of_lt i j h1] at heq
    simp only [Fin.mk.injEq] at heq
    omega
  · rw [kstep_top' i j (by omega)] at heq
    simp only [Fin.mk.injEq] at heq
    omega

lemma one_sub_ne (x : ZMod 4) : 1 - x ≠ x := by revert x; decide

lemma kstep2_ne (hh : 2 ≤ h) (p : ZMod 4 × Fin h) : kstep (kstep p) ≠ p := by
  obtain ⟨i, j, hj⟩ := p
  intro heq
  by_cases h1 : j + 1 < h
  · rw [kstep_of_lt i j h1] at heq
    by_cases h2 : j + 1 + 1 < h
    · rw [kstep_of_lt i (j + 1) h2] at heq
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      omega
    · rw [kstep_top' i (j + 1) (by omega)] at heq
      simp only [Prod.mk.injEq] at heq
      exact one_sub_ne i heq.1
  · rw [kstep_top' i j (by omega)] at heq
    rw [kstep_of_lt (1 - i) 0 (by omega)] at heq
    simp only [Prod.mk.injEq] at heq
    exact one_sub_ne i heq.1

end kstep

section sgo
variable {h : ℕ} (q : ZMod 4)

def koff (p : ZMod 4 × Fin h) : ZMod 4 := p.1 - q - ((p.2.val : ℕ) : ZMod 4)

def kv (u : ZMod 4) (j : ℕ) (hj : j < h) : ZMod 4 × Fin h := (u + q + (j : ZMod 4), ⟨j, hj⟩)

def sgo (p : ZMod 4 × Fin h) : ZMod 4 × Fin h :=
  if koff q p = 0 ∨ koff q p = 3 then (p.1 - 1, p.2) else kstep p

lemma koff_kv (u : ZMod 4) (j : ℕ) (hj : j < h) : koff q (kv (h := h) q u j hj) = u := by
  simp only [koff, kv]; ring

lemma kv_koff (p : ZMod 4 × Fin h) : kv (h := h) q (koff q p) p.2.val p.2.isLt = p := by
  refine Prod.ext ?_ rfl
  simp only [kv, koff]; ring

lemma koff_add2 (p : ZMod 4 × Fin h) : koff (q + 2) p = koff q p - 2 := by
  simp only [koff]; ring

lemma sgo_left_of {p : ZMod 4 × Fin h} (c : koff q p = 0 ∨ koff q p = 3) :
    sgo q p = (p.1 - 1, p.2) := by
  unfold sgo; rw [if_pos c]

lemma sgo_up_of {p : ZMod 4 × Fin h} (c : ¬ (koff q p = 0 ∨ koff q p = 3)) :
    sgo q p = kstep p := by
  unfold sgo; rw [if_neg c]

lemma sgo0 (j : ℕ) (hj : j < h) : sgo q (kv (h := h) q 0 j hj) = kv (h := h) q 3 j hj := by
  rw [sgo_left_of q (by rw [koff_kv]; decide)]
  refine Prod.ext ?_ rfl
  have key : ∀ a b : ZMod 4, 0 + a + b - 1 = 3 + a + b := by decide
  simp only [kv]
  exact key _ _

lemma sgo3 (j : ℕ) (hj : j < h) : sgo q (kv (h := h) q 3 j hj) = kv (h := h) q 2 j hj := by
  rw [sgo_left_of q (by rw [koff_kv]; decide)]
  refine Prod.ext ?_ rfl
  have key : ∀ a b : ZMod 4, 3 + a + b - 1 = 2 + a + b := by decide
  simp only [kv]
  exact key _ _

lemma sgo2 (j : ℕ) (hj : j + 1 < h) : sgo q (kv (h := h) q 2 j (by omega)) = kv (h := h) q 1 (j + 1) hj := by
  rw [sgo_up_of q (by rw [koff_kv]; decide)]
  simp only [kv]
  rw [kstep_of_lt _ j hj]
  refine Prod.ext ?_ rfl
  dsimp only
  push_cast; ring

lemma sgo1 (j : ℕ) (hj : j + 1 < h) : sgo q (kv (h := h) q 1 j (by omega)) = kv (h := h) q 0 (j + 1) hj := by
  rw [sgo_up_of q (by rw [koff_kv]; decide)]
  simp only [kv]
  rw [kstep_of_lt _ j hj]
  refine Prod.ext ?_ rfl
  dsimp only
  push_cast; ring

lemma sgo2top (hq : 2 * q + (h : ZMod 4) = 0) (j : ℕ) (hj : j + 1 = h) :
    sgo q (kv (h := h) q 2 j (by omega)) = kv (h := h) q 0 0 (by omega) := by
  rw [sgo_up_of q (by rw [koff_kv]; decide)]
  simp only [kv]
  rw [kstep_top' _ j hj]
  refine Prod.ext ?_ rfl
  dsimp only
  subst hj
  push_cast at hq ⊢
  linear_combination (-1 : ZMod 4) * hq

lemma sgo1top (hq : 2 * q + (h : ZMod 4) = 0) (j : ℕ) (hj : j + 1 = h) :
    sgo q (kv (h := h) q 1 j (by omega)) = kv (h := h) q 1 0 (by omega) := by
  rw [sgo_up_of q (by rw [koff_kv]; decide)]
  simp only [kv]
  rw [kstep_top' _ j hj]
  refine Prod.ext ?_ rfl
  dsimp only
  subst hj
  push_cast at hq ⊢
  linear_combination (-1 : ZMod 4) * hq

lemma kv_congr (u : ZMod 4) {j j' : ℕ} (hj : j < h) (hj' : j' < h) (e : j = j') :
    kv (h := h) q u j hj = kv (h := h) q u j' hj' := by
  subst e; rfl

lemma blk0 (j : ℕ) (hj : j + 2 < h) :
    (sgo q)^[4] (kv (h := h) q 0 j (by omega)) = kv (h := h) q 0 (j + 2) hj := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [sgo0, sgo3, sgo2 q j (by omega), sgo1 q (j + 1) (by omega)]

lemma blk1 (j : ℕ) (hj : j + 2 < h) :
    (sgo q)^[4] (kv (h := h) q 1 j (by omega)) = kv (h := h) q 1 (j + 2) hj := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [sgo1 q j (by omega), sgo0, sgo3, sgo2 q (j + 1) (by omega)]

lemma blk0top (hq : 2 * q + (h : ZMod 4) = 0) (j : ℕ) (hj : j + 2 = h) :
    (sgo q)^[4] (kv (h := h) q 0 j (by omega)) = kv (h := h) q 1 0 (by omega) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [sgo0, sgo3, sgo2 q j (by omega), sgo1top q hq (j + 1) (by omega)]

lemma blk1top (hq : 2 * q + (h : ZMod 4) = 0) (j : ℕ) (hj : j + 2 = h) :
    (sgo q)^[4] (kv (h := h) q 1 j (by omega)) = kv (h := h) q 0 0 (by omega) := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [sgo1 q j (by omega), sgo0, sgo3, sgo2top q hq (j + 1) (by omega)]

lemma orbit_from (u : ZMod 4) (hu : u = 0 ∨ u = 1) (h0 : 0 < h) :
    ∀ m (hm : 2 * m < h), (sgo q)^[4 * m] (kv (h := h) q u 0 h0) = kv (h := h) q u (2 * m) hm := by
  intro m
  induction m with
  | zero => intro hm; rfl
  | succ m ih =>
    intro hm
    rw [show 4 * (m + 1) = 4 + 4 * m by ring, Function.iterate_add_apply, ih (by omega)]
    rcases hu with rfl | rfl
    · rw [blk0 q (2 * m) (by omega)]; exact kv_congr q _ _ _ (by ring)
    · rw [blk1 q (2 * m) (by omega)]; exact kv_congr q _ _ _ (by ring)

lemma sgo_seam (hq : 2 * q + (h : ZMod 4) = 0) (hev : h % 2 = 0) (hh : 2 ≤ h) :
    (sgo q)^[2 * h] (kv (h := h) q 0 0 (by omega)) = kv (h := h) q 1 0 (by omega) ∧
      (sgo q)^[2 * h] (kv (h := h) q 1 0 (by omega)) = kv (h := h) q 0 0 (by omega) := by
  obtain ⟨H, rfl⟩ : ∃ H, h = 2 * (H + 1) := ⟨h / 2 - 1, by omega⟩
  rw [show 2 * (2 * (H + 1)) = 4 + 4 * H by ring, Function.iterate_add_apply,
    Function.iterate_add_apply, orbit_from q 0 (Or.inl rfl) _ H (by omega),
    orbit_from q 1 (Or.inr rfl) _ H (by omega)]
  exact ⟨blk0top q hq (2 * H) (by omega), blk1top q hq (2 * H) (by omega)⟩

lemma sgo_cover (hq : 2 * q + (h : ZMod 4) = 0) (hev : h % 2 = 0) (hh : 2 ≤ h)
    (u : ZMod 4) (j : ℕ) (hj : j < h) :
    ∃ k, (sgo q)^[k] (kv (h := h) q 0 0 (by omega)) = kv (h := h) q u j hj := by
  have hS := (sgo_seam q hq hev hh).1
  have hcases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' j
  · have hL := orbit_from q 0 (Or.inl rfl) (by omega) m hj
    have hR : (sgo q)^[4 * m + 2 * h] (kv (h := h) q 0 0 (by omega)) = kv (h := h) q 1 (2 * m) hj := by
      rw [Function.iterate_add_apply, hS, orbit_from q 1 (Or.inr rfl) (by omega) m hj]
    rcases hcases u with rfl | rfl | rfl | rfl
    · exact ⟨4 * m, hL⟩
    · exact ⟨4 * m + 2 * h, hR⟩
    · refine ⟨4 * m + 2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hL, sgo0, sgo3]
    · refine ⟨4 * m + 1, ?_⟩
      rw [Function.iterate_succ_apply', hL, sgo0]
  · have hL := orbit_from (h := h) q 0 (Or.inl rfl) (by omega : 0 < h) m (by omega : 2 * m < h)
    have hR : (sgo q)^[4 * m + 2 * h] (kv (h := h) q 0 0 (by omega)) = kv (h := h) q 1 (2 * m) (by omega) := by
      rw [Function.iterate_add_apply, hS, orbit_from (h := h) q 1 (Or.inr rfl) (by omega : 0 < h) m (by omega : 2 * m < h)]
    rcases hcases u with rfl | rfl | rfl | rfl
    · refine ⟨4 * m + 2 * h + 1, ?_⟩
      rw [Function.iterate_succ_apply', hR, sgo1 q (2 * m) hj]
    · refine ⟨4 * m + 3, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        hL, sgo0, sgo3, sgo2 q (2 * m) hj]
    · refine ⟨4 * m + 2 * h + 3, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        hR, sgo1 q (2 * m) hj, sgo0, sgo3]
    · refine ⟨4 * m + 2 * h + 2, ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hR, sgo1 q (2 * m) hj, sgo0]

lemma orbit_all {V : Type} (f : V → V) (x0 : V) (N : ℕ) (hN0 : 0 < N) (hN : f^[N] x0 = x0)
    (hcov : ∀ y, ∃ k, f^[k] x0 = y) : ∀ x y, ∃ k, f^[k] x = y := by
  intro x y
  obtain ⟨a, rfl⟩ := hcov x
  obtain ⟨b, rfl⟩ := hcov y
  obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
  have hNa : ∀ t, f^[(N' + 1) * t] x0 = x0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [Nat.mul_succ, Function.iterate_add_apply, hN, ih]
  refine ⟨b + N' * a, ?_⟩
  rw [← Function.iterate_add_apply, show b + N' * a + a = b + (N' + 1) * a by ring,
    Function.iterate_add_apply, hNa]

lemma sgo_props (hq : 2 * q + (h : ZMod 4) = 0) (hev : h % 2 = 0) (hh : 2 ≤ h) :
    Function.Bijective (sgo (h := h) q) ∧ ∀ x y, ∃ k, (sgo (h := h) q)^[k] x = y := by
  have hS := sgo_seam q hq hev hh
  have hfull : (sgo q)^[4 * h] (kv (h := h) q 0 0 (by omega)) = kv (h := h) q 0 0 (by omega) := by
    rw [show 4 * h = 2 * h + 2 * h by ring, Function.iterate_add_apply, hS.1, hS.2]
  have hcov : ∀ y, ∃ k, (sgo q)^[k] (kv (h := h) q 0 0 (by omega)) = y := by
    intro y
    obtain ⟨k, hk⟩ := sgo_cover q hq hev hh (koff q y) y.2.val y.2.isLt
    exact ⟨k, hk.trans (kv_koff q y)⟩
  have horb := orbit_all (sgo q) _ (4 * h) (by omega) hfull hcov
  refine ⟨Finite.surjective_iff_bijective.1 ?_, horb⟩
  intro y
  obtain ⟨k, hk⟩ := horb (sgo q (kv (h := h) q 0 0 (by omega))) y
  exact ⟨(sgo q)^[k] (kv (h := h) q 0 0 (by omega)), by
    rw [← Function.iterate_succ_apply' (sgo q) k, Function.iterate_succ_apply, hk]⟩

lemma sgo_adj (hh : 2 ≤ h) (p : ZMod 4 × Fin h) : (kgrid h).Adj p (sgo q p) := by
  have key1 : ∀ x : ZMod 4, x - 1 ≠ x := by decide
  rw [kgrid, SimpleGraph.fromRel_adj]
  by_cases c : koff q p = 0 ∨ koff q p = 3
  · rw [sgo_left_of q c]
    obtain ⟨i, j⟩ := p
    refine ⟨fun heq => key1 i (congrArg Prod.fst heq).symm, Or.inr (Or.inl ?_)⟩
    simp [astep]
  · rw [sgo_up_of q c]
    exact ⟨fun heq => kstep_row_ne hh p (by rw [← heq]), Or.inl (Or.inr rfl)⟩

lemma sgo_ne (hh : 2 ≤ h) (x : ZMod 4 × Fin h) : sgo q x ≠ sgo (q + 2) x := by
  have key : ∀ u : ZMod 4, ((u = 0 ∨ u = 3) ↔ ¬ (u - 2 = 0 ∨ u - 2 = 3)) := by decide
  intro h2
  by_cases c : koff q x = 0 ∨ koff q x = 3
  · rw [sgo_left_of q c, sgo_up_of (q + 2) (by rw [koff_add2]; exact (key _).1 c)] at h2
    exact kstep_row_ne hh x (congrArg Prod.snd h2).symm
  · rw [sgo_up_of q c, sgo_left_of (q + 2) (by
      rw [koff_add2]; by_contra c'; exact c ((key _).2 c'))] at h2
    have e := congrArg Prod.snd h2
    exact kstep_row_ne hh x e

lemma sgo_ne2 (hh : 2 ≤ h) (y : ZMod 4 × Fin h) : sgo q (sgo (q + 2) y) ≠ y := by
  have key2 : ∀ x : ZMod 4, x - 1 - 1 ≠ x := by decide
  intro h2
  by_cases c : koff (q + 2) y = 0 ∨ koff (q + 2) y = 3
  · rw [sgo_left_of (q + 2) c] at h2
    by_cases c' : koff q (y.1 - 1, y.2) = 0 ∨ koff q (y.1 - 1, y.2) = 3
    · rw [sgo_left_of q c'] at h2
      exact key2 y.1 (congrArg Prod.fst h2)
    · rw [sgo_up_of q c'] at h2
      have e := congrArg Prod.snd h2
      exact kstep_row_ne hh _ e
  · rw [sgo_up_of (q + 2) c] at h2
    by_cases c' : koff q (kstep y) = 0 ∨ koff q (kstep y) = 3
    · rw [sgo_left_of q c'] at h2
      have e := congrArg Prod.snd h2
      exact kstep_row_ne hh y e
    · rw [sgo_up_of q c'] at h2
      exact kstep2_ne hh y h2

lemma sgo_dis (hh : 2 ≤ h) (x y : ZMod 4 × Fin h) : s(x, sgo q x) ≠ s(y, sgo (q + 2) y) := by
  rw [Ne, Sym2.eq_iff]
  rintro (⟨rfl, h2⟩ | ⟨rfl, h2⟩)
  · exact sgo_ne q hh _ h2
  · exact sgo_ne2 q hh _ h2

lemma sgo_cov (x y : ZMod 4 × Fin h) (hxy : (kgrid h).Adj x y) :
    (∃ z, s(x, y) = s(z, sgo q z)) ∨ (∃ z, s(x, y) = s(z, sgo (q + 2) z)) := by
  have key : ∀ u : ZMod 4, ((u = 0 ∨ u = 3) ↔ ¬ (u - 2 = 0 ∨ u - 2 = 3)) := by decide
  have hk : ∀ p : ZMod 4 × Fin h, sgo q p = kstep p ∨ sgo (q + 2) p = kstep p := by
    intro p
    by_cases c : koff q p = 0 ∨ koff q p = 3
    · right; apply sgo_up_of; rw [koff_add2]; exact (key _).1 c
    · left; exact sgo_up_of q c
  have ha : ∀ p : ZMod 4 × Fin h, sgo q (astep p) = p ∨ sgo (q + 2) (astep p) = p := by
    intro p
    have hl : ((astep p).1 - 1, (astep p).2) = p := by obtain ⟨i, j⟩ := p; simp [astep]
    by_cases c : koff q (astep p) = 0 ∨ koff q (astep p) = 3
    · left; rw [sgo_left_of q c, hl]
    · right
      rw [sgo_left_of (q + 2) (by rw [koff_add2]; by_contra c'; exact c ((key _).2 c')), hl]
  rw [kgrid, SimpleGraph.fromRel_adj] at hxy
  obtain ⟨_, (h1 | h1) | (h1 | h1)⟩ := hxy
  · subst h1
    rcases ha x with h2 | h2
    · exact Or.inl ⟨astep x, by rw [h2, Sym2.eq_swap]⟩
    · exact Or.inr ⟨astep x, by rw [h2, Sym2.eq_swap]⟩
  · subst h1
    rcases hk x with h2 | h2
    · exact Or.inl ⟨x, by rw [h2]⟩
    · exact Or.inr ⟨x, by rw [h2]⟩
  · subst h1
    rcases ha y with h2 | h2
    · exact Or.inl ⟨astep y, by rw [h2]⟩
    · exact Or.inr ⟨astep y, by rw [h2]⟩
  · subst h1
    rcases hk y with h2 | h2
    · exact Or.inl ⟨y, by rw [h2, Sym2.eq_swap]⟩
    · exact Or.inr ⟨y, by rw [h2, Sym2.eq_swap]⟩

end sgo

theorem kleinEven : KleinHalf 0 := by
  intro h _ hh2 hpar _
  have h4 : (4 : ZMod 4) = 0 := by decide
  obtain ⟨H, hH⟩ : ∃ H, h = 2 * H := ⟨h / 2, by omega⟩
  have hq1 : 2 * (-(H : ZMod 4)) + (h : ZMod 4) = 0 := by rw [hH]; push_cast; ring
  have hq2 : 2 * (-(H : ZMod 4) + 2) + (h : ZMod 4) = 0 := by
    linear_combination hq1 + h4
  obtain ⟨b1, o1⟩ := sgo_props (-(H : ZMod 4)) hq1 hpar hh2
  obtain ⟨b2, o2⟩ := sgo_props (-(H : ZMod 4) + 2) hq2 hpar hh2
  refine decomp_of_two_perms (kgrid h) (Equiv.ofBijective _ b1) (Equiv.ofBijective _ b2)
    (by rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega)
    (sgo_adj _ hh2) (sgo_adj _ hh2) ?_ ?_ (sgo_dis (-(H : ZMod 4)) hh2) (sgo_cov (-(H : ZMod 4)))
  · intro x y
    obtain ⟨k, hk⟩ := o1 x y
    exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩
  · intro x y
    obtain ⟨k, hk⟩ := o2 x y
    exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma dfacts (A d : ZMod 4) (hd : d = 1 ∨ d = -1) :
    A - d ≠ A ∧ A + d ≠ A ∧ A + d ≠ A - d ∧ A + 2 * d ≠ A ∧ A + 2 * d ≠ A - d ∧
      A + d + d ≠ A ∧ A + 2 * d + d ≠ A ∧ A + d + d ≠ A - d ∧ A + d + d = A + 2 * d ∧
        A + 2 * d + d = A - d := by
  revert A d; decide

lemma cover4 (A d i : ZMod 4) (hd : d = 1 ∨ d = -1) :
    i = A - d ∨ i = A ∨ i = A + d ∨ i = A + 2 * d := by
  revert A d i; decide

lemma orbit_bij {V : Type} [Finite V] (f : V → V) (horb : ∀ x y, ∃ k, f^[k] x = y) :
    Function.Bijective f := by
  refine Finite.surjective_iff_bijective.1 ?_
  intro y
  obtain ⟨k, hk⟩ := horb (f y) y
  exact ⟨f^[k] y, by rw [← Function.iterate_succ_apply' f k, Function.iterate_succ_apply, hk]⟩

lemma iter_chain {V : Type} (f : V → V) {a b : ℕ} {x y z : V} (h1 : f^[b] x = y)
    (h2 : f^[a] y = z) : f^[a + b] x = z := by
  rw [Function.iterate_add_apply, h1, h2]

section oddgrid
variable {h : ℕ}

lemma kstep_val (p : ZMod 4 × Fin h) : (kstep p).2.val = p.2.val + 1 ∨ (kstep p).2.val = 0 := by
  unfold kstep; split_ifs <;> simp

lemma sgo_val (q : ZMod 4) (p : ZMod 4 × Fin h) :
    (sgo q p).2.val = p.2.val ∨ (sgo q p).2.val = p.2.val + 1 ∨ (sgo q p).2.val = 0 := by
  by_cases c : koff q p = 0 ∨ koff q p = 3
  · rw [sgo_left_of q c]; left; rfl
  · rw [sgo_up_of q c]; rcases kstep_val p with e | e
    · exact Or.inr (Or.inl e)
    · exact Or.inr (Or.inr e)

lemma sgo_row_ge2 (q : ZMod 4) (x : ZMod 4 × Fin h) (hx : 2 ≤ x.2.val) :
    2 ≤ (sgo q x).2.val ∨ (sgo q x).2.val = 0 := by
  rcases sgo_val q x with e | e | e <;> omega

lemma hadj_h (i : ZMod 4) (j : Fin h) (e : ZMod 4) (he : e = 1 ∨ e = -1) :
    (kgrid h).Adj (i, j) (i + e, j) := by
  have k1 : ∀ i e : ZMod 4, (e = 1 ∨ e = -1) → i ≠ i + e := by decide
  rw [kgrid, SimpleGraph.fromRel_adj]
  refine ⟨fun heq => k1 i e he (congrArg Prod.fst heq), ?_⟩
  rcases he with rfl | rfl
  · exact Or.inl (Or.inl rfl)
  · refine Or.inr (Or.inl ?_)
    show (i, j) = (i + -1 + 1, j)
    rw [neg_add_cancel_right]

lemma kadj (hh : 2 ≤ h) (p : ZMod 4 × Fin h) : (kgrid h).Adj p (kstep p) := by
  rw [kgrid, SimpleGraph.fromRel_adj]
  exact ⟨fun heq => kstep_row_ne hh p (by rw [← heq]), Or.inl (Or.inr rfl)⟩

def kmu (q : ZMod 4) (p : ZMod 4 × Fin h) : ℕ := 4 * (h - p.2.val) + (koff q p - 1).val

lemma kmu_lt (q : ZMod 4) (p : ZMod 4 × Fin h) (hne : (sgo q p).2.val ≠ 0) :
    kmu q (sgo q p) < kmu q p := by
  by_cases c : koff q p = 0 ∨ koff q p = 3
  · rw [sgo_left_of q c]
    unfold kmu
    have e : koff q (p.1 - 1, p.2) = koff q p - 1 := by simp only [koff]; ring
    rw [e]
    have key : ∀ u : ZMod 4, (u = 0 ∨ u = 3) → (u - 1 - 1).val < (u - 1).val := by decide
    have := key _ c
    dsimp only
    omega
  · rw [sgo_up_of q c] at hne ⊢
    obtain ⟨i, j, hj⟩ := p
    by_cases h1 : j + 1 < h
    · rw [kstep_of_lt i j h1]
      unfold kmu
      have e : koff q (i, (⟨j + 1, h1⟩ : Fin h)) = koff q (i, ⟨j, hj⟩) - 1 := by
        simp only [koff]; push_cast; ring
      rw [e]
      have b1 := ZMod.val_lt (koff q (i, ⟨j, hj⟩) - 1 - 1)
      dsimp only
      omega
    · rw [kstep_top' i j (by omega)] at hne
      exact absurd rfl hne

lemma reach_row0 (q : ZMod 4) (G' : SimpleGraph (ZMod 4 × Fin h))
    (hadj : ∀ x : ZMod 4 × Fin h, 2 ≤ x.2.val → G'.Adj x (sgo q x)) :
    ∀ x : ZMod 4 × Fin h, 2 ≤ x.2.val → ∃ y : ZMod 4 × Fin h, y.2.val = 0 ∧ G'.Reachable x y := by
  suffices H : ∀ n, ∀ x : ZMod 4 × Fin h, kmu q x < n → 2 ≤ x.2.val →
      ∃ y : ZMod 4 × Fin h, y.2.val = 0 ∧ G'.Reachable x y from
    fun x hx => H _ x (Nat.lt_succ_self _) hx
  intro n
  induction n with
  | zero => intro x hlt; omega
  | succ n ih =>
    intro x hlt hx
    rcases sgo_row_ge2 q x hx with h2 | h0
    · have hl := kmu_lt q x (by omega)
      obtain ⟨y, hy, hr⟩ := ih (sgo q x) (by omega) h2
      exact ⟨y, hy, (hadj x hx).reachable.trans hr⟩
    · exact ⟨sgo q x, h0, (hadj x hx).reachable⟩

end oddgrid

section sod
variable {h : ℕ} (A d : ZMod 4)

def sod (p : ZMod 4 × Fin h) : ZMod 4 × Fin h :=
  if p.2.val = 0 then (if p.1 = A then (A + d, p.2) else kstep p)
  else if p.2.val = 1 then
    (if p.1 = A - d then (A, p.2)
      else if p.1 = A then (A, ⟨0, lt_of_le_of_lt (Nat.zero_le _) p.2.isLt⟩) else kstep p)
  else sgo 0 p

lemma sod_row0 (p : ZMod 4 × Fin h) (hp : p.2.val = 0) :
    sod A d p = if p.1 = A then (A + d, p.2) else kstep p := by
  unfold sod; rw [if_pos hp]

lemma sod_row1 (p : ZMod 4 × Fin h) (hp : p.2.val = 1) :
    sod A d p = if p.1 = A - d then (A, p.2)
      else if p.1 = A then (A, ⟨0, lt_of_le_of_lt (Nat.zero_le _) p.2.isLt⟩) else kstep p := by
  unfold sod; rw [if_neg (by omega), if_pos hp]

lemma sod_hi (p : ZMod 4 × Fin h) (hp : 2 ≤ p.2.val) : sod A d p = sgo 0 p := by
  unfold sod; rw [if_neg (by omega), if_neg (by omega)]

lemma g0A (hj : 0 < h) : sod A d (A, (⟨0, hj⟩ : Fin h)) = (A + d, ⟨0, hj⟩) := by
  rw [sod_row0 A d (A, ⟨0, hj⟩) rfl, if_pos rfl]

lemma g0o {i : ZMod 4} (hi : i ≠ A) (hj : 1 < h) :
    sod A d (i, (⟨0, by omega⟩ : Fin h)) = (i, ⟨1, hj⟩) := by
  rw [sod_row0 A d (i, ⟨0, by omega⟩) rfl, if_neg hi, kstep_of_lt i 0 hj]

lemma g1a (hj : 1 < h) : sod A d (A - d, (⟨1, hj⟩ : Fin h)) = (A, ⟨1, hj⟩) := by
  rw [sod_row1 A d (A - d, ⟨1, hj⟩) rfl, if_pos rfl]

lemma g1A (hne : A ≠ A - d) (hj : 1 < h) :
    sod A d (A, (⟨1, hj⟩ : Fin h)) = (A, ⟨0, by omega⟩) := by
  rw [sod_row1 A d (A, ⟨1, hj⟩) rfl, if_neg hne, if_pos rfl]

lemma g1o {i : ZMod 4} (h1 : i ≠ A - d) (h2 : i ≠ A) (hj : 2 < h) :
    sod A d (i, (⟨1, by omega⟩ : Fin h)) = (i, ⟨2, hj⟩) := by
  rw [sod_row1 A d (i, ⟨1, by omega⟩) rfl, if_neg h1, if_neg h2, kstep_of_lt i 1 hj]

lemma s_kv (u : ZMod 4) (j : ℕ) (hj : j < h) (h2 : 2 ≤ j) :
    sod A d (kv (h := h) 0 u j hj) = sgo 0 (kv (h := h) 0 u j hj) :=
  sod_hi A d _ h2

lemma zig (hd : d = 1 ∨ d = -1) (h3 : 3 ≤ h) :
    (sod A d)^[6] (A - d, (⟨0, by omega⟩ : Fin h)) = (A + d, ⟨2, by omega⟩) := by
  obtain ⟨f1, f2, f3, -, -⟩ := dfacts A d hd
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_zero_apply]
  rw [g0o A d f1 (by omega), g1a A d (by omega), g1A A d (Ne.symm f1) (by omega), g0A A d (by omega),
    g0o A d f2 (by omega), g1o A d f3 f2 (by omega)]

lemma short (hd : d = 1 ∨ d = -1) (h3 : 3 ≤ h) :
    (sod A d)^[2] (A + 2 * d, (⟨0, by omega⟩ : Fin h)) = (A + 2 * d, ⟨2, by omega⟩) := by
  obtain ⟨-, -, -, f4, f5, -⟩ := dfacts A d hd
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [g0o A d f4 (by omega), g1o A d f5 f4 (by omega)]

lemma oblk0 (j : ℕ) (h2 : 2 ≤ j) (hj : j + 2 < h) :
    (sod A d)^[4] (kv (h := h) 0 0 j (by omega)) = kv (h := h) 0 0 (j + 2) hj := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_kv A d 0 j _ h2, sgo0, s_kv A d 3 j _ h2, sgo3, s_kv A d 2 j _ h2, sgo2 0 j (by omega),
    s_kv A d 1 (j + 1) _ (by omega), sgo1 0 (j + 1) (by omega)]

lemma oblk1 (j : ℕ) (h2 : 2 ≤ j) (hj : j + 2 < h) :
    (sod A d)^[4] (kv (h := h) 0 1 j (by omega)) = kv (h := h) 0 1 (j + 2) hj := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_kv A d 1 j _ h2, sgo1 0 j (by omega), s_kv A d 0 (j + 1) _ (by omega), sgo0,
    s_kv A d 3 (j + 1) _ (by omega), sgo3, s_kv A d 2 (j + 1) _ (by omega), sgo2 0 (j + 1) (by omega)]

lemma ofrom (u : ZMod 4) (hu : u = 0 ∨ u = 1) (h3 : 3 ≤ h) :
    ∀ m (hm : 2 + 2 * m < h), (sod A d)^[4 * m] (kv (h := h) 0 u 2 (by omega)) =
      kv (h := h) 0 u (2 + 2 * m) hm := by
  intro m
  induction m with
  | zero => intro hm; rfl
  | succ m ih =>
    intro hm
    rw [show 4 * (m + 1) = 4 + 4 * m by ring, Function.iterate_add_apply, ih (by omega)]
    rcases hu with rfl | rfl
    · rw [oblk0 A d (2 + 2 * m) (by omega) (by omega)]; exact kv_congr 0 _ _ _ (by ring)
    · rw [oblk1 A d (2 + 2 * m) (by omega) (by omega)]; exact kv_congr 0 _ _ _ (by ring)

lemma lapL (M : ℕ) (hM : h = 2 * M + 3) :
    (sod A d)^[4 * M + 3] (kv (h := h) 0 0 2 (by omega)) = (-(h : ZMod 4), ⟨0, by omega⟩) := by
  rw [show 4 * M + 3 = 3 + 4 * M by ring, Function.iterate_add_apply,
    ofrom A d 0 (Or.inl rfl) (by omega) M (by omega)]
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
    Function.iterate_zero_apply, s_kv A d 0 _ _ (by omega), sgo0, s_kv A d 3 _ _ (by omega), sgo3,
    s_kv A d 2 _ _ (by omega), sgo_up_of 0 (by rw [koff_kv]; decide)]
  simp only [kv]
  rw [kstep_top' _ (2 + 2 * M) (by omega)]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [hM]; push_cast; ring

lemma lapR (M : ℕ) (hM : h = 2 * M + 3) :
    (sod A d)^[4 * M + 1] (kv (h := h) 0 1 2 (by omega)) = (1 - (h : ZMod 4), ⟨0, by omega⟩) := by
  rw [show 4 * M + 1 = 1 + 4 * M by ring, Function.iterate_add_apply,
    ofrom A d 1 (Or.inr rfl) (by omega) M (by omega)]
  rw [Function.iterate_one, s_kv A d 1 _ _ (by omega), sgo_up_of 0 (by rw [koff_kv]; decide)]
  simp only [kv]
  rw [kstep_top' _ (2 + 2 * M) (by omega)]
  refine Prod.ext ?_ rfl
  dsimp only
  rw [hM]; push_cast; ring

lemma sod_cover (hd : d = 1 ∨ d = -1) (h3 : 3 ≤ h) (x0 : ZMod 4 × Fin h)
    (hP : ∃ k, (sod A d)^[k] x0 = (A - d, ⟨0, by omega⟩))
    (hQ : ∃ k, (sod A d)^[k] x0 = (A + 2 * d, ⟨0, by omega⟩))
    (hL : ∃ k, (sod A d)^[k] x0 = kv (h := h) 0 0 2 (by omega))
    (hR : ∃ k, (sod A d)^[k] x0 = kv (h := h) 0 1 2 (by omega)) :
    ∀ y, ∃ k, (sod A d)^[k] x0 = y := by
  have step : ∀ y, (∃ k, (sod A d)^[k] x0 = y) → ∃ k, (sod A d)^[k] x0 = sod A d y :=
    fun y ⟨k, hk⟩ => ⟨k + 1, by rw [Function.iterate_succ_apply', hk]⟩
  have iter : ∀ y n, (∃ k, (sod A d)^[k] x0 = y) → ∃ k, (sod A d)^[k] x0 = (sod A d)^[n] y :=
    fun y n ⟨k, hk⟩ => ⟨n + k, by rw [Function.iterate_add_apply, hk]⟩
  obtain ⟨f1, f2, f3, f4, f5, -⟩ := dfacts A d hd
  have hcases : ∀ x : ZMod 4, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by decide
  have a1 := step _ hP
  rw [g0o A d f1 (by omega)] at a1
  have a2 := step _ a1
  rw [g1a A d (by omega)] at a2
  have a3 := step _ a2
  rw [g1A A d (Ne.symm f1) (by omega)] at a3
  have a4 := step _ a3
  rw [g0A A d (by omega)] at a4
  have a5 := step _ a4
  rw [g0o A d f2 (by omega)] at a5
  have b1 := step _ hQ
  rw [g0o A d f4 (by omega)] at b1
  have r01 : ∀ i, (∃ k, (sod A d)^[k] x0 = (i, (⟨0, by omega⟩ : Fin h))) ∧
      (∃ k, (sod A d)^[k] x0 = (i, (⟨1, by omega⟩ : Fin h))) := by
    intro i
    rcases cover4 A d i hd with rfl | rfl | rfl | rfl
    · exact ⟨hP, a1⟩
    · exact ⟨a3, a2⟩
    · exact ⟨a4, a5⟩
    · exact ⟨hQ, b1⟩
  have ev : ∀ m (hm : 2 + 2 * m < h) u, ∃ k, (sod A d)^[k] x0 = kv (h := h) 0 u (2 + 2 * m) hm := by
    intro m hm u
    have c0 := iter _ (4 * m) hL
    rw [ofrom A d 0 (Or.inl rfl) h3 m hm] at c0
    have c1 := iter _ (4 * m) hR
    rw [ofrom A d 1 (Or.inr rfl) h3 m hm] at c1
    have c3 := step _ c0
    rw [s_kv A d 0 _ _ (by omega), sgo0] at c3
    have c2 := step _ c3
    rw [s_kv A d 3 _ _ (by omega), sgo3] at c2
    rcases hcases u with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  have od : ∀ m (hm : 2 + 2 * m + 1 < h) u,
      ∃ k, (sod A d)^[k] x0 = kv (h := h) 0 u (2 + 2 * m + 1) hm := by
    intro m hm u
    have e := ev m (by omega)
    have c1 := step _ (e 2)
    rw [s_kv A d 2 _ _ (by omega), sgo2 0 (2 + 2 * m) hm] at c1
    have c0 := step _ (e 1)
    rw [s_kv A d 1 _ _ (by omega), sgo1 0 (2 + 2 * m) hm] at c0
    have c3 := step _ c0
    rw [s_kv A d 0 _ _ (by omega), sgo0] at c3
    have c2 := step _ c3
    rw [s_kv A d 3 _ _ (by omega), sgo3] at c2
    rcases hcases u with rfl | rfl | rfl | rfl
    · exact c0
    · exact c1
    · exact c2
    · exact c3
  intro y
  rcases Nat.lt_or_ge y.2.val 2 with hlt | hge
  · rcases Nat.lt_or_ge y.2.val 1 with h0 | h1
    · have ey : y = (y.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext (by simp only; omega))
      rw [ey]; exact (r01 y.1).1
    · have ey : y = (y.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext (by simp only; omega))
      rw [ey]; exact (r01 y.1).2
  · obtain ⟨m, hm | hm⟩ : ∃ m, y.2.val = 2 + 2 * m ∨ y.2.val = 2 + 2 * m + 1 :=
      ⟨(y.2.val - 2) / 2, by omega⟩
    · have := ev m (by have := y.2.isLt; omega) (koff 0 y)
      rw [kv_congr 0 _ _ y.2.isLt hm.symm, kv_koff] at this
      exact this
    · have := od m (by have := y.2.isLt; omega) (koff 0 y)
      rw [kv_congr 0 _ _ y.2.isLt hm.symm, kv_koff] at this
      exact this

lemma sod_props (hd : d = 1 ∨ d = -1) (M : ℕ) (hM : h = 2 * M + 3)
    (hc : (A = 1 ∧ d = 1 ∧ (h : ZMod 4) = 1) ∨ (A = 0 ∧ d = -1 ∧ (h : ZMod 4) = 3)) :
    Function.Bijective (sod (h := h) A d) ∧ ∀ x y, ∃ k, (sod (h := h) A d)^[k] x = y := by
  have h3 : 3 ≤ h := by omega
  have hL := lapL A d M hM
  have hR := lapR A d M hM
  have hz := zig A d hd h3
  have hs := short A d hd h3
  have k02 : kv (h := h) 0 0 2 (by omega) = (2, ⟨2, by omega⟩) := by
    refine Prod.ext ?_ rfl
    show (0 : ZMod 4) + 0 + ((2 : ℕ) : ZMod 4) = 2
    norm_num
  have k12 : kv (h := h) 0 1 2 (by omega) = (3, ⟨2, by omega⟩) := by
    refine Prod.ext ?_ rfl
    show (1 : ZMod 4) + 0 + ((2 : ℕ) : ZMod 4) = 3
    norm_num
  have key : ∃ x0 : ZMod 4 × Fin h, (sod A d)^[4 * h] x0 = x0 ∧
      (∃ k, (sod A d)^[k] x0 = (A - d, ⟨0, by omega⟩)) ∧
      (∃ k, (sod A d)^[k] x0 = (A + 2 * d, ⟨0, by omega⟩)) ∧
      (∃ k, (sod A d)^[k] x0 = kv (h := h) 0 0 2 (by omega)) ∧
      (∃ k, (sod A d)^[k] x0 = kv (h := h) 0 1 2 (by omega)) := by
    rcases hc with ⟨rfl, rfl, hh⟩ | ⟨rfl, rfl, hh⟩
    · have zP : (sod 1 1)^[6] ((1 : ZMod 4) - 1, (⟨0, by omega⟩ : Fin h)) =
          kv (h := h) 0 0 2 (by omega) := by
        rw [hz, k02]; exact Prod.ext (by dsimp only; decide) rfl
      have lQ : (sod 1 1)^[4 * M + 3] (kv (h := h) 0 0 2 (by omega)) =
          ((1 : ZMod 4) + 2 * 1, (⟨0, by omega⟩ : Fin h)) := by
        rw [hL]; exact Prod.ext (by dsimp only; rw [hh]; decide) rfl
      have sR : (sod 1 1)^[2] ((1 : ZMod 4) + 2 * 1, (⟨0, by omega⟩ : Fin h)) =
          kv (h := h) 0 1 2 (by omega) := by
        rw [hs, k12]; exact Prod.ext (by dsimp only; decide) rfl
      have rP : (sod 1 1)^[4 * M + 1] (kv (h := h) 0 1 2 (by omega)) =
          ((1 : ZMod 4) - 1, (⟨0, by omega⟩ : Fin h)) := by
        rw [hR]; exact Prod.ext (by dsimp only; rw [hh]) rfl
      have per := iter_chain _ (iter_chain _ (iter_chain _ zP lQ) sR) rP
      rw [show 4 * M + 1 + (2 + (4 * M + 3 + 6)) = 4 * h by omega] at per
      exact ⟨_, per, ⟨0, rfl⟩, ⟨_, iter_chain _ zP lQ⟩, ⟨_, zP⟩,
        ⟨_, iter_chain _ (iter_chain _ zP lQ) sR⟩⟩
    · have sL : (sod 0 (-1))^[2] ((0 : ZMod 4) + 2 * -1, (⟨0, by omega⟩ : Fin h)) =
          kv (h := h) 0 0 2 (by omega) := by
        rw [hs, k02]; exact Prod.ext (by dsimp only; decide) rfl
      have lP : (sod 0 (-1))^[4 * M + 3] (kv (h := h) 0 0 2 (by omega)) =
          ((0 : ZMod 4) - -1, (⟨0, by omega⟩ : Fin h)) := by
        rw [hL]; exact Prod.ext (by dsimp only; rw [hh]; decide) rfl
      have zR : (sod 0 (-1))^[6] ((0 : ZMod 4) - -1, (⟨0, by omega⟩ : Fin h)) =
          kv (h := h) 0 1 2 (by omega) := by
        rw [hz, k12]; exact Prod.ext (by dsimp only; decide) rfl
      have rQ : (sod 0 (-1))^[4 * M + 1] (kv (h := h) 0 1 2 (by omega)) =
          ((0 : ZMod 4) + 2 * -1, (⟨0, by omega⟩ : Fin h)) := by
        rw [hR]; exact Prod.ext (by dsimp only; rw [hh]; decide) rfl
      have per := iter_chain _ (iter_chain _ (iter_chain _ sL lP) zR) rQ
      rw [show 4 * M + 1 + (6 + (4 * M + 3 + 2)) = 4 * h by omega] at per
      exact ⟨_, per, ⟨_, iter_chain _ sL lP⟩, ⟨0, rfl⟩, ⟨_, sL⟩,
        ⟨_, iter_chain _ (iter_chain _ sL lP) zR⟩⟩
  obtain ⟨x0, hper, hP, hQ, hL', hR'⟩ := key
  have hcov := sod_cover A d hd h3 x0 hP hQ hL' hR'
  have horb := orbit_all (sod A d) x0 (4 * h) (by omega) hper hcov
  exact ⟨orbit_bij _ horb, horb⟩

lemma sod_adj (hd : d = 1 ∨ d = -1) (hh : 2 ≤ h) (p : ZMod 4 × Fin h) :
    (kgrid h).Adj p (sod A d p) := by
  by_cases r0 : p.2.val = 0
  · rw [sod_row0 A d p r0]
    split_ifs with hA
    · obtain ⟨i, j⟩ := p
      dsimp only at hA ⊢
      rw [← hA]
      exact hadj_h i j d hd
    · exact kadj hh p
  · by_cases r1 : p.2.val = 1
    · rw [sod_row1 A d p r1]
      split_ifs with c1 c2
      · obtain ⟨i, j⟩ := p
        dsimp only at c1 ⊢
        rw [c1]
        have := hadj_h (A - d) j d hd
        rwa [sub_add_cancel] at this
      · obtain ⟨i, ⟨jv, hjv⟩⟩ := p
        dsimp only at c2 r1 ⊢
        subst r1
        rw [c2]
        have := kadj hh (A, (⟨0, by omega⟩ : Fin h))
        rw [kstep_of_lt A 0 hjv] at this
        exact this.symm
      · exact kadj hh p
    · rw [sod_hi A d p (by omega)]
      exact sgo_adj 0 hh p

lemma sod_row0_le (p : ZMod 4 × Fin h) (hp : p.2.val = 0) : (sod A d p).2.val ≤ 1 := by
  rw [sod_row0 A d p hp]
  split_ifs
  · dsimp only; omega
  · rcases kstep_val p with e | e <;> omega

lemma gf (hb : Function.Bijective (sod (h := h) A d)) (x y : ZMod 4 × Fin h)
    (hG : (kgrid h).Adj x y) (h1 : sod A d x ≠ y) (h2 : sod A d y ≠ x) :
    (kgrid h \ permGraph (Equiv.ofBijective _ hb)).Adj x y := by
  rw [SimpleGraph.sdiff_adj, permGraph_adj]
  exact ⟨hG, fun ⟨_, hh⟩ => hh.elim (fun e => h1 e.symm) (fun e => h2 e.symm)⟩

lemma sod_r0_ne (c x : ZMod 4) (hcx : c = A → A + d ≠ x) (h1 : 1 < h) :
    sod A d (c, (⟨0, by omega⟩ : Fin h)) ≠ (x, ⟨0, by omega⟩) := by
  rw [sod_row0 A d (c, ⟨0, by omega⟩) rfl]
  split_ifs with hc
  · intro e; exact hcx hc (congrArg Prod.fst e)
  · rw [kstep_of_lt c 0 h1]
    intro e
    have := congrArg (fun p : ZMod 4 × Fin h => p.2.val) e
    simp at this

lemma sod_r1_ne (x y : ZMod 4) (hxy : x = A - d → A ≠ y) (h2 : 2 < h) :
    sod A d (x, (⟨1, by omega⟩ : Fin h)) ≠ (y, ⟨1, by omega⟩) := by
  rw [sod_row1 A d (x, ⟨1, by omega⟩) rfl]
  split_ifs with c1 c2
  · intro e; exact hxy c1 (congrArg Prod.fst e)
  · intro e
    have := congrArg (fun p : ZMod 4 × Fin h => p.2.val) e
    simp at this
  · rw [kstep_of_lt x 1 h2]
    intro e
    have := congrArg (fun p : ZMod 4 × Fin h => p.2.val) e
    simp at this

lemma sod_conn (hd : d = 1 ∨ d = -1) (h3 : 3 ≤ h) (hb : Function.Bijective (sod (h := h) A d)) :
    (kgrid h \ permGraph (Equiv.ofBijective _ hb)).Connected := by
  have hh : 2 ≤ h := by omega
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, k2, k3⟩ := dfacts A d hd
  set H := kgrid h \ permGraph (Equiv.ofBijective _ hb) with hH
  have E2 : ∀ x : ZMod 4 × Fin h, 2 ≤ x.2.val → H.Adj x (sgo 2 x) := by
    intro x hx
    refine gf A d hb x (sgo 2 x) (sgo_adj 2 hh x) ?_ ?_
    · rw [sod_hi A d x hx]
      have := sgo_ne 0 hh x
      rwa [zero_add] at this
    · rcases sgo_row_ge2 2 x hx with h2 | h0
      · rw [sod_hi A d _ h2]
        have := sgo_ne2 0 hh x
        rwa [zero_add] at this
      · intro e
        have := sod_row0_le A d _ h0
        rw [e] at this
        omega
  have E0 : ∀ c : ZMod 4, c ≠ A → (c + d = A → A + d ≠ c) →
      H.Adj (c, (⟨0, by omega⟩ : Fin h)) (c + d, ⟨0, by omega⟩) := fun c hcA hc2 =>
    gf A d hb _ _ (hadj_h c _ d hd) (sod_r0_ne A d c (c + d) (fun e => absurd e hcA) (by omega))
      (sod_r0_ne A d (c + d) c hc2 (by omega))
  have E1 : ∀ c : ZMod 4, (c = A - d → A ≠ c + d) → (c + d = A - d → A ≠ c) →
      H.Adj (c, (⟨1, by omega⟩ : Fin h)) (c + d, ⟨1, by omega⟩) := fun c h1 h2 =>
    gf A d hb _ _ (hadj_h c _ d hd) (sod_r1_ne A d c (c + d) h1 (by omega))
      (sod_r1_ne A d (c + d) c h2 (by omega))
  have EV : H.Adj (A, (⟨1, by omega⟩ : Fin h)) (A, ⟨2, by omega⟩) := by
    have hG := kadj hh (A, (⟨1, by omega⟩ : Fin h))
    rw [kstep_of_lt A 1 (by omega)] at hG
    refine gf A d hb _ _ hG ?_ ?_
    · rw [g1A A d (Ne.symm f1) (by omega)]
      intro e
      have := congrArg (fun p : ZMod 4 × Fin h => p.2.val) e
      simp at this
    · rw [sod_hi A d _ (le_refl 2)]
      intro e
      have hv := sgo_val 0 (A, (⟨2, by omega⟩ : Fin h))
      rw [e] at hv
      simp at hv
  have hr0 : ∀ i, H.Reachable (i, (⟨0, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
    have eA : H.Reachable (A - d, (⟨0, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
      have := (E0 (A - d) f1 (fun _ => f3)).reachable
      rwa [sub_add_cancel] at this
    have eQ : H.Reachable (A + 2 * d, (⟨0, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
      have := (E0 (A + 2 * d) f4 (fun e => absurd e f7)).reachable
      rw [k3] at this
      exact this.trans eA
    have eD : H.Reachable (A + d, (⟨0, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
      have := (E0 (A + d) f2 (fun e => absurd e f6)).reachable
      rw [k2] at this
      exact this.trans eQ
    intro i
    rcases cover4 A d i hd with rfl | rfl | rfl | rfl
    · exact eA
    · exact SimpleGraph.Reachable.refl _
    · exact eD
    · exact eQ
  have hr2 : ∀ x : ZMod 4 × Fin h, 2 ≤ x.2.val → H.Reachable x (A, ⟨0, by omega⟩) := by
    intro x hx
    obtain ⟨y, hy, hr⟩ := reach_row0 2 H E2 x hx
    have ey : y = (y.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext hy)
    rw [ey] at hr
    exact hr.trans (hr0 y.1)
  have hr1 : ∀ i, H.Reachable (i, (⟨1, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
    have eA : H.Reachable (A, (⟨1, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) :=
      EV.reachable.trans (hr2 _ (le_refl 2))
    have eD : H.Reachable (A + d, (⟨1, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) :=
      (E1 A (fun e => absurd e.symm f1) (fun e => absurd e f3)).reachable.symm.trans eA
    have eQ : H.Reachable (A + 2 * d, (⟨1, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
      have := (E1 (A + d) (fun e => absurd e f3) (fun e => absurd e f8)).reachable.symm
      rw [k2] at this
      exact this.trans eD
    have eP : H.Reachable (A - d, (⟨1, by omega⟩ : Fin h)) (A, ⟨0, by omega⟩) := by
      have := (E1 (A + 2 * d) (fun e => absurd e f5) (fun _ => Ne.symm f4)).reachable.symm
      rw [k3] at this
      exact this.trans eQ
    intro i
    rcases cover4 A d i hd with rfl | rfl | rfl | rfl
    · exact eP
    · exact eA
    · exact eD
    · exact eQ
  have hall : ∀ p : ZMod 4 × Fin h, H.Reachable p (A, ⟨0, by omega⟩) := by
    intro p
    rcases Nat.lt_or_ge p.2.val 2 with hlt | hge
    · rcases Nat.lt_or_ge p.2.val 1 with h0 | h1
      · have ey : p = (p.1, ⟨0, by omega⟩) := Prod.ext rfl (Fin.ext (by simp only; omega))
        rw [ey]; exact hr0 p.1
      · have ey : p = (p.1, ⟨1, by omega⟩) := Prod.ext rfl (Fin.ext (by simp only; omega))
        rw [ey]; exact hr1 p.1
    · exact hr2 p hge
  haveI : Nonempty (ZMod 4 × Fin h) := ⟨(A, ⟨0, by omega⟩)⟩
  exact ⟨fun x y => (hall x).trans (hall y).symm⟩

end sod

theorem kleinOdd : KleinHalf 1 := by
  intro h _ hh2 hpar hdeg
  have h3 : 3 ≤ h := by omega
  obtain ⟨M, hM⟩ : ∃ M, h = 2 * M + 3 := ⟨(h - 3) / 2, by omega⟩
  have hc : ((1 : ZMod 4) = 1 ∧ (1 : ZMod 4) = 1 ∧ (h : ZMod 4) = 1) ∨
      ((0 : ZMod 4) = 0 ∧ (-1 : ZMod 4) = -1 ∧ (h : ZMod 4) = 3) := by
    rw [← ZMod.natCast_mod h 4]
    rcases (by omega : h % 4 = 1 ∨ h % 4 = 3) with e | e
    · left; rw [e]; exact ⟨rfl, rfl, Nat.cast_one⟩
    · right; rw [e]; exact ⟨rfl, rfl, by norm_num⟩
  have key : ∃ A d : ZMod 4, (d = 1 ∨ d = -1) ∧
      ((A = 1 ∧ d = 1 ∧ (h : ZMod 4) = 1) ∨ (A = 0 ∧ d = -1 ∧ (h : ZMod 4) = 3)) := by
    rcases hc with hc | hc
    · exact ⟨1, 1, Or.inl rfl, Or.inl hc⟩
    · exact ⟨0, -1, Or.inr rfl, Or.inr hc⟩
  obtain ⟨A, d, hd, hcase⟩ := key
  obtain ⟨hb, horb⟩ := sod_props A d hd M hM hcase
  haveI : DecidableRel (permGraph (Equiv.ofBijective _ hb)).Adj := Classical.decRel _
  haveI : Nonempty (ZMod 4 × Fin h) := ⟨(0, ⟨0, by omega⟩)⟩
  have hcard : 3 ≤ Fintype.card (ZMod 4 × Fin h) := by
    rw [Fintype.card_prod, ZMod.card, Fintype.card_fin]; omega
  have hcy : ∀ x y, ∃ k : ℕ, ((Equiv.ofBijective _ hb) ^ k) x = y := by
    intro x y
    obtain ⟨k, hk⟩ := horb x y
    exact ⟨k, by rw [Equiv.Perm.coe_pow]; exact hk⟩
  refine decomp_of_sub (kgrid h) (permGraph (Equiv.ofBijective _ hb)) ?_ hdeg
    (permGraph_degree _ hcard hcy) (permGraph_connected _ hcy) (sod_conn A d hd h3 hb)
  intro x y hxy
  rw [permGraph_adj] at hxy
  obtain ⟨_, hy | hx⟩ := hxy
  · rw [hy]; exact sod_adj A d hd hh2 x
  · rw [hx]; exact (sod_adj A d hd hh2 y).symm

end AlspachW15

namespace AlspachW15

theorem mobius_holds : MobiusCase := mobius_of_halves kleinEven kleinOdd

end AlspachW15

namespace AlspachW15
open SimpleGraph

lemma shape_split {A : Type} [AddCommGroup A] [DecidableEq A] (S : Finset A)
    (h0 : (0 : A) ∉ S) (hsym : ∀ s ∈ S, -s ∈ S) (hcard : S.card = 4) :
    (∃ a b : A, a + a ≠ 0 ∧ b + b ≠ 0 ∧ b ≠ a ∧ b ≠ -a ∧ S = {a, -a, b, -b}) ∨
    (∃ a b c : A, a + a ≠ 0 ∧ b + b = 0 ∧ c + c = 0 ∧ b ≠ c ∧ b ≠ 0 ∧ c ≠ 0 ∧ S = {a, -a, b, c}) ∨
    (∀ s ∈ S, s + s = 0) := by
  by_cases hall : ∀ s ∈ S, s + s = 0
  · exact Or.inr (Or.inr hall)
  push_neg at hall
  obtain ⟨a, ha, ha2⟩ := hall
  have hna : -a ∈ S := hsym a ha
  have hane : a ≠ -a := by
    intro h; apply ha2
    calc a + a = a + -a := by rw [← h]
      _ = 0 := add_neg_cancel a
  set T := (S.erase a).erase (-a) with hT
  have hTcard : T.card = 2 := by
    rw [hT, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hane.symm, hna⟩),
      Finset.card_erase_of_mem ha, hcard]
  obtain ⟨t, u, htu, hTeq⟩ := Finset.card_eq_two.1 hTcard
  have htT : t ∈ T := by rw [hTeq]; simp
  have huT : u ∈ T := by rw [hTeq]; simp
  have memT : ∀ x, x ∈ T ↔ x ∈ S ∧ x ≠ a ∧ x ≠ -a := by
    intro x; rw [hT]; simp only [Finset.mem_erase]; tauto
  obtain ⟨htS, hta, htna⟩ := (memT t).1 htT
  obtain ⟨huS, hua, huna⟩ := (memT u).1 huT
  have hSeq : S = {a, -a, t, u} := by
    ext x
    constructor
    · intro hx
      by_cases h1 : x = a
      · simp [h1]
      by_cases h2 : x = -a
      · simp [h2]
      have : x ∈ T := (memT x).2 ⟨hx, h1, h2⟩
      rw [hTeq] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      tauto
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ha
      · exact hna
      · exact htS
      · exact huS
  have hntT : -t ∈ T := by
    refine (memT _).2 ⟨hsym t htS, ?_, ?_⟩
    · intro h; apply htna; rw [← h, neg_neg]
    · intro h; apply hta; rw [← neg_neg t, h, neg_neg]
  have hnuT : -u ∈ T := by
    refine (memT _).2 ⟨hsym u huS, ?_, ?_⟩
    · intro h; apply huna; rw [← h, neg_neg]
    · intro h; apply hua; rw [← neg_neg u, h, neg_neg]
  rw [hTeq] at hntT hnuT
  simp only [Finset.mem_insert, Finset.mem_singleton] at hntT hnuT
  have ht0 : t ≠ 0 := fun h => h0 (h ▸ htS)
  have hu0 : u ≠ 0 := fun h => h0 (h ▸ huS)
  rcases hntT with h | h
  · -- -t = t : involution; then -u = u
    have ht2 : t + t = 0 := by
      calc t + t = t + -t := by rw [h]
        _ = 0 := add_neg_cancel t
    rcases hnuT with h' | h'
    · exfalso; apply htu
      calc t = -t := h.symm
        _ = u := by rw [← h', neg_neg]
    · have hu2 : u + u = 0 := by
        calc u + u = u + -u := by rw [h']
          _ = 0 := add_neg_cancel u
      exact Or.inr (Or.inl ⟨a, t, u, ha2, ht2, hu2, htu, ht0, hu0, hSeq⟩)
  · -- -t = u
    have ht2 : t + t ≠ 0 := by
      intro h2; apply htu
      calc t = -t := by
            have := neg_eq_of_add_eq_zero_left h2
            exact this.symm
        _ = u := h
    refine Or.inl ⟨a, t, ha2, ht2, hta, htna, ?_⟩
    rw [hSeq, ← h]

def CaseA : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b : A),
    a + a ≠ 0 → b + b ≠ 0 → b ≠ a → b ≠ -a →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A)).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, -b} : Finset A))

def CaseB : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (a b c : A),
    a + a ≠ 0 → b + b = 0 → c + c = 0 → b ≠ c → b ≠ 0 → c ≠ 0 →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A)).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley ({a, -a, b, c} : Finset A))

def CaseC : Prop :=
  ∀ (A : Type) [AddCommGroup A] [Fintype A] [DecidableEq A] (S : Finset A),
    (0 : A) ∉ S → S.card = 4 → (∀ s ∈ S, s + s = 0) →
    (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S).Connected →
    HD2 (OMA.S_alspach_hamilton_decomposition_abelian_cayley.cayley S)

theorem H1_of_cases (hA : CaseA) (hB : CaseB) (hC : CaseC) :
    OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H1 := by
  intro r d _ _ S h0 hsym hcard hconn
  rcases shape_split S h0 hsym hcard with ⟨a, b, ha, hb, hba, hbna, rfl⟩ |
      ⟨a, b, c, ha, hb, hc, hbc, hb0, hc0, rfl⟩ | hall
  · exact hA _ a b ha hb hba hbna hconn
  · exact hB _ a b c ha hb hc hbc hb0 hc0 hconn
  · exact hC _ S h0 hcard hall hconn

end AlspachW15

namespace AlspachW15

theorem H1_of_mobius_triple (hM : MobiusCase) (hT : TripleCase) :
    OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H1 :=
  H1_of_cases caseA_holds (caseB_holds hM) (caseC_of hT)

end AlspachW15

theorem OMA.solution : OMA.R_alspach_hamilton_decomposition_abelian_cayley_R1.H1 :=
  AlspachW15.H1_of_mobius_triple AlspachW15.mobius_holds AlspachW15.tripleCase

