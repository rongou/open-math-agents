import OMAStatements.S_mo_483588
import Mathlib

-- Disproof.  Vertices: FreeGroup (Fin 2) x Fin 11.  Each site g carries five reference vertices
-- (a K5, glued to the K5 of the neighbouring sites so that all sites agree on which colour is
-- which), four ports (one per direction) and two auxiliaries.  In a proper 5-colouring a port is
-- coloured like reference 0 (selected) or like its own reference; at most one port per site is
-- selected, and every tree edge has a selected port at one of its ends.  Pointing towards the
-- identity gives such a colouring, but an invariant measure would give 2 <= 1 by mass transport.

namespace OMA.D483588

abbrev G := FreeGroup (Fin 2)
abbrev V := G × Fin 11

-- same-site table: refs 0..4, ports 5..8, auxiliaries 9, 10
def T0 (i j : Fin 11) : Bool :=
  (i.val < 5 && j.val < 5 && i.val != j.val)
  || (5 ≤ i.val && i.val < 9 && j.val < 5 && j.val != 0 && j.val + 4 != i.val)
  || (5 ≤ i.val && i.val < 9 && 5 ≤ j.val && j.val < 9 && i.val != j.val)
  || (i.val == 9 && (j.val == 0 || j.val == 3 || j.val == 4 || j.val == 5))
  || (i.val == 10 && (j.val == 0 || j.val == 1 || j.val == 2 || j.val == 7))

-- table for edges from site g to site g * of t
def T1 (t : Fin 2) (i j : Fin 11) : Bool :=
  (i.val < 5 && j.val < 5 && i.val != j.val) || (i.val == 9 + t.val && j.val == 6 + 2 * t.val)

def R (u v : V) : Prop :=
  (v.1 = u.1 ∧ T0 u.2 v.2 = true) ∨ ∃ t : Fin 2, v.1 = u.1 * FreeGroup.of t ∧ T1 t u.2 v.2 = true

def Gr : SimpleGraph V := SimpleGraph.fromRel R

def ref (j : Fin 5) : Fin 11 := ⟨j.val, by omega⟩
def port (s : Fin 4) : Fin 11 := ⟨s.val + 5, by omega⟩
def aux (t : Fin 2) : Fin 11 := ⟨t.val + 9, by omega⟩
def pf (t : Fin 2) : Fin 4 := ⟨2 * t.val, by omega⟩
def pb (t : Fin 2) : Fin 4 := ⟨2 * t.val + 1, by omega⟩

lemma adj0 (g : G) (i j : Fin 11) (h : T0 i j = true) : Gr.Adj (g, i) (g, j) := by
  rw [Gr, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inl ⟨rfl, h⟩)⟩
  intro e
  have hij : i = j := (Prod.mk.inj e).2
  subst hij
  have hir : ∀ i : Fin 11, T0 i i = false := by decide
  rw [hir i] at h
  exact Bool.false_ne_true h

lemma adj1 (g : G) (t : Fin 2) (i j : Fin 11) (h : T1 t i j = true) :
    Gr.Adj (g, i) (g * FreeGroup.of t, j) := by
  rw [Gr, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl (Or.inr ⟨t, rfl, h⟩)⟩
  intro e
  have hg : g = g * FreeGroup.of t := (Prod.mk.inj e).1
  exact FreeGroup.of_ne_one t (by simp at hg)

lemma R_shift (g : G) (u v : V) : R (g * u.1, u.2) (g * v.1, v.2) ↔ R u v := by
  simp only [R, mul_assoc, mul_right_inj]

def shift (g : G) : Gr ≃g Gr where
  toEquiv := Equiv.prodCongr (Equiv.mulLeft g) (Equiv.refl _)
  map_rel_iff' := by
    intro u v
    obtain ⟨u1, u2⟩ := u
    obtain ⟨v1, v2⟩ := v
    simp only [Gr, SimpleGraph.fromRel_adj, Equiv.prodCongr_apply, Prod.map_apply,
      Equiv.coe_mulLeft, Equiv.refl_apply]
    rw [R_shift g (u1, u2) (v1, v2), R_shift g (v1, v2) (u1, u2)]
    simp

lemma shift_apply (g : G) (v : V) : shift g v = (g * v.1, v.2) := rfl

-- the colouring

def code (t : Fin 2) (b : Bool) : Fin 4 := ⟨2 * t.val + (if b then 1 else 0), by split <;> omega⟩

def xdir (g : G) : Fin 4 :=
  match (FreeGroup.toWord g).getLast? with
  | none => 0
  | some (t, b) => code t b

lemma xdir_spec (g : G) (t : Fin 2) :
    xdir g = pf t ∨ xdir (g * FreeGroup.of t) = pb t := by
  by_cases h : (FreeGroup.toWord g).getLast? = some (t, false)
  · left
    simp [xdir, h, code, pf]
  · right
    have hred : FreeGroup.IsReduced (FreeGroup.toWord g ++ [(t, true)]) := by
      rw [FreeGroup.IsReduced, List.isChain_append]
      refine ⟨FreeGroup.isReduced_toWord, List.isChain_singleton _, ?_⟩
      intro x hx y hy
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      intro h1
      by_contra h2
      apply h
      rw [Option.mem_def] at hx
      rw [hx]
      obtain ⟨x1, x2⟩ := x
      simp only at h1 h2
      subst h1
      simp only [Bool.not_eq_true] at h2
      rw [h2]
    have hw : FreeGroup.toWord (g * FreeGroup.of t) = FreeGroup.toWord g ++ [(t, true)] := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_of, hred.reduce_eq]
    simp [xdir, hw, code, pb]

def colT (s : Fin 4) (k : Fin 11) : Fin 5 :=
  if h : k.val < 5 then ⟨k.val, h⟩
  else if h2 : k.val < 9 then (if s.val + 5 = k.val then 0 else ⟨k.val - 4, by omega⟩)
  else if k.val = 9 then (if s.val = 0 then 1 else 2)
  else (if s.val = 2 then 3 else 4)

def col (v : V) : Fin 5 := colT (xdir v.1) v.2

lemma colT0 : ∀ (s : Fin 4) (i j : Fin 11), T0 i j = true → colT s i ≠ colT s j := by decide

lemma colT1 : ∀ (t : Fin 2) (s s' : Fin 4), (s = pf t ∨ s' = pb t) →
    ∀ (i j : Fin 11), T1 t i j = true → colT s i ≠ colT s' j := by decide

lemma col_R (u v : V) (h : R u v) : col u ≠ col v := by
  obtain ⟨u1, u2⟩ := u
  obtain ⟨v1, v2⟩ := v
  rcases h with ⟨h1, h2⟩ | ⟨t, h1, h2⟩
  · simp only at h1 h2
    subst h1
    exact colT0 _ _ _ h2
  · simp only at h1 h2
    subst h1
    exact colT1 t _ _ (xdir_spec u1 t) _ _ h2

lemma colorable5 : Gr.Colorable 5 := by
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  intro u v huv
  rw [Gr, SimpleGraph.fromRel_adj] at huv
  rcases huv.2 with h | h
  · exact col_R u v h
  · exact (col_R v u h).symm

lemma ref_T0 : ∀ i j : Fin 5, i ≠ j → T0 (ref i) (ref j) = true := by decide

lemma refs_inj {α : Type} (c : V → α) (hc : ∀ u v, Gr.Adj u v → c u ≠ c v) (g : G) :
    Function.Injective (fun j : Fin 5 => c (g, ref j)) := by
  intro i j hij
  by_contra hne
  exact hc _ _ (adj0 g (ref i) (ref j) (ref_T0 i j hne)) hij

lemma not_colorable4 : ¬ Gr.Colorable 4 := by
  rintro ⟨C⟩
  have hinj := refs_inj (fun v => C v) (fun u v h => C.valid h) 1
  have := Fintype.card_le_of_injective _ hinj
  simp at this

lemma chrom : Gr.chromaticNumber = ((5 : ℕ) : ℕ∞) := by
  have h := (SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable (G := Gr) (n := 4)).mpr
    ⟨colorable5, not_colorable4⟩
  rw [h]
  norm_cast

-- connectedness, degree, cocompactness

lemma T1_01 : ∀ t : Fin 2, T1 t 0 1 = true := by decide

lemma reach_gen (g : G) (t : Fin 2) : Gr.Reachable (g, 0) (g * FreeGroup.of t, 0) :=
  ((adj1 g t 0 1 (T1_01 t)).reachable).trans (adj0 _ 1 0 (by decide)).reachable

lemma reach_site (g : G) : ∀ h : G, Gr.Reachable (h, 0) (h * g, 0) := by
  induction g using FreeGroup.induction_on with
  | C1 => intro h; simp
  | of t => intro h; exact reach_gen h t
  | inv_of t _ =>
    intro h
    have := reach_gen (h * (FreeGroup.of t)⁻¹) t
    simpa using this.symm
  | mul x y hx hy =>
    intro h
    rw [← mul_assoc]
    exact (hx h).trans (hy (h * x))

lemma reach_tab : ∀ k : Fin 11, k = 0 ∨ T0 0 k = true ∨ T0 k 0 = true ∨
    ∃ j : Fin 11, T0 0 j = true ∧ T0 k j = true := by decide

lemma reach_zero (v : V) : Gr.Reachable (v.1, 0) v := by
  obtain ⟨g, k⟩ := v
  rcases reach_tab k with rfl | h | h | ⟨j, h1, h2⟩
  · exact SimpleGraph.Reachable.refl _
  · exact (adj0 g 0 k h).reachable
  · exact (adj0 g k 0 h).symm.reachable
  · exact (adj0 g 0 j h1).reachable.trans (adj0 g k j h2).symm.reachable

lemma connected : Gr.Connected := by
  refine { preconnected := ?_, nonempty := ⟨(1, 0)⟩ }
  intro u v
  have h := reach_site (u.1⁻¹ * v.1) u.1
  rw [mul_inv_cancel_left] at h
  exact (reach_zero u).symm.trans (h.trans (reach_zero v))

def dirG : Option (Fin 2 × Bool) → G
  | none => 1
  | some (t, true) => FreeGroup.of t
  | some (t, false) => (FreeGroup.of t)⁻¹

lemma deg_bound (v : V) : (Gr.neighborSet v).encard ≤ ((55 : ℕ) : ℕ∞) := by
  have hsub : Gr.neighborSet v ⊆
      Set.range (fun p : Option (Fin 2 × Bool) × Fin 11 => ((v.1 * dirG p.1, p.2) : V)) := by
    intro w hw
    rw [SimpleGraph.mem_neighborSet, Gr, SimpleGraph.fromRel_adj] at hw
    obtain ⟨w1, w2⟩ := w
    rcases hw.2 with (⟨h1, _⟩ | ⟨t, h1, _⟩) | (⟨h1, _⟩ | ⟨t, h1, _⟩)
    · exact ⟨(none, w2), by simp only at h1; simp [dirG, h1]⟩
    · exact ⟨(some (t, true), w2), by simp only at h1; simp [dirG, h1]⟩
    · exact ⟨(none, w2), by simp only at h1; simp [dirG, h1]⟩
    · exact ⟨(some (t, false), w2), by simp only at h1; simp [dirG, h1]⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]
  simp

lemma cocompact : ∃ S : Finset V, ∀ v, ∃ φ : Gr ≃g Gr, ∃ s ∈ S, φ s = v := by
  refine ⟨Finset.univ.image (fun k : Fin 11 => ((1 : G), k)), ?_⟩
  intro v
  refine ⟨shift v.1, (1, v.2), Finset.mem_image.mpr ⟨v.2, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [shift_apply]
  simp

-- what a proper colouring forces

lemma list_lemma (c : V → Fin 5) (hc : ∀ u v, Gr.Adj u v → c u ≠ c v) (g : G) (w : V) :
    ∃ j : Fin 5, c w = c (g, ref j) ∧ ¬ Gr.Adj w (g, ref j) := by
  obtain ⟨j, hj⟩ := Finite.surjective_of_injective (refs_inj c hc g) (c w)
  exact ⟨j, hj.symm, fun h => hc _ _ h hj.symm⟩

lemma ref_T1 : ∀ (t : Fin 2) (i j : Fin 5), i ≠ j → T1 t (ref i) (ref j) = true := by decide

lemma ref_cons (c : V → Fin 5) (hc : ∀ u v, Gr.Adj u v → c u ≠ c v) (g : G) (t : Fin 2)
    (j : Fin 5) : c (g * FreeGroup.of t, ref j) = c (g, ref j) := by
  obtain ⟨i, hi, hna⟩ := list_lemma c hc g (g * FreeGroup.of t, ref j)
  by_cases hij : i = j
  · subst hij; exact hi
  · exact absurd (adj1 g t (ref i) (ref j) (ref_T1 t i j hij)).symm hna

lemma port_T0 : ∀ s s' : Fin 4, s ≠ s' → T0 (port s) (port s') = true := by decide

lemma ports_excl (c : V → Fin 5) (hc : ∀ u v, Gr.Adj u v → c u ≠ c v) (g : G) (s s' : Fin 4)
    (hss : s ≠ s') (h : c (g, port s) = c (g, 0)) (h' : c (g, port s') = c (g, 0)) : False :=
  hc _ _ (adj0 g (port s) (port s') (port_T0 s s' hss)) (h.trans h'.symm)

lemma key0 : ∀ (t : Fin 2) (j : Fin 5), ¬ (j = 0 ∨ j.val = 2 * t.val + 1) →
    T0 (port (pf t)) (ref j) = true := by decide

lemma key1 : ∀ (t : Fin 2) (j : Fin 5), ¬ (j = 0 ∨ j.val = 2 * t.val + 2) →
    T0 (port (pb t)) (ref j) = true := by decide

lemma key2 : ∀ (t : Fin 2) (j : Fin 5), ¬ (j.val = 2 * t.val + 1 ∨ j.val = 2 * t.val + 2) →
    T0 (aux t) (ref j) = true := by decide

lemma keyA : ∀ t : Fin 2, T0 (aux t) (port (pf t)) = true := by decide

lemma keyB : ∀ t : Fin 2, T1 t (aux t) (port (pb t)) = true := by decide

lemma edge_cov (c : V → Fin 5) (hc : ∀ u v, Gr.Adj u v → c u ≠ c v) (g : G) (t : Fin 2) :
    c (g, port (pf t)) = c (g, 0) ∨
      c (g * FreeGroup.of t, port (pb t)) = c (g * FreeGroup.of t, 0) := by
  obtain ⟨j0, h0, n0⟩ := list_lemma c hc g (g, port (pf t))
  have hj0 : j0 = 0 ∨ j0.val = 2 * t.val + 1 := by
    by_contra hcon
    exact n0 (adj0 g _ _ (key0 t j0 hcon))
  obtain ⟨j1, h1, n1⟩ := list_lemma c hc (g * FreeGroup.of t) (g * FreeGroup.of t, port (pb t))
  have hj1 : j1 = 0 ∨ j1.val = 2 * t.val + 2 := by
    by_contra hcon
    exact n1 (adj0 _ _ _ (key1 t j1 hcon))
  obtain ⟨j2, h2, n2⟩ := list_lemma c hc g (g, aux t)
  have hj2 : j2.val = 2 * t.val + 1 ∨ j2.val = 2 * t.val + 2 := by
    by_contra hcon
    exact n2 (adj0 g _ _ (key2 t j2 hcon))
  have a1 : c (g, aux t) ≠ c (g, port (pf t)) := hc _ _ (adj0 g _ _ (keyA t))
  have a2 : c (g, aux t) ≠ c (g * FreeGroup.of t, port (pb t)) := hc _ _ (adj1 g t _ _ (keyB t))
  rcases hj0 with rfl | hj0
  · left; exact h0
  rcases hj1 with rfl | hj1
  · right; exact h1
  exfalso
  rw [ref_cons c hc g t j1] at h1
  rcases hj2 with hj2 | hj2
  · have e : j2 = j0 := Fin.ext (by omega)
    subst e; exact a1 (h2.trans h0.symm)
  · have e : j2 = j1 := Fin.ext (by omega)
    subst e; exact a2 (h2.trans h1.symm)

-- no invariant measure

lemma no_measure (μ : @MeasureTheory.Measure (V → Fin 5) (borel (V → Fin 5)))
    (h1 : μ Set.univ = 1) (h0 : μ {c | ∃ u v, Gr.Adj u v ∧ c u = c v} = 0)
    (hinv : ∀ φ : Gr ≃g Gr,
      @MeasureTheory.Measure.map _ _ (borel _) (borel _) (fun c => c ∘ φ) μ = μ) : False := by
  let _ : MeasurableSpace (V → Fin 5) := borel _
  have _ : BorelSpace (V → Fin 5) := ⟨rfl⟩
  have hprop : ∀ c : V → Fin 5, c ∉ {c : V → Fin 5 | ∃ u v, Gr.Adj u v ∧ c u = c v} →
      ∀ u v, Gr.Adj u v → c u ≠ c v := by
    intro c hc u v huv he
    exact hc ⟨u, v, huv, he⟩
  let E : Fin 4 → G → Set (V → Fin 5) := fun s g => {c | c (g, port s) = c (g, 0)}
  have hEm : ∀ s g, MeasurableSet (E s g) := fun s g =>
    (isClosed_eq (continuous_apply (g, port s)) (continuous_apply (g, (0 : Fin 11)))).measurableSet
  have hEinv : ∀ s g, μ (E s g) = μ (E s 1) := by
    intro s g
    have hmeas : Measurable (fun c : V → Fin 5 => c ∘ (shift g)) :=
      (continuous_pi fun v => continuous_apply _).measurable
    have h := MeasureTheory.Measure.map_apply (μ := μ) hmeas (hEm s 1)
    rw [hinv] at h
    rw [h]
    congr 1
    ext c
    simp [E, shift_apply]
  have hdisj : Set.Pairwise (↑(Finset.univ : Finset (Fin 4)))
      (Function.onFun (MeasureTheory.AEDisjoint μ) (fun s => E s 1)) := by
    intro s _ s' _ hss
    refine MeasureTheory.measure_mono_null ?_ h0
    intro c hc
    by_contra hcB
    exact ports_excl c (hprop c hcB) 1 s s' hss hc.1 hc.2
  have hsum := MeasureTheory.measure_biUnion_finset₀ hdisj
    (fun s _ => (hEm s 1).nullMeasurableSet)
  have hle : ∑ s : Fin 4, μ (E s 1) ≤ 1 := by
    rw [← hsum, ← h1]
    exact MeasureTheory.measure_mono (Set.subset_univ _)
  have hcov : ∀ t : Fin 2, 1 ≤ μ (E (pf t) 1) + μ (E (pb t) 1) := by
    intro t
    have hsub : (Set.univ : Set (V → Fin 5)) ⊆
        (E (pf t) 1 ∪ E (pb t) (FreeGroup.of t)) ∪
          {c : V → Fin 5 | ∃ u v, Gr.Adj u v ∧ c u = c v} := by
      intro c _
      by_cases hcB : c ∈ {c : V → Fin 5 | ∃ u v, Gr.Adj u v ∧ c u = c v}
      · exact Or.inr hcB
      · have h := edge_cov c (hprop c hcB) 1 t
        rw [one_mul] at h
        exact Or.inl h
    calc (1 : ENNReal) = μ Set.univ := h1.symm
      _ ≤ μ ((E (pf t) 1 ∪ E (pb t) (FreeGroup.of t)) ∪
          {c : V → Fin 5 | ∃ u v, Gr.Adj u v ∧ c u = c v}) := MeasureTheory.measure_mono hsub
      _ ≤ μ (E (pf t) 1 ∪ E (pb t) (FreeGroup.of t)) +
          μ {c : V → Fin 5 | ∃ u v, Gr.Adj u v ∧ c u = c v} :=
        MeasureTheory.measure_union_le _ _
      _ = μ (E (pf t) 1 ∪ E (pb t) (FreeGroup.of t)) := by rw [h0, add_zero]
      _ ≤ μ (E (pf t) 1) + μ (E (pb t) (FreeGroup.of t)) := MeasureTheory.measure_union_le _ _
      _ = μ (E (pf t) 1) + μ (E (pb t) 1) := by rw [hEinv (pb t) (FreeGroup.of t)]
  have h01 : 1 ≤ μ (E 0 1) + μ (E 1 1) := hcov 0
  have h23 : 1 ≤ μ (E 2 1) + μ (E 3 1) := hcov 1
  rw [Fin.sum_univ_four] at hle
  have h2 : (1 : ENNReal) + 1 ≤ 1 :=
    calc (1 : ENNReal) + 1 ≤ (μ (E 0 1) + μ (E 1 1)) + (μ (E 2 1) + μ (E 3 1)) :=
          add_le_add h01 h23
      _ = μ (E 0 1) + μ (E 1 1) + μ (E 2 1) + μ (E 3 1) := by ring
      _ ≤ 1 := hle
  norm_num at h2

end OMA.D483588

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_483588.main) := by
  intro h
  obtain ⟨μ, h1, h0, hinv⟩ := h OMA.D483588.V OMA.D483588.Gr 5 OMA.D483588.connected
    OMA.D483588.chrom ⟨55, OMA.D483588.deg_bound⟩ OMA.D483588.cocompact
  exact OMA.D483588.no_measure μ h1 h0 hinv
