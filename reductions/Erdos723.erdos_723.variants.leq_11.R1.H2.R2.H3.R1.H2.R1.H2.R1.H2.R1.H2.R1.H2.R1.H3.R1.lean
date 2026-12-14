import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: reductions/Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.lean
-- Credit: @denstu473
/-! Match the complementary pair of columns through their shared point. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

private abbrev F := Fin 4
private abbrev L := F ⊕ F
private abbrev Q := {e : F × F // e.1 < e.2}
private abbrev P := ((F × F) ⊕ (Unit ⊕ (Q ⊕ ((F × Fin 6) ⊕ (F × F))))) ⊕ Fin 48
private abbrev Line := L ⊕ Fin 72
private abbrev Inc := Line → P → Bool

private def g (a b : F) : P := .inl (.inl (a, b))
private def quad : P := .inl (.inr (.inl ()))
private def q (e : Q) : P := .inl (.inr (.inr (.inl e)))
private def q01 : P := q ⟨(0, 1), by decide⟩
private def q23 : P := q ⟨(2, 3), by decide⟩
private def rv (b : F) (i : Fin 6) : P := .inl (.inr (.inr (.inr (.inl (b, i)))))
private def cv (b : F) (i : F) : P := .inl (.inr (.inr (.inr (.inr (b, i)))))
private def r (a : F) : Line := .inl (.inl a)
private def c (a : F) : Line := .inl (.inr a)
private def m (i : Fin 72) : Line := .inr i
private def first (a : F) : Fin 72 := ⟨a.val, by omega⟩

private def U : Finset P := univ.filter fun p => ∃ a b : F, p = g a b
private def A (M : Inc) (p : P) := (univ.filter fun l : L => M (.inl l) p = true).card
private def B (M : Inc) (p : P) := (univ.filter fun l : Fin 72 => M (m l) p = true).card

private def Counterexample (M : Inc) (extra : Inc → Prop) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2) ∧
    (∀ p ∈ U, A M p = 2 ∧ B M p = 9) ∧
    (∀ p ∉ U, 2 * A M p + B M p = 8) ∧
    (∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true) ∧
    (∀ p t, p ≠ t → ∀ l k, M l p = true → M l t = true → M k p = true → M k t = true → l = k) ∧
    (∀ a b j, M (r a) (g b j) = decide (a = b)) ∧
    (∀ a b j, M (c a) (g j b) = decide (a = b)) ∧
    (∀ a, M (r a) quad = true ∧ M (c a) quad = false) ∧
    (∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) ∧
    (∀ a b i, M (r a) (rv b i) = decide (a = b) ∧ M (c a) (rv b i) = false) ∧
    (∀ a b i, M (r a) (cv b i) = false ∧ M (c a) (cv b i) = decide (a = b)) ∧
    (∀ a i, M (.inl a) (.inr i) = false) ∧ extra M

private def Claim (extra : Inc → Prop) : Prop :=
  ¬ ∃ M : Inc, Counterexample M extra

private def Anchor (seed : F → F) (M : Inc) : Prop :=
  ∀ a, M (m (first a)) q23 = true ∧
    M (m (first a)) (g a 0) = true ∧ M (m (first a)) (g (seed a) 1) = true

private def Opposite (perm : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q01 = true ∧
    M (m b) (g a 2) = true ∧ M (m b) (g (perm a) 3) = true

private def Refined (seed perm : F → F) : Prop :=
  Claim fun M => Anchor seed M ∧ Opposite perm M

private def cycle (a : F) : F := a + 1
private def involution (a : F) : F := if a.val % 2 = 0 then a + 1 else a - 1
private def involutionReps : F → F → F
  | 0 => involution
  | 1 => cycle
  | 2 => ![2, 3, 0, 1]
  | 3 => ![2, 3, 1, 0]

private def q02 : P := q ⟨(0, 2), by decide⟩

/-- A matching between columns 1 and 3 through their complementary column point. -/
private def CrossMatching (σ : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q02 = true ∧
    M (m b) (g a 1) = true ∧ M (m b) (g (σ a) 3) = true

private theorem match_cross {M : Inc}
    (sec : ∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2)
    (outside : ∀ p ∉ U, 2 * A M p + B M p = 8)
    (pairs : ∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true)
    (rows : ∀ a b j, M (r a) (g b j) = decide (a = b))
    (cols : ∀ a b j, M (c a) (g j b) = decide (a = b))
    (atQ : ∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) :
    ∃ π : Equiv.Perm F, (∀ a, π a ≠ a) ∧ CrossMatching π M := by
  classical
  have unique {l k : Line} (ne : l ≠ k) {p t : P}
      (hlp : M l p = true) (hkp : M k p = true)
      (hlt : M l t = true) (hkt : M k t = true) : p = t :=
    (pairs l k ne).unique ⟨hlp, hkp⟩ ⟨hlt, hkt⟩
  have ng (a b : F) : g a b ≠ q02 := by simp [g, q02, q]
  have hU : q02 ∉ U := by simp [U, ng, Ne.symm]
  have support : (univ.filter fun l : L => M (.inl l) q02 = true) =
      {Sum.inr 0, Sum.inr 2} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases l with
    | inl a =>
      have h : M (r a) q02 = false := (atQ a ⟨(0, 2), by decide⟩).1
      change M (r a) q02 = true ↔ _
      simp [h]
    | inr a =>
      have h : M (c a) q02 = decide (a = 0 ∨ a = 2) := (atQ a ⟨(0, 2), by decide⟩).2
      change M (c a) q02 = true ↔ _
      simp [h]
  have hA : A M q02 = 2 := by rw [A, support, card_pair (by decide)]
  let S := univ.filter fun b : Fin 72 => M (m b) q02 = true
  have hS : S.card = 4 := by
    have h := outside q02 hU
    change 2 * A M q02 + S.card = 8 at h
    omega
  have at02 (b : ↥S) : M (m b.1) q02 = true := (mem_filter.mp b.2).2
  have endpointCol (b : ↥S) {a j : F} (on : M (m b.1) (g a j) = true) : j = 1 ∨ j = 3 := by
    have no02 (k : F) (hk : k = 0 ∨ k = 2) (eq : j = k) : False := by
      subst j
      exact ng a k (unique (by simp [c, m]) (by simp [cols]) on
        ((atQ k ⟨(0, 2), by decide⟩).2.trans (by simp [hk])) (at02 b))
    have key : ∀ j : F, (j = 0 ∨ j = 2) ∨ (j = 1 ∨ j = 3) := by decide
    rcases key j with bad | good
    · exact (no02 j bad rfl).elim
    · exact good
  have endpoints (b : ↥S) : ∃ a d : F, a ≠ d ∧
      M (m b.1) (g a 1) = true ∧ M (m b.1) (g d 3) = true := by
    obtain ⟨x, y, ne, hxy⟩ := card_eq_two.mp (sec b.1)
    have hx : x ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    have hy : y ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    obtain ⟨hxU, hax⟩ := mem_filter.mp hx
    obtain ⟨hyU, hdy⟩ := mem_filter.mp hy
    obtain ⟨a, j, rfl⟩ := (mem_filter.mp hxU).2
    obtain ⟨d, k, rfl⟩ := (mem_filter.mp hyU).2
    have hneRow : a ≠ d := by
      rintro rfl
      exact ne (unique (l := r a) (by simp [r, m]) (by simp [rows]) hax (by simp [rows]) hdy)
    have hneCol : j ≠ k := by
      rintro rfl
      exact ne (unique (l := c j) (by simp [c, m]) (by simp [cols]) hax (by simp [cols]) hdy)
    rcases endpointCol b hax with rfl | rfl <;> rcases endpointCol b hdy with rfl | rfl
    · exact (hneCol rfl).elim
    · exact ⟨a, d, hneRow, hax, hdy⟩
    · exact ⟨d, a, hneRow.symm, hdy, hax⟩
    · exact (hneCol rfl).elim
  choose left right ends using endpoints
  have inject (f : ↥S → F) (j : F) (on : ∀ b, M (m b.1) (g (f b) j) = true) :
      Function.Injective f := by
    intro b d eq
    apply Subtype.ext
    by_contra ne
    exact ng (f b) j (unique (fun h => ne (Sum.inr.inj h))
      (on b) (by rw [eq]; exact on d) (at02 b) (at02 d))
  have cardS : Fintype.card ↥S = Fintype.card F := by rw [Fintype.card_coe, hS, Fintype.card_fin]
  let eL := Equiv.ofBijective left ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject left 1 (fun b => (ends b).2.1), cardS⟩)
  let eR := Equiv.ofBijective right ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject right 3 (fun b => (ends b).2.2), cardS⟩)
  refine ⟨eL.symm.trans eR, ?_, ?_⟩
  · intro a h
    exact (ends (eL.symm a)).1 ((eL.apply_symm_apply a).trans h.symm)
  · intro a
    let b := eL.symm a
    exact ⟨b.1, at02 b, (eL.apply_symm_apply a) ▸ (ends b).2.1, (ends b).2.2⟩

/-- Rule out extensions whose cross matching has a 2-cycle. -/
def H1 : Prop :=
  ∀ σ : Equiv.Perm F, (∀ a, σ a ≠ a) → (∃ a, σ (σ a) = a) →
    Claim (fun M => (Anchor involution M ∧ Opposite (involutionReps 2) M) ∧
      CrossMatching σ M)

/-- Rule out extensions whose cross matching has no 2-cycle. -/
def H2 : Prop :=
  ∀ σ : Equiv.Perm F, (∀ a, σ a ≠ a) → (∀ a, σ (σ a) ≠ a) →
    Claim (fun M => (Anchor involution M ∧ Opposite (involutionReps 2) M) ∧
      CrossMatching σ M)

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro withTwo withoutTwo
  classical
  change Refined involution (involutionReps 2)
  rintro ⟨M, valid⟩
  have constraints := valid
  obtain ⟨_, sec, _, outside, pairs, _, rows, cols, _, atQ, _⟩ := constraints
  obtain ⟨σ, derangement, matching⟩ := match_cross sec outside pairs rows cols atQ
  have extended : Counterexample M
      (fun N => (Anchor involution N ∧ Opposite (involutionReps 2) N) ∧
        CrossMatching σ N) := by
    obtain ⟨size, sec', inside, outside', pairs', shared, rows', cols', atQuad,
      atQ', atRow, atCol, atZero, refined⟩ := valid
    exact ⟨size, sec', inside, outside', pairs', shared, rows', cols', atQuad,
      atQ', atRow, atCol, atZero, refined, matching⟩
  by_cases h : ∃ a, σ (σ a) = a
  · exact withTwo σ derangement h ⟨M, extended⟩
  · exact withoutTwo σ derangement (fun a ha => h ⟨a, ha⟩) ⟨M, extended⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
