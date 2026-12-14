import OMAStatements.S_mo_218458

open FirstOrder FirstOrder.Language
open scoped FirstOrder Cardinal

namespace OMA.S_mo_218458

/-- The unary symbol indexes a q15, and the binary symbol acts on it by translation. -/
private inductive Symbols : ℕ → Type
  | q10 : Symbols 1
  | q6 : Symbols 2

private def q0 : Language := ⟨Symbols, fun _ => Empty⟩

private abbrev q1 := ℤ ⊕ (ℤ × ℤ)

private def q2 : q1 → ℤ
  | .inl a => a
  | .inr (a, _) => a

private def q3 (x : q1) : q1 := .inl (q2 x)

private def q4 : q1 → q1 → q1
  | .inl d, .inr (i, z) => .inr (i, z + d)
  | _, x => x

private instance : q0.Structure q1 where
  funMap := by
    intro n f v
    change Symbols n at f
    cases f with
    | q10 => exact q3 (v 0)
    | q6 => exact q4 (v 0) (v 1)
  RelMap r := r.elim

private def q5 {α : Type} (x : q0.Term α) : q0.Term α :=
  .func Symbols.q10 (fun _ => x)

private def q6 {α : Type} (d x : q0.Term α) : q0.Term α :=
  .func Symbols.q6 ![d, x]

private def q7 {α : Type} (x : q0.Term α) : q0.Formula α :=
  (q5 x).equal x

private def q8 : q0.Formula Unit := q7 (.var ())

private def q9 {M : Type} [q0.Structure M] (x : M) : Prop :=
  (Structure.funMap (L := q0) Symbols.q10 (fun _ => x) : M) = x

private def q10 {M : Type} [q0.Structure M] (x : M) : M :=
  Structure.funMap (L := q0) Symbols.q10 (fun _ => x)

private def q11 {M : Type} [q0.Structure M] (d x : M) : M :=
  Structure.funMap (L := q0) Symbols.q6 ![d, x]

@[simp] private theorem realize_base {α M : Type} [q0.Structure M]
    (x : q0.Term α) (v : α → M) : (q7 x).Realize v ↔ q9 (x.realize v) := by
  rw [q7, Formula.realize_equal]
  rfl

@[simp] private theorem realize_idx {α M : Type} [q0.Structure M]
    (x : q0.Term α) (v : α → M) : (q5 x).realize v = q10 (x.realize v) := rfl

@[simp] private theorem realize_shift {α M : Type} [q0.Structure M]
    (d x : q0.Term α) (v : α → M) : (q6 d x).realize v = q11 (d.realize v) (x.realize v) := by
  change Structure.funMap (L := q0) Symbols.q6 (fun i => (![d, x] : Fin 2 → q0.Term α) i |>.realize v) = _
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem q12 {M : Type} [q0.Structure M] (x : M) :
    x ∈ realized q8 M ↔ q9 x :=
  realize_base (.var ()) (fun _ => x)

private def q13 (i d : ℤ) : q1 → q1
  | .inl a => .inl a
  | .inr (j, z) => .inr (j, if j = i then z + d else z)

/-- Translate the i-th q15 and fix every point outside it. -/
private def q14 (i d : ℤ) : q1 ≃[q0] q1 where
  toEquiv :=
    { toFun := q13 i d
      invFun := q13 i (-d)
      left_inv := by
        rintro (a | ⟨j, z⟩)
        · rfl
        · by_cases hj : j = i <;> simp [q13, hj, add_assoc]
      right_inv := by
        rintro (a | ⟨j, z⟩)
        · rfl
        · by_cases hj : j = i <;> simp [q13, hj, add_assoc] }
  map_fun' := by
    intro n f v
    cases f with
    | q10 =>
      change q13 i d (q3 (v 0)) = q3 (q13 i d (v 0))
      rcases v 0 with a | ⟨j, z⟩ <;> rfl
    | q6 =>
      change q13 i d (q4 (v 0) (v 1)) =
        q4 (q13 i d (v 0)) (q13 i d (v 1))
      rcases v 0 with a | ⟨j, z⟩ <;> rcases v 1 with b | ⟨k, w⟩
      · rfl
      · by_cases hk : k = i <;> simp [q13, q4, hk, add_right_comm]
      · by_cases hj : j = i <;> simp [q13, q4, hj]
      · by_cases hj : j = i <;> by_cases hk : k = i <;> simp [q13, q4, hj, hk]
  map_rel' r := r.elim

private def q15 (i : ℤ) : Set q1 :=
  Set.range (fun z : ℤ => Sum.inr (i, z))

private theorem q16 {i d : ℤ} {x : q1} (hx : x ∉ q15 i) :
    q14 i d x = x := by
  rcases x with a | ⟨j, z⟩
  · rfl
  · have hj : j ≠ i := by
      rintro rfl
      exact hx ⟨z, rfl⟩
    change q13 i d (.inr (j, z)) = .inr (j, z)
    simp [q13, hj]

private theorem q17 {i : ℤ} {x y : q1} (hx : x ∈ q15 i) (hy : y ∈ q15 i) :
    ∃ d, q14 i d x = y := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  refine ⟨w - z, ?_⟩
  change q13 i (w - z) (.inr (i, z)) = .inr (i, w)
  simp [q13, add_comm z]

private theorem q18 {M : Type} [q0.Structure M] (e : M ≃[q0] M)
    {A : Set M} (he : ∀ a ∈ A, e a = a) (ψ : q0.Formula (Option A)) (x : M) :
    evalAt ψ (e x) ↔ evalAt ψ x := by
  have hv : e ∘ (fun a : Option A => a.elim x Subtype.val) =
      (fun a : Option A => a.elim (e x) Subtype.val) := by
    funext a
    cases a with
    | none => rfl
    | some a => exact he a a.property
  unfold evalAt
  rw [← hv]
  exact StrongHomClass.realize_formula e ψ

/-- A finite parameter set leaves an entire infinite q15 untouched.
At the first step that meets this q15, its points all have the same type. -/
private theorem q19 (B : Finset q1) : ChainCondition q8 B := by
  classical
  intro n chain hdef hstart hend
  obtain ⟨i, hi⟩ := (B.image q2).exists_notMem
  have hb : ∀ x ∈ (B : Set q1), x ∉ q15 i := by
    intro x hx hf
    obtain ⟨z, rfl⟩ := hf
    exact hi (Finset.mem_image.mpr ⟨_, hx, rfl⟩)
  have same_mem (j : Fin (n + 1)) {x y : q1} (hx : x ∈ q15 i) (hy : y ∈ q15 i) :
      y ∈ chain j ↔ x ∈ chain j := by
    obtain ⟨ψ, hψ⟩ := hdef j
    obtain ⟨d, hd⟩ := q17 hx hy
    rw [hψ, Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hd]
    exact q18 (q14 i d) (fun b h => q16 (hb b h)) ψ x
  let q : q1 := .inr (i, 0)
  have hq : q ∈ q15 i := ⟨0, rfl⟩
  have hzero : q ∉ chain 0 := by
    rw [hstart, q12]
    change ¬ (Sum.inl i : q1) = Sum.inr (i, 0)
    simp
  have hlast : q ∈ chain (Fin.last n) := by rw [hend]; exact Set.mem_univ q
  have hcross : ∃ j : Fin n, q ∉ chain j.castSucc ∧ q ∈ chain j.succ := by
    by_contra hn
    have hnone : ∀ j : Fin (n + 1), q ∉ chain j :=
      Fin.induction hzero (fun j hprev hnext => hn ⟨j, hprev, hnext⟩)
    exact hnone (Fin.last n) hlast
  obtain ⟨j, hprev, hnext⟩ := hcross
  refine ⟨j, q15 i, ?_, fun x hx => (same_mem _ hq hx).2 hnext, ?_⟩
  · apply Set.infinite_range_of_injective
    intro z w h
    exact congrArg Prod.snd (Sum.inr.inj h)
  · intro x hx y hy ψ
    obtain ⟨d, hd⟩ := q17 hx hy
    have hfix : ∀ a ∈ chain j.castSucc ∪ (B : Set q1), q14 i d a = a := by
      intro a ha
      apply q16
      intro hf
      rcases ha with ha | ha
      · exact hprev ((same_mem _ hq hf).1 ha)
      · exact hb a ha hf
    rw [← hd]
    exact (q18 (q14 i d) hfix ψ x).symm

/-- Every model of the complete theory inherits the relevant first-order
facts about indices and the translation action. -/
private abbrev q20 : q0.Theory := q0.completeTheory q1

private noncomputable def q21 : q0.Sentence :=
  (q7 (q5 (.var (Sum.inr ()) : q0.Term (Empty ⊕ Unit)))).iAlls Unit

private noncomputable def q22 : q0.Sentence :=
  let p : q0.Term ((Empty ⊕ Unit) ⊕ Unit) := .var (.inl (.inr ()))
  let q : q0.Term ((Empty ⊕ Unit) ⊕ Unit) := .var (.inr ())
  (Formula.imp (q7 (.var (.inr ()) : q0.Term (Empty ⊕ Unit)))
      (((q7 q).not ⊓ (q5 q).equal p).iExs Unit)).iAlls Unit

private noncomputable def q23 : q0.Sentence :=
  let x : q0.Term (Empty ⊕ Fin 2) := .var (.inr 0)
  let y : q0.Term (Empty ⊕ Fin 2) := .var (.inr 1)
  let x' : q0.Term ((Empty ⊕ Fin 2) ⊕ Unit) := .var (.inl (.inr 0))
  let y' : q0.Term ((Empty ⊕ Fin 2) ⊕ Unit) := .var (.inl (.inr 1))
  let a : q0.Term ((Empty ⊕ Fin 2) ⊕ Unit) := .var (.inr ())
  (Formula.imp ((q5 x).equal (q5 y) ⊓ (q7 x).not ⊓ (q7 y).not)
    ((q7 a ⊓ (q6 a x').equal y').iExs Unit)).iAlls (Fin 2)

private theorem q24 {M : Type} [q0.Structure M] :
    (M ⊨ q21) ↔ ∀ x : M, q9 (q10 x) := by
  change Formula.Realize q21 (default : Empty → M) ↔ _
  simp only [q21, Formula.realize_iAlls, realize_base, realize_idx, Term.realize,
    Sum.elim_inr]
  exact ⟨fun h x => h (fun _ => x), fun h v => h (v ())⟩

private theorem q25 {M : Type} [q0.Structure M] :
    (M ⊨ q22) ↔ ∀ p : M, q9 p → ∃ q : M, ¬ q9 q ∧ q10 q = p := by
  change Formula.Realize q22 (default : Empty → M) ↔ _
  simp only [q22, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_base, realize_idx, Term.realize, Sum.elim_inl, Sum.elim_inr]
  exact ⟨fun h p hp => let ⟨v, hv⟩ := h (fun _ => p) hp; ⟨v (), hv⟩,
    fun h v hv => let ⟨q, hq⟩ := h (v ()) hv; ⟨fun _ => q, hq⟩⟩

private theorem q26 {M : Type} [q0.Structure M] :
    (M ⊨ q23) ↔
      ∀ x y : M, q10 x = q10 y → ¬ q9 x → ¬ q9 y → ∃ a : M, q9 a ∧ q11 a x = y := by
  change Formula.Realize q23 (default : Empty → M) ↔ _
  simp only [q23, Formula.realize_iAlls, Formula.realize_imp,
    Formula.realize_iExs, Formula.realize_inf, Formula.realize_not, Formula.realize_equal,
    realize_base, realize_idx, realize_shift, Term.realize, Sum.elim_inl, Sum.elim_inr]
  constructor
  · intro h x y hxy hx hy
    obtain ⟨v, hv⟩ := h ![x, y] ⟨⟨hxy, hx⟩, hy⟩
    exact ⟨v (), hv⟩
  · intro h v ⟨⟨hxy, hx⟩, hy⟩
    obtain ⟨a, ha⟩ := h (v 0) (v 1) hxy hx hy
    exact ⟨fun _ => a, ha⟩

private theorem q27 {M : Type} [q0.Structure M] [M ⊨ q20] (x : M) : q9 (q10 x) :=
  q24.mp (q20.realize_sentence_of_mem (mem_completeTheory.mpr (q24.mpr
    (fun x : q1 => by cases x <;> rfl)))) x

private theorem q28 {M : Type} [q0.Structure M] [M ⊨ q20]
    (p : M) (hp : q9 p) : ∃ q : M, ¬ q9 q ∧ q10 q = p := by
  apply q25.mp (q20.realize_sentence_of_mem (mem_completeTheory.mpr (q25.mpr ?_))) p hp
  rintro (i | ⟨i, z⟩) h
  · exact ⟨.inr (i, 0), by
      change (Sum.inl i : q1) ≠ .inr (i, 0)
      simp, rfl⟩
  · change (Sum.inl i : q1) = .inr (i, z) at h
    cases h

private theorem q29 {M : Type} [q0.Structure M] [M ⊨ q20]
    (x y : M) (hxy : q10 x = q10 y) (hx : ¬ q9 x) (hy : ¬ q9 y) :
    ∃ a : M, q9 a ∧ q11 a x = y := by
  apply q26.mp (q20.realize_sentence_of_mem (mem_completeTheory.mpr (q26.mpr ?_)))
    x y hxy hx hy
  rintro (a | ⟨i, z⟩) (b | ⟨j, w⟩) h hx hy
  · exact (hx rfl).elim
  · exact (hx rfl).elim
  · exact (hy rfl).elim
  · change (Sum.inl i : q1) = .inl j at h
    have hij := Sum.inl.inj h
    subst j
    refine ⟨.inl (w - z), rfl, ?_⟩
    change (Sum.inr (i, z + (w - z)) : q1) = .inr (i, w)
    simp [add_comm z]

/-- Countably many indices and countably many translations per q10 give a countable model. -/
private theorem q30 {M : Type} [q0.Structure M] [M ⊨ q20]
    (h : Cardinal.mk (realized q8 M) = ℵ₀) : Countable M := by
  classical
  let Base := realized q8 M
  haveI : Countable Base := Cardinal.mk_le_aleph0_iff.mp h.le
  have hex (p : Base) := q28 p.val ((q12 p.val).mp p.property)
  choose anchor hanchor hindex using hex
  let enumerate : (Base ⊕ (Base × Base)) → M
    | .inl p => p.val
    | .inr (p, a) => q11 a.val (anchor p)
  apply Function.Surjective.countable (f := enumerate)
  intro q
  by_cases hq : q9 q
  · exact ⟨.inl ⟨q, (q12 q).mpr hq⟩, rfl⟩
  · let p : Base := ⟨q10 q, (q12 (q10 q)).mpr (q27 q)⟩
    obtain ⟨a, ha, heq⟩ := q29 (anchor p) q (hindex p) (hanchor p) hq
    exact ⟨.inr (p, ⟨a, (q12 a).mpr ha⟩), heq⟩

private theorem q31 : ¬ Admits q20 q8 (Cardinal.aleph 1) ℵ₀ := by
  rintro ⟨M, str, hT, hM, hP⟩
  letI := str
  haveI : M ⊨ q20 := hT
  have hle : Cardinal.mk M ≤ ℵ₀ := Cardinal.mk_le_aleph0_iff.mpr (q30 hP)
  rw [hM] at hle
  exact (not_le_of_gt (by
    simpa only [Cardinal.aleph_zero] using
      (Cardinal.aleph_lt_aleph.mpr (show (0 : Ordinal) < 1 by exact zero_lt_one)))) hle

end OMA.S_mo_218458

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_218458.main) := by
  intro h
  apply OMA.S_mo_218458.q31
  exact h _ _ _ ⟨OMA.S_mo_218458.q1, inferInstance, inferInstance,
    OMA.S_mo_218458.q19 ∅⟩ (Cardinal.aleph 1) ℵ₀ le_rfl
    (by simpa only [Cardinal.aleph_zero] using
      (Cardinal.aleph_le_aleph.mpr (show (0 : Ordinal) ≤ 1 by exact zero_le_one)))
