import OMAStatements.S_mo_327422

-- Problem: Hooks, monomers, dimers and Young diagrams: Part II
-- Upstream: formal-conjectures statements/mo-327422.lean:0 (declaration OMA.S_mo_327422.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace H

open Finset Matrix PowerSeries
open scoped BigOperators

-- The grid uses natural column indices so a tail can be embedded by shifting its columns.

abbrev Cell (k : ℕ) := Fin k × ℕ
abbrev q1 (k : ℕ) := Finset (Finset (Cell k))

def Dimer {k : ℕ} (D : Finset (Cell k)) : Prop :=
  ∃ x y : Cell k, D = {x, y} ∧
    ((x.1 = y.1 ∧ x.2 + 1 = y.2) ∨ (x.2 = y.2 ∧ (x.1 : ℕ) + 1 = y.1))

def first {k : ℕ} (D : Finset (Cell k)) : Prop := ∃ c ∈ D, c.2 = 0

def allowed {k : ℕ} (S : Finset (Fin k)) (n : ℕ) (c : Cell k) : Prop :=
  c.2 < n ∧ (c.2 = 0 → c.1 ∉ S)

def matching {α : Type*} [DecidableEq α] (T : Finset (Finset α)) : Prop :=
  ∀ D ∈ T, ∀ E ∈ T, D ≠ E → Disjoint D E

def fits {k : ℕ} (S : Finset (Fin k)) (n : ℕ) (T : q1 k) : Prop :=
  (n = 0 → S = ∅) ∧
    (∀ D ∈ T, Dimer D ∧ ∀ c ∈ D, allowed S n c) ∧ matching T

noncomputable def board {k : ℕ} (S : Finset (Fin k)) (n : ℕ) : Finset (Cell k) := by
  classical
  exact (univ.product (range n)).filter (allowed S n)

@[simp] lemma mem_board {k n : ℕ} {S : Finset (Fin k)} {c : Cell k} :
    c ∈ board S n ↔ allowed S n c := by
  classical
  simp [board, allowed]

noncomputable def tilings {k : ℕ} (S : Finset (Fin k)) (n : ℕ) : Finset (q1 k) := by
  classical
  exact (board S n).powerset.powerset.filter (fits S n)

@[simp] lemma mem_tilings {k n : ℕ} {S : Finset (Fin k)} {T : q1 k} :
    T ∈ tilings S n ↔ fits S n T := by
  classical
  simp only [tilings, mem_filter, mem_powerset]
  exact and_iff_right_of_imp fun h D hD => mem_powerset.mpr fun c hc => mem_board.mpr (h.2.1 D hD |>.2 c hc)

noncomputable def q5 {k : ℕ} (S : Finset (Fin k)) : Finset (q1 k) := by
  classical
  exact (tilings S 2).filter (fun T => ∀ D ∈ T, first D)

@[simp] lemma mem_choices {k : ℕ} {S : Finset (Fin k)} {L : q1 k} :
    L ∈ q5 S ↔ fits S 2 L ∧ ∀ D ∈ L, first D := by
  classical
  simp [q5]

noncomputable def q2 {k : ℕ} (L : q1 k) : Finset (Fin k) := by
  classical
  exact univ.filter (fun i => ∃ D ∈ L, (i, 1) ∈ D)

@[simp] lemma mem_outgoing {k : ℕ} {L : q1 k} {i : Fin k} :
    i ∈ q2 L ↔ ∃ D ∈ L, (i, 1) ∈ D := by
  classical
  simp [q2]

def shift {k : ℕ} : Cell k ↪ Cell k :=
  ⟨fun c => (c.1, c.2 + 1), by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp at h
    simp [h.1, h.2]⟩

@[simp] lemma shift_apply {k : ℕ} (c : Cell k) : shift c = (c.1, c.2 + 1) := rfl

@[simp] lemma map_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (x y : α) : ({x, y} : Finset α).map f = {f x, f y} := by simp

lemma dimer_map_of {k : ℕ} {α : Type*} [DecidableEq α] {e : α ↪ Cell k}
    {D : Finset α} {x y : Cell k} (hxy : D.map e = {x, y}) :
    ∃ x' y' : α, e x' = x ∧ e y' = y ∧ D = {x', y'} := by
  classical
  have hx : x ∈ D.map e := hxy ▸ mem_insert_self _ _
  have hy : y ∈ D.map e := hxy ▸ mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨x', -, rfl⟩ := mem_map.mp hx
  obtain ⟨y', -, rfl⟩ := mem_map.mp hy
  exact ⟨x', y', rfl, rfl, Finset.map_injective e (by simpa only [map_pair] using hxy)⟩

@[simp] lemma dimer_shift {k : ℕ} (D : Finset (Cell k)) :
    Dimer (D.map shift) ↔ Dimer D := by
  constructor
  · rintro ⟨x, y, hxy, h⟩
    obtain ⟨x', y', rfl, rfl, rfl⟩ := dimer_map_of hxy
    exact ⟨x', y', rfl, by simpa using h⟩
  · rintro ⟨x, y, rfl, h⟩
    exact ⟨shift x, shift y, map_pair _ _ _, by simpa using h⟩

@[simp] lemma not_first_shift {k : ℕ} (D : Finset (Cell k)) : ¬ first (D.map shift) := by
  simp [first]

lemma first_dimer_bound {k : ℕ} {D : Finset (Cell k)} (hD : Dimer D)
    (hf : first D) (c : Cell k) (hc : c ∈ D) : c.2 < 2 := by
  obtain ⟨x, y, rfl, hy⟩ := hD
  obtain ⟨z, hz, hz0⟩ := hf
  simp only [mem_insert, mem_singleton] at hz hc
  rcases hy with h | h <;> rcases hz with rfl | rfl <;> rcases hc with rfl | rfl <;> omega

lemma exists_map_of_mem_range {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (s : Finset β) (h : ∀ x ∈ s, x ∈ Set.range e) :
    ∃ t : Finset α, t.map e = s := by
  classical
  let t := s.preimage e e.injective.injOn
  refine ⟨t, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    simpa [t] using hy
  · intro hx
    obtain ⟨y, rfl⟩ := h x hx
    exact mem_map.mpr ⟨y, by simpa [t] using hx, rfl⟩

lemma exists_shift_of_not_first {k : ℕ} (D : Finset (Cell k)) (h : ¬ first D) :
    ∃ E : Finset (Cell k), E.map shift = D := by
  apply exists_map_of_mem_range
  rintro ⟨i, j⟩ hc
  have hj : j ≠ 0 := fun hj => h ⟨(i, j), hc, hj⟩
  exact ⟨(i, j - 1), by simp; omega⟩

def join {k : ℕ} (L R : q1 k) : q1 k := L ∪ R.map (mapEmbedding shift).toEmbedding

lemma matching_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    (f : α ↪ β) (T : Finset (Finset α)) :
    matching (T.map (mapEmbedding f).toEmbedding) ↔ matching T := by
  constructor
  · intro h D hD E hE hne
    exact (Finset.disjoint_map f).mp (h _ (mem_map_of_mem _ hD) _ (mem_map_of_mem _ hE)
      (fun hEq => hne (map_injective f hEq)))
  · intro h D hD E hE hne
    obtain ⟨D', hD', rfl⟩ := mem_map.mp hD
    obtain ⟨E', hE', rfl⟩ := mem_map.mp hE
    exact (Finset.disjoint_map f).mpr (h _ hD' _ hE' (fun a => hne (congrArg _ a)))

lemma join_injective {k : ℕ} {L R L' R' : q1 k}
    (hl : ∀ D ∈ L, first D) (hl' : ∀ D ∈ L', first D)
    (h : join L R = join L' R') : L = L' ∧ R = R' := by
  classical
  have cut (A B : q1 k) (ha : ∀ D ∈ A, first D) :
      (join A B).filter first = A ∧
      (join A B).filter (fun D => ¬ first D) = B.map (mapEmbedding shift).toEmbedding := by
    have hm D (hd : D ∈ B.map (mapEmbedding shift).toEmbedding) : ¬ first D := by
      obtain ⟨E, -, rfl⟩ := mem_map.mp hd
      exact not_first_shift E
    constructor <;> ext D <;> simp only [join, mem_filter, mem_union]
    · exact ⟨fun ⟨h, hf⟩ => h.resolve_right (fun q => hm D q hf),
        fun h => ⟨Or.inl h, ha D h⟩⟩
    · exact ⟨fun ⟨h, hf⟩ => h.resolve_left (fun q => hf (ha D q)),
        fun h => ⟨Or.inr h, hm D h⟩⟩
  have a := cut L R hl
  have b := cut L' R' hl'
  rw [h] at a
  exact ⟨a.1.symm.trans b.1, map_injective _ (a.2.symm.trans b.2)⟩

lemma fits_join {k n : ℕ} {S : Finset (Fin k)} {L R : q1 k}
    (hL : L ∈ q5 S) (hR : fits (q2 L) n R) :
    fits S (n + 1) (join L R) := by
  obtain ⟨⟨_, hL, hmL⟩, hf⟩ := mem_choices.mp hL
  obtain ⟨hz, hR, hmR⟩ := hR
  have hl (D : Finset (Cell k)) (hD : D ∈ L) (c : Cell k) (hc : c ∈ D) :
      allowed S (n + 1) c := by
    obtain ⟨hc2, hcS⟩ := (hL D hD).2 c hc
    refine ⟨?_, hcS⟩
    by_cases hn : n = 0
    · have hn1 : c.2 ≠ 1 := by
        intro he
        have hh : c.1 ∈ q2 L := mem_outgoing.mpr ⟨D, hD, by
          convert hc using 1
          exact Prod.ext rfl he.symm⟩
        simp [hz hn] at hh
      omega
    · omega
  have hr (D : Finset (Cell k)) (hD : D ∈ R.map (mapEmbedding shift).toEmbedding) :
      Dimer D ∧ ∀ c ∈ D, allowed S (n + 1) c := by
    obtain ⟨E, hE, rfl⟩ := mem_map.mp hD
    refine ⟨(dimer_shift _).mpr (hR E hE).1, ?_⟩
    intro c hc
    obtain ⟨c', hc', rfl⟩ := mem_map.mp hc
    simp only [shift_apply, allowed, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      false_implies, and_true]
    exact Nat.add_lt_add_right ((hR E hE).2 c' hc').1 1
  have cross (D : Finset (Cell k)) (hD : D ∈ L) (E : Finset (Cell k))
      (hE : E ∈ R.map (mapEmbedding shift).toEmbedding) : Disjoint D E := by
    rw [Finset.disjoint_left]
    intro c hc he
    obtain ⟨E', hE', rfl⟩ := mem_map.mp hE
    obtain ⟨c', hc', rfl⟩ := mem_map.mp he
    have hsmall := (hL D hD).2 (shift c') hc |>.1
    have hzero : c'.2 = 0 := by simp at hsmall; omega
    have hm := (hR E' hE').2 c' hc' |>.2 hzero
    apply hm
    exact mem_outgoing.mpr ⟨D, hD, by simpa [hzero] using hc⟩
  refine ⟨by omega, ?_, ?_⟩
  · intro D hD
    rcases mem_union.mp hD with hD | hD
    · exact ⟨(hL D hD).1, hl D hD⟩
    · exact hr D hD
  · have hmR' := (matching_map shift R).mpr hmR
    intro D hD E hE hne
    rcases mem_union.mp hD with hD | hD <;> rcases mem_union.mp hE with hE | hE
    · exact hmL D hD E hE hne
    · exact cross D hD E hE
    · exact (cross E hE D hD).symm
    · exact hmR' D hD E hE hne



-- Cut a tiling at the first column. The q2 rows are already occupied in the tail.

lemma fits_split {k n : ℕ} {S : Finset (Fin k)} {T : q1 k}
    (hT : fits S (n + 1) T) :
    ∃ L ∈ q5 S, ∃ R ∈ tilings (q2 L) n, join L R = T := by
  classical
  let L := T.filter first
  let U := T.filter (fun D => ¬ first D)
  obtain ⟨R, hR⟩ : ∃ R : q1 k, R.map (mapEmbedding shift).toEmbedding = U := by
    apply exists_map_of_mem_range
    intro D hD
    obtain ⟨E, he⟩ := exists_shift_of_not_first D (mem_filter.mp hD).2
    exact ⟨E, he⟩
  have hsubL : L ⊆ T := filter_subset _ _
  have hsubR : R.map (mapEmbedding shift).toEmbedding ⊆ T := hR ▸ filter_subset _ _
  have hf D (hD : D ∈ L) := (mem_filter.mp hD).2
  have hmL : matching L :=
    fun D hD E hE hne => hT.2.2 D (hsubL hD) E (hsubL hE) hne
  have hr (D : Finset (Cell k)) (hD : D ∈ R) :
      D.map shift ∈ T := hsubR (mem_map_of_mem _ hD)
  refine ⟨L, mem_choices.mpr ⟨⟨by omega, ?_, hmL⟩, hf⟩, R, mem_tilings.mpr ?_, ?_⟩
  · intro D hD
    obtain ⟨hd, hc⟩ := hT.2.1 D (hsubL hD)
    exact ⟨hd, fun c h => ⟨first_dimer_bound hd (hf D hD) c h, (hc c h).2⟩⟩
  · refine ⟨?_, ?_, (matching_map shift R).mp ?_⟩
    · intro hn
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨D, hD, hc⟩ := mem_outgoing.mp hi
      have hh := (hT.2.1 D (hsubL hD)).2 (i, 1) hc |>.1
      simp [hn] at hh
    · intro D hD
      obtain ⟨hd, hc⟩ := hT.2.1 (D.map shift) (hr D hD)
      refine ⟨(dimer_shift D).mp hd, ?_⟩
      intro c he
      have hce : shift c ∈ D.map shift := mem_map_of_mem _ he
      refine ⟨Nat.lt_of_add_lt_add_right (hc (shift c) hce).1, ?_⟩
      intro hzero hin
      obtain ⟨E, hE, hE'⟩ := mem_outgoing.mp hin
      have hh : E ≠ D.map shift := fun eq => not_first_shift D (eq ▸ hf E hE)
      have hdj := hT.2.2 E (hsubL hE) (D.map shift) (hr D hD) hh
      exact Finset.disjoint_left.mp hdj (by simpa [hzero] using hE') hce
    · intro D hD E hE hne
      exact hT.2.2 D (hsubR hD) E (hsubR hE) hne
  · rw [join, hR]
    exact filter_union_filter_not_eq _ _

lemma sum_split {k n : ℕ} {S : Finset (Fin k)} (f : q1 k → ℚ) :
    ∑ T ∈ tilings S (n + 1), f T =
      ∑ L ∈ q5 S, ∑ R ∈ tilings (q2 L) n, f (join L R) := by
  classical
  rw [Finset.sum_sigma' (s := q5 S) (t := fun L => tilings (q2 L) n) (f := fun L R => f (join L R))]
  symm
  refine Finset.sum_bij (fun p _ => join p.1 p.2) ?_ ?_ ?_ ?_
  · rintro ⟨L, R⟩ h
    obtain ⟨hL, hR⟩ := mem_sigma.mp h
    exact mem_tilings.mpr (fits_join hL (mem_tilings.mp hR))
  · rintro ⟨L, R⟩ h ⟨L', R'⟩ h' he
    obtain ⟨rfl, rfl⟩ := join_injective (mem_choices.mp (mem_sigma.mp h).1).2
      (mem_choices.mp (mem_sigma.mp h').1).2 he
    rfl
  · intro T hT
    obtain ⟨L, hL, R, hR, rfl⟩ := fits_split (mem_tilings.mp hT)
    exact ⟨⟨L, R⟩, mem_sigma.mpr ⟨hL, hR⟩, rfl⟩
  · intros
    rfl

def uncovered {k : ℕ} (T : q1 k) (c : Cell k) : Prop :=
  ∀ D ∈ T, c ∉ D

noncomputable def monomers {k : ℕ} (S : Finset (Fin k)) (n : ℕ) (T : q1 k) :
    Finset (Cell k) := by
  classical
  exact (board S n).filter (uncovered T)

@[simp] lemma mem_monomers {k n : ℕ} {S : Finset (Fin k)} {T : q1 k} {c : Cell k} :
    c ∈ monomers S n T ↔ allowed S n c ∧ uncovered T c := by
  classical
  simp [monomers]

lemma head_uncovered_shift {k : ℕ} (R : q1 k) (c : Cell k) (h : c.2 = 0) :
    uncovered (R.map (mapEmbedding shift).toEmbedding) c := by
  intro D hD hc
  obtain ⟨E, -, rfl⟩ := mem_map.mp hD
  obtain ⟨x, -, rfl⟩ := mem_map.mp hc
  simp at h

lemma uncovered_join {k : ℕ} (L R : q1 k) (c : Cell k) :
    uncovered (join L R) c ↔
      uncovered L c ∧ uncovered (R.map (mapEmbedding shift).toEmbedding) c := by
  simp [uncovered, join, or_imp, forall_and]

lemma shift_uncovered {k : ℕ} (R : q1 k) (c : Cell k) :
    uncovered (R.map (mapEmbedding shift).toEmbedding) (shift c) ↔ uncovered R c := by
  constructor
  · intro h D hD hc
    exact h _ (mem_map_of_mem _ hD) (mem_map_of_mem _ hc)
  · intro h D hD hc
    obtain ⟨E, hE, rfl⟩ := mem_map.mp hD
    exact h E hE ((mem_map' _).mp hc)

lemma monomers_join {k n : ℕ} {S : Finset (Fin k)} {L R : q1 k}
    (hL : L ∈ q5 S) :
    monomers S (n + 1) (join L R) =
      monomers S 1 L ∪ (monomers (q2 L) n R).map shift := by
  classical
  ext ⟨i, j⟩
  cases j with
  | zero =>
    have hmap : (i, 0) ∉ (monomers (q2 L) n R).map shift := by simp
    simp [hmap, allowed, uncovered_join, head_uncovered_shift]
  | succ j =>
    have hmap : (i, j + 1) ∈ (monomers (q2 L) n R).map shift ↔
        (i, j) ∈ monomers (q2 L) n R := by
      change shift (i, j) ∈ _ ↔ _
      simp
    have hhead : uncovered L (shift (i, j)) ↔ (j = 0 → i ∉ q2 L) := by
      constructor
      · intro hu hz hm
        obtain ⟨D, hD, hc⟩ := mem_outgoing.mp hm
        exact hu D hD (by simpa [hz] using hc)
      · intro hu D hD hc
        have hb := (mem_choices.mp hL).1.2.1 D hD |>.2 (shift (i, j)) hc |>.1
        simp at hb
        exact hu (by omega) (mem_outgoing.mpr ⟨D, hD, by
          have hzero : j = 0 := by omega
          simpa [hzero] using hc⟩)
    change shift (i, j) ∈ _ ↔ _
    rw [mem_monomers, uncovered_join, shift_uncovered, hhead, mem_union]
    change (_ ∧ _) ↔ (i, j + 1) ∈ monomers S 1 L ∨ _
    rw [hmap, mem_monomers]
    simp [allowed, and_assoc]

lemma disjoint_monomers_shift {k n : ℕ} (S S' : Finset (Fin k)) (L R : q1 k) :
    Disjoint (monomers S 1 L) ((monomers S' n R).map shift) := by
  rw [Finset.disjoint_left]
  intro c hc he
  obtain ⟨x, -, rfl⟩ := mem_map.mp he
  have hh := (mem_monomers.mp hc).1.1
  simp at hh

lemma disjoint_join {k : ℕ} {S : Finset (Fin k)} {L R : q1 k}
    (hL : L ∈ q5 S) : Disjoint L (R.map (mapEmbedding shift).toEmbedding) := by
  rw [Finset.disjoint_left]
  intro D hd he
  obtain ⟨E, -, rfl⟩ := mem_map.mp he
  exact not_first_shift E ((mem_choices.mp hL).2 _ hd)

def hookQ {k : ℕ} (n : ℕ) (c : Cell k) : ℚ :=
  (n : ℚ) - c.2 + k - (c.1 : ℕ) - 1

@[simp] lemma hookQ_shift {k n : ℕ} (c : Cell k) :
    hookQ (n + 1) (shift c) = hookQ n c := by
  simp [hookQ, Nat.cast_add]

noncomputable def mass {k : ℕ} (S : Finset (Fin k)) (n : ℕ) (T : q1 k) : ℚ :=
  (∑ c ∈ monomers S n T, hookQ n c) + ∑ D ∈ T, ∏ c ∈ D, hookQ n c

noncomputable def localMass {k : ℕ} (S : Finset (Fin k)) (n : ℕ) (L : q1 k) : ℚ :=
  (∑ c ∈ monomers S 1 L, hookQ (n + 1) c) + ∑ D ∈ L, ∏ c ∈ D, hookQ (n + 1) c

lemma mass_join {k n : ℕ} {S : Finset (Fin k)} {L R : q1 k}
    (hL : L ∈ q5 S) :
    mass S (n + 1) (join L R) = localMass S n L + mass (q2 L) n R := by
  classical
  rw [mass, monomers_join hL, sum_union (disjoint_monomers_shift S (q2 L) L R),
    join, sum_union (disjoint_join hL)]
  simp only [localMass, mass, sum_map, mapEmbedding_apply, RelEmbedding.coe_toEmbedding,
    prod_map, hookQ_shift]
  abel

noncomputable def count {k : ℕ} (S : Finset (Fin k)) (n : ℕ) : ℚ :=
  ∑ _T ∈ tilings S n, 1

noncomputable def total {k : ℕ} (S : Finset (Fin k)) (n : ℕ) : ℚ :=
  ∑ T ∈ tilings S n, mass S n T

lemma count_step {k n : ℕ} (S : Finset (Fin k)) :
    count S (n + 1) = ∑ L ∈ q5 S, count (q2 L) n := by
  exact sum_split (fun _ => 1)

lemma total_step {k n : ℕ} (S : Finset (Fin k)) :
    total S (n + 1) = ∑ L ∈ q5 S,
      (total (q2 L) n + localMass S n L * count (q2 L) n) := by
  classical
  rw [total, sum_split]
  apply sum_congr rfl
  intro L hL
  simp only [mass_join hL, sum_add_distrib, total, count, mul_sum, mul_one]
  exact add_comm _ _



-- The ambient grid representation agrees with the original finite rectangle.

def rect {k n : ℕ} : Fin k × Fin n ↪ Cell k :=
  ⟨fun c => (c.1, c.2), by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    simp at h
    exact Prod.ext h.1 (Fin.ext h.2)⟩

@[simp] lemma rect_apply {k n : ℕ} (c : Fin k × Fin n) : rect c = (c.1, (c.2 : ℕ)) := rfl

@[simp] lemma dimer_rect {k n : ℕ} (D : Finset (Fin k × Fin n)) :
    Dimer (D.map rect) ↔ OMA.S_mo_327422.IsDomino D := by
  constructor
  · rintro ⟨x, y, hxy, h⟩
    obtain ⟨x', y', rfl, rfl, rfl⟩ := dimer_map_of hxy
    refine ⟨x', y', rfl, ?_⟩
    simpa [Fin.val_inj] using h
  · rintro ⟨x, y, rfl, h⟩
    exact ⟨rect x, rect y, map_pair _ _ _, by simpa [Fin.val_inj] using h⟩

lemma fits_rect {k n : ℕ} (T : Finset (Finset (Fin k × Fin n))) :
    fits ∅ n (T.map (mapEmbedding rect).toEmbedding) ↔ OMA.S_mo_327422.IsTiling T := by
  unfold fits OMA.S_mo_327422.IsTiling
  rw [matching_map]
  simp only [eq_self, imp_true_iff, true_and]
  constructor
  · intro h
    refine ⟨?_, h.2⟩
    intro D hD
    exact (dimer_rect D).mp (h.1 _ (mem_map_of_mem _ hD)).1
  · intro h
    refine ⟨?_, h.2⟩
    intro D hD
    obtain ⟨E, hE, rfl⟩ := mem_map.mp hD
    refine ⟨(dimer_rect E).mpr (h.1 E hE), ?_⟩
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hc
    exact ⟨x.2.isLt, by simp⟩

lemma rect_surj {k n : ℕ} {T : q1 k} (hT : fits ∅ n T) :
    ∃ R : Finset (Finset (Fin k × Fin n)), R.map (mapEmbedding rect).toEmbedding = T := by
  apply exists_map_of_mem_range
  intro D hD
  apply exists_map_of_mem_range rect D
  rintro ⟨i, j⟩ hj
  exact ⟨(i, ⟨j, (hT.2.1 D hD).2 (i, j) hj |>.1⟩), rfl⟩

lemma hook_rect {k n : ℕ} (c : Fin k × Fin n) :
    hookQ n (rect c) = (OMA.S_mo_327422.hook k n c : ℚ) := by
  have hc := c.2.isLt
  have hr := c.1.isLt
  unfold hookQ OMA.S_mo_327422.hook
  simp only [rect_apply]
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

lemma monomers_rect {k n : ℕ} (T : Finset (Finset (Fin k × Fin n))) :
    monomers ∅ n (T.map (mapEmbedding rect).toEmbedding) =
      (univ.filter (fun c => ∀ D ∈ T, c ∉ D)).map rect := by
  classical
  ext c
  rw [mem_monomers]
  constructor
  · rintro ⟨hj, hu⟩
    let x : Fin k × Fin n := (c.1, ⟨c.2, hj.1⟩)
    refine mem_map.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [x]⟩
    intro D hD hc
    exact hu (D.map rect) (mem_map_of_mem _ hD) (by
      simpa [x] using mem_map_of_mem rect hc)
  · intro h
    obtain ⟨x, hx, rfl⟩ := mem_map.mp h
    refine ⟨⟨x.2.isLt, by simp⟩, ?_⟩
    intro D hD hd
    obtain ⟨E, hE, rfl⟩ := mem_map.mp hD
    exact (mem_filter.mp hx).2 E hE ((mem_map' _).mp hd)

lemma mass_rect {k n : ℕ} (T : Finset (Finset (Fin k × Fin n))) :
    mass ∅ n (T.map (mapEmbedding rect).toEmbedding) =
      (OMA.S_mo_327422.weight T : ℚ) := by
  classical
  rw [mass, monomers_rect]
  simp only [OMA.S_mo_327422.weight, sum_map, prod_map, hook_rect,
    mapEmbedding_apply, RelEmbedding.coe_toEmbedding, Nat.cast_add, Nat.cast_sum, Nat.cast_prod]

lemma total_rect (k n : ℕ) :
    total (∅ : Finset (Fin k)) n = (OMA.S_mo_327422.b n k : ℚ) := by
  classical
  rw [total, OMA.S_mo_327422.b, Nat.cast_sum]
  symm
  refine sum_bij (fun T _ => T.map (mapEmbedding rect).toEmbedding) ?_ ?_ ?_ ?_
  · intro T hT
    exact mem_tilings.mpr ((fits_rect T).mpr (mem_filter.mp hT).2)
  · intro T _ T' _ h
    exact map_injective _ h
  · intro T hT
    obtain ⟨R, rfl⟩ := rect_surj (mem_tilings.mp hT)
    exact ⟨R, mem_filter.mpr ⟨mem_univ _, (fits_rect R).mp (mem_tilings.mp hT)⟩, rfl⟩
  · intro T _
    exact (mass_rect T).symm


open Finset Matrix PowerSeries

-- A constant matrix recurrence gives a polynomial denominator via the adjugate.

lemma series_step (f : ℕ → ℚ) :
    PowerSeries.mk f = C (f 0) + X * PowerSeries.mk (fun n => f (n + 1)) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [coeff_succ_X_mul, coeff_succ_C]

lemma series_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (f : ℕ → ι → ℚ) (h : ∀ n, f (n + 1) = A *ᵥ f n)
    (i : ι) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧
      PowerSeries.mk (fun n => f n i) * (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) := by
  classical
  let F : ι → PowerSeries ℚ := fun i => PowerSeries.mk (fun n => f n i)
  let B : Matrix ι ι (Polynomial ℚ) := 1 - (Polynomial.X : Polynomial ℚ) • A.map Polynomial.C
  let ψ := Polynomial.coeToPowerSeries.ringHom (R := ℚ)
  let B' := ψ.mapMatrix B
  have hB : B' = 1 - (X : PowerSeries ℚ) • A.map (PowerSeries.C (R := ℚ)) := by
    apply Matrix.ext
    intro j k
    simp only [B', B, RingHom.mapMatrix_apply, Matrix.sub_apply, Matrix.one_apply,
      Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_sub, map_mul, ψ,
      Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
    split_ifs <;> simp
  have hstep (j : ι) :
      F j = C (f 0 j) + X * ((A.map PowerSeries.C) *ᵥ F) j := by
    rw [show F j = PowerSeries.mk (fun n => f n j) from rfl, series_step]
    congr 2
    ext n
    simp only [F, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, coeff_C_mul, coeff_mk]
    exact congrFun (h n) j
  have hsys : B' *ᵥ F = fun j => ψ (Polynomial.C (f 0 j)) := by
    rw [hB, sub_mulVec, one_mulVec, smul_mulVec]
    funext j
    change F j - X * ((A.map C) *ᵥ F) j = _
    rw [hstep j]
    simp [ψ]
  let p := (adjugate B') *ᵥ (B' *ᵥ F)
  have hp₁ : p i = ψ (((adjugate B) *ᵥ fun j => Polynomial.C (f 0 j)) i) := by
    dsimp only [p]
    rw [hsys, ← ψ.map_adjugate B]
    exact (ψ.map_mulVec (adjugate B) (fun j => Polynomial.C (f 0 j)) i).symm
  have hp₂ : p i = F i * ψ B.det := by
    dsimp only [p]
    rw [Matrix.mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
    change B'.det * F i = F i * ψ B.det
    rw [mul_comm, ψ.map_det]
  refine ⟨((adjugate B) *ᵥ fun j => Polynomial.C (f 0 j)) i, B.det, ?_, hp₂.symm.trans hp₁⟩
  change Polynomial.constantCoeff B.det ≠ 0
  rw [RingHom.map_det (Polynomial.constantCoeff (R := ℚ)) B]
  have hzero : (Polynomial.constantCoeff (R := ℚ)).mapMatrix B = 1 := by
    apply Matrix.ext
    intro j k
    by_cases hj : j = k <;> simp [B, Matrix.one_apply, smul_eq_mul, hj]
  rw [hzero, Matrix.det_one]
  exact one_ne_zero


open Finset Matrix

-- Track the count, its first two moments in the width, and the total weight.

def offset {k : ℕ} (c : Cell k) : ℚ := (k : ℚ) - (c.1 : ℕ) - c.2

lemma hookQ_add_offset {k n : ℕ} (c : Cell k) :
    hookQ (n + 1) c = (n : ℚ) + offset c := by
  simp [hookQ, offset]
  ring

noncomputable def mass0 {k : ℕ} (S : Finset (Fin k)) (L : q1 k) : ℚ :=
  (∑ c ∈ monomers S 1 L, offset c) + ∑ D ∈ L, ∏ c ∈ D, offset c

noncomputable def mass1 {k : ℕ} (S : Finset (Fin k)) (L : q1 k) : ℚ :=
  ((monomers S 1 L).card : ℚ) + ∑ D ∈ L, ∑ c ∈ D, offset c

lemma quadratic_localMass {k n : ℕ} {S : Finset (Fin k)} {L : q1 k}
    (hL : L ∈ q5 S) :
    localMass S n L = mass0 S L + mass1 S L * (n : ℚ) + (L.card : ℚ) * (n : ℚ)^2 := by
  classical
  have hdim (D : Finset (Cell k)) (hD : D ∈ L) :
      (∏ c ∈ D, hookQ (n + 1) c) =
        (∏ c ∈ D, offset c) + (∑ c ∈ D, offset c) * (n : ℚ) + (n : ℚ)^2 := by
    obtain ⟨x, y, rfl, hxy⟩ := (mem_choices.mp hL).1.2.1 D hD |>.1
    have hne : x ≠ y := by
      rintro rfl
      rcases hxy with h | h <;> omega
    simp [hne, hookQ_add_offset]
    ring
  unfold localMass mass0 mass1
  rw [sum_congr rfl hdim]
  simp_rw [hookQ_add_offset, sum_add_distrib, add_mul, sum_mul, sum_const, nsmul_eq_mul]
  ring

abbrev State (k : ℕ) := Finset (Fin k) × Fin 4

noncomputable def localStep {k : ℕ} (S : Finset (Fin k)) (L : q1 k) (f : Fin 4 → ℚ) :
    Fin 4 → ℚ :=
  ![f 0, f 0 + f 1, f 0 + 2 * f 1 + f 2,
      f 3 + mass0 S L * f 0 + mass1 S L * f 1 + (L.card : ℚ) * f 2]

noncomputable def transition (k : ℕ) : (State k → ℚ) →ₗ[ℚ] State k → ℚ where
  toFun f p := ∑ L ∈ q5 p.1, localStep p.1 L (fun j => f (q2 L, j)) p.2
  map_add' f g := by
    ext ⟨S, i⟩
    change (∑ L ∈ q5 S, localStep S L
      (fun j => f (q2 L, j) + g (q2 L, j)) i) =
      (∑ L ∈ q5 S, localStep S L (fun j => f (q2 L, j)) i) +
        ∑ L ∈ q5 S, localStep S L (fun j => g (q2 L, j)) i
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro L _
    fin_cases i <;> simp [localStep] <;> ring
  map_smul' r f := by
    ext ⟨S, i⟩
    change (∑ L ∈ q5 S, localStep S L
      (fun j => r * f (q2 L, j)) i) =
      r * ∑ L ∈ q5 S, localStep S L (fun j => f (q2 L, j)) i
    rw [mul_sum]
    apply sum_congr rfl
    intro L _
    fin_cases i <;> simp [localStep] <;> ring

noncomputable def states (k n : ℕ) (p : State k) : ℚ :=
  ![count p.1 n, (n : ℚ) * count p.1 n, (n : ℚ)^2 * count p.1 n, total p.1 n] p.2

lemma states_step (k n : ℕ) :
    states k (n + 1) = transition k (states k n) := by
  funext ⟨S, i⟩
  change states k (n + 1) (S, i) =
    ∑ L ∈ q5 S, localStep S L (fun j => states k n (q2 L, j)) i
  fin_cases i
  · simp [states, localStep, count_step]
  · simp [states, localStep]
    rw [count_step, mul_sum]
    apply sum_congr rfl
    intro L _
    ring
  · simp [states, localStep]
    rw [count_step, mul_sum]
    apply sum_congr rfl
    intro L _
    ring
  · simp [states, localStep, total_step]
    apply sum_congr rfl
    intro L hL
    rw [quadratic_localMass hL]
    ring

lemma weighted_series_rational (k : ℕ) :
    ∃ P Q : Polynomial ℚ, Q.coeff 0 ≠ 0 ∧
      PowerSeries.mk (fun n => total (∅ : Finset (Fin k)) n) *
        (Q : PowerSeries ℚ) = (P : PowerSeries ℚ) := by
  classical
  have h (n : ℕ) : states k (n + 1) = LinearMap.toMatrix' (transition k) *ᵥ states k n := by
    rw [LinearMap.toMatrix'_mulVec, states_step]
  simpa [states] using series_matrix _ _ h (∅, 3)



-- For one row the only possible first-column dimer is q4.

abbrev q3 : Finset (Fin 1) := ∅
abbrev FullMask : Finset (Fin 1) := {0}

def q4 : Finset (Cell 1) := {(0, 0), (0, 1)}

lemma first_row_dimer {D : Finset (Cell 1)} (hD : Dimer D) (hf : first D) :
    D = q4 := by
  obtain ⟨x, y, rfl, hxy⟩ := hD
  obtain ⟨c, hc, hz⟩ := hf
  have hj : x.2 + 1 = y.2 := by
    rcases hxy with h | h
    · exact h.2
    · have he : x.1 = y.1 := Subsingleton.elim _ _
      rw [he] at h
      omega
  have hx : x.2 = 0 := by
    simp only [mem_insert, mem_singleton] at hc
    rcases hc with rfl | rfl <;> omega
  have xeq : x = (0, 0) := Prod.ext (Subsingleton.elim _ _) hx
  have yeq : y = (0, 1) := Prod.ext (Subsingleton.elim _ _) (by omega)
  simp [q4, xeq, yeq]

lemma row_choices_cases {S : Finset (Fin 1)} {L : q1 1} (h : L ∈ q5 S) :
    L = ∅ ∨ L = {q4} := by
  classical
  have hh D (hD : D ∈ L) : D = q4 :=
    first_row_dimer ((mem_choices.mp h).1.2.1 D hD).1 ((mem_choices.mp h).2 D hD)
  by_cases hmem : q4 ∈ L
  · right
    ext D
    simp only [mem_singleton]
    exact ⟨hh D, fun he => he ▸ hmem⟩
  · left
    exact eq_empty_iff_forall_notMem.mpr fun D hD => hmem (hh D hD ▸ hD)

lemma empty_mem_choices {k : ℕ} (S : Finset (Fin k)) : ∅ ∈ q5 S := by
  classical
  simp [fits, matching]

lemma horizontal_mem_choices : {(q4)} ∈ q5 q3 := by
  classical
  rw [mem_choices]
  refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
  · intro D hD
    obtain rfl := mem_singleton.mp hD
    refine ⟨⟨(0, 0), (0, 1), rfl, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    simp [q4, allowed]
  · simp [matching]
  · simp [first, q4]

lemma horizontal_not_mem_choices : ¬ ({q4} : q1 1) ∈ q5 FullMask := by
  intro h
  have hh := ((mem_choices.mp h).1.2.1 q4 (mem_singleton_self _)).2
    (0, 0) (mem_insert_self _ _) |>.2 rfl
  exact hh (mem_singleton_self _)

lemma choices_empty_mask : q5 q3 = {∅, {q4}} := by
  classical
  ext L
  simp only [mem_insert, mem_singleton]
  exact ⟨row_choices_cases, fun h => by
    rcases h with rfl | rfl
    · exact empty_mem_choices _
    · exact horizontal_mem_choices⟩

lemma choices_full_mask : q5 FullMask = {∅} := by
  classical
  ext L
  simp only [mem_singleton]
  exact ⟨fun h => (row_choices_cases h).resolve_right
    (fun he => horizontal_not_mem_choices (he ▸ h)), fun he => he ▸ empty_mem_choices _⟩

@[simp] lemma outgoing_empty {k : ℕ} : q2 (∅ : q1 k) = ∅ := by
  ext i
  simp

@[simp] lemma outgoing_horizontal : q2 ({q4} : q1 1) = FullMask := by
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [q4]

lemma row_monomers_empty : monomers q3 1 (∅ : q1 1) = {(0, 0)} := by
  ext ⟨i, j⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [allowed, uncovered]

lemma row_monomers_full : monomers FullMask 1 (∅ : q1 1) = ∅ := by
  ext ⟨i, j⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [allowed, uncovered]

lemma row_monomers_horizontal : monomers q3 1 ({q4} : q1 1) = ∅ := by
  ext ⟨i, j⟩
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simp [allowed, uncovered, q4]
  omega

@[simp] lemma row_local_empty (n : ℕ) :
    localMass q3 n (∅ : q1 1) = (n : ℚ) + 1 := by
  simp [localMass, row_monomers_empty, hookQ]

@[simp] lemma row_local_full (n : ℕ) :
    localMass FullMask n (∅ : q1 1) = 0 := by
  simp [localMass, row_monomers_full]

@[simp] lemma row_local_horizontal (n : ℕ) :
    localMass q3 n ({q4} : q1 1) = ((n : ℚ) + 1) * (n : ℚ) := by
  have hne : ((0, 0) : Cell 1) ≠ (0, 1) := by simp
  rw [localMass, row_monomers_horizontal]
  simp [q4, hne, hookQ]

lemma row_count_empty_step (n : ℕ) :
    count q3 (n + 1) = count q3 n + count FullMask n := by
  classical
  have hne : (∅ : q1 1) ∉ ({ {q4} } : Finset (q1 1)) := by simp
  rw [count_step, choices_empty_mask, sum_insert hne]
  simp

lemma row_count_full_step (n : ℕ) :
    count FullMask (n + 1) = count q3 n := by
  rw [count_step, choices_full_mask]
  simp

lemma row_total_empty_step (n : ℕ) :
    total q3 (n + 1) =
      total q3 n + ((n : ℚ) + 1) * count q3 n +
        total FullMask n + (((n : ℚ) + 1) * (n : ℚ)) * count FullMask n := by
  classical
  have hne : (∅ : q1 1) ∉ ({ {q4} } : Finset (q1 1)) := by simp
  rw [total_step, choices_empty_mask, sum_insert hne]
  simp
  ring

lemma row_total_full_step (n : ℕ) :
    total FullMask (n + 1) = total q3 n := by
  rw [total_step, choices_full_mask]
  simp

lemma tilings_zero {k : ℕ} (S : Finset (Fin k)) :
    tilings S 0 = if S = ∅ then {∅} else ∅ := by
  classical
  ext T
  simp only [mem_tilings]
  by_cases hs : S = ∅
  · simp only [hs, if_pos, mem_singleton]
    constructor
    · intro h
      apply eq_empty_iff_forall_notMem.mpr
      intro D hD
      obtain ⟨⟨x, y, rfl, _⟩, hb⟩ := h.2.1 D hD
      exact Nat.not_lt_zero _ (hb x (mem_insert_self _ _)).1
    · rintro rfl
      simp [fits, matching]
  · simp [hs, fits]

@[simp] lemma row_count_empty_zero : count q3 0 = 1 := by
  simp [count, tilings_zero]

@[simp] lemma row_count_full_zero : count FullMask 0 = 0 := by
  simp [count, tilings_zero]

@[simp] lemma total_zero {k : ℕ} (S : Finset (Fin k)) : total S 0 = 0 := by
  classical
  by_cases h : S = ∅
  · have hm : monomers S 0 (∅ : q1 k) = ∅ := by
      ext c
      simp [allowed]
    simp [total, tilings_zero, h, mass, h ▸ hm]
  · simp [total, tilings_zero, h]


open Finset PowerSeries

-- Formal differentiation accounts for the hook factors in the one-row recurrence.

lemma row_series_formula :
    PowerSeries.mk (total q3) * (1 - X - X ^ 2) ^ 4 =
      X * (1 + X + 5 * X ^ 3 - 3 * X ^ 4) := by
  let N := PowerSeries.mk (count q3)
  let U := PowerSeries.mk (count FullMask)
  let B := PowerSeries.mk (total q3)
  let V := PowerSeries.mk (total FullMask)
  let D : PowerSeries ℚ := 1 - X - X ^ 2
  let d := PowerSeries.derivative ℚ
  have hU : U = X * N := by
    calc
      U = C (count FullMask 0) + X * PowerSeries.mk (fun n => count FullMask (n + 1)) :=
        series_step _
      _ = X * N := by simp [row_count_full_step, N]
  have hV : V = X * B := by
    calc
      V = C (total FullMask 0) + X * PowerSeries.mk (fun n => total FullMask (n + 1)) :=
        series_step _
      _ = X * B := by simp [row_total_full_step, B]
  have hN : N = 1 + X * (N + U) := by
    calc
      N = C (count q3 0) + X * PowerSeries.mk (fun n => count q3 (n + 1)) :=
        series_step _
      _ = 1 + X * (N + U) := by
        simp only [row_count_empty_zero, map_one]
        apply congrArg (fun z : PowerSeries ℚ => 1 + X * z)
        apply PowerSeries.ext
        intro n
        simpa [N, U] using row_count_empty_step n
  have hND : N * D = 1 := by
    rw [hU] at hN
    dsimp [D]
    linear_combination hN
  have hB : B = X * (B + d (X * N) + V + X * d (d (X * U))) := by
    calc
      B = C (total q3 0) + X * PowerSeries.mk (fun n => total q3 (n + 1)) :=
        series_step _
      _ = X * (B + d (X * N) + V + X * d (d (X * U))) := by
        simp only [total_zero, map_zero, zero_add]
        apply congrArg (fun z : PowerSeries ℚ => X * z)
        apply PowerSeries.ext
        intro n
        cases n with
        | zero =>
          simp only [map_add, coeff_mk, d, coeff_derivative, coeff_succ_X_mul,
            coeff_zero_X_mul, B, N, V]
          rw [row_total_empty_step]
          push_cast
          ring
        | succ n =>
          simp only [map_add, coeff_mk, d, coeff_derivative, coeff_succ_X_mul, B, N, V, U]
          rw [row_total_empty_step]
          push_cast
          ring
  have hBD : B * D = X * (d (X * N) + X * d (d (X ^ 2 * N))) := by
    rw [hV, hU, ← mul_assoc X X N, ← pow_two] at hB
    dsimp [D]
    linear_combination hB
  have hdD : d D = -(1 + 2 * X) := by
    simp [d, D]
    ring
  have hdN : d N * D = (1 + 2 * X) * N := by
    have he := congrArg (fun x => d x) hND
    simp only [Derivation.leibniz, smul_eq_mul, hdD] at he
    rw [show d 1 = 0 from derivative_one] at he
    linear_combination he
  have hdN₂ : d N * D ^ 2 = 1 + 2 * X := by
    linear_combination D * hdN + (1 + 2 * X) * hND
  have hdx₂ : d (2 * X) = 2 := by
    change PowerSeries.derivative ℚ (2 * X) = 2
    rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm]
    simp [smul_eq_mul]
  have hddN : d (d N) * D = 2 * N + 2 * (1 + 2 * X) * d N := by
    have he := congrArg (fun x => d x) hdN
    simp only [Derivation.leibniz, map_add, smul_eq_mul, hdD, hdx₂, d, derivative_one,
      zero_add] at he
    change _ = (1 + 2 * X) * d N + N * 2 at he
    linear_combination he
  have hddN₃ : d (d N) * D ^ 3 = 2 * D + 2 * (1 + 2 * X)^2 := by
    linear_combination D ^ 2 * hddN + (2 * D) * hND + (2 * (1 + 2 * X)) * hdN₂
  have hpoly₁ : d (X * N) = N + X * d N := by
    simp [d, smul_eq_mul, add_comm]
  have hpoly₂ : d (d (X ^ 2 * N)) = 2 * N + 4 * X * d N + X ^ 2 * d (d N) := by
    have hx : d (X ^ 2) = 2 * X := by
      simp [d]
    simp only [Derivation.leibniz, smul_eq_mul, hx, map_add, hdx₂]
    ring
  change B * D ^ 4 = _
  calc
    B * D ^ 4 = (B * D) * D ^ 3 := by ring
    _ = X * ((N + X * d N) + X * (2 * N + 4 * X * d N + X ^ 2 * d (d N))) * D ^ 3 := by
      rw [hBD, hpoly₁, hpoly₂]
    _ = X * (1 + X + 5 * X ^ 3 - 3 * X ^ 4) := by
      dsimp only [D] at hND hdN₂ hddN₃ ⊢
      linear_combination (X + 2 * X ^ 2) * (1 - X - X ^ 2) ^ 2 * hND +
        (X ^ 2 + 4 * X ^ 3) * (1 - X - X ^ 2) * hdN₂ + X ^ 4 * hddN₃

end H

theorem OMA.solution : type_of% @OMA.S_mo_327422.main := by
  constructor
  · intro k _
    simpa only [H.total_rect] using H.weighted_series_rational k
  · have h : H.total H.q3 =
        (fun n => (OMA.S_mo_327422.b n 1 : ℚ)) :=
      funext (H.total_rect 1)
    simpa only [h] using H.row_series_formula
