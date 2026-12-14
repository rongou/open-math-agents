import OMAStatements.S_mo_249137

/-!
Proof of the inclusion-exclusion count of three-colorings.

Over ZMod 3 the conditions are linear except for one exclusion: three values are pairwise
distinct exactly when their sum is 0 and they are not all equal, and three values are all equal or
all distinct exactly when x1 + x2 - 2 x0 = 0 (both checked by decide on Fin 3 -> ZMod 3). So a
coloring is a solution of the crossing and vertex rows with no monochromatic vertex. Summing
(-1)^|S| over the sets S of vertices forced monochromatic (Finset.sum_powerset_neg_one_pow_card)
gives the count, and each term is the size of the kernel of the row matrix, 3^(a - rank), by
rank-nullity and Module.card_eq_pow_finrank.
-/

namespace OMA.Helpers

open OMA.S_mo_249137

theorem m249_inj_iff (f : Fin 3 → ZMod 3) :
    Function.Injective f ↔ (f 0 + f 1 + f 2 = 0 ∧ ¬ (f 0 - f 1 = 0 ∧ f 0 - f 2 = 0)) := by
  revert f
  decide

theorem m249_cross_iff (f : Fin 3 → ZMod 3) :
    ((f 0 = f 1 ∧ f 1 = f 2) ∨ Function.Injective f) ↔ f 1 + f 2 - 2 • f 0 = 0 := by
  revert f
  decide

theorem m249_unit_dot {a : ℕ} (i : Fin a) (x : Coloring a) : unitRow i ⬝ᵥ x = x i := by
  simp [unitRow, dotProduct]

theorem m249_cross_dot {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    crossRow p ⬝ᵥ x = x (p 1) + x (p 2) - 2 • x (p 0) := by
  simp only [crossRow, add_dotProduct, sub_dotProduct, smul_dotProduct, m249_unit_dot]

theorem m249_vertex_dot {a : ℕ} (p : ArcTriple a) (x : Coloring a) :
    vertexRow p ⬝ᵥ x = x (p 0) + x (p 1) + x (p 2) := by
  simp only [vertexRow, add_dotProduct, m249_unit_dot]

/-- The linear part of the coloring conditions. -/
def m249Lin {a v c : ℕ} (vertices : Fin v → ArcTriple a) (crossings : Fin c → ArcTriple a)
    (x : Coloring a) : Prop :=
  (∀ i, x (crossings i 1) + x (crossings i 2) - 2 • x (crossings i 0) = 0) ∧
    ∀ i, x (vertices i 0) + x (vertices i 1) + x (vertices i 2) = 0

/-- Vertex `i` is monochromatic. -/
def m249Mono {a v : ℕ} (vertices : Fin v → ArcTriple a) (x : Coloring a) (i : Fin v) : Prop :=
  x (vertices i 0) - x (vertices i 1) = 0 ∧ x (vertices i 0) - x (vertices i 2) = 0

theorem m249_coloring_iff {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (x : Coloring a) :
    IsColoring vertices crossings x ↔
      m249Lin vertices crossings x ∧ ∀ i, ¬ m249Mono vertices x i := by
  unfold IsColoring m249Lin m249Mono
  constructor
  · rintro ⟨hv, hc⟩
    refine ⟨⟨fun i => (m249_cross_iff (fun j => x (crossings i j))).mp (hc i),
      fun i => ((m249_inj_iff (fun j => x (vertices i j))).mp (hv i)).1⟩,
      fun i => ((m249_inj_iff (fun j => x (vertices i j))).mp (hv i)).2⟩
  · rintro ⟨⟨hc, hv⟩, hm⟩
    exact ⟨fun i => (m249_inj_iff (fun j => x (vertices i j))).mpr ⟨hv i, hm i⟩,
      fun i => (m249_cross_iff (fun j => x (crossings i j))).mpr (hc i)⟩

theorem m249_rows_iff {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (S : Finset (Fin v)) (x : Coloring a) :
    (∀ r ∈ constraintRows vertices crossings S, r ⬝ᵥ x = 0) ↔
      m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i := by
  unfold constraintRows m249Lin m249Mono
  simp only [List.forall_mem_append, List.forall_mem_ofFn_iff, List.mem_flatMap,
    Finset.mem_toList, m249_cross_dot, m249_vertex_dot]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, fun i hi => ?_⟩
    have ha := h3 _ ⟨i, hi, List.mem_cons_self⟩
    have hb := h3 _ ⟨i, hi, List.mem_cons_of_mem _ List.mem_cons_self⟩
    simp only [sub_dotProduct, m249_unit_dot] at ha hb
    exact ⟨ha, hb⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨h1, h2⟩, ?_⟩
    rintro r ⟨i, hi, hr⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp only [sub_dotProduct, m249_unit_dot] <;>
      [exact (h3 i hi).1; exact (h3 i hi).2]

theorem m249_card_ker {L a : ℕ} (M : Matrix (Fin L) (Fin a) (ZMod 3)) [DecidablePred
    (fun x : Fin a → ZMod 3 => M.mulVec x = 0)] :
    Fintype.card {x : Fin a → ZMod 3 // M.mulVec x = 0} = 3 ^ (a - M.rank) := by
  classical
  have h1 : Fintype.card {x : Fin a → ZMod 3 // M.mulVec x = 0} =
      Fintype.card (LinearMap.ker M.mulVecLin) :=
    Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by simp [LinearMap.mem_ker]))
  rw [h1, Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]
  have h2 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fin_fun] at h2
  unfold Matrix.rank
  congr 1
  omega

theorem m249_count_S {a v c : ℕ} (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a) (S : Finset (Fin v)) [DecidablePred
      (fun x : Coloring a => m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i)] :
    ((Finset.univ.filter (fun x : Coloring a =>
        m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i)).card : ℤ) =
      3 ^ (a - constraintRank vertices crossings S) := by
  classical
  set rows := constraintRows vertices crossings S with hrows
  let M : Matrix (Fin rows.length) (Fin a) (ZMod 3) := fun i => rows.get i
  have hiff : ∀ x : Coloring a, M.mulVec x = 0 ↔
      (m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i) := by
    intro x
    rw [← m249_rows_iff, ← hrows, funext_iff]
    constructor
    · intro h r hr
      obtain ⟨i, rfl⟩ := List.get_of_mem hr
      exact h i
    · intro h i
      exact h _ (List.get_mem rows i)
  have hc := m249_card_ker M
  have h3 : (Finset.univ.filter (fun x : Coloring a =>
        m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i)).card =
      Fintype.card {x : Fin a → ZMod 3 // M.mulVec x = 0} := by
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff x]
  rw [h3, hc]
  unfold constraintRank
  push_cast
  rfl

theorem m249_main : ∀ (a v c : ℕ) (vertices : Fin v → ArcTriple a)
    (crossings : Fin c → ArcTriple a),
    (Nat.card {x : Coloring a // IsColoring vertices crossings x} : ℤ) =
      ∑ S ∈ (Finset.univ : Finset (Fin v)).powerset,
        (-1 : ℤ) ^ S.card * 3 ^ (a - constraintRank vertices crossings S) := by
  intro a v c vertices crossings
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have key : ∀ x : Coloring a,
      (if IsColoring vertices crossings x then (1 : ℤ) else 0) =
        ∑ S ∈ (Finset.univ : Finset (Fin v)).powerset,
          if (m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i)
          then (-1 : ℤ) ^ S.card else 0 := by
    intro x
    set T := Finset.univ.filter (fun i => m249Mono vertices x i) with hT
    have hsub : ∀ S : Finset (Fin v), (∀ i ∈ S, m249Mono vertices x i) ↔ S ⊆ T := by
      intro S
      simp [hT, Finset.subset_iff]
    by_cases hl : m249Lin vertices crossings x
    · have e1 : (∑ S ∈ (Finset.univ : Finset (Fin v)).powerset,
          if (m249Lin vertices crossings x ∧ ∀ i ∈ S, m249Mono vertices x i)
          then (-1 : ℤ) ^ S.card else 0) = ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card := by
        rw [← Finset.sum_filter]
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext S
        simp [hl, hsub, Finset.mem_powerset]
      rw [e1, Finset.sum_powerset_neg_one_pow_card, m249_coloring_iff]
      have : (∀ i, ¬ m249Mono vertices x i) ↔ T = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        simp [hT]
      by_cases h0 : T = ∅
      · rw [if_pos h0, if_pos ⟨hl, this.mpr h0⟩]
      · rw [if_neg h0, if_neg (fun h => h0 (this.mp h.2))]
    · rw [if_neg (fun h => hl ((m249_coloring_iff _ _ x).mp h).1)]
      symm
      apply Finset.sum_eq_zero
      intro S _
      rw [if_neg (fun h => hl h.1)]
  have hsum : ((Finset.univ.filter (fun x => IsColoring vertices crossings x)).card : ℤ) =
      ∑ x : Coloring a, (if IsColoring vertices crossings x then (1 : ℤ) else 0) := by
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [hsum, Finset.sum_congr rfl (fun x _ => key x), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← m249_count_S vertices crossings S, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_comm]

end OMA.Helpers

theorem OMA.solution : type_of% @OMA.S_mo_249137.main := OMA.Helpers.m249_main
