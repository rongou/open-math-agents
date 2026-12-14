import FormalConjectures.ErdosProblems.«60»
import Mathlib

/-! Split Erdős Problem 60 by whether some pair has codegree at least half the order. -/

namespace OMA.R_Erdos60_erdos_60_R2

open SimpleGraph Filter

-- Credit: @bigdegenenergy

/-- High codegree alone suffices, even without an edge-count assumption.
The threshold is expressed as twice the codegree being at least `n`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 4 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    (∃ a b, a ≠ b ∧ n ≤ 2 * (G.commonNeighbors a b).ncard) →
    (1 / 4 : ℝ) * Real.sqrt (n : ℝ) ≤
      ({ C : G.Subgraph | Nonempty (C.coe ≃g cycleGraph 4) }.ncard : ℝ)

/-- The open remainder: superextremal graphs with every codegree strictly below `n / 2`
(in the sense of the doubled inequality). -/
def H2 : Prop :=
  ∃ c : ℝ, c > 0 ∧
    ∀ᶠ n : ℕ in atTop,
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        extremalNumber n (cycleGraph 4) < G.edgeFinset.card →
        (∀ a b, a ≠ b → 2 * (G.commonNeighbors a b).ncard < n) →
        c * Real.sqrt (n : ℝ) ≤
          ({ C : G.Subgraph | Nonempty (C.coe ≃g cycleGraph 4) }.ncard : ℝ)

/-- The four vertices in cyclic order give a non-induced copy, retaining only its cycle edges. -/
lemma cycle_on_common_neighbors {V : Type*} (G : SimpleGraph V)
    {a b x y : V} (hab : a ≠ b) (hx : x ∈ G.commonNeighbors a b)
    (hy : y ∈ G.commonNeighbors a b) (hxy : x ≠ y) :
    ∃ C : G.Subgraph, Nonempty (C.coe ≃g cycleGraph 4) ∧
      ∀ z, z ∈ C.verts ↔ z = a ∨ z = x ∨ z = b ∨ z = y := by
  obtain ⟨hax, hbx⟩ : G.Adj a x ∧ G.Adj b x := hx
  obtain ⟨hay, hby⟩ : G.Adj a y ∧ G.Adj b y := hy
  let v : Fin 4 → V := ![a, x, b, y]
  have h_enum : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
  have hv : Function.Injective v := by
    intro i j hij
    rcases h_enum i with rfl | rfl | rfl | rfl <;>
      rcases h_enum j with rfl | rfl | rfl | rfl <;>
      first | rfl | exact (hab hij).elim | exact (hab.symm hij).elim
            | exact (hax.ne hij).elim | exact (hax.ne.symm hij).elim
            | exact (hbx.ne hij).elim | exact (hbx.ne.symm hij).elim
            | exact (hay.ne hij).elim | exact (hay.ne.symm hij).elim
            | exact (hby.ne hij).elim | exact (hby.ne.symm hij).elim
            | exact (hxy hij).elim | exact (hxy.symm hij).elim
  have h_adj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j →
      ((i = 0 ∨ i = 2) ∧ (j = 1 ∨ j = 3)) ∨
      ((j = 0 ∨ j = 2) ∧ (i = 1 ∨ i = 3)) := by decide
  let f : (cycleGraph 4).Copy G := ⟨⟨v, by
    intro i j hij
    rcases h_adj i j hij with ⟨rfl | rfl, rfl | rfl⟩ | ⟨rfl | rfl, rfl | rfl⟩
    · exact hax
    · exact hay
    · exact hbx
    · exact hby
    · exact hax.symm
    · exact hay.symm
    · exact hbx.symm
    · exact hby.symm⟩, hv⟩
  refine ⟨f.toSubgraph, ⟨f.isoToSubgraph.symm⟩, ?_⟩
  intro z
  change z ∈ (f.toHom '' (⊤ : (cycleGraph 4).Subgraph).verts) ↔ _
  rw [Subgraph.verts_top, Set.image_univ]
  change (∃ i, v i = z) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    rcases h_enum i with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩

/-- Fixing one common neighbor gives an injection from the other common neighbors into
cycle subgraphs: the fourth vertex is recovered from the vertex set. -/
private lemma count_from_common_neighbors {V : Type*} [Finite V] (G : SimpleGraph V)
    {a b x : V} (hab : a ≠ b) (hx : x ∈ G.commonNeighbors a b) :
    (G.commonNeighbors a b).ncard ≤
      { C : G.Subgraph | Nonempty (C.coe ≃g cycleGraph 4) }.ncard + 1 := by
  classical
  let S : Set V := G.commonNeighbors a b \ {x}
  have h_exists (y : S) := cycle_on_common_neighbors G hab hx y.property.1
    (fun h => y.property.2 (Set.mem_singleton_iff.mpr h.symm))
  choose C hC hverts using h_exists
  let F : S → { C : G.Subgraph | Nonempty (C.coe ≃g cycleGraph 4) } :=
    fun y => ⟨C y, hC y⟩
  have hF : Function.Injective F := by
    intro y z hyz
    have hEq : C y = C z := congrArg Subtype.val hyz
    have hy : (y : V) ∈ (C y).verts := (hverts y y).mpr (Or.inr (Or.inr (Or.inr rfl)))
    rw [hEq] at hy
    apply Subtype.ext
    rcases (hverts z y).mp hy with ha | hx' | hb | hz
    · exact (G.notMem_commonNeighbors_left a b (ha ▸ y.property.1)).elim
    · exact (y.property.2 (Set.mem_singleton_iff.mpr hx')).elim
    · exact (G.notMem_commonNeighbors_right a b (hb ▸ y.property.1)).elim
    · exact hz
  have hcount := Nat.card_le_card_of_injective F hF
  simp only [Nat.card_coe_set_eq] at hcount
  rw [← Set.ncard_sdiff_singleton_add_one hx]
  exact Nat.add_le_add_right hcount 1

/-- The high-codegree case is unconditional. -/
theorem high_codegree : H1 := by
  intro n hn G h
  obtain ⟨a, b, hab, hd⟩ := h
  have hpos : 0 < (G.commonNeighbors a b).ncard := by omega
  obtain ⟨x, hx⟩ := (Set.ncard_pos (Set.toFinite (G.commonNeighbors a b))).mp hpos
  have hcount := count_from_common_neighbors G hab hx
  have hlinear : n ≤ 2 * ({ C : G.Subgraph | Nonempty (C.coe ≃g cycleGraph 4) }.ncard + 1) := by
    omega
  have hlinearR : (n : ℝ) ≤
      2 * (({ C : G.Subgraph | Nonempty (C.coe ≃g cycleGraph 4) }.ncard : ℝ) + 1) := by
    exact_mod_cast hlinear
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
    exact Real.sqrt_le_self_iff.mpr (Or.inr (by linarith))
  linarith

/-- Split by the existence of a high-codegree pair, and take the smaller constant. -/
theorem main : H1 → H2 → type_of% @Erdos60.erdos_60 := by
  intro hHigh hLow
  obtain ⟨c, hc, hEventually⟩ := hLow
  refine ⟨min (1 / 4) c, lt_min (by norm_num) hc, ?_⟩
  filter_upwards [eventually_ge_atTop (4 : ℕ), hEventually] with n hn hRest
  intro G _ hedges
  by_cases h : ∃ a b, a ≠ b ∧ n ≤ 2 * (G.commonNeighbors a b).ncard
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      (hHigh n hn G h)
  · have hSmall : ∀ a b, a ≠ b → 2 * (G.commonNeighbors a b).ncard < n := by
      intro a b hab
      exact lt_of_not_ge (fun hd => h ⟨a, b, hab, hd⟩)
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans
      (hRest G hedges hSmall)

end OMA.R_Erdos60_erdos_60_R2
