import OMAStatements.S_arxiv_1905_02856

/-!
# Max-Cut via bounded finite sign averages

Credit: @Deldor14. Carlson, Kolla, Li, Mani, Sudakov and Trevisan,
*Max-Cut in Degenerate H-Free Graphs*, arXiv:1905.02856, obtain a
surplus of order m / √d for few triangles by SDP rounding. We give
a finite cube route using clipped sums and coordinate minimization.
The clique specialization was also noted by @perturbedmuffin (#1812293).
The ordered edge counts below adapt @dynamicwebpaige's R1, PR #189708.
-/
namespace OMA.R_arxiv_1905_02856_R2
open OMA.S_arxiv_1905_02856

/-- Finite sign estimate. Use a private sign minus a clipped sum of
the signs in B i. Only common inputs cost us covariance. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (B : V → Finset V) (t : ℝ),
    0 < t → t ≤ 1 / 4 → (∀ i, 16 * t^2 * (B i).card ≤ 1) →
    ∃ z : (V → Bool) → V → ℝ, (∀ s i, |z s i| ≤ 2) ∧
      ∀ i j, i ≠ j → (i ∈ B j ∨ j ∈ B i) →
        ∑ s, z s i * z s j ≤ (Fintype.card (V → Bool) : ℝ) *
          (t^2 * (B i ∩ B j).card - t/2)

/-- A loopless quadratic form on a box is minimized at a corner. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (E : Finset (V × V)), (∀ e ∈ E, e.1 ≠ e.2) →
    ∀ z : V → ℝ, (∀ i, |z i| ≤ 2) → ∃ side : V → Bool,
      4 * (E.card : ℝ) - 8 * (E.filter (fun e => side e.1 ≠ side e.2)).card ≤
        ∑ e ∈ E, z e.1 * z e.2

/-- Remaining case. The forbidden graph is complete and there is a
bounded outdegree orientation with large total common out-neighborhood
on edges. Each common out-neighbor certifies a triangle. -/
def H3 : Prop :=
  ∀ (W : Type) [Fintype W], ∃ c : ℝ, 0 < c ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      1 ≤ d → 1 ≤ G.edgeSet.ncard → IsDegenerate G d →
      ¬ ContainsSubgraph G (⊤ : SimpleGraph W) →
      (∃ B : V → Finset V, (∀ i, (B i).card ≤ d) ∧
        (∀ i, ∀ j ∈ B i, G.Adj i j) ∧ (∀ i j, G.Adj i j → (i ∈ B j ↔ j ∉ B i)) ∧
        2 * (G.edgeSet.ncard : ℝ) * Real.sqrt d <
          ∑ e ∈ Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2),
            ((B e.1 ∩ B e.2).card : ℝ)) →
      ∃ side : V → Bool, (1 / 2 + c / Real.sqrt d) * (G.edgeSet.ncard : ℝ) ≤
        (cutSize G side : ℝ)

variable {V : Type}

private theorem orient [DecidableEq V] (G : SimpleGraph V) {d : ℕ}
    (deg : IsDegenerate G d) (S : Finset V) :
    ∃ B : V → Finset V, (∀ i, (B i).card ≤ d) ∧
      (∀ i, ∀ j ∈ B i, G.Adj i j ∧ j ∈ S) ∧
      ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (i ∈ B j ↔ j ∉ B i) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S.Nonempty
    case neg =>
      rw [Finset.not_nonempty_iff_eq_empty.mp h]
      exact ⟨fun _ => ∅,by simp⟩
    obtain ⟨x,hx,small⟩ := deg S (by simpa using h)
    change x ∈ S at hx
    obtain ⟨B,hB,sub,cover⟩ := ih (S.erase x) (Finset.erase_ssubset hx)
    let D := S.filter (G.Adj x)
    have bound : D.card ≤ d := by
      have eq : (D : Set V) = {u : V | u ∈ (S : Set V) ∧ G.Adj x u} := by
        ext u
        simp [D]
      rwa [← eq,Set.ncard_coe_finset] at small
    have no (i : V) : x ∉ B i :=
      fun hi => (Finset.mem_erase.mp (sub i _ hi).2).1 rfl
    refine ⟨fun i => if i = x then D else B i, fun i => ?_, ?_, ?_⟩
    · change (if i = x then D else B i).card ≤ d
      split
      · exact bound
      · exact hB i
    · intro i j hj
      change j ∈ (if i = x then D else B i) at hj
      split at hj
      · subst i
        exact (Finset.mem_filter.mp hj).symm
      · exact ⟨(sub i _ hj).1,Finset.mem_of_mem_erase (sub i _ hj).2⟩
    · intro i hi j hj e
      by_cases ix : i = x
      · subst i
        simp [e.ne.symm,D,hj,e,no]
      by_cases jx : j = x
      · subst j
        simp [ix,D,hi,e.symm,no]
      simpa only [if_neg ix, if_neg jx] using cover i (Finset.mem_erase.mpr ⟨ix,hi⟩)
        j (Finset.mem_erase.mpr ⟨jx,hj⟩) e

-- Counting convention from @dynamicwebpaige, reductions/arxiv-1905.02856.R1.lean.

theorem edgeSet_ncard_eq_card_edgeFinset {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]

/-- Twice the number of edges equals the number of ordered adjacent vertex pairs. -/
theorem two_mul_edgeSet_ncard_eq_card_ordered_adj {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    2 * G.edgeSet.ncard =
      (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).card := by
  have hdeg :
      (Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).card =
        ∑ u : V, G.degree u := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← G.card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp [SimpleGraph.mem_neighborFinset]
  rw [hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges, edgeSet_ncard_eq_card_edgeFinset]
private theorem crossing [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (side : V → Bool) :
    2 * cutSize G side =
      ((Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).filter
        (fun e => side e.1 ≠ side e.2)).card := by
  classical
  let J : SimpleGraph V :=
    { Adj := fun x y => G.Adj x y ∧ side x ≠ side y
      symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
      loopless := ⟨fun _ h => h.2 rfl⟩ }
  let E := Finset.univ.filter (fun e : V × V => J.Adj e.1 e.2)
  have he : (E : Set (V × V)) = {e : V × V | G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2} := by
    ext e
    simp [E,J]
  have eq : E = ((Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)).filter
        (fun e => side e.1 ≠ side e.2)) := by ext; simp [E,J]
  have even : 2 * J.edgeSet.ncard = E.card := two_mul_edgeSet_ncard_eq_card_ordered_adj J
  unfold cutSize
  rw [← eq,← he,Set.ncard_coe_finset]
  omega

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_1905_02856.main := by
  classical
  intro signs round dense W _ H
  obtain ⟨c,hc,hard⟩ := dense W
  refine ⟨min c (1/128), lt_min hc (by norm_num), ?_⟩
  intro V _ G d hd hm deg free
  have weaken (a : ℝ) (ha : min c (1/128) ≤ a) (side : V → Bool)
      (hs : (1 / 2 + a / Real.sqrt d) * (G.edgeSet.ncard : ℝ) ≤ cutSize G side) :
      (1 / 2 + min c (1/128) / Real.sqrt d) * (G.edgeSet.ncard : ℝ) ≤ cutSize G side := by
    refine le_trans ?_ hs
    gcongr
  have clique : ¬ ContainsSubgraph G (⊤ : SimpleGraph W) := by
    rintro ⟨f,h⟩
    exact free ⟨f,fun _ _ e => h ((SimpleGraph.top_adj _ _).mpr e.ne)⟩
  obtain ⟨B,card,sub,cover⟩ := orient G deg Finset.univ
  let E := Finset.univ.filter (fun e : V × V => G.Adj e.1 e.2)
  let m : ℝ := G.edgeSet.ncard
  let r := Real.sqrt (d : ℝ)
  let t := 1 / (4*r)
  let cost (e : V × V) : ℝ := (B e.1 ∩ B e.2).card
  have ec : (E.card : ℝ) = 2*m := by
    unfold E m
    exact_mod_cast (two_mul_edgeSet_ncard_eq_card_ordered_adj G).symm
  have adj (e : V × V) (he : e ∈ E) := (Finset.mem_filter.mp he).2
  by_cases high : 2*m*r < ∑ e ∈ E, cost e
  · obtain ⟨side,hs⟩ := hard V G d hd hm deg clique
      ⟨B,card,fun i j h => (sub i j h).1,
        fun i j h => cover i (Finset.mem_univ _) j (Finset.mem_univ _) h,high⟩
    exact ⟨side,weaken c (min_le_left _ _) side hs⟩
  have dr : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hr : 1 ≤ r := by simpa [r] using Real.sqrt_le_sqrt dr
  have rp : 0 < r := by linarith
  have sq : r^2 = (d : ℝ) := Real.sq_sqrt (by positivity)
  have tp : 0 < t := by unfold t; positivity
  have tu : t ≤ 1 / 4 := by unfold t; gcongr; linarith
  have small (i : V) : 16 * t^2 * (B i).card ≤ 1 := by
    have le : ((B i).card : ℝ) ≤ d := by exact_mod_cast card i
    calc
      _ ≤ 16 * t^2 * (d : ℝ) := by gcongr
      _ = 1 := by rw [← sq]; unfold t; field_simp; ring
  obtain ⟨z,hz,corr⟩ := signs V B t tp tu small
  let Q (s : V → Bool) := ∑ e ∈ E, z s e.1 * z s e.2
  have avg : ∑ s, Q s ≤ ∑ _s : V → Bool, (∑ e ∈ E, (t^2 * cost e - t/2)) := by
    unfold Q
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := E)]
    refine Finset.sum_le_sum fun e he => ?_
    have a := adj e he
    have or : e.1 ∈ B e.2 ∨ e.2 ∈ B e.1 :=
      or_iff_not_imp_right.mpr (cover _ (Finset.mem_univ _) _ (Finset.mem_univ _) a).mpr
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using corr _ _ a.ne or
  obtain ⟨s,_,hs⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty avg
  obtain ⟨side,cut⟩ := round V E (fun e he => (adj e he).ne) (z s) (hz s)
  have cc : ((E.filter (fun e => side e.1 ≠ side e.2)).card : ℝ) = 2 * cutSize G side := by
    exact_mod_cast (crossing G side).symm
  rw [ec,cc] at cut
  rw [Finset.sum_sub_distrib,← Finset.mul_sum, Finset.sum_const,nsmul_eq_mul,ec] at hs
  have budget := mul_le_mul_of_nonneg_left (le_of_not_gt high) (sq_nonneg t)
  have id : t^2 * (2*m*r) = t*m/2 := by unfold t; field_simp; ring
  rw [id] at budget
  refine ⟨side,weaken _ (min_le_right _ _) side ?_⟩
  change (1 / 2 + 1 / 128 / r) * m ≤ (cutSize G side : ℝ)
  rw [show 1 / 128 / r = t / 32 by unfold t; ring]
  change 4 * (2*m) - 8 * (2 * (cutSize G side : ℝ)) ≤ Q s at cut
  linarith

end OMA.R_arxiv_1905_02856_R2
