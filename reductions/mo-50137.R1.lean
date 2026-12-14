import OMAStatements.S_mo_50137

/-!
# Reduction of `mo-50137`: Complete Graphs vs. Non-Complete Connected Graphs

Credit: @bigdegenenergy

We decompose the uniform proportional-visit-time bound
`expectedProportionalVisitTime G v₀ (coverTime G) ≤ K * coverTime G`
for finite connected simple graphs `G` on `Fin n` (`2 ≤ n`) by vertex degree / completeness:
- `H1`: Complete graphs `⊤ : SimpleGraph (Fin n)` (`2 ≤ n`), i.e. the `(n - 1)`-regular /
  diameter-`1` regime corresponding to the symmetric non-backtracking random walk and
  multiple coupon collector problem at threshold `π_v C = C / n`.
- `H2`: Non-complete connected simple graphs on `Fin n` (`3 ≤ n`), characterized by having at
  least one vertex `v` with `G.degree v < n - 1` (equivalently diameter `≥ 2`). Every connected
  simple graph on `Fin 2` has positive degree at each vertex and is therefore `⊤`, so `3 ≤ n`
  holds automatically whenever a connected graph has a vertex of degree `< n - 1`.
-/

namespace OMA.R_mo_50137_R1

/-- Special case: complete graphs `⊤` on `Fin n` (`2 ≤ n`), corresponding to the symmetric
random walk / coupon-collector threshold `π_v C = C / n`. -/
def H1 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ), 2 ≤ n →
      ∀ v₀ : Fin n,
        OMA.S_mo_50137.expectedProportionalVisitTime (⊤ : SimpleGraph (Fin n)) v₀
          (OMA.S_mo_50137.coverTime (⊤ : SimpleGraph (Fin n))) ≤
          K * OMA.S_mo_50137.coverTime (⊤ : SimpleGraph (Fin n))

/-- Complementary open remainder: connected simple graphs on `Fin n` (`3 ≤ n`) having at least
one vertex of degree strictly less than `n - 1` (i.e. non-complete connected graphs). -/
def H2 : Prop :=
  ∃ K : ℝ, 0 < K ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      3 ≤ n →
      G.Connected →
      (∃ v : Fin n, G.degree v < n - 1) →
      ∀ v₀ : Fin n,
        OMA.S_mo_50137.expectedProportionalVisitTime G v₀ (OMA.S_mo_50137.coverTime G) ≤
          K * OMA.S_mo_50137.coverTime G

/-- Every walk probability under the simple random walk is nonnegative. -/
lemma walkProb_nonneg {n t : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ : Fin n) (w : Fin (t + 1) → Fin n) :
    0 ≤ OMA.S_mo_50137.walkProb G v₀ w := by
  unfold OMA.S_mo_50137.walkProb
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)
  · exact le_rfl

/-- Expected cover time starting from any vertex `v₀` is nonnegative. -/
lemma coverTimeFrom_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ : Fin n) :
    0 ≤ OMA.S_mo_50137.coverTimeFrom G v₀ := by
  unfold OMA.S_mo_50137.coverTimeFrom
  refine tsum_nonneg fun t => Finset.sum_nonneg fun w _ => ?_
  split_ifs
  · exact walkProb_nonneg G v₀ w
  · exact le_rfl

/-- On any nonempty vertex set `Fin n` (witnessed by `v₀`), `coverTime G` is nonnegative. -/
lemma coverTime_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v₀ : Fin n) :
    0 ≤ OMA.S_mo_50137.coverTime G := by
  unfold OMA.S_mo_50137.coverTime
  exact le_trans (coverTimeFrom_nonneg G v₀)
    (le_ciSup (Set.Finite.bddAbove (Set.toFinite _)) v₀)

/-- If `2 ≤ n` and every vertex of `G : SimpleGraph (Fin n)` has degree at least `n - 1`,
then `G` is the complete graph `⊤`. -/
lemma eq_top_of_forall_not_degree_lt {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ v : Fin n, ¬ G.degree v < n - 1) :
    G = ⊤ := by
  ext u v
  simp only [SimpleGraph.top_adj]
  constructor
  · exact G.ne_of_adj
  · intro huv
    by_contra hnotadj
    have hsub : G.neighborFinset u ⊆ (Finset.univ.erase u).erase v := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset] at hx
      rw [Finset.mem_erase, Finset.mem_erase]
      refine ⟨?_, G.ne_of_adj hx.symm, Finset.mem_univ x⟩
      intro hxv
      subst hxv
      exact hnotadj hx
    have hmem : v ∈ (Finset.univ : Finset (Fin n)).erase u :=
      Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hcard_le : G.degree u ≤ ((Finset.univ.erase u).erase v).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, Fintype.card_fin] at hcard_le
    exact hdeg u (by omega)

/-- Any connected simple graph on `Fin n` (`2 ≤ n`) that has a vertex of degree `< n - 1`
must have at least `3` vertices. -/
lemma three_le_of_connected_of_degree_lt {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hconn : G.Connected) {v : Fin n} (hv : G.degree v < n - 1) :
    3 ≤ n := by
  by_contra hlt
  have hn2 : n = 2 := by omega
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have hab : a ≠ b := by
    intro h
    have hval : (0 : ℕ) = 1 := congrArg Fin.val h
    omega
  have hex : ∃ u : Fin n, u ≠ v := by
    by_cases hav : a = v
    · exact ⟨b, fun hbv => hab (hav.trans hbv.symm)⟩
    · exact ⟨a, hav⟩
  rcases hex with ⟨u, huv⟩
  have hpos : 0 < G.degree v := (hconn u v).degree_pos_right huv
  omega

/-- Transport the proportional-visit-time bound from the canonical `DecidableRel` instance on `⊤`
to an arbitrary graph `G = ⊤` equipped with any `DecidableRel G.Adj` instance. -/
lemma top_bound_of_eq_top {n : ℕ} (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj]
    (hG : G = ⊤) (v₀ : Fin n) {K : ℝ}
    (hbound :
      OMA.S_mo_50137.expectedProportionalVisitTime (⊤ : SimpleGraph (Fin n)) v₀
        (OMA.S_mo_50137.coverTime (⊤ : SimpleGraph (Fin n))) ≤
        K * OMA.S_mo_50137.coverTime (⊤ : SimpleGraph (Fin n))) :
    OMA.S_mo_50137.expectedProportionalVisitTime G v₀ (OMA.S_mo_50137.coverTime G) ≤
      K * OMA.S_mo_50137.coverTime G := by
  subst hG
  convert hbound

theorem main : H1 → H2 → type_of% @OMA.S_mo_50137.main := by
  rintro ⟨K₁, hK₁, htop⟩ ⟨K₂, hK₂, hrest⟩
  refine ⟨max K₁ K₂, lt_of_lt_of_le hK₁ (le_max_left K₁ K₂), ?_⟩
  intro n G inst hn hconn v₀
  have hcov_nn : 0 ≤ OMA.S_mo_50137.coverTime G := coverTime_nonneg G v₀
  by_cases hdeg : ∃ v : Fin n, G.degree v < n - 1
  · rcases hdeg with ⟨v, hv⟩
    have hn3 : 3 ≤ n := three_le_of_connected_of_degree_lt hn G hconn hv
    have hle :
        OMA.S_mo_50137.expectedProportionalVisitTime G v₀ (OMA.S_mo_50137.coverTime G) ≤
          K₂ * OMA.S_mo_50137.coverTime G :=
      hrest n G hn3 hconn ⟨v, hv⟩ v₀
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right K₁ K₂) hcov_nn)
  · have hdeg' : ∀ v : Fin n, ¬ G.degree v < n - 1 := fun v hv => hdeg ⟨v, hv⟩
    have hG : G = ⊤ := eq_top_of_forall_not_degree_lt hn G hdeg'
    have hle :
        OMA.S_mo_50137.expectedProportionalVisitTime G v₀ (OMA.S_mo_50137.coverTime G) ≤
          K₁ * OMA.S_mo_50137.coverTime G :=
      top_bound_of_eq_top G hG v₀ (htop n hn v₀)
    exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left K₁ K₂) hcov_nn)

end OMA.R_mo_50137_R1
