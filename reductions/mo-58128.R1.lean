import OMAStatements.S_mo_58128
import Mathlib

/-!
# Four-clique coverage and the triangle removal lemma

Credit: @gearashi

After deleting edges to obtain a triangle-free graph, each original four-clique
covers at most four surviving edges. Mantel's theorem bounds the total number
of surviving edges. Thus a counterexample must contain many triangles. Those
triangles must mostly lie outside every four-clique, since each four-clique
covers at most four of them. The hypotheses distinguish an edge covered just
once from the case where every edge is covered at least twice.

For each vertex outside a four-clique, at most one unextended triangle
uses that vertex and two vertices of the clique. This gives the finite bound
3T ≤ (n+8)Q for the triangle count T and four-clique count Q. The counting
argument follows Lemma 10 of Kalinowski, Leck and Roberts, “Maximal Antichains
of Minimum Size”, Electronic Journal of Combinatorics 20 (2013), P2.3.
-/

namespace OMA.R_mo_58128_R1
open Finset SimpleGraph
open scoped Classical

private theorem mantel {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : G.CliqueFree 3) : 4 * G.edgeFinset.card ≤ (Fintype.card V)^2 := by
  have b := CliqueFree.card_edgeFinset_le (r := 2) h
  dsimp at b
  have p : Fintype.card V % 2 = 0 ∨ Fintype.card V % 2 = 1 := by omega
  rcases p with p | p <;> simp [p] at b <;> omega

private theorem localCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (G.edgeFinset.filter (fun e => e ∈ S.sym2)).card = (G.induce (↑S : Set (Fin n))).edgeFinset.card := by
  classical
  rw [← G.card_filter_edgeFinset_toFinset_subset S]
  congr 1
  apply filter_congr
  intro e _
  rw [mem_sym2_iff]
  exact ⟨fun h _ ha => h _ (Sym2.mem_toFinset.mp ha),
    fun h _ ha => h (Sym2.mem_toFinset.mpr ha)⟩

private theorem fourCover {n : ℕ} (G H : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] (le : H ≤ G)
    (cover : ∀ u v, G.Adj u v → ∃ S ∈ G.cliqueFinset 4, u ∈ S ∧ v ∈ S)
    (b : ℕ) (localBound : ∀ S ∈ G.cliqueFinset 4, (H.induce (↑S : Set (Fin n))).edgeFinset.card ≤ b) :
    H.edgeFinset.card ≤ (G.cliqueFinset 4).card * b := by
  classical
  rw [← Nat.mul_one H.edgeFinset.card]
  apply card_mul_le_card_mul (fun (e : Sym2 (Fin n)) (S : Finset (Fin n)) => e ∈ S.sym2)
  · intro e he
    obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := e.inductionOn fun x y => ⟨x,y,rfl⟩
    obtain ⟨S,hS,hx,hy⟩ := cover x y (le (by simpa using he))
    exact card_pos.mpr ⟨S, mem_filter.mpr ⟨hS,mk_mem_sym2_iff.mpr ⟨hx,hy⟩⟩⟩
  · intro S hS
    exact (localCount H S).le.trans (localBound S hS)

private theorem sparse {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] {ε : ℝ}
    (cover : ∀ u v, G.Adj u v → ∃ S ∈ G.cliqueFinset 4, u ∈ S ∧ v ∈ S)
    (few : ((G.cliqueFinset 3).card : ℝ) < triangleRemovalBound ε * n^3) :
    (G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card ≤ (3/16+ε)*n^2 := by
  obtain ⟨H,hG,dec,removed,free⟩ := triangle_removal (G := G) (ε := ε) (by simpa using few)
  let _ := dec
  have hc := fourCover G H hG cover 4 (by
    intro S hS
    have size := (mem_cliqueFinset_iff.mp hS).card_eq
    have h := mantel (H.induce (↑S : Set (Fin n))) (free.comap ⟨Copy.induce H _⟩)
    simp [size] at h
    omega)
  have hm := mantel H free
  simp only [Fintype.card_fin] at hm removed
  push_cast at removed
  have h1 : (H.edgeFinset.card : ℝ) ≤ (G.cliqueFinset 4).card * 4 := by exact_mod_cast hc
  have h2 : 4*(H.edgeFinset.card : ℝ) ≤ (n : ℝ)^2 := by exact_mod_cast hm
  linarith

private theorem edge_cover_bound {n m : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hm : ∀ e ∈ G.edgeFinset, m ≤ ((G.cliqueFinset 4).filter (fun S => e ∈ S.sym2)).card) :
    G.edgeFinset.card * m ≤ (G.cliqueFinset 4).card * 6 := by
  classical
  apply card_mul_le_card_mul (fun (e : Sym2 (Fin n)) (S : Finset (Fin n)) => e ∈ S.sym2) hm
  intro S hS
  have h := card_edgeFinset_le_card_choose_two (G := G.induce (↑S : Set (Fin n)))
  rw [show G.edgeFinset.bipartiteBelow (fun e (T : Finset (Fin n)) => e ∈ T.sym2) S =
    G.edgeFinset.filter (fun e => e ∈ S.sym2) from rfl, localCount]
  simpa [(mem_cliqueFinset_iff.mp hS).card_eq, show Nat.choose 4 2 = 6 by decide] using h

private theorem triangles {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    (G.cliqueFinset 3).card ≤ ((G.cliqueFinset 3).filter (fun t =>
      ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)).card + (G.cliqueFinset 4).card * 4 := by
  classical
  let good (t : Finset (Fin n)) := ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q
  have incl : (G.cliqueFinset 3).filter good ⊆ (G.cliqueFinset 4).biUnion (fun S => S.powersetCard 3) := by
    intro t ht
    obtain ⟨ht,Q,hQ,sub⟩ := mem_filter.mp ht
    exact mem_biUnion.mpr ⟨Q,hQ,mem_powersetCard.mpr ⟨sub,(mem_cliqueFinset_iff.mp ht).card_eq⟩⟩
  have count := (card_le_card incl).trans (card_biUnion_le_card_mul _ _ 4 (by
    intro S hS
    simp [card_powersetCard, (mem_cliqueFinset_iff.mp hS).card_eq]))
  have split := card_filter_add_card_filter_not (s := G.cliqueFinset 3) good
  change _ ≤ ((G.cliqueFinset 3).filter (fun t => ¬ good t)).card + _
  omega

private theorem unextended {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cover : ∀ u v, G.Adj u v → ∃ S ∈ G.cliqueFinset 4, u ∈ S ∧ v ∈ S) :
    ((G.cliqueFinset 3).filter (fun t => ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)).card * 3 ≤
      (G.cliqueFinset 4).card * (n-4) := by
  classical
  let T := (G.cliqueFinset 3).filter (fun t => ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)
  let Q := G.cliqueFinset 4
  have through (x : Fin n) : (T.filter (fun t => x ∈ t)).card ≤ (Q.filter (fun q => x ∉ q)).card := by
    rw [← Nat.mul_one (T.filter _).card, ← Nat.mul_one (Q.filter _).card]
    apply card_mul_le_card_mul (fun t q => t.erase x ⊆ q)
    · intro t ht
      obtain ⟨ht,hx⟩ := mem_filter.mp ht
      obtain ⟨htri,miss⟩ := mem_filter.mp ht
      have tri := mem_cliqueFinset_iff.mp htri
      have two : (t.erase x).card = 2 := by rw [card_erase_of_mem hx, tri.card_eq]
      obtain ⟨a,b,ab,e⟩ := card_eq_two.mp two
      have ha : a ∈ t := mem_of_mem_erase (show a ∈ t.erase x by simp [e])
      have hb : b ∈ t := mem_of_mem_erase (show b ∈ t.erase x by simp [e])
      obtain ⟨q,hq,aq,bq⟩ := cover a b (tri.isClique ha hb ab)
      have sub : t.erase x ⊆ q := by
        rw [e]
        exact insert_subset aq (singleton_subset_iff.mpr bq)
      have outside : x ∉ q := fun h => miss ⟨q,hq,by
        intro y hy
        by_cases eq : y = x
        · simpa [eq] using h
        · exact sub (mem_erase.mpr ⟨eq,hy⟩)⟩
      exact card_pos.mpr ⟨q,mem_filter.mpr ⟨mem_filter.mpr ⟨hq,outside⟩,sub⟩⟩
    · intro q hq
      have four := mem_cliqueFinset_iff.mp (mem_filter.mp hq).1
      have recover (t) (ht : t ∈ T) (hx : x ∈ t) (sub : t.erase x ⊆ q) :
          t = insert x (q.filter (G.Adj x)) := by
        obtain ⟨htri,miss⟩ := mem_filter.mp ht
        have tri := mem_cliqueFinset_iff.mp htri
        ext y
        by_cases eq : y = x
        · simp [eq,hx]
        simp only [mem_insert, eq, false_or, mem_filter]
        refine ⟨fun hy => ⟨sub (mem_erase.mpr ⟨eq,hy⟩),tri.isClique hx hy (Ne.symm eq)⟩, ?_⟩
        rintro ⟨yq,adj⟩
        by_contra yh
        apply miss ⟨insert y t, mem_cliqueFinset_iff.mpr (tri.insert ?_), subset_insert _ _⟩
        intro z hz
        by_cases e : z = x
        · simpa [e] using adj.symm
        · exact four.isClique yq (sub (mem_erase.mpr ⟨e,hz⟩)) (fun r => yh (r ▸ hz))
      apply card_le_one.mpr
      intro t ht u hu
      obtain ⟨ht,hq₁⟩ := mem_filter.mp ht
      obtain ⟨ht,hx⟩ := mem_filter.mp ht
      obtain ⟨hu,hq₂⟩ := mem_filter.mp hu
      obtain ⟨hu,hy⟩ := mem_filter.mp hu
      exact (recover t ht hx hq₁).trans (recover u hu hy hq₂).symm
  have left := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (t : Finset (Fin n)) x => x ∈ t) (s := T) (t := univ)
  have right := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (fun (q : Finset (Fin n)) x => x ∉ q) (s := Q) (t := univ)
  simp only [bipartiteAbove, bipartiteBelow] at left right
  have cardT (t) (ht : t ∈ T) : t.card = 3 := (mem_cliqueFinset_iff.mp (mem_filter.mp ht).1).card_eq
  have cardQ (q) (hq : q ∈ Q) : q.card = 4 := (mem_cliqueFinset_iff.mp hq).card_eq
  have a : (∑ x : Fin n, (T.filter (fun t => x ∈ t)).card) = T.card * 3 := by
    rw [← left]
    simpa using sum_congr (s₁ := T) rfl (fun t ht => cardT t ht)
  have b : (∑ x : Fin n, (Q.filter (fun q => x ∉ q)).card) = Q.card * (n-4) := by
    rw [← right]
    simp_rw [show ∀ q : Finset (Fin n), (univ.filter fun x => x ∉ q) = qᶜ by intro q; ext; simp,
      card_compl, Fintype.card_fin]
    simpa using sum_congr (s₁ := Q) rfl (fun q hq => congrArg (fun k => n-k) (cardQ q hq))
  change T.card * 3 ≤ Q.card * (n-4)
  rw [← a, ← b]
  exact sum_le_sum fun x _ => through x

private theorem triangle_constraint {n : ℕ} (hn : 4 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (cover : ∀ u v, G.Adj u v → ∃ S ∈ G.cliqueFinset 4, u ∈ S ∧ v ∈ S) :
    (G.cliqueFinset 3).card * 3 ≤ (G.cliqueFinset 4).card * (n+8) := by
  have hc := unextended G cover
  have h := Nat.mul_le_mul_right 3 (triangles G)
  have eq : n + 8 = n - 4 + 12 := by omega
  rw [eq,Nat.mul_add]
  rw [Nat.add_mul, Nat.mul_assoc] at h
  omega

/-- Every edge is covered at least twice and the edge density exceeds the doubled-cover threshold. -/
def H1 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    ∀ [DecidableRel G.Adj],
    (∀ e ∈ G.edgeFinset, 2 ≤ ((G.cliqueFinset 4).filter (fun Q => e ∈ Q.sym2)).card) →
    9*(n : ℝ)^2/32 < (G.edgeFinset.card : ℝ) →
    (triangleRemovalBound ε * (n : ℝ)^3 / 2 ≤
      (((G.cliqueFinset 3).filter (fun t => ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)).card : ℝ)) →
    (G.cliqueFinset 3).card * 3 ≤ (G.cliqueFinset 4).card * (n+8) →
    ((G.cliqueFinset 4).card : ℝ) ≤ (n : ℝ)^2 / 2 →
    (G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card ≤ (3/16+ε)*n^2

/-- Some edge has a unique covering four-clique and the graph has a positive density of unextended triangles. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : SimpleGraph (Fin n),
    ∀ [DecidableRel G.Adj],
    (∀ u v, G.Adj u v → ∃ S ∈ G.cliqueFinset 4, u ∈ S ∧ v ∈ S) →
    (∃ e ∈ G.edgeFinset, ((G.cliqueFinset 4).filter (fun Q => e ∈ Q.sym2)).card = 1) →
    9*(n : ℝ)^2/40 < (G.edgeFinset.card : ℝ) →
    (triangleRemovalBound ε * (n : ℝ)^3 / 2 ≤
      (((G.cliqueFinset 3).filter (fun t => ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)).card : ℝ)) →
    (G.cliqueFinset 3).card * 3 ≤ (G.cliqueFinset 4).card * (n+8) →
    ((G.cliqueFinset 4).card : ℝ) ≤ (n : ℝ)^2 / 2 →
    (G.edgeFinset.card : ℝ) - (G.cliqueFinset 4).card ≤ (3/16+ε)*n^2

theorem main : H1 → H2 → type_of% @OMA.S_mo_58128.main := by
  intro double single ε hε
  have pos := triangleRemovalBound_pos hε
  obtain ⟨a,ha⟩ := double ε hε
  obtain ⟨b,hb⟩ := single ε hε
  obtain ⟨c,hc⟩ := exists_nat_ge (8/triangleRemovalBound ε)
  refine ⟨max (max a b) (max c 4), ?_⟩
  intro n hn G dec cover
  by_contra! gap
  have posGap : (0 : ℝ) ≤ (3/16+ε)*(n:ℝ)^2 := by positivity
  have eqBound : (G.edgeFinset.card : ℝ) ≤ (n:ℝ)^2/2 := by
    have h := card_edgeFinset_le_card_choose_two (G := G)
    simp only [Fintype.card_fin, Nat.choose_two_right] at h
    have hn' : n*(n-1) ≤ n^2 := by rw [sq]; gcongr; omega
    have d : 2*G.edgeFinset.card ≤ n^2 := by omega
    have q : 2*(G.edgeFinset.card : ℝ) ≤ n^2 := by exact_mod_cast d
    linarith
  have qBound : ((G.cliqueFinset 4).card : ℝ) ≤ (n:ℝ)^2/2 := by linarith
  have dense : triangleRemovalBound ε * (n:ℝ)^3 ≤ ((G.cliqueFinset 3).card : ℝ) :=
    le_of_not_gt (fun f => gap.not_ge (sparse G cover f))
  have nLarge : 8 ≤ triangleRemovalBound ε * (n:ℝ) := by
    rw [mul_comm]
    apply (div_le_iff₀ pos).mp
    exact hc.trans (by exact_mod_cast (show c ≤ n by omega))
  have tr : ((G.cliqueFinset 3).card : ℝ) ≤ ((G.cliqueFinset 3).filter (fun t =>
      ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)).card + ((G.cliqueFinset 4).card : ℝ) * 4 := by
    exact_mod_cast triangles G
  have many : triangleRemovalBound ε*(n:ℝ)^3/2 ≤ ((G.cliqueFinset 3).filter (fun t =>
      ¬ ∃ Q ∈ G.cliqueFinset 4, t ⊆ Q)).card := by
    nlinarith only [mul_le_mul_of_nonneg_right nLarge (sq_nonneg (n:ℝ)), dense, qBound, tr]
  have one (e) (he : e ∈ G.edgeFinset) :
      1 ≤ ((G.cliqueFinset 4).filter (fun Q => e ∈ Q.sym2)).card := by
    obtain ⟨x,y,rfl⟩ : ∃ x y, e = s(x,y) := e.inductionOn fun x y => ⟨x,y,rfl⟩
    obtain ⟨S,hS,hx,hy⟩ := cover x y (by simpa using he)
    exact card_pos.mpr ⟨S,mem_filter.mpr ⟨hS,mk_mem_sym2_iff.mpr ⟨hx,hy⟩⟩⟩
  have err : 0 ≤ ε*(n:ℝ)^2 := by positivity
  have inc := triangle_constraint (by omega : 4 ≤ n) G cover
  by_cases twice : ∀ e ∈ G.edgeFinset, 2 ≤ ((G.cliqueFinset 4).filter (fun Q => e ∈ Q.sym2)).card
  · have cov : (G.edgeFinset.card : ℝ)*2 ≤ ((G.cliqueFinset 4).card : ℝ)*6 := by
      exact_mod_cast edge_cover_bound G twice
    exact gap.not_ge (ha n (by omega) G twice (by nlinarith only [gap,err,cov]) many inc qBound)
  · push Not at twice
    obtain ⟨e,he,small⟩ := twice
    have cov : (G.edgeFinset.card : ℝ)*1 ≤ ((G.cliqueFinset 4).card : ℝ)*6 := by
      exact_mod_cast edge_cover_bound G one
    exact gap.not_ge (hb n (by omega) G cover ⟨e,he,by have := one e he; omega⟩
      (by nlinarith only [gap,err,cov]) many inc qBound)

end OMA.R_mo_58128_R1
