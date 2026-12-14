import OMAReductions.R_wp_gilbert_pollak_conjecture_R1

-- Reduction wp-gilbert-pollak-conjecture.R1.H1.R1 of Gilbert-Pollak conjecture (two to seven terminals)

/-!
# Gilbert-Pollak for two to seven terminals: split by exact terminal count

* Two terminals (`P.card = 2`) is proved unconditionally in this file via the triangle inequality
  along the unique simple path between the two terminals in `T` and `√3 / 2 ≤ 1`.
* `H1` (`P.card = 3`): Gilbert and Pollak (1968).
* `H2` (`P.card = 4`): Pollak (1978).
* `H3` (`P.card = 5`): Du, Hwang and Yao (1985).
* `H4` (`6 ≤ P.card ≤ 7`): Rubinstein and Thomas (1991) and de Wet (2009).
-/

namespace OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1

open OMA.S_wp_gilbert_pollak_conjecture

/-- The Euclidean distance between endpoints of any walk is at most the sum of its dart lengths. -/
lemma walk_dist_le_sum_darts (Q : Finset (EuclideanSpace ℝ (Fin 2))) (T : SimpleGraph Q)
    {x y : Q} (p : T.Walk x y) :
    dist x.1 y.1 ≤ (p.darts.map fun d => dist d.fst.1 d.snd.1).sum := by
  induction p with
  | nil => simp
  | @cons u v w _ p ih =>
    simp only [SimpleGraph.Walk.darts_cons, List.map_cons, List.sum_cons]
    linarith [dist_triangle u.1 v.1 w.1]

/-- Any list of darts in `T` with pairwise distinct undirected edges has total length at most
`treeLength Q T`. -/
lemma sum_darts_le_treeLength (Q : Finset (EuclideanSpace ℝ (Fin 2))) (T : SimpleGraph Q)
    (ds : List T.Dart) (hnd : (ds.map SimpleGraph.Dart.edge).Nodup) :
    (ds.map fun d => dist d.fst.1 d.snd.1).sum ≤ treeLength Q T := by
  classical
  have hds : ds.Nodup := hnd.of_map SimpleGraph.Dart.edge
  have h1 : (ds.map SimpleGraph.Dart.toProd).Nodup :=
    hds.map SimpleGraph.Dart.toProd_injective
  have h2 : ((ds.map SimpleGraph.Dart.symm).map SimpleGraph.Dart.toProd).Nodup :=
    (hds.map SimpleGraph.Dart.symm_involutive.injective).map SimpleGraph.Dart.toProd_injective
  have hdisj : (ds.map SimpleGraph.Dart.toProd).Disjoint
      ((ds.map SimpleGraph.Dart.symm).map SimpleGraph.Dart.toProd) := by
    intro p hp1 hp2
    rcases List.mem_map.mp hp1 with ⟨d1, hd1, rfl⟩
    rcases List.mem_map.mp hp2 with ⟨d2', hd2', heq⟩
    rcases List.mem_map.mp hd2' with ⟨d2, hd2, rfl⟩
    have hd12 : d2.symm = d1 := SimpleGraph.Dart.ext _ _ heq
    have hedge : d1.edge = d2.edge := by rw [← hd12, SimpleGraph.Dart.edge_symm]
    have heq_d : d1 = d2 := (List.nodup_map_iff_inj_on hds).mp hnd d1 hd1 d2 hd2 hedge
    subst heq_d
    exact d1.symm_ne hd12
  let pairs : List (Q × Q) :=
    ds.map SimpleGraph.Dart.toProd ++ (ds.map SimpleGraph.Dart.symm).map SimpleGraph.Dart.toProd
  have hpairs : pairs.Nodup := List.nodup_append'.mpr ⟨h1, h2, hdisj⟩
  let f : Q × Q → ℝ := fun p => if T.Adj p.1 p.2 then dist p.1.1 p.2.1 else 0
  have hmap1 : (ds.map SimpleGraph.Dart.toProd).map f =
      ds.map fun d => dist d.fst.1 d.snd.1 := by
    rw [List.map_map]
    refine List.map_congr_left fun d _ => ?_
    exact if_pos d.adj
  have hmap2 : ((ds.map SimpleGraph.Dart.symm).map SimpleGraph.Dart.toProd).map f =
      ds.map fun d => dist d.fst.1 d.snd.1 := by
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun d _ => ?_
    change (if T.Adj d.snd d.fst then dist d.snd.1 d.fst.1 else 0) = dist d.fst.1 d.snd.1
    rw [if_pos d.adj.symm, dist_comm]
  have hpairs_sum : pairs.toFinset.sum f = 2 * (ds.map fun d => dist d.fst.1 d.snd.1).sum := by
    rw [List.sum_toFinset f hpairs]
    simp only [pairs, List.map_append, List.sum_append, hmap1, hmap2]
    ring
  have hle_univ : pairs.toFinset.sum f ≤ (Finset.univ : Finset (Q × Q)).sum f := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun p _ _ => ?_
    change 0 ≤ if T.Adj p.1 p.2 then dist p.1.1 p.2.1 else 0
    split_ifs
    · exact dist_nonneg
    · exact le_rfl
  have huniv_eq : (Finset.univ : Finset (Q × Q)).sum f = 2 * treeLength Q T := by
    unfold treeLength
    rw [Fintype.sum_prod_type]
    have hcongr : (∑ x : Q, ∑ y : Q, f (x, y)) =
        ∑ u : Q, ∑ v : Q, @ite ℝ (T.Adj u v) (Classical.propDecidable _) (dist u.1 v.1) 0 := by
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
      change (if T.Adj u v then dist u.1 v.1 else 0) = _
      split_ifs <;> rfl
    rw [hcongr]
    ring
  linarith

/-- Two terminals: the single-edge tree has length `dist a b ≤ treeLength Q T`. -/
lemma two_points (P : Finset (EuclideanSpace ℝ (Fin 2))) (hP : P.card = 2)
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) (hPQ : P ⊆ Q)
    (T : SimpleGraph Q) (hT : T.IsTree) :
    ∃ M : SimpleGraph P, M.IsTree ∧
      Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hP
  let haP : a ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := Finset.mem_insert_self a {b}
  let hbP : b ∈ ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) :=
    Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  let pa : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := ⟨a, haP⟩
  let pb : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := ⟨b, hbP⟩
  have hpab : pa ≠ pb := fun h => hab (congr_arg Subtype.val h)
  have : Nonempty ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))) := ⟨pa⟩
  have hM : (⊤ : SimpleGraph ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))).IsTree := by
    refine ⟨SimpleGraph.Connected.mk fun x y => ?_, SimpleGraph.IsAcyclic.of_card_le_two ?_⟩
    · by_cases hxy : x = y
      · subst hxy
        exact SimpleGraph.Reachable.refl x
      · exact (show (⊤ : SimpleGraph _).Adj x y from hxy).reachable
    · rw [ENat.card_eq_coe_fintype_card, Fintype.card_coe, Finset.card_pair hab]
      norm_num
  have hlenM : treeLength {a, b} (⊤ : SimpleGraph ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) =
      dist a b := by
    classical
    unfold treeLength
    have huniv : (Finset.univ : Finset ({a, b} : Finset (EuclideanSpace ℝ (Fin 2)))) = {pa, pb} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Finset.mem_insert.mp x.2 with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h))
    have hsum : (∑ u : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))),
        ∑ v : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))),
          @ite ℝ ((⊤ : SimpleGraph _).Adj u v) (Classical.propDecidable _) (dist u.1 v.1) 0) =
        dist a b + dist b a := by
      rw [huniv, Finset.sum_pair hpab, Finset.sum_pair hpab, Finset.sum_pair hpab]
      simp [pa, pb, hpab, hpab.symm]
    change (∑ u : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))),
        ∑ v : ({a, b} : Finset (EuclideanSpace ℝ (Fin 2))),
          @ite ℝ ((⊤ : SimpleGraph _).Adj u v) (Classical.propDecidable _) (dist u.1 v.1) 0) / 2 =
        dist a b
    rw [hsum, dist_comm b a]
    ring
  let ua : Q := ⟨a, hPQ haP⟩
  let ub : Q := ⟨b, hPQ hbP⟩
  obtain ⟨w, hw, _⟩ := hT.existsUnique_path ua ub
  have hdist_le : dist a b ≤ treeLength Q T :=
    (walk_dist_le_sum_darts Q T w).trans (sum_darts_le_treeLength Q T w.darts hw.edges_nodup)
  have hsqrt : Real.sqrt 3 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hd0 : 0 ≤ dist a b := dist_nonneg
  refine ⟨⊤, hM, ?_⟩
  rw [hlenM]
  nlinarith

/-- Three terminals (Gilbert and Pollak, 1968). -/
def H1 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = 3 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

/-- Four terminals (Pollak, 1978). -/
def H2 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = 4 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

/-- Five terminals (Du, Hwang and Yao, 1985). -/
def H3 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = 5 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

/-- Six or seven terminals (Rubinstein and Thomas, 1991; de Wet, 2009). -/
def H4 : Prop :=
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), 6 ≤ P.card → P.card ≤ 7 →
    ∀ Q : Finset (EuclideanSpace ℝ (Fin 2)), P ⊆ Q →
      ∀ T : SimpleGraph Q, T.IsTree →
        ∃ M : SimpleGraph P, M.IsTree ∧
          Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T

theorem main : H1 → H2 → H3 → H4 → OMA.R_wp_gilbert_pollak_conjecture_R1.H1 := by
  intro h1 h2 h3 h4 P hlo hhi Q hPQ T hT
  have hcases : P.card = 2 ∨ P.card = 3 ∨ P.card = 4 ∨ P.card = 5 ∨ (6 ≤ P.card ∧ P.card ≤ 7) := by
    omega
  rcases hcases with h | h | h | h | ⟨h6, h7⟩
  · exact two_points P h Q hPQ T hT
  · exact h1 P h Q hPQ T hT
  · exact h2 P h Q hPQ T hT
  · exact h3 P h Q hPQ T hT
  · exact h4 P h6 h7 Q hPQ T hT

end OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1
