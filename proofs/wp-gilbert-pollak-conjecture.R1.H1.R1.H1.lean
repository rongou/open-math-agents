import OMAReductions.R_wp_gilbert_pollak_conjecture_R1_H1_R1

-- Proof of wp-gilbert-pollak-conjecture.R1.H1.R1.H1 (Gilbert and Pollak 1968, three terminals)

/-!
# Gilbert-Pollak Theorem for Three Terminals

For every 3-element set `P` in the Euclidean plane and every Steiner tree `T` on `Q ⊇ P`,
there is a spanning tree `M` on `P` such that `(√3 / 2) * treeLength P M ≤ treeLength Q T`.

The proof has three ingredients:
1. **Steiner median bound in `T`:** splitting the unique path in `T` between two terminals at the
   first vertex visited from the third terminal yields three edge-disjoint paths meeting at some
   vertex `s ∈ Q`, proving `dist a s + dist b s + dist c s ≤ treeLength Q T`.
2. **Spanning 2-star on `P`:** ordering the three elements `A, B, C` of `P` so `BC` is a longest
   side of triangle `ABC`, the star tree `M` centered at `A` is a tree on `P` of length
   `dist A B + dist A C`.
3. **Zero-trigonometry Torricelli-Lagrange inequality:** rotating `(S - A) - (B - A)` by `±60°`
   via the 90-degree plane rotation `rot90` and the 2D Lagrange identity proves
   `(√3 / 2) * (dist A B + dist A C) ≤ dist A S + dist B S + dist C S` for every point `S`.
-/

namespace GilbertPollakThree

open OMA.S_wp_gilbert_pollak_conjecture
open OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1

/-- Along any simple path `q` ending in `L`, there is a simple prefix `r` reaching `L` whose only
vertex in `L` is its endpoint. -/
lemma exists_path_to_support {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L : List V} {x y : V} (q : G.Walk x y) (hy : y ∈ L) (hq : q.IsPath) :
    ∃ s ∈ L, ∃ r : G.Walk x s,
      r.IsPath ∧ r.support ⊆ q.support ∧ ∀ z ∈ r.support, z ∈ L → z = s := by
  induction q with
  | @nil u =>
    refine ⟨u, hy, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, List.Subset.refl _, ?_⟩
    intro z hz _
    exact SimpleGraph.Walk.mem_support_nil_iff.mp hz
  | @cons u v w hadj q' ih =>
    by_cases hu : u ∈ L
    · refine ⟨u, hu, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, ?_, ?_⟩
      · intro z hz
        rw [SimpleGraph.Walk.mem_support_nil_iff.mp hz]
        exact SimpleGraph.Walk.start_mem_support _
      · intro z hz _
        exact SimpleGraph.Walk.mem_support_nil_iff.mp hz
    · rcases (SimpleGraph.Walk.cons_isPath_iff hadj q').mp hq with ⟨hq', hu_q'⟩
      obtain ⟨s, hsL, r', hr', hsub, honly⟩ := ih hy hq'
      have hu_r' : u ∉ r'.support := fun h => hu_q' (hsub h)
      refine ⟨s, hsL, SimpleGraph.Walk.cons hadj r',
        (SimpleGraph.Walk.cons_isPath_iff hadj r').mpr ⟨hr', hu_r'⟩, ?_, ?_⟩
      · intro z hz
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
        exact hz.imp_right fun h => hsub h
      · intro z hz hzL
        simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact (hu hzL).elim
        · exact honly z hz hzL

/-- Every tree `T` on `Q` contains a vertex `s` whose sum of Euclidean distances to three given
vertices of `Q` is at most `treeLength Q T`. -/
lemma exists_steiner_median (Q : Finset (EuclideanSpace ℝ (Fin 2)))
    (T : SimpleGraph Q) (hT : T.IsTree) (ua ub uc : Q) :
    ∃ s : Q, dist ua.1 s.1 + dist ub.1 s.1 + dist uc.1 s.1 ≤ treeLength Q T := by
  classical
  obtain ⟨p_ab, hp_ab, _⟩ := hT.existsUnique_path ua ub
  obtain ⟨q, hq, _⟩ := hT.existsUnique_path uc ua
  obtain ⟨s, hs, r, hr, _, honly⟩ :=
    exists_path_to_support q (SimpleGraph.Walk.start_mem_support p_ab) hq
  let p1 := p_ab.takeUntil s hs
  let p2 := p_ab.dropUntil s hs
  have hp_eq : p1.append p2 = p_ab := p_ab.take_spec hs
  have hp12_edges : p1.edges ++ p2.edges = p_ab.edges := by
    rw [← SimpleGraph.Walk.edges_append, hp_eq]
  have hp12_nd : (p1.edges ++ p2.edges).Nodup := by
    rw [hp12_edges]
    exact hp_ab.edges_nodup
  have hr_fst_nd : (r.darts.map (·.fst) ++ [s]).Nodup := by
    rw [SimpleGraph.Walk.map_fst_darts_append]
    exact hr.support_nodup
  have hr_fst_disj : (r.darts.map (·.fst)).Disjoint [s] :=
    (List.nodup_append'.mp hr_fst_nd).2.2
  have hdisj : (p1.edges ++ p2.edges).Disjoint r.edges := by
    rw [hp12_edges]
    intro e hep her
    rw [SimpleGraph.Walk.edges_eq_map_darts] at her
    rcases List.mem_map.mp her with ⟨d, hd, rfl⟩
    have hdfst_r : d.fst ∈ r.support :=
      SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts r hd
    have hdfst_p : d.fst ∈ p_ab.support :=
      SimpleGraph.Walk.fst_mem_support_of_mem_edges p_ab hep
    have hdfst_eq : d.fst = s := honly d.fst hdfst_r hdfst_p
    exact hr_fst_disj (List.mem_map.mpr ⟨d, hd, rfl⟩) (List.mem_singleton.mpr hdfst_eq)
  have hall_nd : ((p1.darts ++ p2.darts ++ r.darts).map SimpleGraph.Dart.edge).Nodup := by
    rw [List.map_append, List.map_append, ← SimpleGraph.Walk.edges_eq_map_darts,
      ← SimpleGraph.Walk.edges_eq_map_darts, ← SimpleGraph.Walk.edges_eq_map_darts]
    exact List.nodup_append'.mpr ⟨hp12_nd, hr.edges_nodup, hdisj⟩
  have hsum_le := sum_darts_le_treeLength Q T (p1.darts ++ p2.darts ++ r.darts) hall_nd
  simp only [List.map_append, List.sum_append] at hsum_le
  have hd1 := walk_dist_le_sum_darts Q T p1
  have hd2 := walk_dist_le_sum_darts Q T p2
  have hd3 := walk_dist_le_sum_darts Q T r
  refine ⟨s, ?_⟩
  rw [dist_comm ub.1 s.1]
  linarith

/-- On a 3-point set `P` consisting of distinct points `A, B, C`, the 2-edge star centered at `A`
is a tree of length `dist A B + dist A C`. -/
lemma exists_star_tree (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (A B C : EuclideanSpace ℝ (Fin 2))
    (hA : A ∈ P) (hB : B ∈ P) (hC : C ∈ P)
    (hmem : ∀ x ∈ P, x = A ∨ x = B ∨ x = C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ M : SimpleGraph P, M.IsTree ∧ treeLength P M = dist A B + dist A C := by
  let pA : P := ⟨A, hA⟩
  let pB : P := ⟨B, hB⟩
  let pC : P := ⟨C, hC⟩
  have hpAB : pA ≠ pB := fun h => hAB (congr_arg Subtype.val h)
  have hpAC : pA ≠ pC := fun h => hAC (congr_arg Subtype.val h)
  have hpBC : pB ≠ pC := fun h => hBC (congr_arg Subtype.val h)
  have : Nonempty P := ⟨pA⟩
  let M : SimpleGraph P :=
    { Adj := fun u v => (u = pA ∧ (v = pB ∨ v = pC)) ∨ (v = pA ∧ (u = pB ∨ u = pC))
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨fun u h => by
        rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
        · exact hpAB (h1.symm.trans h2)
        · exact hpAC (h1.symm.trans h2)
        · exact hpAB (h1.symm.trans h2)
        · exact hpAC (h1.symm.trans h2)⟩ }
  have h_star : ∀ x y, M.Adj x y → x ≠ pA → y = pA := by
    intro x y hadj hx
    rcases hadj with ⟨rfl, _⟩ | ⟨hy, _⟩
    · exact (hx rfl).elim
    · exact hy
  have hreach : ∀ x : P, M.Reachable pA x := by
    intro x
    rcases hmem x.1 x.2 with h | h | h
    · have hx : x = pA := Subtype.ext h
      subst hx
      exact SimpleGraph.Reachable.refl pA
    · have hx : x = pB := Subtype.ext h
      subst hx
      exact (show M.Adj pA pB from Or.inl ⟨rfl, Or.inl rfl⟩).reachable
    · have hx : x = pC := Subtype.ext h
      subst hx
      exact (show M.Adj pA pC from Or.inl ⟨rfl, Or.inr rfl⟩).reachable
  have hconn : M.Connected :=
    SimpleGraph.Connected.mk fun x y => (hreach x).symm.trans (hreach y)
  have hacyc : M.IsAcyclic := by
    intro u c hc
    have h3len := hc.three_le_length
    have hnd := hc.support_nodup
    match c with
    | .nil => simp at h3len
    | .cons _ .nil => simp at h3len
    | .cons _ (.cons _ .nil) => simp at h3len
    | @SimpleGraph.Walk.cons _ _ _ v _ h1
        (@SimpleGraph.Walk.cons _ _ _ w _ h2
          (@SimpleGraph.Walk.cons _ _ _ x _ h3 q')) =>
      simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons,
        List.mem_cons] at hnd
      rcases hnd with ⟨hvwx, hw_rest, _⟩
      have hv_ne_x : v ≠ x := by
        intro hvx
        apply hvwx
        right
        rw [hvx]
        exact SimpleGraph.Walk.start_mem_support q'
      have hw_ne_u : w ≠ u := by
        intro hwu
        apply hw_rest
        rw [hwu]
        exact SimpleGraph.Walk.end_mem_support q'
      by_cases hu : u = pA
      · have hv_ne : v ≠ pA := fun hv => M.ne_of_adj h1 (hu.trans hv.symm)
        have hw_eq : w = pA := h_star v w h2 hv_ne
        exact hw_ne_u (hw_eq.trans hu.symm)
      · have hv_eq : v = pA := h_star u v h1 hu
        have hw_ne : w ≠ pA := fun hw => M.ne_of_adj h2 (hv_eq.trans hw.symm)
        have hx_eq : x = pA := h_star w x h3 hw_ne
        exact hv_ne_x (hv_eq.trans hx_eq.symm)
  have hlen : treeLength P M = dist A B + dist A C := by
    classical
    unfold treeLength
    have huniv : (Finset.univ : Finset P) = {pA, pB, pC} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases hmem x.1 x.2 with h | h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Or.inl (Subtype.ext h))
      · exact Or.inr (Or.inr (Subtype.ext h))
    have hpA_not : pA ∉ ({pB, pC} : Finset P) := by
      simp [hpAB, hpAC]
    have hsum_row : ∀ u : P,
        (∑ v : P, @ite ℝ (M.Adj u v) (Classical.propDecidable _) (dist u.1 v.1) 0) =
        @ite ℝ (M.Adj u pA) (Classical.propDecidable _) (dist u.1 A) 0 +
        (@ite ℝ (M.Adj u pB) (Classical.propDecidable _) (dist u.1 B) 0 +
         @ite ℝ (M.Adj u pC) (Classical.propDecidable _) (dist u.1 C) 0) := by
      intro u
      rw [huniv, Finset.sum_insert hpA_not, Finset.sum_pair hpBC]
    have hsum : (∑ u : P, ∑ v : P,
        @ite ℝ (M.Adj u v) (Classical.propDecidable _) (dist u.1 v.1) 0) =
        (dist A B + dist A C) + (dist B A + dist C A) := by
      simp_rw [hsum_row]
      rw [huniv, Finset.sum_insert hpA_not, Finset.sum_pair hpBC]
      simp [M, pA, pB, pC, hpAB, hpAC, hpBC, hpAB.symm, hpAC.symm, hpBC.symm]
    change (∑ u : P, ∑ v : P,
        @ite ℝ (M.Adj u v) (Classical.propDecidable _) (dist u.1 v.1) 0) / 2 =
      dist A B + dist A C
    rw [hsum, dist_comm B A, dist_comm C A]
    ring
  exact ⟨M, ⟨hconn, hacyc⟩, hlen⟩

/-- Counterclockwise 90-degree rotation on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def rot90 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then -(x.ofLp 1) else x.ofLp 0)

/-- Signed 60-degree rotation on `EuclideanSpace ℝ (Fin 2)` for `ε = ±1`. -/
noncomputable def rot60 (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • x - (Real.sqrt 3 / 2 * ε) • rot90 x

lemma norm_sub_sq_2d (w v : EuclideanSpace ℝ (Fin 2)) :
    ‖w - v‖ ^ 2 = ‖w‖ ^ 2 + ‖v‖ ^ 2 - 2 * inner ℝ v w := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]
  ring

lemma lagrange_2d (v w : EuclideanSpace ℝ (Fin 2)) :
    (inner ℝ v w) ^ 2 + (inner ℝ (rot90 v) w) ^ 2 = ‖v‖ ^ 2 * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [rot90, Real.norm_eq_abs, sq_abs]
  ring

lemma rot60_sub (ε : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    rot60 ε (x - y) = rot60 ε x - rot60 ε y := by
  ext i
  fin_cases i <;> simp [rot60, rot90] <;> ring

lemma rot60_norm_eq (ε : ℝ) (hε : ε ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rot60 ε x‖ = ‖x‖ := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖rot60 ε x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [rot60, rot90, Real.norm_eq_abs, sq_abs]
    linear_combination ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) *
      ((1 / 4 : ℝ) * (ε ^ 2) * hsq3 + (3 / 4 : ℝ) * hε)
  nlinarith [norm_nonneg (rot60 ε x), norm_nonneg x]

lemma sub_rot60_norm_eq (ε : ℝ) (hε : ε ^ 2 = 1) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x - rot60 ε x‖ = ‖x‖ := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq : ‖x - rot60 ε x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [rot60, rot90, Real.norm_eq_abs, sq_abs]
    linear_combination ((x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2) *
      ((1 / 4 : ℝ) * (ε ^ 2) * hsq3 + (3 / 4 : ℝ) * hε)
  nlinarith [norm_nonneg (x - rot60 ε x), norm_nonneg x]

lemma sub_rot60_vec_sq (ε : ℝ) (hε : ε ^ 2 = 1) (v w : EuclideanSpace ℝ (Fin 2)) :
    ‖w - rot60 ε v‖ ^ 2 =
      ‖w‖ ^ 2 + ‖v‖ ^ 2 - inner ℝ v w + Real.sqrt 3 * (ε * inner ℝ (rot90 v) w) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct, dotProduct,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [rot60, rot90, Real.norm_eq_abs, sq_abs]
  linear_combination ((v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2) *
    ((1 / 4 : ℝ) * (ε ^ 2) * hsq3 + (3 / 4 : ℝ) * hε)

/-- Pure real algebraic core for the non-obtuse case of Torricelli-Lagrange. -/
lemma acute_real_sq_bound (aL bL cL ip jp ε : ℝ)
    (hb0 : 0 ≤ bL) (hc0 : 0 ≤ cL) (hb_le : bL ≤ aL) (hc_le : cL ≤ aL)
    (hcos : aL ^ 2 = bL ^ 2 + cL ^ 2 - 2 * ip)
    (hobt : -(bL * cL) < 2 * ip)
    (hlag : ip ^ 2 + jp ^ 2 = cL ^ 2 * bL ^ 2)
    (hε : ε ^ 2 = 1) (hε_nn : 0 ≤ ε * jp) :
    (Real.sqrt 3 / 2 * (bL + cL)) ^ 2 ≤ bL ^ 2 + cL ^ 2 - ip + Real.sqrt 3 * (ε * jp) := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_nn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have h_upper : 2 * ip ≤ bL * cL := by
    by_cases hbc : bL ≤ cL
    · have h1 : bL ^ 2 ≤ bL * cL := by nlinarith
      have h2 : cL ^ 2 ≤ aL ^ 2 := by nlinarith
      linarith
    · have h1 : cL ^ 2 ≤ bL * cL := by nlinarith
      have h2 : bL ^ 2 ≤ aL ^ 2 := by nlinarith
      linarith
  have h_ip_sq : ip ^ 2 ≤ (1 / 4 : ℝ) * bL ^ 2 * cL ^ 2 := by nlinarith
  have h_jp_sq : (3 / 4 : ℝ) * bL ^ 2 * cL ^ 2 ≤ jp ^ 2 := by linarith
  have hε_sq_ge : (Real.sqrt 3 / 2 * (bL * cL)) ^ 2 ≤ (ε * jp) ^ 2 := by
    have h_eq : (ε * jp) ^ 2 = jp ^ 2 := by linear_combination jp ^ 2 * hε
    nlinarith
  have hε_ge : Real.sqrt 3 / 2 * (bL * cL) ≤ ε * jp := by nlinarith
  have hmul : Real.sqrt 3 * (Real.sqrt 3 / 2 * (bL * cL)) ≤ Real.sqrt 3 * (ε * jp) :=
    mul_le_mul_of_nonneg_left hε_ge hsqrt3_nn
  nlinarith [sq_nonneg (bL - cL)]

/-- Triangle-inequality upper bound after rotating `(S - A) - (B - A)` by `60°`. -/
lemma norm_sub_rot60_le_dists (A B C S : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) (hε : ε ^ 2 = 1) :
    ‖(C - A) - rot60 ε (B - A)‖ ≤ dist A S + dist B S + dist C S := by
  have hdecomp : (C - A) - rot60 ε (B - A) =
      ((C - A) - (S - A)) + ((S - A) - rot60 ε (S - A)) + rot60 ε ((S - A) - (B - A)) := by
    rw [rot60_sub ε (S - A) (B - A)]
    abel
  have hnorm_sum : ‖(C - A) - rot60 ε (B - A)‖ ≤
      ‖(C - A) - (S - A)‖ + ‖(S - A) - rot60 ε (S - A)‖ + ‖rot60 ε ((S - A) - (B - A))‖ := by
    rw [hdecomp]
    exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
  rw [sub_rot60_norm_eq ε hε (S - A), rot60_norm_eq ε hε ((S - A) - (B - A))] at hnorm_sum
  have huA : ‖S - A‖ = dist A S := by rw [dist_comm, dist_eq_norm]
  have huB : ‖(S - A) - (B - A)‖ = dist B S := by
    rw [dist_comm, dist_eq_norm]
    congr 1
    abel
  have huC : ‖(C - A) - (S - A)‖ = dist C S := by
    rw [dist_eq_norm]
    congr 1
    abel
  linarith

/-- Zero-trigonometry Torricelli-Lagrange inequality: when `BC` is at least as long as `AB` and
`AC`, `(√3 / 2) * (dist A B + dist A C) ≤ dist A S + dist B S + dist C S` for every point `S`. -/
lemma torricelli_lagrange (A B C S : EuclideanSpace ℝ (Fin 2))
    (hAB_le : dist A B ≤ dist B C) (hAC_le : dist A C ≤ dist B C) :
    Real.sqrt 3 / 2 * (dist A B + dist A C) ≤ dist A S + dist B S + dist C S := by
  have hcL : dist A B = ‖B - A‖ := by rw [dist_comm, dist_eq_norm]
  have hbL : dist A C = ‖C - A‖ := by rw [dist_comm, dist_eq_norm]
  have haL : dist B C = ‖(C - A) - (B - A)‖ := by
    rw [dist_comm, dist_eq_norm]
    congr 1
    abel
  have hc0 : 0 ≤ ‖B - A‖ := norm_nonneg _
  have hb0 : 0 ≤ ‖C - A‖ := norm_nonneg _
  have ha0 : 0 ≤ ‖(C - A) - (B - A)‖ := norm_nonneg _
  have hc_le_a : ‖B - A‖ ≤ ‖(C - A) - (B - A)‖ := by linarith
  have hb_le_a : ‖C - A‖ ≤ ‖(C - A) - (B - A)‖ := by linarith
  have hcos := norm_sub_sq_2d (C - A) (B - A)
  by_cases hobt : 2 * inner ℝ (B - A) (C - A) ≤ -(‖C - A‖ * ‖B - A‖)
  · have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have ha_sq : (Real.sqrt 3 / 2 * (‖C - A‖ + ‖B - A‖)) ^ 2 ≤ ‖(C - A) - (B - A)‖ ^ 2 := by
      nlinarith [sq_nonneg (‖C - A‖ - ‖B - A‖)]
    have ha_le : Real.sqrt 3 / 2 * (‖C - A‖ + ‖B - A‖) ≤ ‖(C - A) - (B - A)‖ := by nlinarith
    have htri : ‖(C - A) - (B - A)‖ ≤ dist A S + dist B S + dist C S := by
      have h1 := dist_triangle B S C
      rw [dist_comm S C, haL] at h1
      linarith [dist_nonneg (x := A) (y := S)]
    rw [hcL, hbL, add_comm ‖B - A‖ ‖C - A‖]
    exact ha_le.trans htri
  · have hobt' : -(‖C - A‖ * ‖B - A‖) < 2 * inner ℝ (B - A) (C - A) := lt_of_not_ge hobt
    let ε : ℝ := if 0 ≤ inner ℝ (rot90 (B - A)) (C - A) then 1 else -1
    have hε : ε ^ 2 = 1 := by
      dsimp only [ε]
      split_ifs <;> norm_num
    have hε_nn : 0 ≤ ε * inner ℝ (rot90 (B - A)) (C - A) := by
      dsimp only [ε]
      split_ifs with h <;> linarith
    have hsq_le : (Real.sqrt 3 / 2 * (‖C - A‖ + ‖B - A‖)) ^ 2 ≤
        ‖(C - A) - rot60 ε (B - A)‖ ^ 2 := by
      rw [sub_rot60_vec_sq ε hε (B - A) (C - A)]
      exact acute_real_sq_bound _ _ _ _ _ ε hb0 hc0 hb_le_a hc_le_a hcos hobt'
        (lagrange_2d (B - A) (C - A)) hε hε_nn
    have htarget : Real.sqrt 3 / 2 * (‖C - A‖ + ‖B - A‖) ≤ ‖(C - A) - rot60 ε (B - A)‖ := by
      nlinarith [norm_nonneg ((C - A) - rot60 ε (B - A))]
    rw [hcL, hbL, add_comm ‖B - A‖ ‖C - A‖]
    exact htarget.trans (norm_sub_rot60_le_dists A B C S ε hε)

/-- Ordered 3-terminal Steiner ratio bound when `BC` is a longest side of `ABC`. -/
lemma three_points_ordered (P : Finset (EuclideanSpace ℝ (Fin 2)))
    (A B C : EuclideanSpace ℝ (Fin 2))
    (hA : A ∈ P) (hB : B ∈ P) (hC : C ∈ P)
    (hmem : ∀ x ∈ P, x = A ∨ x = B ∨ x = C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (h1 : dist A B ≤ dist B C) (h2 : dist A C ≤ dist B C)
    (Q : Finset (EuclideanSpace ℝ (Fin 2))) (hPQ : P ⊆ Q)
    (T : SimpleGraph Q) (hT : T.IsTree) :
    ∃ M : SimpleGraph P, M.IsTree ∧
      Real.sqrt 3 / 2 * treeLength P M ≤ treeLength Q T := by
  let uA : Q := ⟨A, hPQ hA⟩
  let uB : Q := ⟨B, hPQ hB⟩
  let uC : Q := ⟨C, hPQ hC⟩
  obtain ⟨s, hs⟩ := exists_steiner_median Q T hT uA uB uC
  obtain ⟨M, hM, hlenM⟩ := exists_star_tree P A B C hA hB hC hmem hAB hAC hBC
  refine ⟨M, hM, ?_⟩
  rw [hlenM]
  exact (torricelli_lagrange A B C s.1 h1 h2).trans hs

end GilbertPollakThree

theorem OMA.solution : OMA.R_wp_gilbert_pollak_conjecture_R1_H1_R1.H1 := by
  intro P hP Q hPQ T hT
  obtain ⟨a, b, c, hab, hac, hbc, hP_eq⟩ := Finset.card_eq_three.mp hP
  have ha : a ∈ P := by
    rw [hP_eq]
    exact Finset.mem_insert_self a _
  have hb : b ∈ P := by
    rw [hP_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self b _)
  have hc : c ∈ P := by
    rw [hP_eq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self c))
  have hmem : ∀ x ∈ P, x = a ∨ x = b ∨ x = c := by
    intro x hx
    rw [hP_eq] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Or.inl rfl
    · rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Finset.mem_singleton.mp hx))
  by_cases h_bc : dist a b ≤ dist b c ∧ dist a c ≤ dist b c
  · exact GilbertPollakThree.three_points_ordered P a b c ha hb hc hmem hab hac hbc
      h_bc.1 h_bc.2 Q hPQ T hT
  · by_cases h_ac : dist a b ≤ dist a c ∧ dist b c ≤ dist a c
    · refine GilbertPollakThree.three_points_ordered P b a c hb ha hc ?_ hab.symm hbc hac
        (by rw [dist_comm]; exact h_ac.1) h_ac.2 Q hPQ T hT
      intro x hx
      rcases hmem x hx with h | h | h <;> tauto
    · rw [not_and_or] at h_bc h_ac
      have hca : dist c a ≤ dist a b := by
        rw [dist_comm]
        rcases h_bc with h1 | h1 <;> rcases h_ac with h2 | h2 <;> linarith
      have hcb : dist c b ≤ dist a b := by
        rw [dist_comm]
        rcases h_bc with h1 | h1 <;> rcases h_ac with h2 | h2 <;> linarith
      refine GilbertPollakThree.three_points_ordered P c a b hc ha hb ?_ hac.symm hbc.symm hab
        hca hcb Q hPQ T hT
      intro x hx
      rcases hmem x hx with h | h | h <;> tauto
