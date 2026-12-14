import OMAStatements.S_mo_159968

/-!
# Five planar points distinguish the five linkage methods

The five points of `gridPoint` are labeled A through E. All five methods first join A and D.
The next two clusters are ABD and ABDE (single), BC and BCE (complete), BC and ABCD (average),
ABD and CE (centroid), or ABD and ABCD (energy).
The score comparisons use rational bounds on square roots. With at most four points, at most
three clusters remain after the shared first merge. There are at most three ways to choose
the next pair, and any final merge is forced.
-/

namespace Clustering

open OMA.S_mo_159968

/-- All possible families of merged clusters through the next `depth` steps. -/
private def outcomes {n : ℕ} (depth : ℕ) (P : Family n) : Finset (Family n) :=
  match depth with
  | 0 => {∅}
  | d + 1 => if P.card ≤ 1 then {∅} else
      P.biUnion fun A => (P.erase A).biUnion fun B =>
        (outcomes d (merge P A B)).image (insert (A ∪ B))

private lemma runInOutcomes {n : ℕ} {score : Cluster n → Cluster n → ℝ} {P T : Family n}
    (run : Builds score P T) (d : ℕ) (hd : P.card ≤ d + 1) : T ∈ outcomes d P := by
  induction run generalizing d with
  | stop h => cases d <;> simp [outcomes, h]
  | @step P A B T h _ ih =>
    obtain ⟨ha, hb, hab, _⟩ := h
    have mem := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    have many := Finset.one_lt_card.mpr ⟨A, ha, B, hb, hab⟩
    cases d with
    | zero => omega
    | succ d =>
      rw [outcomes, if_neg (by omega)]
      refine Finset.mem_biUnion.mpr ⟨A, ha, Finset.mem_biUnion.mpr ⟨B, mem, ?_⟩⟩
      apply Finset.mem_image_of_mem
      apply ih
      have hcard := Finset.card_insert_le (A ∪ B) ((P.erase A).erase B)
      rw [Finset.card_erase_of_mem mem, Finset.card_erase_of_mem ha] at hcard
      unfold merge
      omega

/-- At most four starting sites leave at most three clusters after the shared
    merge. Enumerating two more merges gives at most three possible trees. -/
private lemma atMostThreeTrees {n : ℕ} (hn : n < 5) : ∀ a b : Fin n, a ≠ b →
    let P := merge (initial n) {a} {b}
    P.card ≤ 3 ∧ (outcomes 2 P).card ≤ 3 := by
  interval_cases n <;> decide

private theorem lower {n : ℕ} (p : Fin n → Point) (h : Separates p) : 5 ≤ n := by
  obtain ⟨_, a, b, hab, _, trees, hinj, hruns⟩ := h
  by_contra! hn
  obtain ⟨hc, ht⟩ := atMostThreeTrees hn a b hab
  have hlt : (outcomes 2 (merge (initial n) {a} {b})).card < (Finset.univ : Finset (Fin 5)).card := by
    exact lt_of_le_of_lt ht (by decide)
  obtain ⟨i, _, j, _, hne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := trees) hlt (fun j _ => runInOutcomes (hruns j) 2 hc)
  exact hne (hinj (congrArg (fun T => insert {a,b} T) eq))

end Clustering

namespace OMA.S_mo_159968

/-- Integer coordinates of A, B, C, D and E. -/
private def gridPoint (i : Fin 5) : ℤ × ℤ :=
  match i.val with
  | 0 => (24,11)
  | 1 => (38,19)
  | 2 => (39,33)
  | 3 => (26,22)
  | _ => (22,35)

/-- The same integer configuration viewed in the real Euclidean plane. -/
private noncomputable def sites (i : Fin 5) : Point :=
  ((gridPoint i).1, (gridPoint i).2)

-- Only AD, BC and ABD occur as nonsingleton summation domains in the score bounds.
@[local simp] private lemma distinctLabels :
    (0 : Fin 5) ≠ 3 ∧ (1 : Fin 5) ≠ 2 ∧ (0 : Fin 5) ≠ 1 ∧ (1 : Fin 5) ≠ 3 := by decide

private lemma cert_average {n : ℕ} (p : Fin n → Point) (A B : Cluster n) :
    link 2 p A B = meanDist p A B := rfl
private lemma cert_centroid {n : ℕ} (p : Fin n → Point) (A B : Cluster n) :
    link 3 p A B = euclid (center p A) (center p B) := rfl
private lemma cert_energy {n : ℕ} (p : Fin n → Point) (A B : Cluster n) :
    link 4 p A B = 2 * meanDist p A B - meanDist p A A - meanDist p B B := rfl

private lemma cert_min {n : ℕ} (p : Fin n → Point) (A B : Cluster n) (i j : Fin n)
    (hi : i ∈ A) (hj : j ∈ B)
    (hm : ∀ k ∈ A, ∀ l ∈ B, euclid (p i) (p j) ≤ euclid (p k) (p l)) :
    link 0 p A B = euclid (p i) (p j) := by
  classical
  let R := distances p A B
  have mem : euclid (p i) (p j) ∈ R :=
    Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩
  have ne : R.Nonempty := ⟨_, mem⟩
  change (if h : R.Nonempty then R.min' h else 0) = _
  rw [dif_pos ne]
  apply le_antisymm (Finset.min'_le _ _ mem)
  apply Finset.le_min'
  intro x hx
  obtain ⟨⟨k,l⟩, hkl, rfl⟩ := Finset.mem_image.mp hx
  exact hm k (Finset.mem_product.mp hkl).1 l (Finset.mem_product.mp hkl).2

private lemma cert_max {n : ℕ} (p : Fin n → Point) (A B : Cluster n) (i j : Fin n)
    (hi : i ∈ A) (hj : j ∈ B)
    (hm : ∀ k ∈ A, ∀ l ∈ B, euclid (p k) (p l) ≤ euclid (p i) (p j)) :
    link 1 p A B = euclid (p i) (p j) := by
  classical
  let R := distances p A B
  have mem : euclid (p i) (p j) ∈ R :=
    Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr ⟨hi,hj⟩, rfl⟩
  have ne : R.Nonempty := ⟨_, mem⟩
  change (if h : R.Nonempty then R.max' h else 0) = _
  rw [dif_pos ne]
  apply le_antisymm _ (Finset.le_max' _ _ mem)
  apply Finset.max'_le
  intro x hx
  obtain ⟨⟨k,l⟩, hkl, rfl⟩ := Finset.mem_image.mp hx
  exact hm k (Finset.mem_product.mp hkl).1 l (Finset.mem_product.mp hkl).2

private lemma sites_injective : Function.Injective sites := by
  intro i j h
  have h' := congrArg Prod.fst h
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | norm_num [sites, gridPoint, Fin.isValue, Fin.coe_ofNat_eq_mod] at h'

private lemma cert_euclid_comm (a b : Point) : euclid a b = euclid b a := by
  unfold euclid; congr 1; ring

private lemma cert_distances_comm {n : ℕ} (p : Fin n → Point) (A B : Cluster n) :
    distances p A B = distances p B A := by
  classical
  ext x
  unfold distances
  constructor <;> intro hx <;>
    obtain ⟨⟨i,j⟩, hij, rfl⟩ := Finset.mem_image.mp hx <;>
    exact Finset.mem_image.mpr ⟨(j,i), Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp hij).2, (Finset.mem_product.mp hij).1⟩, cert_euclid_comm _ _⟩

private lemma cert_mean_comm {n : ℕ} (p : Fin n → Point) (A B : Cluster n) :
    meanDist p A B = meanDist p B A := by
  unfold meanDist
  rw [Finset.sum_comm, mul_comm (A.card : ℝ) B.card]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  exact cert_euclid_comm _ _

private lemma cert_link_comm {n : ℕ} (j : Fin 5) (p : Fin n → Point) (A B : Cluster n) :
    link j p A B = link j p B A := by
  fin_cases j
  · change (if h : (distances p A B).Nonempty then (distances p A B).min' h else 0) = _
    rw [cert_distances_comm p A B]; rfl
  · change (if h : (distances p A B).Nonempty then (distances p A B).max' h else 0) = _
    rw [cert_distances_comm p A B]; rfl
  · exact cert_mean_comm _ _ _
  · exact cert_euclid_comm _ _
  · change 2 * meanDist p A B - meanDist p A A - meanDist p B B =
      2 * meanDist p B A - meanDist p B B - meanDist p A A
    rw [cert_mean_comm p A B]
    ring

-- Bounds on the square roots used for point and centroid distances. Each
-- endpoint is checked by squaring it in exact rational arithmetic.
private lemma rootBounds (x lo hi : ℝ)
    (lower : lo ^ 2 ≤ x := by norm_num) (upper : x ≤ hi ^ 2 := by norm_num)
    (nonneg : 0 ≤ hi := by norm_num) : lo ≤ Real.sqrt x ∧ Real.sqrt x ≤ hi :=
  ⟨Real.le_sqrt_of_sq_le lower, (Real.sqrt_le_left nonneg).2 upper⟩

private abbrev rad_125_1 := rootBounds 125 (111803 / 10000) (27951 / 2500)
private abbrev rad_153_1 := rootBounds 153 (123693 / 10000) (61847 / 5000)
private abbrev rad_701_4 := rootBounds (701 / 4) (66191 / 5000) (132383 / 10000)
private abbrev rad_185_1 := rootBounds 185 (68007 / 5000) (27203 / 2000)
private abbrev rad_197_1 := rootBounds 197 (35089 / 2500) (140357 / 10000)
private abbrev rad_260_1 := rootBounds 260 (32249 / 2000) (80623 / 5000)
private abbrev rad_290_1 := rootBounds 290 (170293 / 10000) (85147 / 5000)
private abbrev rad_293_1 := rootBounds 293 (42793 / 2500) (171173 / 10000)
private abbrev rad_3050_9 := rootBounds (3050 / 9) (184089 / 10000) (18409 / 1000)
private abbrev rad_1405_4 := rootBounds (1405 / 4) (23427 / 1250) (187417 / 10000)
private abbrev rad_3293_9 := rootBounds (3293 / 9) (95641 / 5000) (191283 / 10000)
private abbrev rad_1873_4 := rootBounds (1873 / 4) (21639 / 1000) (216391 / 10000)
private abbrev rad_512_1 := rootBounds 512 (113137 / 5000) (9051 / 400)
private abbrev rad_580_1 := rootBounds 580 (240831 / 10000) (15052 / 625)
private abbrev rad_709_1 := rootBounds 709 (26627 / 1000) (266271 / 10000)

private abbrev ScoreWindow (m : Fin 5) (A B : Cluster 5) (lo hi : ℝ) : Prop :=
  lo ≤ link m sites A B ∧ link m sites A B ≤ hi

private def gridSq (i j : Fin 5) : ℕ :=
  (((gridPoint i).1 - (gridPoint j).1)^2 + ((gridPoint i).2 - (gridPoint j).2)^2).toNat

private lemma siteDistance (i j : Fin 5) :
    euclid (sites i) (sites j) = Real.sqrt (gridSq i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [sites, euclid, gridPoint, gridSq, Fin.isValue, Fin.coe_ofNat_eq_mod] <;> rfl

/-- Among distinct unordered pairs, only AD realizes the smallest squared distance. -/
private lemma closest (i j : Fin 5) (hne : i ≠ j) (hpair : ¬ SamePair 0 3 i j) :
    euclid (sites 0) (sites 3) < euclid (sites i) (sites j) := by
  have nearest : ∀ a b : Fin 5, a ≠ b → ¬ SamePair 0 3 a b → gridSq 0 3 < gridSq a b := by
    unfold SamePair
    decide
  rw [siteDistance, siteDistance]
  apply Real.sqrt_lt_sqrt (by positivity)
  exact_mod_cast nearest i j hne hpair

private lemma minWindow (A B : Cluster 5) {lo hi : ℝ} (i j : Fin 5)
    (bounds : lo ≤ Real.sqrt (gridSq i j : ℝ) ∧ Real.sqrt (gridSq i j : ℝ) ≤ hi)
    (ha : i ∈ A := by decide) (hb : j ∈ B := by decide)
    (h : ∀ k ∈ A, ∀ l ∈ B, gridSq i j ≤ gridSq k l := by decide) : ScoreWindow 0 A B lo hi := by
  have eq := cert_min sites A B i j ha hb (by
    intro k hk l hl
    rw [siteDistance, siteDistance]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h k hk l hl))
  unfold ScoreWindow
  rw [eq, siteDistance]
  exact bounds

private lemma maxWindow (A B : Cluster 5) {lo hi : ℝ} (i j : Fin 5)
    (bounds : lo ≤ Real.sqrt (gridSq i j : ℝ) ∧ Real.sqrt (gridSq i j : ℝ) ≤ hi)
    (ha : i ∈ A := by decide) (hb : j ∈ B := by decide)
    (h : ∀ k ∈ A, ∀ l ∈ B, gridSq k l ≤ gridSq i j := by decide) : ScoreWindow 1 A B lo hi := by
  have eq := cert_max sites A B i j ha hb (by
    intro k hk l hl
    rw [siteDistance, siteDistance]
    exact Real.sqrt_le_sqrt (by exact_mod_cast h k hk l hl))
  unfold ScoreWindow
  rw [eq, siteDistance]
  exact bounds

private lemma centroidWindow (A B : Cluster 5) {lo hi q : ℝ}
    (bounds : lo ≤ Real.sqrt q ∧ Real.sqrt q ≤ hi)
    (sq : ((center sites A).1 - (center sites B).1)^2 +
          ((center sites A).2 - (center sites B).2)^2 = q := by
      norm_num [center, sites, gridPoint, Finset.sum_insert, Finset.card_insert_of_notMem,
        Fin.isValue, Fin.coe_ofNat_eq_mod]) :
    ScoreWindow 3 A B lo hi := by
  unfold ScoreWindow
  rw [cert_centroid, euclid, sq]
  exact bounds

-- The interval names give the method and its two clusters. For example,
-- single_B_AD bounds the single-linkage score between B and the cluster AD.
private abbrev single_B_C := minWindow {1} {2} 1 2 rad_197_1
private abbrev single_B_AD := minWindow {1} {0, 3} 1 3 rad_153_1
private abbrev single_B_E := minWindow {1} {4} 1 4 rad_512_1
private abbrev single_C_AD := minWindow {2} {0, 3} 2 3 rad_290_1
private abbrev single_C_E := minWindow {2} {4} 2 4 rad_293_1
private abbrev single_AD_E := minWindow {0, 3} {4} 3 4 rad_185_1
private abbrev single_C_ABD := minWindow {2} {0, 1, 3} 2 1 rad_197_1
private abbrev single_ABD_E := minWindow {0, 1, 3} {4} 3 4 rad_185_1

private abbrev complete_B_C := maxWindow {1} {2} 1 2 rad_197_1
private abbrev complete_B_AD := maxWindow {1} {0, 3} 1 0 rad_260_1
private abbrev complete_B_E := maxWindow {1} {4} 1 4 rad_512_1
private abbrev complete_C_AD := maxWindow {2} {0, 3} 2 0 rad_709_1
private abbrev complete_C_E := maxWindow {2} {4} 2 4 rad_293_1
private abbrev complete_AD_E := maxWindow {0, 3} {4} 0 4 rad_580_1
private abbrev complete_BC_AD := maxWindow {1, 2} {0, 3} 2 0 rad_709_1
private abbrev complete_BC_E := maxWindow {1, 2} {4} 1 4 rad_512_1

private abbrev centroid_B_C := centroidWindow {1} {2} rad_197_1
private abbrev centroid_B_AD := centroidWindow {1} {0, 3} rad_701_4
private abbrev centroid_B_E := centroidWindow {1} {4} rad_512_1
private abbrev centroid_C_AD := centroidWindow {2} {0, 3} rad_1873_4
private abbrev centroid_C_E := centroidWindow {2} {4} rad_293_1
private abbrev centroid_AD_E := centroidWindow {0, 3} {4} rad_1405_4
private abbrev centroid_C_ABD := centroidWindow {2} {0, 1, 3} rad_3050_9
private abbrev centroid_ABD_E := centroidWindow {0, 1, 3} {4} rad_3293_9

-- Every average or energy score is a linear combination of point distances.
-- The same ten square-root bounds suffice for all sixteen intervals.
private lemma meanWindow (m : Fin 5) (A B : Cluster 5) (lo hi : ℝ)
    (bounds : ScoreWindow m A B lo hi := by
      constructor <;>
        norm_num [cert_average, cert_energy, meanDist, sites, gridPoint, euclid, Finset.sum_insert,
          Finset.card_insert_of_notMem, Fin.isValue, Fin.coe_ofNat_eq_mod] <;>
        linarith only [rad_125_1, rad_153_1, rad_185_1, rad_197_1, rad_260_1,
          rad_290_1, rad_293_1, rad_512_1, rad_580_1, rad_709_1]) :
    ScoreWindow m A B lo hi := bounds

private abbrev average_B_C := meanWindow 2 {1} {2} (35089 / 2500) (140357 / 10000)
private abbrev average_B_AD := meanWindow 2 {1} {0, 3} (142469 / 10000) (14247 / 1000)
private abbrev average_B_E := meanWindow 2 {1} {4} (113137 / 5000) (9051 / 400)
private abbrev average_C_AD := meanWindow 2 {2} {0, 3} (436563 / 20000) (87313 / 4000)
private abbrev average_C_E := meanWindow 2 {2} {4} (42793 / 2500) (171173 / 10000)
private abbrev average_AD_E := meanWindow 2 {0, 3} {4} (75369 / 4000) (376847 / 20000)
private abbrev average_BC_AD := meanWindow 2 {1, 2} {0, 3} (721501 / 40000) (144301 / 8000)
private abbrev average_BC_E := meanWindow 2 {1, 2} {4} (198723 / 10000) (49681 / 2500)
private abbrev energy_B_C := meanWindow 4 {1} {2} (35089 / 1250) (140357 / 5000)
private abbrev energy_B_AD := meanWindow 4 {1} {0, 3} (57259 / 2500) (458077 / 20000)
private abbrev energy_B_E := meanWindow 4 {1} {4} (113137 / 2500) (9051 / 200)
private abbrev energy_C_AD := meanWindow 4 {2} {0, 3} (380661 / 10000) (761327 / 20000)
private abbrev energy_C_E := meanWindow 4 {2} {4} (42793 / 1250) (171173 / 5000)
private abbrev energy_AD_E := meanWindow 4 {0, 3} {4} (320943 / 10000) (641891 / 20000)
private abbrev energy_C_ABD := meanWindow 4 {2} {0, 1, 3} (444671 / 15000) (5929 / 200)
private abbrev energy_ABD_E := meanWindow 4 {0, 1, 3} {4} (156957 / 5000) (3767 / 120)

/-- The two competitive merges for each linkage, in method order. -/
private lemma certifiedWins :
    Wins (link 0 sites) {{1}, {2}, {0, 3}, {4}} {1} {0, 3} ∧
    Wins (link 0 sites) {{2}, {0, 1, 3}, {4}} {0, 1, 3} {4} ∧
    Wins (link 1 sites) {{1}, {2}, {0, 3}, {4}} {1} {2} ∧
    Wins (link 1 sites) {{1, 2}, {0, 3}, {4}} {1, 2} {4} ∧
    Wins (link 2 sites) {{1}, {2}, {0, 3}, {4}} {1} {2} ∧
    Wins (link 2 sites) {{1, 2}, {0, 3}, {4}} {1, 2} {0, 3} ∧
    Wins (link 3 sites) {{1}, {2}, {0, 3}, {4}} {1} {0, 3} ∧
    Wins (link 3 sites) {{2}, {0, 1, 3}, {4}} {2} {4} ∧
    Wins (link 4 sites) {{1}, {2}, {0, 3}, {4}} {1} {0, 3} ∧
    Wins (link 4 sites) {{2}, {0, 1, 3}, {4}} {2} {0, 1, 3} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Expand the competing pairs. Symmetry gives both orders of each score.
  all_goals
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro X hx Y hy hxy hpair
    simp only [Finset.mem_insert, Finset.mem_singleton, SamePair] at hx hy hpair
    have comm := @cert_link_comm
  · grind [(single_B_C), (single_B_AD), (single_B_E), (single_C_AD), (single_C_E), (single_AD_E)]
  · grind [(single_C_ABD), (single_C_E), (single_ABD_E)]
  · grind [(complete_B_C), (complete_B_AD), (complete_B_E), (complete_C_AD), (complete_C_E), (complete_AD_E)]
  · grind [(complete_BC_AD), (complete_BC_E), (complete_AD_E)]
  · grind [(average_B_C), (average_B_AD), (average_B_E), (average_C_AD), (average_C_E), (average_AD_E)]
  · grind [(average_BC_AD), (average_BC_E), (average_AD_E)]
  · grind [(centroid_B_C), (centroid_B_AD), (centroid_B_E), (centroid_C_AD), (centroid_C_E), (centroid_AD_E)]
  · grind [(centroid_C_ABD), (centroid_C_E), (centroid_ABD_E)]
  · grind [(energy_B_C), (energy_B_AD), (energy_B_E), (energy_C_AD), (energy_C_E), (energy_AD_E)]
  · grind [(energy_C_ABD), (energy_C_E), (energy_ABD_E)]

private lemma last_pair {n : ℕ} (score : Cluster n → Cluster n → ℝ)
    {A B : Cluster n} (h : A ≠ B) : Builds score {A,B} {A ∪ B} := by
  have hw : Wins score {A,B} A B := by
    refine ⟨by simp, by simp, h, ?_⟩
    intro C hC D hD hne hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl <;> simp_all [SamePair]
  have hs : Builds score (merge {A,B} A B) ∅ := by
    apply Builds.stop
    have hab : A ∉ ({B} : Family n) := by simpa using h
    simp [merge, Finset.erase_insert hab]
  simpa only [Finset.insert_empty] using Builds.step hw hs

/-- The two scored choices and the forced final merge give the tree. All
    equalities about explicit cluster memberships are decidable. -/
private lemma three_merges {n : ℕ} {score : Cluster n → Cluster n → ℝ}
    {start nodes T U : Family n} {A B C D E F : Cluster n}
    (second : Wins score T A B) (third : Wins score U C D)
    (initialState : start = T := by decide)
    (afterSecond : merge T A B = U := by decide)
    (afterThird : merge U C D = {E,F} := by decide)
    (distinct : E ≠ F := by decide)
    (output : nodes = {A ∪ B, C ∪ D, E ∪ F} := by decide) :
    Builds score start nodes := by
  rw [initialState, output]
  apply Builds.step second
  rw [afterSecond]
  apply Builds.step third
  rw [afterThird]
  exact last_pair score distinct

private def witnessTrees : Fin 5 → Family 5 :=
  ![{{0, 1, 3}, {0, 1, 3, 4}, {0, 1, 2, 3, 4}},
    {{1, 2}, {1, 2, 4}, {0, 1, 2, 3, 4}},
    {{1, 2}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}},
    {{0, 1, 3}, {2, 4}, {0, 1, 2, 3, 4}},
    {{0, 1, 3}, {0, 1, 2, 3}, {0, 1, 2, 3, 4}}]

private lemma witnessSeparates : Separates sites := by
  refine ⟨sites_injective, 0, 3, by decide, closest, witnessTrees, by decide, ?_⟩
  obtain ⟨single2, single3, complete2, complete3, average2, average3,
    centroid2, centroid3, energy2, energy3⟩ := certifiedWins
  intro j
  fin_cases j
  · exact three_merges (E := {2}) (F := {0, 1, 3, 4}) single2 single3
  · exact three_merges (E := {0, 3}) (F := {1, 2, 4}) complete2 complete3
  · exact three_merges (E := {0, 1, 2, 3}) (F := {4}) average2 average3
  · exact three_merges (E := {0, 1, 3}) (F := {2, 4}) centroid2 centroid3
  · exact three_merges (E := {0, 1, 2, 3}) (F := {4}) energy2 energy3

end OMA.S_mo_159968

open OMA.S_mo_159968

theorem OMA.solution : type_of% @OMA.S_mo_159968.main := by
  constructor
  · exact ⟨sites, witnessSeparates⟩
  · rintro n ⟨p, hp⟩
    exact Clustering.lower p hp
