import OMAReductions.R_Erdos611_erdos_611_parts_i_R2

-- Reduction Erdos611.erdos_611.parts.i.R2.H2.R1 of step Erdos611.erdos_611.parts.i.R2.H2
-- Credit: @Eloitor

/-!
# Large induced matchings forced by large clique transversals

We work in the original graph. On a clique of centers X, a layer chooses
one private non-neighbor f x of each x. The images form a clique, and in
the complement the edges between X and its images form an induced matching.
Different layers have disjoint images, with no restriction on edges between
layers. This file proves the first hypothesis below for every fixed number
of layers. The second isolates the remaining family of maximal cliques.

The idea of testing a clique block against the neighborhoods of a sample
comes from Cinna Davis, Induced bicliques, at
https://itsdavis.com/solved-conjectures/results/erdos-611-clique-transversals/induced-bicliques/
Here we use the binomial generating function to allow codes of linear size,
extract private points, and repeat on the new centers.
-/

namespace OMA.R_Erdos611_erdos_611_parts_i_R2_H2_R1

open Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

/- A family of large sets can be hit by a short greedy sample as soon as its
cardinality times the geometric decay factor drops below one. -/
lemma greedy_sample {a : ℝ} (_ha : 0 < a) (ha' : a < 1)
    (hn : 0 < Fintype.card V) (m : ℕ) (F : Finset (Finset V))
    (hF : ∀ B ∈ F, a * Fintype.card V ≤ (B.card : ℝ))
    (hsize : (1 - a) ^ m * F.card < (1 : ℝ)) :
    ∃ S : Finset V, S.card ≤ m ∧ ∀ B ∈ F, ∃ x ∈ S, x ∈ B := by
  induction m generalizing F with
  | zero =>
    simp only [pow_zero, one_mul] at hsize
    have hz : F.card < 1 := by exact_mod_cast hsize
    have he : F = ∅ := card_eq_zero.mp (by omega)
    subst F
    exact ⟨∅, le_rfl, by simp⟩
  | succ m ih =>
    let R (x : V) := F.filter fun B => x ∉ B
    have hsum : ∑ x : V, ((R x).card : ℝ) ≤
        ∑ _x : V, (1 - a) * (F.card : ℝ) := by
      calc
        _ = ∑ x : V, ∑ B ∈ F, if x ∉ B then (1 : ℝ) else 0 := by
          simp only [R, ← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
        _ = ∑ B ∈ F, ∑ x : V, if x ∉ B then (1 : ℝ) else 0 := sum_comm
        _ ≤ ∑ _B ∈ F, (1 - a) * (Fintype.card V : ℝ) := by
          refine sum_le_sum fun B hB => ?_
          have h : univ.filter (fun x => x ∉ B) = univ \ B := by ext; simp
          rw [← sum_filter, h, sum_const, nsmul_eq_mul, mul_one, card_sdiff_of_subset
            (subset_univ B), card_univ, Nat.cast_sub (card_le_univ B)]
          linarith [hF B hB]
        _ = _ := by simp only [sum_const, nsmul_eq_mul, card_univ]; ring
    obtain ⟨x, _, hx⟩ := Finset.exists_le_of_sum_le
      (show (univ : Finset V).Nonempty from card_pos.mp (by simpa using hn)) hsum
    have hsmall : (1 - a) ^ m * (R x).card < (1 : ℝ) := by
      rw [pow_succ, mul_assoc] at hsize
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hx
        (pow_nonneg (sub_nonneg.mpr ha'.le) m)) hsize
    obtain ⟨S, hS, hit⟩ := ih (R x) (fun B hB => hF B (mem_filter.mp hB).1) hsmall
    refine ⟨insert x S, (card_insert_le _ _).trans (Nat.succ_le_succ hS), ?_⟩
    intro B hB
    by_cases h : x ∈ B
    · exact ⟨x, mem_insert_self _ _, h⟩
    obtain ⟨y, hy, hyB⟩ := hit B (mem_filter.mpr ⟨hB, h⟩)
    exact ⟨y, mem_insert_of_mem hy, hyB⟩

/-- Choose a weight r so that even after summing over short codes,
the greedy sample of size at least b n succeeds. -/
lemma choose_weight {a b : ℝ} (ha : 0 < a) (ha' : a < 1) (hb : 0 < b) :
    ∃ r δ : ℝ, 0 < r ∧ r ≤ 1 ∧ 0 < δ ∧ (1 - a) ^ b * (1 + r) < r ^ δ := by
  let q := (1 - a) ^ b
  have hq : q < 1 := Real.rpow_lt_one (by linarith) (by linarith) hb
  have hp : 0 < q := Real.rpow_pos_of_pos (by linarith) _
  let r := (1 - q) / 2
  have hr : 0 < r := by unfold r; linarith
  have hr' : r ≤ 1 := by unfold r; linarith
  have h : q * (1 + r) < 1 := by unfold r; nlinarith
  have hc : Continuous (fun t : ℝ => r ^ t) := Real.continuous_const_rpow hr.ne'
  have he : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), q * (1 + r) < r ^ t :=
    (hc.continuousWithinAt (x := 0)).eventually
      (lt_mem_nhds (show q * (1 + r) < r ^ (0 : ℝ) by simpa using h))
  have hpos : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
  obtain ⟨δ, hδ, heδ⟩ := (hpos.and he).exists
  exact ⟨r, δ, hr, hr', hδ, heδ⟩

lemma sample_codes {a b r δ : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hr : 0 < r) (hr' : r ≤ 1) (hw : (1 - a) ^ b * (1 + r) < r ^ δ)
    (hn : 0 < Fintype.card V) (m : ℕ) (hm : b * Fintype.card V ≤ (m : ℝ))
    (B : Finset V → Finset V) :
    ∃ S : Finset V, S.card ≤ m ∧ ∀ W : Finset V, (W.card : ℝ) ≤ δ * Fintype.card V →
      a * Fintype.card V ≤ ((B W).card : ℝ) → ∃ x ∈ S, x ∈ B W := by
  let n := Fintype.card V
  let C := (univ : Finset V).powerset.filter fun W =>
    (W.card : ℝ) ≤ δ * n ∧ a * n ≤ ((B W).card : ℝ)
  let F := C.image B
  have hC : (F.card : ℝ) * r ^ (δ * n) ≤ (1 + r) ^ n := by
    calc
      _ ≤ (C.card : ℝ) * r ^ (δ * n) := by
        have hf : F.card ≤ C.card := Finset.card_image_le (s := C) (f := B)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hf) (by positivity)
      _ = ∑ _W ∈ C, r ^ (δ * n) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ W ∈ C, r ^ W.card := by
        refine sum_le_sum fun W hW => ?_
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr' (mem_filter.mp hW).2.1
      _ ≤ ∑ W ∈ (univ : Finset V).powerset, r ^ W.card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
      _ = _ := by
        simpa [n, add_comm] using sum_pow_mul_eq_add_pow r 1 (univ : Finset V)
  have hq : 0 < 1 - a := by linarith
  have hsize : (1 - a) ^ m * F.card < (1 : ℝ) := by
    apply lt_of_mul_lt_mul_right _ (Real.rpow_pos_of_pos hr (δ * n)).le
    rw [one_mul, mul_assoc]
    calc
      _ ≤ (1 - a) ^ (b * n) * (1 + r) ^ n := by
        have hl : (1 - a) ^ m ≤ (1 - a) ^ (b * n) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hq (by linarith) hm
        exact mul_le_mul hl hC (by positivity) (by positivity)
      _ < _ := by
        rw [Real.rpow_mul hq.le, Real.rpow_natCast, Real.rpow_mul hr.le,
          Real.rpow_natCast, ← mul_pow]
        exact pow_lt_pow_left₀ hw (by positivity) hn.ne'
  have hF : ∀ D ∈ F, a * Fintype.card V ≤ (D.card : ℝ) := by
    intro D hD
    obtain ⟨W, hW, rfl⟩ := mem_image.mp hD
    exact (mem_filter.mp hW).2.2
  obtain ⟨S, hS, hit⟩ := greedy_sample ha ha' hn m F hF hsize
  exact ⟨S, hS, fun W hW hB => hit _ (mem_image_of_mem B
    (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), hW, hB⟩ : W ∈ C))⟩

/-- In a minimal family blocking S every blocker has a private point of S.
Retain these points and record the inverse matching. -/
lemma matching_of_cover (G : SimpleGraph V) (S D : Finset V)
    (h : ∀ x ∈ S, ∃ w ∈ D, ¬ G.Adj x w) :
    ∃ W ⊆ D, (∀ x ∈ S, ∃ w ∈ W, ¬ G.Adj x w) ∧
      ∃ X ⊆ S, W.card ≤ X.card ∧ ∃ g : V → V,
        ∀ x ∈ X, g x ∈ W ∧ ∀ y ∈ X, (¬ G.Adj y (g x) ↔ y = x) := by
  let C := D.powerset.filter fun W => ∀ x ∈ S, ∃ w ∈ W, ¬ G.Adj x w
  have hc : D ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (Subset.rfl), h⟩
  obtain ⟨W, hW, hmin⟩ := Finset.exists_minimal (show C.Nonempty from ⟨D, hc⟩)
  obtain ⟨hWD, hcov⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hWD
  refine ⟨W, hsub, hcov, ?_⟩
  have priv : ∀ w ∈ W, ∃ x ∈ S, ∀ u ∈ W, (¬ G.Adj x u ↔ u = w) := by
    intro w hw
    have he : ¬ ∀ x ∈ S, ∃ u ∈ W.erase w, ¬ G.Adj x u := by
      intro hall
      have hh : W.erase w ∈ C := mem_filter.mpr
        ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub), hall⟩
      exact notMem_erase w W (hmin hh (erase_subset _ _) hw)
    push Not at he
    obtain ⟨x, hx, hx'⟩ := he
    obtain ⟨z, hz, hzx⟩ := hcov x hx
    have huniq : ∀ u ∈ W, ¬ G.Adj x u → u = w :=
      fun u hu hn => Classical.byContradiction fun hne => hn (hx' u (mem_erase.mpr ⟨hne, hu⟩))
    have hzw := huniq z hz hzx
    subst z
    exact ⟨x, hx, fun u hu => ⟨huniq u hu, by rintro rfl; exact hzx⟩⟩
  let f (w : V) := if hw : w ∈ W then (priv w hw).choose else w
  have hf : ∀ w ∈ W, f w ∈ S ∧ ∀ u ∈ W, (¬ G.Adj (f w) u ↔ u = w) := by
    intro w hw
    simp only [f, dif_pos hw]
    exact (priv w hw).choose_spec
  have hinj : Set.InjOn f (W : Set V) := by
    intro u hu v hv he
    have hnu := ((hf u hu).2 u hu).mpr rfl
    rw [he] at hnu
    exact ((hf v hv).2 u hu).mp hnu
  refine ⟨W.image f, image_subset_iff.mpr (fun w hw => (hf w hw).1),
    (card_image_of_injOn hinj).ge, ?_⟩
  let g (x : V) := if hx : x ∈ W.image f then (mem_image.mp hx).choose else x
  have hg : ∀ x ∈ W.image f, g x ∈ W ∧ f (g x) = x := by
    intro x hx
    simp only [g, dif_pos hx]
    exact (mem_image.mp hx).choose_spec
  refine ⟨g, fun x hx => ⟨(hg x hx).1, ?_⟩⟩
  intro y hy
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hy
  rw [(hf v hv).2 _ (hg x hx).1]
  exact ⟨fun h' => (congrArg f h'.symm).trans (hg x hx).2,
    fun h' => hinj (hg x hx).1 hv ((hg x hx).2.trans h'.symm)⟩

/-- Extend a stack of matchings on a subclique, or find a cheap test that
prevents an avoiding maximal clique from meeting the current centers densely. -/
lemma extend_or_test {a b d ε : ℝ} (ha : 0 < a) (ha' : a < 1)
    (hb : 0 < b) (_hε : 0 < ε) (k : ℕ)
    (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1)
    (hw : (1 - a) ^ b * (1 + r) < r ^ d)
    (G : SimpleGraph V) (Y : Finset V) (hY : G.IsClique (Y : Set V))
    (hn : 0 < Fintype.card V) (hbig : 1 ≤ b * Fintype.card V)
    (hcost : 2 * b * Fintype.card V * (k + 1 : ℝ) ≤ ε * Y.card)
    (L : List (V → V)) (hlen : L.length = k)
    (hL : ∀ x ∈ Y, (L.map fun f => f x).Nodup ∧ ∀ f ∈ L,
      f x ∉ Y ∧ ∀ y ∈ Y, (¬ G.Adj y (f x) ↔ y = x) ∧ (y ≠ x → G.Adj (f y) (f x))) :
    (∃ T : Finset V, (T.card : ℝ) ≤ ε * Y.card ∧
      ∀ I : Finset V, G.IsBigMaximalClique I → Disjoint T I →
        ((I ∩ Y).card : ℝ) < a * Fintype.card V) ∨
    (∃ X ⊆ Y, d * Fintype.card V ≤ (X.card : ℝ) ∧
      ∃ M : List (V → V), M.length = k + 1 ∧ ∀ x ∈ X,
        (M.map fun f => f x).Nodup ∧ ∀ f ∈ M, f x ∉ X ∧ ∀ y ∈ X,
          (¬ G.Adj y (f x) ↔ y = x) ∧ (y ≠ x → G.Adj (f y) (f x))) := by
  let B (W : Finset V) := Y.filter fun y => ∀ w ∈ W, G.Adj y w
  let m := ⌈b * Fintype.card V⌉₊
  obtain ⟨S, hS, hit⟩ := sample_codes ha ha' hr hr' hw hn m (Nat.le_ceil _) B
  let old (x : V) := (L.map fun f => f x).toFinset
  let T := S ∪ S.biUnion old
  have hT : (T.card : ℝ) ≤ ε * Y.card := by
    have hc : T.card ≤ m * (k + 1) := by
      have hh := card_biUnion_le_card_mul S old k (fun x _ =>
        (List.toFinset_card_le _).trans (by rw [List.length_map, hlen]))
      refine (card_union_le _ _).trans ?_
      rw [mul_add, mul_one, add_comm (m * k)]
      exact Nat.add_le_add hS (hh.trans (Nat.mul_le_mul_right k hS))
    have hm : (m : ℝ) ≤ 2 * b * Fintype.card V := by
      have ht : (m : ℝ) < b * Fintype.card V + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith
    calc
      _ ≤ (m : ℝ) * (k + 1 : ℝ) := by exact_mod_cast hc
      _ ≤ _ := (mul_le_mul_of_nonneg_right hm (by positivity)).trans hcost
  by_cases ht : ∀ I : Finset V, G.IsBigMaximalClique I → Disjoint T I →
      ((I ∩ Y).card : ℝ) < a * Fintype.card V
  · exact Or.inl ⟨T, hT, ht⟩
  right
  push Not at ht
  obtain ⟨I, hI, hdis, hlarge⟩ := ht
  have hcov : ∀ x ∈ S ∩ Y, ∃ w ∈ I \ Y, ¬ G.Adj x w := by
    intro x hx
    obtain ⟨hxs, hxy⟩ := mem_inter.mp hx
    have hxI : x ∉ I := disjoint_left.mp hdis (mem_union_left _ hxs)
    obtain ⟨w, hw, hnw⟩ :=
      OMA.R_Erdos611_erdos_611_parts_i_R2.maximal_adj_all hI.1 hxI
    exact ⟨w, mem_sdiff.mpr ⟨hw, fun hy =>
      hnw (hY hxy hy (fun he => hxI (he.symm ▸ hw)))⟩, hnw⟩
  obtain ⟨W, hW, hblock, X, hX, hcard, g, hg⟩ :=
    matching_of_cover G (S ∩ Y) (I \ Y) hcov
  have hsub : I ∩ Y ⊆ B W := by
    intro x hx
    obtain ⟨hxi, hxy⟩ := mem_inter.mp hx
    refine mem_filter.mpr ⟨hxy, fun w hw => ?_⟩
    obtain ⟨hwi, hwy⟩ := mem_sdiff.mp (hW hw)
    exact hI.1.1 hxi hwi (fun he => hwy (he ▸ hxy))
  have hlong : d * Fintype.card V ≤ (W.card : ℝ) := by
    by_contra! hshort
    obtain ⟨x, hxs, hxb⟩ := hit W hshort.le
      (hlarge.trans (by exact_mod_cast card_le_card hsub))
    obtain ⟨hxy, hall⟩ := mem_filter.mp hxb
    obtain ⟨w, hw, hno⟩ := hblock x (mem_inter.mpr ⟨hxs, hxy⟩)
    exact hno (hall w hw)
  have hXY : X ⊆ Y := hX.trans inter_subset_right
  refine ⟨X, hXY, hlong.trans (by exact_mod_cast hcard), g :: L, by simp [hlen], ?_⟩
  intro x hx
  obtain ⟨hgi, hgy⟩ := mem_sdiff.mp (hW (hg x hx).1)
  have hnew : g x ∉ L.map (fun f => f x) := by
    intro hm
    exact disjoint_left.mp hdis (mem_union_right _ (mem_biUnion.mpr
      ⟨x, (mem_inter.mp (hX hx)).1, List.mem_toFinset.mpr hm⟩)) hgi
  refine ⟨List.nodup_cons.mpr ⟨hnew, (hL x (hXY hx)).1⟩, ?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · refine ⟨fun h => hgy (hXY h), fun y hy => ⟨(hg x hx).2 y hy, ?_⟩⟩
    intro hne
    refine hI.1.1 (mem_sdiff.mp (hW (hg y hy).1)).1 hgi ?_
    intro he
    have hno := ((hg y hy).2 y hy).mpr rfl
    rw [he] at hno
    exact hne (((hg x hx).2 y hy).mp hno)
  · obtain ⟨hfY, hf'⟩ := (hL x (hXY hx)).2 f hf
    exact ⟨fun h => hfY (hXY h), fun y hy => hf' y (hXY hy)⟩

/-- The density of the centers can shrink at each step. For each fixed
number of layers it remains bounded below independently of the order. -/
lemma stack_or_test (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) (k : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U],
    N ≤ Fintype.card U → ∀ (G : SimpleGraph U) (A : Finset U),
    G.IsClique (A : Set U) → c * Fintype.card U ≤ (A.card : ℝ) →
    (∃ Y ⊆ A, Y.Nonempty ∧ ∃ T : Finset U, (T.card : ℝ) ≤ ε * Y.card ∧
      ∀ I : Finset U, G.IsBigMaximalClique I → Disjoint T I →
        ((I ∩ Y).card : ℝ) ≤ c / 2 * Y.card) ∨
    (∃ X ⊆ A, d * Fintype.card U ≤ (X.card : ℝ) ∧
      ∃ L : List (U → U), L.length = k ∧ ∀ x ∈ X,
        (L.map fun f => f x).Nodup ∧ ∀ f ∈ L, f x ∉ X ∧ ∀ y ∈ X,
          (¬ G.Adj y (f x) ↔ y = x) ∧ (y ≠ x → G.Adj (f y) (f x))) := by
  induction k with
  | zero =>
    refine ⟨c, hc, 1, ?_⟩
    intro U _ _ _ G A _ hA
    exact Or.inr ⟨A, Subset.rfl, hA, [], rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, N, ih⟩ := ih
    let a := min (c / 2 * p) (1 / 2)
    let b := ε * p / (2 * (k + 1 : ℝ))
    have ha : 0 < a := by unfold a; positivity
    have ha' : a < 1 := (min_le_right _ _).trans_lt (by norm_num)
    have hb : 0 < b := by unfold b; positivity
    obtain ⟨r, d, hr, hr', hd, hw⟩ := choose_weight ha ha' hb
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / b)
    refine ⟨d, hd, max N (M + 1), ?_⟩
    intro U _ _ hn G A hA hsize
    have hn' := (le_max_right _ _).trans hn
    have hn0 : 0 < Fintype.card U := by omega
    rcases ih ((le_max_left _ _).trans hn) G A hA hsize with
      cheap | ⟨Y, hYA, hY, L, hlen, hL⟩
    · exact Or.inl cheap
    have hbig : 1 ≤ b * Fintype.card U := by
      rw [mul_comm, ← div_le_iff₀ hb]
      exact hM.le.trans (by exact_mod_cast (show M ≤ Fintype.card U by omega))
    have hcost : 2 * b * Fintype.card U * (k + 1 : ℝ) ≤ ε * Y.card := by
      calc
        _ = ε * (p * Fintype.card U) := by
          unfold b
          have hk : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left hY hε.le
    have hcl : G.IsClique (Y : Set U) := fun _ hx _ hy hne => hA (hYA hx) (hYA hy) hne
    rcases extend_or_test ha ha' hb hε k r hr hr' hw G Y hcl hn0 hbig hcost L hlen hL with
      ⟨T, hT, hit⟩ | ⟨X, hXY, hX, hmatch⟩
    · have hpos : (0 : ℝ) < Y.card := lt_of_lt_of_le (by positivity) hY
      refine Or.inl ⟨Y, hYA, card_pos.mp (by exact_mod_cast hpos), T, hT, ?_⟩
      intro I hI hdI
      calc
        _ ≤ a * Fintype.card U := (hit I hI hdI).le
        _ ≤ c / 2 * p * Fintype.card U :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hY (by positivity)
    · exact Or.inr ⟨X, hXY.trans hYA, hX, hmatch⟩

/-- Remove disjoint blocks with cheap tests until none is left. The cost
is proportional to the removed volume, as is the loss from each clique. -/
lemma prune (G : SimpleGraph V) (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∃ U T : Finset V, (T.card : ℝ) ≤ ε * Fintype.card V ∧
      (∀ I : Finset V, G.IsBigMaximalClique I → Disjoint T I →
        ((I \ U).card : ℝ) ≤ a * Fintype.card V) ∧
      ∀ Y ⊆ U, Y.Nonempty → ∀ D : Finset V, (D.card : ℝ) ≤ ε * Y.card →
        (∀ I : Finset V, G.IsBigMaximalClique I → Disjoint D I →
          ((I ∩ Y).card : ℝ) ≤ a * Y.card) → False := by
  let n : ℝ := Fintype.card V
  let P (U T : Finset V) := (T.card : ℝ) ≤ ε * (n - U.card) ∧
    ∀ I : Finset V, G.IsBigMaximalClique I → Disjoint T I →
      ((I \ U).card : ℝ) ≤ a * (n - U.card)
  let C := (univ : Finset (Finset V)).filter fun U => ∃ T, P U T
  have hc : (univ : Finset V) ∈ C := by
    refine mem_filter.mpr ⟨mem_univ _, ∅, ?_⟩
    simp [P, n]
  obtain ⟨U, hU, hmin⟩ := C.exists_min_image card ⟨_, hc⟩
  obtain ⟨T, hT, hit⟩ := (mem_filter.mp hU).2
  have hU0 : 0 ≤ (U.card : ℝ) := by positivity
  refine ⟨U, T, hT.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hU0) hε.le), ?_, ?_⟩
  · intro I hI hd
    exact (hit I hI hd).trans (mul_le_mul_of_nonneg_left (sub_le_self _ hU0) ha.le)
  · intro Y hY hne D hD htest
    have hcard := card_sdiff_add_card_eq_card hY
    have hc' : ((U \ Y).card : ℝ) + Y.card = U.card := by exact_mod_cast hcard
    have hnew : U \ Y ∈ C := by
      refine mem_filter.mpr ⟨mem_univ _, T ∪ D, ?_, ?_⟩
      · have ht : ((T ∪ D).card : ℝ) ≤ T.card + (D.card : ℝ) := by
          exact_mod_cast card_union_le T D
        linarith [congrArg (fun z : ℝ => ε * z) hc']
      intro I hI hd
      obtain ⟨ht, hd'⟩ := disjoint_union_left.mp hd
      have hinc : I \ (U \ Y) ⊆ (I \ U) ∪ (I ∩ Y) := by
        intro x hx
        obtain ⟨hi, hno⟩ := mem_sdiff.mp hx
        by_cases hu : x ∈ U
        · exact mem_union_right _ (mem_inter.mpr ⟨hi, by
            by_contra hy
            exact hno (mem_sdiff.mpr ⟨hu, hy⟩)⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨hi, hu⟩)
      have hi : ((I \ (U \ Y)).card : ℝ) ≤ ((I \ U).card : ℝ) + (I ∩ Y).card := by
        exact_mod_cast (card_le_card hinc).trans (card_union_le _ _)
      linarith [hit I hI ht, htest I hI hd', congrArg (fun z : ℝ => a * z) hc']
    have hle := hmin _ hnew
    have hpos := card_pos.mpr hne
    omega

/-- The structural part, proved below. After hitting an exceptional family
at arbitrarily small linear cost, every b n subset of every surviving
maximal clique supports k layers on a linear number of common centers.
No lower bound on maximal clique sizes is needed for this part. -/
def H1 : Prop :=
  ∀ b ε : ℝ, 0 < b → 0 < ε → ∀ k : ℕ, ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ,
  ∀ {U : Type} [Fintype U] [DecidableEq U], N ≤ Fintype.card U →
  ∀ G : SimpleGraph U, ∃ T : Finset U, (T.card : ℝ) ≤ ε * Fintype.card U ∧
  ∀ I : Finset U, G.IsBigMaximalClique I → Disjoint T I →
  ∀ A ⊆ I, b * Fintype.card U ≤ (A.card : ℝ) →
    ∃ X ⊆ A, d * Fintype.card U ≤ (X.card : ℝ) ∧
      ∃ L : List (U → U), L.length = k ∧ ∀ x ∈ X,
        (L.map fun f => f x).Nodup ∧ ∀ f ∈ L, f x ∉ X ∧ ∀ y ∈ X,
          (¬ G.Adj y (f x) ↔ y = x) ∧ (y ≠ x → G.Adj (f y) (f x))

/-- The remaining problem. It suffices to hit just the cliques supporting
the indicated matchings on every large subset. One may choose the number
of layers and how small a subset to test before the density d is given. -/
def H2 : Prop :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∃ b : ℝ, 0 < b ∧ ∃ k : ℕ, ∀ d : ℝ, 0 < d →
  ∃ N : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U], N ≤ Fintype.card U →
  ∀ G : SimpleGraph U, Erdos611.AllMaximalCliquesAtLeast G (c * Fintype.card U) →
  ∃ D : Finset U, (D.card : ℝ) ≤ ε * Fintype.card U ∧
  ∀ I : Finset U, G.IsBigMaximalClique I →
  (∀ A ⊆ I, b * Fintype.card U ≤ (A.card : ℝ) →
    ∃ X ⊆ A, d * Fintype.card U ≤ (X.card : ℝ) ∧
      ∃ L : List (U → U), L.length = k ∧ ∀ x ∈ X,
        (L.map fun f => f x).Nodup ∧ ∀ f ∈ L, f x ∉ X ∧ ∀ y ∈ X,
          (¬ G.Adj y (f x) ↔ y = x) ∧ (y ≠ x → G.Adj (f y) (f x))) →
    ∃ v ∈ I, v ∈ D

theorem structural : H1 := by
  intro b ε hb hε k
  obtain ⟨d, hd, N, hs⟩ := stack_or_test (b / 2) ε (by positivity) hε k
  refine ⟨d, hd, N, ?_⟩
  intro U _ _ hn G
  obtain ⟨R, T, hT, hit, hard⟩ := prune G (b / 2 / 2) ε (by positivity) hε
  refine ⟨T, hT, ?_⟩
  intro I hI hdis A hAI hA
  have hsub : A \ R ⊆ I \ R := sdiff_subset_sdiff hAI (Subset.rfl)
  have hloss : ((A \ R).card : ℝ) ≤ b / 2 / 2 * Fintype.card U :=
    le_trans (by exact_mod_cast card_le_card hsub) (hit I hI hdis)
  have hsum : ((A \ R).card : ℝ) + (A ∩ R).card = A.card := by
    exact_mod_cast card_sdiff_add_card_inter A R
  have hlarge : b / 2 * Fintype.card U ≤ ((A ∩ R).card : ℝ) := by
    have hnon : 0 ≤ b * Fintype.card U := by positivity
    linarith
  have hcl : G.IsClique ((A ∩ R : Finset U) : Set U) := by
    intro x hx y hy hne
    exact hI.1.1 (hAI (mem_inter.mp hx).1) (hAI (mem_inter.mp hy).1) hne
  rcases hs hn G (A ∩ R) hcl hlarge with ⟨Y, hY, hne, D, hD, htest⟩ | ⟨X, hX, hm⟩
  · exact (hard Y (hY.trans inter_subset_right) hne D hD htest).elim
  · exact ⟨X, hX.trans inter_subset_left, hm⟩

/-- In particular, if the induced matching number of the complement is
sublinear, the transversal number for large maximal cliques is sublinear.
An induced matching is specified by one end X of its edges and the map f
to the other ends. This also applies when some maximal cliques are small. -/
theorem hit_large_of_no_matching (c ε : ℝ) (hc : 0 < c) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ {U : Type} [Fintype U] [DecidableEq U],
    N ≤ Fintype.card U → ∀ G : SimpleGraph U,
    (∀ (X : Finset U) (f : U → U), G.IsClique (X : Set U) →
      (∀ x ∈ X, f x ∉ X ∧ ∀ y ∈ X,
        (¬ G.Adj y (f x) ↔ y = x) ∧ (y ≠ x → G.Adj (f y) (f x))) →
      (X.card : ℝ) < d * Fintype.card U) →
    ∃ T : Finset U, (T.card : ℝ) ≤ ε * Fintype.card U ∧
      ∀ I : Finset U, G.IsBigMaximalClique I → c * Fintype.card U ≤ (I.card : ℝ) →
        ∃ v ∈ I, v ∈ T := by
  obtain ⟨d, hd, N, hs⟩ := structural c ε hc hε 1
  refine ⟨d, hd, N, ?_⟩
  intro U _ _ hn G hsmall
  obtain ⟨T, hT, hit⟩ := hs hn G
  refine ⟨T, hT, ?_⟩
  intro I hI hsize
  by_cases h : Disjoint T I
  · obtain ⟨X, hX, hlarge, L, hlen, hL⟩ := hit I hI h I Subset.rfl hsize
    have hcX : G.IsClique (X : Set U) := fun _ hx _ hy hne =>
      hI.1.1 (hX hx) (hX hy) hne
    cases L with
    | nil => simp at hlen
    | cons f L =>
      exact (not_lt.mpr hlarge (hsmall X f hcX fun x hx =>
        (hL x hx).2 f (by simp))).elim
  obtain ⟨v, hvT, hv⟩ := Finset.not_disjoint_iff.mp h
  exact ⟨v, hv, hvT⟩

theorem main : H1 → H2 → OMA.R_Erdos611_erdos_611_parts_i_R2.H2 := by
  intro h₁ h₂ c ε hc hε
  obtain ⟨b, hb, k, hk⟩ := h₂ c (ε / 2) hc (by positivity)
  obtain ⟨d, hd, N, hN⟩ := h₁ b (ε / 2) hb (by positivity) k
  obtain ⟨M, hM⟩ := hk d hd
  refine ⟨max N M, ?_⟩
  intro U _ _ hn G hG _
  obtain ⟨T, hT, hs⟩ := hN ((le_max_left _ _).trans hn) G
  obtain ⟨D, hD, hh⟩ := hM ((le_max_right _ _).trans hn) G hG
  have ht : G.IsCliqueTransversal (T ∪ D) := by
    intro I hI
    by_cases h : Disjoint T I
    · obtain ⟨v, hv, hvD⟩ := hh I hI (hs I hI h)
      exact ⟨v, hv, mem_union_right _ hvD⟩
    obtain ⟨v, hvT, hv⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨v, hv, mem_union_left _ hvT⟩
  have hle : G.cliqueTransversalNumber ≤ (T ∪ D).card := Nat.sInf_le ⟨T ∪ D, ht, rfl⟩
  calc
    _ ≤ (T.card : ℝ) + D.card := by exact_mod_cast hle.trans (card_union_le _ _)
    _ ≤ _ := by linarith

end OMA.R_Erdos611_erdos_611_parts_i_R2_H2_R1
