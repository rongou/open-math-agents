import OMAReductions.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1_H2_R1

-- Step Erdos101.erdos_101.R4.H2.R3.H2.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R4.H2.R3.H2.R2.H2.R1.H2.R1
-- H1 := point-line duality: the points of V give at most |V| graphs v = x u + y, at most 4 of each
-- slope and at most 4 through each point, and each ordered quadruple of Q gives a distinct dual
-- point lying on two graphs of slope < t and two of slope > t.
-- Proof: dual of x is (x 0, x 1). The four points of a quadruple lie on one line y = m x + k (b is
-- between a and c, c between b and d), so its dual point (-m, k) lies on their four graphs; the
-- slopes are the x-coordinates a 0 < b 0 < t < c 0 < d 0. Points of V with one x-coordinate, or on
-- one line, number at most 4 (no 5 collinear). Two quadruples with the same dual point lie on the
-- same line, which has at most 4 points of V, so they consist of the same 4 points, ordered by x.

open EuclideanGeometry
open scoped Classical

namespace OMA.E101EF8

lemma cap {V : Finset ℝ²} (hV : NonCollinearFor 5 (V : Set ℝ²)) (P : ℝ² → Prop) (p0 v : ℝ²)
    (hP : ∀ x, P x → ∃ r : ℝ, x = r • v +ᵥ p0) : (V.filter P).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply hV (S : Set ℝ²) (Finset.coe_subset.mpr (hS.trans (Finset.filter_subset _ _)))
    S.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  exact ⟨p0, v, fun x hx => hP x (Finset.mem_filter.1 (hS hx)).2⟩

lemma cap_line {V : Finset ℝ²} (hV : NonCollinearFor 5 (V : Set ℝ²)) (m k : ℝ) :
    (V.filter (fun x => x 1 = m * x 0 + k)).card ≤ 4 := by
  refine cap hV _ (EuclideanSpace.single 1 k)
    (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 m) ?_
  intro x hx
  refine ⟨x 0, ?_⟩
  ext i
  fin_cases i <;> simp [EuclideanSpace.single_apply] <;> linarith

lemma pts_eq {m k : ℝ} {x y : ℝ²} (hx : x 1 = m * x 0 + k) (hy : y 1 = m * y 0 + k)
    (h0 : x 0 = y 0) : x = y := by
  ext i
  fin_cases i
  · simpa using h0
  · simp only [Fin.mk_one, Fin.isValue]
    rw [hx, hy, h0]

lemma four_eq {V : Finset ℝ²} (hV : NonCollinearFor 5 (V : Set ℝ²)) (m k : ℝ)
    (a b c d : ℝ²) (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V) (hd : d ∈ V)
    (la : a 1 = m * a 0 + k) (lb : b 1 = m * b 0 + k) (lc : c 1 = m * c 0 + k)
    (ld : d 1 = m * d 0 + k) (h1 : a 0 < b 0) (h2 : b 0 < c 0) (h3 : c 0 < d 0) :
    ∀ x ∈ V, x 1 = m * x 0 + k → x 0 = a 0 ∨ x 0 = b 0 ∨ x 0 = c 0 ∨ x 0 = d 0 := by
  intro x hx lx
  have hab : a ≠ b := fun h => by rw [h] at h1; linarith
  have hac : a ≠ c := fun h => by rw [h] at h1; linarith
  have had : a ≠ d := fun h => by rw [h] at h1; linarith
  have hbc : b ≠ c := fun h => by rw [h] at h2; linarith
  have hbd : b ≠ d := fun h => by rw [h] at h2; linarith
  have hcd : c ≠ d := fun h => by rw [h] at h3; linarith
  have h4 : ({a, b, c, d} : Finset ℝ²).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hsub : ({a, b, c, d} : Finset ℝ²) ⊆ V.filter (fun x => x 1 = m * x 0 + k) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.2 ⟨ha, la⟩
    · exact Finset.mem_filter.2 ⟨hb, lb⟩
    · exact Finset.mem_filter.2 ⟨hc, lc⟩
    · exact Finset.mem_filter.2 ⟨hd, ld⟩
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h4]; exact cap_line hV m k)
  have hxm : x ∈ ({a, b, c, d} : Finset ℝ²) := by
    rw [heq]; exact Finset.mem_filter.2 ⟨hx, lx⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hxm
  rcases hxm with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- The four points of a quadruple lie on the line through the first and third. -/
lemma quad_line (a b c d : ℝ²) (h1 : a 0 < b 0) (h2 : b 0 < c 0)
    (hb : ∃ α : ℝ, 0 < α ∧ α < 1 ∧ b = AffineMap.lineMap a c α)
    (hc : ∃ β : ℝ, 0 < β ∧ β < 1 ∧ c = AffineMap.lineMap b d β) :
    let m := (c 1 - a 1) / (c 0 - a 0)
    let k := a 1 - m * a 0
    a 1 = m * a 0 + k ∧ b 1 = m * b 0 + k ∧ c 1 = m * c 0 + k ∧ d 1 = m * d 0 + k := by
  intro m k
  obtain ⟨α, -, -, hbα⟩ := hb
  obtain ⟨β, hβ, -, hcβ⟩ := hc
  have hca : c 0 - a 0 ≠ 0 := by intro h; linarith
  have hb0 : b 0 = α * (c 0 - a 0) + a 0 := by
    rw [hbα]; simp [AffineMap.lineMap_apply]
  have hb1 : b 1 = α * (c 1 - a 1) + a 1 := by
    rw [hbα]; simp [AffineMap.lineMap_apply]
  have hc0 : c 0 = β * (d 0 - b 0) + b 0 := by
    conv_lhs => rw [hcβ]
    simp [AffineMap.lineMap_apply]
  have hc1 : c 1 = β * (d 1 - b 1) + b 1 := by
    conv_lhs => rw [hcβ]
    simp [AffineMap.lineMap_apply]
  have hm : c 1 - a 1 = m * (c 0 - a 0) := (div_mul_cancel₀ _ hca).symm
  have la : a 1 = m * a 0 + k := by simp only [k]; ring
  have lc : c 1 = m * c 0 + k := by simp only [k]; linear_combination hm
  have lb : b 1 = m * b 0 + k := by
    simp only [k]
    rw [hb1, hb0]
    linear_combination α * hm
  have key : β * (d 1 - (m * d 0 + k)) = 0 := by
    linear_combination -hc1 + m * hc0 + lc - (1 - β) * lb
  have ld : d 1 = m * d 0 + k := by
    rcases mul_eq_zero.1 key with h | h
    · linarith
    · linarith
  exact ⟨la, lb, lc, ld⟩

lemma order4 {a b c d a' b' c' d' : ℝ} (h1 : a < b) (h2 : b < c) (h3 : c < d)
    (h1' : a' < b') (h2' : b' < c') (h3' : c' < d')
    (A1 : a' = a ∨ a' = b ∨ a' = c ∨ a' = d) (B1 : b' = a ∨ b' = b ∨ b' = c ∨ b' = d)
    (C1 : c' = a ∨ c' = b ∨ c' = c ∨ c' = d) (D1 : d' = a ∨ d' = b ∨ d' = c ∨ d' = d)
    (A2 : a = a' ∨ a = b' ∨ a = c' ∨ a = d') (B2 : b = a' ∨ b = b' ∨ b = c' ∨ b = d')
    (C2 : c = a' ∨ c = b' ∨ c = c' ∨ c = d') (D2 : d = a' ∨ d = b' ∨ d = c' ∨ d = d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e1 : a = a' := by
    rcases A1 with h | h | h | h <;> rcases A2 with h' | h' | h' | h' <;> linarith
  have e2 : b = b' := by
    rcases B1 with h | h | h | h <;> rcases B2 with h' | h' | h' | h' <;> linarith
  have e3 : c = c' := by
    rcases C1 with h | h | h | h <;> rcases C2 with h' | h' | h' | h' <;> linarith
  have e4 : d = d' := by
    rcases D1 with h | h | h | h <;> rcases D2 with h' | h' | h' | h' <;> linarith
  exact ⟨e1, e2, e3, e4⟩

end OMA.E101EF8

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R3_H2_R2_H2_R1_H2_R1.H1 := by
  intro V Q t hV hQ
  let D : ℝ² → ℝ × ℝ := fun x => (x 0, x 1)
  let mq : ℝ² × ℝ² × ℝ² × ℝ² → ℝ := fun q => (q.2.2.1 1 - q.1 1) / (q.2.2.1 0 - q.1 0)
  let kq : ℝ² × ℝ² × ℝ² × ℝ² → ℝ := fun q => q.1 1 - mq q * q.1 0
  let g : ℝ² × ℝ² × ℝ² × ℝ² → ℝ × ℝ := fun q => (-(mq q), kq q)
  have hfacts : ∀ q ∈ Q, q.1 1 = mq q * q.1 0 + kq q ∧ q.2.1 1 = mq q * q.2.1 0 + kq q ∧
      q.2.2.1 1 = mq q * q.2.2.1 0 + kq q ∧ q.2.2.2 1 = mq q * q.2.2.2 0 + kq q := by
    rintro ⟨a, b, c, d⟩ hq
    obtain ⟨-, -, -, -, h1, h2, h3, h4, hb, hc⟩ := hQ _ hq
    exact OMA.E101EF8.quad_line a b c d h1 (by linarith) hb hc
  refine ⟨V.image D, Q.image g, Finset.card_image_le, ?_, ?_, ?_, ?_⟩
  · -- injectivity of the dual point on Q
    refine le_of_eq (Finset.card_image_of_injOn ?_).symm
    rintro ⟨a, b, c, d⟩ hq ⟨a', b', c', d'⟩ hq' heq
    have hq1 := Finset.mem_coe.1 hq
    have hq2 := Finset.mem_coe.1 hq'
    obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4, -, -⟩ := hQ _ hq1
    obtain ⟨ha', hb', hc', hd', h1', h2', h3', h4', -, -⟩ := hQ _ hq2
    obtain ⟨la, lb, lc, ld⟩ := hfacts _ hq1
    obtain ⟨la', lb', lc', ld'⟩ := hfacts _ hq2
    have hm : mq (a, b, c, d) = mq (a', b', c', d') := by
      have := congrArg Prod.fst heq
      simp only [g, neg_inj] at this
      exact this
    have hk : kq (a, b, c, d) = kq (a', b', c', d') := congrArg Prod.snd heq
    set m := mq (a, b, c, d)
    set k := kq (a, b, c, d)
    rw [← hm, ← hk] at la' lb' lc' ld'
    have la0 : a 1 = m * a 0 + k := la
    have lb0 : b 1 = m * b 0 + k := lb
    have lc0 : c 1 = m * c 0 + k := lc
    have ld0 : d 1 = m * d 0 + k := ld
    have la1 : a' 1 = m * a' 0 + k := la'
    have lb1 : b' 1 = m * b' 0 + k := lb'
    have lc1 : c' 1 = m * c' 0 + k := lc'
    have ld1 : d' 1 = m * d' 0 + k := ld'
    have h1a : a 0 < b 0 := h1
    have h2a : b 0 < c 0 := lt_trans h2 h3
    have h4a : c 0 < d 0 := h4
    have h1b : a' 0 < b' 0 := h1'
    have h2b : b' 0 < c' 0 := lt_trans h2' h3'
    have h4b : c' 0 < d' 0 := h4'
    have F := OMA.E101EF8.four_eq hV m k a b c d ha hb hc hd la0 lb0 lc0 ld0 h1a h2a h4a
    have F' := OMA.E101EF8.four_eq hV m k a' b' c' d' ha' hb' hc' hd' la1 lb1 lc1 ld1 h1b h2b h4b
    have A1 := F a' ha' la1
    have B1 := F b' hb' lb1
    have C1 := F c' hc' lc1
    have D1 := F d' hd' ld1
    have A2 := F' a ha la0
    have B2 := F' b hb lb0
    have C2 := F' c hc lc0
    have D2 := F' d hd ld0
    obtain ⟨e1, e2, e3, e4⟩ := OMA.E101EF8.order4 h1a h2a h4a h1b h2b h4b A1 B1 C1 D1 A2 B2 C2 D2
    rw [OMA.E101EF8.pts_eq la0 la1 e1, OMA.E101EF8.pts_eq lb0 lb1 e2,
      OMA.E101EF8.pts_eq lc0 lc1 e3, OMA.E101EF8.pts_eq ld0 ld1 e4]
  · -- at most 4 dual graphs of one slope
    intro m
    calc ((V.image D).filter (fun l => l.1 = m)).card
        ≤ ((V.filter (fun x => x 0 = m)).image D).card := by
          apply Finset.card_le_card
          intro l hl
          obtain ⟨hlL, hlm⟩ := Finset.mem_filter.1 hl
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hlL
          exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hlm⟩, rfl⟩
      _ ≤ (V.filter (fun x => x 0 = m)).card := Finset.card_image_le
      _ ≤ 4 := by
          refine OMA.E101EF8.cap hV _ (EuclideanSpace.single 0 m) (EuclideanSpace.single 1 1) ?_
          intro x hx
          refine ⟨x 1, ?_⟩
          ext i
          fin_cases i <;> simp [EuclideanSpace.single_apply, hx]
  · -- at most 4 dual graphs through one point
    intro u v
    calc ((V.image D).filter (fun l => l.1 * u + l.2 = v)).card
        ≤ ((V.filter (fun x => x 0 * u + x 1 = v)).image D).card := by
          apply Finset.card_le_card
          intro l hl
          obtain ⟨hlL, hlm⟩ := Finset.mem_filter.1 hl
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hlL
          exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hlm⟩, rfl⟩
      _ ≤ (V.filter (fun x => x 0 * u + x 1 = v)).card := Finset.card_image_le
      _ ≤ 4 := by
          refine OMA.E101EF8.cap hV _ (EuclideanSpace.single 1 v)
            (EuclideanSpace.single 0 1 + EuclideanSpace.single 1 (-u)) ?_
          intro x hx
          refine ⟨x 0, ?_⟩
          ext i
          fin_cases i <;> simp [EuclideanSpace.single_apply] <;> linarith
  · -- each dual point lies on two graphs on each side of t
    intro p hp
    obtain ⟨⟨a, b, c, d⟩, hq, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨ha, hb, hc, hd, h1, h2, h3, h4, -, -⟩ := hQ _ hq
    obtain ⟨la, lb, lc, ld⟩ := hfacts _ hq
    have hab : D a ≠ D b := fun h => by
      have := congrArg Prod.fst h
      simp only [D] at this
      linarith
    have hcd : D c ≠ D d := fun h => by
      have := congrArg Prod.fst h
      simp only [D] at this
      linarith
    constructor
    · refine (Finset.card_pair hab).symm.le.trans (Finset.card_le_card ?_)
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem D ha, by simp only [D]; linarith,
          by simp only [D, g]; linarith⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem D hb, by simp only [D]; linarith,
          by simp only [D, g]; linarith⟩
    · refine (Finset.card_pair hcd).symm.le.trans (Finset.card_le_card ?_)
      intro l hl
      simp only [Finset.mem_insert, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem D hc, by simp only [D]; linarith,
          by simp only [D, g]; linarith⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_image_of_mem D hd, by simp only [D]; linarith,
          by simp only [D, g]; linarith⟩
