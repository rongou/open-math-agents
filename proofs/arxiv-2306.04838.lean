import OMAStatements.S_arxiv_2306_04838

/-!
# arXiv 2306.04838, Theorem 4.6

Every element of the ring is `a + b y`. The conjugation `y ↦ y + g` gives the norm
`(a + b y)(a + b (y + g)) = a ^ 2 + a b g + b ^ 2 h`, so the norm of a unit is a unit of
`𝔽₂[x]`, that is `1`. The degree argument of the paper then forces `b = 0`, and `a ^ 2 = 1`
gives `a = 1`.
-/


open Polynomial OMA.S_arxiv_2306_04838

lemma q1 (x : ZMod 2) (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact absurd rfl hx
  · rfl

lemma q2 {p : (ZMod 2)[X]} (hp : p ≠ 0) : p.leadingCoeff = 1 :=
  q1 _ (leadingCoeff_ne_zero.2 hp)

lemma q3 : (2 : (ZMod 2)[X]) = 0 := CharTwo.two_eq_zero

/-- The degree argument of Theorem 4.6: `a ^ 2 + a b g + b ^ 2 h = 1` forces `b = 0`. -/
lemma q4 (g h a b : (ZMod 2)[X]) (hT : TypeOneOrTwo g h)
    (hN : a ^ 2 + a * b * g + b ^ 2 * h = 1) : b = 0 := by
  by_contra hb
  have hH : 0 < h.natDegree := by rcases hT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hh : h ≠ 0 := by rintro rfl; simp at hH
  have hbh : b ^ 2 * h ≠ 0 := mul_ne_zero (pow_ne_zero _ hb) hh
  have dbh : (b ^ 2 * h).natDegree = 2 * b.natDegree + h.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hb) hh, natDegree_pow]
  by_cases ha : a = 0
  · subst ha
    have : b ^ 2 * h = 1 := by simpa using hN
    have := congrArg natDegree this
    rw [dbh, natDegree_one] at this
    omega
  have da : (a ^ 2).natDegree = 2 * a.natDegree := by rw [natDegree_pow]
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero _ ha
  have key : a * b * g = a ^ 2 + b ^ 2 * h + 1 := by
    linear_combination hN - (a ^ 2 + b ^ 2 * h) * q3
  by_cases hg : g = 0
  · subst hg
    have hT1 : Odd h.natDegree := by
      rcases hT with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · simp at h2
    have hS : a ^ 2 + b ^ 2 * h = 1 := by simpa using hN
    have hne : (a ^ 2).natDegree ≠ (b ^ 2 * h).natDegree := by
      rw [da, dbh]; obtain ⟨k, hk⟩ := hT1; omega
    have := congrArg natDegree hS
    rw [natDegree_one] at this
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [natDegree_add_eq_right_of_natDegree_lt hlt, dbh] at this; omega
    · rw [natDegree_add_eq_left_of_natDegree_lt hlt] at this; rw [this, dbh] at hlt; omega
  have dabg : (a * b * g).natDegree = a.natDegree + b.natDegree + g.natDegree := by
    rw [natDegree_mul (mul_ne_zero ha hb) hg, natDegree_mul ha hb]
  by_cases hne : (a ^ 2).natDegree = (b ^ 2 * h).natDegree
  · -- equal degrees: only Type 2, and the leading terms cancel
    have hT2 : 2 * g.natDegree = h.natDegree := by
      rcases hT with ⟨h1, ⟨k, hk⟩⟩ | ⟨h1, h2⟩
      · rw [da, dbh] at hne; omega
      · exact h1
    have hlt : (a ^ 2 - b ^ 2 * h).degree < (a ^ 2).degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree ha2, degree_eq_natDegree hbh, hne]
      · exact ha2
      · rw [q2 ha2, q2 hbh]
    have hsub : a ^ 2 - b ^ 2 * h = a ^ 2 + b ^ 2 * h := by
      linear_combination (-(b ^ 2 * h)) * q3
    rw [hsub] at hlt
    have hpos : 0 < (a ^ 2).natDegree := by rw [hne, dbh]; omega
    have h1 : (a ^ 2 + b ^ 2 * h + 1).degree < (a ^ 2).degree := by
      calc (a ^ 2 + b ^ 2 * h + 1).degree ≤ max (a ^ 2 + b ^ 2 * h).degree (1 : (ZMod 2)[X]).degree :=
            degree_add_le _ _
        _ < (a ^ 2).degree := by
            apply max_lt hlt
            rw [degree_one, degree_eq_natDegree ha2]
            exact_mod_cast hpos
    rw [← key, degree_eq_natDegree (mul_ne_zero (mul_ne_zero ha hb) hg),
      degree_eq_natDegree ha2] at h1
    have h3 : (a * b * g).natDegree < (a ^ 2).natDegree := by exact_mod_cast h1
    rw [dabg, da] at h3
    rw [da, dbh] at hne
    omega
  · have hS : (a ^ 2 + b ^ 2 * h).natDegree = max (2 * a.natDegree) (2 * b.natDegree + h.natDegree) := by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · rw [natDegree_add_eq_right_of_natDegree_lt hlt, dbh]; rw [da, dbh] at hlt; omega
      · rw [natDegree_add_eq_left_of_natDegree_lt hlt, da]; rw [da, dbh] at hlt; omega
    have hS1 : (a ^ 2 + b ^ 2 * h + 1).natDegree = (a ^ 2 + b ^ 2 * h).natDegree := by
      apply natDegree_add_eq_left_of_natDegree_lt
      rw [natDegree_one, hS]; omega
    have := congrArg natDegree key
    rw [dabg, hS1, hS] at this
    rw [da, dbh] at hne
    rcases hT with ⟨h1, ⟨k, hk⟩⟩ | ⟨h1, h2⟩ <;> omega

lemma q5 {S : Type*} [CommRing S] (i : (ZMod 2)[X] →+* S) (x : S) (g h : (ZMod 2)[X]) :
    (curve g h).eval₂ i x = x ^ 2 + i g * x + i h := by
  simp [curve]

lemma q6 (g h : (ZMod 2)[X]) : (curve g h).Monic := by
  unfold curve; monicity!

lemma q7 (g h : (ZMod 2)[X]) : (curve g h).natDegree = 2 := by
  unfold curve; compute_degree!

lemma q8 (g h : (ZMod 2)[X]) : (curve g h).degree = 2 := by
  rw [degree_eq_natDegree (q6 g h).ne_zero, q7]; rfl

/-- Every element of the ring is `a + b y`. -/
lemma q9 (g h : (ZMod 2)[X]) (z : AdjoinRoot (curve g h)) :
    ∃ a b : (ZMod 2)[X], z = AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _ := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    set q := p %ₘ curve g h with hqdef
    have hq : AdjoinRoot.mk (curve g h) p = AdjoinRoot.mk (curve g h) q := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨p /ₘ curve g h, ?_⟩
      have := modByMonic_add_div p (curve g h)
      rw [hqdef]
      linear_combination -this
    have hdeg : q.degree ≤ 1 := by
      have := natDegree_modByMonic_lt p (q6 g h)
        (by intro h1; have := congrArg natDegree h1; rw [q7] at this; simp at this)
      rw [q7] at this
      rw [hqdef]
      exact degree_le_of_natDegree_le (Nat.le_of_lt_succ this)
    refine ⟨q.coeff 0, q.coeff 1, ?_⟩
    conv_lhs => rw [hq, eq_X_add_C_of_degree_le_one hdeg]
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    ring

lemma q10 (g h : (ZMod 2)[X]) :
    AdjoinRoot.root (curve g h) ^ 2 + AdjoinRoot.of _ g * AdjoinRoot.root (curve g h) +
      AdjoinRoot.of _ h = 0 := by
  have := AdjoinRoot.eval₂_root (curve g h)
  rwa [q5] at this

lemma q11 (g h : (ZMod 2)[X]) : (2 : AdjoinRoot (curve g h)) = 0 := by
  have := congrArg (AdjoinRoot.of (curve g h)) q3
  rwa [map_ofNat, map_zero] at this

/-- The conjugation `y ↦ y + g`. -/
noncomputable def q12 (g h : (ZMod 2)[X]) : AdjoinRoot (curve g h) →+* AdjoinRoot (curve g h) :=
  AdjoinRoot.lift (AdjoinRoot.of _) (AdjoinRoot.root _ + AdjoinRoot.of _ g) (by
    have hr := q10 g h
    have h2 := q11 g h
    rw [q5]
    linear_combination hr + (AdjoinRoot.root (curve g h) * AdjoinRoot.of _ g +
      AdjoinRoot.of _ g ^ 2) * h2)

lemma q13 (g h a b : (ZMod 2)[X]) :
    (AdjoinRoot.of (curve g h) a + AdjoinRoot.of _ b * AdjoinRoot.root _) *
      q12 g h (AdjoinRoot.of _ a + AdjoinRoot.of _ b * AdjoinRoot.root _) =
      AdjoinRoot.of _ (a ^ 2 + a * b * g + b ^ 2 * h) := by
  have hr := q10 g h
  have h2 := q11 g h
  simp only [q12, map_add, map_mul, AdjoinRoot.lift_of, AdjoinRoot.lift_root, map_pow]
  linear_combination (AdjoinRoot.of (curve g h) b) ^ 2 * hr +
    (AdjoinRoot.of (curve g h) a * AdjoinRoot.of _ b * AdjoinRoot.root _ -
      (AdjoinRoot.of (curve g h) b) ^ 2 * AdjoinRoot.of _ h) * h2

lemma q14 {p : (ZMod 2)[X]} (hp : IsUnit p) : p = 1 := by
  obtain ⟨c, hc, rfl⟩ := Polynomial.isUnit_iff.1 hp
  rw [q1 c hc.ne_zero, map_one]

theorem q15 : type_of% @OMA.S_arxiv_2306_04838.main := by
  intro g h hT
  intro u
  obtain ⟨a, b, hu⟩ := q9 g h u
  obtain ⟨c, d, hv⟩ := q9 g h ↑u⁻¹
  have huv : (u : AdjoinRoot (curve g h)) * ↑u⁻¹ = 1 := u.mul_inv
  have hsuv : q12 g h u * q12 g h ↑u⁻¹ = 1 := by rw [← map_mul, huv, map_one]
  have hprod : ((u : AdjoinRoot (curve g h)) * q12 g h u) * (↑u⁻¹ * q12 g h ↑u⁻¹) = 1 := by
    calc _ = ((u : AdjoinRoot (curve g h)) * ↑u⁻¹) * (q12 g h u * q12 g h ↑u⁻¹) := by ring
      _ = 1 := by rw [huv, hsuv, one_mul]
  rw [hu, hv, q13, q13, ← map_mul, ← map_one (AdjoinRoot.of (curve g h))] at hprod
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (f := curve g h)
    (by rw [q8]; simp)
  have hN := q14 (isUnit_iff_exists_inv.2 ⟨_, hinj hprod⟩)
  have hb := q4 g h a b hT hN
  subst hb
  have ha : a = 1 := q14 (isUnit_iff_exists_inv.2 ⟨a, by simpa [sq] using hN⟩)
  subst ha
  ext
  rw [hu]; simp


theorem OMA.solution : type_of% @OMA.S_arxiv_2306_04838.main :=
  q15
