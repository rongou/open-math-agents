import OMAStatements.S_oeis_a288247

-- Credit: @Deldor14
-- Small witnesses: Tom Sirgedas, https://pastebin.com/gE8azmB4
-- The lower bound uses the integer areas of oriented triangles in a triangulation.

namespace OMA.R_oeis_a288247_R1
open OMA.S_oeis_a288247 Set

/-- A coherently oriented triangulation suffices. The last condition expresses
cancellation of the two opposite orientations of each interior edge. -/
def H1 : Prop :=
  ∀ (n : ℕ), 15 < n → ∀ x y : Equiv.Perm (Fin n),
    let v := point x y
    Valid v → ∃ a b c : Fin (n-2) → Fin n,
      let area (j : Fin (n-2)) := det (v (b j) - v (a j)) (v (c j) - v (a j))
      ((∀ j, 0 < area j) ∨ ∀ j, area j < 0) ∧
      ∀ w : Fin n → Fin n → ℤ, (∀ i k, w i k = -w k i) →
        ∑ i, w i (nextVertex i) = ∑ j, (w (a j) (b j) + w (b j) (c j) + w (c j) (a j))

/-- The outstanding construction uses only integer arithmetic. For two
nonparallel edges, D is their determinant and T/D, S/D are the intersection
parameters. A positive product means the corresponding parameter lies outside [0,1]. -/
def H2 : Prop :=
  ∀ n : ℕ, 20 < n → ∃ x y : Equiv.Perm (Fin n),
    let v := point x y
    (∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D))) ∧ twiceArea v ≤ n-2

lemma on_segment (a b p : ℝ × ℝ) :
    p ∈ segment ℝ a b ↔ ∃ t ∈ Icc (0:ℝ) 1,
      p.1 = a.1 + t*(b.1-a.1) ∧ p.2 = a.2 + t*(b.2-a.2) := by
  rw [segment_eq_image']
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,rfl,rfl⟩
  · rintro ⟨t,ht,hx,hy⟩
    exact ⟨t,ht,Prod.ext hx.symm hy.symm⟩

lemma product_interval (t : ℝ) : t*(t-1) ≤ 0 ↔ t ∈ Icc 0 1 := by
  constructor
  · intro h
    rcases mul_nonpos_iff.mp h with h | h
    · exact ⟨h.1,by linarith [h.2]⟩
    · linarith [h.1,h.2]
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos h.1 (sub_nonpos.mpr h.2)

lemma scaled_interval {t d w : ℝ} (hd : d ≠ 0) (hw : t*d=w) :
    w*(w-d) ≤ 0 ↔ t ∈ Icc 0 1 := by
  rw [← hw, ← product_interval]
  have eq : t*d*(t*d-d) = d^2 * (t*(t-1)) := by ring
  rw [eq, mul_nonpos_iff]
  simp [(sq_pos_of_ne_zero hd).le, not_le_of_gt (sq_pos_of_ne_zero hd)]

lemma crossing_test (a b c e : ℝ × ℝ) :
    let ux := b.1-a.1
    let uy := b.2-a.2
    let vx := e.1-c.1
    let vy := e.2-c.2
    let wx := c.1-a.1
    let wy := c.2-a.2
    let D := ux*vy-uy*vx
    let T := wx*vy-wy*vx
    let S := wx*uy-wy*ux
    D ≠ 0 → (Disjoint (segment ℝ a b) (segment ℝ c e) ↔
      0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  intro ux uy vx vy wx wy D T S hd
  have tdiv : T / D * D = T := div_mul_cancel₀ _ hd
  have sdiv : S / D * D = S := div_mul_cancel₀ _ hd
  constructor
  · intro dis
    by_contra! h
    have ht := (scaled_interval hd tdiv).mp h.1
    have hs := (scaled_interval hd sdiv).mp h.2
    let p : ℝ × ℝ := (a.1 + T/D*ux, a.2 + T/D*uy)
    apply Set.disjoint_left.mp dis ((on_segment a b p).mpr ⟨_,ht,rfl,rfl⟩)
    apply (on_segment c e p).mpr
    refine ⟨_,hs,?_,?_⟩
    · change a.1 + T/D*ux = c.1 + S/D*vx
      field_simp
      dsimp [T,S,D,ux,uy,vx,vy,wx,wy]
      ring
    · change a.2 + T/D*uy = c.2 + S/D*vy
      field_simp
      dsimp [T,S,D,ux,uy,vx,vy,wx,wy]
      ring
  · intro h
    apply Set.disjoint_left.mpr
    intro p hab hce
    obtain ⟨t,ht,hx,hy⟩ := (on_segment a b p).mp hab
    obtain ⟨s,hs,kx,ky⟩ := (on_segment c e p).mp hce
    have ex : t*ux = wx+s*vx := by dsimp [ux,wx,vx]; linarith only [hx,kx]
    have ey : t*uy = wy+s*vy := by dsimp [uy,wy,vy]; linarith only [hy,ky]
    have eqt : t*D=T := by dsimp [D,T]; linear_combination vy*ex-vx*ey
    have eqs : s*D=S := by dsimp [D,S]; linear_combination uy*ex-ux*ey
    rcases h with h|h
    · exact (not_lt_of_ge ((scaled_interval hd eqt).mpr ht)) h
    · exact (not_lt_of_ge ((scaled_interval hd eqs).mpr hs)) h

lemma valid_integer {n : ℕ} (v : Fin n → ℤ × ℤ) :
    Valid v ↔ ∀ i j, i ≠ j →
      let u := v (nextVertex i) - v i
      let z := v (nextVertex j) - v j
      let w := v j - v i
      let D := det u z
      let T := det w z
      let S := det w u
      D ≠ 0 ∧ (nextVertex i ≠ j → nextVertex j ≠ i →
        0 < T*(T-D) ∨ 0 < S*(S-D)) := by
  have check (a b c e : ℤ × ℤ) (hd : det (b-a) (e-c) ≠ 0) :
      Disjoint (segment ℝ (overReals a) (overReals b)) (segment ℝ (overReals c) (overReals e)) ↔
      0 < det (c-a) (e-c) * (det (c-a) (e-c) - det (b-a) (e-c)) ∨
      0 < det (c-a) (b-a) * (det (c-a) (b-a) - det (b-a) (e-c)) := by
    have d := crossing_test (overReals a) (overReals b) (overReals c) (overReals e)
    dsimp [overReals] at d
    dsimp [det, overReals] at hd ⊢
    rw [d (by exact_mod_cast hd)]
    norm_cast
  constructor
  · intro h i j ne
    refine ⟨h.1 i j ne, fun hi hj => ?_⟩
    exact (check _ _ _ _ (h.1 i j ne)).mp (h.2 i j ne hi hj)
  · intro h
    exact ⟨fun i j ne => (h i j ne).1,fun i j ne hi hj =>
      (check _ _ _ _ (h i j ne).1).mpr ((h i j ne).2 hi hj)⟩

lemma lower_from_faces (triangulate : H1) (n : ℕ) (hn : 15 < n) (x y : Equiv.Perm (Fin n))
    (valid : Valid (point x y)) : n-2 ≤ twiceArea (point x y) := by
  let v := point x y
  obtain ⟨a,b,c,sgn,chain⟩ := triangulate n hn x y valid
  let A (j : Fin (n-2)) := det (v (b j) - v (a j)) (v (c j) - v (a j))
  change (∀ j, 0 < A j) ∨ (∀ j, A j < 0) at sgn
  have area : ∑ i, det (v i) (v (nextVertex i)) = ∑ j, A j := by
    rw [chain (fun i k => det (v i) (v k)) (by intro i k; simp only [det]; ring)]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [A, det]
    ring
  have sum_bound (f : Fin (n-2) → ℤ) (hp : ∀ i, 0 < f i) : ((n-2 : ℕ) : ℤ) ≤ ∑ j, f j := by
    calc ((n-2 : ℕ) : ℤ) = ∑ _ : Fin (n-2), (1:ℤ) := by simp
         _ ≤ _ := Finset.sum_le_sum (fun j _ => hp j)
  change n-2 ≤ (∑ i, det (v i) (v (nextVertex i))).natAbs
  rw [area]
  apply Int.ofNat_le.mp
  rw [Int.natCast_natAbs]
  rcases sgn with pos | neg
  · exact (sum_bound A pos).trans (le_abs_self _)
  · have h := sum_bound (fun j => -A j) (fun j => neg_pos.mpr (neg j))
    rw [Finset.sum_neg_distrib] at h
    exact h.trans (neg_le_abs _)

lemma witness_16 : ∃ x y : Equiv.Perm (Fin 16),
    Valid (point x y) ∧ twiceArea (point x y) = 14 := by
  let xx : Fin 16 → Fin 16 := ![0, 5, 15, 2, 6, 3, 12, 9, 8, 10, 14, 13, 4, 11, 1, 7]
  let yy : Fin 16 → Fin 16 := ![0, 4, 11, 2, 5, 3, 13, 9, 7, 10, 15, 14, 6, 12, 1, 8]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_17 : ∃ x y : Equiv.Perm (Fin 17),
    Valid (point x y) ∧ twiceArea (point x y) = 15 := by
  let xx : Fin 17 → Fin 17 := ![0, 4, 9, 7, 16, 5, 2, 14, 11, 15, 10, 3, 13, 6, 12, 1, 8]
  let yy : Fin 17 → Fin 17 := ![0, 3, 6, 5, 10, 4, 2, 15, 11, 16, 12, 7, 14, 8, 13, 1, 9]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_18 : ∃ x y : Equiv.Perm (Fin 18),
    Valid (point x y) ∧ twiceArea (point x y) = 16 := by
  let xx : Fin 18 → Fin 18 := ![0, 1, 5, 10, 8, 17, 6, 3, 15, 12, 16, 11, 4, 14, 7, 13, 2, 9]
  let yy : Fin 18 → Fin 18 := ![0, 1, 4, 7, 6, 11, 5, 3, 16, 12, 17, 13, 8, 15, 9, 14, 2, 10]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_19 : ∃ x y : Equiv.Perm (Fin 19),
    Valid (point x y) ∧ twiceArea (point x y) = 17 := by
  let xx : Fin 19 → Fin 19 := ![0, 1, 9, 2, 15, 7, 17, 11, 18, 13, 10, 12, 16, 4, 6, 14, 3, 8, 5]
  let yy : Fin 19 → Fin 19 := ![0, 1, 8, 2, 14, 5, 16, 9, 17, 13, 11, 12, 15, 4, 7, 18, 3, 10, 6]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

lemma witness_20 : ∃ x y : Equiv.Perm (Fin 20),
    Valid (point x y) ∧ twiceArea (point x y) = 18 := by
  let xx : Fin 20 → Fin 20 := ![0, 1, 16, 6, 17, 12, 11, 8, 13, 19, 14, 18, 2, 15, 5, 7, 10, 3, 9, 4]
  let yy : Fin 20 → Fin 20 := ![0, 1, 15, 4, 16, 10, 8, 3, 11, 18, 14, 17, 2, 19, 6, 9, 13, 7, 12, 5]
  have hxx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hyy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  refine ⟨Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hxx),
    Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hyy), ?_, ?_⟩
  · apply (valid_integer _).mpr
    simp only [point, Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea, point, Equiv.ofBijective_apply]
    decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a288247.main := by
  intro triangulate construct n hn
  have upper : ∃ x y : Equiv.Perm (Fin n), Valid (point x y) ∧ twiceArea (point x y) ≤ n-2 := by
    by_cases large : 20 < n
    · obtain ⟨x,y,h,ha⟩ := construct n large
      exact ⟨x,y,(valid_integer _).mpr h,ha⟩
    have use_eq (q : ℕ) (w : ∃ x y : Equiv.Perm (Fin q), Valid (point x y) ∧ twiceArea (point x y) = q-2) :
        ∃ x y : Equiv.Perm (Fin q), Valid (point x y) ∧ twiceArea (point x y) ≤ q-2 := by
      obtain ⟨x,y,h,e⟩ := w
      exact ⟨x,y,h,e.le⟩
    interval_cases n
    · exact use_eq _ witness_16
    · exact use_eq _ witness_17
    · exact use_eq _ witness_18
    · exact use_eq _ witness_19
    · exact use_eq _ witness_20
  obtain ⟨x,y,h,ha⟩ := upper
  exact ⟨⟨x,y,h,ha.antisymm (lower_from_faces triangulate n hn x y h)⟩,
    fun _ ⟨x,y,h,e⟩ => e ▸ lower_from_faces triangulate n hn x y h⟩

end OMA.R_oeis_a288247_R1
