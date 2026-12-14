import OMAReductions.R_oeis_a288250_R1

-- Credit: @Deldor14. Parent validity test: @nixhound.
-- Orders 22–24: Tom Sirgedas, https://pastebin.com/wqmM4nsd and https://pastebin.com/v6k6vSv8
namespace OMA.R_oeis_a288250_R1_H2_R1
open OMA.S_oeis_a288250 Set

/-- A residue of the actual canonical edge bitmask is always realized by
one of the eight transformed cycles. Using 2^61 ≡ 1 keeps every exponent
below 61 in the certificate. No assumption of hash injectivity is used. -/
theorem residue {n : ℕ} (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (allowed : List ℕ)
    (test : ∀ t : Bool × Bool × Bool,
      let v i := symm n t.1 t.2.1 t.2.2 (point p.1 p.2 i)
      (∑ i : Fin n, 2 ^ (ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ allowed) :
    canonKey n p % 2305843009213693951 ∈ allowed := by
  classical
  let keys := (Finset.univ : Finset (Bool × Bool × Bool)).image fun s =>
    shapeKey fun i => symm n s.1 s.2.1 s.2.2 (point p.1 p.2 i)
  have h : canonKey n p ∈ keys := Finset.min'_mem _ _
  obtain ⟨s,_,hs⟩ := Finset.mem_image.mp h
  let v i := symm n s.1 s.2.1 s.2.2 (point p.1 p.2 i)
  have he : shapeKey v ≡ (∑ i, 2 ^ (ecode n (v i) (v (nextVertex i)) % 61)) [MOD 2305843009213693951] := by
    unfold shapeKey
    apply Nat.ModEq.sum
    intro i _
    let k := ecode n (symm n s.1 s.2.1 s.2.2 (point p.1 p.2 i))
      (symm n s.1 s.2.1 s.2.2 (point p.1 p.2 (nextVertex i)))
    change 2^k ≡ 2^(k%61) [MOD 2305843009213693951]
    have z : 2^61 ≡ 1 [MOD 2305843009213693951] := by decide
    calc 2^k = 2^(k%61+61*(k/61)) := by rw [Nat.mod_add_div]
         _ = 2^(k%61)*(2^61)^(k/61) := by rw [pow_add,pow_mul]
         _ ≡ 2^(k%61)*1^(k/61) [MOD 2305843009213693951] := (z.pow _).mul_left _
         _ = _ := by simp
  rw [← hs]
  change shapeKey v % 2305843009213693951 ∈ allowed
  rw [show shapeKey v % 2305843009213693951 = _ from he]
  exact test s


/-- Each disjoint residue block accounts for a different exact key. -/
theorem count_blocks (m : ℕ) (rows : List (List ℕ)) (keys : Finset ℕ)
    (sep : rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b))
    (hit : ∀ r ∈ rows, ∃ k ∈ keys, k%m ∈ r) : rows.length ≤ keys.card := by
  induction rows generalizing keys with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨k,hk,hkr⟩ := hit r (by simp)
    obtain ⟨apart,tail⟩ := List.pairwise_cons.mp sep
    have rest := ih (keys.erase k) tail (by
      intro b hb
      obtain ⟨v,hv,hvb⟩ := hit b (List.mem_cons_of_mem _ hb)
      have ne : v ≠ k := by
        rintro rfl
        exact apart b hb _ hkr hvb
      exact ⟨v,Finset.mem_erase.mpr ⟨ne,hv⟩,hvb⟩)
    rw [Finset.card_erase_of_mem hk] at rest
    have := Finset.card_pos.mpr ⟨k,hk⟩
    simp only [List.length_cons]
    omega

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


open Classical in
theorem layer_mem {n area : ℕ} (p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (hv : Valid (point p.1 p.2)) (ha : twiceArea (point p.1 p.2) = area) :
    canonKey n p ∈ (Finset.univ.filter fun q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      Valid (point q.1 q.2) ∧ twiceArea (point q.1 q.2) = area).image (canonKey n) :=
  Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv,ha⟩,rfl⟩

/-- Composing a square symmetry on the right permutes the eight possible
left factors, including swaps of the reflection axes. -/
theorem square_comp (n : ℕ) (g t : Bool × Bool × Bool) :
    ∃ r : Bool × Bool × Bool, ∀ z, symm n r.1 r.2.1 r.2.2 z =
      symm n t.1 t.2.1 t.2.2 (symm n g.1 g.2.1 g.2.2 z) := by
  obtain ⟨a,b,c⟩ := g
  obtain ⟨d,e,f⟩ := t
  refine ⟨((if f then b else a) ^^ d, (if f then a else b) ^^ e, c ^^ f),?_⟩
  intro z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [OMA.S_oeis_a288250.symm]

theorem square_cancel (n : ℕ) (g r : Bool × Bool × Bool) :
    ∃ t : Bool × Bool × Bool, ∀ z, symm n r.1 r.2.1 r.2.2 z =
      symm n t.1 t.2.1 t.2.2 (symm n g.1 g.2.1 g.2.2 z) := by
  obtain ⟨a,b,c⟩ := g
  obtain ⟨d,e,f⟩ := r
  let sw := c ^^ f
  refine ⟨((if sw then b else a) ^^ d, (if sw then a else b) ^^ e, sw),?_⟩
  intro z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [sw,OMA.S_oeis_a288250.symm]

/-- An unordered edge matching after a single square symmetry preserves the
exact minimum bitmask, even when the chosen edge orientations vary. -/
theorem match_keys {n : ℕ} (p q : Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    (g : Bool × Bool × Bool) (f : Equiv.Perm (Fin n))
    (edges : ∀ i, let u j := symm n g.1 g.2.1 g.2.2 (point p.1 p.2 j)
      let v := point q.1 q.2
      (u i = v (f i) ∧ u (nextVertex i) = v (nextVertex (f i))) ∨
      (u i = v (nextVertex (f i)) ∧ u (nextVertex i) = v (f i))) :
    canonKey n p = canonKey n q := by
  classical
  let act (s : Bool × Bool × Bool) := symm n s.1 s.2.1 s.2.2
  let k (v : Fin n → ℤ × ℤ) s := shapeKey (fun i => act s (v i))
  have same (r t : Bool × Bool × Bool) (ht : ∀ z, act r z = act t (act g z)) :
      k (point p.1 p.2) r = k (point q.1 q.2) t := by
    unfold k shapeKey
    rw [← Equiv.sum_comp f (fun i => 2^ecode n (act t (point q.1 q.2 i))
      (act t (point q.1 q.2 (nextVertex i))))]
    apply Finset.sum_congr rfl
    intro i _
    rcases edges i with ⟨a,b⟩|⟨a,b⟩
    · simp only [ht]; rw [show act g (point p.1 p.2 i) = _ from a,
        show act g (point p.1 p.2 (nextVertex i)) = _ from b]
    · simp only [ht]; rw [show act g (point p.1 p.2 i) = _ from a,
        show act g (point p.1 p.2 (nextVertex i)) = _ from b]
      simp only [ecode,max_comm,min_comm]
  have images : Finset.univ.image (k (point p.1 p.2)) =
      Finset.univ.image (k (point q.1 q.2)) := by
    ext x
    simp only [Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨r,rfl⟩
      obtain ⟨t,ht⟩ := square_cancel n g r
      exact ⟨t,(same r t ht).symm⟩
    · rintro ⟨t,rfl⟩
      obtain ⟨r,ht⟩ := square_comp n g t
      exact ⟨r,same r t ht⟩
  unfold canonKey
  change (Finset.univ.image (k (point p.1 p.2))).min' _ =
    (Finset.univ.image (k (point q.1 q.2))).min' _
  simp only [images]

theorem sample_22_0 : ∃ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 778 ∧
    canonKey 22 p % 2305843009213693951 ∈ ([105271798931919136, 306328363599931912, 578432436607793480, 749937445069391906, 1173574738552310867, 1370514858114296960, 1625811287654539288, 1936671638735290696] : List ℕ) := by
  let xx : Fin 22 → Fin 22 := ![2, 3, 7, 9, 18, 5, 14, 15, 11, 16, 10, 17, 8, 13, 6, 12, 4, 1, 0, 19, 21, 20]
  let yy : Fin 22 → Fin 22 := ![1, 3, 6, 7, 12, 5, 15, 16, 11, 17, 9, 18, 10, 14, 8, 13, 4, 2, 20, 21, 19, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_22_1 : ∃ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 778 ∧
    canonKey 22 p % 2305843009213693951 ∈ ([1707870233180548, 101049665691355488, 324333828569053576, 639635495303020873, 753310712315514914, 1155489967003684819, 1226258962614594176, 1625802628998242330] : List ℕ) := by
  let xx : Fin 22 → Fin 22 := ![2, 3, 7, 9, 18, 5, 15, 11, 16, 10, 17, 8, 14, 6, 13, 12, 4, 1, 0, 19, 21, 20]
  let yy : Fin 22 → Fin 22 := ![1, 3, 6, 7, 12, 5, 16, 11, 17, 9, 18, 10, 15, 8, 14, 13, 4, 2, 20, 21, 19, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_22_2 : ∃ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 778 ∧
    canonKey 22 p % 2305843009213693951 ∈ ([20915296770478097, 584625880378136976, 678925907881116120, 765638970789068874, 891814182161276944, 1162359748964771340, 1208407491392209164, 1262136033471540768] : List ℕ) := by
  let xx : Fin 22 → Fin 22 := ![2, 3, 13, 5, 14, 16, 10, 18, 11, 17, 6, 9, 7, 12, 8, 15, 4, 1, 0, 19, 21, 20]
  let yy : Fin 22 → Fin 22 := ![1, 3, 12, 5, 13, 15, 8, 17, 11, 16, 6, 10, 7, 14, 9, 18, 4, 2, 20, 21, 19, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_22_3 : ∃ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 778 ∧
    canonKey 22 p % 2305843009213693951 ∈ ([171526651896274944, 294018377722463281, 380614240610895892, 920046612913472652, 946899834770882587, 1261361126681089030, 1315092391668845736, 1783436210526588392] : List ℕ) := by
  let xx : Fin 22 → Fin 22 := ![2, 3, 5, 15, 8, 18, 12, 19, 14, 4, 17, 13, 16, 7, 10, 9, 11, 6, 1, 0, 21, 20]
  let yy : Fin 22 → Fin 22 := ![1, 3, 4, 13, 7, 18, 11, 19, 15, 8, 17, 14, 16, 6, 10, 9, 12, 5, 2, 20, 21, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_22_4 : ∃ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 778 ∧
    canonKey 22 p % 2305843009213693951 ∈ ([46378582181994512, 185897626903054496, 236475053871486000, 689131583134779713, 1153203840995175689, 1156893092290438275, 1495234675945376085, 1919683324484521249] : List ℕ) := by
  let xx : Fin 22 → Fin 22 := ![2, 3, 18, 5, 19, 10, 8, 14, 7, 9, 12, 17, 16, 13, 4, 15, 11, 6, 1, 0, 21, 20]
  let yy : Fin 22 → Fin 22 := ![1, 3, 10, 4, 15, 8, 7, 14, 6, 9, 13, 19, 18, 16, 11, 17, 12, 5, 2, 20, 21, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_22_5 : ∃ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 778 ∧
    canonKey 22 p % 2305843009213693951 ∈ ([46415897126281224, 54082799473394007, 185897352562149448, 261244836789638192, 675647172536977729, 1155456740318264569, 1199107384908975393, 1877469994742391938] : List ℕ) := by
  let xx : Fin 22 → Fin 22 := ![2, 3, 18, 5, 19, 10, 8, 14, 7, 12, 17, 16, 13, 4, 15, 11, 9, 6, 1, 0, 21, 20]
  let yy : Fin 22 → Fin 22 := ![1, 3, 10, 4, 15, 8, 7, 14, 6, 13, 19, 18, 16, 11, 17, 12, 9, 5, 2, 20, 21, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem lower_22 (keys : Finset ℕ)
    (includeKey : ∀ p : Equiv.Perm (Fin 22) × Equiv.Perm (Fin 22), Valid (point p.1 p.2) →
      twiceArea (point p.1 p.2) = 778 → canonKey 22 p ∈ keys) :
    6 ≤ keys.card := by
  let rows : List (List ℕ) := [[105271798931919136, 306328363599931912, 578432436607793480, 749937445069391906, 1173574738552310867, 1370514858114296960, 1625811287654539288, 1936671638735290696],
    [1707870233180548, 101049665691355488, 324333828569053576, 639635495303020873, 753310712315514914, 1155489967003684819, 1226258962614594176, 1625802628998242330],
    [20915296770478097, 584625880378136976, 678925907881116120, 765638970789068874, 891814182161276944, 1162359748964771340, 1208407491392209164, 1262136033471540768],
    [171526651896274944, 294018377722463281, 380614240610895892, 920046612913472652, 946899834770882587, 1261361126681089030, 1315092391668845736, 1783436210526588392],
    [46378582181994512, 185897626903054496, 236475053871486000, 689131583134779713, 1153203840995175689, 1156893092290438275, 1495234675945376085, 1919683324484521249],
    [46415897126281224, 54082799473394007, 185897352562149448, 261244836789638192, 675647172536977729, 1155456740318264569, 1199107384908975393, 1877469994742391938]]
  change rows.length ≤ _
  apply count_blocks 2305843009213693951 rows
  · decide +kernel
  · intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl
    · obtain ⟨p,hv,ha,hk⟩ := sample_22_0
      exact ⟨canonKey 22 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_22_1
      exact ⟨canonKey 22 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_22_2
      exact ⟨canonKey 22 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_22_3
      exact ⟨canonKey 22 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_22_4
      exact ⟨canonKey 22 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_22_5
      exact ⟨canonKey 22 p,includeKey p hv ha,hk⟩

theorem sample_23_0 : ∃ p : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 860 ∧
    canonKey 23 p % 2305843009213693951 ∈ ([15834107389434906, 26490053745181504, 297946249930609737, 1162919405783749158, 1249212458132968976, 1290300006591091072, 1334209119442203756, 1982190989805311012] : List ℕ) := by
  let xx : Fin 23 → Fin 23 := ![2, 3, 5, 15, 8, 18, 12, 19, 14, 4, 17, 13, 16, 7, 10, 9, 11, 6, 1, 0, 20, 22, 21]
  let yy : Fin 23 → Fin 23 := ![1, 3, 4, 13, 7, 18, 11, 19, 15, 8, 17, 14, 16, 6, 10, 9, 12, 5, 2, 21, 22, 20, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_23_1 : ∃ p : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 860 ∧
    canonKey 23 p % 2305843009213693951 ∈ ([9579274006000901, 29836605666637440, 288724510025390118, 586030940344110185, 829024247594617409, 1459478702773081108, 2017753454478690902, 2096467550262801560] : List ℕ) := by
  let xx : Fin 23 → Fin 23 := ![2, 3, 18, 5, 19, 10, 8, 14, 7, 9, 12, 17, 16, 13, 4, 15, 11, 6, 1, 0, 20, 22, 21]
  let yy : Fin 23 → Fin 23 := ![1, 3, 10, 4, 15, 8, 7, 14, 6, 9, 13, 19, 18, 16, 11, 17, 12, 5, 2, 21, 22, 20, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_23_2 : ∃ p : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 860 ∧
    canonKey 23 p % 2305843009213693951 ∈ ([11822155785321088, 45669353808022624, 306668282092656648, 603773362159056069, 864835237669243479, 1459337965594578964, 1909607786724985409, 2096467552401638546] : List ℕ) := by
  let xx : Fin 23 → Fin 23 := ![2, 3, 18, 5, 19, 10, 8, 14, 7, 12, 17, 16, 13, 4, 15, 11, 9, 6, 1, 0, 20, 22, 21]
  let yy : Fin 23 → Fin 23 := ![1, 3, 10, 4, 15, 8, 7, 14, 6, 13, 19, 18, 16, 11, 17, 12, 9, 5, 2, 21, 22, 20, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem lower_23 (keys : Finset ℕ)
    (includeKey : ∀ p : Equiv.Perm (Fin 23) × Equiv.Perm (Fin 23), Valid (point p.1 p.2) →
      twiceArea (point p.1 p.2) = 860 → canonKey 23 p ∈ keys) :
    3 ≤ keys.card := by
  let rows : List (List ℕ) := [[15834107389434906, 26490053745181504, 297946249930609737, 1162919405783749158, 1249212458132968976, 1290300006591091072, 1334209119442203756, 1982190989805311012],
    [9579274006000901, 29836605666637440, 288724510025390118, 586030940344110185, 829024247594617409, 1459478702773081108, 2017753454478690902, 2096467550262801560],
    [11822155785321088, 45669353808022624, 306668282092656648, 603773362159056069, 864835237669243479, 1459337965594578964, 1909607786724985409, 2096467552401638546]]
  change rows.length ≤ _
  apply count_blocks 2305843009213693951 rows
  · decide +kernel
  · intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · obtain ⟨p,hv,ha,hk⟩ := sample_23_0
      exact ⟨canonKey 23 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_23_1
      exact ⟨canonKey 23 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_23_2
      exact ⟨canonKey 23 p,includeKey p hv ha,hk⟩

theorem sample_24_0 : ∃ p : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 945 ∧
    canonKey 24 p % 2305843009213693951 ∈ ([167235921257776201, 205487887043674450, 307663695575556492, 581216994827854341, 626645284036084480, 794261387420918273, 1167642077838919457, 1846792511009882920] : List ℕ) := by
  let xx : Fin 24 → Fin 24 := ![2, 3, 10, 4, 12, 17, 15, 18, 19, 6, 20, 8, 13, 7, 16, 11, 14, 9, 5, 1, 0, 21, 23, 22]
  let yy : Fin 24 → Fin 24 := ![1, 3, 9, 4, 11, 15, 12, 16, 17, 6, 19, 8, 14, 7, 20, 13, 18, 10, 5, 2, 22, 23, 21, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_24_1 : ∃ p : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 945 ∧
    canonKey 24 p % 2305843009213693951 ∈ ([10847877551589522, 172267816624244165, 302098554248626195, 1046278257727653468, 1164886720852939657, 1184766799503507664, 1244496690812108944, 1804616357557061016] : List ℕ) := by
  let xx : Fin 24 → Fin 24 := ![2, 3, 12, 16, 17, 10, 18, 13, 5, 19, 6, 8, 20, 9, 14, 11, 7, 15, 4, 1, 0, 21, 23, 22]
  let yy : Fin 24 → Fin 24 := ![1, 3, 11, 14, 15, 7, 16, 12, 5, 18, 6, 9, 20, 10, 17, 13, 8, 19, 4, 2, 22, 23, 21, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem sample_24_2 : ∃ p : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24),
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 945 ∧
    canonKey 24 p % 2305843009213693951 ∈ ([8596077742033074, 172267780117022917, 302028185502375955, 876656328066618249, 1046559457826458716, 1180280242306367824, 1244496707857764368, 1804616494928906648] : List ℕ) := by
  let xx : Fin 24 → Fin 24 := ![2, 3, 12, 16, 10, 17, 18, 13, 5, 19, 6, 8, 20, 9, 14, 11, 7, 15, 4, 1, 0, 21, 23, 22]
  let yy : Fin 24 → Fin 24 := ![1, 3, 11, 14, 7, 15, 16, 12, 5, 18, 6, 9, 20, 10, 17, 13, 8, 19, 4, 2, 22, 23, 21, 0]
  have hx : Function.Injective xx := by
    change ∀ i j, xx i = xx j → i = j
    decide +kernel
  have hy : Function.Injective yy := by
    change ∀ i j, yy i = yy j → i = j
    decide +kernel
  let x := Equiv.ofBijective xx (Finite.injective_iff_bijective.mp hx)
  let y := Equiv.ofBijective yy (Finite.injective_iff_bijective.mp hy)
  refine ⟨(x,y),(valid_integer _).2 ?_,?_,residue (x,y) _ ?_⟩
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [twiceArea,point,x,y,Equiv.ofBijective_apply]
    decide +kernel
  · simp only [point,x,y,Equiv.ofBijective_apply]
    decide +kernel

theorem lower_24 (keys : Finset ℕ)
    (includeKey : ∀ p : Equiv.Perm (Fin 24) × Equiv.Perm (Fin 24), Valid (point p.1 p.2) →
      twiceArea (point p.1 p.2) = 945 → canonKey 24 p ∈ keys) :
    3 ≤ keys.card := by
  let rows : List (List ℕ) := [[167235921257776201, 205487887043674450, 307663695575556492, 581216994827854341, 626645284036084480, 794261387420918273, 1167642077838919457, 1846792511009882920],
    [10847877551589522, 172267816624244165, 302098554248626195, 1046278257727653468, 1164886720852939657, 1184766799503507664, 1244496690812108944, 1804616357557061016],
    [8596077742033074, 172267780117022917, 302028185502375955, 876656328066618249, 1046559457826458716, 1180280242306367824, 1244496707857764368, 1804616494928906648]]
  change rows.length ≤ _
  apply count_blocks 2305843009213693951 rows
  · decide +kernel
  · intro r hr
    simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl
    · obtain ⟨p,hv,ha,hk⟩ := sample_24_0
      exact ⟨canonKey 24 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_24_1
      exact ⟨canonKey 24 p,includeKey p hv ha,hk⟩
    · obtain ⟨p,hv,ha,hk⟩ := sample_24_2
      exact ⟨canonKey 24 p,includeKey p hv ha,hk⟩

/-- Exhaustive coverage by a small catalogue of boundary cycles. A template
may start at any vertex and traverse either direction; only the endpoints
of each edge are matched. The unrestricted area maximum is not needed. -/
def H1 : Prop := ∀ n : ℕ, 22 ≤ n → n ≤ 28 →
  ∃ book : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)),
    book.card ≤ ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0 ∧
    ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      Valid (point p.1 p.2) →
      twiceArea (point p.1 p.2) = (if n=22 then 778 else 2*n^2-9*(n-1)) →
      ∃ q ∈ book, ∃ (g : Bool × Bool × Bool) (f : Equiv.Perm (Fin n)),
        ∀ i, let u j := symm n g.1 g.2.1 g.2.2 (point p.1 p.2 j)
             let v := point q.1 q.2
             (u i = v (f i) ∧ u (nextVertex i) = v (nextVertex (f i))) ∨
             (u i = v (nextVertex (f i)) ∧ u (nextVertex i) = v (f i))

/-- The outstanding lower certificates only run over orders 25 to 28.
Disjoint residue lists separate the true canonical keys; individual
bit exponents in the eight tests are always smaller than 61. -/
def H2 : Prop := ∀ n : ℕ, 25 ≤ n → n ≤ 28 →
  ∃ rows : List (List ℕ),
    ([6,3,3,6,19,36,61] : List ℕ).getD (n-22) 0 ≤ rows.length ∧
    rows.Pairwise (fun a b => ∀ x ∈ a, x ∉ b) ∧
    ∀ r ∈ rows, ∃ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = 2*n^2-9*(n-1) ∧
      ∀ t : Bool × Bool × Bool,
        let v i := symm n t.1 t.2.1 t.2.2 (point p.1 p.2 i)
        (∑ i : Fin n, 2^(ecode n (v i) (v (nextVertex i)) % 61)) % 2305843009213693951 ∈ r

theorem small_lower (n : ℕ) (lo : 22 ≤ n) (hi : n < 25) (keys : Finset ℕ)
    (includeKey : ∀ p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      Valid (point p.1 p.2) →
      twiceArea (point p.1 p.2) = (if n=22 then 778 else 2*n^2-9*(n-1)) →
      canonKey n p ∈ keys) :
    ([6,3,3,6,19,36,61]:List ℕ).getD (n-22) 0 ≤ keys.card := by
  have cases' : n=22 ∨ n=23 ∨ n=24 := by omega
  rcases cases' with rfl|rfl|rfl
  · exact lower_22 keys (fun p v a => includeKey p v (a.trans (by decide)))
  · exact lower_23 keys (fun p v a => includeKey p v (a.trans (by decide)))
  · exact lower_24 keys (fun p v a => includeKey p v (a.trans (by decide)))

theorem main : H1 → H2 → OMA.R_oeis_a288250_R1.H2 := by
  classical
  intro cover witnesses n lo hi
  simp only [← OMA.R_oeis_a288250_R1.valid_iff]
  let area := if n=22 then 778 else 2*n^2-9*(n-1)
  let keys := (Finset.univ.filter fun p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
    Valid (point p.1 p.2) ∧ twiceArea (point p.1 p.2) = area).image (canonKey n)
  change keys.card = _
  apply le_antisymm
  · obtain ⟨book,limit,all⟩ := cover n lo hi
    have sub : keys ⊆ book.image (canonKey n) := by
      intro k hk
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨_,v,a⟩ := Finset.mem_filter.mp hp
      obtain ⟨q,hq,g,f,hf⟩ := all p v a
      exact Finset.mem_image.mpr ⟨q,hq,(match_keys p q g f hf).symm⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans limit)
  · by_cases big : 25 ≤ n
    · obtain ⟨rows,needed,apart,hit⟩ := witnesses n big hi
      apply needed.trans (count_blocks 2305843009213693951 rows keys apart ?_)
      intro r hr
      obtain ⟨p,v,a,s⟩ := hit r hr
      have neq : n ≠ 22 := by omega
      exact ⟨canonKey n p,layer_mem p v (by simpa only [area,if_neg neq] using a),residue p r s⟩
    · exact small_lower n lo (by omega) keys (fun p hv ha => layer_mem (area:=area) p hv ha)

end OMA.R_oeis_a288250_R1_H2_R1
