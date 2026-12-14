import OMAStatements.S_mo_283093
open OMA.S_mo_283093

noncomputable def md (x y : Plane) : ℝ := inner ℝ x y
noncomputable def ms (x : Plane) : ℝ := ‖x‖ ^ 2
noncomputable def mp (u a x : Plane) : ℝ := dist x u ^ 2 - dist a u ^ 2

lemma md_comm (x y : Plane) : md x y = md y x := real_inner_comm _ _
@[simp] lemma md_self (x : Plane) : md x x = ms x := real_inner_self_eq_norm_sq _
@[simp] lemma md_add (x y z : Plane) : md (x+y) z = md x z + md y z := inner_add_left ..
@[simp] lemma md_sub (x y z : Plane) : md (x-y) z = md x z - md y z := inner_sub_left ..
@[simp] lemma md_smul (t : ℝ) (x y : Plane) : md (t • x) y = t * md x y := real_inner_smul_left ..
@[simp] lemma md_zero (x : Plane) : md 0 x = 0 := inner_zero_left _
@[simp] lemma md_addr (x y z : Plane) : md x (y+z) = md x y + md x z := inner_add_right ..
@[simp] lemma md_subr (x y z : Plane) : md x (y-z) = md x y - md x z := inner_sub_right ..
@[simp] lemma md_smulr (t : ℝ) (x y : Plane) : md x (t • y) = t * md x y := real_inner_smul_right ..
@[simp] lemma md_zeror (x : Plane) : md x 0 = 0 := inner_zero_right _
lemma ms_nonneg (x : Plane) : 0 ≤ ms x := sq_nonneg _
lemma ms_pos {x : Plane} (h : x ≠ 0) : 0 < ms x := pow_pos (norm_pos_iff.mpr h) _
lemma ms_sub (x y : Plane) : ms (x-y) = ms x - 2*md x y + ms y := norm_sub_sq_real _ _
lemma mp_formula (o u a x : Plane) :
    mp u a x = ms (x-o) - ms (a-o) - 2 * md (u-o) (x-a) := by
  have hx : x-u = (x-o)-(u-o) := by abel
  have ha : a-u = (a-o)-(u-o) := by abel
  simp only [mp, dist_eq_norm]
  change ms (x-u) - ms (a-u) = _
  rw [hx, ha, ms_sub (x-o) (u-o), ms_sub (a-o) (u-o)]
  rw [md_comm (x-o), md_comm (a-o)]
  simp only [md_subr]
  ring

lemma mp_nonneg {u a x : Plane} : 0 ≤ mp u a x ↔ dist a u ≤ dist x u := by
  unfold mp
  rw [sub_nonneg, sq_le_sq₀ dist_nonneg dist_nonneg]

lemma mp_eq_zero {u a x : Plane} : mp u a x = 0 ↔ dist x u = dist a u := by
  unfold mp
  constructor
  · intro h
    apply le_antisymm
    · exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
    · exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp (by linarith)
  · intro h
    rw [h, sub_self]

lemma mo_top (s : Affine.Simplex ℝ Plane 2) : affineSpan ℝ (Set.range s.points) = ⊤ := by
  have h : (affineSpan ℝ (Set.range s.points)).direction = ⊤ := by
    rw [direction_affineSpan]
    apply Submodule.eq_top_of_finrank_eq
    rw [s.independent.finrank_vectorSpan (n := 2) (by decide), finrank_euclideanSpace]
    decide
  apply top_unique
  intro x _
  have hp := subset_affineSpan ℝ (Set.range s.points) (Set.mem_range_self 0)
  have hv : x -ᵥ s.points 0 ∈ (affineSpan ℝ (Set.range s.points)).direction := by rw [h]; trivial
  simpa using AffineSubspace.vadd_mem_of_mem_direction hv hp

lemma mo_center (s : Affine.Simplex ℝ Plane 2) (u : Plane) (r : ℝ)
    (h : ∀ i, dist (s.points i) u = r) : u = s.circumcenter :=
  s.eq_circumcenter_of_dist_eq (by rw [mo_top]; trivial) h

lemma mo_triple {S : Set Plane} {a b c : Plane}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective ![a,b,c] ∧ Set.range ![a,b,c] ⊆ S := by
  constructor
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  · rw [Set.range_subset_iff]
    intro i
    fin_cases i <;> simpa

lemma mo_line {a b c v : Plane} (hv : v ≠ 0)
    (hb : md b v = md a v) (hc : md c v = md a v) :
    Collinear ℝ (Set.range ![a,b,c]) := by
  have coord (x y : Plane) : md x y = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 := by
    simp [md, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
  let w : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-v.ofLp 1, v.ofLp 0]
  have hw (i : Fin 2) : w.ofLp i = (![-v.ofLp 1, v.ofLp 0] : Fin 2 → ℝ) i :=
    rfl
  have aux (x : Plane) (hx : md x v = md a v) : ∃ t : ℝ, x = t • w +ᵥ a := by
    rw [coord, coord] at hx
    by_cases h : v.ofLp 0 = 0
    · have h' : v.ofLp 1 ≠ 0 := by
        intro e
        apply hv
        apply PiLp.ext
        intro i
        fin_cases i <;> assumption
      refine ⟨(x.ofLp 0 - a.ofLp 0) / (-v.ofLp 1), ?_⟩
      apply PiLp.ext
      intro i
      change x.ofLp i = _ * w.ofLp i + a.ofLp i
      fin_cases i <;> simp [hw, h]
      · field_simp
        <;> ring
      · rw [h] at hx
        have he : (x.ofLp 1 - a.ofLp 1) * v.ofLp 1 = 0 := by linarith
        exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right h')
    · refine ⟨(x.ofLp 1 - a.ofLp 1) / v.ofLp 0, ?_⟩
      apply PiLp.ext
      intro i
      change x.ofLp i = _ * w.ofLp i + a.ofLp i
      fin_cases i <;> simp [hw]
      · field_simp
        <;> linarith
      · field_simp
        <;> ring
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a,w,?_⟩
  rintro _ ⟨i,rfl⟩
  apply aux
  fin_cases i <;> simp_all

lemma mo_new {S : Set Plane} {a b c u : Plane}
    (hn : ∀ f : Fin 3 → Plane, Function.Injective f → Set.range f ⊆ S →
      ¬ Collinear ℝ (Set.range f))
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hu : ∀ x ∈ S, 0 ≤ mp u a x)
    (he : mp u a b = 0) (he' : mp u a c = 0) :
    u ∈ delaunayStep S ∧ u ∉ S := by
  obtain ⟨hi,hs⟩ := mo_triple ha hb hc hab hac hbc
  let s : Affine.Simplex ℝ Plane 2 :=
    ⟨![a,b,c], affineIndependent_iff_not_collinear.mpr (hn _ hi hs)⟩
  have hd (i : Fin 3) : dist (s.points i) u = dist a u := by
    fin_cases i
    · rfl
    · exact mp_eq_zero.mp he
    · exact mp_eq_zero.mp he'
  have hu' := mo_center s u _ hd
  refine ⟨Or.inr ⟨s,hs,Set.disjoint_left.mpr ?_,hu'⟩, ?_⟩
  · intro x hx hx'
    have hh := mp_nonneg.mp (hu x hx)
    have hr := s.dist_circumcenter_eq_circumradius 0
    change dist a s.circumcenter = _ at hr
    rw [← hu'] at hr
    exact (not_lt_of_ge hh) (by simpa only [Metric.mem_ball, ← hu', ← hr] using hx')
  · intro huS
    have hh := mp_nonneg.mp (hu u huS)
    rw [dist_self] at hh
    have h1 := dist_le_zero.mp hh
    have h2 := (mp_eq_zero.mp he).trans (dist_eq_zero.mpr h1)
    exact hab (h1.trans (dist_eq_zero.mp h2).symm)

lemma mo_finite {S : Set Plane} (h : S.Finite) : (delaunayStep S).Finite := by
  classical
  let T : Set (Affine.Simplex ℝ Plane 2) := {s | Set.range s.points ⊆ S}
  have ht : T.Finite := by
    apply Set.Finite.of_injOn (f := Affine.Simplex.points) (t := Set.univ.pi (fun _ : Fin 3 => S))
    · intro s hs
      exact Set.mem_univ_pi.mpr (Set.range_subset_iff.mp hs)
    · intro s _ t _ e
      exact Affine.Simplex.ext (congrFun e)
    · exact Set.Finite.pi (fun _ => h)
  apply h.union
  apply (ht.image (fun s => s.circumcenter)).subset
  rintro u ⟨s,hs,_,rfl⟩
  exact ⟨s,hs,rfl⟩

lemma mo_cut {S : Set Plane} (hf : S.Finite) {a b u v : Plane}
    (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S)
    (hn : ∀ f : Fin 3 → Plane, Function.Injective f → Set.range f ⊆ S →
      ¬ Collinear ℝ (Set.range f))
    (hu : ∀ x ∈ S, 0 ≤ mp u a x) (hue : mp u a b = 0) (hve : mp v a b = 0)
    (hv : ∃ x ∈ S, mp v a x < 0) :
    ∃ z, z ∈ delaunayStep S ∧ z ∉ S ∧ mp z a b = 0 := by
  classical
  let T := hf.toFinset.filter (fun x => mp v a x < 0)
  let r (x : Plane) := mp u a x / (mp u a x - mp v a x)
  obtain ⟨x,hx,hx'⟩ := hv
  obtain ⟨c,hc,hmin⟩ := Finset.exists_min_image T r
    ⟨x,Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hx,hx'⟩⟩
  have hcS := hf.mem_toFinset.mp (Finset.mem_filter.mp hc).1
  have hcV := (Finset.mem_filter.mp hc).2
  have hcd : 0 < mp u a c - mp v a c := by linarith [hu c hcS]
  have hr0 : 0 ≤ r c := div_nonneg (hu c hcS) hcd.le
  have hr1 : r c ≤ 1 := (div_le_iff₀ hcd).mpr (by linarith)
  let z := u + r c • (v-u)
  have hz (y : Plane) : mp z a y = mp u a y - r c * (mp u a y - mp v a y) := by
    rw [mp_formula a z, mp_formula a u, mp_formula a v]
    simp only [z, md_sub, md_add, md_smul]
    ring
  have hze : mp z a b = 0 := by rw [hz,hue,hve]; ring
  have hzc : mp z a c = 0 := by
    rw [hz]
    have he := (div_mul_cancel₀ (mp u a c) hcd.ne')
    change r c * (mp u a c - mp v a c) = _ at he
    linarith
  have hzS (y : Plane) (hy : y ∈ S) : 0 ≤ mp z a y := by
    rw [hz]
    by_cases h : mp v a y < 0
    · have hd : 0 < mp u a y - mp v a y := by linarith [hu y hy]
      have h' := (le_div_iff₀ hd).mp (hmin y (Finset.mem_filter.mpr ⟨hf.mem_toFinset.mpr hy,h⟩))
      linarith
    · have hh := mul_nonneg (sub_nonneg.mpr hr1) (hu y hy)
      have hh' := mul_nonneg hr0 (le_of_not_gt h)
      linarith
  have hac : a ≠ c := by
    intro e
    subst c
    exact (lt_irrefl 0) (by simpa [mp] using hcV)
  have hbc : b ≠ c := by
    intro e
    subst c
    linarith
  obtain ⟨h1,h2⟩ := mo_new hn ha hb hcS hab hac hbc hzS hze hzc
  exact ⟨z,h1,h2,hze⟩

lemma mo_bisector {a b x y z : Plane} (hab : a ≠ b)
    (hx : mp x a b = 0) (hy : mp y a b = 0) (hz : mp z a b = 0) :
    Collinear ℝ (Set.range ![x,y,z]) := by
  apply mo_line (v := b-a) (sub_ne_zero.mpr hab.symm)
  · rw [mp_formula a] at hx hy
    simp only [md_sub] at hx hy
    linarith
  · rw [mp_formula a] at hx hz
    simp only [md_sub] at hx hz
    linarith

lemma mo_same {p : Fin 3 → Plane} {o : Plane} {r : ℝ}
    (ho : ∀ i, dist (p i) o = r) :
    delaunayStep (Set.range p) ⊆ insert o (Set.range p) := by
  intro x hx
  rcases hx with hx | ⟨s,hs,_,rfl⟩
  · exact Or.inr hx
  · apply Or.inl
    symm
    apply mo_center s o r
    intro i
    obtain ⟨j,hj⟩ := hs (Set.mem_range_self i)
    rw [← hj, ho]

lemma mo_first {p : Fin 3 → Plane} (hp : AffineIndependent ℝ p) :
    let s : Affine.Simplex ℝ Plane 2 := ⟨p,hp⟩
    delaunayStep (Set.range p) = insert s.circumcenter (Set.range p) := by
  intro s
  apply Set.Subset.antisymm
  · apply mo_same
    exact s.dist_circumcenter_eq_circumradius
  · intro x hx
    rcases hx with rfl | hx
    · refine Or.inr ⟨s, fun _ h => h, Set.disjoint_left.mpr ?_, rfl⟩
      rintro _ ⟨i,rfl⟩ h
      rw [Metric.mem_ball, s.dist_circumcenter_eq_circumradius] at h
      exact (lt_irrefl _) h
    · exact Or.inl hx

lemma mo_second {p : Fin 3 → Plane} {o : Plane} {R : ℝ}
    (ho : ∀ i, dist (p i) o = R)
    {x : Plane} (hx : x ∈ delaunayStep (insert o (Set.range p))) :
    x ∈ insert o (Set.range p) ∨
      (∀ i, 2 * md (x-o) (p i-o) ≤ R^2) ∧
      ∃ i j : Fin 3, i ≠ j ∧
        2 * md (x-o) (p i-o) = R^2 ∧ 2 * md (x-o) (p j-o) = R^2 := by
  rcases hx with hx | ⟨s,hs,he,rfl⟩
  · exact Or.inl hx
  let x := s.circumcenter
  by_cases h : ∃ k, s.points k = o
  · obtain ⟨k,hk⟩ := h
    have hr : dist o x = s.circumradius := hk ▸ s.dist_circumcenter_eq_circumradius k
    have hn (i : Fin 3) : ms (p i-o) = R^2 := by
      rw [ms, ← dist_eq_norm, ho]
    have hpow (i : Fin 3) : mp x o (p i) = R^2 - 2*md (x-o) (p i-o) := by
      rw [mp_formula o, hn]
      simp [ms]
    have hfind (l : Fin 3) (hl : l ≠ k) : ∃ i, p i = s.points l := by
      rcases hs (Set.mem_range_self l) with hl' | hl'
      · exact False.elim (hl (s.independent.injective (hl'.trans hk.symm)))
      · exact hl'
    have hpair : ∃ l m : Fin 3, l ≠ k ∧ m ≠ k ∧ l ≠ m := by
      fin_cases k
      · exact ⟨1,2,by decide,by decide,by decide⟩
      · exact ⟨0,2,by decide,by decide,by decide⟩
      · exact ⟨0,1,by decide,by decide,by decide⟩
    obtain ⟨l,m,hl,hm,hlm⟩ := hpair
    obtain ⟨i,hi⟩ := hfind l hl
    obtain ⟨j,hj⟩ := hfind m hm
    have hit (i : Fin 3) (l : Fin 3) (h : p i = s.points l) :
        2*md (x-o) (p i-o) = R^2 := by
      have hh : mp x o (p i) = 0 := mp_eq_zero.mpr (by rw [h, hr]; exact s.dist_circumcenter_eq_circumradius l)
      linarith [hpow i]
    refine Or.inr ⟨?_,i,j,?_,hit i l hi,hit j m hj⟩
    · intro i
      have hh : 0 ≤ mp x o (p i) := mp_nonneg.mpr (by
        rw [hr]
        exact le_of_not_gt (fun h => Set.disjoint_left.mp he (Or.inr (Set.mem_range_self i)) (Metric.mem_ball.mpr h)))
      linarith [hpow i]
    · intro h
      subst j
      exact hlm (s.independent.injective (hi.symm.trans hj))
  · apply Or.inl
    apply Or.inl
    symm
    apply mo_center s o R
    intro i
    rcases hs (Set.mem_range_self i) with h' | ⟨j,hj⟩
    · exact (h ⟨i,h'⟩).elim
    · rw [← hj, ho]

lemma mo_power (o x y : Plane) :
    mp (o+x) o (o+y) = ms y - 2*md x y := by
  rw [mp_formula o]
  have hx : o+x-o = x := by abel
  have hy : o+y-o = y := by abel
  rw [hx,hy,sub_self]
  simp [ms]

lemma mo_pair {p : Fin 3 → Plane} {o : Plane} {R : ℝ}
    (ho : ∀ i, dist (p i) o = R)
    (hn : ∀ f : Fin 3 → Plane, Function.Injective f →
      Set.range f ⊆ insert o (Set.range p) → ¬ Collinear ℝ (Set.range f))
    {i j : Fin 3} (hij : p i ≠ p j) (hi : o ≠ p i) (hj : o ≠ p j)
    {y : Plane} (hy : ∀ k, 2*md y (p k-o) ≤ R^2)
    (hyi : 2*md y (p i-o) = R^2) (hyj : 2*md y (p j-o) = R^2) :
    o+y ∈ delaunayStep (insert o (Set.range p)) ∧ o+y ∉ insert o (Set.range p) := by
  have hp (k : Fin 3) : mp (o+y) o (p k) = R^2 - 2*md y (p k-o) := by
    conv_lhs => rw [show p k = o+(p k-o) by abel]
    rw [mo_power, ms, ← dist_eq_norm, ho]
  apply mo_new hn (Set.mem_insert _ _) (Or.inr (Set.mem_range_self i))
    (Or.inr (Set.mem_range_self j)) hi hj hij
  · intro w hw
    rcases hw with rfl | ⟨k,rfl⟩
    · simp [mp]
    · rw [hp]
      linarith [hy k]
  · linarith [hp i]
  · linarith [hp j]

lemma mo_ms_add (x y : Plane) : ms (x+y) = ms x + 2*md x y + ms y := by
  calc
    ms (x+y) = md (x+y) (x+y) := (md_self _).symm
    _ = _ := by
      rw [md_add,md_addr,md_addr,md_self,md_self,md_comm y x]
      ring

lemma mo_dot_lt {a b : Plane} {r : ℝ} (ha : ms a = r) (hb : ms b = r)
    (h : a ≠ b) : md a b < r := by
  have hh := ms_pos (sub_ne_zero.mpr h)
  rw [ms_sub, ha, hb] at hh
  linarith

lemma mo_pair_vector {a b : Plane} {r : ℝ}
    (ha : ms a = r) (hb : ms b = r) (hab : a+b ≠ 0) :
    let t := r / (2*(r+md a b))
    0 < r+md a b ∧
    2*md (t • (a+b)) a = r ∧ 2*md (t • (a+b)) b = r := by
  intro t
  have h := ms_pos hab
  rw [mo_ms_add,ha,hb] at h
  have hd : 0 < r+md a b := by linarith
  refine ⟨hd, ?_, ?_⟩
  · simp only [md_smul,md_add,md_self,ha,md_comm b a,t]
    field_simp
    <;> ring
  · simp only [md_smul,md_add,md_self,hb,t]
    field_simp
    <;> ring

lemma mo_ray {S : Set Plane} (hf : S.Finite) {o a b d : Plane}
    (ha : a ∈ S) (he : mp o a b = 0) (hd : md d (b-a) = 0)
    (hs : ∀ x ∈ S, x ≠ a → x ≠ b → md d (x-a) < 0) :
    ∃ u, (∀ x ∈ S, 0 ≤ mp u a x) ∧ mp u a b = 0 := by
  classical
  let f (x : Plane) := -mp o a x / (-2 * md d (x-a))
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image hf.toFinset f ⟨a,hf.mem_toFinset.mpr ha⟩
  let u := o + f x • d
  have hh (y : Plane) : mp u a y = mp o a y - 2*f x*md d (y-a) := by
    rw [mp_formula o u, mp_formula o o]
    have h : u-o = f x • d := by dsimp [u]; abel
    simp [h]
    ring
  have hb : mp u a b = 0 := by rw [hh,he,hd]; ring
  refine ⟨u,?_,hb⟩
  intro y hy
  by_cases hya : y = a
  · simp [hya,mp]
  by_cases hyb : y = b
  · simp [hyb,hb]
  have hpos : 0 < -2 * md d (y-a) := by linarith [hs y hy hya hyb]
  have h := (div_le_iff₀ hpos).mp (hmax y (hf.mem_toFinset.mpr hy))
  rw [hh]
  linarith

set_option maxHeartbeats 1500000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_283093.main) := by
  classical
  rintro ⟨p,hp,H⟩
  have hn (n : ℕ) (f : Fin 3 → Plane) (hi : Function.Injective f)
      (hs : Set.range f ⊆ sitesAfter (Set.range p) n) :
      ¬ Collinear ℝ (Set.range f) := fun hc => H (Or.inl ⟨n,f,hi,hs,hc⟩)
  let s : Affine.Simplex ℝ Plane 2 := ⟨p,hp⟩
  let o := s.circumcenter
  let R := s.circumradius
  let r := R^2
  let a (i : Fin 3) := p i-o
  let S : Set Plane := insert o (Set.range p)
  let T := delaunayStep S
  have hs : sitesAfter (Set.range p) 1 = S := mo_first hp
  have ht : sitesAfter (Set.range p) 2 = T := by
    change delaunayStep (sitesAfter (Set.range p) 1) = _
    rw [hs]
  have ht' : sitesAfter (Set.range p) 3 = delaunayStep T := by
    change delaunayStep (sitesAfter (Set.range p) 2) = _
    rw [ht]
  have hNS : ∀ f : Fin 3 → Plane, Function.Injective f → Set.range f ⊆ S →
      ¬ Collinear ℝ (Set.range f) := by rw [← hs]; exact hn 1
  have hNT : ∀ f : Fin 3 → Plane, Function.Injective f → Set.range f ⊆ T →
      ¬ Collinear ℝ (Set.range f) := by rw [← ht]; exact hn 2
  have hR : 0 < R := s.circumradius_pos
  have hr : 0 < r := sq_pos_of_pos hR
  have ho (i : Fin 3) : dist (p i) o = R := s.dist_circumcenter_eq_circumradius i
  have ha (i : Fin 3) : ms (a i) = r := by
    change ‖p i-o‖ ^ 2 = r
    rw [← dist_eq_norm,ho]
  have hpo (i : Fin 3) : o ≠ p i := by
    intro h
    have hh := ho i
    rw [← h,dist_self] at hh
    linarith
  have hoS : o ∈ S := Set.mem_insert _ _
  have hpS (i : Fin 3) : p i ∈ S := Or.inr (Set.mem_range_self i)
  have hoT : o ∈ T := Or.inl hoS
  have hpT (i : Fin 3) : p i ∈ T := Or.inl (hpS i)
  have hf : T.Finite := mo_finite ((Set.finite_range p).insert o)
  have hadd (i j : Fin 3) (hij : i ≠ j) : a i+a j ≠ 0 := by
    intro he
    obtain ⟨hin,hsub⟩ := mo_triple hoS (hpS i) (hpS j) (hpo i) (hpo j)
      (fun h => hij (hp.injective h))
    apply hNS _ hin hsub
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨o,a i,?_⟩
    rintro _ ⟨k,rfl⟩
    have hh : p j = (-1 : ℝ) • a i +ᵥ o := by
      calc
        p j = a j + o := by dsimp [a]; abel
        _ = _ := by rw [eq_neg_of_add_eq_zero_right he]; simp [vadd_eq_add]
    fin_cases k
    · exact ⟨0,by simp⟩
    · exact ⟨1,by simp [a,vadd_eq_add] <;> abel⟩
    · exact ⟨-1,hh⟩
  have hlt (i j : Fin 3) (hij : i ≠ j) : md (a i) (a j) < r :=
    mo_dot_lt (ha i) (ha j) (by intro h; exact hij (hp.injective (sub_left_inj.mp h)))
  let t (i j : Fin 3) := r / (2*(r+md (a i) (a j)))
  let y (i j : Fin 3) := t i j • (a i+a j)
  have hvec (i j : Fin 3) (hij : i ≠ j) :
      0 < r+md (a i) (a j) ∧ 2*md (y i j) (a i) = r ∧ 2*md (y i j) (a j) = r :=
    mo_pair_vector (ha i) (ha j) (hadd i j hij)
  have hpair (i j : Fin 3) (hij : i ≠ j)
      (hother : ∀ k, k ≠ i → k ≠ j →
        md (a i) (a k) + md (a j) (a k) ≤ r+md (a i) (a j)) :
      o+y i j ∈ T ∧ o+y i j ∉ S := by
    obtain ⟨hd,hi,hj⟩ := hvec i j hij
    apply mo_pair ho hNS (fun e => hij (hp.injective e)) (hpo i) (hpo j) _ hi hj
    intro k
    by_cases hki : k = i
    · subst k
      exact hi.le
    by_cases hkj : k = j
    · subst k
      exact hj.le
    have ht0 : 0 ≤ t i j := div_nonneg hr.le (by linarith)
    have hmul := mul_le_mul_of_nonneg_left (hother k hki hkj) ht0
    simp only [y,md_smul,md_add]
    have he : 2 * t i j * (r+md (a i) (a j)) = r := by
      dsimp [t]
      field_simp
      <;> ring
    change 2 * (t i j * (md (a i) (a k) + md (a j) (a k))) ≤ r
    linarith
  have hpow (z : Plane) (i : Fin 3) : mp (o+z) o (p i) = r-2*md z (a i) := by
    conv_lhs => rw [show p i = o+a i by dsimp [a]; abel]
    rw [mo_power,ha]
  have hbis (z : Plane) (i j : Fin 3) :
      mp z (p i) (p j) = -2 * md (z-o) (p j-p i) := by
    rw [mp_formula o]
    change ms (a j) - ms (a i) - _ = _
    rw [ha,ha]
    ring
  by_cases hneg : ∀ i j : Fin 3, i ≠ j → md (a i) (a j) < 0
  · have hy (i j : Fin 3) (hij : i ≠ j) : o+y i j ∈ T ∧ o+y i j ∉ S := by
      apply hpair i j hij
      intro k hki hkj
      linarith [hneg i k hki.symm,hneg j k hkj.symm,(hvec i j hij).1]
    let m := o + (1/2 : ℝ) • a 0
    let u := o + y 0 1
    let v := o + y 0 2
    have hu := hy 0 1 (by decide)
    have hv := hy 0 2 (by decide)
    have h01 := hvec 0 1 (by decide)
    have h02 := hvec 0 2 (by decide)
    have hue : mp u o (p 0) = 0 := by dsimp only [u]; rw [hpow,h01.2.1,sub_self]
    have hve : mp v o (p 0) = 0 := by dsimp only [v]; rw [hpow,h02.2.1,sub_self]
    have huv : u ≠ v := by
      intro eq
      have h1 : mp u o (p 1) = 0 := by dsimp only [u]; rw [hpow,h01.2.2,sub_self]
      have h2 : mp u o (p 2) = 0 := by rw [eq]; dsimp only [v]; rw [hpow,h02.2.2,sub_self]
      have huc : u = o := mo_center s u (dist o u) (by
        intro i
        fin_cases i
        · exact mp_eq_zero.mp hue
        · exact mp_eq_zero.mp h1
        · exact mp_eq_zero.mp h2)
      apply hu.2
      change u ∈ S
      rw [huc]
      exact hoS
    have hm (x : Plane) : mp m o x = ms (x-o) - md (a 0) (x-o) := by
      conv_lhs => rw [show x = o+(x-o) by abel]
      dsimp only [m]
      rw [mo_power,md_smul]
      ring
    have hme : mp m o (p 0) = 0 := by rw [hm,md_self,sub_self]
    have hmT (x : Plane) (hx : x ∈ T) : 0 ≤ mp m o x := by
      rw [hm]
      rcases mo_second ho hx with hx' | ⟨hb,i,j,hij,hi,hj⟩
      · rcases hx' with rfl | ⟨k,rfl⟩
        · simp [ms]
        · change 0 ≤ ms (a k) - md (a 0) (a k)
          rw [ha]
          by_cases h : k = 0
          · simp [h,ha]
          · linarith [hneg 0 k (Ne.symm h)]
      · have hh := ms_nonneg ((x-o) - (1/2 : ℝ) • (a i+a j))
        rw [ms_sub] at hh
        have hsq : ms ((1/2 : ℝ) • (a i+a j)) = (r+md (a i) (a j))/2 := by
          rw [← md_self ((1/2 : ℝ) • (a i+a j)),md_smul,md_smulr,md_self,mo_ms_add,ha,ha]
          ring
        rw [hsq,md_smulr,md_addr] at hh
        change 2*md (x-o) (a i) = r at hi
        change 2*md (x-o) (a j) = r at hj
        have hh' := hb 0
        change 2*md (x-o) (a 0) ≤ r at hh'
        rw [md_comm (a 0)]
        linarith [hneg i j hij]
    have hubad : ∃ x ∈ T, mp u o x < 0 := by
      refine ⟨u,hu.1,?_⟩
      have hh : dist o u ≠ 0 := by
        intro h
        apply hu.2
        change u ∈ S
        rw [← dist_eq_zero.mp h]
        exact hoS
      simp only [mp,dist_self,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub,neg_lt_zero]
      exact pow_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hh)) 2
    obtain ⟨z,hz,hz',hze⟩ := mo_cut hf (hpo 0) hoT (hpT 0) hNT hmT hme hue hubad
    obtain ⟨hin,hsub⟩ := mo_triple (Or.inl hu.1 : u ∈ delaunayStep T)
      (Or.inl hv.1 : v ∈ delaunayStep T) hz huv
      (fun h => hz' (h ▸ hu.1)) (fun h => hz' (h ▸ hv.1))
    exact hn 3 _ hin (ht'.symm ▸ hsub) (mo_bisector (hpo 0) hue hve hze)
  · push_neg at hneg
    obtain ⟨i₀,j₀,hij₀,hij₀'⟩ := hneg
    let F := (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun ij => ij.1 ≠ ij.2)
    obtain ⟨⟨i,j⟩,hij',hmax⟩ := Finset.exists_max_image F
      (fun ij => md (a ij.1) (a ij.2)) ⟨(i₀,j₀),by simp [F,hij₀]⟩
    have hij := (Finset.mem_filter.mp hij').2
    let d := md (a i) (a j)
    have hd0 : 0 ≤ d := hij₀'.trans (hmax (i₀,j₀) (by simp [F,hij₀]))
    have hdlt : d < r := hlt i j hij
    have hbound (k l : Fin 3) (hkl : k ≠ l) : md (a k) (a l) ≤ d :=
      hmax (k,l) (by simp [F,hkl])
    let u := o + y i j
    have hu : u ∈ T ∧ u ∉ S := by
      apply hpair i j hij
      intro k hki hkj
      linarith [hbound i k hki.symm,hbound j k hkj.symm]
    have hue : mp u (p i) (p j) = 0 := by
      have hi := hpow (y i j) i
      have hj := hpow (y i j) j
      have h := hvec i j hij
      change mp u o (p i) = _ at hi
      change mp u o (p j) = _ at hj
      unfold mp at hi hj ⊢
      linarith
    have hoe : mp o (p i) (p j) = 0 := mp_eq_zero.mpr ((ho j).trans (ho i).symm)
    have hpij : p i ≠ p j := fun e => hij (hp.injective e)
    by_cases hd : d = 0
    · have hdo : a i+a j ≠ 0 := hadd i j hij
      have huv : Collinear ℝ (Set.range ![p i,p j,u]) := by
        apply mo_line (v := a i+a j) hdo
        · have e₁ : p j = o+a j := by dsimp [a]; abel
          have e₂ : p i = o+a i := by dsimp [a]; abel
          rw [e₁,e₂]
          simp only [md_add,md_addr,md_self,ha]
          rw [md_comm (a j) (a i)]
          ring
        · have e₂ : p i = o+a i := by dsimp [a]; abel
          dsimp only [u]
          rw [e₂]
          simp only [md_add,md_addr,md_self,ha]
          have hv := hvec i j hij
          linarith [hv.2.1,hv.2.2]
      obtain ⟨hin,hsub⟩ := mo_triple (hpT i) (hpT j) hu.1 hpij
        (fun e => hu.2 (e ▸ hpS i)) (fun e => hu.2 (e ▸ hpS j))
      exact hNT _ hin hsub huv
    · have hdpos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd)
      let w := a i+a j
      have horth : md w (p j-p i) = 0 := by
        have e : p j-p i = a j-a i := by dsimp [a]; abel
        rw [e]
        simp only [w,md_add,md_subr,md_self,ha]
        rw [md_comm (a j) (a i)]
        ring
      have hsupport (x : Plane) (hx : x ∈ T) (hxi : x ≠ p i) (hxj : x ≠ p j) :
          md w (x-p i) < 0 := by
        have e : x-p i = (x-o)-a i := by dsimp [a]; abel
        rw [e,md_subr]
        have e' : md w (a i) = r+d := by
          simp only [w,md_add,md_self,ha,md_comm (a j) (a i),d]
        rw [e']
        rcases mo_second ho hx with hx' | ⟨hb,_,_,_,_,_⟩
        · rcases hx' with rfl | ⟨k,rfl⟩
          · simp only [sub_self,md_zeror]
            linarith
          · change md (a i+a j) (a k) - (r+d) < 0
            rw [md_add]
            have hki : k ≠ i := fun e => hxi (congrArg p e)
            have hkj : k ≠ j := fun e => hxj (congrArg p e)
            linarith [hbound i k hki.symm,hbound j k hkj.symm]
        · have hi := hb i
          have hj := hb j
          change 2*md (x-o) (a i) ≤ r at hi
          change 2*md (x-o) (a j) ≤ r at hj
          rw [md_comm w, show w = a i+a j from rfl,md_addr]
          linarith
      obtain ⟨m,hm,hme⟩ := mo_ray hf (hpT i) hoe horth hsupport
      have hubad : ∃ x ∈ T, mp u (p i) x < 0 := by
        refine ⟨u,hu.1,?_⟩
        have hh : dist (p i) u ≠ 0 := by
          intro h
          apply hu.2
          change u ∈ S
          rw [← dist_eq_zero.mp h]
          exact hpS i
        simp only [mp,dist_self,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_sub,neg_lt_zero]
        exact pow_pos (lt_of_le_of_ne dist_nonneg (Ne.symm hh)) 2
      obtain ⟨z,hz,hz',hze⟩ := mo_cut hf hpij (hpT i) (hpT j) hNT hm hme hue hubad
      obtain ⟨hin,hsub⟩ := mo_triple (Or.inl hoT : o ∈ delaunayStep T)
        (Or.inl hu.1 : u ∈ delaunayStep T) hz
        (fun h => hu.2 (h ▸ hoS)) (fun h => hz' (h ▸ hoT)) (fun h => hz' (h ▸ hu.1))
      exact hn 3 _ hin (ht'.symm ▸ hsub) (mo_bisector hpij hoe hue hze)
