import OMAStatements.S_mo_485305

noncomputable section

namespace Pillow

open Set Function Metric Filter Topology NormedSpace

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Sph := ↥(sphere (0 : V) 1)
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Lift := ℝ × ℝ

/- The surface z² = (1 - x²)(1 - y²) over the closed unit square
   meets each ray from the origin exactly once. -/

def Shell (v : V) : Prop :=
  (v 0)^2 ≤ 1 ∧ (v 1)^2 ≤ 1 ∧
    (v 2)^2 = (1 - (v 0)^2) * (1 - (v 1)^2)

lemma shell_ne {v : V} (h : Shell v) : v ≠ 0 := by
  rintro rfl
  simp [Shell] at h

lemma ray_bound {x r : ℝ} (hr : 1 < r) (h : (r * x)^2 ≤ 1) : x^2 < 1 := by
  rw [mul_pow] at h
  by_contra! hx
  have hr' : 1 < r^2 := by nlinarith
  nlinarith

lemma shell_scale {u : V} {r : ℝ} (hu : Shell u) (hv : Shell (r • u)) : r ≤ 1 := by
  rcases hu with ⟨_, _, hu⟩
  simp only [Shell, PiLp.smul_apply, smul_eq_mul] at hv
  obtain ⟨h0, h1, h2⟩ := hv
  by_contra! hr
  have hr' : 1 < r^2 := by nlinarith
  have hpos : 0 < (u 2)^2 := hu.symm ▸
    mul_pos (sub_pos.mpr (ray_bound hr h0)) (sub_pos.mpr (ray_bound hr h1))
  have le (x : ℝ) : 1 - (r * x)^2 ≤ 1 - x^2 := by
    rw [mul_pow]
    nlinarith [sq_nonneg x]
  have hb := mul_le_mul (le (u 0)) (le (u 1)) (sub_nonneg.mpr h1)
    (sub_nonneg.mpr (ray_bound hr h0).le)
  rw [← h2, ← hu, mul_pow] at hb
  nlinarith

lemma shell_norm_le {u v : V} (hu : Shell u) (hv : Shell v)
    (h : NormedSpace.normalize u = NormedSpace.normalize v) : ‖u‖ ≤ ‖v‖ := by
  apply (div_le_one (norm_pos_iff.mpr (shell_ne hv))).mp
  apply shell_scale hv
  rw [div_eq_mul_inv, mul_smul]
  change Shell (‖u‖ • NormedSpace.normalize v)
  rw [← h, norm_smul_normalize]
  exact hu

lemma shell_unique {u v : V} (hu : Shell u) (hv : Shell v)
    (h : NormedSpace.normalize u = NormedSpace.normalize v) : u = v := by
  have he := le_antisymm (shell_norm_le hu hv h) (shell_norm_le hv hu h.symm)
  calc
    u = ‖u‖ • NormedSpace.normalize u := (norm_smul_normalize u).symm
    _ = v := by rw [he, h, norm_smul_normalize]

def gauge (x y z : ℝ) : ℝ :=
  min (min (1 - x^2) (1 - y^2)) ((1 - x^2) * (1 - y^2) - z^2)

lemma gauge_zero {x y z : ℝ} (h : gauge x y z = 0) :
    x^2 ≤ 1 ∧ y^2 ≤ 1 ∧ z^2 = (1 - x^2) * (1 - y^2) := by
  unfold gauge at h
  obtain ⟨⟨hx, hy⟩, hz⟩ := le_min_iff.mp h.ge |>.imp_left le_min_iff.mp
  refine ⟨by linarith, by linarith, le_antisymm (by linarith) ?_⟩
  rcases min_le_iff.mp h.le with ha | ha
  · rcases min_le_iff.mp ha with hx' | hy'
    · rw [le_antisymm hx' hx, zero_mul]
      exact sq_nonneg _
    · rw [le_antisymm hy' hy, mul_zero]
      exact sq_nonneg _
  · linarith

lemma gauge_far {x y z : ℝ} (h : x^2 + y^2 + z^2 = 1) :
    gauge (2*x) (2*y) (2*z) ≤ 0 := by
  unfold gauge
  by_contra! ha
  rw [lt_min_iff, lt_min_iff] at ha
  obtain ⟨⟨hx, hy⟩, hz⟩ := ha
  have hle : (1 - (2*x)^2) * (1 - (2*y)^2) ≤ (1:ℝ) * 1 :=
    mul_le_mul (sub_le_self _ (sq_nonneg _)) (sub_le_self _ (sq_nonneg _)) hy.le zero_le_one
  nlinarith

lemma ray_exists (w : Sph) : ∃ r : ℝ, 0 < r ∧ Shell (r • (w : V)) := by
  let v : V := w
  have hn : ‖v‖ = 1 := norm_eq_of_mem_sphere w
  have he : (v 0)^2 + (v 1)^2 + (v 2)^2 = 1 := by
    have ht := EuclideanSpace.norm_sq_eq v
    rw [hn] at ht
    simpa [Fin.sum_univ_succ, Real.norm_eq_abs, sq_abs, add_assoc] using ht.symm
  let f : ℝ → ℝ := fun r => gauge (r * v 0) (r * v 1) (r * v 2)
  have fc : Continuous f := by unfold f gauge; fun_prop
  have hf : f 0 = 1 := by norm_num [f, gauge]
  obtain ⟨r, hr, h⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 2 by norm_num)
    fc.continuousOn (show (0:ℝ) ∈ Icc (f 2) (f 0) from ⟨gauge_far he, by rw [hf]; norm_num⟩)
  refine ⟨r, lt_of_le_of_ne hr.1 ?_, gauge_zero h⟩
  rintro rfl
  linarith

/- A period-one parametrization of the two faces. -/

def c (x : ℝ) := Real.cos (x * (2 * Real.pi))
def s (x : ℝ) := Real.sin (x * (2 * Real.pi))

lemma circ (x : ℝ) : s x ^ 2 = 1 - c x ^ 2 := by
  unfold s c
  linarith [Real.sin_sq_add_cos_sq (x * (2 * Real.pi))]

lemma cos_hit {a : ℝ} (ha : a^2 ≤ 1) : ∃ x, c x = a := by
  obtain ⟨hl, hr⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one a).mp ha)
  refine ⟨Real.arccos a / (2 * Real.pi), ?_⟩
  rw [c, div_mul_cancel₀ _ (by positivity), Real.cos_arccos hl hr]

lemma c_neg (x : ℝ) : c (-x) = c x := by simp [c]
lemma s_neg (x : ℝ) : s (-x) = -s x := by simp [s]

def raw (p : Lift) : V := WithLp.toLp 2 ![c p.1, c p.2, s p.1 * s p.2]

lemma raw_eq {p : Lift} {v : V} (h0 : c p.1 = v 0) (h1 : c p.2 = v 1)
    (h2 : s p.1 * s p.2 = v 2) : raw p = v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma raw_shell (p : Lift) : Shell (raw p) := by
  refine ⟨Real.cos_sq_le_one _, Real.cos_sq_le_one _, ?_⟩
  change (s p.1 * s p.2)^2 = (1 - c p.1 ^ 2) * (1 - c p.2 ^ 2)
  rw [mul_pow, circ, circ]

lemma raw_hit {v : V} (h : Shell v) : ∃ p, raw p = v := by
  obtain ⟨x, hx⟩ := cos_hit h.1
  obtain ⟨y, hy⟩ := cos_hit h.2.1
  have he : (s x * s y)^2 = (v 2)^2 := by
    rw [mul_pow, circ, circ, hx, hy, h.2.2]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with hp | hn
  · exact ⟨(x,y), raw_eq hx hy hp⟩
  · refine ⟨(-x,y), raw_eq ((c_neg x).trans hx) hy ?_⟩
    change s (-x) * s y = v 2
    rw [s_neg, neg_mul, hn, neg_neg]

lemma raw_cont : Continuous raw := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp ?_
  apply continuous_pi
  intro i
  fin_cases i <;> simp [c, s] <;> fun_prop

def q (p : Lift) : Sph :=
  ⟨NormedSpace.normalize (raw p), by
    rw [mem_sphere, dist_zero_right]
    exact norm_normalize (shell_ne (raw_shell p))⟩

lemma q_cont : Continuous q := by
  have hinv : Continuous (fun p => ‖raw p‖⁻¹) :=
    raw_cont.norm.inv₀ (fun p => norm_ne_zero_iff.mpr (shell_ne (raw_shell p)))
  exact (hinv.smul raw_cont).subtype_mk _

lemma q_surj : Surjective q := by
  intro w
  obtain ⟨r, hr, hv⟩ := ray_exists w
  obtain ⟨p, hp⟩ := raw_hit hv
  refine ⟨p, Subtype.ext ?_⟩
  change NormedSpace.normalize (raw p) = (w : V)
  rw [hp, normalize_smul_of_pos hr, normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere w)]

lemma q_eq_raw {p u : Lift} (h : q p = q u) : raw p = raw u :=
  shell_unique (raw_shell p) (raw_shell u) (congrArg Subtype.val h)

/- Fibers consist exactly of integer shifts, with an optional simultaneous
   reversal of both coordinates. -/

def shift (p : Lift) (m n : ℤ) : Lift := (p.1 + m, p.2 + n)

lemma c_add (x : ℝ) (m : ℤ) : c (x + m) = c x := by
  unfold c
  rw [add_mul, Real.cos_add_int_mul_two_pi]

lemma s_add (x : ℝ) (m : ℤ) : s (x + m) = s x := by
  unfold s
  rw [add_mul, Real.sin_add_int_mul_two_pi]

lemma q_shift (p : Lift) (m n : ℤ) : q (shift p m n) = q p := by
  have he : raw (shift p m n) = raw p := by simp [raw, shift, c_add, s_add]
  exact Subtype.ext (congrArg NormedSpace.normalize he)

lemma q_neg (p : Lift) : q (-p) = q p := by
  have he : raw (-p) = raw p := by simp [raw, c_neg, s_neg]
  exact Subtype.ext (congrArg NormedSpace.normalize he)

lemma angle_eq {x y : ℝ} (hc : c x = c y) (hs : s x = s y) :
    ∃ m : ℤ, x = y + m := by
  have h : c (x-y) = 1 := by
    unfold c s at *
    rw [sub_mul, Real.cos_sub, hc, hs, ← sq, ← sq, add_comm, Real.sin_sq_add_cos_sq]
  obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp h
  have ht := mul_right_cancel₀ (by positivity : 2 * Real.pi ≠ 0) hm
  exact ⟨m, by linarith⟩

lemma common_sign {a b d e : ℝ} (ha : a^2 = d^2) (hb : b^2 = e^2)
    (hp : a*b = d*e) : (a = d ∧ b = e) ∨ (a = -d ∧ b = -e) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with rfl | h1 <;>
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hb with rfl | h2
  · exact Or.inl ⟨rfl, rfl⟩
  · have hz : a*e = 0 := by rw [h2] at hp; linarith
    rcases mul_eq_zero.mp hz with hx | hy
    · simp [h2, hx]
    · simp [h2, hy]
  · have hz : d*b = 0 := by rw [h1] at hp; linarith
    rcases mul_eq_zero.mp hz with hx | hy
    · simp [h1, hx]
    · simp [h1, hy]
  · exact Or.inr ⟨h1, h2⟩

lemma fiber {u p : Lift} (h : q u = q p) :
    ∃ m n : ℤ, u = shift p m n ∨ u = shift (-p) m n := by
  have he := q_eq_raw h
  have hx : c u.1 = c p.1 := congrArg (fun v : V => v 0) he
  have hy : c u.2 = c p.2 := congrArg (fun v : V => v 1) he
  have hp : s u.1 * s u.2 = s p.1 * s p.2 := congrArg (fun v : V => v 2) he
  rcases common_sign (by rw [circ, circ, hx]) (by rw [circ, circ, hy]) hp with
    ⟨ha,hb⟩ | ⟨ha,hb⟩
  · obtain ⟨m,hm⟩ := angle_eq hx ha
    obtain ⟨n,hn⟩ := angle_eq hy hb
    exact ⟨m,n,Or.inl (Prod.ext hm hn)⟩
  · obtain ⟨m,hm⟩ := angle_eq (hx.trans (c_neg _).symm) (ha.trans (s_neg _).symm)
    obtain ⟨n,hn⟩ := angle_eq (hy.trans (c_neg _).symm) (hb.trans (s_neg _).symm)
    exact ⟨m,n,Or.inr (Prod.ext hm hn)⟩

/- The projection of a line of irrational slope. The height is constant
   along each line parallel to it, before passing to the sphere. -/

def slope : ℝ := Real.sqrt 2
def height (p : Lift) : ℝ := p.2 - slope * p.1
def line (t : ℝ) : Lift := (t, slope * t + 1/3)
def curve (t : ℝ) := q (line t)
def levels : Set ℝ := {z | ∃ m n : ℤ, z = 1/3 + n - slope * m}

lemma irr : Irrational slope := irrational_sqrt_two

lemma curve_cont : Continuous curve := by
  apply q_cont.comp (f := line)
  unfold line
  fun_prop

lemma no_fraction (m n : ℤ) (r : ℚ) (h0 : 0 < (r:ℝ)) (h1 : (r:ℝ) < 1) :
    slope * m ≠ n + (r:ℝ) := by
  intro h
  by_cases hm : m = 0
  · rw [hm, Int.cast_zero, mul_zero] at h
    have hn : (-1:ℤ) < n := by exact_mod_cast (show (-1:ℝ) < n by linarith)
    have hn' : n < (0:ℤ) := by exact_mod_cast (show (n:ℝ) < 0 by linarith)
    omega
  · exact ((irr.mul_intCast hm).sub_intCast n).ne_rat r (by linarith)

lemma curve_inj : Injective curve := by
  intro t u h
  obtain ⟨m,n,hp | hp⟩ := fiber (show q (line t) = q (line u) from h)
  · have h0 : t = u + m := congrArg Prod.fst hp
    have h1 : slope * t + 1/3 = slope * u + 1/3 + n := congrArg Prod.snd hp
    have hm : m = 0 := by
      by_contra hn
      exact (irr.mul_intCast hn).ne_int n (by rw [h0] at h1; linarith)
    simpa [hm] using h0
  · have h0 : t = -u + m := congrArg Prod.fst hp
    have h1 : slope * t + 1/3 = -(slope * u + 1/3) + n := congrArg Prod.snd hp
    rw [h0] at h1
    exfalso
    apply no_fraction m (n-1) (1/3) (by norm_num) (by norm_num)
    push_cast
    linarith

lemma hit_level {p : Lift} (hp : height p ∈ levels) : q p ∈ range curve := by
  obtain ⟨m,n,hm⟩ := hp
  unfold height at hm
  have he : p = shift (line (p.1-m)) m n := by
    ext <;> simp [shift, line]
    linarith
  exact ⟨p.1-m, (q_shift (line (p.1-m)) m n).symm.trans (congrArg q he.symm)⟩

lemma curve_iff (p : Lift) :
    q p ∈ range curve ↔ height p ∈ levels ∨ -height p ∈ levels := by
  constructor
  · rintro ⟨t,ht⟩
    obtain ⟨m,n,he | he⟩ := fiber (show q p = q (line t) from ht.symm)
    · exact Or.inl ⟨m,n,by rw [he]; simp [shift,line,height]; ring⟩
    · exact Or.inr ⟨-m,-n,by rw [he]; simp [shift,line,height]; ring⟩
  · rintro (h | h)
    · exact hit_level h
    · rw [← q_neg p]
      apply hit_level
      have hn : height (-p) = -height p := by simp [height]; ring
      rwa [hn]

lemma levels_dense : Dense levels := by
  have hd : Dense (AddSubgroup.closure {slope, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by rw [div_one]; exact irr)
  have he (x : ℝ) (hx : x ∈ AddSubgroup.closure {slope, 1}) :
      ∃ m n : ℤ, x = n - slope * m := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      rcases (show x = slope ∨ x = 1 by simpa using hx) with rfl | rfl
      · exact ⟨-1,0,by simp⟩
      · exact ⟨0,1,by simp⟩
    | zero => exact ⟨0,0,by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨m,n,rfl⟩ := hx
      obtain ⟨k,l,rfl⟩ := hy
      exact ⟨m+k,n+l,by push_cast; ring⟩
    | neg x _ hx =>
      obtain ⟨m,n,rfl⟩ := hx
      exact ⟨-m,-n,by push_cast; ring⟩
  intro y
  have hc : Continuous (fun x : ℝ => 1/3 + x) := by fun_prop
  have h := mem_closure_image hc.continuousAt (hd (y - 1/3))
  simp only [add_sub_cancel] at h
  refine closure_mono ?_ h
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨m,n,rfl⟩ := he x hx
  exact ⟨m,n,by ring⟩

lemma curve_dense : DenseRange curve := by
  intro z
  obtain ⟨p,rfl⟩ := q_surj z
  let f : ℝ → Sph := fun t => q (p.1, slope * p.1 + t)
  have hc : Continuous f := q_cont.comp (f := fun t => (p.1, slope * p.1 + t)) (by fun_prop)
  have he : f (height p) = q p := by simp [height, f]
  rw [← he]
  refine closure_mono ?_ (mem_closure_image hc.continuousAt (levels_dense (height p)))
  rintro _ ⟨t,ht,rfl⟩
  apply hit_level (p := (p.1, slope * p.1 + t))
  simpa [height] using ht

/- The exceptional values come from the half-integer lattice. -/

def Corner (p : Lift) : Prop := ∃ i j : ℤ, 2 * p.1 = i ∧ 2 * p.2 = j
def tips : Set Sph := q '' {p | Corner p}

lemma is_tip (p : Lift) : q p ∈ tips ↔ Corner p := by
  constructor
  · rintro ⟨u, ⟨i,j,hi,hj⟩, he⟩
    obtain ⟨m,n,h | h⟩ := fiber he.symm
    · refine ⟨i + 2*m, j + 2*n, ?_, ?_⟩ <;> rw [h] <;> simp [shift] <;> linarith
    · refine ⟨-i + 2*m, -j + 2*n, ?_, ?_⟩ <;> rw [h] <;> simp [shift] <;> linarith
  · intro h
    exact ⟨p, h, rfl⟩

lemma half_rep {x : ℝ} {i : ℤ} (hi : 2 * x = i) :
    ∃ a ∈ ({0, 1/2} : Set ℝ), ∃ m : ℤ, x = a + m := by
  have hx : (i:ℝ) = ((i%2 : ℤ):ℝ) + 2 * ((i/2 : ℤ):ℝ) := by
    exact_mod_cast (show i = i%2 + 2 * (i/2) by omega)
  rcases Int.emod_two_eq_zero_or_one i with h | h
  · refine ⟨0, by simp, i/2, ?_⟩
    rw [h, Int.cast_zero] at hx
    linarith
  · refine ⟨1/2, by simp, i/2, ?_⟩
    rw [h, Int.cast_one] at hx
    linarith

lemma tips_finite : tips.Finite := by
  have hf : ({0, 1/2} : Set ℝ).Finite := (finite_singleton _).insert _
  refine ((hf.prod hf).image q).subset ?_
  rintro _ ⟨p, ⟨i,j,hi,hj⟩, rfl⟩
  obtain ⟨a,ha,m,hm⟩ := half_rep hi
  obtain ⟨b,hb,n,hn⟩ := half_rep hj
  have he : p = shift (a,b) m n := Prod.ext hm hn
  exact ⟨(a,b), ⟨ha,hb⟩, (q_shift (a,b) m n).symm.trans (congrArg q he.symm)⟩

lemma reflected {p : Lift} (hp : Corner p) {u v : Lift}
    (h0 : u.1 + v.1 = 2 * p.1) (h1 : u.2 + v.2 = 2 * p.2) : q u = q v := by
  obtain ⟨i,j,hi,hj⟩ := hp
  have he : u = shift (-v) i j := by
    ext <;> simp [shift] <;> linarith
  rw [he, q_shift, q_neg]

lemma tips_avoid {x : Sph} (hx : x ∈ tips) : x ∉ range curve := by
  rintro ⟨t,rfl⟩
  have h := (is_tip (line t)).mp hx
  have he : curve (t+1) = curve (t-1) := by
    apply reflected h
    · simp [line]; ring
    · simp [line]; ring
  linarith [curve_inj he]

def poleA : Sph := q (0,0)
def poleB : Sph := q (0,1/4)

lemma poleA_tip : poleA ∈ tips := (is_tip _).mpr ⟨0,0,by simp,by simp⟩

lemma poleB_regular : poleB ∉ tips := by
  intro h
  obtain ⟨i,j,_,hj⟩ := (is_tip ((0,1/4) : Lift)).mp h
  change 2 * ((1:ℝ)/4) = (j:ℝ) at hj
  have h0 : (0:ℤ) < j := by exact_mod_cast (show (0:ℝ) < j by linarith)
  have h1 : j < (1:ℤ) := by exact_mod_cast (show (j:ℝ) < 1 by linarith)
  omega

lemma poleB_avoid : poleB ∉ range curve := by
  rw [poleB, curve_iff]
  rintro (⟨m,n,h⟩ | ⟨m,n,h⟩)
  · apply no_fraction m n (1/12) (by norm_num) (by norm_num)
    simp [height] at h
    push_cast
    linarith
  · apply no_fraction m n (7/12) (by norm_num) (by norm_num)
    simp [height] at h
    push_cast
    linarith

/- An intrinsic property of a point of a topological space: it is an
   interior parameter value of an injective arc in the space. A curve on
   the interval may be extended constantly on both sides. -/

def Through {X : Type} [TopologicalSpace X] (x : X) : Prop :=
  ∃ f : ℝ → X, Continuous f ∧ f 0 = x ∧ ∃ r : ℝ, 0 < r ∧ InjOn f (Icc (-r) r)

lemma Through.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} (hx : Through x) (e : X ≃ₜ Y) : Through (e x) := by
  obtain ⟨f,hf,he,r,hr,hi⟩ := hx
  refine ⟨e ∘ f, e.continuous.comp hf, by simp [he], r, hr, ?_⟩
  exact fun _ ha _ hb hab => hi ha hb (e.injective hab)

def cut (w : Sph) : Set Sph := {x | x ∉ range curve ∧ x ≠ w}

lemma shrink {U : Set ℝ} (hu : U ∈ 𝓝 0) :
    ∃ r : ℝ, 0 < r ∧ Icc (-r) r ⊆ U := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.mem_iff.mp hu
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add] at hs
  exact ⟨r,hr,hs⟩

def slide (p : Lift) (t : ℝ) : Lift := (p.1 + t, p.2 + slope * t)

lemma slide_avoid {p : Lift} (h : q p ∉ range curve) (t : ℝ) :
    q (slide p t) ∉ range curve := by
  have he : height (slide p t) = height p := by simp [slide, height]; ring
  rwa [curve_iff, he, ← curve_iff]

lemma slide_inj {p : Lift} {t u : ℝ} (he : q (slide p t) = q (slide p u))
    (hm : q (slide p ((t+u)/2)) ∉ tips) : t = u := by
  obtain ⟨m,n,h | h⟩ := fiber he
  · have hx : p.1 + t = p.1 + u + m := congrArg Prod.fst h
    have hy : p.2 + slope * t = p.2 + slope * u + n := congrArg Prod.snd h
    have h0 : t = u + m := by linarith
    have hz : m = 0 := by
      by_contra hn
      rw [h0] at hy
      exact (irr.mul_intCast hn).ne_int n (by linarith)
    simpa [hz] using h0
  · have hx : p.1 + t = -(p.1 + u) + m := congrArg Prod.fst h
    have hy : p.2 + slope * t = -(p.2 + slope * u) + n := congrArg Prod.snd h
    exact (hm ((is_tip _).mpr ⟨m,n,by simp [slide]; linarith,by simp [slide]; linarith⟩)).elim

lemma regular_through {w : Sph} (x : cut w) (hx : x.val ∉ tips) : Through x := by
  obtain ⟨p,hp⟩ := q_surj x.val
  let f : ℝ → Sph := fun t => q (slide p t)
  have hf : Continuous f := q_cont.comp (f := slide p) (by unfold slide; fun_prop)
  have h0 : f 0 = x.val := by simpa [f, slide] using hp
  have hn : f 0 ∈ (insert w tips)ᶜ := by
    rw [h0]
    exact fun h => (mem_insert_iff.mp h).elim x.property.2 hx
  obtain ⟨r,hr,hs⟩ := shrink (hf.continuousAt.preimage_mem_nhds
    ((tips_finite.insert w).isClosed.isOpen_compl.mem_nhds hn))
  have hf' (t : ℝ) (ht : t ∈ Icc (-r) r) : f t ∉ insert w tips := hs ht
  let k : ℝ → ℝ := fun t => max (-r) (min r t)
  have hk (t : ℝ) : k t ∈ Icc (-r) r :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hk' {t : ℝ} (ht : t ∈ Icc (-r) r) : k t = t := by
    unfold k
    rw [min_eq_right ht.2, max_eq_right ht.1]
  have hmem (t : ℝ) : f (k t) ∈ cut w := by
    refine ⟨slide_avoid (p := p) (by rw [hp]; exact x.property.1) _, ?_⟩
    exact fun he => hf' _ (hk t) (mem_insert_iff.mpr (.inl he))
  refine ⟨fun t => ⟨f (k t), hmem t⟩,
    (hf.comp (show Continuous k by unfold k; fun_prop)).subtype_mk _, ?_, r, hr, ?_⟩
  · apply Subtype.ext
    change f (k 0) = x.val
    rw [hk' (show (0:ℝ) ∈ Icc (-r) r from ⟨by linarith,hr.le⟩), h0]
  · intro t ht u hu h
    have he : f (k t) = f (k u) := congrArg Subtype.val h
    rw [hk' ht, hk' hu] at he
    have hm : (t+u)/2 ∈ Icc (-r) r :=
      ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2]⟩
    exact slide_inj he (fun hb => hf' _ hm (mem_insert_of_mem _ hb))

/- Restrict q to a closed square of side one centered at p. It still
   covers the sphere. When p is a corner, two lifts in this square with
   at least one in the interior can differ only by reflection about p. -/

abbrev Box (p : Lift) := ↥(closedBall p (1/2))
def fold (p : Lift) (u : Box p) : Sph := q u.val

lemma fold_cont (p : Lift) : Continuous (fold p) :=
  q_cont.comp continuous_subtype_val

lemma move_into {x a : ℝ} : ∃ m : ℤ, |x + m - a| ≤ 1/2 := by
  let t := a - x + 1/2
  refine ⟨⌊t⌋,abs_le.mpr ⟨?_,?_⟩⟩
  · have h := Int.lt_floor_add_one t
    unfold t at *
    linarith
  · have h := Int.floor_le t
    unfold t at *
    linarith

lemma fold_surj (p : Lift) : Surjective (fold p) := by
  intro z
  obtain ⟨u,rfl⟩ := q_surj z
  obtain ⟨m,hm⟩ := move_into (x := u.1) (a := p.1)
  obtain ⟨n,hn⟩ := move_into (x := u.2) (a := p.2)
  have h : shift u m n ∈ closedBall p (1/2) := by
    rw [mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_le hm hn
  exact ⟨⟨shift u m n, h⟩, q_shift u m n⟩

lemma int_cancel {x y : ℝ} (k : ℤ) (hx : |x| < 1/2) (hy : |y| ≤ 1/2)
    (he : y = x + k) : y = x := by
  obtain ⟨h0,h1⟩ := abs_lt.mp hx
  obtain ⟨h2,h3⟩ := abs_le.mp hy
  have h4 : (-1:ℤ) < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
  have h5 : k < (1:ℤ) := by exact_mod_cast (show (k:ℝ) < 1 by linarith)
  have hz : k = 0 := by omega
  simpa [hz] using he

lemma near_lifts {p u v : Lift} (hp : Corner p) (hu : dist u p < 1/2)
    (hv : dist v p ≤ 1/2) (he : q v = q u) :
    v = u ∨ (v.1 + u.1 = 2 * p.1 ∧ v.2 + u.2 = 2 * p.2) := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff] at hu
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at hv
  obtain ⟨m,n,h | h⟩ := fiber he
  · have h0 := int_cancel m hu.1 hv.1 (by rw [h]; simp [shift]; ring)
    have h1 := int_cancel n hu.2 hv.2 (by rw [h]; simp [shift]; ring)
    exact Or.inl (Prod.ext (by linarith) (by linarith))
  · obtain ⟨i,j,hi,hj⟩ := hp
    have h0 := int_cancel (m-i) (x := -(u.1-p.1)) (by rw [abs_neg]; exact hu.1) hv.1
      (by rw [h]; simp [shift]; linarith)
    have h1 := int_cancel (n-j) (x := -(u.2-p.2)) (by rw [abs_neg]; exact hu.2) hv.2
      (by rw [h]; simp [shift]; linarith)
    exact Or.inr ⟨by linarith,by linarith⟩

lemma center_lift {p v : Lift} (hp : Corner p) (hv : dist v p ≤ 1/2)
    (he : q v = q p) : v = p := by
  rcases near_lifts hp (by rw [dist_self]; norm_num) hv he with h | ⟨h0,h1⟩
  · exact h
  · exact Prod.ext (by linarith) (by linarith)

def coords (p u : Lift) : Lift :=
  (height p + |height u - height p|, |u.1 - p.1|)

lemma coords_cont (p : Lift) : Continuous (coords p) := by
  unfold coords height
  fun_prop

lemma coords_eq {p u v : Lift} (hp : Corner p) (hu : dist u p < 1/2)
    (hv : dist v p ≤ 1/2) (he : q v = q u) : coords p v = coords p u := by
  rcases near_lifts hp hu hv he with rfl | ⟨h0,h1⟩
  · rfl
  · have hh : height v - height p = -(height u - height p) := by
      unfold height
      linarith [congrArg (fun x : ℝ => slope * x) h0]
    have hh' : v.1 - p.1 = -(u.1 - p.1) := by linarith
    unfold coords
    rw [hh,hh',abs_neg,abs_neg]

/- A section of the square need not be continuous. The two coordinates
   are constant on its fibers off the image of the boundary, so they
   descend continuously in a neighborhood of the center. -/

lemma local_coords {p : Lift} (hp : Corner p) :
    ∃ (F : Sph → Lift) (U : Set Sph), IsOpen U ∧ q p ∈ U ∧
      ContinuousOn F U ∧ F (q p) = (height p, 0) ∧
      ∀ z, ∃ v, q v = z ∧ F z = coords p v := by
  let : CompactSpace (Box p) := isCompact_iff_compactSpace.mp (isCompact_closedBall p (1/2))
  have hq : IsQuotientMap (fold p) :=
    IsQuotientMap.of_surjective_continuous (fold_surj p) (fold_cont p)
  choose L hL using fold_surj p
  let F : Sph → Lift := fun z => coords p (L z).val
  let B : Set (Box p) := {u | 1/2 ≤ dist u.val p}
  let U := (fold p '' B)ᶜ
  have hb : IsClosed B :=
    isClosed_le continuous_const (continuous_subtype_val.dist continuous_const)
  have hu : IsOpen U := ((fold_cont p).isClosedMap _ hb).isOpen_compl
  have h0 : q p ∈ U := by
    rintro ⟨u,hu',he⟩
    change 1/2 ≤ dist u.val p at hu'
    rw [center_lift hp (mem_closedBall.mp u.property) he, dist_self] at hu'
    norm_num at hu'
  refine ⟨F,U,hu,h0,?_,?_,fun z => ⟨(L z).val,hL z,rfl⟩⟩
  · apply (hq.continuousOn_isOpen_iff hu).mpr
    apply ((coords_cont p).comp (continuous_subtype_val (p := fun u => u ∈ closedBall p (1/2)))).continuousOn.congr
    intro u h
    have hi : dist u.val p < 1/2 := by
      by_contra! hb'
      exact h ⟨u,hb',rfl⟩
    exact coords_eq hp hi (mem_closedBall.mp (L (fold p u)).property) (hL (fold p u))
  · have he : (L (q p)).val = p :=
      center_lift hp (mem_closedBall.mp (L (q p)).property) (hL (q p))
    simp [F, he, coords]

lemma coords_miss {p v : Lift} (hp : Corner p) (hv : q v ∉ range curve) :
    (coords p v).1 ∉ levels := by
  change height p + |height v - height p| ∉ levels
  rcases le_total (height p) (height v) with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]
    exact fun hm => hv (hit_level hm)
  · let u : Lift := (2 * p.1 - v.1, 2 * p.2 - v.2)
    have hq : q v = q u := reflected hp (by simp [u]) (by simp [u])
    have he : height p + |height v - height p| = height u := by
      rw [abs_of_nonpos (sub_nonpos.mpr h)]
      simp [height,u]
      ring
    rw [he]
    rw [hq] at hv
    exact fun hm => hv (hit_level hm)

lemma coords_unique {p u v : Lift} (hp : Corner p)
    (hu : (coords p u).1 = height p) (hv : (coords p v).1 = height p)
    (hs : (coords p u).2 = (coords p v).2) : q u = q v := by
  have hh : height u = height p := by simpa [coords, sub_eq_zero] using hu
  have hk : height v = height p := by simpa [coords, sub_eq_zero] using hv
  unfold height at hh hk
  change |u.1 - p.1| = |v.1 - p.1| at hs
  rcases abs_eq_abs.mp hs with h | h
  · have h0 : u.1 = v.1 := by linarith
    rw [h0] at hh
    exact congrArg q (Prod.ext h0 (by linarith))
  · have h0 : u.1 + v.1 = 2 * p.1 := by linarith
    exact reflected hp h0 (by linarith [congrArg (fun x : ℝ => slope * x) h0])

/- A continuous transverse coordinate omitting the dense set of levels
   is constant on every interval. On the central level the second
   coordinate would then inject an interval into a half-line, taking an
   interior point to its endpoint. -/

lemma constant_off_levels {J : Set ℝ} (hj : IsPreconnected J)
    {f : ℝ → ℝ} (hf : ContinuousOn f J) (hm : ∀ t ∈ J, f t ∉ levels)
    {t u : ℝ} (ht : t ∈ J) (hu : u ∈ J) : f t = f u := by
  have hle : ∀ a ∈ J, ∀ b ∈ J, f a ≤ f b := by
    intro a ha b hb
    by_contra! h
    obtain ⟨x,hx,hx'⟩ := levels_dense.exists_between h
    obtain ⟨y,hy,he⟩ := hj.intermediate_value hb ha hf (Ioo_subset_Icc_self hx')
    exact hm y hy (he.symm ▸ hx)
  exact le_antisymm (hle t ht u hu) (hle u hu t ht)

lemma no_inj_min {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-r) r)) (hi : InjOn f (Icc (-r) r))
    (h0 : f 0 = 0) (hn : ∀ t, 0 ≤ f t) : False := by
  have hb : -r ≤ r := by linarith
  have hm : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith,hr.le⟩
  rcases hf.strictMonoOn_of_injOn_Icc' hb hi with h | h
  · have hh := h (left_mem_Icc.mpr hb) hm (neg_lt_zero.mpr hr)
    linarith [hn (-r)]
  · have hh := h hm (right_mem_Icc.mpr hb) hr
    linarith [hn r]

lemma obstruction {p : Lift} (hp : Corner p) {g : ℝ → Sph}
    (hg : Continuous g) (hg0 : g 0 = q p) (ha : ∀ t, g t ∉ range curve)
    {r : ℝ} (hr : 0 < r) (hi : InjOn g (Icc (-r) r)) : False := by
  obtain ⟨F,U,hu,hc,hF,hF0,hrep⟩ := local_coords hp
  have hmem : g ⁻¹' U ∈ 𝓝 0 :=
    hg.continuousAt.preimage_mem_nhds (hu.mem_nhds (by rwa [hg0]))
  obtain ⟨d,hd,hs⟩ := shrink (inter_mem (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr) hmem)
  let J := Icc (-d) d
  have hj : J ⊆ Icc (-r) r := fun _ ht => Ioo_subset_Icc_self (hs ht).1
  have hz : (0:ℝ) ∈ J := ⟨by linarith, hd.le⟩
  have hfg : ContinuousOn (F ∘ g) J :=
    hF.comp hg.continuousOn (fun _ ht => (hs ht).2)
  have miss (t : ℝ) (_ : t ∈ J) : (F (g t)).1 ∉ levels := by
    obtain ⟨v,hv,he⟩ := hrep (g t)
    rw [he]
    exact coords_miss hp (by rw [hv]; exact ha t)
  have fixed (t : ℝ) (ht : t ∈ J) : (F (g t)).1 = height p := by
    have he := constant_off_levels isPreconnected_Icc hfg.fst miss ht hz
    simpa [hg0,hF0] using he
  have inj : InjOn (fun t => (F (g t)).2) J := by
    intro t ht u hu' he
    apply hi (hj ht) (hj hu')
    obtain ⟨a,ha',hfa⟩ := hrep (g t)
    obtain ⟨b,hb',hfb⟩ := hrep (g u)
    rw [← ha',← hb']
    exact coords_unique hp (by rw [← hfa]; exact fixed t ht)
      (by rw [← hfb]; exact fixed u hu') (by rw [← hfa,← hfb]; exact he)
  apply no_inj_min hd hfg.snd inj
  · simp [hg0,hF0]
  · intro t
    obtain ⟨v,_,he⟩ := hrep (g t)
    simp [he,coords]

lemma tip_not_through {w : Sph} (x : cut w) (hx : x.val ∈ tips) : ¬ Through x := by
  obtain ⟨p,hp,he⟩ := hx
  rintro ⟨f,hf,hf0,r,hr,hi⟩
  apply obstruction hp (continuous_subtype_val.comp hf) (by simp [hf0,he])
    (fun t => (f t).property.1) hr
  exact fun _ ha _ hb h => hi ha hb (Subtype.ext h)

/- A homeomorphism would inject the finite set of tips into itself
   while omitting poleA. -/

lemma incompatible (e : ↥(cut poleB) ≃ₜ ↥(cut poleA)) : False := by
  let i : ↥tips → ↥(cut poleB) := fun x =>
    ⟨x.val, tips_avoid x.property, fun he => poleB_regular (he ▸ x.property)⟩
  have ht (x : ↥tips) : (e (i x)).val ∈ tips := by
    by_contra h
    have hpass := (regular_through (e (i x)) h).map e.symm
    rw [e.symm_apply_apply] at hpass
    exact tip_not_through (i x) x.property hpass
  let f : ↥tips → ↥tips := fun x => ⟨(e (i x)).val, ht x⟩
  have hi : Injective f := by
    intro x y h
    have hv := congrArg (fun z : ↥tips => z.val) h
    have he : e (i x) = e (i y) := Subtype.ext hv
    have he' := congrArg (fun z : ↥(cut poleB) => z.val) (e.injective he)
    exact Subtype.ext he'
  let : Finite ↥tips := tips_finite
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective hi ⟨poleA,poleA_tip⟩
  exact (e (i x)).property.2 (congrArg Subtype.val hx)

/- Stereographic projection from any omitted value identifies the cut
   complement with the entire subspace complement of a plane curve. -/

lemma projection (w : Sph) :
    ∃ e : OpenPartialHomeomorph Sph Plane, e.source = {w}ᶜ ∧ e.target = univ := by
  let : Fact (Module.finrank ℝ V = 2 + 1) := ⟨by simp [V]⟩
  exact ⟨stereographic' 2 w, stereographic'_source w, stereographic'_target w⟩

lemma plane_curve (w : Sph) (hw : w ∉ range curve) :
    ∃ f : ℝ → Plane, Continuous f ∧ Injective f ∧ DenseRange f ∧
      Nonempty (↥(cut w) ≃ₜ ↥(range f)ᶜ) := by
  obtain ⟨e,hsource,htarget⟩ := projection w
  have hs (t : ℝ) : curve t ∈ e.source := by
    rw [hsource]
    exact fun he => hw ⟨t,he⟩
  have ht (y : Plane) : y ∈ e.target := htarget.symm ▸ mem_univ y
  have hsub : cut w ⊆ e.source := by
    rw [hsource]
    exact fun _ hx => hx.2
  refine ⟨e ∘ curve, e.continuousOn.comp_continuous curve_cont hs, ?_, ?_, ?_⟩
  · exact fun t u he => curve_inj (e.injOn (hs t) (hs u) he)
  · intro y
    have he := mem_closure_image (e.continuousAt (e.map_target (ht y)))
      (curve_dense (e.symm y))
    rw [e.right_inv (ht y), ← range_comp] at he
    exact he
  · refine ⟨e.homeomorphOfImageSubsetSource hsub ?_⟩
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ ⟨t,he⟩
      exact hx.1 ⟨t,e.injOn (hs t) (hsub hx) he⟩
    · intro hy
      refine ⟨e.symm y, ⟨?_, ?_⟩, e.right_inv (ht y)⟩
      · rintro ⟨t,he⟩
        exact hy ⟨t,(congrArg e he).trans (e.right_inv (ht y))⟩
      · have he := e.map_target (ht y)
        rw [hsource] at he
        exact he

end Pillow

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_485305.main) := by
  intro h
  obtain ⟨f,hf,hfi,hfd,⟨ef⟩⟩ :=
    Pillow.plane_curve Pillow.poleB Pillow.poleB_avoid
  obtain ⟨g,hg,hgi,hgd,⟨eg⟩⟩ :=
    Pillow.plane_curve Pillow.poleA (Pillow.tips_avoid Pillow.poleA_tip)
  obtain ⟨e⟩ := h f g hf hfi hfd hg hgi hgd
  exact Pillow.incompatible ((ef.trans e).trans eg.symm)
