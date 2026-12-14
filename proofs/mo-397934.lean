import OMAStatements.S_mo_397934

-- Problem: mo-397934 (Rolled up from reduction `mo-397934.R1` (`@apullin`).)
-- Credit: @apullin


namespace OMA.R_mo_397934_R1
open OMA.S_mo_397934
def H1 : Prop := ∀ R d, assumptions R d → ∃ W:E→E,
  ContDiffOn ℝ (⊤ : ℕ∞) W (shell R d) ∧ (∀ x ∈ shell R d, W x ≠ 0) ∧
  (∀ x, d x=0 → ∃ c:ℝ, 0<c ∧ W x = c • gradient d x) ∧
  (∀ x, ‖x‖=R → ∃ c:ℝ, 0<c ∧ W x = c • x)
def H2 : Prop := ∀ (s:Set E) (W:E→E), ContDiffOn ℝ (⊤ : ℕ∞) W s → (∀ x∈s,W x≠0) →
  ContDiffOn ℝ (⊤ : ℕ∞) (fun x => unit (W x)) s ∧ (∀ x∈s, ‖unit (W x)‖=1)
def H3 : Prop := ∀ (c:ℝ) (v:E), 0<c → unit (c • v) = unit v

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_397934.main := by
  intro geom normalize scale R d data
  obtain ⟨W,hw,hn,hi,ho⟩ := geom R d data
  obtain ⟨hC,hN⟩ := normalize _ W hw hn
  refine ⟨fun x => unit (W x),hC,hN,?_,?_⟩
  · intro x hx
    obtain ⟨c,hc,e⟩ := hi x hx
    simpa only [e] using scale c _ hc
  · intro x hx
    obtain ⟨c,hc,e⟩ := ho x hx
    simpa only [e] using scale c _ hc

end OMA.R_mo_397934_R1

namespace _Rollup_H1

-- Step mo-397934.R1.H1: hypothesis H1 of reduction mo-397934.R1
-- Credit: @apullin

-- Extend the identity on the compact inward image of the boundary.
-- Use a cubical complex: remove exterior cubes through free faces, fill the
-- remaining edges and squares, then restore the removed cubes in reverse.
-- The displacement from the resulting interior point gives a transverse
-- field on the shell, which can be smoothed with the exact boundary values.

open Set Topology Metric
open scoped unitInterval

namespace OMA.Grid397934

private abbrev V := Fin 3 → ℝ
private abbrev Addr := Fin 3 → ℤ

private structure Cell where
  lo : Addr
  live : Finset (Fin 3)
deriving DecidableEq

private def width (c : Cell) (i : Fin 3) : ℝ := if i ∈ c.live then 1 else 0
private def geom (c : Cell) : Set V := Icc (fun i => c.lo i) (fun i => c.lo i + width c i)
private def core (c : Cell) : Set V :=
  {x ∈ geom c | ∀ i ∈ c.live, (c.lo i : ℝ) < x i ∧ x i < c.lo i + 1}
private def cube (a : Addr) : Cell := ⟨a, Finset.univ⟩
private def step (a : Addr) (i : Fin 3) (b : Bool) : Addr :=
  Function.update a i (a i + if b then 1 else -1)
private def cap (c : Cell) (i : Fin 3) (b : Bool) : Cell :=
  ⟨Function.update c.lo i (c.lo i + if b then 1 else 0), c.live.erase i⟩

private theorem width_le (c : Cell) (i : Fin 3) : 0 ≤ width c i ∧ width c i ≤ 1 := by
  by_cases h : i ∈ c.live <;> simp [width, h]

private theorem mem_cube {x : V} {a : Addr} :
    x ∈ geom (cube a) ↔ ∀ i, (a i : ℝ) ≤ x i ∧ x i ≤ (a i : ℝ) + 1 := by
  constructor
  · intro h i
    exact ⟨h.1 i, by simpa [geom, cube, width] using h.2 i⟩
  · intro h
    exact ⟨fun i => (h i).1, fun i => by simpa [geom, cube, width] using (h i).2⟩

private theorem mem_cap {x : V} {c : Cell} {i : Fin 3} {b : Bool} (hi : i ∈ c.live) :
    x ∈ geom (cap c i b) ↔ x ∈ geom c ∧ x i = (c.lo i : ℝ) + (if b then 1 else 0) := by
  constructor
  · intro h
    have hr := h.2 i
    change x i ≤ ((cap c i b).lo i : ℝ) + width (cap c i b) i at hr
    have hr' : x i ≤ ((cap c i b).lo i : ℝ) := by simpa [cap, width] using hr
    have he := le_antisymm hr' (h.1 i)
    have he' : x i = (c.lo i : ℝ) + (if b then 1 else 0) := by
      cases b <;> simpa [cap, width] using he
    refine ⟨⟨fun j => ?_, fun j => ?_⟩, he'⟩
    · by_cases hj : j = i
      · subst j
        rw [he']
        cases b <;> simp
      · simpa [cap, Function.update_of_ne hj] using h.1 j
    · by_cases hj : j = i
      · subst j
        rw [he']
        cases b <;> simp [width, hi]
      · simpa [cap, width, hj, Function.update_of_ne hj] using h.2 j
  · rintro ⟨h,he⟩
    constructor <;> intro j <;> by_cases hj : j = i
    · subst j
      rw [he]
      cases b <;> simp [cap]
    · simpa [cap, Function.update_of_ne hj] using h.1 j
    · subst j
      rw [he]
      cases b <;> simp [cap, width]
    · simpa [cap, width, hj, Function.update_of_ne hj] using h.2 j

private theorem cap_subset (c : Cell) {i : Fin 3} (hi : i ∈ c.live) (b : Bool) :
    geom (cap c i b) ⊆ geom c := fun _ hx => ((mem_cap hi).mp hx).1

private theorem not_core {c : Cell} {x : V} (hx : x ∈ geom c) (hn : x ∉ core c) :
    ∃ i ∈ c.live, ∃ b, x ∈ geom (cap c i b) := by
  have h : ¬ ∀ i ∈ c.live, (c.lo i : ℝ) < x i ∧ x i < c.lo i + 1 := fun h => hn ⟨hx,h⟩
  push Not at h
  obtain ⟨i, hi, h⟩ := h
  refine ⟨i, hi, ?_⟩
  have hl := hx.1 i
  have hr : x i ≤ (c.lo i : ℝ) + 1 := by simpa [width, hi] using hx.2 i
  by_cases h' : (c.lo i : ℝ) < x i
  · exact ⟨true, (mem_cap hi).mpr ⟨hx, by simpa using le_antisymm hr (h h')⟩⟩
  · exact ⟨false, (mem_cap hi).mpr ⟨hx, by simpa using le_antisymm (le_of_not_gt h') hl⟩⟩

private theorem core_coord {c d : Cell} {x : V} (hx : x ∈ core c) (hy : x ∈ geom d)
    {i : Fin 3} (hi : i ∈ c.live) : i ∈ d.live ∧ c.lo i = d.lo i := by
  have ⟨hl,hr⟩ := hx.2 i hi
  have hl' := hy.1 i
  have hr' := hy.2 i
  change (d.lo i : ℝ) ≤ x i at hl'
  change x i ≤ (d.lo i : ℝ) + width d i at hr'
  have hle : d.lo i ≤ c.lo i := by
    have h : (d.lo i : ℝ) < (c.lo i + 1 : ℤ) := by push_cast; linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast h)
  have hge : c.lo i ≤ d.lo i := by
    have h : (c.lo i : ℝ) < (d.lo i + 1 : ℤ) := by
      push_cast
      linarith [(width_le d i).2]
    exact Int.lt_add_one_iff.mp (by exact_mod_cast h)
  have he := le_antisymm hge hle
  refine ⟨?_,he⟩
  by_contra hn
  simp [width, hn] at hr'
  exact (not_lt_of_ge hr') (he ▸ hl)

private theorem core_sub {c d : Cell} {x : V} (hx : x ∈ core c) (hy : x ∈ geom d) :
    geom c ⊆ geom d := by
  intro y hy'
  constructor <;> intro i
  · by_cases hi : i ∈ c.live
    · simpa [(core_coord hx hy hi).2] using hy'.1 i
    · have ex : x i = c.lo i := le_antisymm (by simpa [width, hi] using hx.1.2 i) (hx.1.1 i)
      have ey : y i = c.lo i := le_antisymm (by simpa [width, hi] using hy'.2 i) (hy'.1 i)
      simpa [ey, ← ex] using hy.1 i
  · by_cases hi : i ∈ c.live
    · have ⟨hi',he⟩ := core_coord hx hy hi
      simpa [width, hi, hi', he] using hy'.2 i
    · have ex : x i = c.lo i := le_antisymm (by simpa [width, hi] using hx.1.2 i) (hx.1.1 i)
      have ey : y i = c.lo i := le_antisymm (by simpa [width, hi] using hy'.2 i) (hy'.1 i)
      simpa [ey, ← ex] using hy.2 i

private theorem mid_core (c : Cell) : (fun i => (c.lo i : ℝ) + width c i / 2) ∈ core c := by
  refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun i hi => ?_⟩
  · change _ ≤ (c.lo i : ℝ) + width c i / 2
    linarith [(width_le c i).1]
  · change (c.lo i : ℝ) + width c i / 2 ≤ _ + _
    linarith [(width_le c i).1]
  · norm_num [width, hi]

private theorem lt_card_of_sub_ne {c d : Cell} (h : geom c ⊆ geom d) (hn : c ≠ d) :
    c.live.card < d.live.card := by
  have hx := mid_core c
  have hy := h hx.1
  have hs : c.live ⊆ d.live := fun _ hi => (core_coord hx hy hi).1
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hs, fun he => hn ?_⟩
  have hlo : c.lo = d.lo := by
    funext i
    by_cases hi : i ∈ c.live
    · exact (core_coord hx hy hi).2
    · have hi' : i ∉ d.live := he ▸ hi
      have hl := hy.1 i
      have hr := hy.2 i
      change (d.lo i : ℝ) ≤ (c.lo i : ℝ) + width c i / 2 at hl
      change (c.lo i : ℝ) + width c i / 2 ≤ (d.lo i : ℝ) + width d i at hr
      simp [width, hi, hi'] at hl hr
      exact le_antisymm hr hl
  cases c
  cases d
  cases hlo
  cases he
  rfl

private theorem cube_max {a : Addr} {d : Cell} (h : geom (cube a) ⊆ geom d) : d = cube a := by
  by_contra hn
  have hh := lt_card_of_sub_ne h (Ne.symm hn)
  have hcard := Finset.card_le_univ d.live
  exact (not_lt_of_ge hcard) hh

private theorem cap_super {a : Addr} {i : Fin 3} {b : Bool} {d : Cell}
    (h : geom (cap (cube a) i b) ⊆ geom d) :
    d = cap (cube a) i b ∨ d = cube a ∨ d = cube (step a i b) := by
  let c := cap (cube a) i b
  by_cases he : d = c
  · exact Or.inl he
  have hcard : c.live.card = 2 := by simp [c, cap, cube, Finset.card_erase_of_mem]
  have hc := lt_card_of_sub_ne h (Ne.symm he)
  rw [hcard] at hc
  have hd : d.live = Finset.univ := Finset.eq_univ_of_card d.live (by
    change d.live.card = 3
    have : d.live.card ≤ 3 := by simpa using Finset.card_le_univ d.live
    omega)
  have hd' : d = cube d.lo := by cases d; simp_all [cube]
  have hx := mid_core c
  have hy := h hx.1
  have hj (j : Fin 3) (hj : j ≠ i) : d.lo j = a j := by
    have hh := (core_coord hx hy (i := j) (by simp [c, cap, cube, hj])).2
    simpa [c, cap, cube, Function.update_of_ne hj] using hh.symm
  have hi := (mem_cube.mp (hd' ▸ hy)) i
  change (d.lo i : ℝ) ≤ (c.lo i : ℝ) + width c i / 2 ∧
    (c.lo i : ℝ) + width c i / 2 ≤ (d.lo i : ℝ) + 1 at hi
  have hi' : d.lo i = a i ∨ d.lo i = (step a i b) i := by
    cases b
    · simp [c, cap, cube, width, step] at hi ⊢
      have hb : a i ≤ d.lo i + 1 := by exact_mod_cast hi.2
      omega
    · simp [c, cap, cube, width, step] at hi ⊢
      have hb : d.lo i ≤ a i + 1 := by exact_mod_cast hi.1
      omega
  rcases hi' with he' | he'
  · right; left
    rw [hd']
    congr 1
    funext j
    by_cases hji : j = i
    · simpa [hji] using he'
    · exact hj j hji
  · right; right
    rw [hd']
    congr 1
    funext j
    by_cases hji : j = i
    · simpa [hji] using he'
    · simpa [step, Function.update_of_ne hji] using hj j hji

private def carrier (S : Finset Cell) : Set V := ⋃ c ∈ (S : Set Cell), geom c
private def closedFaces (S : Finset Cell) : Prop :=
  ∀ ⦃c⦄, c ∈ S → ∀ ⦃d⦄, geom d ⊆ geom c → d ∈ S

private theorem mem_carrier {S : Finset Cell} {x : V} :
    x ∈ carrier S ↔ ∃ c ∈ S, x ∈ geom c := by simp [carrier]

private theorem carrier_closed (S : Finset Cell) : IsClosed (carrier S) :=
  S.finite_toSet.isClosed_biUnion fun _ _ => isClosed_Icc

private theorem cube_cover (x : V) : x ∈ geom (cube (fun i => ⌊x i⌋)) :=
  mem_cube.mpr fun i => ⟨Int.floor_le (x i), (Int.lt_floor_add_one (x i)).le⟩

private abbrev Sq := I × I

private def sqBorder : Set Sq :=
  {p | p.1 = 0 ∨ p.1 = 1 ∨ p.2 = 0 ∨ p.2 = 1}

private def low (s : ℝ) := max (2*s-1) 0
private def high (s : ℝ) := min (2*s) 1

private theorem diagBounds (p : Sq) :
    low ((p.1.val+p.2.val)/2) ≤ p.1.val ∧ p.1.val ≤ high ((p.1.val+p.2.val)/2) := by
  have ⟨hu,hU⟩ := p.1.2
  have ⟨hv,hV⟩ := p.2.2
  unfold low high
  exact ⟨max_le (by linarith) hu, le_min (by linarith) hU⟩

private theorem diag_add (s : ℝ) : low s + high s = 2*s := by
  unfold low high
  grind

private theorem diag_mem (s : I) : low s.val ∈ I ∧ high s.val ∈ I := by
  have ⟨hs,hS⟩ := s.property
  unfold low high
  exact ⟨⟨le_max_right _ _, max_le (by linarith) (by norm_num)⟩,
    ⟨le_min (by linarith) (by norm_num), min_le_right _ _⟩⟩

private def diagMap (p : Sq) : Sq :=
  let t := p.1.val
  let s := p.2.val
  let a := high s
  let b := low s
  (⟨a - t*(a-b), by
      have ⟨⟨hb,hB⟩,⟨ha,hA⟩⟩ := diag_mem p.2
      have ⟨ht,hT⟩ := p.1.2
      constructor <;> nlinarith⟩,
   ⟨b + t*(a-b), by
      have ⟨⟨hb,hB⟩,⟨ha,hA⟩⟩ := diag_mem p.2
      have ⟨ht,hT⟩ := p.1.2
      constructor <;> nlinarith⟩)

private theorem diag_cont : Continuous diagMap := by
  unfold diagMap high low
  exact (by fun_prop : Continuous fun p : Sq =>
    min (2*p.2.val) 1 - p.1.val*(min (2*p.2.val) 1 - max (2*p.2.val-1) 0)).subtype_mk _
    |>.prodMk ((by fun_prop : Continuous fun p : Sq =>
      max (2*p.2.val-1) 0 + p.1.val*(min (2*p.2.val) 1 - max (2*p.2.val-1) 0)).subtype_mk _)

private theorem diag_sum (p : Sq) : (diagMap p).1.val + (diagMap p).2.val = 2*p.2.val := by
  dsimp [diagMap]
  linarith [diag_add p.2.val]

private theorem diag_surj : Function.Surjective diagMap := by
  intro p
  let s : I := ⟨(p.1.val+p.2.val)/2, by
    have ⟨hu,hU⟩ := p.1.2
    have ⟨hv,hV⟩ := p.2.2
    constructor <;> linarith⟩
  let a := high s.val
  let b := low s.val
  have ⟨hb,ha⟩ : b ≤ p.1.val ∧ p.1.val ≤ a := diagBounds p
  by_cases h : a = b
  · refine ⟨(0,s), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change a - (0 : ℝ)*(a-b) = p.1.val
      linarith
    · change b + (0 : ℝ)*(a-b) = p.2.val
      have hsum := diag_add s.val
      change b+a = 2*((p.1.val+p.2.val)/2) at hsum
      linarith
  · have hd : 0 < a-b := sub_pos.mpr (lt_of_le_of_ne (hb.trans ha) (Ne.symm h))
    let t : I := ⟨(a-p.1.val)/(a-b), ⟨div_nonneg (sub_nonneg.mpr ha) hd.le,
      (div_le_iff₀ hd).mpr (by linarith)⟩⟩
    have ht : t.val*(a-b) = a-p.1.val := div_mul_cancel₀ _ hd.ne'
    refine ⟨(t,s), Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change a-t.val*(a-b) = p.1.val
      linarith
    · change b+t.val*(a-b) = p.2.val
      have hsum := diag_add s.val
      change b+a = 2*((p.1.val+p.2.val)/2) at hsum
      linarith

private theorem diag_end (t : I) :
    diagMap (t,0) = (0,0) ∧ diagMap (t,1) = (1,1) := by
  constructor <;> apply Prod.ext <;> apply Subtype.ext <;>
    norm_num [diagMap, low, high]

private theorem diag_side (s : I) : diagMap (0,s) ∈ sqBorder ∧ diagMap (1,s) ∈ sqBorder := by
  unfold sqBorder
  by_cases h : 2*s.val ≤ 1
  · have h' : low s.val = 0 := max_eq_right (by linarith)
    constructor
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext (by simp [diagMap, h']))))
    · exact Or.inl (Subtype.ext (by simp [diagMap, h']))
  · have h' : high s.val = 1 := min_eq_right (by linarith)
    constructor
    · exact Or.inr (Or.inl (Subtype.ext (by simp [diagMap, h'])))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext (by simp [diagMap, h']))))

private theorem diag_nondeg {s : I} (h₀ : s ≠ 0) (h₁ : s ≠ 1) :
    low s.val < high s.val := by
  have hs₀ : 0 < s.val := lt_of_le_of_ne s.2.1 (fun h => h₀ (Subtype.ext h.symm))
  have hs₁ : s.val < 1 := lt_of_le_of_ne s.2.2 (fun h => h₁ (Subtype.ext h))
  exact max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) zero_lt_one)

private theorem diag_interior {t s : I} (ht₀ : t ≠ 0) (ht₁ : t ≠ 1)
    (hs₀ : s ≠ 0) (hs₁ : s ≠ 1) : diagMap (t,s) ∉ sqBorder := by
  have hd := diag_nondeg hs₀ hs₁
  have h0 : 0 < t.val := lt_of_le_of_ne t.2.1 (fun h => ht₀ (Subtype.ext h.symm))
  have h1 : t.val < 1 := lt_of_le_of_ne t.2.2 (fun h => ht₁ (Subtype.ext h))
  have ht := mul_pos h0 (sub_pos.mpr hd)
  have hT := mul_pos (sub_pos.mpr h1) (sub_pos.mpr hd)
  have ⟨⟨hb,hB⟩,⟨ha,hA⟩⟩ := diag_mem s
  intro h
  rcases h with h | h | h | h <;>
    have he := congrArg Subtype.val h <;> dsimp [diagMap] at he <;> nlinarith

/-- A loop on the four sides of a square extends over the square. -/
private theorem square_extension {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (f : C(sqBorder,Z)) : ∃ g : C(Sq,Z), ∀ p : sqBorder, g p = f p := by
  let φ (b : I) (hb : ∀ s, diagMap (b,s) ∈ sqBorder) : C(I,Z) :=
    ⟨fun s => f ⟨diagMap (b,s), hb s⟩,
      f.continuous.comp ((diag_cont.comp (continuous_const.prodMk continuous_id)).subtype_mk _)⟩
  let z₀ := f ⟨(0,0), Or.inl rfl⟩
  let z₁ := f ⟨(1,1), Or.inr (Or.inl rfl)⟩
  let path (b : I) (hb : ∀ s, diagMap (b,s) ∈ sqBorder) : Path z₀ z₁ :=
    ⟨φ b hb,
      congrArg f (Subtype.ext (diag_end b).1),
      congrArg f (Subtype.ext (diag_end b).2)⟩
  let P := path 0 (fun s => (diag_side s).1)
  let Q := path 1 (fun s => (diag_side s).2)
  obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic P Q
  have hfib (p q : Sq) (he : diagMap p = diagMap q) : H p = H q := by
    have hs : p.2 = q.2 := by
      apply Subtype.ext
      linarith [diag_sum p, diag_sum q,
        congrArg (fun r : Sq => r.1.val+r.2.val) he]
    obtain ⟨t,s⟩ := p
    obtain ⟨u,w⟩ := q
    change s = w at hs
    subst w
    by_cases h₀ : s = 0
    · subst s
      simp
    by_cases h₁ : s = 1
    · subst s
      simp
    have he' := congrArg (fun r : Sq => r.1.val) he
    change high s.val - t.val*(high s.val - low s.val) =
      high s.val - u.val*(high s.val - low s.val) at he'
    have htu : t = u := Subtype.ext
      (mul_right_cancel₀ (sub_ne_zero.mpr (diag_nondeg h₀ h₁).ne') (by linarith))
    subst u
    rfl
  classical
  let g : Sq → Z := fun x => H ((diag_surj x).choose)
  have hg (p : Sq) : g (diagMap p) = H p :=
    hfib _ _ (diag_surj (diagMap p)).choose_spec
  have hquot := (diag_cont.isClosedMap).isQuotientMap diag_cont diag_surj
  refine ⟨⟨g, hquot.continuous_iff.mpr (H.continuous.congr (fun p => (hg p).symm))⟩, ?_⟩
  intro x
  obtain ⟨⟨t,s⟩,h⟩ := diag_surj x.val
  change g x.val = f x
  rw [← h, hg]
  have aux (hb : t = 0 ∨ t = 1) : H (t,s) = f x := by
    rcases hb with rfl | rfl
    · exact (H.apply_zero s).trans (congrArg f (Subtype.ext h))
    · exact (H.apply_one s).trans (congrArg f (Subtype.ext h))
  by_cases h₀ : s = 0
  · subst s
    rw [Path.Homotopy.source H t]
    exact congrArg f (Subtype.ext ((diag_end t).1.symm.trans h))
  by_cases h₁ : s = 1
  · subst s
    rw [Path.Homotopy.target H t]
    exact congrArg f (Subtype.ext ((diag_end t).2.symm.trans h))
  by_cases ht : t = 0
  · exact aux (Or.inl ht)
  by_cases hu : t = 1
  · exact aux (Or.inr hu)
  exact False.elim (diag_interior ht hu h₀ h₁ (h ▸ x.property))

private def box₁ : Set V := Icc 0 (fun _ => 1)
private def retained₁ (i : Fin 3) : Set V :=
  {x ∈ box₁ | x i = 1 ∨ ∃ j ≠ i, x j = 0 ∨ x j = 1}

private noncomputable def gauge (i j : Fin 3) (x : V) : ℝ :=
  if j = i then (x j+1)/2 else 2*|x j-1/2|

private theorem gauge_cont (i j : Fin 3) : Continuous (gauge i j) := by
  unfold gauge
  split <;> fun_prop

private noncomputable def denom (i : Fin 3) : V → ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (gauge i)

private theorem denom_cont (i : Fin 3) : Continuous (denom i) :=
  Continuous.finset_sup' _ (fun j _ => gauge_cont i j)

private theorem gauge_le (i j : Fin 3) (x : V) : gauge i j x ≤ denom i x := by
  exact Finset.le_sup' (gauge i · x) (Finset.mem_univ j)

private theorem retract₁ (i : Fin 3) :
    ∃ r : V → V, ContinuousOn r box₁ ∧ MapsTo r box₁ (retained₁ i) ∧
      EqOn r id (retained₁ i) := by
  let D := denom i
  let r (x : V) (j : Fin 3) : ℝ :=
    if j = i then (x j+1)/D x - 1 else (x j-1/2)/D x + 1/2
  have hD₀ (x : V) (hx : x ∈ box₁) : 0 < D x := by
    have h := gauge_le i i x
    have hx₀ : 0 ≤ x i := hx.1 i
    simp [gauge] at h
    change (x i+1)/2 ≤ D x at h
    linarith
  have hD₁ (x : V) (hx : x ∈ box₁) : D x ≤ 1 := by
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (f := fun j => gauge i j x)
      (s := Finset.univ) Finset.univ_nonempty
    change D x = gauge i j x at hj
    rw [hj]
    have h₀ : 0 ≤ x j := hx.1 j
    have h₁ : x j ≤ 1 := hx.2 j
    by_cases h : j = i
    · subst j
      simp [gauge]
      linarith
    · simp only [gauge, if_neg h]
      have hab : |x j - 1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
  refine ⟨r, continuousOn_pi.mpr (fun j => ?_), ?_, ?_⟩
  · dsimp [r]
    have hv : Continuous fun x : V => x j := continuous_apply j
    by_cases h : j = i
    · simp only [if_pos h]
      exact (((hv.add continuous_const).continuousOn.div (denom_cont i).continuousOn
        (fun x hx => (hD₀ x hx).ne')).sub continuousOn_const)
    · simp only [if_neg h]
      exact (((hv.sub continuous_const).continuousOn.div (denom_cont i).continuousOn
        (fun x hx => (hD₀ x hx).ne')).add continuousOn_const)
  · intro x hx
    have hd := hD₀ x hx
    have hD := hD₁ x hx
    have hb (j : Fin 3) : 0 ≤ r x j ∧ r x j ≤ 1 := by
      have h := gauge_le i j x
      have hx₀ : 0 ≤ x j := hx.1 j
      by_cases he : j = i
      · simp [r, gauge, he] at h ⊢
        constructor
        · have hh := (le_div_iff₀ hd).mpr (show 1 * D x ≤ x i + 1 by simpa [he] using hD.trans (by linarith : 1 ≤ x j+1))
          linarith
        · have hh := (div_le_iff₀ hd).mpr (show x i + 1 ≤ 2 * D x by linarith)
          linarith
      · simp only [r, gauge, if_neg he] at h ⊢
        have ha : |x j - 1/2| ≤ D x / 2 := by linarith
        obtain ⟨ha₀, ha₁⟩ := abs_le.mp ha
        have hl := (le_div_iff₀ hd).mpr (show (-1/2)*D x ≤ x j - 1/2 by linarith)
        have hu := (div_le_iff₀ hd).mpr (show x j - 1/2 ≤ (1/2)*D x by linarith)
        constructor <;> linarith
    refine ⟨⟨fun j => (hb j).1, fun j => (hb j).2⟩, ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (f := fun j => gauge i j x)
      (s := Finset.univ) Finset.univ_nonempty
    change D x = gauge i j x at hj
    by_cases he : j = i
    · subst j
      left
      simp [gauge] at hj
      simp [r]
      have h := (div_eq_iff hd.ne').mpr (show x i + 1 = 2 * D x by linarith)
      linarith
    · right
      refine ⟨j, he, ?_⟩
      simp only [r, gauge, if_neg he] at hj ⊢
      rcases le_total (x j) (1/2) with h | h
      · rw [abs_of_nonpos (sub_nonpos.mpr h)] at hj
        left
        have h' := (div_eq_iff hd.ne').mpr (show x j - 1/2 = (-1/2) * D x by linarith)
        linarith
      · rw [abs_of_nonneg (sub_nonneg.mpr h)] at hj
        right
        have h' := (div_eq_iff hd.ne').mpr (show x j - 1/2 = (1/2) * D x by linarith)
        linarith
  · intro x hx
    have hD : D x = 1 := by
      apply le_antisymm (hD₁ x hx.1)
      rcases hx.2 with hi | ⟨j, hj, h | h⟩
      · simpa [gauge, hi] using gauge_le i i x
      · have hg := gauge_le i j x
        have he : gauge i j x = 1 := by
          norm_num [gauge, hj, h, abs_of_nonneg, abs_of_nonpos]
        exact he ▸ hg
      · have hg := gauge_le i j x
        have he : gauge i j x = 1 := by
          norm_num [gauge, hj, h, abs_of_nonneg, abs_of_nonpos]
        exact he ▸ hg
    funext j
    by_cases h : j = i <;> simp [r, h, hD]

private def rest (a : Addr) (i : Fin 3) (b : Bool) : Set V :=
  {x | ∃ j s, (j,s) ≠ (i,b) ∧ x ∈ geom (cap (cube a) j s)}

private def twist (i : Fin 3) (b : Bool) (x : V) (j : Fin 3) : ℝ :=
  if j = i ∧ b = true then 1 - x j else x j

private theorem twist_cont (i : Fin 3) (b : Bool) : Continuous (twist i b) := by
  apply continuous_pi
  intro j
  unfold twist
  split <;> fun_prop

private theorem twist_twist (i : Fin 3) (b : Bool) (x : V) :
    twist i b (twist i b x) = x := by
  funext j
  by_cases h : j = i ∧ b = true <;> simp [twist,h]

private theorem twist_mem {i : Fin 3} {b : Bool} {x : V} (hx : x ∈ box₁) :
    twist i b x ∈ box₁ := by
  have hb (j : Fin 3) : 0 ≤ twist i b x j ∧ twist i b x j ≤ 1 := by
    have h₀ : 0 ≤ x j := hx.1 j
    have h₁ : x j ≤ 1 := hx.2 j
    unfold twist
    split
    · constructor <;> linarith
    · exact ⟨h₀,h₁⟩
  exact ⟨fun j => (hb j).1, fun j => (hb j).2⟩

private theorem retract_cube (a : Addr) (i : Fin 3) (b : Bool) :
    ∃ r : V → V, ContinuousOn r (geom (cube a)) ∧
      MapsTo r (geom (cube a)) (rest a i b) ∧ EqOn r id (rest a i b) := by
  let A : V := fun j => a j
  let F : V → V := fun x => twist i b (x-A)
  let G : V → V := fun x => twist i b x + A
  have hGF (x : V) : G (F x) = x := by
    simp [F,G,twist_twist]
  have hf : Continuous F := (twist_cont i b).comp (continuous_id.sub continuous_const)
  have hg : Continuous G := (twist_cont i b).add continuous_const
  have hF : MapsTo F (geom (cube a)) box₁ := by
    intro x hx
    apply twist_mem
    have h := mem_cube.mp hx
    exact ⟨fun j => sub_nonneg.mpr (h j).1,
      fun j => sub_le_iff_le_add.mpr (by linarith [(h j).2])⟩
  have hG : MapsTo G box₁ (geom (cube a)) := by
    intro x hx
    have hh := twist_mem (i := i) (b := b) hx
    apply mem_cube.mpr
    intro j
    change _ ≤ twist i b x j + (a j : ℝ) ∧ twist i b x j + (a j : ℝ) ≤ _
    exact ⟨by linarith [show 0 ≤ twist i b x j from hh.1 j],
      by linarith [show twist i b x j ≤ 1 from hh.2 j]⟩
  have hG' : MapsTo G (retained₁ i) (rest a i b) := by
    intro x hx
    have hxG := hG hx.1
    rcases hx.2 with h | ⟨j,hj,h | h⟩
    · refine ⟨i, !b, by cases b <;> simp, (mem_cap (Finset.mem_univ i)).mpr ⟨hxG, ?_⟩⟩
      cases b <;> simp [G,A,twist,h,cube,add_comm]
    · refine ⟨j,false,fun he => hj (congrArg Prod.fst he),
        (mem_cap (Finset.mem_univ j)).mpr ⟨hxG, by simp [G,A,twist,hj,h,cube]⟩⟩
    · refine ⟨j,true,fun he => hj (congrArg Prod.fst he),
        (mem_cap (Finset.mem_univ j)).mpr ⟨hxG, by simp [G,A,twist,hj,h,cube,add_comm]⟩⟩
  have hF' : MapsTo F (rest a i b) (retained₁ i) := by
    rintro x ⟨j,s,hs,hx⟩
    have hh := (mem_cap (Finset.mem_univ j)).mp hx
    refine ⟨hF hh.1, ?_⟩
    by_cases he : j = i
    · subst j
      left
      cases b <;> cases s <;> simp_all [F,A,twist,cube]
    · right
      refine ⟨j, he, ?_⟩
      cases s <;> have hh' := hh.2 <;> simp [cube] at hh' <;>
        simp [F,A,twist,he,hh']
  obtain ⟨r,hr,hrm,hre⟩ := retract₁ i
  refine ⟨G ∘ r ∘ F, hg.continuousOn.comp (hr.comp hf.continuousOn hF)
    (mapsTo_univ _ _), hG'.comp (hrm.comp hF), ?_⟩
  intro x hx
  exact (congrArg G (hre (hF' hx))).trans (hGF x)

private theorem core_or_rest {x : V} {a : Addr} {i : Fin 3} {b : Bool}
    (hx : x ∈ geom (cube a)) :
    x ∈ rest a i b ∨ x ∈ core (cube a) ∨ x ∈ core (cap (cube a) i b) := by
  by_cases hh : x ∈ core (cube a)
  · exact Or.inr (Or.inl hh)
  obtain ⟨j,hj,s,hs⟩ := not_core hx hh
  by_cases he : (j,s) = (i,b)
  · obtain ⟨he₁,he₂⟩ := Prod.mk.inj he
    subst j
    subst s
    by_cases he' : x ∈ core (cap (cube a) i b)
    · exact Or.inr (Or.inr he')
    obtain ⟨k,hk,t,ht⟩ := not_core hs he'
    have hk' : k ≠ i := (Finset.mem_erase.mp hk).1
    refine Or.inl ⟨k,t,fun e => hk' (congrArg Prod.fst e), ?_⟩
    apply (mem_cap (Finset.mem_univ k)).mpr
    exact ⟨hx, by simpa [cap, Function.update_of_ne hk'] using ((mem_cap hk).mp ht).2⟩
  · exact Or.inl ⟨j,s,he,hs⟩

private theorem glue {Z : Type*} [TopologicalSpace Z] {D C : Set V} {f g : V → Z}
    (hD : IsClosed D) (hC : IsClosed C) (hf : ContinuousOn f D)
    (hg : ContinuousOn g C) (he : EqOn f g (D ∩ C)) :
    ∃ p : V → Z, ContinuousOn p (D ∪ C) ∧ EqOn p f D ∧ EqOn p g C := by
  classical
  let p := D.piecewise f g
  have h₁ : EqOn p f D := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have h₂ : EqOn p g C := fun x hx => by
    by_cases hy : x ∈ D
    · exact (h₁ hy).trans (he ⟨hy,hx⟩)
    · exact piecewise_eq_of_notMem _ _ _ hy
  exact ⟨p, (hf.congr h₁).union_of_isClosed (hg.congr h₂) hD hC, h₁, h₂⟩

private def read (c : Cell) (x : geom c) (i : Fin 3) : I :=
  ⟨x.val i - c.lo i, ⟨sub_nonneg.mpr (x.2.1 i), by
    have hh := x.2.2 i
    change x.val i ≤ (c.lo i : ℝ) + width c i at hh
    linarith [(width_le c i).2]⟩⟩

private theorem read_cont (c : Cell) (i : Fin 3) : Continuous (fun x => read c x i) := by
  exact (((continuous_apply i).comp continuous_subtype_val).sub continuous_const).subtype_mk _

private theorem fixed_coord {c : Cell} {x : V} (hx : x ∈ geom c) {i : Fin 3}
    (hi : i ∉ c.live) : x i = c.lo i :=
  le_antisymm (by simpa [width, hi] using hx.2 i) (hx.1 i)

private theorem read_edge {c : Cell} {x : geom c} {i : Fin 3} (hi : i ∈ c.live) :
    (read c x i = 0 ∨ read c x i = 1) ↔
      ¬ ((c.lo i : ℝ) < x.val i ∧ x.val i < c.lo i + 1) := by
  have h₀ := x.2.1 i
  have h₁ : x.val i ≤ (c.lo i : ℝ) + 1 := by simpa [width, hi] using x.2.2 i
  have e₀ : read c x i = 0 ↔ x.val i = (c.lo i : ℝ) := by
    rw [← Subtype.coe_inj]
    change x.val i - c.lo i = 0 ↔ _
    exact sub_eq_zero
  have e₁ : read c x i = 1 ↔ x.val i = (c.lo i : ℝ) + 1 := by
    rw [← Subtype.coe_inj]
    change x.val i - c.lo i = 1 ↔ _
    exact sub_eq_iff_eq_add'.trans (by rw [add_comm])
  change (c.lo i : ℝ) ≤ x.val i at h₀
  rw [e₀,e₁]
  constructor
  · rintro (h | h) hh <;> linarith [hh.1, hh.2]
  · intro h
    by_cases h' : x.val i = (c.lo i : ℝ)
    · exact Or.inl h'
    · exact Or.inr (le_antisymm h₁ (le_of_not_gt fun hh => h ⟨lt_of_le_of_ne h₀ (Ne.symm h'), hh⟩))

private theorem on_cell {Z : Type*} [TopologicalSpace Z] (c : Cell) (f : V → Z)
    (h : C(geom c,Z))
    (he : ∀ x : geom c, x.val ∉ core c → h x = f x) :
    ∃ g : V → Z, ContinuousOn g (geom c) ∧ EqOn g f (geom c \ core c) := by
  classical
  let g : V → Z := fun x => if hx : x ∈ geom c then h ⟨x,hx⟩ else f x
  exact ⟨g, continuousOn_iff_continuous_domRestrict.mpr (h.continuous.congr
    fun x => by simp [g, x.2]), fun x hx => by simpa [g, hx.1] using he ⟨x,hx.1⟩ hx.2⟩

private theorem fill_low {Z : Type*} [TopologicalSpace Z] [SimplyConnectedSpace Z]
    (c : Cell) (hc : c.live ≠ Finset.univ) (f : V → Z)
    (hf : ContinuousOn f (geom c \ core c)) :
    ∃ g : V → Z, ContinuousOn g (geom c) ∧ EqOn g f (geom c \ core c) := by
  classical
  by_cases h0 : c.live = ∅
  · exact ⟨fun _ => f fun j => c.lo j, continuousOn_const, fun x hx =>
      False.elim (hx.2 ⟨hx.1, by simp [h0]⟩)⟩
  have hc₂ : c.live.card ≤ 2 := by
    have hh := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hc)
    have hhh : Fintype.card (Fin 3) = 3 := by simp
    simp only [Finset.card_univ, hhh] at hh
    omega
  by_cases h1 : c.live.card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp h1
    let P (t : I) : V := fun j => c.lo j + if j = i then t.val else 0
    have hm (x : geom c) : P (read c x i) = x.val := by
      funext j
      by_cases h : j = i
      · subst j; simp [P,read]
      · simp [P, h, (fixed_coord (i := j) x.2 (by simp [hi,h])).symm]
    let p : Path (f (P 0)) (f (P 1)) := PathConnectedSpace.somePath _ _
    refine on_cell c f ⟨fun x => p (read c x i), p.continuous.comp (read_cont c i)⟩ ?_
    intro x hx
    have hx' : ¬ ((c.lo i : ℝ) < x.val i ∧ x.val i < c.lo i + 1) := by
      simpa [core, x.2, hi] using hx
    rcases (read_edge (x := x) (by simp [hi])).mpr hx' with h | h
    · change p (read c x i) = f x.val
      rw [h, p.source, ← hm x, h]
    · change p (read c x i) = f x.val
      rw [h, p.target, ← hm x, h]
  have h2 : c.live.card = 2 := by
    have hne : c.live.card ≠ 0 := by simpa using h0
    omega
  obtain ⟨i,j,hij,hij'⟩ := Finset.card_eq_two.mp h2
  let P (p : Sq) : V := fun k => c.lo k + if k = i then p.1.val else if k = j then p.2.val else 0
  have hP : Continuous P := by
    apply continuous_pi
    intro k
    by_cases hk : k = i
    · simp only [P, if_pos hk]; fun_prop
    · by_cases hk' : k = j
      · simp only [P, if_neg hk, if_pos hk']; fun_prop
      · simp [P,hk,hk']; fun_prop
  have hPm (p : Sq) : P p ∈ geom c := by
    constructor <;> intro k <;> by_cases hk : k = i
    · simp [P,hk,p.1.2.1]
    · by_cases hk' : k = j <;> simp [P,hk,hk',hij.symm,p.2.2.1]
    · simp [P,hk,width,hij',p.1.2.2]
    · by_cases hk' : k = j <;> simp [P,hk,hk',hij.symm,width,hij',p.2.2.2]
  have hPb (p : sqBorder) : P p.val ∈ geom c \ core c := by
    refine ⟨hPm p.val, fun h => ?_⟩
    have hi := h.2 i (by simp [hij'])
    have hj := h.2 j (by simp [hij'])
    rcases p.2 with hh | hh | hh | hh <;>
      simp [P, hij.symm, hh] at hi hj
  let f' : C(sqBorder,Z) :=
    ⟨fun p => f (P p.val), continuousOn_iff_continuous_domRestrict.mp
      (hf.comp hP.continuousOn fun _ hx => hPb ⟨_,hx⟩)⟩
  obtain ⟨g,hg⟩ := square_extension f'
  refine on_cell c f ⟨fun x => g (read c x i, read c x j),
    g.continuous.comp ((read_cont c i).prodMk (read_cont c j))⟩ ?_
  intro x hx
  have hm : P (read c x i, read c x j) = x.val := by
    funext k
    by_cases hk : k = i
    · subst k; simp [P,read]
    by_cases hk' : k = j
    · subst k; simp [P,read,hij.symm]
    · simp [P,hk,hk',(fixed_coord (i := k) x.2 (by simp [hij',hk,hk'])).symm]
  have hb : (read c x i, read c x j) ∈ sqBorder := by
    have hn : ¬ (((c.lo i : ℝ) < x.val i ∧ x.val i < c.lo i + 1) ∧
      ((c.lo j : ℝ) < x.val j ∧ x.val j < c.lo j + 1)) := by
      simpa [core, x.2, hij', Finset.forall_mem_insert] using hx
    have hi := read_edge (x := x) (i := i) (by simp [hij'])
    have hj := read_edge (x := x) (i := j) (by simp [hij'])
    exact (or_assoc.mp ((or_congr hi hj).mpr (not_and_or.mp hn)))
  exact (hg ⟨_,hb⟩).trans (congrArg f hm)

private theorem carrier_mono {S T : Finset Cell} (h : S ⊆ T) : carrier S ⊆ carrier T := by
  intro x hx
  obtain ⟨c,hc,hxc⟩ := mem_carrier.mp hx
  exact mem_carrier.mpr ⟨c,h hc,hxc⟩

private theorem carrier_erase_union {S : Finset Cell} {c : Cell} (hc : c ∈ S) :
    carrier (S.erase c) ∪ geom c = carrier S := by
  ext x
  constructor
  · rintro (h | h)
    · exact carrier_mono (Finset.erase_subset _ _) h
    · exact mem_carrier.mpr ⟨c,hc,h⟩
  · intro hx
    obtain ⟨b,hb,hxb⟩ := mem_carrier.mp hx
    by_cases he : b = c
    · exact Or.inr (he ▸ hxb)
    · exact Or.inl (mem_carrier.mpr ⟨b,Finset.mem_erase.mpr ⟨he,hb⟩,hxb⟩)

private def MapsGrid (U : Set V) (S : Finset Cell) : Prop :=
  ∃ f : V → U, ContinuousOn f (carrier S) ∧
    ∀ a : Addr, cube a ∈ S → geom (cube a) ⊆ U → EqOn (fun x => (f x).val) id (geom (cube a))

-- Once every remaining cube lies inside the target, extend the identity
-- to the exposed cells. A maximal exposed cell has dimension at most two.
private theorem extend_low_complex {U : Set V} [SimplyConnectedSpace U]
    (S : Finset Cell) (hS : closedFaces S)
    (hU : ∀ a : Addr, cube a ∈ S → geom (cube a) ⊆ U) : MapsGrid U S := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  let P := S.filter (fun c => ¬ ∃ a : Addr, cube a ∈ S ∧ geom c ⊆ geom (cube a))
  by_cases hP : P.Nonempty
  · obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image P (fun c => c.live.card) hP
    have ⟨hcS,hcno⟩ := Finset.mem_filter.mp hc
    have hmax' (b : Cell) (hb : b ∈ S) (hs : geom c ⊆ geom b) : b = c := by
      by_contra hn
      have hbP : b ∈ P := Finset.mem_filter.mpr ⟨hb,fun ⟨a,ha,hh⟩ => hcno ⟨a,ha,hs.trans hh⟩⟩
      exact (not_lt_of_ge (hmax b hbP)) (lt_card_of_sub_ne hs (Ne.symm hn))
    have hl : c.live ≠ Finset.univ := by
      intro he
      have h : c = cube c.lo := by cases c; simp_all [cube]
      exact hcno ⟨c.lo,h ▸ hcS,h ▸ Subset.rfl⟩
    have hSf : closedFaces (S.erase c) := by
      intro b hb d hd
      have hb' := Finset.mem_erase.mp hb
      refine Finset.mem_erase.mpr ⟨?_,hS hb'.2 hd⟩
      intro he
      subst d
      exact hb'.1 (hmax' b hb'.2 hd)
    obtain ⟨f,hf,hfid⟩ := ih (S.erase c) (Finset.erase_ssubset hcS) hSf
      (fun a ha => hU a (Finset.mem_erase.mp ha).2)
    have hs : geom c \ core c ⊆ carrier (S.erase c) := by
      intro x hx
      obtain ⟨i,hi,b,hx'⟩ := not_core hx.1 hx.2
      have hcapne : cap c i b ≠ c := by
        intro he
        have hn : i ∉ (cap c i b).live := by simp [cap]
        rw [he] at hn
        exact hn hi
      exact mem_carrier.mpr ⟨_, Finset.mem_erase.mpr ⟨hcapne,hS hcS (cap_subset c hi b)⟩, hx'⟩
    obtain ⟨g,hg,hge⟩ := fill_low c hl f (hf.mono hs)
    have he : EqOn f g (carrier (S.erase c) ∩ geom c) := by
      intro x hx
      refine (hge ⟨hx.2, fun hh => ?_⟩).symm
      obtain ⟨b,hb,hxb⟩ := mem_carrier.mp hx.1
      have hb' := Finset.mem_erase.mp hb
      exact hb'.1 (hmax' b hb'.2 (core_sub hh hxb))
    obtain ⟨p,hp,hpf,-⟩ := glue (carrier_closed _) isClosed_Icc hf hg he
    refine ⟨p, carrier_erase_union hcS ▸ hp, fun a ha hau x hx => ?_⟩
    have hae : cube a ≠ c := by
      intro h
      apply hl
      rw [← h]
      rfl
    have ha' := Finset.mem_erase.mpr ⟨hae,ha⟩
    change (p x).val = x
    rw [hpf (mem_carrier.mpr ⟨_,ha',hx⟩)]
    exact hfid a ha' hau hx
  · have hs : carrier S ⊆ U := by
      intro x hx
      obtain ⟨c,hc,hxc⟩ := mem_carrier.mp hx
      have he : ∃ a : Addr, cube a ∈ S ∧ geom c ⊆ geom (cube a) := by
        by_contra hn
        exact hP ⟨c, Finset.mem_filter.mpr ⟨hc,hn⟩⟩
      obtain ⟨a,ha,hh⟩ := he
      exact hU a ha (hh hxc)
    let p : V → U := fun x => if hx : x ∈ U then ⟨x,hx⟩ else Classical.choice inferInstance
    have he (x : V) (hx : x ∈ carrier S) : p x = ⟨x,hs hx⟩ := by simp [p,hs hx]
    refine ⟨p, continuousOn_iff_continuous_domRestrict.mpr ?_, fun a ha h x hx => ?_⟩
    · exact (continuous_subtype_val.subtype_mk (fun x => hs x.2)).congr fun x => (he x x.2).symm
    · exact congrArg Subtype.val (he x (mem_carrier.mpr ⟨_,ha,hx⟩))

private theorem cube_locallyFinite : LocallyFinite (fun a : Addr => geom (cube a)) := by
  intro x
  refine ⟨ball x 1, ball_mem_nhds x zero_lt_one, ?_⟩
  let A : Addr := fun i => ⌊x i⌋ - 2
  let B : Addr := fun i => ⌊x i⌋ + 2
  refine (Set.finite_Icc A B).subset ?_
  rintro a ⟨y,hy,hy'⟩
  have hdist := (dist_pi_lt_iff zero_lt_one).mp hy'
  have hcoord (i : Fin 3) : A i ≤ a i ∧ a i ≤ B i := by
    have hh := (mem_cube.mp hy) i
    have hd := abs_lt.mp (by simpa [Real.dist_eq] using hdist i)
    have hl : ((A i : ℤ) : ℝ) ≤ a i := by
      simp only [A, Int.cast_sub, Int.cast_ofNat]
      linarith [Int.floor_le (x i), hh.2, hd.1]
    have hr : (a i : ℝ) ≤ (B i : ℤ) := by
      simp only [B, Int.cast_add, Int.cast_ofNat]
      linarith [Int.lt_floor_add_one (x i), hh.1, hd.2]
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩
  exact ⟨fun i => (hcoord i).1, fun i => (hcoord i).2⟩

private theorem incident_cubes {x : V} {S : Finset Cell} {a b : Addr}
    (ha : x ∈ geom (cube a)) (hb : x ∈ geom (cube b)) (haS : cube a ∈ S)
    (hs : ∀ k : Addr, cube k ∈ S → x ∈ geom (cube k) →
      ∀ i r, cube (step k i r) ∈ S) :
    cube b ∈ S := by
  classical
  let mix (T : Finset (Fin 3)) : Addr := fun i => if i ∈ T then b i else a i
  have hm (T : Finset (Fin 3)) : x ∈ geom (cube (mix T)) :=
    mem_cube.mpr fun i => by by_cases hi : i ∈ T <;> simp [mix,hi,mem_cube.mp ha i,mem_cube.mp hb i]
  have hd (i : Fin 3) : b i = a i ∨ b i = a i+1 ∨ b i = a i-1 := by
    have ⟨h₁,h₂⟩ := mem_cube.mp ha i
    have ⟨h₃,h₄⟩ := mem_cube.mp hb i
    have he : b i ≤ a i + 1 := by exact_mod_cast h₃.trans h₂
    have hf : a i ≤ b i + 1 := by exact_mod_cast h₁.trans h₄
    omega
  have hT (T : Finset (Fin 3)) : cube (mix T) ∈ S := by
    induction T using Finset.induction_on with
    | empty => simpa [mix] using haS
    | insert i T hi ih =>
      have aux (r : Bool) (hr : b i = a i + if r then 1 else -1) :
          mix (insert i T) = step (mix T) i r := by
        funext j
        by_cases hj : j = i
        · subst j
          simpa [mix,step,hi] using hr
        · simp [mix,step,hj]
      rcases hd i with h | h | h
      · have he : mix (insert i T) = mix T := by
          funext j
          by_cases hj : j = i
          · subst j; simp [mix,h,hi]
          · simp [mix,hj]
        rw [he]
        exact ih
      · rw [aux true h]
        exact hs _ ih (hm T) i true
      · rw [aux false (by simpa [sub_eq_add_neg] using h)]
        exact hs _ ih (hm T) i false
  simpa [mix] using hT Finset.univ

-- The present and missing cubes cannot meet on the complement: all cubes
-- incident to such a point can be joined by coordinate face steps.
private theorem no_trapped_cubes {U : Set V} (hUc : IsPreconnected Uᶜ) (S : Finset Cell)
    (hE : ∃ z ∉ U, z ∉ carrier S)
    (hn : ∀ a : Addr, cube a ∈ S → ¬ geom (cube a) ⊆ U →
      ∀ i b, cube (step a i b) ∈ S) :
    ∀ a : Addr, cube a ∈ S → geom (cube a) ⊆ U := by
  classical
  let Q := carrier (S.filter fun c => c.live = Finset.univ)
  let P := ⋃ a : {a : Addr // cube a ∉ S}, geom (cube a.val)
  have hQc : IsClosed Q := carrier_closed _
  have hPc : IsClosed P := (cube_locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion
    fun _ => isClosed_Icc
  have hQ {x : V} : x ∈ Q ↔ ∃ a : Addr, cube a ∈ S ∧ x ∈ geom (cube a) := by
    constructor
    · intro hx
      obtain ⟨c,hc,hxc⟩ := mem_carrier.mp hx
      obtain ⟨hc',hcl⟩ := Finset.mem_filter.mp hc
      have he : c = cube c.lo := by cases c; simp_all [cube]
      exact ⟨c.lo,he ▸ hc',he ▸ hxc⟩
    · rintro ⟨a,ha,hxa⟩
      exact mem_carrier.mpr ⟨_,Finset.mem_filter.mpr ⟨ha,rfl⟩,hxa⟩
  have hcov : Uᶜ ⊆ Q ∪ P := by
    intro x _
    let a : Addr := fun i => ⌊x i⌋
    by_cases ha : cube a ∈ S
    · exact Or.inl (hQ.mpr ⟨a,ha,cube_cover x⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨a,ha⟩,cube_cover x⟩)
  have hdis : Disjoint (Uᶜ ∩ Q) (Uᶜ ∩ P) := by
    rw [disjoint_left]
    rintro x ⟨hx,hxQ⟩ ⟨-,hxP⟩
    obtain ⟨a,ha,hxa⟩ := hQ.mp hxQ
    obtain ⟨b,hxb⟩ := mem_iUnion.mp hxP
    exact b.2 (incident_cubes hxa hxb ha fun k hk hkx => hn k hk fun hh => hx (hh hkx))
  have he : Uᶜ ∩ (Q ∩ P) = ∅ := Set.not_nonempty_iff_eq_empty.mp
    (fun ⟨_,hx,hxQ,hxP⟩ => disjoint_left.mp hdis ⟨hx,hxQ⟩ ⟨hx,hxP⟩)
  have ht := isPreconnected_iff_subset_of_disjoint_closed.mp hUc Q P hQc hPc hcov he
  have hnot : ¬ Uᶜ ⊆ Q := by
    rintro h
    obtain ⟨z,hz,hnz⟩ := hE
    obtain ⟨a,ha,hza⟩ := hQ.mp (h hz)
    exact hnz (mem_carrier.mpr ⟨_,ha,hza⟩)
  have hp := ht.resolve_left hnot
  intro a ha x hxa
  by_contra hx
  exact disjoint_left.mp hdis ⟨hx,hQ.mpr ⟨a,ha,hxa⟩⟩ ⟨hx,hp hx⟩

-- Remove one cube and its free face. The retraction onto the other
-- five faces lets us extend the map when the cube is restored.
private theorem grid_extension {U : Set V} [SimplyConnectedSpace U]
    (hUc : IsPreconnected Uᶜ) (S : Finset Cell)
    (hS : closedFaces S) (hE : ∃ z ∉ U, z ∉ carrier S) : MapsGrid U S := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases h : ∃ a : Addr, cube a ∈ S ∧ ¬ geom (cube a) ⊆ U ∧
    ∃ i b, cube (step a i b) ∉ S
  · obtain ⟨a,ha,hbad,i,b,hnot⟩ := h
    let c := cube a
    let d := cap c i b
    have hdc : geom d ⊆ geom c := cap_subset c (Finset.mem_univ i) b
    have hd : d ∈ S := hS ha hdc
    let T := (S.erase c).erase d
    have hTS : T ⊆ S := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hss : T ⊂ S := lt_of_le_of_lt (Finset.erase_subset _ _) (Finset.erase_ssubset ha)
    have hTF : closedFaces T := by
      intro u hu v hv
      obtain ⟨hud,huc,huS⟩ : u ≠ d ∧ u ≠ c ∧ u ∈ S := by simpa [T] using hu
      have hvs := hS huS hv
      have hvd : v ≠ d := by
        intro he
        subst v
        rcases cap_super hv with he | he | he
        · exact hud he
        · exact huc he
        · exact hnot (he ▸ huS)
      have hvc : v ≠ c := fun he => by
        subst v
        exact huc (cube_max hv)
      exact Finset.mem_erase.mpr ⟨hvd,Finset.mem_erase.mpr ⟨hvc,hvs⟩⟩
    obtain ⟨g,hg,hgid⟩ := ih T hss hTF (by
      obtain ⟨z,hz,hnz⟩ := hE
      exact ⟨z,hz,fun hm => hnz (carrier_mono hTS hm)⟩)
    obtain ⟨r,hr,hrm,hrid⟩ := retract_cube a i b
    have hrt : rest a i b ⊆ carrier T := by
      rintro x ⟨j,s,hs,hx⟩
      let u := cap c j s
      have hsub := cap_subset c (Finset.mem_univ j) s
      have huc : u ≠ c := by
        intro he
        have hh : j ∉ u.live := by simp [u,cap]
        exact hh (he.symm ▸ Finset.mem_univ j)
      have hud : u ≠ d := by
        intro he
        by_cases hji : j = i
        · subst j
          have hb' := congrArg (fun v : Cell => v.lo i) he
          cases s <;> cases b <;> simp [u,d,cap] at hb' hs
        · have hz : i ∈ u.live := by simp [u,c,cap,cube,Ne.symm hji]
          have hn : i ∉ d.live := by simp [d,cap]
          exact hn (he ▸ hz)
      exact mem_carrier.mpr ⟨u,Finset.mem_erase.mpr ⟨hud,
        Finset.mem_erase.mpr ⟨huc,hS ha hsub⟩⟩,hx⟩
    have he : EqOn g (g ∘ r) (carrier T ∩ geom c) := by
      intro x hx
      have hxr : x ∈ rest a i b := by
        rcases core_or_rest hx.2 with h | h | h
        · exact h
        all_goals obtain ⟨u,hu,hxu⟩ := mem_carrier.mp hx.1
        all_goals have ⟨hud,huc,huS⟩ : u ≠ d ∧ u ≠ c ∧ u ∈ S := by simpa [T] using hu
        · exact False.elim (huc (cube_max (core_sub h hxu)))
        · rcases cap_super (core_sub h hxu) with he | he | he
          · exact False.elim (hud he)
          · exact False.elim (huc he)
          · exact False.elim (hnot (he ▸ huS))
      exact (congrArg g (hrid hxr)).symm
    obtain ⟨p,hp,hpg,-⟩ := glue (carrier_closed T) isClosed_Icc hg
      (hg.comp hr (fun _ hx => hrt (hrm hx))) he
    have hcu : carrier T ∪ geom c = carrier S := by
      ext x
      constructor
      · rintro (h | h)
        · exact carrier_mono hTS h
        · exact mem_carrier.mpr ⟨c,ha,h⟩
      · intro hx
        obtain ⟨u,hu,hxu⟩ := mem_carrier.mp hx
        by_cases he : u = c
        · exact Or.inr (he ▸ hxu)
        by_cases he' : u = d
        · exact Or.inr (hdc (he' ▸ hxu))
        · exact Or.inl (mem_carrier.mpr ⟨u,Finset.mem_erase.mpr ⟨he',
            Finset.mem_erase.mpr ⟨he,hu⟩⟩,hxu⟩)
    refine ⟨p,hcu ▸ hp,fun k hk hkU x hx => ?_⟩
    have hkc : cube k ≠ c := fun e => hbad (show geom c ⊆ U by rwa [← e])
    have hkd : cube k ≠ d := by
      intro h
      have hh := congrArg (fun c : Cell => c.live) h
      have h' : i ∈ (cube k).live := Finset.mem_univ i
      rw [hh] at h'
      simp [d,cap] at h'
    have hkT := Finset.mem_erase.mpr ⟨hkd,Finset.mem_erase.mpr ⟨hkc,hk⟩⟩
    change (p x).val = x
    rw [hpg (mem_carrier.mpr ⟨_,hkT,hx⟩)]
    exact hgid k hkT hkU hx
  · refine extend_low_complex S hS (no_trapped_cubes hUc S hE ?_)
    intro a ha hbad i b
    by_contra hn
    exact h ⟨a,ha,hbad,i,b,hn⟩

private theorem full_box_extension {U K : Set V} [SimplyConnectedSpace U]
    (hUc : IsPreconnected Uᶜ) (hUb : Bornology.IsBounded U) (hK : IsCompact K)
    (hsmall : ∀ x ∈ K, ∀ y, dist y x ≤ 1 → y ∈ U) :
    ∃ f : C(V,U), ∀ x ∈ K, (f x).val = x := by
  classical
  obtain ⟨KU,hKU⟩ := hUb.exists_norm_le
  obtain ⟨KK,hKK⟩ := hK.isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_int_gt (max 0 (max KU KK))
  have hN₀ : (0 : ℝ) < N := (le_max_left _ _).trans_lt hN
  have hNU : KU < (N : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hN
  have hNK : KK < (N : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hN
  let B : Set V := Icc (fun _ => -(N : ℝ)) (fun _ => (N : ℝ))
  let B' : Set V := Icc (fun _ => -(N : ℝ)-1) (fun _ => (N : ℝ)+1)
  let H : Set Cell := {c | geom c ⊆ B'}
  have hH : H.Finite := by
    let L : Addr := fun _ => -N-1
    let M : Addr := fun _ => N+1
    have hfin : (Icc L M ×ˢ (univ : Set (Finset (Fin 3)))).Finite :=
      (Set.finite_Icc L M).prod (Set.toFinite _)
    apply (hfin.preimage (f := fun c : Cell => (c.lo,c.live)) (by
      intro a _ b _ h
      cases a; cases b; cases Prod.mk.inj h; simp_all)).subset
    intro c hc
    have hs : (fun i => (c.lo i : ℝ)) ∈ geom c :=
      ⟨fun _ => le_rfl,fun i => le_add_of_nonneg_right (width_le c i).1⟩
    have hh := hc hs
    exact ⟨⟨fun i => by
      have h : -(N : ℝ)-1 ≤ (c.lo i : ℝ) := hh.1 i
      exact_mod_cast h,fun i => by
      have h : (c.lo i : ℝ) ≤ (N : ℝ)+1 := hh.2 i
      exact_mod_cast h⟩, trivial⟩
  let S := hH.toFinset
  have hS : closedFaces S := by
    intro c hc d hd
    exact hH.mem_toFinset.mpr (hd.trans (hH.mem_toFinset.mp hc))
  have hsB : carrier S ⊆ B' := by
    intro x hx
    obtain ⟨c,hc,hxc⟩ := mem_carrier.mp hx
    exact (hH.mem_toFinset.mp hc) hxc
  have hA (x : V) (hx : x ∈ B) : cube (fun i => ⌊x i⌋) ∈ S := by
    apply hH.mem_toFinset.mpr
    intro y hy
    have hh := mem_cube.mp hy
    refine ⟨fun i => ?_,fun i => ?_⟩
    · have h := hx.1 i
      change -(N : ℝ) ≤ x i at h
      change -(N : ℝ)-1 ≤ y i
      linarith [Int.lt_floor_add_one (x i), (hh i).1]
    · have h := hx.2 i
      change x i ≤ (N : ℝ) at h
      change y i ≤ (N : ℝ)+1
      linarith [Int.floor_le (x i), (hh i).2]
  have hB : B ⊆ carrier S := fun x hx => mem_carrier.mpr ⟨_,hA x hx,cube_cover x⟩
  let z : V := fun _ => (N : ℝ)+2
  have hE : ∃ z ∉ U, z ∉ carrier S := by
    refine ⟨z,fun hz => ?_,fun hz => ?_⟩
    · have he := (norm_le_pi_norm z (0 : Fin 3)).trans (hKU z hz)
      change ‖(N : ℝ) + 2‖ ≤ KU at he
      rw [Real.norm_eq_abs, abs_of_pos (by linarith)] at he
      linarith
    · have he := (hsB hz).2 (0 : Fin 3)
      change (N : ℝ)+2 ≤ (N : ℝ)+1 at he
      linarith
  obtain ⟨g,hg,hgid⟩ := grid_extension hUc S hS hE
  have hN' : -(N : ℝ) ≤ N := by linarith
  let T : V → V := fun x i => (projIcc (-(N : ℝ)) (N : ℝ) hN' (x i)).val
  have hT : Continuous T := continuous_pi fun i =>
    continuous_subtype_val.comp (continuous_projIcc.comp (continuous_apply i))
  have hTB : MapsTo T univ B := fun x _ =>
    ⟨fun i => (projIcc _ _ hN' (x i)).2.1, fun i => (projIcc _ _ hN' (x i)).2.2⟩
  have hKB : K ⊆ B := by
    intro x hx
    have h₁ (i : Fin 3) : |x i| ≤ KK := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm x i).trans (hKK x hx)
    exact ⟨fun i => by linarith [(abs_le.mp (h₁ i)).1],
      fun i => (abs_le.mp (h₁ i)).2.trans hNK.le⟩
  refine ⟨⟨g ∘ T,continuousOn_univ.mp (hg.comp hT.continuousOn (fun _ hx => hB (hTB hx)))⟩,
    fun x hx => ?_⟩
  have he : T x = x := by
    funext i
    exact congrArg Subtype.val (projIcc_of_mem hN' ⟨(hKB hx).1 i,(hKB hx).2 i⟩)
  have hxc := cube_cover x
  have hinside : geom (cube (fun i => ⌊x i⌋)) ⊆ U := by
    intro y hy
    apply hsmall x hx y
    apply (dist_pi_le_iff zero_le_one).mpr
    intro i
    have h₁ := mem_cube.mp hxc i
    have h₂ := mem_cube.mp hy i
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [h₁.2,h₂.1], by linarith [h₁.1,h₂.2]⟩
  change (g (T x)).val = x
  rw [he]
  exact hgid _ (hA x (hKB hx)) hinside hxc

/-- A compact subset of a simply connected bounded open subset of three
space with connected complement has an extension of its inclusion to all
of three space, taking values in the open subset. -/
private theorem compact_extension_pi {U K : Set V} [SimplyConnectedSpace U]
    (hU : IsOpen U) (hUc : IsPreconnected Uᶜ) (hUb : Bornology.IsBounded U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ f : C(V,U), ∀ x ∈ K, (f x).val = x := by
  obtain ⟨δ,hδ,hth⟩ := hK.exists_thickening_subset_open hU hKU
  have hd : 0 < δ/2 := half_pos hδ
  let F : V ≃ₜ V := Homeomorph.smulOfNeZero (δ/2)⁻¹ (inv_ne_zero hd.ne')
  let A := F.symm ⁻¹' U
  let B := F '' K
  let e : U ≃ₜ A := F.subtype (fun x => by simp [A])
  let hAconn : SimplyConnectedSpace A := e.symm.toHomotopyEquiv.simplyConnectedSpace
  have hAc : IsPreconnected Aᶜ := by
    rw [show Aᶜ = F '' Uᶜ by rw [F.image_eq_preimage_symm]; rfl]
    exact hUc.image F F.continuous.continuousOn
  obtain ⟨r,hr⟩ := hUb.exists_norm_le
  have hAb : Bornology.IsBounded A := by
    apply (isCompact_closedBall (0 : V) r |>.image F.continuous).isBounded.subset
    intro x hx
    have hxu : F.symm x ∈ U := hx
    exact ⟨F.symm x, mem_closedBall_zero_iff.mpr (hr _ hxu), F.apply_symm_apply x⟩
  have hsmall (x : V) (hx : x ∈ B) (y : V) (hy : dist y x ≤ 1) : y ∈ A := by
    obtain ⟨w,hw,hew⟩ := hx
    have hd' : dist (F.symm y) (F.symm x) < δ := by
      change dist ((δ/2)⁻¹⁻¹ • y : V) ((δ/2)⁻¹⁻¹ • x : V) < δ
      rw [inv_inv, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hd,
        ← dist_eq_norm]
      nlinarith
    change F.symm y ∈ U
    apply hth
    refine mem_thickening_iff.mpr ⟨w,hw,?_⟩
    simpa [← hew] using hd'
  obtain ⟨g,hg⟩ := full_box_extension hAc hAb (hK.image F.continuous) hsmall
  refine ⟨⟨fun x => e.symm (g (F x)), e.symm.continuous.comp (g.continuous.comp F.continuous)⟩,
    fun x hx => ?_⟩
  change F.symm (g (F x)).val = x
  rw [hg _ (mem_image_of_mem F hx), F.symm_apply_apply]

open OMA.S_mo_397934

theorem compact_extension {U K : Set E} [SimplyConnectedSpace U]
    (hU : IsOpen U) (hUc : IsPreconnected Uᶜ) (hUb : Bornology.IsBounded U)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ f : C(E,U), ∀ x ∈ K, (f x).val = x := by
  let F : E ≃ₜ V := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).toHomeomorph
  let A := F.symm ⁻¹' U
  let e : U ≃ₜ A := F.subtype (fun x => by simp [A])
  let hAconn : SimplyConnectedSpace A := e.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨r,hr⟩ := hUb.exists_norm_le
  have hAb : Bornology.IsBounded A := by
    apply (isCompact_closedBall (0 : E) r |>.image F.continuous).isBounded.subset
    intro x hx
    have hxu : F.symm x ∈ U := hx
    exact ⟨F.symm x, mem_closedBall_zero_iff.mpr (hr _ hxu),F.apply_symm_apply x⟩
  have hAc : IsPreconnected Aᶜ := by
    rw [show Aᶜ = F '' Uᶜ by rw [F.image_eq_preimage_symm]; rfl]
    exact hUc.image F F.continuous.continuousOn
  have hsub : F '' K ⊆ A := by
    rintro x ⟨y,hy,rfl⟩
    simpa [A] using hKU hy
  obtain ⟨g,hg⟩ := compact_extension_pi (hU.preimage F.symm.continuous) hAc hAb
    (hK.image F.continuous) hsub
  refine ⟨⟨fun x => e.symm (g (F x)), e.symm.continuous.comp (g.continuous.comp F.continuous)⟩,
    fun x hx => ?_⟩
  change F.symm (g (F x)).val = x
  rw [hg _ (mem_image_of_mem F hx), F.symm_apply_apply]

end OMA.Grid397934

open Set Filter InnerProductSpace Metric
open scoped ContDiff Topology Manifold

namespace OMA.Mo397934
open OMA.S_mo_397934

/-- Replace a continuous nonvanishing field on a compact set by a smooth one
that agrees with the prescribed smooth field on the closed boundary subset. -/
theorem smooth_nonzero_of_agrees_in_angle {s A : Set E} {F N : E → E}
    (hs : IsCompact s) (hA : IsClosed A)
    (hF : ContinuousOn F s) (hF₀ : ∀ x ∈ s, F x ≠ 0)
    (hN : ContDiff ℝ ∞ N)
    (hAs : A ⊆ s) (hangle : ∀ x ∈ A, 0 < ⟪F x, N x⟫_ℝ) :
    ∃ w : E → E, ContDiff ℝ ∞ w ∧ (∀ x ∈ s, w x ≠ 0) ∧ EqOn w N A := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · exact ⟨N, hN, by simp, fun _ _ => rfl⟩
  let : TietzeExtension E :=
    TietzeExtension.of_homeo (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ))
  let Fc : C(s, E) := ⟨s.domRestrict F, continuousOn_iff_continuous_domRestrict.mp hF⟩
  obtain ⟨G, hG⟩ := ContinuousMap.exists_extension' hs.isClosed.isClosedEmbedding_subtypeVal Fc
  have hGF : EqOn G F s := fun x hx => congrFun hG ⟨x, hx⟩
  let U : Set E := {x | 0 < ⟪G x, N x⟫_ℝ}
  have hU : IsOpen U := isOpen_lt continuous_const (G.continuous.inner hN.continuous)
  have hAU : A ⊆ U := by
    intro x hx
    change 0 < ⟪G x, N x⟫_ℝ
    rw [hGF (hAs hx)]
    exact hangle x hx
  obtain ⟨t, ht₁, ht₀, ht⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hA
      (by rwa [hU.interior_eq])
  let H : E → E := fun x => (1 - t x) • G x + t x • N x
  have htC : Continuous (fun x => t x) := (contMDiff_iff_contDiff.mp t.2).continuous
  have hH : Continuous H :=
    ((continuous_const.sub htC).smul G.continuous).add (htC.smul hN.continuous)
  have hH₀ : ∀ x ∈ s, H x ≠ 0 := by
    intro x hx
    by_cases htx : t x = 0
    · simpa [H, htx, hGF hx] using hF₀ x hx
    have hxU : x ∈ U := not_not.mp (mt (ht₀ x) htx)
    have hGG : 0 < ⟪G x, G x⟫_ℝ := real_inner_self_pos.mpr (hGF hx ▸ hF₀ x hx)
    have hGN : 0 < ⟪G x, N x⟫_ℝ := hxU
    have hp : 0 < ⟪G x, H x⟫_ℝ := by
      simp only [H, inner_add_right, real_inner_smul_right]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (ht x).2) hGG.le)
        (mul_pos (lt_of_le_of_ne (ht x).1 (Ne.symm htx)) hGN)
    intro he
    simp [he] at hp
  have hHt : EqOn H N {x | t x = 1} := by
    intro x hx
    change t x = 1 at hx
    simp [H, hx]
  obtain ⟨m, hm, hmin⟩ := hs.exists_isMinOn hsne hH.norm.continuousOn
  obtain ⟨w, hw, hdist, hEq, -⟩ :=
    hH.exists_contDiff_approx_and_eqOn (⊤ : ℕ∞) (ε := fun _ => ‖H m‖) continuous_const
      (fun _ => norm_pos_iff.mpr (hH₀ _ hm)) hA ht₁ (hN.contDiffOn.congr hHt)
  refine ⟨w, hw, ?_, hEq.trans (hHt.mono fun x hx => ht₁.self_of_nhdsSet x hx)⟩
  intro x hx hzero
  specialize hdist x
  rw [hzero, dist_zero_left] at hdist
  exact (not_lt_of_ge ((isMinOn_iff.mp hmin) x hx)) hdist

theorem contDiff_gradient_of_smooth {d : E → ℝ} (hd : ContDiff ℝ ∞ d) :
    ContDiff ℝ ∞ (gradient d) :=
  (toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp (hd.fderiv_right (by simp))

theorem shell_isCompact {R : ℝ} {d : E → ℝ} (hd : Continuous d) :
    IsCompact (shell R d) :=
  (isCompact_closedBall (0 : E) R).of_isClosed_subset
    ((isClosed_le continuous_const hd).inter (isClosed_le continuous_norm continuous_const))
    fun x hx => by simpa [dist_zero_right] using hx.2

theorem boundary_subsets_shell {R : ℝ} {d : E → ℝ}
    (hsub : {x | d x ≤ 0} ⊆ Metric.ball 0 R) :
    {x | d x = 0} ⊆ shell R d ∧ {x : E | ‖x‖ = R} ⊆ shell R d ∧
      Disjoint {x | d x = 0} {x : E | ‖x‖ = R} := by
  have hin : ∀ x, d x ≤ 0 → ‖x‖ < R := fun x hx => by
    simpa [dist_zero_right] using hsub hx
  refine ⟨fun x hx => ⟨ge_of_eq hx, (hin x (le_of_eq hx)).le⟩, ?_, ?_⟩
  · intro x hx
    exact ⟨le_of_lt (lt_of_not_ge fun hd => (hin x hd).ne hx), le_of_eq hx⟩
  · exact disjoint_left.mpr fun x hx₁ hx₂ => (hin x (le_of_eq hx₁)).ne hx₂

/-- Only strict transversality of a continuous field is needed at the two
walls: it can be made smooth and given the exact boundary values. -/
theorem shell_smooth_of_transverse {R : ℝ} {d : E → ℝ} {F : E → E}
    (hd : ContDiff ℝ ∞ d) (hsub : {x | d x ≤ 0} ⊆ Metric.ball 0 R)
    (hF : ContinuousOn F (shell R d)) (hF₀ : ∀ x ∈ shell R d, F x ≠ 0)
    (hin : ∀ x, d x = 0 → 0 < ⟪F x, gradient d x⟫_ℝ)
    (hout : ∀ x, ‖x‖ = R → 0 < ⟪F x, x⟫_ℝ) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ (∀ x ∈ shell R d, W x ≠ 0) ∧
      (∀ x, d x = 0 → W x = gradient d x) ∧ (∀ x, ‖x‖ = R → W x = x) := by
  let A : Set E := {x | d x = 0}
  let B : Set E := {x : E | ‖x‖ = R}
  have hA : IsClosed A := isClosed_eq hd.continuous continuous_const
  have hB : IsClosed B := isClosed_eq continuous_norm continuous_const
  obtain ⟨hAs, hBs, hAB⟩ := boundary_subsets_shell hsub
  obtain ⟨t, ht₀, ht₁, -⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ, E)) (n := (⊤ : ℕ∞)) hA hB hAB
  let N : E → E := fun x => (1 - t x) • gradient d x + t x • x
  have ht : ContDiff ℝ ∞ (fun x => t x) := contMDiff_iff_contDiff.mp t.2
  have hN : ContDiff ℝ ∞ N :=
    ((contDiff_const.sub ht).smul (contDiff_gradient_of_smooth hd)).add (ht.smul contDiff_id)
  have hNA : EqOn N (gradient d) A := by
    intro x hx
    have hx₀ : t x = 0 := ht₀ hx
    simp [N, hx₀]
  have hNB : EqOn N id B := by
    intro x hx
    have hx₁ : t x = 1 := ht₁ hx
    simp [N, hx₁]
  have hangle : ∀ x ∈ A ∪ B, 0 < ⟪F x, N x⟫_ℝ := by
    intro x hx
    rcases hx with hx | hx
    · rw [hNA hx]
      exact hin x hx
    · rw [hNB hx]
      exact hout x hx
  obtain ⟨W, hW, hW₀, hWN⟩ :=
    smooth_nonzero_of_agrees_in_angle (shell_isCompact hd.continuous) (hA.union hB) hF hF₀ hN
      (union_subset hAs hBs) hangle
  exact ⟨W, hW, hW₀, fun x hx => (hWN (Or.inl hx)).trans (hNA hx),
    fun x hx => (hWN (Or.inr hx)).trans (hNB hx)⟩

/-- A single sufficiently small step along the negative gradient moves
the entire compact regular zero level into the open negative sublevel. -/
theorem exists_inward_step {d : E → ℝ} (hd : ContDiff ℝ ∞ d)
    (hA : IsCompact {x | d x = 0}) (hreg : ∀ x, d x = 0 → gradient d x ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, d x = 0 → d (x - ε • gradient d x) < 0 := by
  let J : E × ℝ → ℝ :=
    fun p => ⟪gradient d (p.1 - p.2 • gradient d p.1), gradient d p.1⟫_ℝ
  have hg := (contDiff_gradient_of_smooth hd).continuous
  have hJ : Continuous J :=
    (hg.comp (continuous_fst.sub (continuous_snd.smul (hg.comp continuous_fst)))).inner
      (hg.comp continuous_fst)
  have hpos : {x | d x = 0} ×ˢ ({0} : Set ℝ) ⊆ {p | 0 < J p} := by
    intro p hp
    have h0 : p.2 = 0 := hp.2
    change 0 < J p
    simpa only [J, h0, zero_smul, sub_zero] using real_inner_self_pos.mpr (hreg p.1 hp.1)
  obtain ⟨U, V, -, hV, hUA, hV₀, hUV⟩ :=
    generalized_tube_lemma hA isCompact_singleton (isOpen_lt continuous_const hJ) hpos
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds (hV₀ (mem_singleton 0)))
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hDeriv (t : ℝ) :
      HasDerivAt (fun s : ℝ => d (x - s • gradient d x)) (-J (x, t)) t := by
    have hline : HasDerivAt (fun s : ℝ => x - s • gradient d x) (-gradient d x) t := by
      simpa only [one_smul, zero_sub, id_eq] using!
        (hasDerivAt_const t x).sub ((hasDerivAt_id t).smul_const (gradient d x))
    have hf := (hd.differentiable (by simp) (x - t • gradient d x)).hasFDerivAt
    simpa only [Function.comp_def, map_neg, ← toDual_gradient, toDual_apply_apply, J] using!
      hf.comp_hasDerivAt t hline
  obtain ⟨c, hc, hce⟩ :=
    exists_hasDerivAt_eq_slope _ (fun t => -J (x, t)) hδ
      (fun t _ => (hDeriv t).continuousAt.continuousWithinAt) (fun t _ => hDeriv t)
  have hcV : c ∈ V := hball (by
    simpa [Real.dist_eq, abs_of_pos hc.1] using hc.2)
  have hxc : 0 < J (x, c) := hUV ⟨hUA hx, hcV⟩
  have hslope : d (x - δ • gradient d x) / δ < 0 := by
    simp only [zero_smul, sub_zero, hx] at hce
    rw [← hce]
    exact neg_lt_zero.mpr hxc
  simpa only [zero_mul] using (div_lt_iff₀ hδ).mp hslope

end OMA.Mo397934

namespace OMA.Mo397934

open OMA.S_mo_397934 Set Metric
open scoped ContDiff RealInnerProductSpace

-- Each point of the complement is joined to the zero set by following a
-- segment toward an interior point up to the first zero.
private theorem outside_preconnected {d : E → ℝ} (hd : Continuous d)
    (hn : (inner d).Nonempty) (hA : IsConnected {x | d x = 0}) :
    IsPreconnected (inner d)ᶜ := by
  obtain ⟨a,ha⟩ := hA.nonempty
  obtain ⟨y,hy⟩ := hn
  change d y < 0 at hy
  let A : Set E := {x | d x = 0}
  have hAs : A ⊆ (inner d)ᶜ := fun x hx => by
    change d x = 0 at hx
    change ¬ d x < 0
    simp [hx]
  apply isPreconnected_of_forall a
  intro x hx
  change ¬ d x < 0 at hx
  let φ (t : ℝ) : E := (1-t) • x + t • y
  have hφ : Continuous φ := by unfold φ; fun_prop
  have hφ₀ : φ 0 = x := by simp [φ]
  have hφ₁ : φ 1 = y := by simp [φ]
  let T : Set ℝ := Icc 0 1 ∩ {t | d (φ t) = 0}
  have hT : IsCompact T := isCompact_Icc.inter_right (isClosed_eq (hd.comp hφ) continuous_const)
  have hne : T.Nonempty := by
    obtain ⟨t,ht,hdt⟩ :=
      intermediate_value_Icc' (show (0 : ℝ) ≤ 1 by norm_num) (hd.comp hφ).continuousOn
        (show (0 : ℝ) ∈ Icc (d (φ 1)) (d (φ 0)) by rw [hφ₀,hφ₁]; exact ⟨hy.le,le_of_not_gt hx⟩)
    exact ⟨t,ht,hdt⟩
  obtain ⟨t,ht,htmin⟩ := hT.exists_isMinOn hne continuous_id.continuousOn
  have ht₀ : 0 ≤ t := ht.1.1
  have ht₁ : t ≤ 1 := ht.1.2
  have htA : φ t ∈ A := ht.2
  let B := φ '' Icc 0 t
  have hBs : B ⊆ (inner d)ᶜ := by
    rintro z ⟨s,hs,rfl⟩
    change ¬ d (φ s) < 0
    intro h
    have hst : s < t := lt_of_le_of_ne hs.2 (by
      rintro rfl
      have h' : d (φ s) = 0 := ht.2
      linarith)
    obtain ⟨v,hv,hdv⟩ :=
      intermediate_value_Icc' hs.1 (hd.comp hφ).continuousOn
        (show (0 : ℝ) ∈ Icc (d (φ s)) (d (φ 0)) by rw [hφ₀]; exact ⟨h.le,le_of_not_gt hx⟩)
    exact (not_lt_of_ge (htmin (show v ∈ T from ⟨⟨hv.1,hv.2.trans (hst.le.trans ht₁)⟩,hdv⟩)))
      (hv.2.trans_lt hst)
  have htB : φ t ∈ B := mem_image_of_mem φ (right_mem_Icc.mpr ht₀)
  have hxB : x ∈ B := ⟨0,left_mem_Icc.mpr ht₀,hφ₀⟩
  exact ⟨A ∪ B,union_subset hAs hBs,Or.inl ha,Or.inr hxB,
    hA.isPreconnected.union (φ t) htA htB (isPreconnected_Icc.image φ hφ.continuousOn)⟩

theorem shell_smooth_of_topology {R : ℝ} {d : E → ℝ}
    (hR : 0 < R) (hd : ContDiff ℝ ∞ d) (hreg : ∀ x, d x = 0 → gradient d x ≠ 0)
    (hsub : {x | d x ≤ 0} ⊆ Metric.ball 0 R) (hn : (inner d).Nonempty)
    [SimplyConnectedSpace (inner d)] (hconn : IsConnected {x | d x = 0}) :
    ∃ W : E → E, ContDiff ℝ ∞ W ∧ (∀ x ∈ shell R d, W x ≠ 0) ∧
      (∀ x, d x = 0 → W x = gradient d x) ∧ (∀ x, ‖x‖ = R → W x = x) := by
  let A : Set E := {x | d x = 0}
  have hA : IsClosed A := isClosed_eq hd.continuous continuous_const
  have hAc : IsCompact A := (shell_isCompact hd.continuous).of_isClosed_subset hA
    (boundary_subsets_shell hsub).1
  obtain ⟨ε, hε, hstep⟩ := exists_inward_step hd hAc hreg
  let step : E → E := fun x => x - ε • gradient d x
  have hstepC : Continuous step :=
    continuous_id.sub ((contDiff_gradient_of_smooth hd).continuous.const_smul ε)
  have hstepU : step '' A ⊆ inner d := by
    rintro x ⟨y,hy,rfl⟩
    exact hstep y hy
  have hbound : Bornology.IsBounded (inner d) := by
    apply (isCompact_closedBall (0 : E) R).isBounded.subset
    intro x hx
    exact ball_subset_closedBall (hsub (show d x ≤ 0 from le_of_lt hx))
  obtain ⟨p,hp⟩ := OMA.Grid397934.compact_extension (U := inner d)
    (isOpen_lt hd.continuous continuous_const) (outside_preconnected hd.continuous hn hconn)
    hbound (hAc.image hstepC) hstepU
  let F : E → E := fun x => x - (p (step x)).val
  have hF : Continuous F :=
    continuous_id.sub (continuous_subtype_val.comp (p.continuous.comp hstepC))
  refine shell_smooth_of_transverse hd hsub hF.continuousOn ?_ ?_ ?_
  · intro x hx hzero
    have heq : x = (p (step x)).val := sub_eq_zero.mp hzero
    have hneg : d (p (step x)).val < 0 := (p (step x)).2
    exact (not_lt_of_ge hx.1) (heq ▸ hneg)
  · intro x hx
    have hin : (p (step x)).val = x - ε • gradient d x :=
      hp _ (mem_image_of_mem step hx)
    simp only [F, hin, sub_sub_cancel, real_inner_smul_left]
    exact mul_pos hε (real_inner_self_pos.mpr (hreg x hx))
  · intro x hx
    have hn' : d (p (step x)).val < 0 := (p (step x)).2
    have hsmall : ‖(p (step x)).val‖ < R := mem_ball_zero_iff.mp (hsub hn'.le)
    have hb := real_inner_le_norm (p (step x)).val x
    change ⟪x - (p (step x)).val, x⟫_ℝ > 0
    rw [inner_sub_left, real_inner_self_eq_norm_mul_norm, hx]
    rw [hx] at hb
    linarith [mul_lt_mul_of_pos_right hsmall hR]

end OMA.Mo397934

theorem sol : OMA.R_mo_397934_R1.H1 := by
  intro R d data
  obtain ⟨hR,hd,hreg,hsub,hn,hs,hconn⟩ := data
  let hs' : SimplyConnectedSpace (OMA.S_mo_397934.inner d) := hs
  obtain ⟨W,hW,hW₀,hi,ho⟩ := OMA.Mo397934.shell_smooth_of_topology hR hd hreg hsub hn hconn
  exact ⟨W,hW.contDiffOn,hW₀,fun x hx => ⟨1,zero_lt_one,by simpa using hi x hx⟩,
    fun x hx => ⟨1,zero_lt_one,by simpa using ho x hx⟩⟩
end _Rollup_H1

namespace _Rollup_H2

open OMA.S_mo_397934
theorem sol : OMA.R_mo_397934_R1.H2 := by
  intro s W h hn
  constructor
  · exact ((h.norm ℝ hn).inv (fun x hx => norm_ne_zero_iff.mpr (hn x hx))).smul h
  · intro x hx
    simp [unit,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),norm_ne_zero_iff.mpr (hn x hx)]
end _Rollup_H2

namespace _Rollup_H3

open OMA.S_mo_397934
theorem sol : OMA.R_mo_397934_R1.H3 := by
  intro c v hc
  unfold unit
  rw [norm_smul,smul_smul,Real.norm_eq_abs,abs_of_pos hc]
  simp [mul_inv_rev,hc.ne',mul_assoc]
end _Rollup_H3

theorem OMA.solution : type_of% @OMA.S_mo_397934.main :=
  OMA.R_mo_397934_R1.main _Rollup_H1.sol _Rollup_H2.sol _Rollup_H3.sol
