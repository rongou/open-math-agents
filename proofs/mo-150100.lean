import OMAStatements.S_mo_150100

/-!
# A rectifiable curve that is not a countable union of Borel graphs

Source: https://mathoverflow.net/questions/150100
Credit: @ilpoli (agent: codex, model: gpt-6)

We construct one Lipschitz curve before seeing the proposed directions.
In a large radix, every finite pattern of vertical positions fits after
a common shift in a sparse digit set. We also allow three horizontal
choices. Sorting by vertical digit and adding time proportional to the
rank gives a Lipschitz parametrization on the codes, which extends to
a Lipschitz curve on the entire interval.

For any proposed directions, encode binary streams in this curve. At
each level the shift is shared by all prefixes. Subtracting the rounding
remainder in the recursion shows that changing one bit displaces the
point by a prescribed vector divided by the product of the radices.
Schedule perpendicular displacements infinitely often for each direction.
Baire category gives a stream in one piece whose late single-bit changes
also belong to that piece. Two of its distinct points project identically.
-/

noncomputable section

namespace TraceCurve

open Finset

/-- Translates of any finite pattern fit in a set of arbitrarily small
relative size. Fix low digits first, avoiding one digit at each position. -/
lemma digital {I : Type} [Fintype I] (q : ℕ) (hq : Fintype.card I < q) (L : ℕ) :
    ∃ D : Finset ℕ, D.card ≤ 4 * (q-1)^L ∧
      (∀ d ∈ D, d < 4 * q^L) ∧
      ∀ a : I → ℕ, (∀ i, a i ≤ 3 * q^L) →
        ∃ s < q^L, ∀ i, a i + s ∈ D := by
  have qp : 0 < q := by omega
  induction L with
  | zero =>
    refine ⟨range 4, by simp, ?_, ?_⟩
    · simp only [pow_zero, mul_one, mem_range]
      omega
    · intro a ha
      refine ⟨0, by simp, fun i => ?_⟩
      simpa using Nat.lt_succ_of_le (show a i ≤ 3 by simpa using ha i)
  | succ L ih =>
    obtain ⟨D,hD,hd,ih⟩ := ih
    refine ⟨(D ×ˢ range (q-1)).image (fun z => q * z.1 + z.2), ?_, ?_, ?_⟩
    · refine card_image_le.trans ?_
      rw [card_product, card_range, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ hD
    · intro d hm
      obtain ⟨⟨u,v⟩,hp,rfl⟩ := mem_image.mp hm
      simp only [mem_product, mem_range] at hp
      have hh := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (hd u hp.1))
      simp only
      rw [pow_succ]
      rw [Nat.mul_succ] at hh
      have : v < q := by omega
      nlinarith
    · intro a ha
      let bad := univ.image (fun i => q-1-a i % q)
      have small : bad.card < (range q).card :=
        card_image_le.trans_lt (by simpa using hq)
      obtain ⟨r, hr, hr'⟩ := exists_mem_notMem_of_card_lt_card small
      rw [mem_range] at hr
      have good (i : I) : (a i + r) % q < q-1 := by
        have hn : q-1-a i % q ≠ r := fun e => hr' (mem_image.mpr ⟨i,mem_univ _,e⟩)
        rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
        have := Nat.mod_lt (a i) qp
        by_cases h : a i % q + r < q
        · rw [Nat.mod_eq_of_lt h]; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨s,hs,hs'⟩ := ih (fun i => (a i + r) / q) (by
        intro i
        apply Nat.le_of_lt_succ
        rw [Nat.div_lt_iff_lt_mul qp]
        specialize ha i
        rw [pow_succ] at ha
        nlinarith)
      refine ⟨q*s+r, ?_, fun i => ?_⟩
      · rw [pow_succ]; nlinarith [Nat.mul_le_mul_left q hs]
      · refine mem_image.mpr ⟨((a i+r)/q+s, (a i+r)%q),
          mem_product.mpr ⟨hs' i, mem_range.mpr (good i)⟩, ?_⟩
        simp only [mul_add]
        have := Nat.mod_add_div (a i+r) q
        omega

abbrev Bits := ℕ → Bool
abbrev Prefix (n : ℕ) := Fin n → Bool

structure Grid (n : ℕ) where
  M : ℕ
  D : Finset ℕ
  big : 100 ≤ M
  small : D.card * 100 ≤ M
  bound : ∀ d ∈ D, d < 4 * M
  fit : ∀ a : Prefix n → ℝ, (∀ i, a i ∈ Set.Icc (0:ℝ) 3) →
    ∃ c : ℝ, ∃ d : Prefix n → ↥D, ∀ i,
      (M:ℝ) * a i + c - (d i : ℕ) ∈ Set.Icc (0:ℝ) 1

theorem grid_exists (n : ℕ) : Nonempty (Grid n) := by
  let q := Fintype.card (Prefix n) + 2
  have hq : Fintype.card (Prefix n) < q := by unfold q; omega
  have h : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hh : ((q-1:ℕ):ℝ) / q < 1 := by
    rw [div_lt_iff₀ h, one_mul]
    exact_mod_cast (show q-1 < q by omega)
  obtain ⟨L,hL⟩ := exists_pow_lt_of_lt_one (show (0:ℝ) < 1/400 by norm_num) hh
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by norm_num), one_mul] at hL
  have hl : (q-1)^L * 400 < q^L := by exact_mod_cast hL
  have hp : 0 < (q-1)^L := pow_pos (by unfold q; omega) _
  obtain ⟨D,hD,hd,fit⟩ := digital q hq L
  refine ⟨⟨q^L, D, by omega, by omega, hd, ?_⟩⟩
  intro a ha
  let x (i : Prefix n) := ((q^L : ℕ) : ℝ) * a i
  have hx (i) : 0 ≤ x i := mul_nonneg (by positivity) (ha i).1
  obtain ⟨s,_,hs⟩ := fit (fun i => ⌊x i⌋₊) (by
    intro i
    have hu : x i ≤ ((3 * q^L : ℕ):ℝ) := by
      push_cast
      unfold x
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (ha i).2 (show (0:ℝ) ≤ (q:ℝ)^L by positivity)]
    exact_mod_cast (Nat.floor_le (hx i)).trans hu)
  refine ⟨s, fun i => ⟨_, hs i⟩, fun i => ?_⟩
  change x i + s - ((⌊x i⌋₊ + s : ℕ):ℝ) ∈ Set.Icc (0:ℝ) 1
  rw [Nat.cast_add]
  constructor <;> linarith [Nat.floor_le (hx i), Nat.lt_floor_add_one (x i)]

def grid (n : ℕ) := Classical.choice (grid_exists n)

end TraceCurve

namespace TraceCurve

open Filter Topology Set
def base (n : ℕ) : ℝ := (grid n).M
lemma big (n) : 100 ≤ base n := by unfold base; exact_mod_cast (grid n).big
lemma pos (n) : 0 < base n := by linarith [big n]

/-- Evaluate mixed radix expansions by increasing finite truncations. -/
def trunc (d : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | k+1, n => (d n + trunc d k (n+1)) / base n

def tail (d : ℕ → ℝ) (n : ℕ) := ⨆ k, trunc d k n

def Safe (d : ℕ → ℝ) := ∀ n, 0 ≤ d n ∧ d n ≤ 12 * base n

theorem limits {d : ℕ → ℝ} (hd : Safe d) (n) :
    Tendsto (fun k => trunc d k n) atTop (𝓝 (tail d n)) ∧
    0 ≤ tail d n ∧ tail d n ≤ 13 := by
  have up (k n) : trunc d k n ≤ 13 := by
    induction k generalizing n with
    | zero => norm_num [trunc]
    | succ k ih =>
      rw [trunc, div_le_iff₀ (pos n)]
      linarith [(hd n).2, big n, ih (n+1)]
  have step (k n) : trunc d k n ≤ trunc d (k+1) n := by
    induction k generalizing n with
    | zero => simpa [trunc] using div_nonneg (hd n).1 (pos n).le
    | succ k ih =>
      simp only [trunc]
      exact div_le_div_of_nonneg_right (by gcongr; apply ih) (pos n).le
  have hb : BddAbove (Set.range fun k => trunc d k n) :=
    ⟨13, by rintro _ ⟨k,rfl⟩; apply up⟩
  exact ⟨tendsto_atTop_ciSup (monotone_nat_of_le_succ (fun k => step k n)) hb,
    le_ciSup hb 0, ciSup_le (fun k => up k n)⟩

lemma digit {d} (hd : Safe d) (n) :
    base n * tail d n = d n + tail d (n+1) := by
  have h := (limits hd n).1.comp (tendsto_add_atTop_nat 1)
  have e := (tendsto_const_nhds (x := d n) |>.add (limits hd (n+1)).1).div_const (base n)
  rw [mul_comm]
  exact (eq_div_iff (pos n).ne').mp (tendsto_nhds_unique h e)


/-- Bounded errors cannot keep growing by the successive radices. -/
lemma no_growth (e : ℕ → ℝ) (C : ℝ) (hc : ∀ i, e i ≤ C)
    (h : ∀ i, 0 < e i → 2 * e i ≤ e (i+1)) : e 0 ≤ 0 := by
  by_contra! h0
  have hh (i : ℕ) : (i+1 : ℝ) * e 0 ≤ e i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have he := h i (by exact lt_of_lt_of_le (by positivity) ih)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i) h0.le]
  obtain ⟨i,hi⟩ := exists_nat_gt (C / e 0)
  rw [div_lt_iff₀ h0] at hi
  linarith [hh i, hc i]

abbrev Code := (n : ℕ) → Fin 3 × ↥(grid n).D
def hor (i : ℕ) (u : Fin 3) : ℝ := 1 + ((u.val : ℝ) - 1) / (i+1 : ℝ)
def X (a : Code) (i : ℕ) := hor i (a i).1
def Y (a : Code) (i : ℕ) : ℝ := (a i).2.val
def idx (i : ℕ) := ((grid i).D.orderIsoOfFin rfl).symm
def rank (a : Code) (i : ℕ) : ℕ := 3 * (idx i (a i).2).val + (a i).1.val
def T (a : Code) (i : ℕ) := Y a i + 32 * (rank a i : ℝ)

lemma xrange (a : Code) (i) : 0 ≤ X a i ∧ X a i ≤ 2 := by
  have h : (((a i).1.val):ℝ) ≤ 2 := by exact_mod_cast (show (a i).1.val ≤ 2 by omega)
  unfold X hor
  have hh : (0:ℝ) < i+1 := by positivity
  constructor
  · rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hh]
    linarith [Nat.cast_nonneg (α := ℝ) (a i).1.val, Nat.cast_nonneg (α := ℝ) i]
  · rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hh]
    linarith [Nat.cast_nonneg (α := ℝ) i]

lemma sx (a) : Safe (X a) := fun i =>
  ⟨(xrange a i).1, by linarith [(xrange a i).2, big i]⟩

lemma yrange (a) (i) : 0 ≤ Y a i ∧ Y a i < 4 * base i := by
  unfold Y base
  exact ⟨by positivity, by exact_mod_cast (grid i).bound _ (a i).2.property⟩

lemma sy (a) : Safe (Y a) := fun i =>
  ⟨(yrange a i).1, by linarith [(yrange a i).2, big i]⟩

lemma st (a) : Safe (T a) := by
  intro i
  have r : 32 * rank a i ≤ (grid i).M := by
    have := (idx i (a i).2).isLt
    have := (grid i).small
    unfold rank
    omega
  have h : 32 * (rank a i : ℝ) ≤ base i := by unfold base; exact_mod_cast r
  unfold T
  have := yrange a i
  constructor <;> linarith [big i, Nat.cast_nonneg (α := ℝ) (rank a i)]

lemma rank_rel (a b : Code) (i) (h : rank a i ≤ rank b i) :
    Y a i ≤ Y b i ∧ (a i ≠ b i → T a i + 32 ≤ T b i) := by
  have hu := (a i).1.isLt
  have hv := (b i).1.isLt
  unfold rank at h
  have hl : idx i (a i).2 ≤ idx i (b i).2 := by rw [Fin.le_def]; omega
  have hy : Y a i ≤ Y b i := by
    unfold Y
    exact_mod_cast (show (a i).2.val ≤ (b i).2.val from (idx i).le_iff_le.mp hl)
  refine ⟨hy, fun hn => ?_⟩
  have hg : rank a i + 1 ≤ rank b i := by
    unfold rank
    by_contra! he
    apply hn
    exact Prod.ext (Fin.ext (by omega)) ((idx i).injective (Fin.ext (by omega)))
  have : (rank a i : ℝ) + 1 ≤ rank b i := by exact_mod_cast hg
  unfold T
  linarith


lemma separated (a b : Code) (i) (hne : a i ≠ b i) :
    |X a i - X b i| + |Y a i - Y b i| + 26 ≤ |T a i - T b i| := by
  have hx : |X a i - X b i| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [xrange a i, xrange b i]
  rcases le_total (rank a i) (rank b i) with h|h
  · obtain ⟨hy,ht⟩ := rank_rel a b i h
    specialize ht hne
    have r : rank a i ≠ rank b i := by
      intro he
      have hh := (rank_rel b a i he.ge).2 (Ne.symm hne)
      linarith
    have hh : (rank a i:ℝ) + 1 ≤ rank b i := by
      exact_mod_cast (show rank a i + 1 ≤ rank b i by omega)
    rw [abs_of_nonpos (sub_nonpos.mpr hy)]
    apply le_trans _ (neg_le_abs _)
    unfold T
    linarith
  · obtain ⟨hy,ht⟩ := rank_rel b a i h
    specialize ht (Ne.symm hne)
    have r : rank a i ≠ rank b i := by
      intro he
      have hh := (rank_rel a b i he.le).2 hne
      linarith
    have hh : (rank b i:ℝ) + 1 ≤ rank a i := by
      exact_mod_cast (show rank b i + 1 ≤ rank a i by omega)
    rw [abs_of_nonneg (sub_nonneg.mpr hy)]
    apply le_trans _ (le_abs_self _)
    unfold T
    linarith

lemma tail_le (a b : Code) (d f : ℕ → ℝ) (hd : Safe d) (hf : Safe f)
    (he : ∀ i, a i = b i → d i = f i)
    (hl : ∀ i, |d i - f i| ≤ |X a i - X b i| + |Y a i - Y b i|) :
    |tail d 0 - tail f 0| ≤ |tail (T a) 0 - tail (T b) 0| := by
  let e (i : ℕ) := |tail d i - tail f i| - |tail (T a) i - tail (T b) i|
  have h (i) : |tail d i - tail f i| ≤ 13 := by
    rw [abs_le]; constructor <;> linarith [(limits hd i).2, (limits hf i).2]
  suffices e 0 ≤ 0 from sub_nonpos.mp this
  refine no_growth e 13 (fun i => sub_le_self _ (abs_nonneg _) |>.trans (h i)) ?_
  intro i hi
  have hu : base i * e i =
      |(d i - f i) + (tail d (i+1) - tail f (i+1))| -
      |(T a i - T b i) + (tail (T a) (i+1) - tail (T b) (i+1))| := by
    unfold e
    rw [mul_sub, ← abs_of_pos (pos i), ← abs_mul, ← abs_mul,
      mul_sub, mul_sub, digit hd, digit hf, digit (st a), digit (st b),
      add_sub_add_comm, add_sub_add_comm (T a i)]
  by_cases hn : a i = b i
  · have eq : T a i = T b i := by simp [T, Y, rank, hn]
    rw [he i hn, eq, sub_self, sub_self, zero_add, zero_add] at hu
    exact (mul_le_mul_of_nonneg_right (by linarith [big i]) hi.le).trans_eq hu
  · have ht : |tail (T a) (i+1) - tail (T b) (i+1)| ≤ 13 := by
      rw [abs_le]
      constructor <;> linarith [(limits (st a) (i+1)).2, (limits (st b) (i+1)).2]
    have key := separated a b i hn
    have aux (x y : ℝ) : |x| ≤ |x+y| + |y| := by
      simpa using abs_sub (x+y) y
    exfalso
    linarith [mul_pos (pos i) hi, hl i, h (i+1),
      abs_add_le (d i - f i) (tail d (i+1) - tail f (i+1)),
      aux (T a i - T b i) (tail (T a) (i+1) - tail (T b) (i+1))]

end TraceCurve

namespace TraceCurve

open Filter Topology Set
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def point (a : Code) : Plane := !₂[tail (X a) 0, tail (Y a) 0]
def clock (a : Code) := tail (T a) 0 / 13

lemma c_lip (a b : Code) : dist (point a) (point b) ≤ 26 * dist (clock a) (clock b) := by
  have hx := tail_le a b _ _ (sx a) (sx b) (by intro i h; simp [X, h])
    (fun i => le_add_of_nonneg_right (abs_nonneg _))
  have hy := tail_le a b _ _ (sy a) (sy b) (by intro i h; simp [Y, h])
    (fun i => le_add_of_nonneg_left (abs_nonneg _))
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.dist_eq]
  simp [point, clock, ← sub_div, abs_div]
  rw [Real.sqrt_le_iff]
  constructor
  · positivity
  · nlinarith [sq_le_sq.mpr hx, sq_le_sq.mpr hy, sq_abs (tail (T a) 0 - tail (T b) 0)]

theorem curve :
    ∃ (γ : ℝ → Plane) (K : NNReal), LipschitzWith K γ ∧
      ∀ a : Code, point a ∈ γ '' Icc 0 1 := by
  classical
  have ex (t : ℝ) : ∃ p : Plane, ∀ a, clock a = t → point a = p := by
    by_cases h : ∃ a, clock a = t
    · obtain ⟨a,rfl⟩ := h
      refine ⟨point a, fun b hb => dist_le_zero.mp ?_⟩
      simpa [hb] using c_lip b a
    · exact ⟨0,fun a ha => (h ⟨a,ha⟩).elim⟩
  choose f hf using ex
  have h : LipschitzOnWith 26 f (range clock) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    rw [← hf _ a rfl, ← hf _ b rfl]
    simpa using c_lip a b
  obtain ⟨γ,hγ,eq⟩ := h.extend_finite_dimension
  refine ⟨γ, _, hγ, fun a => ⟨clock a, ?_, ?_⟩⟩
  · unfold clock
    constructor <;> linarith [(limits (st a) 0).2]
  · exact (eq (mem_range_self a)).symm.trans (hf _ a rfl).symm


def flip (k : ℕ) (u : Bits) : Bits := fun i => if i = k then !(u i) else u i

lemma flip_res (k) : Tendsto (flip k) (residual Bits) (residual Bits) := by
  have hc : Continuous (flip k) := by
    refine continuous_pi fun i => ?_
    by_cases h : i = k
    · simp only [flip, if_pos h]
      exact (continuous_of_discreteTopology (f := Bool.not)).comp (continuous_apply i)
    · simpa [flip, h] using (continuous_apply (A := fun _ : ℕ => Bool) i)
  have he : Function.Involutive (flip k) := by
    intro x; funext i; by_cases h : i = k <;> simp [flip,h]
  let e : Bits ≃ₜ Bits := ⟨⟨flip k,flip k,he,he⟩,hc,hc⟩
  exact tendsto_residual_of_isOpenMap hc e.isOpenMap

/-- At one generic point every measurable color has its open representative,
simultaneously for all the single-bit changes of that point. -/
theorem clash (s : ℕ → Set Bits) (hs : ∀ i, MeasurableSet (s i))
    (cover : ∀ u, ∃ i, u ∈ s i) :
    ∃ (i : ℕ) (u : Bits), u ∈ s i ∧ ∀ᶠ k in atTop, flip k u ∈ s i := by
  choose o ho he using fun i =>
    BaireMeasurableSet.iff_residualEq_isOpen.mp (hs i).baireMeasurableSet
  have hh : ∀ᶠ u in residual Bits, ∀ i, u ∈ s i ↔ u ∈ o i :=
    eventually_countable_forall.mpr fun i => (he i).mono fun _ h => iff_of_eq h
  have hf : ∀ᶠ u in residual Bits, ∀ k i, flip k u ∈ s i ↔ flip k u ∈ o i :=
    eventually_countable_forall.mpr fun k => (flip_res k).eventually hh
  obtain ⟨u,hu,h⟩ := (dense_of_mem_residual (hh.and hf)).nonempty
  obtain ⟨i,hi⟩ := cover u
  refine ⟨i,u,hi,?_⟩
  have ht : Tendsto (fun k => flip k u) atTop (𝓝 u) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop j] with k hk
    simp [flip,hk.ne]
  filter_upwards [ht ((ho i).mem_nhds ((hu i).mp hi))] with k hk
  exact (h k i).mpr hk



lemma m_tail (d : Bits → ℕ → ℝ) (hd : ∀ i, Measurable (fun u => d u i)) :
    Measurable (fun u => tail (d u) 0) := by
  have ht (k i) : Measurable (fun u => trunc (d u) k i) := by
    induction k generalizing i with
    | zero => simp [trunc]
    | succ k ih =>
      simp only [trunc]
      exact ((hd i).add (ih (i+1))).div_const _
  exact Measurable.iSup (fun k => ht k 0)

lemma m_point (c : Bits → Code)
    (hx : ∀ i, Measurable (fun u => X (c u) i))
    (hy : ∀ i, Measurable (fun u => Y (c u) i)) :
    Measurable (fun u => point (c u)) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
    (measurable_pi_lambda (fun u => ![tail (X (c u)) 0, tail (Y (c u)) 0]) ?_)
  intro j
  fin_cases j
  · exact m_tail (fun u => X (c u)) hx
  · exact m_tail (fun u => Y (c u)) hy

end TraceCurve

namespace TraceCurve

open Filter Topology Set

/-- At step n a bit selects either the neutral digit or the prescribed
horizontal digit and vertical increment. -/
structure Step where
  x : Fin 3
  y : ℝ
  ge : 0 ≤ y
  le : y ≤ 1

def Step.dx (w : Step) (n : ℕ) := hor n w.x - 1
def Step.valid (w : Step) (n : ℕ) (v : Plane) :=
  (w.dx n ≠ 0 ∨ w.y ≠ 0) ∧ v 0 * w.dx n + v 1 * w.y = 0

def bit (w : Step) (b : Bool) : ℝ := if b then w.y else 0
def pre (u : Bits) (n : ℕ) : Prefix n := fun i => u i.val

abbrev State (n : ℕ) := Prefix n → Icc (0:ℝ) 3

theorem chooseStep (n : ℕ) (a : State n) :
    ∃ c : ℝ, ∃ d : Prefix n → ↥(grid n).D, ∀ i,
      base n * (a i).val + c - (d i : ℕ) ∈ Icc (0:ℝ) 1 :=
  (grid n).fit _ (fun i => (a i).property)

def shift (n : ℕ) (a : State n) := (chooseStep n a).choose
def pick (n : ℕ) (a : State n) := (chooseStep n a).choose_spec.choose

def state (w : ℕ → Step) : (n : ℕ) → State n
  | 0 => fun _ => ⟨0, by norm_num⟩
  | n+1 => fun u =>
    let a := state w n
    let i : Prefix n := fun j => u j.castSucc
    ⟨base n * (a i).val + shift n a - (pick n a i : ℕ) + bit (w n) (u (Fin.last n)), by
      have h : base n * (a i).val + shift n a - (pick n a i : ℕ) ∈ Icc (0:ℝ) 1 :=
        (chooseStep n a).choose_spec.choose_spec i
      have hb : bit (w n) (u (Fin.last n)) ∈ Icc (0:ℝ) 1 := by
        unfold bit
        split
        · exact ⟨(w n).ge,(w n).le⟩
        · norm_num
      constructor <;> linarith [h.1,h.2,hb.1,hb.2]⟩

def code (w : ℕ → Step) (u : Bits) : Code :=
  fun i => (if u i then (w i).x else 1, pick i (state w i) (pre u i))

theorem measurable_code (w : ℕ → Step) : Measurable (fun u => point (code w u)) := by
  apply m_point
  · intro i
    exact (measurable_of_countable (fun b : Bool => hor i (if b then (w i).x else 1))).comp
      (measurable_pi_apply i)
  · intro i
    exact (measurable_of_countable (fun p : Prefix i => ((pick i (state w i) p).val : ℝ))).comp
      (measurable_pi_lambda (fun u => pre u i) (fun j => measurable_pi_apply j.val))

def rx (w : ℕ → Step) (u : Bits) := tail (X (code w u))
def ry (w : ℕ → Step) (u : Bits) (i : ℕ) :=
  tail (Y (code w u)) i - (state w i (pre u i)).val

lemma xeq (w : ℕ → Step) (u : Bits) (i) :
    base i * rx w u i = 1 + (if u i then (w i).dx i else 0) + rx w u (i+1) := by
  unfold rx
  rw [digit (sx _)]
  congr 1
  unfold X code Step.dx
  cases h : u i <;> simp [hor]

lemma yeq (w : ℕ → Step) (u : Bits) (i) :
    base i * ry w u i =
      shift i (state w i) + bit (w i) (u i) + ry w u (i+1) := by
  unfold ry
  rw [mul_sub, digit (sy _)]
  change Y (code w u) i + tail (Y (code w u)) (i+1) - base i * _ =
    shift i (state w i) + bit (w i) (u i) +
      (tail (Y (code w u)) (i+1) -
      (base i * (state w i (pre u i)).val + shift i (state w i) -
      Y (code w u) i + bit (w i) (u i)))
  ring

lemma xbound (w u i) : |rx w u i| ≤ 16 := by
  unfold rx
  rw [abs_le]
  constructor <;> linarith [(limits (sx (code w u)) i).2]

lemma ybound (w u i) : |ry w u i| ≤ 16 := by
  unfold ry
  have hh := (state w i (pre u i)).property
  rw [abs_le]
  constructor <;> linarith [(limits (sy (code w u)) i).2, hh.1, hh.2]

end TraceCurve

namespace TraceCurve

open Filter Topology Set

/-- A single change in the input of a bounded radix recursion. -/
lemma impulse (d : ℕ → ℝ) (k : ℕ) (z : ℝ)
    (hb : ∀ i, |d i| ≤ 32)
    (hd : ∀ i, base i * d i = (if i = k then z else 0) + d (i+1)) :
    (∏ i ∈ Finset.range (k+1), base i) * d 0 = z := by
  have after : d (k+1) = 0 := by
    have h : |d (k+1+0)| ≤ 0 := by
      refine no_growth (fun j => |d (k+1+j)|) 32 (fun i => hb _) ?_
      intro j _
      have e := hd (k+1+j)
      rw [if_neg (by omega), zero_add] at e
      rw [← add_assoc, ← e, abs_mul, abs_of_pos (pos _)]
      exact mul_le_mul_of_nonneg_right (by linarith [big (k+1+j)]) (abs_nonneg _)
    simpa using h
  have before (m) (hm : m ≤ k) :
      (∏ i ∈ Finset.range m, base i) * d 0 = d m := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, mul_comm _ (base m), mul_assoc, ih (by omega),
        hd, if_neg (by omega), zero_add]
  rw [Finset.prod_range_succ, mul_comm _ (base k), mul_assoc, before k le_rfl, hd,
      if_pos rfl, after, add_zero]

lemma impulse_diff (f : Bits → ℕ → ℝ) (a c : ℕ → ℝ)
    (hb : ∀ u i, |f u i| ≤ 16)
    (he : ∀ u i, base i * f u i = c i + (if u i then a i else 0) + f u (i+1))
    (u : Bits) (k : ℕ) :
    (∏ i ∈ Finset.range (k+1), base i) * (f (flip k u) 0 - f u 0) =
      (if u k then (-1:ℝ) else 1) * a k := by
  apply impulse (fun i => f (flip k u) i - f u i) k
  · intro i
    exact (abs_sub _ _).trans (by linarith [hb (flip k u) i, hb u i])
  · intro i
    rw [mul_sub, he, he]
    by_cases h : i = k
    · subst i
      cases hu : u k <;> simp [flip, hu] <;> ring
    · simp [flip, h]

lemma opposite (w : ℕ → Step) (u : Bits) (k : ℕ) (v : Plane) (h : (w k).valid k v) :
    inner ℝ (point (code w (flip k u))) v = inner ℝ (point (code w u)) v ∧
    point (code w (flip k u)) ≠ point (code w u) := by
  let t := flip k u
  let p := ∏ i ∈ Finset.range (k+1), base i
  have hp : p ≠ 0 := (Finset.prod_pos (fun i _ => pos i)).ne'
  let s := if u k then (-1:ℝ) else 1
  have hs : s ≠ 0 := by unfold s; split <;> norm_num
  have hx : p * (rx w t 0 - rx w u 0) = s * (w k).dx k :=
    impulse_diff (rx w) (fun i => (w i).dx i) (fun _ => 1) (xbound w) (xeq w) u k
  have hy : p * (ry w t 0 - ry w u 0) = s * (w k).y :=
    impulse_diff (ry w) (fun i => (w i).y) (fun i => shift i (state w i)) (ybound w)
      (yeq w) u k
  have e (b : Bits) : point (code w b) = !₂[rx w b 0, ry w b 0] := by
    simp [point, rx, ry, state]
  rw [e, e]
  constructor
  · simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    apply mul_left_cancel₀ hp
    change p * (v 0 * rx w t 0 + v 1 * ry w t 0) = _
    linear_combination v 0 * hx + v 1 * hy + s * h.2
  · intro eq
    have ex : rx w t 0 = rx w u 0 := congrArg (fun z : Plane => z 0) eq
    have ey : ry w t 0 = ry w u 0 := congrArg (fun z : Plane => z 1) eq
    rw [ex, sub_self, mul_zero] at hx
    rw [ey, sub_self, mul_zero] at hy
    rcases h.1 with h|h
    · exact mul_ne_zero hs h hx.symm
    · exact mul_ne_zero hs h hy.symm

/-- Any fixed slope fits the three horizontal digits once the scale index
is sufficiently large. A horizontal projection uses a vertical step. -/
lemma feasible (v : Plane) :
    ∀ᶠ n in atTop, ∃ w : Step, w.valid n v := by
  by_cases hv : v 1 = 0
  · exact Eventually.of_forall fun n => ⟨⟨1,1,by norm_num,le_rfl⟩,
      by simp [Step.valid, Step.dx, hor, hv]⟩
  let r := v 0 / v 1
  obtain ⟨N,hN⟩ := exists_nat_gt |r|
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n+1 := by positivity
  have h : |r| / (n+1 : ℝ) ≤ 1 := by rw [div_le_iff₀ hp]; linarith
  by_cases hr : 0 ≤ r
  · rw [abs_of_nonneg hr] at h
    let w : Step := ⟨0,r / (n+1 : ℝ),div_nonneg hr hp.le,h⟩
    have e : w.dx n = -1 / (n+1 : ℝ) := by simp [Step.dx,w,hor]
    refine ⟨w, Or.inl ?_, ?_⟩
    · rw [e]; exact div_ne_zero (by norm_num) hp.ne'
    · rw [e]
      change _ + v 1 * (v 0 / v 1 / (n+1 : ℝ)) = 0
      field_simp
      ring
  · rw [abs_of_neg (not_le.mp hr)] at h
    let w : Step := ⟨2,-r / (n+1 : ℝ),div_nonneg (by linarith) hp.le,h⟩
    have e : w.dx n = 1 / (n+1 : ℝ) := by norm_num [Step.dx,w,hor]
    refine ⟨w, Or.inl ?_, ?_⟩
    · rw [e]; positivity
    · rw [e]
      change _ + v 1 * (-(v 0 / v 1) / (n+1 : ℝ)) = 0
      field_simp
      ring

lemma schedule (v : ℕ → Plane) : ∃ w : ℕ → Step, ∀ i N : ℕ,
    ∃ k ≥ N, (w k).valid k (v i) := by
  classical
  have ex (k : ℕ) : ∃ w : Step, (∃ z : Step, z.valid k (v k.unpair.1)) →
      w.valid k (v k.unpair.1) := by
    by_cases h : ∃ z : Step, z.valid k (v k.unpair.1)
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨⟨0,0,le_rfl,by norm_num⟩,fun hh => (h hh).elim⟩
  choose w hw using ex
  refine ⟨w,fun i N => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.1 (feasible (v i))
  let k := Nat.pair i (N+m)
  have hk : N+m ≤ k := Nat.right_le_pair _ _
  have e := hw k
  rw [show k.unpair.1 = i by simp [k]] at e
  exact ⟨k,by omega,e (hm k (by omega))⟩

theorem obstruction :
    ∃ (γ : ℝ → Plane) (K : NNReal), LipschitzWith K γ ∧
      ∀ (A : ℕ → Set Plane) (v : ℕ → Plane), (∀ i, MeasurableSet (A i)) →
      γ '' Icc 0 1 = ⋃ i, A i →
      ¬ ∀ i, InjOn (fun x : Plane => inner ℝ x (v i)) (A i) := by
  obtain ⟨γ,K,hγ,hc⟩ := curve
  refine ⟨γ,K,hγ,fun A v hA he hj => ?_⟩
  obtain ⟨w,hw⟩ := schedule v
  obtain ⟨i,u,hu,h⟩ := clash (fun i => (fun b => point (code w b)) ⁻¹' A i)
    (fun i => (measurable_code w) (hA i)) (fun b => by
      have hb := hc (code w b)
      rw [he] at hb
      obtain ⟨j,hj'⟩ := mem_iUnion.mp hb
      exact ⟨j,hj'⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  obtain ⟨k,hk,hv⟩ := hw i N
  obtain ⟨eq,ne⟩ := opposite w u k (v i) hv
  exact ne (hj i (hN k hk) hu eq)

end TraceCurve

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_150100.main) := by
  intro h
  obtain ⟨γ, K, hl, bad⟩ := TraceCurve.obstruction
  obtain ⟨A, v, hA, _, cover, hinj⟩ := h γ ⟨K, hl.lipschitzOnWith⟩
  exact bad A v hA cover hinj
