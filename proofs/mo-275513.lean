import OMAStatements.S_mo_275513

-- Problem: Stable Acute Triangles in a Grid
-- Upstream: formal-conjectures statements/mo-275513.lean:0 (declaration OMA.S_mo_275513.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMAStableTriangles

open OMA.S_mo_275513
open Finset
open scoped BigOperators

abbrev Point := ℤ × ℤ

def coordSpan (S : Finset Point) (n : ℕ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, |a.1 - b.1| ≤ (n : ℤ) ∧ |a.2 - b.2| ≤ (n : ℤ)

def avoidsAcute (S : Finset Point) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ Acute a b c

-- Dividing these coordinates by n gives a rotation followed by uniform scaling.
def scaledFrame (n k : ℕ) (p : Point) : Point :=
  ((n : ℤ) * p.1 + (k : ℤ) * p.2, (n : ℤ) * p.2 - (k : ℤ) * p.1)

def roundedFrame (n k : ℕ) (p : Point) : Point :=
  ((scaledFrame n k p).1 / (n : ℤ), (scaledFrame n k p).2 / (n : ℤ))

def realPoint (p : Point) : ℝ × ℝ := (p.1, p.2)

def rotation (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + t * p.2, p.2 - t * p.1)

lemma div_bounds {d : ℕ} (hd : 0 < d) (x : ℤ) :
    (d : ℤ) * (x / (d : ℤ)) ≤ x ∧ x < (d : ℤ) * (x / (d : ℤ) + 1) := by
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  have h := Int.emod_add_mul_ediv x (d : ℤ)
  have h₀ := Int.emod_nonneg x hd'.ne'
  have h₁ := Int.emod_lt_of_pos x hd'
  constructor <;> linarith only [h, h₀, h₁]

lemma div_dist {d R : ℕ} (hd : 0 < d) {x y : ℤ}
    (h : |x / (d : ℤ) - y / (d : ℤ)| ≤ (R : ℤ)) :
    |x - y| < (d : ℤ) * (R + 1 : ℕ) := by
  have ha := div_bounds hd x
  have hb := div_bounds hd y
  have hn : (0 : ℤ) ≤ d := by positivity
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  have h₂ := mul_le_mul_of_nonneg_left h₀ hn
  have h₃ := mul_le_mul_of_nonneg_left h₁ hn
  push_cast
  exact abs_lt.mpr ⟨by linarith only [ha.1, hb.2, h₂], by linarith only [ha.2, hb.1, h₃]⟩

lemma div_separated {R : ℕ} (hR : 0 < R) {x y : ℤ}
    (h : x / (R : ℤ) + 2 ≤ y / (R : ℤ)) : (R : ℤ) ≤ y - x := by
  have hx := (div_bounds hR x).2
  have hy := (div_bounds hR y).1
  have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℤ) ≤ R)
  linarith only [hx, hy, h']

lemma raw_bound {n k : ℕ} (hk : k ≤ n) {a b : Point}
    (h : |a.1 - b.1| ≤ (n : ℤ) ∧ |a.2 - b.2| ≤ (n : ℤ)) :
    |(scaledFrame n k a).1 - (scaledFrame n k b).1| ≤ (n : ℤ) * (2 * n) ∧
      |(scaledFrame n k a).2 - (scaledFrame n k b).2| ≤ (n : ℤ) * (2 * n) := by
  have hn : (0 : ℤ) ≤ n := by positivity
  have hk₀ : (0 : ℤ) ≤ k := by positivity
  have hk₁ : (k : ℤ) ≤ n := by exact_mod_cast hk
  have h₁ := mul_le_mul_of_nonneg_left h.1 hn
  have h₂ := mul_le_mul_of_nonneg_left h.2 hn
  have h₃ := mul_le_mul h.1 hk₁ hk₀ hn
  have h₄ := mul_le_mul h.2 hk₁ hk₀ hn
  change |(n : ℤ) * a.1 + (k : ℤ) * a.2 - ((n : ℤ) * b.1 + (k : ℤ) * b.2)| ≤ _ ∧
    |(n : ℤ) * a.2 - (k : ℤ) * a.1 - ((n : ℤ) * b.2 - (k : ℤ) * b.1)| ≤ _
  constructor
  · rw [show (n : ℤ) * a.1 + (k : ℤ) * a.2 - ((n : ℤ) * b.1 + (k : ℤ) * b.2) =
      (n : ℤ) * (a.1 - b.1) + (k : ℤ) * (a.2 - b.2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hk₀]
    linarith only [h₁, h₄]
  · rw [show (n : ℤ) * a.2 - (k : ℤ) * a.1 - ((n : ℤ) * b.2 - (k : ℤ) * b.1) =
      (n : ℤ) * (a.2 - b.2) - (k : ℤ) * (a.1 - b.1) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hn, abs_of_nonneg hk₀]
    linarith only [h₂, h₃]

lemma div_close {d : ℕ} (hd : 0 < d) {x y W : ℤ} (h : |x - y| ≤ (d : ℤ) * W) :
    |x / (d : ℤ) - y / (d : ℤ)| ≤ W + 1 := by
  have hx := div_bounds hd x
  have hy := div_bounds hd y
  have hd' : (0 : ℤ) < d := by exact_mod_cast hd
  obtain ⟨h₀, h₁⟩ := abs_le.mp h
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ hd'
    linarith only [hx.2, hy.1, h₀]
  · apply le_of_mul_le_mul_left _ hd'
    linarith only [hx.1, hy.2, h₁]

lemma frame_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {a b : Point}
    (h : |a.1 - b.1| ≤ (n : ℤ) ∧ |a.2 - b.2| ≤ (n : ℤ)) :
    |(roundedFrame n k a).1 - (roundedFrame n k b).1| ≤ (2 * n + 1 : ℤ) ∧
    |(roundedFrame n k a).2 - (roundedFrame n k b).2| ≤ (2 * n + 1 : ℤ) :=
  ⟨div_close hn (raw_bound hk h).1, div_close hn (raw_bound hk h).2⟩

lemma frame_real_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {a b : Point}
    (h : |a.1 - b.1| ≤ (n : ℤ) ∧ |a.2 - b.2| ≤ (n : ℤ)) :
    |(realPoint (roundedFrame n k a)).1 - (realPoint (roundedFrame n k b)).1| ≤ 2 * (n : ℝ) + 1 ∧
    |(realPoint (roundedFrame n k a)).2 - (realPoint (roundedFrame n k b)).2| ≤ 2 * (n : ℝ) + 1 := by
  obtain ⟨hx, hy⟩ := frame_bound hn hk h
  constructor <;> simp only [realPoint]
  · exact_mod_cast hx
  · exact_mod_cast hy

-- A sufficiently long cross in the rounded frame yields a stable acute triangle.

lemma rot_dot (t : ℝ) (a b c : ℝ × ℝ) :
    dot (rotation t b - rotation t a) (rotation t c - rotation t a) = (1 + t ^ 2) * dot (b - a) (c - a) := by
  simp only [dot, rotation, Prod.fst_sub, Prod.snd_sub]
  ring

lemma rounded_real {n : ℕ} (hn : 0 < n) (x : ℤ) :
    |(x : ℝ) / (n : ℝ) - ((x / (n : ℤ) : ℤ) : ℝ)| ≤ 1 := by
  have hr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨h₁, h₂⟩ := div_bounds hn x
  have h₁' : (n : ℝ) * ((x / (n : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h₁
  have h₂' : (x : ℝ) < (n : ℝ) * (((x / (n : ℤ) : ℤ) : ℝ) + 1) := by exact_mod_cast h₂
  have hg₂ : (x : ℝ) / (n : ℝ) < ((x / (n : ℤ) : ℤ) : ℝ) + 1 :=
    (div_lt_iff₀ hr).2 (by rwa [mul_comm])
  apply abs_le.mpr
  constructor
  · have : ((x / (n : ℤ) : ℤ) : ℝ) ≤ (x : ℝ) / (n : ℝ) :=
      (le_div_iff₀ hr).2 (by rwa [mul_comm])
    linarith only [this]
  · linarith only [hg₂]

lemma rot_rounded {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {a : Point}
    {y : ℝ × ℝ} (hy : InSq a y) :
    |(rotation ((k : ℝ) / n) y).1 - (realPoint (roundedFrame n k a)).1| ≤ 2 ∧
    |(rotation ((k : ℝ) / n) y).2 - (realPoint (roundedFrame n k a)).2| ≤ 2 := by
  let t : ℝ := (k : ℝ) / n
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have ht₁ : t ≤ 1 := (div_le_one hn').2 (by exact_mod_cast hk)
  have hx : (rotation t (realPoint a)).1 = ((scaledFrame n k a).1 : ℝ) / (n : ℝ) := by
    simp only [rotation, realPoint, scaledFrame, Int.cast_add, Int.cast_mul, Int.cast_natCast, t]
    field_simp
  have hw : (rotation t (realPoint a)).2 = ((scaledFrame n k a).2 : ℝ) / (n : ℝ) := by
    simp only [rotation, realPoint, scaledFrame, Int.cast_sub, Int.cast_mul, Int.cast_natCast, t]
    field_simp
  have hr₁ : |(rotation t (realPoint a)).1 - (realPoint (roundedFrame n k a)).1| ≤ 1 := by
    rw [hx]
    exact rounded_real hn _
  have hr₂ : |(rotation t (realPoint a)).2 - (realPoint (roundedFrame n k a)).2| ≤ 1 := by
    rw [hw]
    exact rounded_real hn _
  have hxy := mul_le_mul hy.2 ht₁ ht₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hyx := mul_le_mul hy.1 ht₁ ht₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  change |(rotation t y).1 - _| ≤ 2 ∧ |(rotation t y).2 - _| ≤ 2
  constructor
  · refine (abs_sub_le _ (rotation t (realPoint a)).1 _).trans ?_
    have he : |(rotation t y).1 - (rotation t (realPoint a)).1| ≤ 1 := by
      rw [show (rotation t y).1 - (rotation t (realPoint a)).1 =
          (y.1 - (a.1 : ℝ)) + t * (y.2 - (a.2 : ℝ)) by simp [rotation, realPoint]; ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht₀]
      linarith only [hy.1, hxy]
    linarith only [he, hr₁]
  · refine (abs_sub_le _ (rotation t (realPoint a)).2 _).trans ?_
    have he : |(rotation t y).2 - (rotation t (realPoint a)).2| ≤ 1 := by
      rw [show (rotation t y).2 - (rotation t (realPoint a)).2 =
          (y.2 - (a.2 : ℝ)) - t * (y.1 - (a.1 : ℝ)) by simp [rotation, realPoint]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg ht₀]
      linarith only [hy.2, hyx]
    linarith only [he, hr₂]

lemma sub_error {a b x y : ℝ} (ha : |x - a| ≤ 2) (hb : |y - b| ≤ 2) :
    |(x - y) - (a - b)| ≤ 4 := by
  rw [show (x - y) - (a - b) = (x - a) - (y - b) by ring]
  exact (abs_sub _ _).trans (by linarith only [ha, hb])

lemma prod_error {M a b x y : ℝ} (ha : |x - a| ≤ 4) (hb : |y - b| ≤ 4)
    (hA : |a| ≤ M) (hB : |b| ≤ M) :
    |x * y - a * b| ≤ 8 * M + 16 := by
  have hY : |y| ≤ M + 4 := by
    calc
      |y| ≤ |y - b| + |b| := by simpa using (abs_sub_le y b 0)
      _ ≤ M + 4 := by linarith only [hb, hB]
  have h₁ := mul_le_mul ha hY (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)
  have h₂ := mul_le_mul hA hb (abs_nonneg _) ((abs_nonneg a).trans hA)
  rw [show x * y - a * b = (x - a) * y + a * (y - b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith only [h₁, h₂]

-- Each rounded coordinate is within two of the perturbed and rotated coordinate.
-- The resulting error in a vertex dot product is at most 32n + 48.
def margin (n : ℕ) (a b c : ℝ × ℝ) : Prop :=
  (100 * ((n : ℝ) + 1) < dot (b - a) (c - a)) ∧
  (100 * ((n : ℝ) + 1) < dot (a - b) (c - b)) ∧
  (100 * ((n : ℝ) + 1) < dot (a - c) (b - c))

lemma dot_stable {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {S : Finset Point}
    (hS : coordSpan S n) {a b c : Point} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    {x y z : ℝ × ℝ} (hx : InSq a x) (hy : InSq b y) (hz : InSq c z)
    (hm : 100 * ((n : ℝ) + 1) <
      dot (realPoint (roundedFrame n k b) - realPoint (roundedFrame n k a)) (realPoint (roundedFrame n k c) - realPoint (roundedFrame n k a))) :
    0 < dot (y - x) (z - x) := by
  let t : ℝ := (k : ℝ) / n
  have hA := rot_rounded hn hk hx
  have hB := rot_rounded hn hk hy
  have hC := rot_rounded hn hk hz
  have hBA := frame_real_bound hn hk (hS b hb a ha)
  have hCA := frame_real_bound hn hk (hS c hc a ha)
  have h₁ := (abs_le.mp (prod_error (sub_error hB.1 hA.1) (sub_error hC.1 hA.1) hBA.1 hCA.1)).1
  have h₂ := (abs_le.mp (prod_error (sub_error hB.2 hA.2) (sub_error hC.2 hA.2) hBA.2 hCA.2)).1
  have hp : 0 < dot (rotation t y - rotation t x) (rotation t z - rotation t x) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub] at hm ⊢
    have hn₀ : (0 : ℝ) ≤ n := by positivity
    linarith only [hm, h₁, h₂, hn₀]
  rw [rot_dot] at hp
  exact pos_of_mul_pos_right hp (by positivity)

lemma margin_acute {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) {S : Finset Point}
    (hS : coordSpan S n) {a b c : Point} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h : margin n (realPoint (roundedFrame n k a)) (realPoint (roundedFrame n k b)) (realPoint (roundedFrame n k c))) :
    Acute a b c := by
  intro x y z hx hy hz
  exact ⟨dot_stable hn hk hS ha hb hc hx hy hz h.1,
    dot_stable hn hk hS hb ha hc hy hx hz h.2.1,
    dot_stable hn hk hS hc ha hb hz hx hy h.2.2⟩

lemma cross_margin {n : ℕ} {r a b c x y : ℝ}
    (hr : 0 ≤ r) (hrn : 100 * ((n : ℝ) + 1) < r * r)
    (ha : r ≤ a) (hb : r ≤ b) (hc : a + r ≤ |c|) (hd : b ≤ |c|) :
    margin n (x - a, y) (x + b, y) (x, y + c) := by
  have hr' : r ≤ |c| := by linarith only [ha, hc, hr]
  have h₁ : r * r ≤ a * (a + b) :=
    mul_le_mul ha (by linarith only [ha, hb, hr]) hr (hr.trans ha)
  have h₂ : r * r ≤ b * (a + b) :=
    mul_le_mul hb (by linarith only [ha, hb, hr]) hr (hr.trans hb)
  have h₃ : a * b ≤ (|c| - r) * |c| :=
    mul_le_mul (by linarith only [hc]) hd (hr.trans hb) (by linarith only [hc, ha, hr])
  have h₄ : r * r ≤ r * |c| := mul_le_mul_of_nonneg_left hr' hr
  have hsq : |c| * |c| = c * c := by rw [← abs_mul, abs_of_nonneg (mul_self_nonneg c)]
  unfold margin
  simp only [dot, Prod.fst_sub, Prod.snd_sub]
  refine ⟨?_, ?_, ?_⟩
  · nlinarith only [h₁, hrn]
  · nlinarith only [h₂, hrn]
  · nlinarith only [h₃, h₄, hrn, hsq]

lemma margin_swap {n : ℕ} (a b c : ℝ × ℝ) :
    margin n a.swap b.swap c.swap ↔ margin n a b c := by
  simp only [margin, dot, Prod.fst_sub, Prod.snd_sub, Prod.fst_swap, Prod.snd_swap]
  rw [add_comm ((b.2 - a.2) * (c.2 - a.2)), add_comm ((a.2 - b.2) * (c.2 - b.2)),
    add_comm ((a.2 - c.2) * (b.2 - c.2))]

def arms (S : Finset Point) (u v : Point → ℤ) (R : ℕ) (p : Point) : Prop :=
  ∃ a₀ ∈ S, ∃ a ∈ S, ∃ b ∈ S,
    v a₀ = v p ∧ v a = v p ∧ v b = v p ∧
      (R : ℤ) ≤ u a - u a₀ ∧ (R : ℤ) ≤ u p - u a ∧ (R : ℤ) ≤ u b - u p

lemma rounded_cross_margin {n R : ℕ} (hr : 100 * ((n : ℝ) + 1) < (R : ℝ) * (R : ℝ))
    {p a b c : Point} (ha : a.2 = p.2) (hb : b.2 = p.2) (hc : c.1 = p.1)
    (hra : (R : ℤ) ≤ p.1 - a.1) (hrb : (R : ℤ) ≤ b.1 - p.1)
    (hxa : p.1 - a.1 + R ≤ |c.2 - p.2|) (hxb : b.1 - p.1 ≤ |c.2 - p.2|) :
    margin n (realPoint a) (realPoint b) (realPoint c) := by
  have ha' : (R : ℝ) ≤ (p.1 : ℝ) - (a.1 : ℝ) := by exact_mod_cast hra
  have hb' : (R : ℝ) ≤ (b.1 : ℝ) - (p.1 : ℝ) := by exact_mod_cast hrb
  have hxa' : (p.1 : ℝ) - (a.1 : ℝ) + R ≤ |(c.2 : ℝ) - (p.2 : ℝ)| := by exact_mod_cast hxa
  have hxb' : (b.1 : ℝ) - (p.1 : ℝ) ≤ |(c.2 : ℝ) - (p.2 : ℝ)| := by exact_mod_cast hxb
  convert cross_margin (n := n) (x := (p.1 : ℝ)) (y := (p.2 : ℝ))
    (by positivity : (0 : ℝ) ≤ (R : ℝ)) hr ha' hb' hxa' hxb' using 2
  all_goals simp [realPoint, ha, hb, hc]

lemma far_arm {R : ℕ} {S : Finset Point} {u v : Point → ℤ} {p d₀ d e : Point}
    (hd₀ : d₀ ∈ S) (he : e ∈ S) (hdu : v d₀ = v p) (heu : v e = v p)
    (hdd : (R : ℤ) ≤ u d - u d₀) (hdp : (R : ℤ) ≤ u p - u d) :
    ∃ c ∈ S, v c = v p ∧ |u c - u p| = max (u p - u d₀) (u e - u p) := by
  rcases le_total (u p - u d₀) (u e - u p) with h|h
  · refine ⟨e, he, heu,?_⟩
    rw [max_eq_right h, abs_of_nonneg]
    omega
  · refine ⟨d₀, hd₀, hdu,?_⟩
    rw [max_eq_left h, abs_of_nonpos]
    all_goals omega

-- Use the longest arm for the apex and reserve the nearer arm for the base.
lemma arms_impossible {n k R : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hr : 100 * ((n : ℝ) + 1) < (R : ℝ) * (R : ℝ))
    {S : Finset Point} (hS : coordSpan S n) (hf : avoidsAcute S) {p : Point}
    (hH : arms S (fun q => (roundedFrame n k q).1) (fun q => (roundedFrame n k q).2) R p)
    (hV : arms S (fun q => (roundedFrame n k q).2) (fun q => (roundedFrame n k q).1) R p) :
    False := by
  let u := fun q => (roundedFrame n k q).1
  let v := fun q => (roundedFrame n k q).2
  change arms S u v R p at hH
  change arms S v u R p at hV
  obtain ⟨a₀, ha₀, a, ha, b, hb, h₀, h₁, h₂, h₃, h₄, h₅⟩ := hH
  obtain ⟨d₀, hd₀, d, hd, e, he, g₀, g₁, g₂, g₃, g₄, g₅⟩ := hV
  rcases le_total (max (u p - u a₀) (u b - u p)) (max (v p - v d₀) (v e - v p)) with h|h
  · obtain ⟨c, hc, gc, geq⟩ := far_arm hd₀ he g₀ g₂ g₃ g₄
    have h₆ := (le_max_left (u p - u a₀) (u b - u p)).trans (h.trans_eq geq.symm)
    have h₇ := (le_max_right (u p - u a₀) (u b - u p)).trans (h.trans_eq geq.symm)
    have hh : u p - u a + R ≤ |v c - v p| := by omega
    exact hf a ha b hb c hc (margin_acute hn hk hS ha hb hc
      (rounded_cross_margin hr h₁ h₂ gc h₄ h₅ hh h₇))
  · obtain ⟨c, hc, gc, geq⟩ := far_arm ha₀ hb h₀ h₂ h₃ h₄
    have g₆ := (le_max_left (v p - v d₀) (v e - v p)).trans (h.trans_eq geq.symm)
    have g₇ := (le_max_right (v p - v d₀) (v e - v p)).trans (h.trans_eq geq.symm)
    have hg : v p - v d + R ≤ |u c - u p| := by omega
    have hm := rounded_cross_margin (p := (roundedFrame n k p).swap) (a := (roundedFrame n k d).swap)
      (b := (roundedFrame n k e).swap) (c := (roundedFrame n k c).swap) hr g₁ g₂ gc g₄ g₅ hg g₇
    exact hf d hd e he c hc (margin_acute hn hk hS hd he hc
      ((margin_swap _ _ _).1 hm))

-- In an acute-free set every point belongs to one of the exceptional cells.

-- Two occupied buckets on the right are enough if their indices are separated.
lemma right_exceptions (B : Finset ℤ) :
    ∃ E : Finset ℤ, E.card ≤ 4 ∧
      ∀ x ∈ B, x ∉ E → ∃ a ∈ B, ∃ b ∈ B, x + 2 ≤ a ∧ a + 2 ≤ b := by
  classical
  by_cases hB : B.Nonempty
  · let b := B.max' hB
    let A := B.filter (fun a => a + 2 ≤ b)
    have hb : b ∈ B := Finset.max'_mem _ _
    have hmax : ∀ x ∈ B, x ≤ b := fun x hx => Finset.le_max' _ _ hx
    by_cases hA : A.Nonempty
    · let a := A.max' hA
      have ha : a ∈ A := Finset.max'_mem _ _
      obtain ⟨haB, hab⟩ : a ∈ B ∧ a + 2 ≤ b := Finset.mem_filter.mp ha
      refine ⟨{b - 1, b, a - 1, a}, ?_, ?_⟩
      · calc
          _ ≤ (Finset.card ({b, a - 1, a} : Finset ℤ)) + 1 := Finset.card_insert_le _ _
          _ ≤ 4 := by
            have h₁ := Finset.card_insert_le b ({a - 1, a} : Finset ℤ)
            have h₂ := Finset.card_insert_le (a - 1) ({a} : Finset ℤ)
            simp only [Finset.card_singleton] at h₂
            omega
      · intro x hx hE
        have hxB := hmax x hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hE
        have hxA : x ∈ A := Finset.mem_filter.mpr ⟨hx, by omega⟩
        have hxa : x ≤ a := Finset.le_max' _ _ hxA
        exact ⟨a, haB, b, hb, by omega, hab⟩
    · refine ⟨{b - 1, b}, (Finset.card_insert_le _ _).trans (by simp),?_⟩
      intro x hx hE
      exfalso
      refine hA ⟨x, Finset.mem_filter.mpr ⟨hx,?_⟩⟩
      have hxB := hmax x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hE
      omega
  · exact ⟨∅, by simp, fun x hx _ => (hB ⟨x, hx⟩).elim⟩

lemma bucket_exceptions (B : Finset ℤ) :
    ∃ E : Finset ℤ, E.card ≤ 8 ∧
      ∀ x ∈ B, x ∉ E → ∃ a₀ ∈ B, ∃ a ∈ B, ∃ b ∈ B,
        a₀ + 2 ≤ a ∧ a + 2 ≤ x ∧ x + 2 ≤ b := by
  classical
  obtain ⟨Er, her, hr⟩ := right_exceptions B
  obtain ⟨El, hel, hl⟩ := right_exceptions (B.image Neg.neg)
  refine ⟨Er ∪ El.image Neg.neg, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have hc := Finset.card_image_le (f := (Neg.neg : ℤ → ℤ)) (s := El)
    omega
  · intro x hx he
    have hnr : x ∉ Er := fun h => he (Finset.mem_union_left _ h)
    have hnl : -x ∉ El := fun h => he (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨-x, h, by simp⟩))
    obtain ⟨b, hb, c, hc, hxb, hbc⟩ := hr x hx hnr
    obtain ⟨a', ha', a₀', ha₀', hxa, haa⟩ := hl (-x) (Finset.mem_image_of_mem _ hx) hnl
    obtain ⟨a, ha, h₁⟩ := Finset.mem_image.mp ha'
    obtain ⟨a₀, ha₀, h₂⟩ := Finset.mem_image.mp ha₀'
    exact ⟨a₀, ha₀, a, ha, b, hb, by omega, by omega, hxb⟩

-- A cell fixes the fine coordinate and an interval of length R in the other coordinate.
def cell (u v : Point → ℤ) (R : ℕ) (p : Point) : Point := (v p, u p / (R : ℤ))

lemma exceptional_cells (S : Finset Point) (u v : Point → ℤ) {R : ℕ} (hR : 0 < R) :
    ∃ E : Finset Point, E.card ≤ 8 * (S.image v).card ∧
      ∀ p ∈ S, cell u v R p ∉ E → arms S u v R p := by
  classical
  let B (y : ℤ) := (S.filter (fun q => v q = y)).image (fun q => u q / (R : ℤ))
  choose E hE hgood using fun y : ℤ => bucket_exceptions (B y)
  let C (y : ℤ) := ({y} : Finset ℤ) ×ˢ E y
  refine ⟨(S.image v).biUnion C, ?_, ?_⟩
  · refine (Finset.card_biUnion_le).trans ?_
    calc
      ∑ y ∈ S.image v, (C y).card ≤ ∑ _y ∈ S.image v, 8 := by
        apply Finset.sum_le_sum
        intro y hy
        simpa [C] using hE y
      _ = 8 * (S.image v).card := by simp [Nat.mul_comm]
  · intro p hp hbad
    have hx : u p / (R : ℤ) ∈ B (v p) :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hp, rfl⟩)
    have hy : u p / (R : ℤ) ∉ E (v p) := by
      intro h
      apply hbad
      exact Finset.mem_biUnion.mpr ⟨v p, Finset.mem_image_of_mem _ hp,
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, h⟩⟩
    obtain ⟨a₀, ha₀, a, ha, b, hb, ha₀a, hap, hpb⟩ := hgood (v p) _ hx hy
    obtain ⟨q₀, hq₀, rfl⟩ := Finset.mem_image.mp ha₀
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨hq₀, h₀⟩ := Finset.mem_filter.mp hq₀
    obtain ⟨hq, h₁⟩ := Finset.mem_filter.mp hq
    obtain ⟨hr, h₂⟩ := Finset.mem_filter.mp hr
    exact ⟨q₀, hq₀, q, hq, r, hr, h₀, h₁, h₂,
      div_separated hR ha₀a, div_separated hR hap, div_separated hR hpb⟩

lemma coordinate_count (S : Finset Point) (v : Point → ℤ) (n : ℕ)
    (h : ∀ p ∈ S, ∀ q ∈ S, |v p - v q| ≤ (2 * n + 1 : ℤ)) :
    (S.image v).card ≤ 4 * n + 3 := by
  by_cases hS : S.Nonempty
  · obtain ⟨q, hq⟩ := hS
    apply (Finset.card_le_card (t := Finset.Icc (v q - (2 * n + 1)) (v q + (2 * n + 1))) _).trans
    · simp only [Int.card_Icc]
      have hn : (0 : ℤ) ≤ n := by positivity
      omega
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
      have hh := abs_le.mp (h p hp q hq)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

def horizontal (n k R : ℕ) := cell (fun p => (roundedFrame n k p).1) (fun p => (roundedFrame n k p).2) R

def vertical (n k R : ℕ) := cell (fun p => (roundedFrame n k p).2) (fun p => (roundedFrame n k p).1) R

abbrev aligned (n k R : ℕ) (a b : Point) : Prop :=
    horizontal n k R a = horizontal n k R b ∨ vertical n k R a = vertical n k R b

lemma fiber_pairs {α β : Type*} [DecidableEq α] [DecidableEq β]
    (S : Finset α) (E : Finset β) (f : α → β)
    (hf : ∀ a ∈ S, f a ∈ E) (P : α → α → Prop) [DecidableRel P]
    (hp : ∀ a ∈ S, ∀ b ∈ S, f a = f b → P a b) :
    S.card ^ 2 ≤ E.card * ((S ×ˢ S).filter (fun p => P p.1 p.2)).card := by
  let F (c : β) := S.filter (fun a => f a = c)
  let G (c : β) := F c ×ˢ F c
  have hg : (E : Set β).PairwiseDisjoint G := by
    intro a ha b hb hab
    apply Finset.disjoint_left.mpr
    intro p hpa hpb
    have h₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hpa).1).2
    have h₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hpb).1).2
    exact hab (h₁.symm.trans h₂)
  have he : E.biUnion G ⊆ (S ×ˢ S).filter (fun p => P p.1 p.2) := by
    intro p h
    obtain ⟨c, hc, hpc⟩ := Finset.mem_biUnion.mp h
    have ⟨h₁, h₂⟩ := Finset.mem_product.mp hpc
    have ⟨h₁, he₁⟩ := Finset.mem_filter.mp h₁
    have ⟨h₂, he₂⟩ := Finset.mem_filter.mp h₂
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h₁, h₂⟩, hp _ h₁ _ h₂ (he₁.trans he₂.symm)⟩
  calc
    S.card ^ 2 = (∑ c ∈ E, (F c).card) ^ 2 := by
      have hmap : Set.MapsTo f (↑S) (↑E) := hf
      congr 1
      exact Finset.card_eq_sum_card_fiberwise hmap
    _ ≤ E.card * ∑ c ∈ E, (F c).card ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) E 1 (fun c => (F c).card)
    _ = E.card * (E.biUnion G).card := by
      rw [Finset.card_biUnion hg]
      simp [G, pow_two]
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card he)

lemma card_sq_le_frame_pairs {S : Finset Point} {n k R : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (hr : 100 * ((n : ℝ) + 1) < (R : ℝ) * (R : ℝ)) (hR : 0 < R) (hS : coordSpan S n) (hf : avoidsAcute S) :
    S.card ^ 2 ≤ (128 * n) * ((S ×ˢ S).filter (fun p => aligned n k R p.1 p.2)).card := by
  classical
  let u (p : Point) := (roundedFrame n k p).1
  let v (p : Point) := (roundedFrame n k p).2
  obtain ⟨EH, hEH, hH⟩ := exceptional_cells S u v hR
  obtain ⟨EV, hEV, hV⟩ := exceptional_cells S v u hR
  have huv (p) (hp : p ∈ S) : horizontal n k R p ∈ EH ∨ vertical n k R p ∈ EV := by
    by_contra! h
    exact arms_impossible hn hk hr hS hf (hH p hp h.1) (hV p hp h.2)
  let f (p : Point) : Point ⊕ Point :=
    if horizontal n k R p ∈ EH then Sum.inl (horizontal n k R p) else Sum.inr (vertical n k R p)
  have hmaps : ∀ p ∈ S, f p ∈ EH.disjSum EV := by
    intro p hp
    by_cases h : horizontal n k R p ∈ EH
    · simp [f, h]
    · simp [f, h, (huv p hp).resolve_left h]
  have haligns : ∀ a ∈ S, ∀ b ∈ S, f a = f b → aligned n k R a b := by
    intro a ha b hb h
    unfold f at h
    split at h <;> split at h <;> simp_all only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq,
      aligned, true_or, or_true]
  have hU := coordinate_count S u n (fun p hp q hq => (frame_bound hn hk (hS p hp q hq)).1)
  have hV' := coordinate_count S v n (fun p hp q hq => (frame_bound hn hk (hS p hp q hq)).2)
  have hcard : (EH.disjSum EV).card ≤ 128 * n := by
    rw [Finset.card_disjSum]
    omega
  exact (fiber_pairs S _ f hmaps _ haligns).trans (Nat.mul_le_mul_right _ hcard)

-- A pair a distance D apart aligns in at most 6n / D of the n frames.

def latticeDist (a b : Point) : ℕ := max (a.1 - b.1).natAbs (a.2 - b.2).natAbs

lemma dist_cast (a b : Point) :
    (latticeDist a b : ℤ) = max |a.1 - b.1| |a.2 - b.2| := by
  simp [latticeDist]

lemma dist_le {a b : Point} {d : ℕ} :
    latticeDist a b ≤ d ↔ |a.1 - b.1| ≤ (d : ℤ) ∧ |a.2 - b.2| ≤ (d : ℤ) := by
  rw [← Int.ofNat_le, dist_cast, max_le_iff]

lemma local_span (S : Finset Point) (a : Point) (d : ℕ) :
    coordSpan (S.filter (fun b => latticeDist a b ≤ d)) (2 * d) := by
  intro p hp q hq
  obtain ⟨hp₁, hp₂⟩ := dist_le.mp (Finset.mem_filter.mp hp).2
  obtain ⟨hq₁, hq₂⟩ := dist_le.mp (Finset.mem_filter.mp hq).2
  have h₁ := abs_sub_le p.1 a.1 q.1
  have h₂ := abs_sub_le p.2 a.2 q.2
  rw [abs_sub_comm a.1 p.1] at hp₁
  rw [abs_sub_comm a.2 p.2] at hp₂
  push_cast
  constructor <;> linarith only [h₁, h₂, hp₁, hp₂, hq₁, hq₂]

lemma inverse_aux {N K A B z : ℤ} (hN : 0 < N) (hK : 0 ≤ K) (hKN : K ≤ N)
    (h : |(N * N + K * K) * z| ≤ N * |A| + K * |B|) :
    N * |z| ≤ |A| + |B| := by
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ N * N + K * K)] at h
  apply le_of_mul_le_mul_left _ hN
  have hh := mul_le_mul_of_nonneg_right hKN (abs_nonneg B)
  have hz := mul_nonneg (mul_nonneg hK hK) (abs_nonneg z)
  linarith only [h, hh, hz]

lemma inverse_bound {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) (a b : Point) :
    (n : ℤ) * (latticeDist a b : ℤ) ≤
      |(scaledFrame n k a).1 - (scaledFrame n k b).1| + |(scaledFrame n k a).2 - (scaledFrame n k b).2| := by
  let N : ℤ := n
  let K : ℤ := k
  let x := a.1 - b.1
  let y := a.2 - b.2
  let A := N * x + K * y
  let B := N * y - K * x
  have hN : 0 < N := by dsimp [N]; exact_mod_cast hn
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hKN : K ≤ N := by dsimp [K, N]; exact_mod_cast hk
  have eA : (scaledFrame n k a).1 - (scaledFrame n k b).1 = A := by simp [scaledFrame, A, N, K, x, y]; ring
  have eB : (scaledFrame n k a).2 - (scaledFrame n k b).2 = B := by simp [scaledFrame, B, N, K, x, y]; ring
  have ex : (N * N + K * K) * x = N * A - K * B := by dsimp [A, B]; ring
  have ey : (N * N + K * K) * y = N * B + K * A := by dsimp [A, B]; ring
  have hx : N * |x| ≤ |A| + |B| := by
    apply inverse_aux hN hK hKN
    rw [ex]
    simpa only [abs_mul, abs_of_nonneg hN.le, abs_of_nonneg hK] using (abs_sub (N * A) (K * B))
  have hy : N * |y| ≤ |A| + |B| := by
    rw [add_comm]
    apply inverse_aux hN hK hKN
    rw [ey]
    simpa only [abs_mul, abs_of_nonneg hN.le, abs_of_nonneg hK] using (abs_add_le (N * B) (K * A))
  rw [eA, eB, dist_cast]
  change N * max |x| |y| ≤ _
  rcases le_total |x| |y| with h|h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

lemma div_equal_dist {n : ℕ} (hn : 0 < n) {x y : ℤ}
    (h : x / (n : ℤ) = y / (n : ℤ)) : |x - y| < (n : ℤ) := by
  have h' : |x / (n : ℤ) - y / (n : ℤ)| ≤ (0 : ℤ) := by rw [h]; simp
  simpa using (div_dist (R := 0) hn h')

lemma aligned_close {n k R : ℕ} (hn : 0 < n) (hk : k ≤ n) (hR : 0 < R)
    {a b : Point} (h : aligned n k R a b) :
    latticeDist a b ≤ R + 2 := by
  have hd := inverse_bound hn hk a b
  have hN : (0 : ℤ) < n := by exact_mod_cast hn
  have haux :
      |(scaledFrame n k a).1 - (scaledFrame n k b).1| + |(scaledFrame n k a).2 - (scaledFrame n k b).2| ≤
        (n : ℤ) * ((R : ℤ) + 2) := by
    rcases h with h|h
    · have hv := congrArg Prod.fst h
      have hu := congrArg Prod.snd h
      change (roundedFrame n k a).2 = (roundedFrame n k b).2 at hv
      change (roundedFrame n k a).1 / (R : ℤ) = (roundedFrame n k b).1 / (R : ℤ) at hu
      have h₁ := div_dist hn (div_equal_dist hR hu).le
      have h₂ := div_equal_dist hn hv
      push_cast at h₁
      linarith only [h₁, h₂]
    · have hu := congrArg Prod.fst h
      have hv := congrArg Prod.snd h
      change (roundedFrame n k a).1 = (roundedFrame n k b).1 at hu
      change (roundedFrame n k a).2 / (R : ℤ) = (roundedFrame n k b).2 / (R : ℤ) at hv
      have h₁ := div_equal_dist hn hu
      have h₂ := div_dist hn (div_equal_dist hR hv).le
      push_cast at h₂
      linarith only [h₁, h₂]
  exact_mod_cast le_of_mul_le_mul_left (hd.trans haux) hN

def projectionParams (n : ℕ) (U V : ℤ) : Finset ℕ :=
  (Finset.range n).filter (fun k => |(n : ℤ) * V + (k : ℤ) * U| < (n : ℤ))

-- Any admissible parameter makes |V| at most |U|. Comparing the extreme parameters
-- then bounds their difference by 2n / |U|.
lemma params_bound {n : ℕ} (hn : 0 < n) (U V : ℤ)
    (hD : max U.natAbs V.natAbs ≤ n) :
    (projectionParams n U V).card * max U.natAbs V.natAbs ≤ 3 * n := by
  let K := projectionParams n U V
  by_cases hK : K.Nonempty
  · let l := K.min' hK
    let h := K.max' hK
    have hl := Finset.min'_mem K hK
    have hh := Finset.max'_mem K hK
    have hl₁ := Finset.mem_filter.mp hl
    have hh₁ := Finset.mem_filter.mp hh
    have hN : (0 : ℤ) < n := by exact_mod_cast hn
    have hL : (0 : ℤ) ≤ l := by positivity
    have hLN : (l : ℤ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hl₁.1).le
    have hUL : (l : ℤ) * |U| ≤ (n : ℤ) * |U| :=
      mul_le_mul_of_nonneg_right hLN (abs_nonneg _)
    have hV : |V| ≤ |U| := by
      have hh' := abs_sub ((n : ℤ) * V + (l : ℤ) * U) ((l : ℤ) * U)
      rw [add_sub_cancel_right, abs_mul, abs_mul, abs_of_nonneg hN.le, abs_of_nonneg hL] at hh'
      have h' : (n : ℤ) * |V| < (n : ℤ) * (|U| + 1) := by
        linarith only [hh', hl₁.2, hUL]
      have := lt_of_mul_lt_mul_left h' hN.le
      omega
    have hD' : max U.natAbs V.natAbs = U.natAbs := by
      rw [max_eq_left]
      exact_mod_cast (show (V.natAbs : ℤ) ≤ (U.natAbs : ℤ) by simpa using hV)
    rw [hD'] at hD ⊢
    have hlh : l ≤ h := Finset.min'_le K _ hh
    have hlh' : ((l : ℕ) : ℤ) ≤ h := by exact_mod_cast hlh
    have hpair := abs_sub ((n : ℤ) * V + (h : ℤ) * U) ((n : ℤ) * V + (l : ℤ) * U)
    rw [show (n : ℤ) * V + (h : ℤ) * U - ((n : ℤ) * V + (l : ℤ) * U) = ((h : ℤ) - (l : ℤ)) * U by ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hlh')] at hpair
    have hlen : K.card ≤ h + 1 - l := by
      rw [← Nat.card_Icc]
      apply Finset.card_le_card
      intro k hk
      exact Finset.mem_Icc.mpr ⟨Finset.min'_le K _ hk, Finset.le_max' K _ hk⟩
    refine (Nat.mul_le_mul_right _ hlen).trans ?_
    have hD'' : |U| ≤ (n : ℤ) := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast hD
    have hhh : ((h : ℤ) + 1 - (l : ℤ)) * |U| ≤ 3 * (n : ℤ) := by
      linarith only [hpair, hl₁.2, hh₁.2, hD'']
    exact_mod_cast (show ((↑(h + 1 - l) : ℤ)*↑U.natAbs) ≤ (↑(3 * n) : ℤ) by
      push_cast [Nat.le_trans hlh (Nat.le_succ _)]
      simpa only [Int.natCast_natAbs] using hhh)
  · simp [K, Finset.not_nonempty_iff_eq_empty.mp hK]

def incidences (n R : ℕ) (a b : Point) : ℕ :=
  ((Finset.range n).filter (fun k => aligned n k R a b)).card

lemma incidences_le (n R : ℕ) (a b : Point) : incidences n R a b ≤ n := by
  unfold incidences
  simpa using Finset.card_filter_le (Finset.range n) (fun k => aligned n k R a b)

lemma incidences_mul_le {n R : ℕ} (hn : 0 < n) {a b : Point} (hD : latticeDist a b ≤ n) :
    incidences n R a b * latticeDist a b ≤ 6 * n := by
  let U := a.1 - b.1
  let V := a.2 - b.2
  have hD₁ : max (-U).natAbs V.natAbs = latticeDist a b := by
    change max (-U).natAbs V.natAbs = max U.natAbs V.natAbs
    rw [Int.natAbs_neg]
  have hD₂ : max V.natAbs U.natAbs = latticeDist a b := by simp [U, V, latticeDist, max_comm]
  have e₁ := params_bound hn (-U) V (hD₁.trans_le hD)
  have e₂ := params_bound hn V U (hD₂.trans_le hD)
  rw [hD₁] at e₁
  rw [hD₂] at e₂
  have hsub : (Finset.range n).filter (fun k => aligned n k R a b) ⊆
      projectionParams n (-U) V ∪ projectionParams n V U := by
    intro k hk
    obtain ⟨hk, h⟩ := Finset.mem_filter.mp hk
    rcases h with h|h
    · apply Finset.mem_union_left
      apply Finset.mem_filter.mpr
      refine ⟨hk,?_⟩
      have hv := congrArg Prod.fst h
      change (roundedFrame n k a).2 = (roundedFrame n k b).2 at hv
      have hh := div_equal_dist hn hv
      convert hh using 2
      simp [scaledFrame, U, V]
      ring
    · apply Finset.mem_union_right
      apply Finset.mem_filter.mpr
      refine ⟨hk,?_⟩
      have hu := congrArg Prod.fst h
      change (roundedFrame n k a).1 = (roundedFrame n k b).1 at hu
      have hh := div_equal_dist hn hu
      convert hh using 2
      simp [scaledFrame, U, V]
      ring
  have hc : incidences n R a b ≤ (projectionParams n (-U) V).card + (projectionParams n V U).card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [Nat.add_mul]
  omega

lemma incidences_zero_of_far {n R : ℕ} (hn : 0 < n) (hR : 0 < R) {a b : Point}
    (h : R + 2 < latticeDist a b) : incidences n R a b = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hk, hh⟩ := Finset.mem_filter.mp hk
  exact (not_le_of_gt h) (aligned_close hn (Finset.mem_range.mp hk).le hR hh)

lemma count_frames {n R : ℕ} (hn : 0 < n) (hR : 0 < R)
    (hr : 100 * ((n : ℝ) + 1) < (R : ℝ) * (R : ℝ)) {S : Finset Point}
    (hS : coordSpan S n) (hf : avoidsAcute S) :
    S.card ^ 2 ≤ 128 * ∑ a ∈ S, ∑ b ∈ S, incidences n R a b := by
  have h := Finset.sum_le_sum (s := Finset.range n) (fun k hk =>
    card_sq_le_frame_pairs hn (Finset.mem_range.mp hk).le hr hR hS hf)
  simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul, ← Finset.mul_sum] at h
  rw [show 128 * n = n * 128 by omega, Nat.mul_assoc] at h
  apply Nat.le_of_mul_le_mul_left _ hn
  refine h.trans_eq ?_
  congr 2
  change (∑ k ∈ Finset.range n, ((S ×ˢ S).filter (fun p => aligned n k R p.1 p.2)).card) =
    ∑ a ∈ S, ∑ b ∈ S, incidences n R a b
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, incidences]
  rw [Finset.sum_comm, Finset.sum_product]

-- Use the inductive bound on smaller squares to count pairs in distance shells.

lemma sub_avoids {S U : Finset Point} (hU : U ⊆ S) (h : avoidsAcute S) : avoidsAcute U := by
  intro a ha b hb c hc
  exact h a (hU ha) b (hU hb) c (hU hc)

lemma span_mono {S : Finset Point} {m n : ℕ} (h : coordSpan S m) (hmn : m ≤ n) : coordSpan S n := by
  intro a ha b hb
  have hr : (m : ℤ) ≤ n := by exact_mod_cast hmn
  exact ⟨(h a ha b hb).1.trans hr, (h a ha b hb).2.trans hr⟩

lemma span_card {S : Finset Point} {n : ℕ} (hn : 0 < n) (h : coordSpan S n) :
    S.card ≤ 9 * n * n := by
  by_cases hS : S.Nonempty
  · obtain ⟨p, hp⟩ := hS
    let I (x : ℤ) := Finset.Icc (x - n) (x + n)
    have hsub : S ⊆ I p.1 ×ˢ I p.2 := by
      intro q hq
      obtain ⟨h₁, h₂⟩ := h q hq p hp
      obtain ⟨h₁a, h₁b⟩ := abs_le.mp h₁
      obtain ⟨h₂a, h₂b⟩ := abs_le.mp h₂
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
    have hcard (x : ℤ) : (I x).card ≤ 3 * n := by
      change (Finset.Icc _ _).card ≤ _
      rw [Int.card_Icc]
      omega
    calc
      _ ≤ (I p.1 ×ˢ I p.2).card := Finset.card_le_card hsub
      _ ≤ (3 * n) * (3 * n) := by rw [Finset.card_product]; exact Nat.mul_le_mul (hcard _) (hcard _)
      _ = _ := by ring
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

lemma ball_incidence_bound {S : Finset Point} {n R T C : ℕ} (hn : 0 < n)
    (hT : 2 ≤ T) (hS : coordSpan S n) {a : Point} (ha : a ∈ S) (i : ℕ)
    (hlocal : ∀ k ≤ i, (S.filter (fun b => latticeDist a b ≤ T ^ k)).card ≤ C * (2 * T) ^ (k + 1)) :
    (∑ b ∈ S.filter (fun b => latticeDist a b ≤ T ^ i), incidences n R a b) ≤
      (24 * T ^ 2) * C * n * 2 ^ i := by
  have hT' : 0 < T := by omega
  induction i with
  | zero =>
    have hc := hlocal 0 (by simp)
    calc
      _ ≤ ∑ b ∈ S.filter (fun b => latticeDist a b ≤ T ^ 0), n := by
        exact Finset.sum_le_sum (fun b _ => incidences_le n R a b)
      _ ≤ (C * (2 * T) ^ (0 + 1)) * n := by
        simp only [Finset.sum_const, Nat.nsmul_eq_mul]
        exact Nat.mul_le_mul_right _ hc
      _ ≤ _ := by
        simp only [Nat.zero_add, pow_one, pow_zero, mul_one]
        rw [mul_comm C (2 * T)]
        have hA : 2 * T ≤ 24 * T ^ 2 := by
          calc
            2 * T = (2 * T) * 1 := by simp
            _ ≤ (2 * T) * T := Nat.mul_le_mul_left _ (by omega)
            _ ≤ (24 * T) * T := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
            _ = _ := by ring
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hA)
  | succ i ih =>
    let F := S.filter (fun b => latticeDist a b ≤ T ^ i)
    let G := S.filter (fun b => T ^ i < latticeDist a b ∧ latticeDist a b ≤ T ^ (i + 1))
    let H := S.filter (fun b => latticeDist a b ≤ T ^ (i + 1))
    have hpow : T ^ i ≤ T ^ (i + 1) := Nat.pow_le_pow_right hT' (Nat.le_succ _)
    have hsplit : H = F ∪ G := by
      ext b
      simp only [H, F, G, Finset.mem_filter, Finset.mem_union]
      by_cases hb : b ∈ S <;> simp only [hb, true_and, false_and, or_self]; omega
    have hdisj : Disjoint F G := by
      apply Finset.disjoint_left.mpr
      intro b hb hc
      exact (not_le_of_gt (Finset.mem_filter.mp hc).2.1) (Finset.mem_filter.mp hb).2
    have hGc : G.card ≤ C * (2 * T) ^ (i + 2) := by
      refine (Finset.card_le_card (t := H) ?_).trans (hlocal (i + 1) (by simp))
      intro b hb
      obtain ⟨hb, ⟨_, hbd⟩⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hb, hbd⟩
    have hG : (∑ b ∈ G, incidences n R a b) ≤ (24 * T ^ 2) * C * n * 2 ^ i := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hT' i)
      calc
        T ^ i * (∑ b ∈ G, incidences n R a b) ≤ ∑ b ∈ G, 6 * n := by
          rw [Finset.mul_sum]
          apply Finset.sum_le_sum
          intro b hb
          have ⟨hb, hbk⟩ := Finset.mem_filter.mp hb
          have hbd := dist_le.mpr (hS a ha b hb)
          exact (Nat.mul_le_mul_right _ hbk.1.le).trans (by
            rw [mul_comm]; exact incidences_mul_le hn hbd)
        _ ≤ (C * (2 * T) ^ (i + 2)) * (6 * n) := by
          simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using Nat.mul_le_mul_right (6 * n) hGc
        _ = _ := by rw [pow_add, mul_pow 2 T i]; ring
    have hF := ih (fun k hk => hlocal k (hk.trans (Nat.le_succ _)))
    change (∑ b ∈ H, incidences n R a b) ≤ _
    rw [hsplit, Finset.sum_union hdisj, pow_succ]
    calc
      _ ≤ ((24 * T ^ 2) * C * n * 2 ^ i) + ((24 * T ^ 2) * C * n * 2 ^ i) := Nat.add_le_add hF hG
      _ = _ := by ring

-- The coarse cell spacing is comparable to the square root of T^j.
lemma radius_bounds {T j : ℕ} (hT : 64 ≤ T) :
    let n := T ^ j
    let s := (j + 1)/2
    let R := T ^ (s + 1)
    0 < R ∧ R + 2 ≤ T ^ (s + 2) ∧ 100 * ((n : ℝ) + 1) < (R : ℝ) * (R : ℝ) := by
  dsimp only
  set s := (j + 1)/2 with hs
  have hT' : 0 < T := by omega
  have hR : 0 < T ^ (s + 1) := pow_pos hT' _
  have hR₂ : T ^ (s + 1) + 2 ≤ T ^ (s + 2) := by
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ T (s + 1)]
    calc
      _ ≤ T ^ (s + 1) * 3 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  refine ⟨hR, hR₂,?_⟩
  have hh : T ^ j * (T * T) ≤ T ^ (s + 1) * T ^ (s + 1) := by
    rw [← pow_add,← pow_two,← pow_add]
    exact Nat.pow_le_pow_right hT' (by omega)
  have hh' : ((T ^ j : ℕ) : ℝ) * ((T : ℝ) * (T : ℝ)) ≤
      ((T ^ (s + 1) : ℕ) : ℝ) * ((T ^ (s + 1) : ℕ) : ℝ) := by exact_mod_cast hh
  have hT'' : (64 : ℝ) ≤ T := by exact_mod_cast hT
  have hlim : (4096 : ℝ) ≤ (T : ℝ) * (T : ℝ) := by
    nlinarith only [hT'', sq_nonneg ((T : ℝ) - 64)]
  have hj : (1 : ℝ) ≤ ((T ^ j : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < T ^ j from pow_pos hT' j)
  have hl := mul_le_mul_of_nonneg_left hlim (show (0 : ℝ) ≤ ((T ^ j : ℕ) : ℝ) by positivity)
  linarith only [hh', hj, hl]

-- The proof uses cardinality bounds in squares smaller than the current square.
lemma scale_bound (T : ℕ) (hT : 64 ≤ T) :
    ∃ C : ℕ, ∀ j (S : Finset Point), coordSpan S (T ^ j) → avoidsAcute S → S.card ≤ C * (2 * T) ^ j := by
  let A := 24 * T ^ 2
  let L := Nat.clog 2 (128 * A)
  let J := 2 * (L + 5)
  let C := 9 * T ^ J
  have hT' : 0 < T := by omega
  refine ⟨C,?_⟩
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro S hS hf
    let n := T ^ j
    have hn : 0 < n := pow_pos hT' _
    by_cases hj : j < J
    · have hJ := Nat.pow_le_pow_right hT' hj.le
      have hcard := span_card hn hS
      calc
        _ ≤ 9 * n * n := hcard
        _ ≤ (9 * T ^ J) * n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ)
        _ ≤ _ := Nat.mul_le_mul_left _ (by
          dsimp [n]
          rw [mul_pow]
          exact Nat.le_mul_of_pos_left _ (by positivity))
    · let s := (j + 1)/2
      let R := T ^ (s + 1)
      let i := s + 2
      have hi : i + 1 < j := by dsimp [i, s, J] at *; omega
      have hgap : L ≤ j - i := by dsimp [i, s, J] at *; omega
      obtain ⟨hR, hcut, hr⟩ : 0 < R ∧ R + 2 ≤ T ^ i ∧ 100 * ((n : ℝ) + 1) < (R : ℝ) * (R : ℝ) :=
        radius_bounds hT
      have hlocal (a : Point) (k : ℕ) (hk : k ≤ i) :
          (S.filter (fun b => latticeDist a b ≤ T ^ k)).card ≤ C * (2 * T) ^ (k + 1) := by
        apply ih (k + 1) (by omega)
        · apply span_mono (local_span S a (T ^ k))
          rw [pow_succ]
          simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (T ^ k) (show 2 ≤ T by omega)
        · exact sub_avoids (Finset.filter_subset _ _) hf
      have hrow (a : Point) (ha : a ∈ S) : (∑ b ∈ S, incidences n R a b) ≤ A * C * n * 2 ^ i := by
        have he := ball_incidence_bound (R := R) hn (by omega : 2 ≤ T) hS ha i (hlocal a)
        rw [Finset.sum_filter] at he
        convert he using 1
        apply Finset.sum_congr rfl
        intro b hb
        split
        · rfl
        · rename_i hfar
          exact incidences_zero_of_far hn hR (by omega)
      have hcounts := count_frames hn hR hr hS hf
      have hsum : (∑ a ∈ S, ∑ b ∈ S, incidences n R a b) ≤ S.card * (A * C * n * 2 ^ i) := by
        simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using
          (Finset.sum_le_sum (s := S) hrow)
      by_cases hz : S.card = 0
      · simp [hz]
      have hpos : 0 < S.card := by omega
      have hsmall : S.card ≤ 128 * A * C * n * 2 ^ i := by
        apply Nat.le_of_mul_le_mul_left _ hpos
        calc
          _ = S.card ^ 2 := by ring
          _ ≤ 128 * (S.card * (A * C * n * 2 ^ i)) := hcounts.trans (Nat.mul_le_mul_left _ hsum)
          _ = _ := by ring
      -- The shells reach only about half the current exponent.
      have hp : 128 * A * 2 ^ i ≤ 2 ^ j := by
        calc
          _ ≤ 2 ^ (j - i) * 2 ^ i := Nat.mul_le_mul_right _
            ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mp hgap)
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        _ ≤ 128 * A * C * n * 2 ^ i := hsmall
        _ = (128 * A * 2 ^ i) * (C * n) := by ring
        _ ≤ 2 ^ j * (C * n) := Nat.mul_le_mul_right _ hp
        _ = _ := by dsimp [n]; rw [mul_pow]; ring

-- Choose a scale base for the requested exponent and pass to the supremum.

lemma grid_span (N : ℕ) : coordSpan (grid N) N := by
  intro a ha b hb
  simp only [grid, Finset.mem_product, Finset.mem_Icc] at ha hb
  exact ⟨abs_le.mpr ⟨by linarith only [ha.1.1, hb.1.2],
    by linarith only [ha.1.2, hb.1.1]⟩,
    abs_le.mpr ⟨by linarith only [ha.2.1, hb.2.2], by linarith only [ha.2.2, hb.2.1]⟩⟩

lemma lam_le {N T C : ℕ} (h : ∀ j S, coordSpan S (T ^ j) → avoidsAcute S → S.card ≤ C * (2 * T) ^ j)
    {j : ℕ} (hj : N ≤ T ^ j) : lam N ≤ C * (2 * T) ^ j := by
  unfold lam
  apply csSup_le
  · refine ⟨0,∅, Finset.empty_subset _,?_, rfl⟩
    simp
  · rintro k ⟨S, hS, hf, rfl⟩
    apply h j S _ hf
    apply span_mono _ hj
    intro a ha b hb
    exact grid_span N a (hS ha) b (hS hb)

lemma between_powers {T N : ℕ} (hT : 1 < T) (hN : 1 ≤ N) :
    ∃ j : ℕ, N ≤ T ^ j ∧ T ^ j ≤ T * N := by
  let j := Nat.clog T N
  refine ⟨j, (Nat.clog_le_iff_le_pow hT).mp le_rfl,?_⟩
  by_cases hj : j = 0
  · rw [hj, pow_zero]
    exact hN.trans (Nat.le_mul_of_pos_left _ (by omega))
  · have hk : j - 1 < Nat.clog T N := by change j - 1 < j; omega
    have h₁ := (Nat.pow_lt_of_lt_clog hk).le
    rw [← Nat.sub_add_cancel (m := 1) (n := j) (by omega), pow_succ]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_right T h₁

lemma lam_bigO : ∀ ε : ℝ, 0 < ε →
    Asymptotics.IsBigO Filter.atTop (fun N : ℕ => (lam N : ℝ))
      (fun N : ℕ => (N : ℝ) ^ (1 + ε)) := by
  intro ε hε
  obtain ⟨d, hd⟩ := exists_nat_gt (max 6 (ε⁻¹))
  have hd₁ : 6 ≤ d := by exact_mod_cast (le_max_left 6 (ε⁻¹)).trans hd.le
  have hd₂ : 1 ≤ (d : ℝ) * ε := by
    apply (div_le_iff₀ hε).mp
    simpa only [one_div] using (le_max_right 6 (ε⁻¹)).trans hd.le
  let T : ℕ := 2 ^ d
  have ht : 64 ≤ T := Nat.pow_le_pow_right (by decide : 0 < 2) hd₁
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  obtain ⟨C, hC⟩ := scale_bound T ht
  have hTe : (2 : ℝ) ≤ (T : ℝ) ^ ε := by
    calc
      _ = (2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ ≤ (2 : ℝ) ^ ((d : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hd₂
      _ = _ := by rw [Real.rpow_natCast_mul (by norm_num)]; simp [T]
  apply Asymptotics.IsBigO.of_bound ((C : ℝ) * (T : ℝ) ^ (1 + ε))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hN
  obtain ⟨j, hj, hj'⟩ := between_powers (show 1 < T by omega) hN
  have hNt : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : (lam N : ℝ) ≤ (C : ℝ) * ((2 : ℝ) * (T : ℝ)) ^ j := by
    exact_mod_cast lam_le hC hj
  have h₂ : (2 : ℝ) ^ j ≤ ((T : ℝ) ^ j) ^ ε := by
    calc
      _ ≤ ((T : ℝ) ^ ε) ^ j := pow_le_pow_left₀ (by norm_num) hTe j
      _ = _ := by
        rw [← Real.rpow_mul_natCast hTpos.le, mul_comm ε, Real.rpow_natCast_mul hTpos.le]
  have h₃ : (T : ℝ) ^ j ≤ (T : ℝ) * (N : ℝ) := by exact_mod_cast hj'
  change ‖(lam N : ℝ)‖ ≤ _ * ‖(N : ℝ) ^ (1 + ε)‖
  rw [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ lam N),
    Real.norm_of_nonneg (Real.rpow_nonneg hNt.le _)]
  calc
    _ ≤ (C : ℝ) * ((2 : ℝ) * (T : ℝ)) ^ j := h₁
    _ ≤ (C : ℝ) * ((T : ℝ) ^ j * ((T : ℝ) ^ j) ^ ε) := by
      rw [mul_pow, mul_comm ((2 : ℝ) ^ j)]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity)
    _ = (C : ℝ) * ((T : ℝ) ^ j) ^ (1 + ε) := by
      rw [Real.rpow_add (pow_pos hTpos j), Real.rpow_one]
    _ ≤ (C : ℝ) * ((T : ℝ) * (N : ℝ)) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h₃ (by positivity)) (by positivity)
    _ = _ := by rw [Real.mul_rpow hTpos.le hNt.le, mul_assoc]

end OMAStableTriangles

theorem OMA.solution : type_of% @OMA.S_mo_275513.main := by
  exact OMAStableTriangles.lam_bigO
