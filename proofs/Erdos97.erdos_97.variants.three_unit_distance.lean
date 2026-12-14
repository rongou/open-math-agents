import FormalConjectures.ErdosProblems.«97»

/-!
Formal verification of the twenty-point construction in Section 2 of Fishburn and
Reeds, *Unit distances between vertices of a convex polygon* (1992),
doi:10.1016/0925-7721(92)90026-O. The exact vertices arise by circle intersections
and the intermediate value theorem. Rational boxes certify the signs at the two
endpoints and strict supporting lines throughout the parameter interval.
-/

namespace FishburnReeds

open Set EuclideanGeometry

structure Span where
  lo : ℚ
  hi : ℚ

namespace Span

def Has (s : Span) (x : ℝ) : Prop := (s.lo : ℝ) ≤ x ∧ x ≤ (s.hi : ℝ)
def point (q : ℚ) : Span := ⟨q, q⟩
def add (s t : Span) : Span := ⟨s.lo + t.lo, s.hi + t.hi⟩
def sub (s t : Span) : Span := ⟨s.lo - t.hi, s.hi - t.lo⟩
def inv (s : Span) : Span := ⟨s.hi⁻¹, s.lo⁻¹⟩
def mul (s t : Span) : Span :=
  ⟨min (min (s.lo * t.lo) (s.hi * t.lo)) (min (s.lo * t.hi) (s.hi * t.hi)),
   max (max (s.lo * t.lo) (s.hi * t.lo)) (max (s.lo * t.hi) (s.hi * t.hi))⟩

lemma has_point (q : ℚ) : (point q).Has (q : ℝ) := ⟨le_rfl, le_rfl⟩

lemma has_add {s t : Span} {x y : ℝ} (hx : s.Has x) (hy : t.Has y) : (s.add t).Has (x + y) := by
  simpa [Has, add] using And.intro (add_le_add hx.1 hy.1) (add_le_add hx.2 hy.2)

lemma has_sub {s t : Span} {x y : ℝ} (hx : s.Has x) (hy : t.Has y) : (s.sub t).Has (x - y) := by
  simpa [Has, sub] using And.intro (sub_le_sub hx.1 hy.2) (sub_le_sub hx.2 hy.1)

lemma has_inv {s : Span} {x : ℝ} (hx : s.Has x) (hp : 0 < s.lo) : s.inv.Has x⁻¹ := by
  have hlo : (0 : ℝ) < s.lo := by exact_mod_cast hp
  have hpos := hlo.trans_le hx.1
  have hhi := hpos.trans_le hx.2
  simpa [Has, inv] using
    And.intro ((inv_le_inv₀ hhi hpos).mpr hx.2) ((inv_le_inv₀ hpos hlo).mpr hx.1)

lemma const_mul_bounds {a b x : ℝ} (ha : a ≤ x) (hb : x ≤ b) (c : ℝ) :
    min (a * c) (b * c) ≤ x * c ∧ x * c ≤ max (a * c) (b * c) := by
  by_cases hc : 0 ≤ c
  · exact ⟨(min_le_left ..).trans (mul_le_mul_of_nonneg_right ha hc),
      (mul_le_mul_of_nonneg_right hb hc).trans (le_max_right ..)⟩
  · exact ⟨(min_le_right ..).trans (mul_le_mul_of_nonpos_right hb (le_of_not_ge hc)),
      (mul_le_mul_of_nonpos_right ha (le_of_not_ge hc)).trans (le_max_left ..)⟩

lemma has_mul {s t : Span} {x y : ℝ} (hx : s.Has x) (hy : t.Has y) : (s.mul t).Has (x * y) := by
  have h₁ := const_mul_bounds hx.1 hx.2 (t.lo : ℝ)
  have h₂ := const_mul_bounds hx.1 hx.2 (t.hi : ℝ)
  have h₃ := const_mul_bounds hy.1 hy.2 x
  rw [mul_comm (t.lo : ℝ) x, mul_comm (t.hi : ℝ) x, mul_comm y x] at h₃
  unfold Has mul
  push_cast
  exact ⟨(le_min ((min_le_left ..).trans h₁.1) ((min_le_right ..).trans h₂.1)).trans h₃.1,
    h₃.2.trans (max_le (h₁.2.trans (le_max_left ..)) (h₂.2.trans (le_max_right ..)))⟩

def Inside (s t : Span) : Prop := t.lo ≤ s.lo ∧ s.hi ≤ t.hi

lemma has_inside {s t : Span} {x : ℝ} (hx : s.Has x) (h : s.Inside t) : t.Has x :=
  ⟨(by exact_mod_cast h.1 : (t.lo : ℝ) ≤ s.lo).trans hx.1,
   hx.2.trans (by exact_mod_cast h.2 : (s.hi : ℝ) ≤ t.hi)⟩

lemma has_sqrt {s t : Span} {x : ℝ} (hx : s.Has x)
    (hl : t.lo ^ 2 ≤ s.lo) (hu : s.hi ≤ t.hi ^ 2) (ht : 0 ≤ t.hi) : t.Has (√x) :=
  ⟨Real.le_sqrt_of_sq_le ((by exact_mod_cast hl : (t.lo : ℝ) ^ 2 ≤ s.lo).trans hx.1),
   (Real.sqrt_le_left (by exact_mod_cast ht)).mpr
       (hx.2.trans (by exact_mod_cast hu : (s.hi : ℝ) ≤ (t.hi : ℝ) ^ 2))⟩

end Span

abbrev Point := ℝ × ℝ
abbrev Box := Span × Span

def HasPoint (b : Box) (p : Point) : Prop := b.1.Has p.1 ∧ b.2.Has p.2

def sep (p q : Point) : ℝ := (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2)
def sepSpan (p q : Box) : Span :=
  let dx := q.1.sub p.1
  let dy := q.2.sub p.2
  (dx.mul dx).add (dy.mul dy)

lemma has_sep {p q : Point} {P Q : Box} (hp : HasPoint P p) (hq : HasPoint Q q) :
    (sepSpan P Q).Has (sep p q) :=
  let hx := Span.has_sub hq.1 hp.1
  let hy := Span.has_sub hq.2 hp.2
  Span.has_add (Span.has_mul hx hx) (Span.has_mul hy hy)

noncomputable def scale (p q : Point) : ℝ := √((sep p q)⁻¹ - 1 / 4)

/-- Reflect across the vertical axis the intersection obtained by moving from the midpoint
in the direction perpendicular to `q - p`. The two circles have radius one. -/
noncomputable def reflectMeet (p q : Point) : Point :=
  (scale p q * (q.2 - p.2) - (1 / 2) * (p.1 + q.1),
   scale p q * (q.1 - p.1) + (1 / 2) * (p.2 + q.2))

def gap (p q : Point) : ℝ := (p.1 + q.1) * (p.1 + q.1) + (p.2 - q.2) * (p.2 - q.2)

lemma gap_comm (p q : Point) : gap p q = gap q p := by unfold gap; ring

lemma gap_meet {p q : Point} (hp : 0 < sep p q) (hq : sep p q ≤ 4) :
    gap (reflectMeet p q) p = 1 ∧ gap (reflectMeet p q) q = 1 := by
  have hn : 0 ≤ (sep p q)⁻¹ - 1 / 4 :=
    sub_nonneg.mpr ((le_inv_comm₀ (by norm_num) hp).2 (by simpa using hq))
  have hs : scale p q ^ 2 = (sep p q)⁻¹ - 1 / 4 := Real.sq_sqrt hn
  have hprod : (scale p q ^ 2 + 1 / 4) * sep p q = 1 := by
    rw [hs, sub_add_cancel, inv_mul_cancel₀ hp.ne']
  constructor
  · calc
      _ = (scale p q ^ 2 + 1 / 4) * sep p q := by unfold gap reflectMeet sep; ring
      _ = 1 := hprod
  · calc
      _ = (scale p q ^ 2 + 1 / 4) * sep p q := by unfold gap reflectMeet sep; ring
      _ = 1 := hprod

def meetX (P Q : Box) (s : Span) : Span :=
  (s.mul (Q.2.sub P.2)).sub ((Span.point (1 / 2)).mul (P.1.add Q.1))

def meetY (P Q : Box) (s : Span) : Span :=
  (s.mul (Q.1.sub P.1)).add ((Span.point (1 / 2)).mul (P.2.add Q.2))

def MeetCertificate (P Q : Box) (s : Span) (R : Box) : Prop :=
  let d := sepSpan P Q
  let radicand := d.inv.sub (Span.point (1 / 4))
  0 < d.lo ∧ d.hi ≤ 4 ∧ s.lo ^ 2 ≤ radicand.lo ∧ radicand.hi ≤ s.hi ^ 2 ∧ 0 ≤ s.hi ∧
    (meetX P Q s).Inside R.1 ∧ (meetY P Q s).Inside R.2

lemma meet_sound {P Q R : Box} {s : Span} {p q : Point}
    (hc : MeetCertificate P Q s R) (hp : HasPoint P p) (hq : HasPoint Q q) :
    HasPoint R (reflectMeet p q) ∧ 0 < sep p q ∧ sep p q ≤ 4 := by
  rcases hc with ⟨hlo, hhi, hsqLo, hsqHi, hs, hx, hy⟩
  have hd := has_sep hp hq
  have hquarter : (Span.point (1 / 4)).Has (1 / 4 : ℝ) := by norm_num [Span.Has, Span.point]
  have hhalf : (Span.point (1 / 2)).Has (1 / 2 : ℝ) := by norm_num [Span.Has, Span.point]
  have hk : s.Has (scale p q) :=
    Span.has_sqrt (Span.has_sub (Span.has_inv hd hlo) hquarter) hsqLo hsqHi hs
  refine ⟨⟨?_, ?_⟩, (by exact_mod_cast hlo : (0 : ℝ) < (sepSpan P Q).lo).trans_le hd.1,
    hd.2.trans (by exact_mod_cast hhi)⟩
  · exact Span.has_inside
      (Span.has_sub (Span.has_mul hk (Span.has_sub hq.2 hp.2))
        (Span.has_mul hhalf (Span.has_add hp.1 hq.1))) hx
  · exact Span.has_inside
      (Span.has_add (Span.has_mul hk (Span.has_sub hq.1 hp.1))
        (Span.has_mul hhalf (Span.has_add hp.2 hq.2))) hy

structure Diagram (α : Type) where
  p1 : α
  p2 : α
  p3 : α
  p4 : α
  p5 : α
  p6 : α
  p7 : α
  p8 : α
  p9 : α
  p10 : α

def Diagram.atIndex {α : Type} (p : Diagram α) : Fin 10 → α :=
  ![p.p1, p.p2, p.p3, p.p4, p.p5, p.p6, p.p7, p.p8, p.p9, p.p10]

noncomputable def points (t : ℝ) : Diagram Point :=
  let p4 : Point := (0.520, 0.030)
  let p5 : Point := (t, 0.033)
  let p6 : Point := (0.522, 0.0361)
  let p9 := reflectMeet p4 p5
  let p8 := reflectMeet p4 p6
  let p7 := reflectMeet p5 p6
  let p1 := reflectMeet p6 p9
  let p2 := reflectMeet p5 p8
  let p3 := reflectMeet p4 p7
  let p10 := reflectMeet p1 p2
  ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10⟩

structure Certificate where
  input : Span
  p1 : Box
  p2 : Box
  p3 : Box
  p7 : Box
  p8 : Box
  p9 : Box
  p10 : Box
  s1 : Span
  s2 : Span
  s3 : Span
  s7 : Span
  s8 : Span
  s9 : Span
  s10 : Span

def Certificate.boxes (c : Certificate) : Diagram Box :=
  ⟨c.p1, c.p2, c.p3, (Span.point 0.520, Span.point 0.030),
   (c.input, Span.point 0.033), (Span.point 0.522, Span.point 0.0361),
   c.p7, c.p8, c.p9, c.p10⟩

def Certificate.Valid (c : Certificate) : Prop :=
  let b := c.boxes
  MeetCertificate b.p4 b.p5 c.s9 b.p9 ∧
  MeetCertificate b.p4 b.p6 c.s8 b.p8 ∧
  MeetCertificate b.p5 b.p6 c.s7 b.p7 ∧
  MeetCertificate b.p6 b.p9 c.s1 b.p1 ∧
  MeetCertificate b.p5 b.p8 c.s2 b.p2 ∧
  MeetCertificate b.p4 b.p7 c.s3 b.p3 ∧
  MeetCertificate b.p1 b.p2 c.s10 b.p10

instance (P Q : Box) (s : Span) (R : Box) : Decidable (MeetCertificate P Q s R) := by
  unfold MeetCertificate Span.Inside
  infer_instance

instance (c : Certificate) : Decidable c.Valid := by
  unfold Certificate.Valid
  infer_instance

def Separated (p q : Point) : Prop := 0 < sep p q ∧ sep p q ≤ 4

def Diagram.Separated (d : Diagram Point) : Prop :=
  FishburnReeds.Separated d.p4 d.p5 ∧ FishburnReeds.Separated d.p4 d.p6 ∧
  FishburnReeds.Separated d.p5 d.p6 ∧ FishburnReeds.Separated d.p6 d.p9 ∧
  FishburnReeds.Separated d.p5 d.p8 ∧ FishburnReeds.Separated d.p4 d.p7 ∧
  FishburnReeds.Separated d.p1 d.p2

lemma Certificate.sound {c : Certificate} (hc : c.Valid) {t : ℝ} (ht : c.input.Has t) :
    (∀ i, HasPoint (c.boxes.atIndex i) ((points t).atIndex i)) ∧ (points t).Separated := by
  rcases hc with ⟨c9, c8, c7, c1, c2, c3, c10⟩
  have h4 : HasPoint c.boxes.p4 (points t).p4 := by norm_num [Certificate.boxes, points, HasPoint, Span.Has, Span.point]
  have h5 : HasPoint c.boxes.p5 (points t).p5 :=
    ⟨ht, by norm_num [Certificate.boxes, points, Span.Has, Span.point]⟩
  have h6 : HasPoint c.boxes.p6 (points t).p6 := by norm_num [Certificate.boxes, points, HasPoint, Span.Has, Span.point]
  obtain ⟨h9, s9⟩ := meet_sound c9 h4 h5
  obtain ⟨h8, s8⟩ := meet_sound c8 h4 h6
  obtain ⟨h7, s7⟩ := meet_sound c7 h5 h6
  obtain ⟨h1, s1⟩ := meet_sound c1 h6 h9
  obtain ⟨h2, s2⟩ := meet_sound c2 h5 h8
  obtain ⟨h3, s3⟩ := meet_sound c3 h4 h7
  obtain ⟨h10, s10⟩ := meet_sound c10 h1 h2
  refine ⟨?_, s9, s8, s7, s1, s2, s3, s10⟩
  intro i
  fin_cases i
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10

lemma continuousOn_meet {s : Set ℝ} {p q : ℝ → Point} (hp : ContinuousOn p s)
    (hq : ContinuousOn q s) (hne : ∀ t ∈ s, sep (p t) (q t) ≠ 0) :
    ContinuousOn (fun t => reflectMeet (p t) (q t)) s := by
  have dx := hq.fst.sub hp.fst
  have dy := hq.snd.sub hp.snd
  have hsep : ContinuousOn (fun t => sep (p t) (q t)) s := (dx.mul dx).add (dy.mul dy)
  have hs := ((hsep.inv₀ hne).sub (continuousOn_const (c := (1 / 4 : ℝ)))).sqrt
  exact ((hs.mul dy).sub (continuousOn_const.mul (hp.fst.add hq.fst))).prodMk
    ((hs.mul dx).add (continuousOn_const.mul (hp.snd.add hq.snd)))

noncomputable def residual (t : ℝ) : ℝ := gap (points t).p3 (points t).p10 - 1

lemma continuousOn_residual {s : Set ℝ} (h : ∀ t ∈ s, (points t).Separated) :
    ContinuousOn residual s := by
  have h4 : ContinuousOn (fun t => (points t).p4) s := continuousOn_const
  have h5 : ContinuousOn (fun t => (points t).p5) s := continuousOn_id.prodMk continuousOn_const
  have h6 : ContinuousOn (fun t => (points t).p6) s := continuousOn_const
  have h9 : ContinuousOn (fun t => (points t).p9) s :=
    continuousOn_meet h4 h5 fun t ht => (h t ht).1.1.ne'
  have h8 : ContinuousOn (fun t => (points t).p8) s :=
    continuousOn_meet h4 h6 fun t ht => (h t ht).2.1.1.ne'
  have h7 : ContinuousOn (fun t => (points t).p7) s :=
    continuousOn_meet h5 h6 fun t ht => (h t ht).2.2.1.1.ne'
  have h1 : ContinuousOn (fun t => (points t).p1) s :=
    continuousOn_meet h6 h9 fun t ht => (h t ht).2.2.2.1.1.ne'
  have h2 : ContinuousOn (fun t => (points t).p2) s :=
    continuousOn_meet h5 h8 fun t ht => (h t ht).2.2.2.2.1.1.ne'
  have h3 : ContinuousOn (fun t => (points t).p3) s :=
    continuousOn_meet h4 h7 fun t ht => (h t ht).2.2.2.2.2.1.1.ne'
  have h10 : ContinuousOn (fun t => (points t).p10) s :=
    continuousOn_meet h1 h2 fun t ht => (h t ht).2.2.2.2.2.2.1.ne'
  let hx := h3.fst.add h10.fst
  let hy := h3.snd.sub h10.snd
  exact ((hx.mul hx).add (hy.mul hy)).sub continuousOn_const

def gapSpan (P Q : Box) : Span :=
  let sx := P.1.add Q.1
  let dy := P.2.sub Q.2
  (sx.mul sx).add (dy.mul dy)

lemma gap_sound {P Q : Box} {p q : Point} (hp : HasPoint P p) (hq : HasPoint Q q) :
    (gapSpan P Q).Has (gap p q) :=
  let hx := Span.has_add hp.1 hq.1
  let hy := Span.has_sub hp.2 hq.2
  Span.has_add (Span.has_mul hx hx) (Span.has_mul hy hy)


def low : ℚ := 0.520996246862
def high : ℚ := 0.520996246867

def leftCert : Certificate where
  input := ⟨low, low⟩
  p1 := (⟨0.4696338217326217588720322808, 0.4696338217326217588720322817⟩, ⟨-0.0929827780765309151519048316, -0.092982778076530915151904831⟩)
  p2 := (⟨0.4714142370226544944111027069, 0.4714142370226544944111027077⟩, ⟨-0.0899692297927653202396800259, -0.0899692297927653202396800253⟩)
  p3 := (⟨0.4731261802960647521920470708, 0.4731261802960647521920470717⟩, ⟨-0.0870486651378318246478051766, -0.087048665137831824647805176⟩)
  p7 := (⟨0.4298721256057300401737854724, 0.4298721256057300401737854725⟩, ⟨0.3425954428614384693817107204, 0.3425954428614384693817107205⟩)
  p8 := (⟨0.4292246460909673742570536514, 0.4292246460909673742570536515⟩, ⟨0.3445990642921204505760831644, 0.3445990642921204505760831645⟩)
  p9 := (⟨0.4285395748038715219232398935, 0.4285395748038715219232398936⟩, ⟨0.3466586095953978975630639829, 0.346658609595397897563063983⟩)
  p10 := (⟨0.3904409423051818899086370975, 0.3904409423051818899086379081⟩, ⟨0.4171852337247935859149629566, 0.4171852337247935859149637188⟩)
  s1 := ⟨3.042593507118019525121437072, 3.0425935071180195251214370733⟩
  s2 := ⟨3.0376364757365973524269296244, 3.0376364757365973524269296257⟩
  s3 := ⟨3.0328728865032408089312357496, 3.0328728865032408089312357509⟩
  s7 := ⟨306.893628721525819410898539507, 306.8936287215258194108985395071⟩
  s8 := ⟨155.7745321460602252880415822014, 155.7745321460602252880415822015⟩
  s9 := ⟨316.3458994116238406410799645057, 316.3458994116238406410799645058⟩
  s10 := ⟨285.6980843217141899568253411352, 285.6980843217141899568254960478⟩

def rightCert : Certificate where
  input := ⟨high, high⟩
  p1 := (⟨0.4696338218129526765489474867, 0.4696338218129526765489474875⟩, ⟨-0.0929827774594164070828160536, -0.092982777459416407082816053⟩)
  p2 := (⟨0.4714142370159268155602824447, 0.4714142370159268155602824455⟩, ⟨-0.0899692298067083741819597955, -0.0899692298067083741819597949⟩)
  p3 := (⟨0.473126180225728018794465502, 0.4731261802257280187944655029⟩, ⟨-0.0870486657346199307815640603, -0.0870486657346199307815640597⟩)
  p7 := (⟨0.4298721260529317470645860878, 0.4298721260529317470645860879⟩, ⟨0.3425954414725798410021747867, 0.3425954414725798410021747868⟩)
  p8 := (⟨0.4292246460909673742570536514, 0.4292246460909673742570536515⟩, ⟨0.3445990642921204505760831644, 0.3445990642921204505760831645⟩)
  p9 := (⟨0.4285395743282779750630921971, 0.4285395743282779750630921972⟩, ⟨0.3466586110200214066687365762, 0.3466586110200214066687365763⟩)
  p10 := (⟨0.3904409065132840403055326863, 0.3904409065132840403055334843⟩, ⟨0.4171852945468098948142866719, 0.4171852945468098948142873982⟩)
  s1 := ⟨3.0425934926537092943026529027, 3.042593492653709294302652904⟩
  s2 := ⟨3.0376364757230296645379285744, 3.0376364757230296645379285757⟩
  s3 := ⟨3.0328729004685621734436004041, 3.0328729004685621734436004054⟩
  s7 := ⟨306.8936288665908861498664799606, 306.8936288665908861498664799607⟩
  s8 := ⟨155.7745321460602252880415822014, 155.7745321460602252880415822015⟩
  s9 := ⟨316.3458992539259916876973990547, 316.3458992539259916876973990548⟩
  s10 := ⟨285.6981322840685278103058251499, 285.6981322840685278103059759107⟩

def fullCert : Certificate where
  input := ⟨low, high⟩
  p1 := (⟨0.46963381631244606845541521, 0.4696338272331283970274039966⟩, ⟨-0.0929827797375912069968050637, -0.0929827757983561230934276638⟩)
  p2 := (⟨0.4714142370159268155602824447, 0.4714142370226544944111027077⟩, ⟨-0.0899692298079535026183630127, -0.0899692297915201918033446466⟩)
  p3 := (⟨0.473126174996490847849197596, 0.4731261855253019510257673375⟩, ⟨-0.0870486672926603220252247828, -0.0870486635797914405064004705⟩)
  p7 := (⟨0.4298721256032300401737854724, 0.4298721260554317470645860879⟩, ⟨0.3425954413269703257740816233, 0.3425954430070479853351292176⟩)
  p8 := (⟨0.4292246460909673742570536514, 0.4292246460909673742570536515⟩, ⟨0.3445990642921204505760831644, 0.3445990642921204505760831645⟩)
  p9 := (⟨0.4285395743282779750630921971, 0.4285395748038715219232398936⟩, ⟨0.3466586094382919103991066178, 0.3466586111771273946211831862⟩)
  p10 := (⟨0.3904392541389264951577220814, 0.3904425946828573887270372017⟩, ⟨0.4171830508319909284699670873, 0.4171874774446987564479638834⟩)
  s1 := ⟨3.0425934912042245642246812579, 3.0425935085675042624886787056⟩
  s2 := ⟨3.0376364757230296645379285744, 3.0376364757365973524269296257⟩
  s3 := ⟨3.0328728851568481003226696913, 3.0328729018149548884414078811⟩
  s7 := ⟨306.893628721525819410898539507, 306.8936288665908861498664799607⟩
  s8 := ⟨155.7745321460602252880415822014, 155.7745321460602252880415822015⟩
  s9 := ⟨316.3458992539259916876973990547, 316.3458994116238406410799645058⟩
  s10 := ⟨285.6977424631207237960803194711, 285.698474143277032755127675555⟩

def normal : Fin 10 → ℚ := ![-1.5908, -0.58849, -0.49332, -0.36627, -0.32794, -0.0116, 0.31187, 0.32789, 0.43642, 1.5402]

set_option maxRecDepth 4096 in
lemma left_valid : leftCert.Valid := by decide +kernel

set_option maxRecDepth 4096 in
lemma right_valid : rightCert.Valid := by decide +kernel

set_option maxRecDepth 4096 in
lemma full_valid : fullCert.Valid := by decide +kernel

lemma residual_pos : 0 < residual (low : ℝ) := by
  have h := (Certificate.sound left_valid (⟨le_rfl, le_rfl⟩ : leftCert.input.Has (low : ℝ))).1
  have hc := gap_sound (h 2) (h 9)
  have hb : 1 < (gapSpan leftCert.boxes.p3 leftCert.boxes.p10).lo := by decide +kernel
  exact sub_pos.mpr ((by exact_mod_cast hb : (1 : ℝ) < (gapSpan leftCert.boxes.p3 leftCert.boxes.p10).lo).trans_le hc.1)

lemma residual_neg : residual (high : ℝ) < 0 := by
  have h := (Certificate.sound right_valid (⟨le_rfl, le_rfl⟩ : rightCert.input.Has (high : ℝ))).1
  have hc := gap_sound (h 2) (h 9)
  have hb : (gapSpan rightCert.boxes.p3 rightCert.boxes.p10).hi < 1 := by decide +kernel
  exact sub_neg.mpr (hc.2.trans_lt (by exact_mod_cast hb))

lemma exists_root : ∃ t : ℝ, fullCert.input.Has t ∧ residual t = 0 := by
  have hle : (low : ℝ) ≤ high := by exact_mod_cast (show low ≤ high by decide +kernel)
  have hcont := continuousOn_residual (s := Icc (low : ℝ) (high : ℝ))
    fun _ ht => (Certificate.sound full_valid ht).2
  exact intermediate_value_Icc' hle hcont ⟨residual_neg.le, residual_pos.le⟩

def supportSpan (a : ℚ) (P : Box) (same : Bool) : Span :=
  ((Span.point (if same then 1 else -1)).mul P.1).add ((Span.point a).mul P.2)

/-- For each right-hand point, its supporting form attains a strictly higher value
there than at every other point, using boxes uniform over the whole parameter interval.
Reflection gives the corresponding inequalities for the left-hand points. -/
def Supports (B : Diagram Box) : Prop :=
  ∀ i j : Fin 10,
    let own := (supportSpan (normal i) (B.atIndex i) true).lo
    (i ≠ j → (supportSpan (normal i) (B.atIndex j) true).hi < own) ∧
      (supportSpan (normal i) (B.atIndex j) false).hi < own

instance (B : Diagram Box) : Decidable (Supports B) := by
  unfold Supports
  infer_instance

set_option maxRecDepth 4096 in
lemma supports_cert : Supports fullCert.boxes := by decide +kernel

abbrev Vertex := Bool × Fin 10

def side (b : Bool) : ℝ := if b then 1 else -1

noncomputable def vertex (D : Diagram Point) (v : Vertex) : ℝ² :=
  !₂[side v.1 * (D.atIndex v.2).1, (D.atIndex v.2).2]

noncomputable def supportingForm (i : Vertex) (z : ℝ²) : ℝ :=
  side i.1 * z 0 + (normal i.2 : ℝ) * z 1

lemma form_on_vertex (D : Diagram Point) (i j : Vertex) :
    supportingForm i (vertex D j) =
      (if i.1 = j.1 then 1 else -1) * (D.atIndex j.2).1 +
        (normal i.2 : ℝ) * (D.atIndex j.2).2 := by
  obtain ⟨i, k⟩ := i
  obtain ⟨j, l⟩ := j
  cases i <;> cases j <;> simp [supportingForm, vertex, side]

lemma form_has {D : Diagram Point} {B : Diagram Box}
    (h : ∀ i, HasPoint (B.atIndex i) (D.atIndex i)) (i j : Vertex) :
    (supportSpan (normal i.2) (B.atIndex j.2) (decide (i.1 = j.1))).Has
      (supportingForm i (vertex D j)) := by
  rw [form_on_vertex]
  have hy := Span.has_mul (Span.has_point (normal i.2)) (h j.2).2
  by_cases he : i.1 = j.1
  · simpa only [supportSpan, he, if_true, decide_true, Rat.cast_one] using
      Span.has_add (Span.has_mul (Span.has_point 1) (h j.2).1) hy
  · simpa only [supportSpan, he, if_false, decide_false, Bool.false_eq_true, Rat.cast_neg, Rat.cast_one] using
      Span.has_add (Span.has_mul (Span.has_point (-1)) (h j.2).1) hy

lemma form_strict {D : Diagram Point} {B : Diagram Box}
    (h : ∀ i, HasPoint (B.atIndex i) (D.atIndex i)) (hb : Supports B)
    {i j : Vertex} (hne : i ≠ j) : supportingForm i (vertex D j) < supportingForm i (vertex D i) := by
  have hi := form_has h i i
  simp only [decide_true] at hi
  have hj := form_has h i j
  by_cases he : i.1 = j.1
  · have hne₂ : i.2 ≠ j.2 := fun e => hne (Prod.ext he e)
    simp only [he, decide_true] at hj
    exact hj.2.trans_lt ((by exact_mod_cast (hb i.2 j.2).1 hne₂ :
      ((supportSpan (normal i.2) (B.atIndex j.2) true).hi : ℝ) <
        (supportSpan (normal i.2) (B.atIndex i.2) true).lo).trans_le hi.1)
  · simp only [he, decide_false] at hj
    exact hj.2.trans_lt ((by exact_mod_cast (hb i.2 j.2).2 :
      ((supportSpan (normal i.2) (B.atIndex j.2) false).hi : ℝ) <
        (supportSpan (normal i.2) (B.atIndex i.2) true).lo).trans_le hi.1)

lemma line_convex (i : Vertex) (c : ℝ) :
    Convex ℝ {z : ℝ² | supportingForm i z < c} := by
  apply convex_halfSpace_lt _ c
  constructor
  · intro x y
    simp [supportingForm]
    ring
  · intro r x
    simp [supportingForm]
    ring

def unitEdges : List (Fin 10 × Fin 10) :=
  [(8,3), (8,4), (7,3), (7,5), (6,4), (6,5), (0,5), (0,8),
   (1,4), (1,7), (2,3), (2,6), (9,0), (9,1), (2,9)]

def neighbors : Fin 10 → Fin 3 → Fin 10 :=
  ![![5,8,9], ![4,7,9], ![3,6,9], ![2,7,8], ![1,6,8],
    ![0,6,7], ![2,4,5], ![1,3,5], ![0,3,4], ![0,1,2]]

lemma neighbors_injective : ∀ i : Fin 10, Function.Injective (neighbors i) := by decide

lemma neighbors_oriented : ∀ i : Fin 10, ∀ k : Fin 3,
    (i, neighbors i k) ∈ unitEdges ∨ (neighbors i k, i) ∈ unitEdges := by decide

lemma unit_gaps {t : ℝ} (h : (points t).Separated) (hr : residual t = 0) :
    ∀ e ∈ unitEdges, gap ((points t).atIndex e.1) ((points t).atIndex e.2) = 1 := by
  rcases h with ⟨s9, s8, s7, s1, s2, s3, s10⟩
  obtain ⟨g94, g95⟩ := gap_meet s9.1 s9.2
  obtain ⟨g84, g86⟩ := gap_meet s8.1 s8.2
  obtain ⟨g75, g76⟩ := gap_meet s7.1 s7.2
  obtain ⟨g16, g19⟩ := gap_meet s1.1 s1.2
  obtain ⟨g25, g28⟩ := gap_meet s2.1 s2.2
  obtain ⟨g34, g37⟩ := gap_meet s3.1 s3.2
  obtain ⟨g101, g102⟩ := gap_meet s10.1 s10.2
  have g310 : gap (points t).p3 (points t).p10 = 1 := sub_eq_zero.mp hr
  intro e he
  simp only [unitEdges, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact g94
  · exact g95
  · exact g84
  · exact g86
  · exact g75
  · exact g76
  · exact g16
  · exact g19
  · exact g25
  · exact g28
  · exact g34
  · exact g37
  · exact g101
  · exact g102
  · exact g310

lemma opposite_dist (D : Diagram Point) (b : Bool) (i j : Fin 10)
    (hu : gap (D.atIndex i) (D.atIndex j) = 1) :
    dist (vertex D (b, i)) (vertex D (!b, j)) = 1 := by
  refine (sq_eq_sq₀ dist_nonneg zero_le_one).mp ?_
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  cases b <;> simp [vertex, side, Real.dist_eq, sq_abs] <;> unfold gap at hu <;> nlinarith

lemma convex_family {D : Diagram Point}
    (hs : ∀ i j : Vertex, i ≠ j → supportingForm i (vertex D j) < supportingForm i (vertex D i)) :
    ConvexIndependent ℝ (vertex D) := by
  intro s i hi
  by_contra hnot
  have hsub : vertex D '' s ⊆ {z | supportingForm i z < supportingForm i (vertex D i)} := by
    rintro z ⟨j, hj, rfl⟩
    exact hs i j (fun e => hnot (e.symm ▸ hj))
  have hbad := convexHull_min hsub (line_convex i (supportingForm i (vertex D i))) hi
  exact lt_irrefl (supportingForm i (vertex D i)) hbad

end FishburnReeds

open FishburnReeds EuclideanGeometry in
theorem OMA.solution : type_of% @Erdos97.erdos_97.variants.three_unit_distance := by
  classical
  obtain ⟨t, ht, hr⟩ := exists_root
  obtain ⟨hbox, hsep⟩ := Certificate.sound full_valid ht
  let D := points t
  let A : Finset ℝ² := Finset.univ.image (vertex D)
  have hs : ∀ i j : Vertex, i ≠ j → supportingForm i (vertex D j) < supportingForm i (vertex D i) :=
    fun _ _ => form_strict hbox supports_cert
  have hind := convex_family hs
  have hA : (A : Set ℝ²) = Set.range (vertex D) := by simp [A]
  refine ⟨A, ⟨vertex D (true, 0), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩⟩, ?_, ?_⟩
  · rw [hA]
    exact (convexIndependent_set_iff_notMem_convexHull_sdiff.mp hind.range)
  · intro p hp
    obtain ⟨⟨b, i⟩, _, rfl⟩ := Finset.mem_image.mp hp
    let f : Fin 3 → ℝ² := fun k => vertex D (!b, neighbors i k)
    have hf : Function.Injective f := fun _ _ he =>
      neighbors_injective i (congrArg Prod.snd (hind.injective he))
    have hcard : (Finset.univ.image f).card = 3 := by rw [Finset.card_image_of_injective _ hf]; simp
    change 3 ≤ (A.filter fun q => dist (vertex D (b, i)) q = 1).card
    rw [← hcard]
    apply Finset.card_le_card
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨k, _, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
    apply opposite_dist
    rcases neighbors_oriented i k with he | he
    · exact unit_gaps hsep hr _ he
    · rw [gap_comm]
      exact unit_gaps hsep hr _ he
