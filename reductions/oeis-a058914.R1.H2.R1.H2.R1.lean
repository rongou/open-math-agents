import OMAReductions.R_oeis_a058914_R1_H2_R1

/-!
The two functional equations transport each Stern–Brocot interval into its dyadic image. Integer cross-products discard precisely those cells whose domain, dyadic image and target interval have empty common intersection. Every fixed point survives every round. Conversely, each surviving cell contains a point whose deviation from the diagonal is at most the dyadic mesh. Compactness proves that the all-precisions integer spread condition is equivalent to uniqueness, for every continuous solution of the two functional equations.

The arithmetic test passes through precision 2^512. Every fixed point in [5/12,3/7] belongs to the certified decimal interval of width 10^(-100), and a sign change proves this interval is inhabited. This finite result does not establish uniqueness at infinite depth.

Credit: @ordinarybob
-/
namespace OMA.R_oeis_a058914_R1_H2_R1_H2_R1
open Set
private abbrev U := Icc (0:ℝ) 1
private noncomputable def L (t : ℝ) := t/(1+t)
private noncomputable def R (t : ℝ) := 1/(2-t)
private def equations (f : ℝ→ℝ) : Prop :=
    (∀ t∈U, f (L t)=f t/2) ∧ (∀ t∈U, f (1-t)=1-f t)

private theorem reflectU {u : ℝ} (h : u∈U) : 1-u∈U := ⟨by linarith [h.2],by linarith [h.1]⟩
private theorem LU {u : ℝ} (h : u∈U) : L u∈U := by
  have p : 0<1+u := by linarith [h.1]
  exact ⟨div_nonneg h.1 p.le,(div_le_iff₀ p).mpr (by linarith)⟩

private theorem right_rule {f : ℝ→ℝ} (eq : equations f) {u : ℝ} (hu : u∈U) :
    f (R u)=(1+f u)/2 := by
  have a : R u=1-L (1-u) := by
    unfold R L
    have : 0<2-u := by linarith [hu.2]
    rw [show 1+(1-u)=2-u by ring]
    field_simp <;> ring
  rw [a,eq.2 _ (LU (reflectU hu)),eq.1 _ (reflectU hu),eq.2 _ hu];ring

private theorem branches {u : ℝ} (hu : u∈U) :
    (∃ t∈U, u=L t) ∨ (∃ t∈U, u=R t) := by
  by_cases split : u ≤ 1/2
  · left
    have pos : 0<1-u := by linarith
    refine ⟨u/(1-u),⟨div_nonneg hu.1 pos.le,(div_le_iff₀ pos).mpr (by linarith)⟩,?_⟩
    unfold L
    field_simp <;> ring
  · right
    have pos : 0<u := by linarith
    refine ⟨(2*u-1)/u,⟨div_nonneg (by linarith) pos.le,(div_le_iff₀ pos).mpr (by linarith [hu.2])⟩,?_⟩
    unfold R
    field_simp <;> ring

/-- The largest value obeys the two contracting functional equations;
reflection gives the lower bound on the entire interval. -/
theorem in_range {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {u : ℝ} (hu : u∈U) :
    f u∈U := by
  obtain ⟨w,hw,mx⟩ := isCompact_Icc.exists_isMaxOn (show U.Nonempty from ⟨0,by norm_num [U]⟩) hc
  have top : f w ≤ 1 := by
    rcases branches hw with ⟨t,ht,e⟩|⟨t,ht,e⟩
    · have a := eq.1 t ht
      have b : f t ≤ f w := mx ht
      rw [←e] at a;linarith
    · have a := right_rule eq ht
      have b : f t ≤ f w := mx ht
      rw [←e] at a;linarith
  have upper (t : ℝ) (h : t∈U) : f t ≤ 1 := (mx h).trans top
  have low := upper (1-u) (reflectU hu)
  rw [eq.2 u hu] at low
  exact ⟨by linarith,upper _ hu⟩

private structure Cell where
  a : ℕ
  b : ℕ
  c : ℕ
  e : ℕ
  i : ℕ
  d : ℕ
deriving DecidableEq, Repr

private def start : Cell := ⟨0,1,1,1,0,1⟩
private def left (s : Cell) : Cell := ⟨s.a,s.b,s.a+s.c,s.b+s.e,2*s.i,2*s.d⟩
private def right (s : Cell) : Cell := ⟨s.a+s.c,s.b+s.e,s.c,s.e,2*s.i+1,2*s.d⟩
private def valid (s : Cell) := 0<s.b ∧ 0<s.e ∧ 0<s.d ∧ s.a*s.e ≤ s.c*s.b
private noncomputable def proj (s : Cell) (u : ℝ) : ℝ :=
  ((1-u)*s.a+u*s.c)/((1-u)*s.b+u*s.e)
private noncomputable def dyad (s : Cell) (v : ℝ) : ℝ := (s.i+v)/s.d
private def tracked (f : ℝ→ℝ) (x : ℝ) (s : Cell) := valid s ∧
  ∃ u∈U, x=proj s u ∧ f x=dyad s (f u)

private theorem posDen {s : Cell} (v : valid s) {t : ℝ} (ht : t∈U) :
    0<(1-t)*(s.b:ℝ)+t*s.e := by
  have b : (1:ℝ) ≤ s.b := by exact_mod_cast v.1
  have e : (1:ℝ) ≤ s.e := by exact_mod_cast v.2.1
  have h1 := mul_le_mul_of_nonneg_left b (sub_nonneg.mpr ht.2)
  have h2 := mul_le_mul_of_nonneg_left e ht.1
  linarith

private theorem proj_bounds {s : Cell} (v : valid s) {u : ℝ} (hu : u∈U) :
    (s.a:ℝ) ≤ proj s u*s.b ∧ proj s u*s.e ≤ s.c := by
  have o : (s.a:ℝ)*s.e ≤ s.c*s.b := by exact_mod_cast v.2.2.2
  have den := posDen v hu
  unfold proj
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀ den,div_le_iff₀ den]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left o hu.1]
  · nlinarith only [mul_le_mul_of_nonneg_left o (sub_nonneg.mpr hu.2)]

private theorem child_valid {s : Cell} (v : valid s) : valid (left s) ∧ valid (right s) := by
  obtain ⟨b,e,d,o⟩ := v
  simp only [valid,left,right,Nat.add_mul,Nat.mul_add]
  constructor <;> exact ⟨by omega,by omega,by omega,by omega⟩

private theorem chart_left (s : Cell) {u : ℝ} (hu : u∈U) :
    proj s (L u)=proj (left s) u := by
  have p : 1+u≠0 := by linarith [hu.1]
  have cv (a c : ℝ) : (1-L u)*a+L u*c=((1-u)*a+u*(a+c))/(1+u) := by
    unfold L;field_simp;ring
  unfold proj left
  push_cast
  rw [cv,cv,div_div_div_cancel_right₀ p]

private theorem chart_right (s : Cell) {u : ℝ} (hu : u∈U) :
    proj s (R u)=proj (right s) u := by
  have p : 2-u≠0 := by linarith [hu.2]
  have cv (a c : ℝ) : (1-R u)*a+R u*c=((1-u)*(a+c)+u*c)/(2-u) := by
    unfold R;field_simp;ring
  unfold proj right
  push_cast
  rw [cv,cv,div_div_div_cancel_right₀ p]

private theorem child_track {f : ℝ→ℝ} (eq : equations f) {x : ℝ} {s : Cell} (h : tracked f x s) :
    tracked f x (left s) ∨ tracked f x (right s) := by
  obtain ⟨v,u,hu,xx,ff⟩ := h
  obtain ⟨lv,rv⟩ := child_valid v
  rcases branches hu with ⟨t,ht,e⟩|⟨t,ht,e⟩
  · refine Or.inl ⟨lv,t,ht,by rw [xx,e,chart_left _ ht],?_⟩
    rw [ff,e,eq.1 _ ht];unfold dyad left;push_cast;field_simp
  · refine Or.inr ⟨rv,t,ht,by rw [xx,e,chart_right _ ht],?_⟩
    rw [ff,e,right_rule eq ht];unfold dyad right;push_cast;field_simp;ring

/-- The continuous solution of the two equations is unique on the unit
interval. Each branch halves the difference of two putative solutions. -/
theorem unique_continuous_solution {f g : ℝ→ℝ} (fc : ContinuousOn f U) (gc : ContinuousOn g U)
    (fe : equations f) (ge : equations g) : Set.EqOn f g U := by
  let dev (t : ℝ) := |f t-g t|
  have ct : ContinuousOn dev U := (fc.sub gc).abs
  obtain ⟨w,hw,mx⟩ := isCompact_Icc.exists_isMaxOn (show U.Nonempty from ⟨0,by norm_num [U]⟩) ct
  have bound : dev w ≤ 0 := by
    have halve : ∃ t∈U, dev w=dev t/2 := by
      rcases branches hw with ⟨t,ht,e⟩|⟨t,ht,e⟩
      · refine ⟨t,ht,?_⟩
        rw [e];unfold dev;rw [fe.1 _ ht,ge.1 _ ht,←sub_div,abs_div];norm_num
      · refine ⟨t,ht,?_⟩
        rw [e];unfold dev;rw [right_rule fe ht,right_rule ge ht,←sub_div,
          show (1+f t)-(1+g t)=f t-g t by ring,abs_div];norm_num
    obtain ⟨t,ht,h⟩ := halve
    have a : dev t ≤ dev w := mx ht;linarith
  intro x hx
  have v : |f x-g x| ≤ 0 := (mx hx).trans bound
  exact sub_eq_zero.mp (abs_nonpos_iff.mp v)


/-- The fixed-point bracket is inhabited for every continuous solution:
the deviation has opposite signs at 5/12 and 3/7. -/
theorem exists_in_target {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) :
    ∃ x∈Icc (5/12:ℝ) (3/7), f x=x := by
  have z := eq.1 0 (by norm_num [U])
  simp only [L,zero_div] at z
  have z0 : f 0=0 := by linarith
  have z1 : f 1=1 := by simpa [z0] using eq.2 0 (by norm_num [U])
  have leftVal {a b : ℝ} (ha : a∈U) (v : f a=b) : f (L a)=b/2 := by rw [eq.1 a ha,v]
  have rightVal {a b : ℝ} (ha : a∈U) (v : f a=b) : f (R a)=(1+b)/2 := by rw [right_rule eq ha,v]
  have v1_2 : f (1/2)=(1/2) := by
    have v := leftVal (by norm_num [U] : (1:ℝ)∈U) z1
    norm_num [L,R] at v ⊢;exact v
  have v1_3 : f (1/3)=(1/4) := by
    have v := leftVal (by norm_num [U] : ((1/2):ℝ)∈U) v1_2
    norm_num [L,R] at v ⊢;exact v
  have v3_5 : f (3/5)=(5/8) := by
    have v := rightVal (by norm_num [U] : ((1/3):ℝ)∈U) v1_3
    norm_num [L,R] at v ⊢;exact v
  have v5_7 : f (5/7)=(13/16) := by
    have v := rightVal (by norm_num [U] : ((3/5):ℝ)∈U) v3_5
    norm_num [L,R] at v ⊢;exact v
  have v5_12 : f (5/12)=(13/32) := by
    have v := leftVal (by norm_num [U] : ((5/7):ℝ)∈U) v5_7
    norm_num [L,R] at v ⊢;exact v
  have v2_3 : f (2/3)=(3/4) := by
    have v := rightVal (by norm_num [U] : ((1/2):ℝ)∈U) v1_2
    norm_num [L,R] at v ⊢;exact v
  have v3_4 : f (3/4)=(7/8) := by
    have v := rightVal (by norm_num [U] : ((2/3):ℝ)∈U) v2_3
    norm_num [L,R] at v ⊢;exact v
  have v3_7 : f (3/7)=(7/16) := by
    have v := leftVal (by norm_num [U] : ((3/4):ℝ)∈U) v3_4
    norm_num [L,R] at v ⊢;exact v
  let g (t : ℝ) := f t-t
  have cg : ContinuousOn g (Icc (5/12:ℝ) (3/7)) :=
    (hc.mono (fun t ht => ⟨by linarith [ht.1],by linarith [ht.2]⟩)).sub continuousOn_id
  have sg : (0:ℝ)∈Icc (g (5/12)) (g (3/7)) := by norm_num [g,v5_12,v3_7]
  obtain ⟨x,wx,fx⟩ := intermediate_value_Icc (by norm_num : (5/12:ℝ) ≤ 3/7) cg sg
  exact ⟨x,wx,sub_eq_zero.mp fx⟩

private def survives (s : Cell) : Bool := decide (s.a*s.d ≤ (s.i+1)*s.b ∧ s.i*s.e ≤ s.c*s.d ∧
    s.a*7 ≤ 3*s.b ∧ 5*s.e ≤ 12*s.c ∧ s.i*7 ≤ 3*s.d ∧ 5*s.d ≤ 12*(s.i+1))

private def frontier : ℕ→List Cell
  | 0 => [start]
  | n+1 => (frontier n).flatMap (fun s => [left s,right s].filter survives)

private theorem contains {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {x : ℝ}
    (fix : f x=x) {s : Cell} (h : tracked f x s) :
    (s.a:ℝ) ≤ x*s.b ∧ x*s.e ≤ s.c ∧ (s.i:ℝ) ≤ x*s.d ∧ x*s.d ≤ s.i+1 := by
  obtain ⟨v,u,hu,xx,ff⟩ := h
  obtain ⟨al,cr⟩ := proj_bounds v hu
  rw [←xx] at al cr
  have den : (0:ℝ)<s.d := by exact_mod_cast v.2.2.1
  have ftt := in_range hc eq hu
  rw [fix] at ff
  have prod : x*s.d=s.i+f u := (eq_div_iff den.ne').mp ff
  exact ⟨al,cr,by linarith [ftt.1],by linarith [ftt.2]⟩

private theorem survives_of {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {x : ℝ}
    (win : x∈Icc (5/12 : ℝ) (3/7)) (fix : f x=x) {s : Cell} (h : tracked f x s) : survives s=true := by
  obtain ⟨al,cr,il,ir⟩ := contains hc eq fix h
  have cross (a i : ℝ) (b d : ℕ) (lo : a ≤ x*b) (hi : x*d ≤ i) : a*d ≤ i*b := by
    nlinarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg d : (0:ℝ) ≤ d),
      mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg b : (0:ℝ) ≤ b)]
  have low : 5 ≤ x*12 := by linarith [win.1]
  have high : x*7 ≤ 3 := by linarith [win.2]
  unfold survives
  apply decide_eq_true
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast cross _ _ _ _ al ir
  · exact_mod_cast cross _ _ _ _ il cr
  · exact_mod_cast cross _ _ _ 7 al high
  · rw [Nat.mul_comm 12]
    exact_mod_cast cross _ _ 12 _ low cr
  · exact_mod_cast cross _ _ _ 7 il high
  · rw [Nat.mul_comm 12]
    exact_mod_cast cross _ _ 12 _ low ir

/-- At every depth a fixed point is simultaneously in a surviving
Stern–Brocot interval and that interval's dyadic image. -/
theorem survivor_at_depth {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {x : ℝ}
    (win : x∈Icc (5/12 : ℝ) (3/7)) (fix : f x=x) (n : ℕ) :
    ∃ s∈frontier n, tracked f x s := by
  induction n with
  | zero =>
    refine ⟨start,by simp [frontier],by norm_num [valid,start], x,⟨by linarith [win.1],by linarith [win.2]⟩,?_,?_⟩
    · simp [proj,start]
    · simp [dyad,start]
  | succ n ih =>
    obtain ⟨s,hs,tr⟩ := ih
    rcases child_track eq tr with l|r
    · refine ⟨left s,List.mem_flatMap.mpr ⟨s,hs,List.mem_filter.mpr ⟨by simp,survives_of hc eq win fix l⟩⟩,l⟩
    · refine ⟨right s,List.mem_flatMap.mpr ⟨s,hs,List.mem_filter.mpr ⟨by simp,survives_of hc eq win fix r⟩⟩,r⟩

private theorem depth_den {n : ℕ} {s : Cell} (hs : s∈frontier n) : s.d=2^n := by
  induction n generalizing s with
  | zero =>
    simp only [frontier,List.mem_singleton] at hs;subst s;rfl
  | succ n ih =>
    obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hs
    have mem := (List.mem_filter.mp h).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> simp [left,right,ih ht,pow_succ,Nat.mul_comm]

private def closeAt (B n : ℕ) : Prop := ∀ s∈frontier n, ∀ t∈frontier n,
    B*(t.i+1)  ≤  B*s.i+2^n

/-- The common dyadic denominator makes the upper bound on distances
between any two fixed points a finite integer test. -/
theorem spread_bound {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {x y : ℝ}
    (wx : x∈Icc (5/12 : ℝ) (3/7)) (fx : f x=x)
    (wy : y∈Icc (5/12 : ℝ) (3/7)) (fy : f y=y) {B n : ℕ} (cr : closeAt B n) : (B:ℝ)*(y-x) ≤ 1 := by
  obtain ⟨s,hs,tr⟩ := survivor_at_depth hc eq wx fx n
  obtain ⟨t,ht,ur⟩ := survivor_at_depth hc eq wy fy n
  have xl := (contains hc eq fx tr).2.2.1
  have yr := (contains hc eq fy ur).2.2.2
  rw [depth_den hs] at xl;rw [depth_den ht] at yr
  push_cast at xl yr
  have bound : (B:ℝ)*(t.i+1) ≤ B*s.i+(2:ℝ)^n := by exact_mod_cast cr s hs t ht
  have pos : (0:ℝ)<2^n := by positivity
  apply (le_of_mul_le_mul_right _ pos)
  nlinarith only [mul_le_mul_of_nonneg_left xl (Nat.cast_nonneg B),
    mul_le_mul_of_nonneg_left yr (Nat.cast_nonneg B),bound]

private def calibrated (f : ℝ→ℝ) (s : Cell) : Prop :=
  valid s ∧ ∀ t∈U, f (proj s t)=dyad s (f t)

private theorem RU {t : ℝ} (ht : t∈U) : R t∈U := by
  have p : 0<2-t := by linarith [ht.2]
  exact ⟨div_nonneg (by norm_num) p.le,(div_le_iff₀ p).mpr (by linarith [ht.2])⟩

private theorem calibrated_children {f : ℝ→ℝ} (eq : equations f) {s : Cell} (cal : calibrated f s) :
    calibrated f (left s) ∧ calibrated f (right s) := by
  obtain ⟨v,h⟩ := cal
  refine ⟨⟨(child_valid v).1,?_⟩,⟨(child_valid v).2,?_⟩⟩
  · intro t ht
    rw [←chart_left s ht,h _ (LU ht),eq.1 t ht]
    unfold dyad left;push_cast;field_simp
  · intro t ht
    rw [←chart_right s ht,h _ (RU ht),right_rule eq ht]
    unfold dyad right;push_cast;field_simp;ring

private theorem frontier_calibrated {f : ℝ→ℝ} (eq : equations f) {n : ℕ} {s : Cell}
    (hs : s∈frontier n) : calibrated f s := by
  induction n generalizing s with
  | zero =>
    simp only [frontier,List.mem_singleton] at hs
    subst s
    exact ⟨by norm_num [valid,start],fun t _ => by simp [proj,dyad,start]⟩
  | succ n ih =>
    obtain ⟨t,ht,child⟩ := List.mem_flatMap.mp hs
    have children := calibrated_children eq (ih ht)
    have mem := (List.mem_filter.mp child).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact children.1
    · exact children.2

private theorem frontier_survives {n : ℕ} {s : Cell} (hs : s∈frontier n) : survives s=true := by
  cases n with
  | zero =>
    simp only [frontier,List.mem_singleton] at hs
    subst s;decide
  | succ n =>
    obtain ⟨_,_,child⟩ := List.mem_flatMap.mp hs
    exact (List.mem_filter.mp child).2

private theorem euclidean_intersection {s : Cell} (v : valid s) (pass : survives s=true) :
    ∃ x∈Icc (5/12:ℝ) (3/7), x∈Icc ((s.a:ℝ)/s.b) ((s.c:ℝ)/s.e) ∧
      x∈Icc ((s.i:ℝ)/s.d) ((s.i+1:ℝ)/s.d) := by
  obtain ⟨b,e,d,orient⟩ := v
  have h := of_decide_eq_true pass
  change s.a*s.d ≤ (s.i+1)*s.b ∧ s.i*s.e ≤ s.c*s.d ∧ s.a*7 ≤ 3*s.b ∧ 5*s.e ≤ 12*s.c ∧
    s.i*7 ≤ 3*s.d ∧ 5*s.d ≤ 12*(s.i+1) at h
  obtain ⟨ai,ic,aw,wc,iw,wi⟩ := h
  have frac {a b c d : ℕ} (bpos : 0<b) (dpos : 0<d) (h : a*d ≤ c*b) : (a:ℝ)/b ≤ (c:ℝ)/d := by
    apply (div_le_div_iff₀ (by exact_mod_cast bpos) (by exact_mod_cast dpos)).mpr
    exact_mod_cast h
  let A : ℝ := s.a/s.b
  let I : ℝ := s.i/s.d
  let z := max (max A I) (5/12)
  have az : A ≤ z := (le_max_left _ _).trans (le_max_left _ _)
  have iz : I ≤ z := (le_max_right _ _).trans (le_max_left _ _)
  have clean (b d : ℕ) : ((b+1:ℕ):ℝ)/(d:ℝ)=((b:ℝ)+1)/d := by push_cast;rfl
  refine ⟨z,⟨le_max_right _ _,max_le (max_le (frac b (by decide : 0<7) aw)
    (frac d (by decide : 0<7) iw)) (by norm_num)⟩,⟨az,max_le (max_le (frac b e orient)
    (frac d e ic)) (frac (by decide : 0<12) e (by simpa [Nat.mul_comm] using wc))⟩,iz,?_⟩
  rw [←clean]
  apply max_le (max_le (frac b d ai) (frac d d (Nat.mul_le_mul_right _ (Nat.le_succ _))))
  apply frac (by decide : 0<12) d
  simpa [Nat.mul_comm] using wi

/-- Each surviving integer cell contains a genuine point of the target interval
whose deviation from the diagonal is no larger than one dyadic cell. -/
theorem approximate_point {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {n : ℕ} {s : Cell}
    (hs : s∈frontier n) :
    ∃ x∈Icc (5/12:ℝ) (3/7), x∈Icc ((s.i:ℝ)/s.d) (((s.i:ℝ)+1)/s.d) ∧ |f x-x| ≤ 1/(s.d:ℝ) := by
  obtain ⟨v,cal⟩ := frontier_calibrated eq hs
  obtain ⟨x,wx,sp,dy⟩ := euclidean_intersection v (frontier_survives hs)
  have cp : ContinuousOn (proj s) U := by
    unfold proj
    apply ContinuousOn.div
    · fun_prop
    · fun_prop
    · intro t ht;exact (posDen v ht).ne'
  have endpoints : x∈Icc (proj s 0) (proj s 1) := by simpa [proj] using sp
  obtain ⟨t,ht,xt⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) cp endpoints
  have fj := cal t ht
  rw [xt] at fj
  have ft := in_range hc eq ht
  have dd : 0<(s.d:ℝ) := by exact_mod_cast v.2.2.1
  have f0 : (s.i:ℝ)/s.d ≤ f x := by rw [fj];exact div_le_div_of_nonneg_right (by linarith [ft.1]) dd.le
  have f1 : f x ≤ ((s.i:ℝ)+1)/s.d := by rw [fj];exact div_le_div_of_nonneg_right (by linarith [ft.2]) dd.le
  refine ⟨x,wx,dy,abs_le.mpr ⟨?_,?_⟩⟩
  · have := dy.2
    rw [add_div] at this;linarith
  · have := dy.1
    rw [add_div] at f1;linarith

private theorem near_unique {f : ℝ→ℝ} (hc : ContinuousOn f U) {z : ℝ}
    (unique : ∀ x∈Icc (5/12:ℝ) (3/7), f x=x → x=z) {eps : ℝ} (ep : 0 < eps) :
    ∃ δ > 0, ∀ x∈Icc (5/12:ℝ) (3/7), |f x-x| ≤ δ → |x-z| < eps := by
  let W := Icc (5/12:ℝ) (3/7)
  let A := W ∩ {x : ℝ | eps ≤ |x-z|}
  have compact : IsCompact A := isCompact_Icc.inter_right
    (isClosed_le continuous_const (continuous_id.sub continuous_const).abs)
  by_cases empty : A.Nonempty
  · have sub : A ⊆ U := by
      intro x hx
      exact ⟨by linarith [hx.1.1],by linarith [hx.1.2]⟩
    have cg : ContinuousOn (fun x => |f x-x|) A := ((hc.mono sub).sub continuousOn_id).abs
    obtain ⟨m,hm,minimal⟩ := compact.exists_isMinOn empty cg
    have pos : 0 < |f m-m| := by
      apply abs_pos.mpr
      intro eq
      have mz := unique m hm.1 (sub_eq_zero.mp eq)
      have gap : eps ≤ |m-z| := hm.2
      rw [mz,sub_self,abs_zero] at gap;linarith
    refine ⟨|f m-m|/2,by linarith,?_⟩
    intro x wx near
    by_contra! away
    have low : |f m-m| ≤ |f x-x| := minimal (show x∈A from ⟨wx,away⟩)
    linarith
  · exact ⟨1,by norm_num,fun x wx _ => lt_of_not_ge (fun far => empty ⟨x,wx,far⟩)⟩

/-- If the solution has a unique fixed point in the interval, the purely
integer spread test succeeds at every requested precision. This gives the
converse to the arithmetic reduction, without assuming a rate of contraction. -/
theorem necessary_spread {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f)
    (unique : ∀ x∈Icc (5/12:ℝ) (3/7), f x=x →
      ∀ y∈Icc (5/12:ℝ) (3/7), f y=y → x=y) (B : ℕ) : ∃ n : ℕ, closeAt B n := by
  obtain ⟨z,wz,fz⟩ := exists_in_target hc eq
  let eps : ℝ := 1/(4*((B:ℝ)+1))
  have ep : 0 < eps := by dsimp [eps];positivity
  obtain ⟨δ,dp,separate⟩ := near_unique hc (fun x wx fx => unique x wx fx z wz fz) ep
  have mp : 0 < min δ eps := lt_min dp ep
  obtain ⟨n,big⟩ := exists_nat_gt (1/(min δ eps))
  have lift : (n:ℝ) < (2:ℝ)^n := by exact_mod_cast n.lt_two_pow_self
  let D : ℝ := 2^n
  have powpos : 0 < D := by dsimp [D];positivity
  have short : 1/D < min δ eps := by
    apply (div_lt_iff₀ powpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ mp).mp (big.trans lift)
  have dshort := short.trans_le (min_le_left _ _)
  have eshort := short.trans_le (min_le_right _ _)
  have radius : (B:ℝ)*(4*eps) ≤ 1 := by
    change (B:ℝ)*(4*(1/(4*((B:ℝ)+1)))) ≤ 1
    have positive : (0:ℝ) < 4*(B+1) := by positivity
    field_simp  <;>  linarith
  refine ⟨n,?_⟩
  intro s hs t ht
  obtain ⟨x,wx,dx,rx⟩ := approximate_point hc eq hs
  obtain ⟨y,wy,dy,ry⟩ := approximate_point hc eq ht
  rw [depth_den hs] at dx rx
  rw [depth_den ht] at dy ry
  push_cast at dx rx dy ry
  change x∈Icc ((s.i:ℝ)/D) ((s.i+1)/D) at dx
  change y∈Icc ((t.i:ℝ)/D) ((t.i+1)/D) at dy
  have ax := (abs_lt.mp (separate x wx (rx.trans dshort.le))).1
  have ay := (abs_lt.mp (separate y wy (ry.trans dshort.le))).2
  have xU := dx.2
  have yL := dy.1
  rw [add_div] at xU
  have spread : ((t.i:ℝ)+1)/D - s.i/D  ≤ 4*eps := by rw [add_div];linarith
  have z1 := (mul_le_mul_of_nonneg_left spread (Nat.cast_nonneg B)).trans radius
  have z2 := mul_le_mul_of_nonneg_right z1 powpos.le
  have zz : (B:ℝ)*(t.i+1) ≤ B*s.i+D := by
    rw [mul_assoc,sub_mul,div_mul_cancel₀ _ powpos.ne',div_mul_cancel₀ _ powpos.ne',one_mul] at z2
    linarith
  dsimp [D] at zz
  exact_mod_cast zz
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
private theorem live512 : (frontier 512).length=1 := by decide +kernel

/-- Every tolerance up to 2^512 already passes the arithmetic test at depth 512. -/
theorem all_precisions_through_512 {B : ℕ} (hb : B ≤ 2^512) : closeAt B 512 := by
  obtain ⟨v,sv⟩ := List.length_eq_one_iff.mp live512
  intro s hs t ht
  rw [sv,List.mem_singleton] at hs ht
  subst s;subst t
  simpa only [Nat.mul_add,Nat.mul_one,Nat.add_le_add_iff_left] using hb

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- The numerators of the surviving dyadic intervals confine every fixed point
to a single decimal interval of width 10^(-100). -/
private theorem decimal_test : ∀ s∈frontier 384,
    4203723394232230756409930066462218739491898666006118712916546646865533708859790803557439056039283364*2^384 ≤ 10^100*s.i ∧ 10^100*(s.i+1) ≤ (4203723394232230756409930066462218739491898666006118712916546646865533708859790803557439056039283364+1)*2^384 := by decide +kernel

theorem certified_decimal_interval {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) {x : ℝ}
    (win : x∈Icc (5/12 : ℝ) (3/7)) (fix : f x=x) :
    x∈Icc (4203723394232230756409930066462218739491898666006118712916546646865533708859790803557439056039283364/(10:ℝ)^100) ((4203723394232230756409930066462218739491898666006118712916546646865533708859790803557439056039283364+1)/(10:ℝ)^100) := by
  obtain ⟨s,hs,tr⟩ := survivor_at_depth hc eq win fix 384
  obtain ⟨a,b,c,d⟩ := contains hc eq fix tr
  rw [depth_den hs] at c d
  push_cast at c d
  obtain ⟨lo,hi⟩ := decimal_test s hs
  have low : 4203723394232230756409930066462218739491898666006118712916546646865533708859790803557439056039283364*(2:ℝ)^384 ≤ (10:ℝ)^100*s.i := by exact_mod_cast lo
  have high : (10:ℝ)^100*(s.i+1) ≤ (4203723394232230756409930066462218739491898666006118712916546646865533708859790803557439056039283364+1)*(2:ℝ)^384 := by exact_mod_cast hi
  have p : (0:ℝ)<10^100 := by positivity
  have q : (0:ℝ)<2^384 := by positivity
  constructor
  · apply (div_le_iff₀ p).mpr
    apply (le_of_mul_le_mul_right _ q)
    nlinarith only [mul_le_mul_of_nonneg_left c p.le,low]
  · apply (le_div_iff₀ p).mpr
    apply (le_of_mul_le_mul_right _ q)
    nlinarith only [mul_le_mul_of_nonneg_left d p.le,high]

/-- The real analysis bridge converts finite arithmetic spread into a bound
on any two fixed points. It holds without irrationality. -/
def H1 : Prop := ∀ f : ℝ→ℝ, ContinuousOn f U → equations f → ∀ x y : ℝ,
    x∈Icc (5/12:ℝ) (3/7) → f x=x → y∈Icc (5/12:ℝ) (3/7) → f y=y →
    ∀ B n : ℕ, closeAt B n → (B:ℝ)*(y-x) ≤ 1
/-- Pure integer statement. For every desired separation, some finite
pruned Stern–Brocot level has dyadic spread at most its reciprocal. -/
def H2 : Prop := ∀ B : ℕ, ∃ n : ℕ, closeAt B n

theorem arithmetic_bridge : H1 := fun _ hc eq _ _ wx fx wy fy _ _ => spread_bound hc eq wx fx wy fy

private theorem eq_of_test (bridge : H1) (search : H2) {f : ℝ→ℝ} (hc : ContinuousOn f U)
    (eq : equations f) {x y : ℝ} (wx : x∈Icc (5/12:ℝ) (3/7)) (fx : f x=x)
    (wy : y∈Icc (5/12:ℝ) (3/7)) (fy : f y=y) : x=y := by
  have noSep (u v : ℝ) (wu : u∈Icc (5/12:ℝ) (3/7)) (fu : f u=u)
      (wv : v∈Icc (5/12:ℝ) (3/7)) (fv : f v=v) : ¬u<v := by
    intro gap
    have pos : 0<v-u := sub_pos.mpr gap
    obtain ⟨B,big⟩ := exists_nat_gt (1/(v-u))
    obtain ⟨n,pass⟩ := search B
    exact (not_lt_of_ge (bridge f hc eq u v wu fu wv fv B n pass)) ((div_lt_iff₀ pos).mp big)
  exact le_antisymm (le_of_not_gt (noSep y x wy fy wx fx)) (le_of_not_gt (noSep x y wx fx wy fy))

/-- For each continuous solution, uniqueness on the given interval is
equivalent to the all-precisions integer test. -/
theorem uniqueness_iff_integer_test {f : ℝ→ℝ} (hc : ContinuousOn f U) (eq : equations f) :
    (∀ x∈Icc (5/12:ℝ) (3/7), f x=x → ∀ y∈Icc (5/12:ℝ) (3/7), f y=y → x=y) ↔ H2 :=
  ⟨fun uniq => necessary_spread hc eq uniq, fun pass _ wx fx _ wy fy => eq_of_test arithmetic_bridge pass hc eq wx fx wy fy⟩

theorem main : H1 → H2 → OMA.R_oeis_a058914_R1_H2_R1.H2 := by
  intro bridge search f hc leftRule symmRule x wx _ fx y wy _ fy
  have eq : equations f := ⟨fun t ht => by simpa only [L,add_comm] using leftRule t ht,symmRule⟩
  exact eq_of_test bridge search hc eq wx fx wy fy

end OMA.R_oeis_a058914_R1_H2_R1_H2_R1
