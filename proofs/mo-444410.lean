import OMAStatements.S_mo_444410

namespace MirrorGap

abbrev Point := ℝ × ℝ

def area (p q : Point) : ℝ := p.1 * q.2 - p.2 * q.1

lemma integer_gap (a b c d : ℤ) (hb : Odd b) (hc : Odd c) :
    (1 : ℝ) / 32 ≤ |((a : ℝ) / 4) * (d / 4) - ((b : ℝ) / 4) * (c / 8)| := by
  have hp : Odd (b*c) := hb.mul hc
  have hn : 2*a*d - b*c ≠ 0 := by
    obtain ⟨j,hj⟩ := hp
    have hmul : 2*a*d = 2*(a*d) := by ring
    omega
  have hz : (1 : ℤ) ≤ |2*a*d-b*c| := by
    have := abs_pos.mpr hn
    omega
  have hr : (1 : ℝ) ≤ |2*(a : ℝ)*d - b*c| := by exact_mod_cast hz
  rw [show (a : ℝ)/4*(d/4) - (b:ℝ)/4*(c/8) = (2*a*d-b*c)/32 by ring, abs_div]
  norm_num
  linarith

lemma stable_gap {A B C D u v w H τ : ℝ} (gap : 1/32 ≤ |A*D-B*C|)
    (hH : 1 ≤ H) (ht : 0 ≤ τ) (hsmall : H*τ ≤ 1/256)
    (hA : |A| ≤ H) (hB : |B| ≤ H) (hD : |D| ≤ H)
    (hu : |u| ≤ τ) (hv : |v| ≤ τ) (hw : |w| ≤ τ) :
    (A+u)*(D+w)-B*(C+v) ≠ 0 := by
  intro hz
  have ht1 : τ ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH) ht]
  have h1 : |A*w| ≤ H*τ := by rw [abs_mul]; exact mul_le_mul hA hw (abs_nonneg _) (by linarith)
  have h2 : |u*D| ≤ τ*H := by rw [abs_mul]; exact mul_le_mul hu hD (abs_nonneg _) ht
  have h3 : |B*v| ≤ H*τ := by rw [abs_mul]; exact mul_le_mul hB hv (abs_nonneg _) (by linarith)
  have h4 : |u*w| ≤ H*τ := by rw [abs_mul]; exact mul_le_mul (hu.trans (ht1.trans hH)) hw (abs_nonneg _) (by linarith)
  have base : A*D-B*C = B*v - A*w - u*D - u*w := by linarith [hz]
  have tri (x y : ℝ) : |x-y| ≤ |x|+|y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  have ht₁ := tri (B*v) (A*w)
  have ht₂ := tri (B*v-A*w) (u*D)
  have ht₃ := tri (B*v-A*w-u*D) (u*w)
  rw [base] at gap
  nlinarith

lemma chart_gap (i j h l sx sy tx ty : ℤ) (hsx : sx = 1 ∨ sx = -1) :
    (1 : ℝ)/32 ≤
      |((tx:ℝ)/2 + i - 1/4) * ((sy:ℝ)*3/4 + l - 1/4) -
       ((ty:ℝ)/2 + j - 1/4) * ((sx:ℝ)*7/8 + h - 1/4)| := by
  have hb : Odd (2*ty+4*j-1) := ⟨ty+2*j-1,by ring⟩
  have hc : Odd (7*sx+8*h-2) := by
    rcases hsx with rfl | rfl
    · exact ⟨4*h+2,by ring⟩
    · exact ⟨4*h-5,by ring⟩
  convert integer_gap (2*tx+4*i-1) (2*ty+4*j-1) (7*sx+8*h-2) (3*sy+4*l-1) hb hc using 1 <;>
    push_cast <;> congr 1 <;> ring

end MirrorGap

namespace MirrorUnfold
open OMA.S_mo_444410

structure Chart where
  sx : ℤ
  sy : ℤ
  dx : ℤ
  dy : ℤ
  ex : ℤ

def Chart.eval (c : Chart) (ε : ℝ) (p : Point) : Point :=
  (c.sx*p.1+c.dx+c.ex*ε, c.sy*p.2+c.dy)

def Good (c : Chart) (k : ℕ) : Prop :=
  (c.sx = 1 ∨ c.sx = -1) ∧ (c.sy = 1 ∨ c.sy = -1) ∧
  |c.dx| ≤ 2*(k:ℤ) ∧ |c.dy| ≤ 2*(k:ℤ) ∧ |c.ex| ≤ 2*(k:ℤ)

def start : Chart := ⟨1,1,0,0,0⟩

def Chart.vert (c : Chart) (a b : ℤ) : Chart :=
  ⟨-c.sx, c.sy, c.dx+c.sx*a, c.dy, c.ex+c.sx*b⟩

def Chart.horiz (c : Chart) (a : ℤ) : Chart :=
  ⟨c.sx, -c.sy, c.dx, c.dy+c.sy*a, c.ex⟩

lemma good_vert {c : Chart} {k : ℕ} (h : Good c k) {a b : ℤ} (ha : |a| ≤ 2) (hb : |b| ≤ 2) :
    Good (c.vert a b) (k+1) := by
  obtain ⟨hs,ht,hx,hy,he⟩ := h
  refine ⟨?_,ht,?_,?_,?_⟩
  · change -c.sx = 1 ∨ -c.sx = -1
    omega
  · change |c.dx+c.sx*a| ≤ _
    rcases hs with hs | hs <;> simp [hs,abs_le] at * <;> omega
  · change |c.dy| ≤ _
    push_cast
    omega
  · change |c.ex+c.sx*b| ≤ _
    rcases hs with hs | hs <;> simp [hs,abs_le] at * <;> omega

lemma good_horiz {c : Chart} {k : ℕ} (h : Good c k) {a : ℤ} (ha : |a| ≤ 2) :
    Good (c.horiz a) (k+1) := by
  obtain ⟨hs,ht,hx,hy,he⟩ := h
  refine ⟨hs,?_,?_,?_,?_⟩
  · change -c.sy = 1 ∨ -c.sy = -1
    omega
  · change |c.dx| ≤ _
    push_cast
    omega
  · change |c.dy+c.sy*a| ≤ _
    rcases ht with ht | ht <;> simp [ht,abs_le] at * <;> omega
  · change |c.ex| ≤ _
    push_cast
    omega

lemma vert_joint (c : Chart) {ε : ℝ} {p : Point} {a b : ℤ} (h : 2*p.1 = a + b*ε) :
    (c.vert a b).eval ε p = c.eval ε p := by
  apply Prod.ext
  · dsimp [Chart.vert, Chart.eval]
    push_cast
    linear_combination -(c.sx:ℝ)*h
  · rfl

lemma horiz_joint (c : Chart) {ε : ℝ} {p : Point} {a : ℤ} (h : 2*p.2 = a) :
    (c.horiz a).eval ε p = c.eval ε p := by
  apply Prod.ext
  · rfl
  · dsimp [Chart.horiz, Chart.eval]
    push_cast
    linear_combination -(c.sy:ℝ)*h

lemma vert_ray (c : Chart) {ε t : ℝ} (a b : ℤ) (p q r : Point)
    (hx : r.1-q.1 = -t*(q.1-p.1)) (hy : r.2-q.2 = t*(q.2-p.2)) :
    (c.vert a b).eval ε r - (c.vert a b).eval ε q = t • (c.eval ε q - c.eval ε p) := by
  apply Prod.ext <;> dsimp [Chart.vert,Chart.eval] <;> push_cast
  · linear_combination -(c.sx:ℝ)*hx
  · linear_combination (c.sy:ℝ)*hy

lemma horiz_ray (c : Chart) {ε t : ℝ} (a : ℤ) (p q r : Point)
    (hx : r.1-q.1 = t*(q.1-p.1)) (hy : r.2-q.2 = -t*(q.2-p.2)) :
    (c.horiz a).eval ε r - (c.horiz a).eval ε q = t • (c.eval ε q - c.eval ε p) := by
  apply Prod.ext <;> dsimp [Chart.horiz,Chart.eval] <;> push_cast
  · linear_combination (c.sx:ℝ)*hx
  · linear_combination -(c.sy:ℝ)*hy

def Walls (P : Polygon) (ε : ℝ) : Prop :=
  ∀ i q, q ∈ P.openEdge i →
    (P.vertical i → ∃ a b : ℤ, |a| ≤ 2 ∧ |b| ≤ 2 ∧ 2*q.1 = a + b*ε) ∧
    (¬ P.vertical i → ∃ a : ℤ, |a| ≤ 2 ∧ 2*q.2 = a)

lemma advance_line {u v p q r : Point} {a b t : ℝ} (hp : p = u + a • v)
    (hq : q = u + b • v) (hr : r-q = t • (q-p)) :
    r = u + (b+t*(b-a)) • v := by
  rw [hp,hq] at hr
  apply Prod.ext
  · have h := congrArg Prod.fst hr
    dsimp at h ⊢
    linarith only [h,show t*(u.1+b*v.1-(u.1+a*v.1)) = t*(b-a)*v.1 by ring,
      show (b+t*(b-a))*v.1 = b*v.1+t*(b-a)*v.1 by ring]
  · have h := congrArg Prod.snd hr
    dsimp at h ⊢
    linarith only [h,show t*(u.2+b*v.2-(u.2+a*v.2)) = t*(b-a)*v.2 by ring,
      show (b+t*(b-a))*v.2 = b*v.2+t*(b-a)*v.2 by ring]

lemma segment_line {P : Polygon} {ε : ℝ} (walls : Walls P ε) {p : ℕ → Point} {k : ℕ}
    (refl : ∀ a < k, ∃ i t, p (a+1) ∈ P.openEdge i ∧ 0 < (t:ℝ) ∧
       p (a+2) - p (a+1) = t • P.reflect i (p (a+1) - p a)) :
    ∀ j ≤ k, ∃ c : Chart, Good c j ∧ ∃ a b : ℝ,
      c.eval ε (p j) = p 0 + a • (p 1-p 0) ∧
      c.eval ε (p (j+1)) = p 0 + b • (p 1-p 0) := by
  intro j
  induction j with
  | zero =>
    intro _
    exact ⟨start,by norm_num [Good,start],0,1,by simp [Chart.eval,start],by simp [Chart.eval,start]⟩
  | succ j ih =>
    intro hj
    obtain ⟨c,hc,a,b,ha,hb⟩ := ih (by omega)
    obtain ⟨i,t,hm,ht,hr⟩ := refl j (by omega)
    obtain ⟨hv,hh⟩ := walls i _ hm
    have h₁ := congrArg Prod.fst hr
    have h₂ := congrArg Prod.snd hr
    by_cases hi : P.vertical i
    · obtain ⟨m,n,hm',hn',hp⟩ := hv hi
      simp [Polygon.reflect,hi] at h₁ h₂
      have hq := vert_joint c hp
      have hr' := vert_ray (ε := ε) c m n (p j) (p (j+1)) (p (j+2)) (by linarith [h₁]) h₂
      rw [hq] at hr'
      exact ⟨c.vert m n,good_vert hc hm' hn',b,b+t*(b-a),hq.trans hb,advance_line ha hb hr'⟩
    · obtain ⟨m,hm',hp⟩ := hh hi
      simp [Polygon.reflect,hi] at h₁ h₂
      have hq := horiz_joint (ε := ε) c hp
      have hr' := horiz_ray (ε := ε) c m (p j) (p (j+1)) (p (j+2)) h₁ (by linarith [h₂])
      rw [hq] at hr'
      exact ⟨c.horiz m,good_horiz hc hm',b,b+t*(b-a),hq.trans hb,advance_line ha hb hr'⟩

end MirrorUnfold

namespace MirrorRooms
open Set OMA.S_mo_444410

noncomputable def h : ℝ := 1/2
noncomputable def lo (e : ℝ) := h-e
def hi (e : ℝ) := 1-e

def region (e : ℝ) : Set Point :=
  (Icc 0 h ×ˢ Icc 0 h) ∪ (Icc (lo e) (hi e) ×ˢ Icc h 1)

def lower : Set Point := Ioo 0 h ×ˢ Ioo 0 h
def upper (e : ℝ) : Set Point := Ioo (lo e) (hi e) ×ˢ Ioo h 1
def neck (e : ℝ) : Set Point := Ioo (lo e) h ×ˢ Ioo 0 1
def core (e : ℝ) := (lower ∪ neck e) ∪ upper e

lemma interior_region {e : ℝ} (he : 0 < e) (he' : e < h) : interior (region e) = core e := by
  have extSet : (region e)ᶜ =
      ((Iio 0 ×ˢ (univ : Set ℝ)) ∪ (Ioi (hi e) ×ˢ univ) ∪ (univ ×ˢ Iio 0) ∪
      (univ ×ˢ Ioi 1) ∪ (Iio (lo e) ×ˢ Ioi h) ∪ (Ioi h ×ˢ Iio h)) := by
    ext ⟨x,y⟩
    simp only [region,mem_compl_iff,mem_union,mem_prod,mem_Icc,mem_Iio,mem_Ioi,mem_univ,and_true,true_and]
    unfold lo hi h at *
    grind
  rw [interior_eq_compl_closure_compl, extSet]
  simp only [closure_union,closure_prod_eq,closure_Iio,closure_Ioi,closure_univ]
  ext ⟨x,y⟩
  simp only [core,lower,upper,neck,mem_compl_iff,mem_union,mem_prod,mem_Iic,mem_Ici,mem_Ioo,
    mem_univ,and_true,true_and]
  unfold lo hi h at *
  grind

lemma closed_region (e : ℝ) : IsClosed (region e) :=
  (isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)

lemma closure_core {e : ℝ} (he : 0 < e) (he' : e < h) : closure (core e) = region e := by
  apply le_antisymm
  · rw [← interior_region he he']
    exact closure_minimal interior_subset (closed_region e)
  · have h0 : (0:ℝ) ≠ h := by norm_num [h]
    have h1 : h ≠ 1 := by norm_num [h]
    have hL : lo e ≠ hi e := by unfold lo hi h; linarith
    have hl : closure lower = Icc 0 h ×ˢ Icc 0 h := by rw [lower,closure_prod_eq,closure_Ioo h0]
    have hu : closure (upper e) = Icc (lo e) (hi e) ×ˢ Icc h 1 := by
      rw [upper,closure_prod_eq,closure_Ioo hL,closure_Ioo h1]
    rw [region,← hl,← hu]
    exact union_subset (closure_mono fun _ hx => Or.inl (Or.inl hx)) (closure_mono fun _ hx => Or.inr hx)

lemma connected_core {e : ℝ} (he : 0 < e) (he' : e < h) : IsConnected (core e) := by
  have ho : (0:ℝ) < h := by norm_num [h]
  have hi1 : h < 1 := by norm_num [h]
  have hmid : lo e < h := by unfold lo; linarith
  have hwhole : lo e < hi e := by unfold lo hi h; linarith
  have hl : IsConnected lower := (isConnected_Ioo ho).prod (isConnected_Ioo ho)
  have hn : IsConnected (neck e) := (isConnected_Ioo hmid).prod (isConnected_Ioo zero_lt_one)
  have hu : IsConnected (upper e) := (isConnected_Ioo hwhole).prod (isConnected_Ioo hi1)
  have hln : (lower ∩ neck e).Nonempty := by
    refine ⟨(h-e/2,1/4),?_⟩
    change ((0 < _ ∧ _ < h) ∧ (0 < (1/4:ℝ) ∧ _ < h)) ∧ ((lo e < _ ∧ _ < h) ∧ (0 < (1/4:ℝ) ∧ _ < 1))
    unfold lo h at *
    exact ⟨⟨⟨by linarith,by linarith⟩,by norm_num⟩,⟨⟨by linarith,by linarith⟩,by norm_num⟩⟩
  apply IsConnected.union _ (IsConnected.union hln hl hn) hu
  refine ⟨(h-e/2,3/4),Or.inr ?_,?_⟩
  · change (lo e < _ ∧ _ < h) ∧ (0 < (3/4:ℝ) ∧ _ < 1)
    unfold lo h at *
    exact ⟨⟨by linarith,by linarith⟩,by norm_num⟩
  · change (lo e < _ ∧ _ < hi e) ∧ (h < (3/4:ℝ) ∧ _ < 1)
    unfold lo hi h at *
    exact ⟨⟨by linarith,by linarith⟩,by norm_num⟩

noncomputable def poly (e : ℝ) : Polygon where
  size := 4
  vertex := ![(0,0),(h,0),(h,h),(hi e,h),(hi e,1),(lo e,1),(lo e,h),(0,h)]
  carrier := region e

def hmap (y : ℝ) : ℝ →ᵃ[ℝ] Point := (AffineMap.id ℝ ℝ).prod (AffineMap.const ℝ ℝ y)
def vmap (x : ℝ) : ℝ →ᵃ[ℝ] Point := (AffineMap.const ℝ ℝ x).prod (AffineMap.id ℝ ℝ)

lemma horizontal {a b y : ℝ} (hab : a ≤ b) (z : Point) :
    z ∈ segment ℝ (a,y) (b,y) ↔ z.1 ∈ Icc a b ∧ z.2=y := by
  change z ∈ segment ℝ (hmap y a) (hmap y b) ↔ _
  rw [← image_segment,segment_eq_Icc hab]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨hx,rfl⟩
  · rintro ⟨hx,hy⟩; exact ⟨z.1,hx,Prod.ext rfl hy.symm⟩

lemma vertical {a b x : ℝ} (hab : a ≤ b) (z : Point) :
    z ∈ segment ℝ (x,a) (x,b) ↔ z.2 ∈ Icc a b ∧ z.1=x := by
  change z ∈ segment ℝ (vmap x a) (vmap x b) ↔ _
  rw [← image_segment,segment_eq_Icc hab]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨hy,rfl⟩
  · rintro ⟨hy,hx⟩; exact ⟨z.2,hy,Prod.ext hx.symm rfl⟩

lemma horizontalOpen {a b y : ℝ} (hab : a < b) (z : Point) :
    z ∈ openSegment ℝ (a,y) (b,y) ↔ z.1 ∈ Ioo a b ∧ z.2=y := by
  change z ∈ openSegment ℝ (hmap y a) (hmap y b) ↔ _
  rw [← image_openSegment,openSegment_eq_Ioo hab]
  constructor
  · rintro ⟨x,hx,rfl⟩; exact ⟨hx,rfl⟩
  · rintro ⟨hx,hy⟩; exact ⟨z.1,hx,Prod.ext rfl hy.symm⟩

lemma verticalOpen {a b x : ℝ} (hab : a < b) (z : Point) :
    z ∈ openSegment ℝ (x,a) (x,b) ↔ z.2 ∈ Ioo a b ∧ z.1=x := by
  change z ∈ openSegment ℝ (vmap x a) (vmap x b) ↔ _
  rw [← image_openSegment,openSegment_eq_Ioo hab]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨hy,rfl⟩
  · rintro ⟨hy,hx⟩; exact ⟨z.2,hy,Prod.ext hx.symm rfl⟩

end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410 MirrorUnfold

lemma next0 (e : ℝ) : (poly e).next (0 : Fin 8) = (1 : Fin 8) := by change (0 : Fin 8)+1 = 1; decide
lemma vertex0 (e : ℝ) : (poly e).vertex (0 : Fin 8) = (0,0) := by rfl
lemma next1 (e : ℝ) : (poly e).next (1 : Fin 8) = (2 : Fin 8) := by change (1 : Fin 8)+1 = 2; decide
lemma vertex1 (e : ℝ) : (poly e).vertex (1 : Fin 8) = (h,0) := by rfl
lemma next2 (e : ℝ) : (poly e).next (2 : Fin 8) = (3 : Fin 8) := by change (2 : Fin 8)+1 = 3; decide
lemma vertex2 (e : ℝ) : (poly e).vertex (2 : Fin 8) = (h,h) := by rfl
lemma next3 (e : ℝ) : (poly e).next (3 : Fin 8) = (4 : Fin 8) := by change (3 : Fin 8)+1 = 4; decide
lemma vertex3 (e : ℝ) : (poly e).vertex (3 : Fin 8) = (hi e,h) := by rfl
lemma next4 (e : ℝ) : (poly e).next (4 : Fin 8) = (5 : Fin 8) := by change (4 : Fin 8)+1 = 5; decide
lemma vertex4 (e : ℝ) : (poly e).vertex (4 : Fin 8) = (hi e,1) := by rfl
lemma next5 (e : ℝ) : (poly e).next (5 : Fin 8) = (6 : Fin 8) := by change (5 : Fin 8)+1 = 6; decide
lemma vertex5 (e : ℝ) : (poly e).vertex (5 : Fin 8) = (lo e,1) := by rfl
lemma next6 (e : ℝ) : (poly e).next (6 : Fin 8) = (7 : Fin 8) := by change (6 : Fin 8)+1 = 7; decide
lemma vertex6 (e : ℝ) : (poly e).vertex (6 : Fin 8) = (lo e,h) := by rfl
lemma next7 (e : ℝ) : (poly e).next (7 : Fin 8) = (0 : Fin 8) := by change (7 : Fin 8)+1 = 0; decide
lemma vertex7 (e : ℝ) : (poly e).vertex (7 : Fin 8) = (0,h) := by rfl

def closedTable (e : ℝ) (z : Point) : Fin 8 → Prop :=
  ![z.1 ∈ Icc 0 h ∧ z.2 = 0,
    z.2 ∈ Icc 0 h ∧ z.1 = h,
    z.1 ∈ Icc h (hi e) ∧ z.2 = h,
    z.2 ∈ Icc h 1 ∧ z.1 = hi e,
    z.1 ∈ Icc (lo e) (hi e) ∧ z.2 = 1,
    z.2 ∈ Icc h 1 ∧ z.1 = lo e,
    z.1 ∈ Icc 0 (lo e) ∧ z.2 = h,
    z.2 ∈ Icc 0 h ∧ z.1 = 0]

lemma edge_table {e : ℝ} (he : 0 < e) (he' : e < h) (i : Fin 8) (z : Point) :
    z ∈ (poly e).edge i ↔ closedTable e z i := by
  fin_cases i
  · change z ∈ segment ℝ (0, 0) (h, 0) ↔ z.1 ∈ Icc 0 h ∧ z.2 = 0
    apply horizontal
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ segment ℝ (h, 0) (h, h) ↔ z.2 ∈ Icc 0 h ∧ z.1 = h
    apply vertical
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ segment ℝ (h, h) (hi e, h) ↔ z.1 ∈ Icc h (hi e) ∧ z.2 = h
    apply horizontal
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ segment ℝ (hi e, h) (hi e, 1) ↔ z.2 ∈ Icc h 1 ∧ z.1 = hi e
    apply vertical
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ segment ℝ (hi e, 1) (lo e, 1) ↔ z.1 ∈ Icc (lo e) (hi e) ∧ z.2 = 1
    rw [segment_symm ℝ (hi e, 1)]
    apply horizontal
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ segment ℝ (lo e, 1) (lo e, h) ↔ z.2 ∈ Icc h 1 ∧ z.1 = lo e
    rw [segment_symm ℝ (lo e, 1)]
    apply vertical
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ segment ℝ (lo e, h) (0, h) ↔ z.1 ∈ Icc 0 (lo e) ∧ z.2 = h
    rw [segment_symm ℝ (lo e, h)]
    apply horizontal
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ (poly e).edge (7 : Fin 8) ↔ _
    change z ∈ segment ℝ ((poly e).vertex (7 : Fin 8)) ((poly e).vertex ((poly e).next (7 : Fin 8))) ↔ _
    rw [next7 e,vertex7 e,vertex0 e]
    change z ∈ segment ℝ (0, h) (0, 0) ↔ z.2 ∈ Icc 0 h ∧ z.1 = 0
    rw [segment_symm ℝ (0, h)]
    apply vertical
    simp only [lo,hi,h] at * <;> linarith

def openTable (e : ℝ) (z : Point) : Fin 8 → Prop :=
  ![z.1 ∈ Ioo 0 h ∧ z.2 = 0,
    z.2 ∈ Ioo 0 h ∧ z.1 = h,
    z.1 ∈ Ioo h (hi e) ∧ z.2 = h,
    z.2 ∈ Ioo h 1 ∧ z.1 = hi e,
    z.1 ∈ Ioo (lo e) (hi e) ∧ z.2 = 1,
    z.2 ∈ Ioo h 1 ∧ z.1 = lo e,
    z.1 ∈ Ioo 0 (lo e) ∧ z.2 = h,
    z.2 ∈ Ioo 0 h ∧ z.1 = 0]

lemma openEdge_table {e : ℝ} (he : 0 < e) (he' : e < h) (i : Fin 8) (z : Point) :
    z ∈ (poly e).openEdge i ↔ openTable e z i := by
  fin_cases i
  · change z ∈ openSegment ℝ (0, 0) (h, 0) ↔ z.1 ∈ Ioo 0 h ∧ z.2 = 0
    apply horizontalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ openSegment ℝ (h, 0) (h, h) ↔ z.2 ∈ Ioo 0 h ∧ z.1 = h
    apply verticalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ openSegment ℝ (h, h) (hi e, h) ↔ z.1 ∈ Ioo h (hi e) ∧ z.2 = h
    apply horizontalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ openSegment ℝ (hi e, h) (hi e, 1) ↔ z.2 ∈ Ioo h 1 ∧ z.1 = hi e
    apply verticalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ openSegment ℝ (hi e, 1) (lo e, 1) ↔ z.1 ∈ Ioo (lo e) (hi e) ∧ z.2 = 1
    rw [openSegment_symm ℝ (hi e, 1)]
    apply horizontalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ openSegment ℝ (lo e, 1) (lo e, h) ↔ z.2 ∈ Ioo h 1 ∧ z.1 = lo e
    rw [openSegment_symm ℝ (lo e, 1)]
    apply verticalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ openSegment ℝ (lo e, h) (0, h) ↔ z.1 ∈ Ioo 0 (lo e) ∧ z.2 = h
    rw [openSegment_symm ℝ (lo e, h)]
    apply horizontalOpen
    simp only [lo,hi,h] at * <;> linarith
  · change z ∈ (poly e).openEdge (7 : Fin 8) ↔ _
    change z ∈ openSegment ℝ ((poly e).vertex (7 : Fin 8)) ((poly e).vertex ((poly e).next (7 : Fin 8))) ↔ _
    rw [next7 e,vertex7 e,vertex0 e]
    change z ∈ openSegment ℝ (0, h) (0, 0) ↔ z.2 ∈ Ioo 0 h ∧ z.1 = 0
    rw [openSegment_symm ℝ (0, h)]
    apply verticalOpen
    simp only [lo,hi,h] at * <;> linarith

lemma isVert {e : ℝ} (he : 0 < e) (he' : e < h) (i : Fin 8) :
    (poly e).vertical i ↔ i = 1 ∨ i = 3 ∨ i = 5 ∨ i = 7 := by
  fin_cases i
  · change (poly e).vertical (0 : Fin 8) ↔ ((0 : Fin 8) = 1 ∨ (0 : Fin 8) = 3 ∨ (0 : Fin 8) = 5 ∨ (0 : Fin 8) = 7)
    change ((poly e).vertex (0:Fin 8)).1 = ((poly e).vertex ((poly e).next (0:Fin 8))).1 ↔ _
    rw [next0 e,vertex0 e,vertex1 e]
    have hd : ¬((0 : Fin 8) = 1 ∨ (0 : Fin 8) = 3 ∨ (0 : Fin 8) = 5 ∨ (0 : Fin 8) = 7) := by decide
    simp only [hd,iff_false,lo,hi,h,Prod.fst] at *
    linarith
  · change (poly e).vertical (1 : Fin 8) ↔ ((1 : Fin 8) = 1 ∨ (1 : Fin 8) = 3 ∨ (1 : Fin 8) = 5 ∨ (1 : Fin 8) = 7)
    change ((poly e).vertex (1:Fin 8)).1 = ((poly e).vertex ((poly e).next (1:Fin 8))).1 ↔ _
    rw [next1 e,vertex1 e,vertex2 e]
    have hd : ((1 : Fin 8) = 1 ∨ (1 : Fin 8) = 3 ∨ (1 : Fin 8) = 5 ∨ (1 : Fin 8) = 7) := by decide
    exact ⟨fun _ => hd,fun _ => rfl⟩
  · change (poly e).vertical (2 : Fin 8) ↔ ((2 : Fin 8) = 1 ∨ (2 : Fin 8) = 3 ∨ (2 : Fin 8) = 5 ∨ (2 : Fin 8) = 7)
    change ((poly e).vertex (2:Fin 8)).1 = ((poly e).vertex ((poly e).next (2:Fin 8))).1 ↔ _
    rw [next2 e,vertex2 e,vertex3 e]
    have hd : ¬((2 : Fin 8) = 1 ∨ (2 : Fin 8) = 3 ∨ (2 : Fin 8) = 5 ∨ (2 : Fin 8) = 7) := by decide
    simp only [hd,iff_false,lo,hi,h,Prod.fst] at *
    linarith
  · change (poly e).vertical (3 : Fin 8) ↔ ((3 : Fin 8) = 1 ∨ (3 : Fin 8) = 3 ∨ (3 : Fin 8) = 5 ∨ (3 : Fin 8) = 7)
    change ((poly e).vertex (3:Fin 8)).1 = ((poly e).vertex ((poly e).next (3:Fin 8))).1 ↔ _
    rw [next3 e,vertex3 e,vertex4 e]
    have hd : ((3 : Fin 8) = 1 ∨ (3 : Fin 8) = 3 ∨ (3 : Fin 8) = 5 ∨ (3 : Fin 8) = 7) := by decide
    exact ⟨fun _ => hd,fun _ => rfl⟩
  · change (poly e).vertical (4 : Fin 8) ↔ ((4 : Fin 8) = 1 ∨ (4 : Fin 8) = 3 ∨ (4 : Fin 8) = 5 ∨ (4 : Fin 8) = 7)
    change ((poly e).vertex (4:Fin 8)).1 = ((poly e).vertex ((poly e).next (4:Fin 8))).1 ↔ _
    rw [next4 e,vertex4 e,vertex5 e]
    have hd : ¬((4 : Fin 8) = 1 ∨ (4 : Fin 8) = 3 ∨ (4 : Fin 8) = 5 ∨ (4 : Fin 8) = 7) := by decide
    simp only [hd,iff_false,lo,hi,h,Prod.fst] at *
    linarith
  · change (poly e).vertical (5 : Fin 8) ↔ ((5 : Fin 8) = 1 ∨ (5 : Fin 8) = 3 ∨ (5 : Fin 8) = 5 ∨ (5 : Fin 8) = 7)
    change ((poly e).vertex (5:Fin 8)).1 = ((poly e).vertex ((poly e).next (5:Fin 8))).1 ↔ _
    rw [next5 e,vertex5 e,vertex6 e]
    have hd : ((5 : Fin 8) = 1 ∨ (5 : Fin 8) = 3 ∨ (5 : Fin 8) = 5 ∨ (5 : Fin 8) = 7) := by decide
    exact ⟨fun _ => hd,fun _ => rfl⟩
  · change (poly e).vertical (6 : Fin 8) ↔ ((6 : Fin 8) = 1 ∨ (6 : Fin 8) = 3 ∨ (6 : Fin 8) = 5 ∨ (6 : Fin 8) = 7)
    change ((poly e).vertex (6:Fin 8)).1 = ((poly e).vertex ((poly e).next (6:Fin 8))).1 ↔ _
    rw [next6 e,vertex6 e,vertex7 e]
    have hd : ¬((6 : Fin 8) = 1 ∨ (6 : Fin 8) = 3 ∨ (6 : Fin 8) = 5 ∨ (6 : Fin 8) = 7) := by decide
    simp only [hd,iff_false,lo,hi,h,Prod.fst] at *
    linarith
  · change (poly e).vertical (7 : Fin 8) ↔ ((7 : Fin 8) = 1 ∨ (7 : Fin 8) = 3 ∨ (7 : Fin 8) = 5 ∨ (7 : Fin 8) = 7)
    change ((poly e).vertex (7:Fin 8)).1 = ((poly e).vertex ((poly e).next (7:Fin 8))).1 ↔ _
    rw [next7 e,vertex7 e,vertex0 e]
    have hd : ((7 : Fin 8) = 1 ∨ (7 : Fin 8) = 3 ∨ (7 : Fin 8) = 5 ∨ (7 : Fin 8) = 7) := by decide
    exact ⟨fun _ => hd,fun _ => rfl⟩

lemma wall_grid {e : ℝ} (he : 0 < e) (he' : e < h) : Walls (poly e) e := by
  intro i z hz
  change Fin 8 at i
  have hm := (openEdge_table he he' i z).mp hz
  rw [isVert he he' i]
  fin_cases i
  · change _ ∧ z.2 = 0 at hm
    constructor
    · intro hv; exact False.elim ((by decide : ¬((0:Fin 8)=1 ∨ (0:Fin 8)=3 ∨ (0:Fin 8)=5 ∨ (0:Fin 8)=7)) hv)
    · intro _; refine ⟨0,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
  · change _ ∧ z.1 = h at hm
    constructor
    · intro _; refine ⟨1,0,by norm_num,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
    · intro hn; exact False.elim (hn (by decide))
  · change _ ∧ z.2 = h at hm
    constructor
    · intro hv; exact False.elim ((by decide : ¬((2:Fin 8)=1 ∨ (2:Fin 8)=3 ∨ (2:Fin 8)=5 ∨ (2:Fin 8)=7)) hv)
    · intro _; refine ⟨1,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
  · change _ ∧ z.1 = hi e at hm
    constructor
    · intro _; refine ⟨2,-2,by norm_num,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
    · intro hn; exact False.elim (hn (by decide))
  · change _ ∧ z.2 = 1 at hm
    constructor
    · intro hv; exact False.elim ((by decide : ¬((4:Fin 8)=1 ∨ (4:Fin 8)=3 ∨ (4:Fin 8)=5 ∨ (4:Fin 8)=7)) hv)
    · intro _; refine ⟨2,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
  · change _ ∧ z.1 = lo e at hm
    constructor
    · intro _; refine ⟨1,-2,by norm_num,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
    · intro hn; exact False.elim (hn (by decide))
  · change _ ∧ z.2 = h at hm
    constructor
    · intro hv; exact False.elim ((by decide : ¬((6:Fin 8)=1 ∨ (6:Fin 8)=3 ∨ (6:Fin 8)=5 ∨ (6:Fin 8)=7)) hv)
    · intro _; refine ⟨1,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
  · change _ ∧ z.1 = 0 at hm
    constructor
    · intro _; refine ⟨0,0,by norm_num,by norm_num,?_⟩
      rw [hm.2]; simp only [lo,hi,h] at * <;> norm_num <;> ring
    · intro hn; exact False.elim (hn (by decide))

lemma seam_horizontal {e : ℝ} (he : 0 < e) (he' : e < h) {i : Fin 8} {z : Point}
    (hz : z ∈ (poly e).openEdge i) (hy : z.2 = h) : ¬ (poly e).vertical i := by
  have hm := (openEdge_table he he' i z).mp hz
  rw [isVert he he' i]
  rintro (rfl | rfl | rfl | rfl) <;> change (_ < z.2 ∧ z.2 < _) ∧ _ at hm <;> grind

end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410

lemma all_eight (P : Fin 8 → Prop) : (∃ i, P i) ↔
    P 0 ∨ P 1 ∨ P 2 ∨ P 3 ∨ P 4 ∨ P 5 ∨ P 6 ∨ P 7 := by
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i <;> tauto
  · intro hP
    rcases hP with h|h|h|h|h|h|h|h
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    · exact ⟨3,h⟩
    · exact ⟨4,h⟩
    · exact ⟨5,h⟩
    · exact ⟨6,h⟩
    · exact ⟨7,h⟩

set_option maxHeartbeats 5000000 in
lemma frontier_poly {e : ℝ} (he : 0 < e) (he' : e < h) :
    frontier (region e) = ⋃ i, (poly e).edge i := by
  ext ⟨x,y⟩
  rw [frontier,(closed_region e).closure_eq,interior_region he he',mem_iUnion]
  change (_,_) ∈ region e \ core e ↔ ∃ i : Fin 8, _
  simp_rw [edge_table he he']
  rw [all_eight]
  change (x,y) ∈ region e \ core e ↔ ((0 ≤ x ∧ x ≤ h) ∧ y = 0) ∨ ((0 ≤ y ∧ y ≤ h) ∧ x = h) ∨ ((h ≤ x ∧ x ≤ hi e) ∧ y = h) ∨ ((h ≤ y ∧ y ≤ 1) ∧ x = hi e) ∨ ((lo e ≤ x ∧ x ≤ hi e) ∧ y = 1) ∨ ((h ≤ y ∧ y ≤ 1) ∧ x = lo e) ∨ ((0 ≤ x ∧ x ≤ lo e) ∧ y = h) ∨ ((0 ≤ y ∧ y ≤ h) ∧ x = 0)
  have hp : 0 < lo e ∧ lo e < h ∧ h < hi e ∧ hi e < 1 := by
    simp only [lo,hi,h] at *
    constructor <;> first | linarith | constructor <;> first | linarith | constructor <;> linarith
  have hx : x < 0 ∨ x=0 ∨ (0<x ∧ x<lo e) ∨ x=lo e ∨ (lo e<x ∧ x<h) ∨ x=h ∨
      (h<x ∧ x<hi e) ∨ x=hi e ∨ hi e<x := by grind (splits := 24)
  have hy : y<0 ∨ y=0 ∨ (0<y ∧ y<h) ∨ y=h ∨ (h<y ∧ y<1) ∨ y=1 ∨ 1<y := by grind (splits := 24)
  have hh : 0 < h ∧ h < 1 := by norm_num [h]
  simp only [region,core,lower,upper,neck,mem_diff,mem_union,mem_prod,mem_Icc,mem_Ioo]
  rcases hx with a|a|a|a|a|a|a|a|a <;> rcases hy with b|b|b|b|b|b|b <;> grind

set_option maxHeartbeats 5000000 in
lemma injective_vertices {e : ℝ} (he : 0 < e) (he' : e < h) : Function.Injective (poly e).vertex := by
  intro i j hij
  change Fin 8 at i j
  fin_cases i <;> fin_cases j
  · rfl
  · change ((0,0) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,0) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,0) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,0) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,0) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,0) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,0) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,0) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl
  · change ((h,0) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,0) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,0) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,0) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,0) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,0) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,h) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,h) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl
  · change ((h,h) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,h) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,h) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,h) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((h,h) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,h) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,h) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,h) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl
  · change ((hi e,h) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,h) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,h) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,h) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,1) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,1) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,1) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,1) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl
  · change ((hi e,1) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,1) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((hi e,1) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,1) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,1) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,1) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,1) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,1) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl
  · change ((lo e,1) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,1) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,h) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,h) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,h) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,h) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,h) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((lo e,h) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl
  · change ((lo e,h) : Point) = (0,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (0,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (h,0) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (h,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (hi e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (hi e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (lo e,1) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · change ((0,h) : Point) = (lo e,h) at hij
    simp only [Prod.mk.injEq,lo,hi,h] at *
    exfalso
    grind
  · rfl

lemma orthogonal_poly {e : ℝ} (he : 0 < e) (he' : e < h) (i : Fin 8) :
    (poly e).vertical i ∨ ((poly e).vertex i).2 = ((poly e).vertex ((poly e).next i)).2 := by
  rw [isVert he he']
  fin_cases i
  · right; rfl
  · left; decide
  · right; rfl
  · left; decide
  · right; rfl
  · left; decide
  · right; rfl
  · left; decide

lemma alternating_poly {e : ℝ} (he : 0 < e) (he' : e < h) (i : Fin 8) :
    (poly e).vertical ((poly e).next i) ↔ ¬ (poly e).vertical i := by
  refine (isVert he he' ((poly e).next i)).trans ?_
  refine Iff.trans ?_ (not_congr (isVert he he' i)).symm
  fin_cases i
  · change ((0:Fin 8)+1=1 ∨ (0:Fin 8)+1=3 ∨ (0:Fin 8)+1=5 ∨ (0:Fin 8)+1=7) ↔ ¬ ((0:Fin 8)=1 ∨ (0:Fin 8)=3 ∨ (0:Fin 8)=5 ∨ (0:Fin 8)=7)
    decide
  · change ((1:Fin 8)+1=1 ∨ (1:Fin 8)+1=3 ∨ (1:Fin 8)+1=5 ∨ (1:Fin 8)+1=7) ↔ ¬ ((1:Fin 8)=1 ∨ (1:Fin 8)=3 ∨ (1:Fin 8)=5 ∨ (1:Fin 8)=7)
    decide
  · change ((2:Fin 8)+1=1 ∨ (2:Fin 8)+1=3 ∨ (2:Fin 8)+1=5 ∨ (2:Fin 8)+1=7) ↔ ¬ ((2:Fin 8)=1 ∨ (2:Fin 8)=3 ∨ (2:Fin 8)=5 ∨ (2:Fin 8)=7)
    decide
  · change ((3:Fin 8)+1=1 ∨ (3:Fin 8)+1=3 ∨ (3:Fin 8)+1=5 ∨ (3:Fin 8)+1=7) ↔ ¬ ((3:Fin 8)=1 ∨ (3:Fin 8)=3 ∨ (3:Fin 8)=5 ∨ (3:Fin 8)=7)
    decide
  · change ((4:Fin 8)+1=1 ∨ (4:Fin 8)+1=3 ∨ (4:Fin 8)+1=5 ∨ (4:Fin 8)+1=7) ↔ ¬ ((4:Fin 8)=1 ∨ (4:Fin 8)=3 ∨ (4:Fin 8)=5 ∨ (4:Fin 8)=7)
    decide
  · change ((5:Fin 8)+1=1 ∨ (5:Fin 8)+1=3 ∨ (5:Fin 8)+1=5 ∨ (5:Fin 8)+1=7) ↔ ¬ ((5:Fin 8)=1 ∨ (5:Fin 8)=3 ∨ (5:Fin 8)=5 ∨ (5:Fin 8)=7)
    decide
  · change ((6:Fin 8)+1=1 ∨ (6:Fin 8)+1=3 ∨ (6:Fin 8)+1=5 ∨ (6:Fin 8)+1=7) ↔ ¬ ((6:Fin 8)=1 ∨ (6:Fin 8)=3 ∨ (6:Fin 8)=5 ∨ (6:Fin 8)=7)
    decide
  · change ((7:Fin 8)+1=1 ∨ (7:Fin 8)+1=3 ∨ (7:Fin 8)+1=5 ∨ (7:Fin 8)+1=7) ↔ ¬ ((7:Fin 8)=1 ∨ (7:Fin 8)=3 ∨ (7:Fin 8)=5 ∨ (7:Fin 8)=7)
    decide

set_option maxHeartbeats 5000000 in
lemma edge_intersection {e : ℝ} (he : 0 < e) (he' : e < h) (i j : Fin 8) (hne : i ≠ j)
    (z : Point) (hz : z ∈ (poly e).edge i ∩ (poly e).edge j) :
    ((poly e).next i = j ∧ z = (poly e).vertex j) ∨ ((poly e).next j = i ∧ z = (poly e).vertex i) := by
  rcases z with ⟨x,y⟩
  obtain ⟨ha,hb⟩ := hz
  rw [edge_table he he'] at ha hb
  fin_cases i <;> fin_cases j
  · exact (hne rfl).elim
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    left
    refine ⟨next0 e,?_⟩
    change (x,y) = (h,0)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    right
    refine ⟨next7 e,?_⟩
    change (x,y) = (0,0)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    right
    refine ⟨next0 e,?_⟩
    change (x,y) = (h,0)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    left
    refine ⟨next1 e,?_⟩
    change (x,y) = (h,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = h at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    right
    refine ⟨next1 e,?_⟩
    change (x,y) = (h,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    left
    refine ⟨next2 e,?_⟩
    change (x,y) = (hi e,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ x ∧ x ≤ hi e) ∧ y = h at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    right
    refine ⟨next2 e,?_⟩
    change (x,y) = (hi e,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    left
    refine ⟨next3 e,?_⟩
    change (x,y) = (hi e,1)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    right
    refine ⟨next3 e,?_⟩
    change (x,y) = (hi e,1)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    left
    refine ⟨next4 e,?_⟩
    change (x,y) = (lo e,1)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    right
    refine ⟨next4 e,?_⟩
    change (x,y) = (lo e,1)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    left
    refine ⟨next5 e,?_⟩
    change (x,y) = (lo e,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    right
    refine ⟨next5 e,?_⟩
    change (x,y) = (lo e,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim
  · change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at hb
    left
    refine ⟨next6 e,?_⟩
    change (x,y) = (0,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (0 ≤ x ∧ x ≤ h) ∧ y = 0 at hb
    left
    refine ⟨next7 e,?_⟩
    change (x,y) = (0,0)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (0 ≤ y ∧ y ≤ h) ∧ x = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (h ≤ x ∧ x ≤ hi e) ∧ y = h at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = hi e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (lo e ≤ x ∧ x ≤ hi e) ∧ y = 1 at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (h ≤ y ∧ y ≤ 1) ∧ x = lo e at hb
    exfalso
    obtain ⟨⟨_,_⟩,_⟩ := ha
    obtain ⟨⟨_,_⟩,_⟩ := hb
    simp only [lo,hi,h] at *
    linarith
  · change (0 ≤ y ∧ y ≤ h) ∧ x = 0 at ha
    change (0 ≤ x ∧ x ≤ lo e) ∧ y = h at hb
    right
    refine ⟨next6 e,?_⟩
    change (x,y) = (0,h)
    apply Prod.ext <;> dsimp <;> simp only [lo,hi,h] at * <;> grind
  · exact (hne rfl).elim

lemma valid_poly {e : ℝ} (he : 0 < e) (he' : e < h) : (poly e).Valid := by
  refine ⟨?_,?_,?_,frontier_poly he he',injective_vertices he he',orthogonal_poly he he',
    alternating_poly he he',edge_intersection he he'⟩
  · rintro ⟨x,y⟩ hz
    change (x,y) ∈ region e at hz
    simp only [region,mem_union,mem_prod,mem_Icc,lo,hi,h] at *
    grind
  · change region e = closure (interior (region e))
    rw [interior_region he he',closure_core he he']
  · change IsConnected (interior (region e))
    rw [interior_region he he']
    exact connected_core he he'
end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410
private lemma vertical_open {e : ℝ} (he : 0 < e) (he' : e < h)
    {i : Fin 8} {z : Point} (hz : z ∈ (poly e).openEdge i) (hv : (poly e).vertical i) :
    (i = 1 ∧ (0 < z.2 ∧ z.2 < h) ∧ z.1 = h) ∨
    (i = 3 ∧ (h < z.2 ∧ z.2 < 1) ∧ z.1 = hi e) ∨
    (i = 5 ∧ (h < z.2 ∧ z.2 < 1) ∧ z.1 = lo e) ∨
    (i = 7 ∧ (0 < z.2 ∧ z.2 < h) ∧ z.1 = 0) := by
  rw [isVert he he' i] at hv
  rw [openEdge_table he he'] at hz
  fin_cases i
  · exact False.elim ((by decide : ¬ ((0 : Fin 8) = 1 ∨ (0 : Fin 8) = 3 ∨ (0 : Fin 8) = 5 ∨ (0 : Fin 8) = 7)) hv )
  · left; exact ⟨rfl,hz⟩
  · exact False.elim ((by decide : ¬ ((2 : Fin 8) = 1 ∨ (2 : Fin 8) = 3 ∨ (2 : Fin 8) = 5 ∨ (2 : Fin 8) = 7)) hv )
  · right; left; exact ⟨rfl,hz⟩
  · exact False.elim ((by decide : ¬ ((4 : Fin 8) = 1 ∨ (4 : Fin 8) = 3 ∨ (4 : Fin 8) = 5 ∨ (4 : Fin 8) = 7)) hv )
  · right; right; left; exact ⟨rfl,hz⟩
  · exact False.elim ((by decide : ¬ ((6 : Fin 8) = 1 ∨ (6 : Fin 8) = 3 ∨ (6 : Fin 8) = 5 ∨ (6 : Fin 8) = 7)) hv )
  · right; right; right; exact ⟨rfl,hz⟩
private lemma horizontal_open {e : ℝ} (he : 0 < e) (he' : e < h)
    {i : Fin 8} {z : Point} (hz : z ∈ (poly e).openEdge i) (hv : ¬ (poly e).vertical i) :
    (i = 0 ∧ (0 < z.1 ∧ z.1 < h) ∧ z.2 = 0) ∨
    (i = 2 ∧ (h < z.1 ∧ z.1 < hi e) ∧ z.2 = h) ∨
    (i = 4 ∧ (lo e < z.1 ∧ z.1 < hi e) ∧ z.2 = 1) ∨
    (i = 6 ∧ (0 < z.1 ∧ z.1 < lo e) ∧ z.2 = h) := by
  rw [isVert he he' i] at hv
  rw [openEdge_table he he'] at hz
  fin_cases i
  · left; exact ⟨rfl,hz⟩
  · exact False.elim (hv (by decide) )
  · right; left; exact ⟨rfl,hz⟩
  · exact False.elim (hv (by decide) )
  · right; right; left; exact ⟨rfl,hz⟩
  · exact False.elim (hv (by decide) )
  · right; right; right; exact ⟨rfl,hz⟩
  · exact False.elim (hv (by decide) )

lemma least_spacing {e : ℝ} (he : 0 < e) (he' : e < h) :
    IsLeast (poly e).visibleDistances h := by
  constructor
  · refine ⟨(7:Fin 8),(1:Fin 8),(0,1/4),(h,1/4),(by decide : (7:Fin 8) ≠ 1),?_,?_,?_,Or.inl ⟨?_,?_,rfl,?_⟩⟩
    · apply (openEdge_table he he' 7 _).2
      change (0 < (1/4:ℝ) ∧ 1/4 < h) ∧ (0:ℝ)=0
      norm_num [h]
    · apply (openEdge_table he he' 1 _).2
      change (0 < (1/4:ℝ) ∧ 1/4 < h) ∧ h=h
      norm_num [h]
    · intro z hz
      have hw := (horizontalOpen (y:=1/4) (show (0:ℝ) < h by norm_num [h]) z).1 hz
      change z ∈ interior (region e)
      rw [interior_region he he']
      exact Or.inl (Or.inl ⟨hw.1,by rw [hw.2]; norm_num [h]⟩)
    · exact (isVert he he' 7).2 (by decide)
    · exact (isVert he he' 1).2 (by decide)
    · norm_num [h]
  · rintro d ⟨i,j,u,v,hne,hu,hv,_,hor|hor⟩
    · obtain ⟨hi,hj,halign,rfl⟩ := hor
      have ha := vertical_open he he' hu hi
      have hb := vertical_open he he' hv hj
      have hp := le_abs_self (u.1-v.1)
      have hn := neg_le_abs (u.1-v.1)
      rcases ha with h1|h1|h1|h1 <;> rcases hb with h2|h2|h2|h2 <;>
        obtain ⟨rfl,⟨_,_⟩,_⟩ := h1 <;> obtain ⟨rfl,⟨_,_⟩,_⟩ := h2 <;>
        first | exact (hne rfl).elim | (simp only [lo,MirrorRooms.hi,h] at *; linarith)
    · obtain ⟨hi,hj,halign,rfl⟩ := hor
      have ha := horizontal_open he he' hu hi
      have hb := horizontal_open he he' hv hj
      have hp := le_abs_self (u.2-v.2)
      have hn := neg_le_abs (u.2-v.2)
      rcases ha with h1|h1|h1|h1 <;> rcases hb with h2|h2|h2|h2 <;>
        obtain ⟨rfl,⟨_,_⟩,_⟩ := h1 <;> obtain ⟨rfl,⟨_,_⟩,_⟩ := h2 <;>
        first | exact (hne rfl).elim | (simp only [lo,MirrorRooms.hi,h] at *; linarith)
end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410 MirrorUnfold

lemma crosses {e : ℝ} (he : 0 < e) (he' : e < h)
    {p : ℕ → Point} {k : ℕ} (hstart : (p 0).2 < h) (hend : h < (p (k+1)).2)
    (refl : ∀ a < k, ∃ i t, p (a+1) ∈ (poly e).openEdge i ∧ 0 < (t:ℝ) ∧
       p (a+2) - p (a+1) = t • (poly e).reflect i (p (a+1) - p a)) :
    ∃ j ≤ k, (p j).2 < h ∧ h < (p (j+1)).2 := by
  classical
  have ex : ∃ j, h < (p j).2 := ⟨_,hend⟩
  generalize hn : Nat.find ex = n
  have ht : h < (p n).2 := hn ▸ Nat.find_spec ex
  have hmin {a : ℕ} (ha : a < n) : (p a).2 ≤ h := by
    apply le_of_not_gt
    exact Nat.find_min ex (hn ▸ ha)
  have hle : n ≤ k+1 := by rw [← hn]; exact Nat.find_min' ex hend
  cases n with
  | zero => linarith
  | succ j =>
    refine ⟨j,by omega,?_,ht⟩
    have hprev := hmin (Nat.lt_succ_self j)
    apply lt_of_le_of_ne hprev
    intro heq
    cases j with
    | zero => linarith
    | succ a =>
      obtain ⟨i,t,hm,ht',hr⟩ := refl a (by omega)
      have hhor := seam_horizontal he he' hm heq
      have hs := congrArg Prod.snd hr
      simp [Polygon.reflect,hhor] at hs
      have hy := hmin (show a < a+1+1 by omega)
      have hl : 0 ≤ t*((p (a+1)).2-(p a).2) := mul_nonneg ht'.le (by linarith)
      nlinarith

lemma interp {p q : Point} (hp : p.2 < h) (hq : h < q.2) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      ((1-t) • p + t • q).2 = h ∧ ((1-t) • p+t • q) ∈ openSegment ℝ p q := by
  let t := (h-p.2)/(q.2-p.2)
  have den : 0 < q.2-p.2 := by linarith
  have ht : 0 < t := div_pos (by linarith) den
  have ht' : t < 1 := by dsimp [t]; rw [div_lt_one den]; linarith
  refine ⟨t,ht,ht',?_,⟨1-t,t,by linarith,ht,by ring,rfl⟩⟩
  change (1-t)*p.2+t*q.2 = h
  have hh := (div_mul_cancel₀ (h-p.2) den.ne')
  dsimp [t]
  linarith only [hh, show ((1-(h-p.2)/(q.2-p.2))*p.2+(h-p.2)/(q.2-p.2)*q.2) =
    p.2+(h-p.2)/(q.2-p.2)*(q.2-p.2) by ring]

lemma interp_line (c : Chart) (ε t a b : ℝ) (p q o v : Point)
    (hp : c.eval ε p = o+a • v) (hq : c.eval ε q = o+b • v) :
    c.eval ε ((1-t) • p+t • q) = o+((1-t)*a+t*b) • v := by
  have h₁ := congrArg Prod.fst hp
  have h₂ := congrArg Prod.snd hp
  have h₃ := congrArg Prod.fst hq
  have h₄ := congrArg Prod.snd hq
  apply Prod.ext <;> dsimp [Chart.eval] at * 
  · linear_combination (1-t)*h₁+t*h₃
  · linear_combination (1-t)*h₂+t*h₄

lemma joint_area {c d : Chart} {ε : ℝ} {z y o v : Point} {a b : ℝ}
    (hz : c.eval ε z = o+a • v) (hy : d.eval ε y = o+b • v) :
    MirrorGap.area (c.eval ε z-o) (d.eval ε y-o) = 0 := by
  rw [hz,hy]
  dsimp [MirrorGap.area]
  ring

lemma obstruction_charts {e : ℝ} (he : 0 < e) (he' : e < h) {x y : Point}
    (hx : x.2 < h) (hy : h < y.2) {k : ℕ} (path : (poly e).HasPath x y k) :
    ∃ c d : Chart, Good c k ∧ Good d k ∧ ∃ z : Point, lo e < z.1 ∧ z.1 < h ∧ z.2 = h ∧
      MirrorGap.area (c.eval e z-x) (d.eval e y-x) = 0 := by
  obtain ⟨_,_,p,hp,hq,inside,refl⟩ := path
  obtain ⟨j,hjk,hl,hr⟩ := crosses he he' (hp ▸ hx) (hq ▸ hy) refl
  obtain ⟨c,hc,a,b,ha,hb⟩ := segment_line (wall_grid he he') refl j hjk
  obtain ⟨d,hd,_,f,_,hf⟩ := segment_line (wall_grid he he') refl k le_rfl
  obtain ⟨t,ht,ht',hzy,hseg⟩ := interp hl hr
  let z := (1-t) • p j+t • p (j+1)
  have hcore := (inside j hjk).2 hseg
  change z ∈ interior (region e) at hcore
  rw [interior_region he he'] at hcore
  change z.2 = h at hzy
  have hzx : lo e < z.1 ∧ z.1 < h := by
    rcases hcore with (hlo|hn)|hup
    · exact False.elim (hlo.2.2.ne hzy)
    · exact hn.1
    · exact False.elim (hup.2.1.ne hzy.symm)
  have hg : Good c k := by
    obtain ⟨hs,ht,h1,h2,h3⟩ := hc
    exact ⟨hs,ht,by omega,by omega,by omega⟩
  rw [← hp,← hq]
  exact ⟨c,d,hg,hd,z,hzx.1,hzx.2,hzy,
    joint_area (interp_line c e t a b _ _ _ _ ha hb) hf⟩

end MirrorRooms

namespace MirrorRooms
open MirrorGap MirrorUnfold OMA.S_mo_444410

private lemma signed_abs {s : ℤ} (hs : s = 1 ∨ s = -1) (v : ℝ) :
    |(s:ℝ)*v| = |v| := by rcases hs with rfl|rfl <;> simp

private lemma center_bound {s t : ℤ} {r : ℝ} {K : ℕ}
    (hs : s=1 ∨ s= -1) (ht : |t| ≤ 2*(K:ℤ)) (hr : |r| ≤ 1) :
    |(s:ℝ)*r+t-1/4| ≤ 4*((K:ℝ)+1) := by
  have ht' : |(t:ℝ)| ≤ 2*(K:ℝ) := by exact_mod_cast ht
  have h₁ := abs_add_le ((s:ℝ)*r) (t:ℝ)
  have h₂ := abs_add_le ((s:ℝ)*r+(t:ℝ)) (-(1/4:ℝ))
  rw [signed_abs hs] at h₁
  rw [sub_eq_add_neg]
  norm_num at h₂
  linarith [Nat.cast_nonneg (α := ℝ) K]

lemma no_short {e y τ : ℝ} {K k : ℕ} (he : 0 < e) (he' : e < h)
    (hy : h < y) (hτ : 0 ≤ τ) (hstep : (2*(K:ℝ)+1)*e ≤ τ)
    (hsmall : 4*((K:ℝ)+1)*τ ≤ 1/256) (htarget : |y-3/4| ≤ τ)
    (hk : k ≤ K) : ¬ (poly e).HasPath (1/4,1/4) (7/8,y) k := by
  intro path
  obtain ⟨c,d,hc,hd,z,hlo,hhi,hz,ha⟩ := obstruction_charts he he'
    (show (1/4:ℝ) < h by norm_num [h]) hy path
  obtain ⟨cx,cy,cdx,cdy,cex⟩ := hc
  obtain ⟨dx,dy,ddx,ddy,dex⟩ := hd
  have hiK : (k:ℤ) ≤ K := by exact_mod_cast hk
  have crx : |(c.ex:ℝ)| ≤ 2*(K:ℝ) := by exact_mod_cast (show |c.ex| ≤ 2*(K:ℤ) by omega)
  have drx : |(d.ex:ℝ)| ≤ 2*(K:ℝ) := by exact_mod_cast (show |d.ex| ≤ 2*(K:ℤ) by omega)
  have hdelta : |z.1-1/2| ≤ e := by
    simp only [lo,h] at hlo hhi
    rw [abs_le]; constructor <;> linarith
  have hu : |(c.sx:ℝ)*(z.1-1/2)+(c.ex:ℝ)*e| ≤ τ := by
    have ht := abs_add_le ((c.sx:ℝ)*(z.1-1/2)) ((c.ex:ℝ)*e)
    rw [signed_abs cx,abs_mul,abs_of_pos he] at ht
    linarith [mul_le_mul_of_nonneg_right crx he.le]
  have hv : |(d.ex:ℝ)*e| ≤ τ := by
    rw [abs_mul,abs_of_pos he]
    linarith [mul_le_mul_of_nonneg_right drx he.le]
  have hw : |(d.sy:ℝ)*(y-3/4)| ≤ τ := by rwa [signed_abs dy]
  have hA := center_bound (K:=K) cx (t:=c.dx) (by omega) (r:=1/2) (by norm_num)
  have hB := center_bound (K:=K) cy (t:=c.dy) (by omega) (r:=1/2) (by norm_num)
  have hD := center_bound (K:=K) dy (t:=d.dy) (by omega) (r:=3/4) (by norm_num)
  have gap := chart_gap c.dx c.dy d.dx d.dy d.sx d.sy c.sx c.sy dx
  simp only [div_eq_mul_inv] at gap hA hB hD
  have hG := stable_gap (A:=(c.sx:ℝ)/2+c.dx-1/4) (B:=(c.sy:ℝ)/2+c.dy-1/4)
    (C:=(d.sx:ℝ)*7/8+d.dx-1/4) (D:=(d.sy:ℝ)*3/4+d.dy-1/4)
    (by simpa only [div_eq_mul_inv] using gap)
    (show 1 ≤ 4*((K:ℝ)+1) by linarith [Nat.cast_nonneg (α := ℝ) K]) hτ hsmall
    (by convert hA using 1 <;> ring_nf) (by convert hB using 1 <;> ring_nf)
    (by convert hD using 1 <;> ring_nf) hu hv hw
  apply hG
  dsimp [area,Chart.eval] at ha
  rw [hz] at ha
  simp only [h] at ha
  linear_combination ha

end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410

private lemma mix_open {a b x y r s : ℝ} (hr : 0<r) (hs : 0<s) (hrs : r+s=1)
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) (hne : x ≠ y) :
    a < r*x+s*y ∧ r*x+s*y < b := by
  rcases lt_or_gt_of_ne hne with hxy|hxy
  · have hm := mul_pos hs (sub_pos.mpr hxy)
    have hn := mul_pos hr (sub_pos.mpr hxy)
    constructor <;> nlinarith [congrArg (·*x) hrs,congrArg (·*y) hrs,hx.1,hy.2]
  · have hm := mul_pos hr (sub_pos.mpr hxy)
    have hn := mul_pos hs (sub_pos.mpr hxy)
    constructor <;> nlinarith [congrArg (·*x) hrs,congrArg (·*y) hrs,hy.1,hx.2]

private lemma mix_between {x y r s : ℝ} (hr : 0<r) (hs : 0<s) (hrs : r+s=1) (hxy : x<y) :
    x < r*x+s*y ∧ r*x+s*y < y := by
  apply mix_open hr hs hrs ⟨le_rfl,hxy.le⟩ ⟨hxy.le,le_rfl⟩ hxy.ne

lemma leg_rectangle {p q : Point} {a b c d : ℝ}
    (hx : a ≤ p.1 ∧ p.1 ≤ b) (hx' : a ≤ q.1 ∧ q.1 ≤ b) (hne : p.1 ≠ q.1)
    (hy : c < p.2) (hy' : q.2 < d) (hup : p.2 < q.2) :
    openSegment ℝ p q ⊆ Ioo a b ×ˢ Ioo c d := by
  rintro _ ⟨r,s,hr,hs,hrs,rfl⟩
  obtain ⟨hl,hu⟩ := mix_between hr hs hrs hup
  exact ⟨mix_open hr hs hrs hx hx' hne,hy.trans hl,hu.trans hy'⟩

lemma leg_neck {e s : ℝ} {p q : Point} (he : 0<e) (he' : e<h) (hs : 0<s)
    (hp : p.1=0) (hq : q.1=hi e) (hy : 0<p.2) (hy' : q.2<1) (hup : p.2<q.2)
    (hline : p.1-(h-e/2) = s*(p.2-h)) (hline' : q.1-(h-e/2) = s*(q.2-h)) :
    openSegment ℝ p q ⊆ interior (region e) := by
  rw [interior_region he he']
  have ho : 0<hi e := by simp only [hi,h] at *; linarith
  have hbox := leg_rectangle (a:=0) (b:=hi e) (by rw [hp]; exact ⟨le_rfl,ho.le⟩)
    (by rw [hq]; exact ⟨ho.le,le_rfl⟩) (by rw [hp,hq]; exact ho.ne) hy hy' hup
  intro z hz
  obtain ⟨⟨zxl,zxu⟩,⟨zyl,zyu⟩⟩ := hbox hz
  have hfit : z.1-(h-e/2) = s*(z.2-h) := by
    rcases hz with ⟨r,t,_,_,hrt,rfl⟩
    change (r*p.1+t*q.1)-(h-e/2)=s*((r*p.2+t*q.2)-h)
    linear_combination r*hline+t*hline'+(h-e/2-s*h)*hrt
  rcases lt_trichotomy z.2 h with yl|ye|yu
  · apply Or.inl; apply Or.inl
    exact ⟨⟨zxl,by linarith [mul_neg_of_pos_of_neg hs (sub_neg.mpr yl)]⟩,zyl,yl⟩
  · apply Or.inl; apply Or.inr
    rw [ye,sub_self,mul_zero] at hfit
    exact ⟨⟨by unfold lo; linarith,by linarith⟩,zyl,zyu⟩
  · apply Or.inr
    exact ⟨⟨by unfold lo; linarith [mul_pos hs (sub_pos.mpr yu)],zxu⟩,yu,zyu⟩

end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410

noncomputable def runTime (m : ℕ) (e : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 0 else if i≤2*m then (i:ℝ)/2-1/4 else if i≤4*m then (i:ℝ)/2+1/4-e else 2*(m:ℝ)+5/8

noncomputable def runX (m : ℕ) (e : ℝ) (i : ℕ) : ℝ :=
  if i=0 then 1/4 else if i≤2*m then (if i%2=0 then 0 else h)
  else if i≤4*m then (if i%2=0 then lo e else hi e) else 7/8

noncomputable def slope (m : ℕ) (e : ℝ) : ℝ := 4*(m:ℝ)+1-2*e
noncomputable def level (m : ℕ) (e t : ℝ) : ℝ := 1/4+t/slope m e
noncomputable def runPoint (m : ℕ) (e : ℝ) (i : ℕ) : Point :=
  (runX m e i,level m e (runTime m e i))
noncomputable def endHeight (m : ℕ) (e : ℝ) := level m e (2*(m:ℝ)+5/8)

lemma slope_pos {m : ℕ} (hm : 0 < m) {e : ℝ} (he : e < 1/8) : 0 < slope m e := by
  unfold slope
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  linarith

lemma segments_split {m a : ℕ} (hm : 0 < m) (ha : a≤4*m) :
    a=0 ∨ (0 < a ∧ a < 2*m) ∨ a=2*m ∨ (2*m < a ∧ a < 4*m) ∨ a=4*m := by omega

lemma leg_motion {m a : ℕ} (hm : 0 < m) {e : ℝ} (he : 0 < e) (he' : e < 1/8) (ha : a≤4*m) :
    runTime m e a < runTime m e (a+1) ∧
    runX m e (a+1)-runX m e a =
      (if a%2=0 then (1:ℝ) else -1)*(runTime m e (a+1)-runTime m e a) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  rcases segments_split hm ha with rfl|⟨ha0,hal⟩|rfl|⟨hal,hau⟩|rfl
  · simp [runTime,runX,show 1 ≤ 2*m by omega,h]
    norm_num
  · have h1 : a≠0 := by omega
    have h2 : a≤2*m := by omega
    have h3 : a+1≤2*m := by omega
    by_cases hp : a%2=0
    all_goals have hq : (a+1)%2 = (if a%2=0 then 1 else 0) := by split <;> omega
    all_goals simp [runTime,runX,h1,h2,h3,hp,hq,h] <;> ring_nf <;> norm_num
  · have h0 : 2*m≠0 := by omega
    have h2 : ¬ (2*m+1≤2*m) := by omega
    have h3 : 2*m+1≤4*m := by omega
    simp [runTime,runX,h0,h2,h3,hi,h]
    constructor <;> linarith
  · have h0 : a≠0 := by omega
    have h1 : ¬ a≤2*m := by omega
    have h2 : ¬ a+1≤2*m := by omega
    have h3 : a≤4*m := by omega
    have h4 : a+1≤4*m := by omega
    by_cases hp : a%2=0
    all_goals have hq : (a+1)%2 = (if a%2=0 then 1 else 0) := by split <;> omega
    all_goals simp [runTime,runX,h0,h1,h2,h3,h4,hp,hq,lo,hi,h] <;> constructor <;> linarith
  · have h0 : 4*m≠0 := by omega
    have h1 : ¬ 4*m≤2*m := by omega
    have h2 : ¬ 4*m+1≤2*m := by omega
    have hp : (4*m)%2=0 := by omega
    simp [runTime,runX,h0,h1,h2,hp,lo,h]
    constructor <;> linarith

lemma point_start (m : ℕ) (e : ℝ) : runPoint m e 0 = (1/4,1/4) := by
  simp [runPoint,runX,runTime,level]

lemma point_end (m : ℕ) (e : ℝ) :
    runPoint m e (4*m+1) = (7/8,endHeight m e) := by
  have h1 : ¬ 4*m+1 ≤ 2*m := by omega
  simp [runPoint,runX,runTime,h1,endHeight]

lemma level_strict {m : ℕ} {e t u : ℝ} (hs : 0 < slope m e) (ht : t < u) :
    level m e t < level m e u := by
  unfold level
  linarith [div_lt_div_of_pos_right ht hs]

lemma level_eq {m : ℕ} {e : ℝ} (hs : 0 < slope m e) (t : ℝ) :
    slope m e * (level m e t-1/4) = t := by
  unfold level
  field_simp [hs.ne']
  <;> ring

lemma lower_node {m i : ℕ} (hm : 0 < m) {e : ℝ} (he : 0 < e) (he' : e < 1/8) (hi : i≤2*m) :
    0 ≤ (runPoint m e i).1 ∧ (runPoint m e i).1 ≤ h ∧
    0 < (runPoint m e i).2 ∧ (runPoint m e i).2 < h := by
  by_cases hz : i=0
  · subst i; rw [point_start]; norm_num [h]
  have hs := slope_pos hm he'
  have h1 : 1 ≤ (i:ℝ) := by exact_mod_cast (show 1 ≤ i by omega)
  have h2 : (i:ℝ) ≤ 2*m := by exact_mod_cast hi
  have h3 := level_eq hs ((i:ℝ)/2-1/4)
  simp only [runPoint,runX,runTime,if_neg hz,if_pos hi,Prod.fst,Prod.snd]
  have bounds : 0 < level m e ((i:ℝ)/2-1/4) ∧ level m e ((i:ℝ)/2-1/4) < h := by
    unfold h
    constructor
    · by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.le hn]
    · by_contra! hn
      have hp := mul_nonneg hs.le (sub_nonneg.mpr hn)
      unfold slope at *
      nlinarith
  split <;> norm_num [h] at * <;> exact bounds

lemma upper_node {m i : ℕ} (hm : 0 < m) {e : ℝ} (he : 0 < e) (he' : e < 1/8) (hi : 2*m < i) (hj : i≤4*m+1) :
    lo e ≤ (runPoint m e i).1 ∧ (runPoint m e i).1 ≤ MirrorRooms.hi e ∧
    h < (runPoint m e i).2 ∧ (runPoint m e i).2 < 1 := by
  have hs := slope_pos hm he'
  have h0 : i≠0 := by omega
  have ht : ¬ i≤2*m := by omega
  have h1 : 2*(m:ℝ)+1≤(i:ℝ) := by exact_mod_cast (show 2*m+1 ≤ i by omega)
  have h2 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  by_cases hlast : i≤4*m
  · have h3 : (i:ℝ) ≤ 4*m := by exact_mod_cast hlast
    have h4 := level_eq hs ((i:ℝ)/2+1/4-e)
    have bounds : h < level m e ((i:ℝ)/2+1/4-e) ∧ level m e ((i:ℝ)/2+1/4-e) < 1 := by
      unfold h
      constructor
      · by_contra! hn
        have hp := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hn)
        unfold slope at *
        nlinarith
      · by_contra! hn
        have hp := mul_nonneg hs.le (sub_nonneg.mpr hn)
        unfold slope at *
        nlinarith
    simp only [runPoint,runX,runTime,if_neg h0,if_neg ht,if_pos hlast,Prod.fst,Prod.snd]
    have hl : lo e ≤ MirrorRooms.hi e := by simp only [lo,MirrorRooms.hi,h]; linarith
    split <;> exact ⟨by first | exact hl | rfl,by first | exact hl | rfl,bounds⟩
  · have h4 := level_eq hs (2*(m:ℝ)+5/8)
    have bounds : h < level m e (2*(m:ℝ)+5/8) ∧ level m e (2*(m:ℝ)+5/8) < 1 := by
      unfold h
      constructor
      · by_contra! hn
        have hp := mul_nonpos_of_nonneg_of_nonpos hs.le (sub_nonpos.mpr hn)
        unfold slope at *
        nlinarith
      · by_contra! hn
        have hp := mul_nonneg hs.le (sub_nonneg.mpr hn)
        unfold slope at *
        nlinarith
    simp only [runPoint,runX,runTime,if_neg h0,if_neg ht,if_neg hlast,Prod.fst,Prod.snd]
    refine ⟨?_,?_,bounds⟩ <;> simp only [lo,MirrorRooms.hi,h] <;> linarith

end MirrorRooms

namespace MirrorRooms
open Set OMA.S_mo_444410

private lemma node_wall {m i : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8)
    (hi0 : 0 < i) (hi4 : i ≤ 4*m) :
    ∃ j : Fin 8, (poly e).vertical j ∧ runPoint m e i ∈ (poly e).openEdge j := by
  have heh : e < h := by unfold h; linarith
  have h0 : i≠0 := by omega
  by_cases hlow : i ≤ 2*m
  · obtain ⟨_,_,hl,hu⟩ := lower_node hm he he' hlow
    by_cases even : i%2=0
    · refine ⟨7,(isVert he heh 7).2 (by decide), (openEdge_table he heh 7 _).2 ?_⟩
      exact ⟨⟨hl,hu⟩,by simp [runPoint,runX,h0,hlow,even]⟩
    · refine ⟨1,(isVert he heh 1).2 (by decide), (openEdge_table he heh 1 _).2 ?_⟩
      exact ⟨⟨hl,hu⟩,by simp [runPoint,runX,h0,hlow,even]⟩
  · obtain ⟨_,_,hl,hu⟩ := upper_node hm he he' (show 2*m < i by omega) (show i ≤ 4*m+1 by omega)
    by_cases even : i%2=0
    · refine ⟨5,(isVert he heh 5).2 (by decide), (openEdge_table he heh 5 _).2 ?_⟩
      exact ⟨⟨hl,hu⟩,by simp [runPoint,runX,h0,hlow,hi4,even]⟩
    · refine ⟨3,(isVert he heh 3).2 (by decide), (openEdge_table he heh 3 _).2 ?_⟩
      exact ⟨⟨hl,hu⟩,by simp [runPoint,runX,h0,hlow,hi4,even]⟩

private lemma connector {m : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8) :
    openSegment ℝ (runPoint m e (2*m)) (runPoint m e (2*m+1)) ⊆ interior (region e) := by
  have hs := slope_pos hm he'
  have h0 : 2*m≠0 := by omega
  have ht : ¬ 2*m+1 ≤ 2*m := by omega
  have hu : 2*m+1 ≤ 4*m := by omega
  have heh : e < h := by unfold h; linarith
  have hxl : (runPoint m e (2*m)).1=0 := by simp [runPoint,runX,h0]
  have hxr : (runPoint m e (2*m+1)).1=hi e := by simp [runPoint,runX,ht,hu]
  have hl := lower_node hm he he' (show 2*m ≤ 2*m by omega)
  have hr := upper_node hm he he' (show 2*m < 2*m+1 by omega) (show 2*m+1 ≤ 4*m+1 by omega)
  apply leg_neck he heh hs hxl hxr hl.2.2.1 hr.2.2.2 (hl.2.2.2.trans hr.2.2.1)
  · rw [hxl]
    have hb := level_eq hs (runTime m e (2*m))
    change 0-(h-e/2) = slope m e*(level m e (runTime m e (2*m))-h)
    generalize level m e (runTime m e (2*m)) = y at hb ⊢
    simp only [runTime,if_neg h0,le_refl,if_true,Nat.cast_mul,Nat.cast_ofNat,slope,h] at *
    linarith only [hb]
  · rw [hxr]
    have hb := level_eq hs (runTime m e (2*m+1))
    change hi e-(h-e/2) = slope m e*(level m e (runTime m e (2*m+1))-h)
    generalize level m e (runTime m e (2*m+1)) = y at hb ⊢
    simp [runTime,ht,hu,slope,h,hi] at hb ⊢
    linarith only [hb]

private lemma path_segment {m a : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8) (ha : a ≤ 4*m) :
    runPoint m e a ≠ runPoint m e (a+1) ∧
    openSegment ℝ (runPoint m e a) (runPoint m e (a+1)) ⊆ interior (region e) := by
  have hs := slope_pos hm he'
  obtain ⟨ht,hx⟩ := leg_motion hm he he' ha
  have hy : (runPoint m e a).2 < (runPoint m e (a+1)).2 := level_strict hs ht
  have hn : (runPoint m e a).1 ≠ (runPoint m e (a+1)).1 := by
    change runX m e a ≠ runX m e (a+1)
    intro eq
    rw [eq,sub_self] at hx
    split at hx <;> linarith
  refine ⟨fun eq => hn (congrArg Prod.fst eq),?_⟩
  have heh : e < h := by unfold h; linarith
  rcases lt_trichotomy a (2*m) with hlow|rfl|hup
  · have p := lower_node hm he he' hlow.le
    have q := lower_node hm he he' (show a+1 ≤ 2*m by omega)
    rw [interior_region he heh]
    intro z hz
    exact Or.inl (Or.inl (leg_rectangle ⟨p.1,p.2.1⟩ ⟨q.1,q.2.1⟩ hn p.2.2.1 q.2.2.2 hy hz))
  · exact connector hm he he'
  · have p := upper_node hm he he' hup (show a ≤ 4*m+1 by omega)
    have q := upper_node hm he he' (show 2*m < a+1 by omega) (show a+1 ≤ 4*m+1 by omega)
    rw [interior_region he heh]
    intro z hz
    exact Or.inr (leg_rectangle ⟨p.1,p.2.1⟩ ⟨q.1,q.2.1⟩ hn p.2.2.1 q.2.2.2 hy hz)

private lemma reflect_step {m a : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8) (ha : a < 4*m) :
    ∃ (i : Fin 8) (t : ℝ), runPoint m e (a+1) ∈ (poly e).openEdge i ∧ 0 < t ∧
      runPoint m e (a+2)-runPoint m e (a+1) =
        t • (poly e).reflect i (runPoint m e (a+1)-runPoint m e a) := by
  obtain ⟨i,hi,hw⟩ := node_wall hm he he' (show 0 < a+1 by omega) (show a+1 ≤ 4*m by omega)
  obtain ⟨ht,hx⟩ := leg_motion hm he he' ha.le
  obtain ⟨ht',hx'⟩ := leg_motion hm he he' (show a+1 ≤ 4*m by omega)
  let t := runTime m e a
  let u := runTime m e (a+1)
  let v := runTime m e (a+2)
  have hp : 0 < u-t := sub_pos.mpr ht
  have hq : 0 < v-u := sub_pos.mpr ht'
  refine ⟨i,(v-u)/(u-t),hw,div_pos hq hp,?_⟩
  simp only [Polygon.reflect,if_pos hi]
  apply Prod.ext
  · change runX m e (a+2)-runX m e (a+1) = (v-u)/(u-t) * -(runX m e (a+1)-runX m e a)
    change _ = (if a%2=0 then (1:ℝ) else -1)*(u-t) at hx
    change _ = (if (a+1)%2=0 then (1:ℝ) else -1)*(v-u) at hx'
    rw [hx',hx]
    by_cases hpar : a%2=0
    · simp [hpar,show (a+1)%2≠0 by omega]
      field_simp [hp.ne']
      <;> ring
    · simp [hpar,show (a+1)%2=0 by omega]
      field_simp [hp.ne']
      <;> ring
  · change level m e v - level m e u = (v-u)/(u-t)*(level m e u-level m e t)
    unfold level
    field_simp [hp.ne',(slope_pos hm he').ne']
    <;> ring

lemma long_path {m : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e) (he' : e < 1/8) :
    (poly e).HasPath (1/4,1/4) (7/8,endHeight m e) (4*m) := by
  have hl := lower_node hm he he' (show 0 ≤ 2*m by omega)
  have hr := upper_node hm he he' (show 2*m < 4*m+1 by omega) (show 4*m+1 ≤ 4*m+1 by omega)
  rw [point_start] at hl
  rw [point_end] at hr
  refine ⟨Or.inl ⟨⟨hl.1,hl.2.1⟩,hl.2.2.1.le,hl.2.2.2.le⟩,
    Or.inr ⟨⟨hr.1,hr.2.1⟩,hr.2.2.1.le,hr.2.2.2.le⟩,runPoint m e,point_start m e,point_end m e,?_,?_⟩
  · intro a ha
    exact path_segment hm he he' ha
  · intro a ha
    exact reflect_step hm he he' ha

end MirrorRooms

namespace MirrorRooms
lemma witness_parameters (K : ℕ) :
    ∃ (m : ℕ) (e τ : ℝ), 0 < m ∧ 0 < e ∧ e < 1/8 ∧ 0 ≤ τ ∧
      (2*(K:ℝ)+1)*e ≤ τ ∧ 4*((K:ℝ)+1)*τ ≤ 1/256 ∧
      h < endHeight m e ∧ |endHeight m e-3/4| ≤ τ := by
  let N : ℝ := (K:ℝ)+1
  let m : ℕ := 1024*(K+1)
  let e : ℝ := 1/(4096*N^2)
  let τ : ℝ := 1/(1024*N)
  have hN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α:=ℝ) K]
  have hN0 : 0 < N := by linarith
  have hden : 0 < 4096*N^2 := by positivity
  have hden' : 0 < 1024*N := by positivity
  have epos : 0 < e := one_div_pos.mpr hden
  have esmall : e < 1/8 := by
    apply (div_lt_iff₀ hden).2
    nlinarith [sq_nonneg (N-1)]
  have τpos : 0 < τ := one_div_pos.mpr hden'
  have hm : 0 < m := by dsimp [m]; omega
  have hmr : (m:ℝ)=1024*N := by simp [m,N]
  have hs := slope_pos hm esmall
  have hstep : (2*(K:ℝ)+1)*e ≤ τ := by
    change (2*(K:ℝ)+1)*(1/(4096*N^2)) ≤ 1/(1024*N)
    rw [← mul_div_assoc,le_div_iff₀ hden']
    field_simp [hN0.ne']
    dsimp [N]
    nlinarith [Nat.cast_nonneg (α:=ℝ) K]
  have hsmall : 4*N*τ ≤ 1/256 := by
    dsimp [τ]
    field_simp [hN0.ne']
    <;> linarith
  have eqH := level_eq hs (2*(m:ℝ)+5/8)
  change slope m e*(endHeight m e-1/4) = 2*(m:ℝ)+5/8 at eqH
  have heq : slope m e*(endHeight m e-3/4) = 1/8+e := by
    unfold slope at *
    linarith only [eqH]
  have dy : 0 < endHeight m e-3/4 := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hs.le hn
    linarith
  refine ⟨m,e,τ,hm,epos,esmall,τpos.le,hstep,hsmall,by unfold h; linarith,?_⟩
  rw [abs_of_pos dy]
  have hf : 1024*N ≤ slope m e := by unfold slope; rw [hmr]; linarith
  change endHeight m e-3/4 ≤ 1/(1024*N)
  rw [le_div_iff₀ hden']
  nlinarith [mul_nonneg (sub_nonneg.mpr hf) dy.le]
end MirrorRooms

open MirrorRooms in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_444410.main) := by
  rintro ⟨bound, HB⟩
  obtain ⟨m,e,τ,hm,he,he',hτ,hstep,hsmall,hy,htarget⟩ := witness_parameters (bound h)
  have heh : e < h := by unfold h; linarith
  obtain ⟨k,hk,path⟩ := HB (poly e) h (1/4,1/4) (7/8,endHeight m e)
    (valid_poly he heh) (least_spacing he heh) ⟨4*m,long_path hm he he'⟩
  exact no_short he heh hy hτ hstep hsmall htarget hk path
