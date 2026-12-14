import OMAStatements.S_mo_198084
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace OMA.S_mo_198084

private theorem stepSide (m : Mirror) (x v : Pt) (d : ℝ) :
    side m (x + d • v) = side m x + d * slope m v := by
  simp [side,slope]
  ring

private theorem normalized (m : Mirror) : slope m (normal m) = 2 := by
  have h : ∀ (c : ℝ), slope m (c • (-m.dy,m.dx)) = c * (m.dx*m.dx + m.dy*m.dy) := by
    intro c
    simp [slope]
    ring
  rw [normal,h,div_mul_cancel₀ _ m.nz]

private theorem invol (m : Mirror) (x : Pt) : reflect m (reflect m x) = x := by
  have h : side m (reflect m x) = -side m x := by
    rw [reflect,sub_eq_add_neg,← neg_smul,stepSide,normalized]
    ring
  rw [reflect,h,neg_smul,sub_neg_eq_add,reflect,sub_add_cancel]

private theorem unfoldStep (m : Mirror) {z : Pt} (h : side m z = 0) (v : Pt) (d : ℝ) :
    reflect m (z + d • v) = z + d • bounce m v := by
  rw [reflect,stepSide,h,zero_add,bounce,smul_sub,smul_smul,add_sub_assoc]

private theorem firstContact (m : Mirror) (x v : Pt) (d D : ℝ)
    (hx : side m x ≠ 0) (hd : 0 < d) (hD : d < D) (hz : side m (x + d • v) = 0) :
    fraction m x (x + D • v) = d / D ∧ contact m x (x + D • v) = x + d • v := by
  rw [stepSide] at hz
  have hn : slope m v ≠ 0 := by
    intro h
    rw [h,mul_zero,add_zero] at hz
    exact hx hz
  have hpos := lt_trans hd hD
  have hs : slope m (D • v) = D * slope m v := by simp [slope]; ring
  have ht : fraction m x (x + D • v) = d / D := by
    rw [fraction,add_sub_cancel_left,hs,div_eq_iff (mul_ne_zero hpos.ne' hn),
      ← mul_assoc,div_mul_cancel₀ _ hpos.ne']
    linarith
  exact ⟨ht,by rw [contact,ht,add_sub_cancel_left,smul_smul,div_mul_cancel₀ _ hpos.ne']⟩

private theorem law (ms : List Mirror) (t : Pt) (w : List Mirror) (s v : Pt) :
    follows ms t w s v ↔ test ms t w s ∧ ∃ D : ℝ, 0 < D ∧ imageOf t w = s + D • v := by
  induction w generalizing s v with
  | nil => simp [follows,test,imageOf,and_assoc]
  | cons m w ih =>
    rw [follows,test,imageOf]
    constructor
    · rintro ⟨hm,hx,z,d,hd,hz,insideZ,clearZ,hw⟩
      obtain ⟨rest,D,hD,he⟩ := (ih z (bounce m v)).mp hw
      have image : reflect m (imageOf t w) = s + (d+D) • v := by
        rw [he,← unfoldStep m insideZ.1,invol,hz,add_smul,add_assoc]
      obtain ⟨hfrac,hpoint⟩ := firstContact m s v d (d+D) hx hd (by linarith)
        (by rw [← hz]; exact insideZ.1)
      rw [image,hfrac,hpoint,← hz]
      exact ⟨⟨hm,hx,div_pos hd (add_pos hd hD),(div_lt_one (add_pos hd hD)).mpr
        (by linarith),insideZ,clearZ,rest⟩,d+D,add_pos hd hD,rfl⟩
    · rintro ⟨⟨hm,hx,hlo,hhi,insideZ,clearZ,rest⟩,D,hD,he⟩
      let y := reflect m (imageOf t w)
      let z := contact m s y
      let d := fraction m s y * D
      have hz : z = s + d • v := by
        change s + fraction m s y • (y-s) = _
        have hy : y-s = D • v := by unfold y; rw [he,add_sub_cancel_left]
        rw [hy,smul_smul]
      have hd : d < D := mul_lt_of_lt_one_left hD hhi
      refine ⟨hm,hx,z,d,mul_pos hlo hD,hz,insideZ,clearZ,(ih _ _).mpr
        ⟨rest,D-d,sub_pos.mpr hd,?_⟩⟩
      have htail : z + (D-d) • v = reflect m (imageOf t w) := by
        rw [hz,he,add_assoc,← add_smul,add_sub_cancel]
      calc
        imageOf t w = reflect m (reflect m (imageOf t w)) := (invol _ _).symm
        _ = reflect m (z + (D-d) • v) := congrArg (reflect m) htail.symm
        _ = _ := unfoldStep m insideZ.1 v (D-d)

private theorem lengthBound {ms w : List Mirror} {k : Nat} (h : w ∈ words ms k) :
    w.length ≤ k := by
  induction k generalizing w with
  | zero =>
    simp [words] at h
    simp [h]
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    obtain ⟨m,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    exact Nat.succ_le_succ (ih hu)

private theorem covered {ms w : List Mirror} {s t v : Pt} {k : Nat}
    (h : follows ms t w s v) (hk : w.length ≤ k) : w ∈ words ms k := by
  induction k generalizing w s v with
  | zero => simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hk),words]
  | succ k ih =>
    cases w with
    | nil => exact List.mem_cons.mpr (.inl rfl)
    | cons m u =>
      obtain ⟨hm,_,z,d,_,_,_,_,hw⟩ := h
      exact List.mem_cons.mpr (.inr (List.mem_flatMap.mpr
        ⟨m,hm,List.mem_map.mpr ⟨u,ih hw (Nat.le_of_succ_le_succ hk),rfl⟩⟩))

private theorem old : boundedTest := by
  intro ms s t w
  refine ⟨law ms t w s,⟨?_,?_⟩,?_⟩
  · intro h
    exact ⟨imageOf t w-s,(law _ _ _ _ _).mpr ⟨h,1,zero_lt_one,by rw [one_smul,add_sub_cancel]⟩⟩
  · rintro ⟨v,h⟩
    exact ((law _ _ _ _ _).mp h).1
  · intro k
    constructor
    · rintro ⟨u,hu,h⟩
      exact ⟨u,imageOf t u-s,lengthBound hu,(law _ _ _ _ _).mpr
        ⟨h,1,zero_lt_one,by rw [one_smul,add_sub_cancel]⟩⟩
    · rintro ⟨u,v,hk,h⟩
      exact ⟨u,covered h hk,((law _ _ _ _ _).mp h).1⟩

private theorem H4 (n : Nat) : 4 ≤ height n := by
  unfold height
  linarith [Nat.cast_nonneg (α:=ℝ) n]

private theorem atWall (n : Nat) (a : ℝ) (x : Pt) :
    inside (wall n a) x ↔ x.1 = a ∧ 0 < x.2 ∧ x.2 < height n := by
  have p : 0 < height n := by linarith [H4 n]
  simp [inside,wall,along,side,slope,p.ne',sub_eq_zero,mul_pos_iff_of_pos_left p,
    mul_lt_mul_iff_right₀ p]

private theorem atGate (x : Pt) : inside gate x ↔ x.2 = 1 ∧ 1 < x.1 ∧ x.1 < 3 := by
  simp [inside,gate,side,slope,along]
  constructor <;> intro h <;> refine ⟨?_,?_,?_⟩ <;> linarith

private theorem turns (n : Nat) (a : ℝ) (v : Pt) :
    bounce (wall n a) v = (-v.1,v.2) := by
  have p : 0 < height n := by linarith [H4 n]
  ext <;> simp [wall,bounce,slope,normal]
  field_simp
  ring

private theorem flips (v : Pt) : bounce gate v = (v.1,-v.2) := by
  ext <;> norm_num [gate,bounce,slope,normal]
  ring

private theorem trapped {n : Nat} {s v : Pt} {w : List Mirror}
    (h : follows (corridor n) (target n) w s v) (sy : s.2 ≤ 1) (vy : v.2 ≤ 0) : False := by
  induction w generalizing s v with
  | nil =>
    obtain ⟨_,_,d,dp,e⟩ := h
    have g := congrArg Prod.snd e
    simp [target] at g
    nlinarith [H4 n]
  | cons m w ih =>
    obtain ⟨hm,hx,z,d,dp,e,hz,_,tail⟩ := h
    have g := congrArg Prod.snd e
    simp at g
    have zy : z.2 ≤ 1 := by nlinarith
    simp only [corridor,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · rw [turns] at tail
      exact ih tail zy vy
    · rw [turns] at tail
      exact ih tail zy vy
    · have h1 := ((atGate z).mp hz).1
      have es : s.2 = 1 := by nlinarith
      exact hx (by simp [side,gate,slope,es])

private theorem gateFirst {n : Nat} {w : List Mirror} {v z : Pt} {d : ℝ}
    (dp : 0 < d) (e : z = ((2,0) : Pt) + d • v) (hz : inside gate z)
    (tail : follows (corridor n) (target n) w z (bounce gate v)) : False := by
  have zy := ((atGate z).mp hz).1
  have g := congrArg Prod.snd e
  simp at g
  rw [flips] at tail
  exact trapped tail zy.le (neg_nonpos.mpr (by nlinarith))

private theorem bypass {z v : Pt} {d : ℝ} (dp : 0 < d)
    (e : z = ((2,0) : Pt) + d • v) (zp : 0 < z.2)
    (far : 1 < z.2 ∨ 1 ≤ |z.1-2|) (h : ¬ obstructs gate (2,0) z) :
    |v.2| ≤ |v.1| := by
  have ex := congrArg Prod.fst e
  have ey := congrArg Prod.snd e
  simp at ex ey
  by_contra! sl
  have vp : 0 < v.2 := pos_of_mul_pos_right (ey ▸ zp : 0 < d*v.2) dp.le
  rw [abs_of_pos vp] at sl
  have close : |z.1-2| < z.2 := by
    rw [ex,add_sub_cancel_left,ey,abs_mul,abs_of_pos dp]
    exact mul_lt_mul_of_pos_left sl dp
  have big : 1 < z.2 := far.elim id (fun e => e.trans_lt close)
  apply h
  have f : fraction gate (2,0) z = 1/z.2 := by
    simp [fraction,side,gate,slope]
    field_simp
  have ns : slope gate (z-((2,0):Pt)) ≠ 0 := by simp [gate,slope,zp.ne']
  rw [obstructs,if_neg ns,f]
  refine ⟨div_pos zero_lt_one zp,(div_lt_one zp).mpr big,?_⟩
  rw [atGate,contact,f]
  have dy := one_div_mul_cancel zp.ne'
  have u := (abs_lt.mp close)
  have lo := (lt_div_iff₀ zp).mpr (show (-1:ℝ)*z.2 < z.1-2 by linarith)
  have hi := (div_lt_iff₀ zp).mpr (show z.1-2 < 1*z.2 by linarith)
  change 0+1/z.2*(z.2-0)=1 ∧ 1 < 2+1/z.2*(z.1-2) ∧ 2+1/z.2*(z.1-2)<3
  rw [zero_add,sub_zero,dy]
  rw [show 1/z.2*(z.1-2) = (z.1-2)/z.2 by ring]
  exact ⟨rfl,by linarith,by linarith⟩

private theorem speed {n : Nat} {w : List Mirror} {v : Pt}
    (h : follows (corridor n) (target n) w (2,0) v) : |v.2| ≤ |v.1| := by
  have g : gate ∈ corridor n := by simp [corridor]
  cases w with
  | nil =>
    obtain ⟨_,free,d,dp,e⟩ := h
    have big : 1 < (target n).2 := by change 1 < height n; linarith [H4 n]
    exact bypass dp e (by linarith) (.inl big) (free _ g)
  | cons m w =>
    obtain ⟨hm,_,z,d,dp,e,hz,free,tail⟩ := h
    simp only [corridor,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl
    · obtain ⟨hx,hy,_⟩ := (atWall _ _ _).mp hz
      exact bypass dp e hy (.inr (by rw [hx]; norm_num)) (free _ g)
    · obtain ⟨hx,hy,_⟩ := (atWall _ _ _).mp hz
      exact bypass dp e hy (.inr (by rw [hx]; norm_num)) (free _ g)
    · exact False.elim (gateFirst dp e hz tail)

private theorem moveBound {s v z : Pt} {d : ℝ} (dp : 0 < d) (e : z = s+d • v)
    (fast : |v.2| ≤ |v.1|) : z.2 - s.2 ≤ |z.1-2|+|s.1-2| := by
  have g := mul_le_mul_of_nonneg_left fast dp.le
  have le : |z.2-s.2| ≤ |z.1-s.1| := by
    rw [e]
    simp [abs_mul,abs_of_pos dp,g]
  apply (le_abs_self _).trans (le.trans _)
  rw [show z.1-s.1 = (z.1-2) + -(s.1-2) by ring]
  exact (abs_add_le _ _).trans (by rw [abs_neg])

private theorem travel {n : Nat} {w : List Mirror} {s v : Pt}
    (h : follows (corridor n) (target n) w s v) (fast : |v.2| ≤ |v.1|) :
    height n - s.2 ≤ 4*(w.length : ℝ) + |s.1-2| := by
  induction w generalizing s v with
  | nil =>
    obtain ⟨_,_,d,dp,e⟩ := h
    simpa [target] using moveBound dp e fast
  | cons m w ih =>
    obtain ⟨hm,_,z,d,dp,e,hz,_,tail⟩ := h
    have aux : |z.1-2| ≤ 2 ∧ |(bounce m v).2| ≤ |(bounce m v).1| := by
      simp only [corridor,List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl
      · rw [turns,((atWall _ _ _).mp hz).1]
        norm_num [fast]
      · rw [turns,((atWall _ _ _).mp hz).1]
        norm_num [fast]
      · rw [flips]
        have := (atGate _).mp hz
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,by simpa using fast⟩
    rw [List.length_cons,Nat.cast_succ]
    linarith [moveBound dp e fast,ih tail aux.2,aux.1]

private theorem clear {n : Nat} {x y : Pt} (x0 : 0 ≤ x.1) (x4 : x.1 ≤ 4)
    (y0 : 0 ≤ y.1) (y4 : y.1 ≤ 4) (ne : y.1 ≠ x.1) (rise : x.2 < y.2)
    (avoid : ∀ t : ℝ, 0 < t → t < 1 → x.2+t*(y.2-x.2) = 1 →
      ¬ (1 < x.1+t*(y.1-x.1) ∧ x.1+t*(y.1-x.1) < 3)) :
    freeLeg (corridor n) x y := by
  intro m hm
  simp only [corridor,List.mem_cons,List.not_mem_nil,or_false] at hm
  have ns : slope m (y-x) ≠ 0 := by
    have hp : height n ≠ 0 := by linarith [H4 n]
    rcases hm with rfl|rfl|rfl <;> simp [wall,slope,gate,hp,sub_ne_zero.mpr ne,sub_ne_zero.mpr rise.ne']
  rw [obstructs,if_neg ns]
  rintro ⟨p,q,h⟩
  let t := fraction m x y
  have mid : 0 < (contact m x y).1 ∧ (contact m x y).1 < 4 := by
    change 0 < x.1+t*(y.1-x.1) ∧ x.1+t*(y.1-x.1) < 4
    change 0 < t at p
    change t < 1 at q
    rcases ne.lt_or_gt with e|e
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  rcases hm with rfl|rfl|rfl
  · have := ((atWall _ _ _).mp h).1
    exact mid.1.ne' this
  · have := ((atWall _ _ _).mp h).1
    exact mid.2.ne this
  · have e := (atGate _).mp h
    exact avoid _ p q e.1 e.2

private theorem above {n : Nat} {x y : Pt} (x0 : 0 ≤ x.1) (x4 : x.1 ≤ 4)
    (y0 : 0 ≤ y.1) (y4 : y.1 ≤ 4) (ne : y.1 ≠ x.1) (rise : x.2 < y.2)
    (hi : 1 < x.2) : freeLeg (corridor n) x y := by
  apply clear x0 x4 y0 y4 ne rise
  intro t p _ e
  nlinarith [mul_pos p (sub_pos.mpr rise)]

private theorem zigzag (n j : Nat) (x a : ℝ) (hx : x = 0 ∨ x = 4) (ha : 1 < a)
    (eq : a + 4*(j:ℝ) + 2 = height n) :
    ∃ w : List Mirror, w.length = j ∧
      follows (corridor n) (target n) w (x,a) (1-x/2,1) := by
  induction j generalizing x a with
  | zero =>
    norm_num at eq
    refine ⟨[],rfl,?_,?_,2,by norm_num,?_⟩
    · intro e
      have := congrArg Prod.snd e
      simp only [target] at this
      linarith
    · apply above
      all_goals simp only [target]
      all_goals rcases hx with rfl|rfl <;> norm_num <;> linarith
    · ext <;> simp [target] <;> linarith
  | succ j ih =>
    rw [Nat.cast_succ] at eq
    have hu : a+4 < height n := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have hn : 4-x = 0 ∨ 4-x = 4 := by rcases hx with rfl|rfl <;> norm_num
    obtain ⟨w,hw,follow⟩ := ih (4-x) (a+4) hn (by linarith) (by linarith)
    refine ⟨wall n (4-x) :: w,by rw [List.length_cons,hw],?_,?_,(4-x,a+4),4,by norm_num,?_,?_,?_,?_⟩
    · rcases hn with h|h <;> simp [corridor,h]
    · have hp : height n ≠ 0 := by linarith [H4 n]
      rcases hx with rfl|rfl <;> norm_num [wall,side,slope,hp]
    · ext <;> simp
      ring
    · exact (atWall _ _ _).mpr ⟨rfl,by dsimp; linarith,hu⟩
    · apply above
      all_goals dsimp only
      all_goals rcases hx with rfl|rfl <;> norm_num <;> linarith
    · rw [turns]
      have h : -(1-x/2) = 1-(4-x)/2 := by ring
      rw [h]
      exact follow

private theorem witness (n : Nat) : ∃ w : List Mirror, w.length = n+1 ∧
    follows (corridor n) (target n) w (2,0) (1,1) := by
  obtain ⟨w,hw,t⟩ := zigzag n n 4 2 (.inr rfl) (by norm_num) (by unfold height; ring)
  refine ⟨wall n 4 :: w,by rw [List.length_cons,hw],by simp [corridor],?_,
    (4,2),2,by norm_num,?_,?_,?_,?_⟩
  · have hp : height n ≠ 0 := by linarith [H4 n]
    norm_num [side,wall,slope,hp]
  · ext <;> norm_num
  · exact (atWall _ _ _).mpr ⟨rfl,by norm_num,by dsimp; linarith [H4 n]⟩
  · apply clear <;> norm_num
    intro t _ _ eq bad
    linarith
  · rw [turns]
    norm_num at t ⊢
    exact t

private theorem prev : prior := by
  refine ⟨old,?_⟩
  intro n k
  rw [(old (corridor n) (2,0) (target n) []).2.2 k]
  constructor
  · rintro ⟨w,v,hk,h⟩
    have g := travel h (speed h)
    simp [height] at g
    have le : (n:ℝ)+1 ≤ (w.length : ℝ) := by linarith
    exact Nat.le_trans (by exact_mod_cast le) hk
  · intro hk
    obtain ⟨w,hw,h⟩ := witness n
    exact ⟨w,(1,1),hw.le.trans hk,h⟩

variable {ms : List Mirror} {M B : Nat} {F : List (Nat × Nat)} {ok : ℝ → Prop}
private theorem vertX {m : Mirror} {x : Pt} (h : vertical m) (t : inside m x) :
    x.1 = m.base.1 := by
  have g := t.1
  simpa [side,slope,h.1,h.2.1,sub_eq_zero] using g

private theorem turnV {m : Mirror} (h : vertical m) (v : Pt) :
    bounce m v = (-v.1,v.2) := by
  have nz := h.2.1
  ext <;> simp [bounce,slope,normal,h.1]
  field_simp
  ring

private theorem down {H : ℝ} (big : 1 < H) (L : layout ms ok)
    {s v : Pt} {w : List Mirror} (h : follows ms (2,H) w s v)
    (sy : s.2 ≤ 1) (vy : v.2 ≤ 0) : False := by
  induction w generalizing s v with
  | nil =>
    obtain ⟨_,_,d,dp,e⟩ := h
    have g := congrArg Prod.snd e
    simp at g
    nlinarith
  | cons m w ih =>
    obtain ⟨hm,hx,z,d,dp,e,hz,_,tail⟩ := h
    have g := congrArg Prod.snd e
    simp at g
    have zy : z.2 ≤ 1 := by nlinarith
    rcases L.2.1 _ hm with rfl|vm
    · have h1 := ((atGate z).mp hz).1
      have es : s.2 = 1 := by nlinarith
      exact hx (by simp [side,gate,slope,es])
    · rw [turnV vm] at tail
      exact ih tail zy vy

private theorem upward {H : ℝ} (big : 1 < H) (L : layout ms ok)
    {m : Mirror} {w : List Mirror} {z v : Pt} (vy : 0 < v.2)
    (hm : m ∈ ms) (hz : inside m z)
    (tail : follows ms (2,H) w z (bounce m v)) : vertical m := by
  rcases L.2.1 _ hm with rfl|h
  · rw [flips] at tail
    exact (down big L tail ((atGate _).mp hz).1.le (neg_nonpos.mpr vy.le)).elim
  · exact h

private theorem distance {H : ℝ} (big : 1 < H) (L : layout ms ok)
    {w : List Mirror} {s v : Pt} (h : follows ms (2,H) w s v)
    (sx : s.1 = 0 ∨ s.1 = 4 ∨ s.1 = 2) (vy : 0 < v.2) :
    (H-s.2)*|v.1| = (4*(w.length:ℝ)+|s.1-2|)*v.2 ∧
    ∀ i : Nat, i < w.length → ∃ a : ℝ, ok a ∧
      (H-a)*|v.1| = (4*(i:ℝ)+2)*v.2 := by
  induction w generalizing s v with
  | nil =>
    obtain ⟨_,_,d,dp,e⟩ := h
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    simp at x y
    have z : |s.1-2| = d*|v.1| := by
      rw [abs_sub_comm,show 2-s.1=d*v.1 by linarith,abs_mul,abs_of_pos dp]
    simp [z]
    rw [show H-s.2=d*v.2 by linarith]
    ring
  | cons m w ih =>
    obtain ⟨hm,hx,z,d,dp,e,hz,_,tail⟩ := h
    have vm := upward big L vy hm hz tail
    have ex := vertX vm hz
    have zx : z.1 = 0 ∨ z.1 = 4 := ex ▸ vm.2.2
    have ne : s.1 ≠ z.1 := by
      intro eq
      apply hx
      simp [side,slope,vm.1,eq,ex]
    rw [turnV vm] at tail
    obtain ⟨total,rest⟩ := ih tail (by tauto) vy
    simp only [abs_neg] at total rest
    have z2 : |z.1-2| = 2 := by rcases zx with i|i <;> norm_num [i]
    rw [z2] at total
    have x := congrArg Prod.fst e
    have y := congrArg Prod.snd e
    simp at x y
    have eq : d*|v.1| = 2+|s.1-2| := by
      rw [← abs_of_pos dp,← abs_mul,← show z.1-s.1=d*v.1 by linarith]
      rcases sx with i|i|i <;> rcases zx with j|j <;> simp [i,j] at ne <;> norm_num [i,j]
    rw [List.length_cons,Nat.cast_succ]
    constructor
    · rw [y] at total
      linarith only [total,congrArg (fun z => z*v.2) eq]
    · intro i hi
      by_cases q : i < w.length
      · exact rest i q
      have r : i = w.length := by omega
      exact ⟨z.2,(L.2.2 _ _ zx).mpr ⟨m,hm,vm,hz⟩,r.symm ▸ total⟩

private theorem clearL (L : layout ms ok) {x y : Pt} (x0 : 0 ≤ x.1) (x4 : x.1 ≤ 4)
    (y0 : 0 ≤ y.1) (y4 : y.1 ≤ 4) (ne : y.1 ≠ x.1) (rise : x.2 < y.2)
    (avoid : ∀ t : ℝ, 0 < t → t < 1 → x.2+t*(y.2-x.2) = 1 →
      ¬ (1 < x.1+t*(y.1-x.1) ∧ x.1+t*(y.1-x.1) < 3)) :
    freeLeg ms x y := by
  intro m hm
  have ns : slope m (y-x) ≠ 0 := by
    rcases L.2.1 m hm with rfl|vm
    · simp [gate,slope,sub_ne_zero.mpr rise.ne']
    · simp [slope,vm.1,vm.2.1,sub_ne_zero.mpr ne]
  rw [obstructs,if_neg ns]
  rintro ⟨p,q,h⟩
  let t := fraction m x y
  have mid : 0 < (contact m x y).1 ∧ (contact m x y).1 < 4 := by
    change 0 < x.1+t*(y.1-x.1) ∧ x.1+t*(y.1-x.1) < 4
    change 0 < t at p
    change t < 1 at q
    rcases ne.lt_or_gt with e|e
    · constructor <;> nlinarith
    · constructor <;> nlinarith
  rcases L.2.1 _ hm with rfl|vm
  · have e := (atGate _).mp h
    exact avoid _ p q e.1 e.2
  · rw [vertX vm h] at mid
    rcases vm.2.2 with i|i <;> linarith

private theorem aboveL (L : layout ms ok) {x y : Pt} (x0 : 0 ≤ x.1) (x4 : x.1 ≤ 4)
    (y0 : 0 ≤ y.1) (y4 : y.1 ≤ 4) (ne : y.1 ≠ x.1) (rise : x.2 < y.2)
    (hi : 1 < x.2) : freeLeg ms x y := by
  apply clearL L x0 x4 y0 y4 ne rise
  intro t p _ e
  nlinarith [mul_pos p (sub_pos.mpr rise)]

private theorem buildTail {H q : ℝ} (L : layout ms ok) (hp : 0 < q)
    (j : Nat) (x a : ℝ) (hx : x = 0 ∨ x = 4) (ha : 1 < a)
    (eq : a + (4*(j:ℝ)+2)*q = H)
    (hits : ∀ i : Nat, i < j → ok (H-(4*(i:ℝ)+2)*q)) :
    ∃ w : List Mirror, follows ms (2,H) w (x,a) (1-x/2,q) := by
  induction j generalizing x a with
  | zero =>
    norm_num at eq
    refine ⟨[],?_,?_,2,by norm_num,?_⟩
    · intro e
      have := congrArg Prod.snd e
      dsimp at this
      linarith
    · apply aboveL L
      all_goals dsimp only
      all_goals rcases hx with rfl|rfl <;> norm_num <;> linarith
    · ext <;> simp <;> linarith
  | succ j ih =>
    rw [Nat.cast_succ] at eq
    have hn : 4-x = 0 ∨ 4-x = 4 := by rcases hx with rfl|rfl <;> norm_num
    have h := hits j (by omega)
    rw [show H-(4*(j:ℝ)+2)*q = a+4*q by linarith] at h
    obtain ⟨m,hm,vm,insideM⟩ := (L.2.2 _ _ hn).mp h
    have bx : 4-x = m.base.1 := vertX vm insideM
    obtain ⟨w,follow⟩ := ih (4-x) (a+4*q) hn (by linarith) (by linarith)
      (fun i hi => hits _ (by omega))
    refine ⟨m :: w,hm,?_,(4-x,a+4*q),4,by norm_num,?_,insideM,?_,?_⟩
    · rw [side,slope,vm.1]
      simp only [zero_mul,zero_sub,Prod.fst_sub,← bx,neg_ne_zero,mul_ne_zero_iff]
      rcases hx with rfl|rfl <;> norm_num [vm.2.1]
    · ext <;> simp <;> ring
    · apply aboveL L
      all_goals dsimp only
      all_goals rcases hx with rfl|rfl <;> norm_num <;> linarith
    · rw [turnV vm]
      rw [show -(1-x/2) = 1-(4-x)/2 by ring]
      exact follow

private theorem buildPath {H q : ℝ} (L : layout ms ok) (hp : 0 < q) (hq : q ≤ 1)
    (h2 : 1 < 2*q) (m : Nat) (mp : 0 < m) (eq : (4*(m:ℝ))*q = H)
    (hits : ∀ i : Nat, i < m → ok (H-(4*(i:ℝ)+2)*q)) :
    ∃ w v, follows ms (2,H) w (2,0) v := by
  cases m with
  | zero => omega
  | succ j =>
    rw [Nat.cast_succ] at eq
    have h := hits j (by omega)
    rw [show H-(4*(j:ℝ)+2)*q = 2*q by linarith] at h
    obtain ⟨m,hm,vm,insideM⟩ := (L.2.2 4 _ (.inr rfl)).mp h
    have bx : 4 = m.base.1 := vertX vm insideM
    obtain ⟨w,follow⟩ := buildTail (H:=H) L hp j 4 (2*q) (.inr rfl) h2 (by linarith)
      (fun i hi => hits _ (by omega))
    refine ⟨m::w,(1,q),hm,?_,(4,2*q),2,by norm_num,?_,insideM,?_,?_⟩
    · norm_num [side,slope,vm.1,vm.2.1,← bx]
    · ext <;> norm_num
    · apply clearL L <;> norm_num
      · exact hp
      intro t ht _ e bad
      nlinarith
    · rw [turnV vm]
      norm_num at follow ⊢
      exact follow

private theorem holeTest {p r m i : Nat} {q : ℝ} (pos : 0 < M) (lo : M ≤ m)
    (hi : m < B) (big : 2*B < 3*M) (rr : r < p) (gap : 4*(B-M)*p < M)
    (eq : (m:ℝ)*q = M) :
    hole M p r (4*(M:ℝ)-(4*(i:ℝ)+2)*q) ↔ p*i+r = m := by
  have P : 0 < (M:ℝ) := by exact_mod_cast pos
  have a : (M:ℝ) ≤ m := by exact_mod_cast lo
  have b : (m:ℝ) < B := by exact_mod_cast hi
  have c : 2*(B:ℝ) < 3*M := by exact_mod_cast big
  have d : (r:ℝ) < p := by exact_mod_cast rr
  have e : 4*((B:ℝ)-M)*p < M := by
    rw [← Nat.cast_sub (by omega : M ≤ B)]
    exact_mod_cast gap
  have mp : 0 < (m:ℝ) := P.trans_le a
  have l : -(M:ℝ) < 4*((m:ℝ)-M)*(p-2*(r:ℝ)) ∧
        4*((m:ℝ)-M)*(p-2*(r:ℝ)) < M := by
    constructor <;> nlinarith [Nat.cast_nonneg (α:=ℝ) r, Nat.cast_nonneg (α:=ℝ) p]
  unfold hole
  rw [abs_le]
  have scale : (m:ℝ) * (4*(p:ℝ)*(4*(M:ℝ)-(4*M-(4*(i:ℝ)+2)*q)) -
      4*(4*M + 2*((p:ℝ)-2*r))) =
      16*(M:ℝ)*((p:ℝ)*i+r-m) - 8*((m:ℝ)-M)*(p-2*(r:ℝ)) := by
    have z := congrArg (fun x : ℝ => (4*(p:ℝ)*(4*(i:ℝ)+2))*x) eq
    linarith only [z]
  refine Iff.trans (and_congr (mul_le_mul_iff_right₀ mp).symm (mul_le_mul_iff_right₀ mp).symm) ?_
  rw [scale]
  constructor
  · intro h
    rcases lt_trichotomy (p*i+r) m with lt|eq'|gt
    · have h1 : (p:ℝ)*i+r+1 ≤ m := by exact_mod_cast (show p*i+r+1 ≤ m by omega)
      nlinarith
    · exact eq'
    · have h1 : (m:ℝ)+1 ≤ (p:ℝ)*i+r := by exact_mod_cast (show m+1 ≤ p*i+r by omega)
      nlinarith
  · intro h
    have u : (p:ℝ)*i+r = m := by exact_mod_cast h
    rw [u,sub_self,mul_zero]
    constructor <;> linarith

private theorem solutionGap : gapReduction := by
  intro M B F ms pos ord big valid L
  have P : 0 < (M:ℝ) := by exact_mod_cast pos
  have P1 : 1 ≤ (M:ℝ) := by exact_mod_cast pos
  have H : 1 < 4*(M:ℝ) := by linarith
  constructor
  · rintro ⟨w,v,h⟩
    have vy : 0 < v.2 := lt_of_not_ge (down H L h (by norm_num))
    have fast : v.2 ≤ |v.1| := by
      rw [← abs_of_pos vy]
      cases w with
      | nil =>
        obtain ⟨_,free,d,dp,e⟩ := h
        exact bypass dp e (by dsimp;linarith) (.inl H) (free _ L.1)
      | cons m w =>
        obtain ⟨hm,_,z,d,dp,e,hz,free,tail⟩ := h
        have vm := upward H L vy hm hz tail
        have zp := congrArg Prod.snd e
        simp at zp
        exact bypass dp e (by rw [zp];exact mul_pos dp vy)
          (.inr (by rw [vertX vm hz];rcases vm.2.2 with i|i <;> norm_num [i])) (free _ L.1)
    obtain ⟨total,rest⟩ := distance H L h (by simp) vy
    simp at total
    have vp := vy.trans_le fast
    let m := w.length
    have rel : (M:ℝ)*|v.1| = (m:ℝ)*v.2 := by unfold m;linarith
    have lo : M ≤ m := by
      have u : (M:ℝ) ≤ m := (mul_le_mul_iff_left₀ vy).mp (by nlinarith)
      exact_mod_cast u
    let q := v.2 / |v.1|
    have qp : 0 < q := div_pos vy vp
    have eq : (m:ℝ)*q = M := by
      unfold q
      rw [← mul_div_assoc,div_eq_iff vp.ne']
      exact rel.symm
    have hits (i : Nat) (hi : i < m) : openWall M B F (4*(M:ℝ)-(4*(i:ℝ)+2)*q) := by
      obtain ⟨a,ok',ha⟩ := rest i hi
      have r : 4*(M:ℝ)-a = (4*(i:ℝ)+2)*q := by
        unfold q
        rw [← mul_div_assoc,eq_div_iff vp.ne']
        exact ha
      rwa [← r,sub_sub_cancel]
    have hi : m < B := by
      have z := (hits 0 (by omega)).2.1
      norm_num at z
      have r : (m:ℝ) < B := (mul_lt_mul_iff_left₀ qp).mp (by linarith)
      exact_mod_cast r
    refine ⟨m,lo,hi,?_⟩
    rintro ⟨p,r⟩ hd mod
    obtain ⟨pp,rr,gap⟩ := valid (p,r) hd
    change 1 < p at pp
    change r < p at rr
    change 4*(B-M)*p < M at gap
    change m % p = r at mod
    have div : m / p < m := by
      exact Nat.div_lt_self (by omega) pp
    apply (hits (m / p) div).2.2 (p,r) hd
    apply (holeTest pos lo hi big rr gap eq).mpr
    rw [← mod, Nat.add_comm, Nat.mod_add_div]
  · rintro ⟨m,lo,hi,avoid⟩
    have mp : 0 < m := by omega
    have p : 0 < (m:ℝ) := by exact_mod_cast mp
    have l : (M:ℝ) ≤ m := by exact_mod_cast lo
    have b : (m:ℝ) < B := by exact_mod_cast hi
    have c : 2*(B:ℝ) < 3*M := by exact_mod_cast big
    let q := (M:ℝ)/m
    have qp : 0 < q := div_pos P p
    have eq : (m:ℝ)*q = M := mul_div_cancel₀ _ p.ne'
    have hq : q ≤ 1 := (div_le_one p).mpr l
    have h2 : 1 < 2*q := by
      unfold q
      rw [← mul_div_assoc,lt_div_iff₀ p]
      linarith
    apply buildPath L qp hq h2 m mp (by linarith)
    intro i hi'
    have u : (i:ℝ)+1 ≤ m := by exact_mod_cast (show i+1 ≤ m by omega)
    refine ⟨by nlinarith,by nlinarith [Nat.cast_nonneg (α:=ℝ) i,mul_pos qp (p.trans b)],?_⟩
    rintro ⟨d,r⟩ hd gap
    obtain ⟨dp,rr,small⟩ := valid (d,r) hd
    change r < d at rr
    have e := (holeTest (i:=i) pos lo hi big rr small eq).mp gap
    apply avoid _ hd
    change m % d = r
    rw [← e,Nat.mul_add_mod,Nat.mod_eq_of_lt rr]

end OMA.S_mo_198084
open OMA.S_mo_198084
theorem OMA.solution : type_of% @OMA.S_mo_198084.main := by
  exact ⟨prev,solutionGap⟩
