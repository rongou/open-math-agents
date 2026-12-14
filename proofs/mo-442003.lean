import OMAStatements.S_mo_442003

open OMA.S_mo_442003

private theorem scDist (p q a b : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (he : p-q = (r:ℂ)*(a-b)) : dist p q = r*dist a b := by
  simp only [dist_eq_norm,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]

private theorem leftMix (a b : ℂ) (t : ℝ) (ht : 0 ≤ t) : dist a (mix a b t) = t*dist a b :=
  scDist _ _ _ _ _ ht (by unfold mix; ring)

private theorem rightMix (a b : ℂ) (t : ℝ) (ht : t ≤ 1) : dist b (mix a b t) = (1-t)*dist a b := by
  rw [dist_comm a b]
  exact scDist _ _ _ _ _ (by linarith) (by unfold mix; push_cast; ring)

private theorem mixBound (a b c : ℂ) (t D : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (ha : dist a c ≤ D) (hb : dist b c ≤ D) : dist (mix a b t) c ≤ D := by
  rw [dist_eq_norm]
  rw [show mix a b t-c=((1-t:ℝ):ℂ)*(a-c)+(t:ℂ)*(b-c) by unfold mix; push_cast; ring]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg (sub_nonneg.mpr ht')]
  rw [← dist_eq_norm,← dist_eq_norm]
  nlinarith only [mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht'),mul_le_mul_of_nonneg_left hb ht]

private theorem leafAC {a b c : ℂ} {D : ℝ} (h : dist a c = D) (hx : dist a b ≤ D) (hy : dist b c ≤ D) :
    Cut D [a,b,c] 1 := by
  have hz : Cut D [c,a,b] 1 := .leaf (by rwa [dist_comm]) (by rwa [dist_comm]) hx
  exact hz.rotate.rotate

private theorem leafBC {a b c : ℂ} {D : ℝ} (h : dist b c = D) (hx : dist a b ≤ D) (hy : dist a c ≤ D) :
    Cut D [a,b,c] 1 :=
  Cut.rotate (.leaf h (by rwa [dist_comm]) (by rwa [dist_comm]))

private theorem twoSorted (a b c : ℂ) (hL : dist a c ≤ dist a b) (hM : dist b c ≤ dist a c)
    (hp : 0 < dist a c) : Cut (dist a c) [a,b,c] 2 := by
  let L := dist a b
  let M := dist a c
  have htri : L ≤ 2*M := by
    have h := dist_triangle a c b
    rw [dist_comm c b] at h
    dsimp [L,M]; linarith
  by_cases eq : L = M
  · apply Cut.rotate
    apply Cut.edge (m:=1) (n:=1) (t:=(1/2:ℝ)) (by norm_num) (by norm_num)
    · apply leafAC (by rw [dist_comm]; exact eq)
      · rw [leftMix _ _ _ (by norm_num)]; nlinarith [(dist_nonneg : 0 ≤ dist b c)]
      · apply mixBound _ _ _ _ _ (by norm_num) (by norm_num) <;> rw [dist_comm]
        · exact eq.le
    · apply leafAC (dist_comm _ _)
      · rw [rightMix _ _ _ (by norm_num)]; nlinarith [(dist_nonneg : 0 ≤ dist b c)]
      · apply mixBound _ _ _ _ _ (by norm_num) (by norm_num) <;> rw [dist_comm]
        · exact eq.le
  · have hlt : M < L := lt_of_le_of_ne hL (Ne.symm eq)
    have hLp : 0 < L := lt_trans hp hlt
    let t := (L-M)/L
    have ht : 0<t := div_pos (sub_pos.mpr hlt) hLp
    have ht' : t<1 := (div_lt_one hLp).mpr (by linarith)
    have ha := leftMix a b t ht.le
    have hb := rightMix a b t ht'.le
    change dist a _ = t*L at ha
    change dist b _ = (1-t)*L at hb
    have htL : t*L = L-M := div_mul_cancel₀ _ hLp.ne'
    have hpc := mixBound a b c t M ht.le ht'.le le_rfl hM
    apply Cut.edge (m:=1) (n:=1) ht ht'
    · apply leafAC rfl _ hpc
      rw [ha,htL]; linarith
    · apply Cut.leaf _ hM hpc
      change dist b _ = M
      linarith

private theorem threeSorted (a b c : ℂ) (hL : dist a c ≤ dist a b) (hM : dist b c ≤ dist a c)
    (hp : 0 < dist a b) : ∃ D, Cut D [a,b,c] 3 := by
  let L := dist a b
  let M := dist a c
  let m := dist b c
  have htri : L ≤ 2*M := by have h := dist_triangle a c b; rw [dist_comm c b] at h; dsimp [L,M]; linarith
  by_cases eq : m = L
  · have hML : M = L := by change m ≤ M at hM; change M ≤ L at hL; linarith
    let o := mix (mix a b (1/2)) c (1/3)
    have ho (v : ℂ) (ha : dist a v ≤ L) (hb : dist b v ≤ L) (hc : dist c v ≤ L) : dist v o ≤ L := by
      rw [dist_comm]
      exact mixBound _ _ _ _ _ (by norm_num) (by norm_num) (mixBound _ _ _ _ _ (by norm_num) (by norm_num) ha hb) hc
    have oa : dist a o ≤ L := ho a (by simp [L]) (by rw [dist_comm]) (by rw [dist_comm]; exact hL)
    have ob : dist b o ≤ L := ho b le_rfl (by simp [L]) (by rw [dist_comm]; exact eq.le)
    have oc : dist c o ≤ L := ho c hL eq.le (by simp [L])
    exact ⟨L,Cut.fan (t:=1/2) (s:=1/3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (.leaf rfl oa ob) (.leaf eq ob oc) (.leaf ((dist_comm _ _).trans hML) oc oa)⟩
  · have hmL : m < L := lt_of_le_of_ne (hM.trans hL) eq
    let x := max (L/2) m
    have xp : 0<x := lt_of_lt_of_le (by dsimp [L]; linarith : 0<L/2) (le_max_left _ _)
    have xL : x<L := max_lt (by dsimp [L]; linarith) hmL
    have xM : x ≤ M := max_le (by linarith) hM
    let t := x/L
    let p := mix a b t
    have ht : 0<t := div_pos xp hp
    have ht' : t<1 := (div_lt_one hp).mpr xL
    have ap : dist a p = x := (leftMix _ _ _ ht.le).trans (div_mul_cancel₀ _ hp.ne')
    have bp : dist b p = L-x := by
      rw [show dist b p = (1-t)*L from rightMix _ _ _ ht'.le,sub_mul,one_mul,div_mul_cancel₀ _ hp.ne']
    have pc : dist p c ≤ M := mixBound _ _ _ _ _ ht.le ht'.le le_rfl hM
    have bx : L-x ≤ x := by have h : L/2 ≤ x := le_max_left _ _; linarith
    have mx : m ≤ x := le_max_right _ _
    have cover : dist b p = x ∨ m = x := by
      rcases le_total m (L/2) with h|h
      · left; rw [bp,show x=L/2 from max_eq_left h]; ring
      · right; exact (max_eq_right h).symm
    by_cases h : dist p c ≤ x
    · refine ⟨x,Cut.edge (m:=2) (n:=1) ht ht' ?_ ?_⟩
      · have hc := twoSorted a c p (ap ▸ xM) (by rw [dist_comm,ap]; exact h) (ap ▸ xp)
        rw [ap] at hc
        exact hc.swap.rotate.rotate
      · rcases cover with he|he
        · exact .leaf he mx h
        · exact leafAC he (bp ▸ bx) h
    · have hpc := le_of_not_ge h
      refine ⟨dist p c,Cut.edge (m:=2) (n:=1) ht ht' ?_ ?_⟩
      · have hc := twoSorted c a p (by rw [dist_comm c p,dist_comm c a]; exact pc)
          (by rw [ap,dist_comm]; exact hpc) (by rw [dist_comm]; exact xp.trans_le hpc)
        rw [dist_comm c p] at hc
        exact hc.rotate.rotate
      · exact leafBC rfl ((bp ▸ bx).trans hpc) (mx.trans hpc)
private theorem stripOne (z u v : ℂ) {D : ℝ} (hu : ‖u‖ = D) (hv : ‖v‖ ≤ D)
    (hd : ‖u-v‖ ≤ D) : Cut D [z,z+u,z+u+v,z+v] 2 := by
  apply Cut.diagonal (m:=1) (n:=1)
  · apply Cut.leaf
    · rw [dist_comm, dist_eq_norm]; simpa using hu
    · rw [dist_comm, dist_eq_norm]; simpa using hv
    · rw [dist_eq_norm,show z+u-(z+v)=u-v by ring]; exact hd
  · apply Cut.leaf
    · rw [dist_eq_norm,show z+u+v-(z+v)=u by ring]; exact hu
    · rw [dist_eq_norm]; simpa using hv
    · rw [dist_comm,dist_eq_norm,show z+u-(z+v)=u-v by ring]; exact hd

private theorem stripStep (z v : ℂ) (k : ℕ) (hk : 0<k) :
    mix z (z+(k:ℂ)*v) (1/(k:ℝ)) = z+v := by
  unfold mix
  push_cast
  have hn : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  field_simp
  ring

private theorem allStrips (u v : ℂ) {D : ℝ} (hu : ‖u‖ = D) (hv : ‖v‖ ≤ D)
    (hd : ‖u-v‖ ≤ D) (k : ℕ) (hk : 0<k) (z : ℂ) :
    Cut D [z,z+u,z+u+(k:ℂ)*v,z+(k:ℂ)*v] (2*k) := by
  induction k generalizing z with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k=0
    · subst k; simpa using stripOne z u v hu hv hd
    · have kp : 0<k := Nat.pos_of_ne_zero hk0
      have hpos : 0<1/((k+1:ℕ):ℝ) := by positivity
      have hlt : 1/((k+1:ℕ):ℝ)<1 := by
        apply (div_lt_one (by positivity)).mpr
        exact_mod_cast (show 1<k+1 by omega)
      have g := stripOne z u v hu hv hd
      have h := ih kp (z+v)
      rw [show z+v+u=z+u+v by ring,
          show z+u+v+(k:ℂ)*v=z+u+((k+1:ℕ):ℂ)*v by push_cast; ring,
          show z+v+(k:ℂ)*v=z+((k+1:ℕ):ℂ)*v by push_cast; ring] at h
      rw [show 2*(k+1)=2+2*k by omega]
      apply Cut.across (m:=2) (n:=2*k) hpos hlt hpos hlt
      · rw [stripStep _ _ _ (by omega),stripStep _ _ _ (by omega)]; exact g
      · rw [stripStep _ _ _ (by omega),stripStep _ _ _ (by omega)]; exact h
private theorem tiled (a b c : ℂ) (hL : dist a c ≤ dist a b) (hM : dist b c ≤ dist a c)
    (hp : 0 < dist a c) (k : ℕ) (hk : 0<k) (odd : Bool) :
    ∃ D, Cut D [a,b,c] (2*k + (if odd then 3 else 2)) := by
  let L := dist a b
  let M := dist a c
  let m := dist b c
  let q := if odd then M else L
  have hq : M ≤ q := by cases odd <;> simp [q,M,L,hL]
  have hq' : q ≤ L := by cases odd <;> simp [q,M,L,hL]
  have qp : 0<q := hp.trans_le hq
  have lp : 0<L := hp.trans_le hL
  let r := q/(L+q)
  let s := L/(L+q)
  have rp : 0<r := div_pos qp (by positivity)
  have sp : 0<s := div_pos lp (by positivity)
  have rs : r+s=1 := by dsimp [r,s]; field_simp; ring
  have rle : r≤ s := div_le_div_of_nonneg_right hq' (by positivity)
  have r1 : r < 1 := by linarith
  have eq : r*L = s*q := by dsimp [r,s]; ring
  let D := r*L
  have sM : s*M ≤ D := by change _ ≤ r*L; rw [eq]; exact mul_le_mul_of_nonneg_left hq sp.le
  have sm : s*m ≤ s*M := mul_le_mul_of_nonneg_left hM sp.le
  let p := mix a b r
  let t := mix c a r
  let v := mix c b r
  let u := (r:ℂ)*(b-a)
  let w := (s:ℂ)*(c-a)
  have rC : (r:ℂ)+(s:ℂ)=1 := by exact_mod_cast rs
  have hs : (s:ℂ)=1-(r:ℂ) := by linear_combination rC
  have hpcoord : p=a+u := by dsimp [p,u,mix]; ring
  have htcoord : t=a+w := by dsimp [t,w,mix]; rw [hs]; ring
  have hvcoord : v=a+u+w := by dsimp [v,u,w,mix]; rw [hs]; ring
  have bpd : dist b p=s*L := by rw [rightMix _ _ _ r1.le,show 1-r=s by linarith]
  have pvd : dist p v=s*M := scDist _ _ a c _ sp.le (by dsimp [p,v,mix]; rw [hs]; ring)
  have bvd : dist b v=s*m := scDist _ _ b c _ sp.le (by dsimp [v,mix]; rw [hs]; ring)
  have tvd : dist t v=D := scDist _ _ a b _ rp.le (by dsimp [t,v,mix]; ring)
  have ctd : dist c t=r*M := (leftMix c a r rp.le).trans (by rw [dist_comm c a])
  have cvd : dist c v=r*m := (leftMix c b r rp.le).trans (by rw [dist_comm c b])
  have corner : Cut D [c,t,v] 1 :=
    leafBC tvd (mul_le_mul_of_nonneg_left hL rp.le |> ctd.trans_le)
      (mul_le_mul_of_nonneg_left (hM.trans hL) rp.le |> cvd.trans_le)
  have uw : ‖u‖ = D := by
    dsimp [u,D,L]; rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos rp,← dist_eq_norm,dist_comm b a]
  have ww : ‖w‖ ≤ D := by
    dsimp [w]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,← dist_eq_norm,dist_comm c a]; exact sM
  have rdiv : r / s ≤ 1 := (div_le_one sp).mpr rle
  have mixd := mixBound a b c (r/s) M (div_nonneg rp.le sp.le) rdiv le_rfl hM
  have subd : ‖u-w‖ ≤ D := by
    have he : u-w=(s:ℂ)*(mix a b (r/s)-c) := by
      dsimp [u,w,mix]; push_cast
      have hne : (s:ℂ) ≠ 0 := by exact_mod_cast sp.ne'
      field_simp
      ring
    rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp,← dist_eq_norm]
    exact (mul_le_mul_of_nonneg_left mixd sp.le).trans sM
  let f : ℝ := 1/(k:ℝ)
  have kR : (1:ℝ)≤k := by exact_mod_cast hk
  have fp : 0≤ f := by dsimp [f]; positivity
  have f1 : f ≤ 1 := (div_le_one (by positivity)).mpr kR
  let e := (f:ℂ)*w
  have ke : (k:ℂ)*e=w := by
    dsimp [e,f]; push_cast
    have kn : (k:ℂ)≠0 := by exact_mod_cast hk.ne'
    field_simp
  have en : ‖e‖≤D := by
    dsimp [e]; rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg fp]
    exact (mul_le_of_le_one_left (norm_nonneg _) f1).trans ww
  have uen : ‖u-e‖≤D := by
    have h := mixBound u (u-w) 0 f D fp f1 (by simpa using uw.le) (by simpa using subd)
    rw [show mix u (u-w) f=u-e by dsimp [mix,e]; ring,dist_zero_right] at h
    exact h
  have rect := allStrips u e uw en uen k hk a
  rw [ke,← hvcoord,← htcoord,← hpcoord] at rect
  have leftB : Cut D [b,p,v] (if odd then 2 else 1) := by
    cases odd with
    | false =>
      have hqL : q=L := rfl
      exact .leaf (bpd.trans (by rw [← hqL,← eq])) (bvd.trans_le (sm.trans sM)) (pvd.trans_le sM)
    | true =>
      have hqM : q=M := rfl
      have h := twoSorted p b v (by rw [pvd,dist_comm p b,bpd]; exact mul_le_mul_of_nonneg_left hL sp.le)
        (by rw [bvd,pvd]; exact sm) (by rw [pvd]; exact mul_pos sp hp)
      rw [pvd,← hqM,← eq] at h
      exact h.swap
  have z := Cut.corner rp r1 rp r1 corner (Cut.snip rp r1 leftB rect)
  exact ⟨D,by convert z using 1 <;> cases odd <;> simp <;> omega⟩
private theorem sortedSolution (a b c : ℂ) (hL : dist a c ≤ dist a b) (hM : dist b c ≤ dist a c)
    (hp : 0 < dist a c) (n : ℕ) (hn : 0<n) : ∃ D, Cut D [a,b,c] n := by
  by_cases h1 : n=1
  · subst n; exact ⟨_,.leaf rfl hL (hM.trans hL)⟩
  by_cases h2 : n=2
  · subst n; exact ⟨_,twoSorted a b c hL hM hp⟩
  by_cases h3 : n=3
  · subst n; exact threeSorted a b c hL hM (hp.trans_le hL)
  by_cases he : n%2=0
  · have hd : n=2*((n-2)/2)+2 := by omega
    nth_rw 1 [hd]
    exact tiled a b c hL hM hp ((n-2)/2) (by omega) false
  · have hd : n=2*((n-3)/2)+3 := by omega
    nth_rw 1 [hd]
    exact tiled a b c hL hM hp ((n-3)/2) (by omega) true

theorem OMA.solution : type_of% @OMA.S_mo_442003.main := by
  intro a b c hn n hp
  have hab : a≠b := by rintro rfl; exact hn (by simp; apply collinear_pair)
  have hac : a≠c := by rintro rfl; exact hn (by simp; apply collinear_pair)
  have hbc : b≠c := by rintro rfl; exact hn (by simp; apply collinear_pair)
  have pab := dist_pos.mpr hab
  have pac := dist_pos.mpr hac
  have pbc := dist_pos.mpr hbc
  have ab := dist_comm a b
  have bc := dist_comm b c
  have ac := dist_comm a c
  rcases le_total (dist a b) (dist a c) with h|h
  · rcases le_total (dist a c) (dist b c) with h'|h'
    · obtain ⟨D,d⟩ := sortedSolution c b a (by linarith) (by linarith) (by linarith) n hp
      exact ⟨D,d.swap.rotate⟩
    · rcases le_total (dist a b) (dist b c) with h''|h''
      · obtain ⟨D,d⟩ := sortedSolution c a b (by linarith) (by linarith) (by linarith) n hp
        exact ⟨D,d.rotate.rotate⟩
      · obtain ⟨D,d⟩ := sortedSolution a c b (by linarith) (by linarith) pab n hp
        exact ⟨D,d.swap.rotate.rotate⟩
  · rcases le_total (dist a b) (dist b c) with h'|h'
    · obtain ⟨D,d⟩ := sortedSolution b c a (by linarith) (by linarith) (by linarith) n hp
      exact ⟨D,d.rotate⟩
    · rcases le_total (dist a c) (dist b c) with h''|h''
      · obtain ⟨D,d⟩ := sortedSolution b a c (by linarith) (by linarith) pbc n hp
        exact ⟨D,d.swap⟩
      · exact sortedSolution a b c h h'' pac n hp
