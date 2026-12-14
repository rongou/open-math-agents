import OMAStatements.S_oeis_a305716

namespace OMA.S_oeis_a305716

abbrev Cube := Fin 8

def sub (u v : Cube) : Bool := (u != v) && ((u.val &&& v.val) == u.val)

abbrev Lab := Cube → ℕ

def Valid (Q : ℕ) (f : Lab) : Prop :=
  (∀ u, 1 ≤ f u ∧ f u ≤ Q) ∧ ∀ u v, sub u v = true → f u < f v

/-- An adjacent-label toggle. A comparable vertex with the other label blocks the change. -/
def bk (i : ℕ) (f : Lab) (u : Cube) : ℕ :=
  if f u = i then
    if ∃ v : Cube, sub u v = true ∧ f v = i+1 then i else i+1
  else if f u = i+1 then
    if ∃ v : Cube, sub v u = true ∧ f v = i then i+1 else i
  else f u

def prom (Q : ℕ) (f : Lab) : Lab :=
  (List.range (Q-1)).foldl (fun g i => bk (i+1) g) f

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

def rk (u : Cube) : ℕ := (![0,1,1,2,1,2,2,3] : Fin 8 → ℕ) u

def edge (u v : Cube) : Prop := sub u v = true ∧ rk v = rk u + 1

instance (u v : Cube) : Decidable (edge u v) := by unfold edge; infer_instance

theorem rk_le : ∀ u : Cube, rk u ≤ 3 := by decide +kernel
theorem sub_rank : ∀ u v : Cube, sub u v = true → rk u < rk v := by decide +kernel
private theorem split_edge : ∀ u v : Cube, sub u v = true → ¬edge u v →
    ∃ w : Cube, edge u w ∧ sub w v = true := by decide +kernel

theorem all_edges (R : Cube → Cube → Prop) (trans : ∀ u v w, R u v → R v w → R u w)
    (step : ∀ u v, edge u v → R u v) (u v : Cube) (h : sub u v = true) : R u v := by
  by_cases huv : edge u v
  · exact step u v huv
  · obtain ⟨w,hw,hv⟩ := split_edge u v h huv
    exact trans u w v (step u w hw) (all_edges R trans step w v hv)
termination_by 3-rk u
decreasing_by have := hw.2; have := rk_le w; omega

theorem label_bounds {Q : ℕ} {f : Lab} (hf : Valid Q f) (u : Cube) :
    rk u + 1 ≤ f u ∧ f u + (3 - rk u) ≤ Q := by
  have chain : ∀ v : Cube, ∃ b c : Cube, edge 0 b ∧ edge b c ∧ edge c 7 ∧
      (v=0 ∧ rk v=0 ∨ v=b ∧ rk v=1 ∨ v=c ∧ rk v=2 ∨ v=7 ∧ rk v=3) := by decide +kernel
  obtain ⟨b,c,hb,hc,hd,h⟩ := chain u
  have H₀ := (hf.1 0).1; have H₇ := (hf.1 7).2
  have H₁ := hf.2 _ _ hb.1; have H₂ := hf.2 _ _ hc.1; have H₃ := hf.2 _ _ hd.1
  rcases h with ⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩|⟨rfl,e⟩ <;> omega

def Profile (H : ℕ) (h : Lab) : Prop :=
  (∀ u, h u ≤ H) ∧ ∀ u v, edge u v → h v ≤ h u

def height (H : ℕ) (f : Lab) (u : Cube) : ℕ := H + rk u + 1 - f u
def label (H : ℕ) (h : Lab) (u : Cube) : ℕ := H + rk u + 1 - h u

theorem height_spec {H : ℕ} {f : Lab} (hf : Valid (H+4) f) :
    Profile H (height H f) ∧ label H (height H f) = f := by
  have bound (u : Cube) := label_bounds hf u
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u; have := bound u; unfold height; omega
  · intro u v he
    have hu := bound u; have hv := bound v; have h := hf.2 u v he.1
    have := he.2; unfold height; omega
  · funext u; have := bound u; have := rk_le u; simp only [label,height]; omega

theorem label_spec {H : ℕ} {h : Lab} (hh : Profile H h) :
    Valid (H+4) (label H h) ∧ height H (label H h) = h := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro u; have := hh.1 u; have := rk_le u; unfold label; omega
  · apply all_edges (fun u v => label H h u < label H h v) (fun _ _ _ => lt_trans)
    intro u v he; have := hh.2 _ _ he; have := he.2; have := hh.1 u; have := hh.1 v
    unfold label; omega
  · funext u; have := hh.1 u; simp only [label,height]; omega

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

private theorem bk_cases (i : ℕ) (f : Lab) (u : Cube) :
    bk i f u = f u ∨ (f u = i ∧ bk i f u = i+1) ∨ (f u=i+1 ∧ bk i f u=i) := by
  unfold bk; split <;> split <;> (first | omega | split <;> omega)

theorem valid_bk {Q i : ℕ} {f : Lab} (hf : Valid Q f) (hi : 1 ≤ i) (hiQ : i < Q) :
    Valid Q (bk i f) := by
  constructor
  · intro u; have := hf.1 u; have := bk_cases i f u; omega
  · intro u v huv
    have h := hf.2 _ _ huv
    have x := bk_cases i f u; have y := bk_cases i f v
    by_cases ha : f u=i ∧ f v=i+1
    · have P : ∃ z, sub u z = true ∧ f z=i+1 := ⟨v,huv,ha.2⟩
      have P' : ∃ z, sub z v = true ∧ f z=i := ⟨u,huv,ha.1⟩
      simp [bk,ha.1,ha.2,P,P']
    · omega

private theorem adj_edge {Q i : ℕ} {f : Lab} (hf : Valid Q f) {u v : Cube}
    (h : sub u v = true) (hu : f u=i) (hv : f v=i+1) : edge u v := by
  by_contra he
  have existsMid : ∀ x y : Cube, sub x y = true → ¬edge x y →
      ∃ z : Cube, sub x z = true ∧ sub z y = true := by decide +kernel
  obtain ⟨z,hz,hz'⟩ := existsMid u v h he
  have := hf.2 _ _ hz; have := hf.2 _ _ hz'; omega

private theorem bk_cut {Q : ℕ} {f : Lab} (hf : Valid Q f) (i : ℕ) (u : Cube) :
    bk i f u ≤ i ↔ f u < i ∨ (∃ v, edge u v ∧ f v ≤ i+1) ∨
      (i < f u ∧ f u ≤ i+1 ∧ ∀ w, edge w u → f w < i) := by
  by_cases hu : f u=i
  · have equiv : (∃ v, sub u v = true ∧ f v=i+1) ↔ (∃ v, edge u v ∧ f v ≤ i+1) := by
      constructor
      · rintro ⟨v,hr,hv⟩; exact ⟨v,adj_edge hf hr hu hv,hv.le⟩
      · rintro ⟨v,hr,hv⟩; have := hf.2 _ _ hr.1; exact ⟨v,hr.1,by omega⟩
    by_cases e : ∃ v, sub u v = true ∧ f v=i+1 <;> simp [bk,hu,e,←equiv]
  by_cases hv : f u=i+1
  · have up : ¬∃ v, edge u v ∧ f v ≤ i+1 := by
      rintro ⟨v,he,hv'⟩; have := hf.2 _ _ he.1; omega
    have eqv : (¬ ∃ w, sub w u = true ∧ f w=i) ↔ ∀ w, edge w u → f w < i := by
      constructor
      · intro hn w he; have ht := hf.2 _ _ he.1
        by_contra! h; exact hn ⟨w,he.1,by omega⟩
      · rintro H ⟨w,hs,hw⟩; have := H w (adj_edge hf hs hw hv); omega
    by_cases e : ∃ w, sub w u = true ∧ f w=i
    · simp [bk,hv,up,e,←eqv]
    · simp [bk,hv,up,e,←eqv]
  by_cases h : f u < i
  · simp [bk,hu,hv,h,h.le]
  · have no : ¬∃ v, edge u v ∧ f v ≤ i+1 := by
      rintro ⟨v,he,hv'⟩; have := hf.2 _ _ he.1; omega
    simp [bk,hu,hv,no]; omega

def partialProm (f : Lab) (j : ℕ) : Lab :=
  (List.range j).foldl (fun g i => bk (i+1) g) f

@[simp] theorem partial_zero (f : Lab) : partialProm f 0=f := rfl
theorem zz2r (f : Lab) (j : ℕ) : partialProm f (j+1)=bk (j+1) (partialProm f j) := by
  simp [partialProm,List.range_succ]

private theorem valid_part {Q : ℕ} {f : Lab} (hf : Valid Q f) {j : ℕ} (hj : j < Q) :
    Valid Q (partialProm f j) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [zz2r]; exact valid_bk (ih (by omega)) (by omega) hj

theorem valid_prom {Q : ℕ} {f : Lab} (hf : Valid Q f) : Valid Q (prom Q f) := by
  have h₀ := hf.1 0
  exact valid_part hf (by omega : Q-1 < Q)

private theorem unchanged_high (f : Lab) (u : Cube) (j k : ℕ) (h : j < k) :
    partialProm f j u ≤ k ↔ f u ≤ k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [zz2r,← ih (by omega)]
    have := bk_cases (j+1) (partialProm f j) u; omega

private theorem unchanged_low (f : Lab) (u : Cube) (j k : ℕ) (h : j ≤ k) :
    partialProm f k u ≤ j ↔ partialProm f j u ≤ j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.add_succ,zz2r,← ih (by omega)]
    have := bk_cases (j+d+1) (partialProm f (j+d)) u; omega

theorem promotion_cut {Q : ℕ} {f : Lab} (hf : Valid Q f) (u : Cube) {i : ℕ}
    (hi : 0 < i) (hiQ : i < Q) :
    prom Q f u ≤ i ↔ prom Q f u < i ∨ (∃ v, edge u v ∧ f v ≤ i+1) ∨
      (i < f u ∧ f u ≤ i+1 ∧ ∀ w, edge w u → prom Q f w < i) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  change partialProm f (Q-1) u ≤ j+1 ↔ _
  rw [unchanged_low _ _ _ _ (by omega),zz2r,bk_cut (valid_part hf (by omega : j < Q))]
  have low (w : Cube) : partialProm f j w < j+1 ↔ prom Q f w < j+1 := by
    change _ ↔ partialProm f (Q-1) w < j+1
    simpa only [Nat.lt_succ_iff] using (unchanged_low f w j (Q-1) (by omega)).symm
  have old (w : Cube) : partialProm f j w ≤ j+1+1 ↔ f w ≤ j+1+1 :=
    unchanged_high _ _ _ _ (by omega)
  have old' : j+1 < partialProm f j u ↔ j+1 < f u := by
    have := unchanged_high f u j (j+1) (by omega); omega
  simp only [low,old,old']

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

def Local (H : ℕ) (old new above below : Lab) : Prop :=
  ∀ u t, 1 ≤ t → t ≤ H →
    (t ≤ new u ↔ t + 1 ≤ new u ∨ (∃ v, edge u v ∧ t ≤ above v) ∨
      (old u < t ∧ t - 1 ≤ old u ∧ ∀ v, edge v u → t ≤ below v))

theorem promotion_local (H : ℕ) {f : Lab} (hf : Valid (H+4) f) :
    Local H (height H f) (height H (prom (H+4) f)) (height H f) (height H (prom (H+4) f)) := by
  let g := prom (H+4) f
  have hg : Valid (H+4) g := valid_prom hf
  intro u t ht hH
  let i := H+rk u+1-t
  have hi : 0 < i := by dsimp [i]; omega
  have hiQ : i < H+4 := by dsimp [i]; have := rk_le u; omega
  have cv (L : Lab) (hL : Valid (H+4) L) (x : Cube) :
      H+rk x+1 ≥ L x := by have := (label_bounds hL x).2; have := rk_le x; omega
  have htop := cv f hf u
  have se (L : Lab) : t ≤ height H L u ↔ L u ≤ i := by simp only [height,i]; omega
  have ve : t+1 ≤ height H g u ↔ g u < i := by simp only [height,i]; omega
  have vu : t-1 ≤ height H f u ↔ f u ≤ i+1 := by simp only [height,i]; omega
  have nu : height H f u < t ↔ i < f u := by simp only [height,i]; omega
  have up (x : Cube) (he : edge u x) : t ≤ height H f x ↔ f x ≤ i+1 := by
    have := he.2; simp only [height,i]; omega
  have low (x : Cube) (he : edge x u) : t ≤ height H g x ↔ g x < i := by
    have := he.2; simp only [height,i]; omega
  change (t ≤ height H g u ↔ t+1 ≤ height H g u ∨
    (∃ v, edge u v ∧ t ≤ height H f v) ∨
    (height H f u < t ∧ t-1 ≤ height H f u ∧ ∀ v, edge v u → t ≤ height H g v))
  simpa only [se,ve,vu,nu,and_congr_right_iff,up,low] using
    (show g u ≤ i ↔ g u < i ∨ (∃ v, edge u v ∧ t ≤ height H f v) ∨
      (i < f u ∧ f u ≤ i+1 ∧ ∀ w, edge w u → t ≤ height H g w) from by
        have A : (∃ v, edge u v ∧ t ≤ height H f v) ↔ ∃ v, edge u v ∧ f v ≤ i+1 := by
          constructor <;> rintro ⟨v,h,h'⟩
          · exact ⟨v,h,(up v h).mp h'⟩
          · exact ⟨v,h,(up v h).mpr h'⟩
        have B : (∀ v, edge v u → t ≤ height H g v) ↔ ∀ v, edge v u → g v < i := by
          constructor <;> intro h v he
          · exact (low v he).mp (h v he)
          · exact (low v he).mpr (h v he)
        rw [A,B]; exact promotion_cut hf u hi hiQ)

def stack (H : ℕ) (f : Lab) (t : ℕ) : Lab := height H (((prom (H+4))^[t]) f)

theorem valid_iter {Q : ℕ} {f : Lab} (hf : Valid Q f) (t : ℕ) : Valid Q (((prom Q)^[t]) f) := by
  induction t with
  | zero => exact hf
  | succ t ih => rw [Function.iterate_succ_apply']; exact valid_prom ih

theorem stack_profile {H : ℕ} {f : Lab} (hf : Valid (H+4) f) (t : ℕ) : Profile H (stack H f t) :=
  (height_spec (valid_iter hf t)).1

theorem stack_step {H : ℕ} {f : Lab} (hf : Valid (H+4) f) (t : ℕ) :
    Local H (stack H f t) (stack H f (t+1)) (stack H f t) (stack H f (t+1)) := by
  unfold stack; rw [Function.iterate_succ_apply']; exact promotion_local H (valid_iter hf _)

def shear (H : ℕ) (f : Lab) (t : ℕ) (u : Cube) : ℕ := stack H f (t+(3-rk u)) u

theorem zz02 {H : ℕ} {f : Lab} (hf : Valid (H+4) f) (t : ℕ) : Profile H (shear H f t) := by
  constructor
  · intro u; exact (stack_profile hf _).1 u
  · intro u v he
    let j := t+(3-rk v)
    have eqt : t+(3-rk u)=j+1 := by dsimp [j]; have := he.2; have := rk_le v; omega
    change stack H f j v ≤ stack H f (t+(3-rk u)) u
    rw [eqt]
    by_cases hz : stack H f j v=0
    · omega
    · exact (stack_step hf j u _ (by omega) ((stack_profile hf j).1 v)).mpr
        (Or.inr (Or.inl ⟨v,he,le_rfl⟩))

theorem shear_local {H : ℕ} {f : Lab} (hf : Valid (H+4) f) (t : ℕ) :
    Local H (shear H f t) (shear H f (t+1)) (shear H f (t+1)) (shear H f t) := by
  intro u z hz hH
  let j := t+(3-rk u)
  have HU : t+1+(3-rk u)=j+1 := by dsimp [j]; omega
  have up (v : Cube) (he : edge u v) : t+1+(3-rk v)=j := by
    dsimp [j]; have := he.2; have := rk_le v; omega
  have lo (v : Cube) (he : edge v u) : t+(3-rk v)=j+1 := by
    dsimp [j]; have := he.2; have := rk_le u; omega
  have a : (∃ v, edge u v ∧ z ≤ shear H f (t+1) v) ↔ ∃ v, edge u v ∧ z ≤ stack H f j v := by
    constructor <;> rintro ⟨v,he,h⟩ <;> exact ⟨v,he,by simpa only [shear,up v he] using h⟩
  have b : (∀ v, edge v u → z ≤ shear H f t v) ↔ ∀ v, edge v u → z ≤ stack H f (j+1) v := by
    constructor <;> intro h v he <;> simpa only [shear,lo v he] using h v he
  rw [a,b]; simp only [shear,HU]
  exact stack_step hf j u z hz hH

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

def cLe (u v : Cube) : Prop := u = v ∨ sub u v = true
instance (u v : Cube) : Decidable (cLe u v) := by unfold cLe; infer_instance

theorem cLe_trans : ∀ a b c : Cube, cLe a b → cLe b c → cLe a c := by decide +kernel
theorem along {H : ℕ} {h : Lab} (hh : Profile H h) {u v : Cube} (huv : cLe u v) : h v ≤ h u := by
  rcases huv with rfl|hs
  · exact le_rfl
  · exact all_edges (fun x y => h y ≤ h x) (fun _ _ _ h1 h2 => h2.trans h1) hh.2 u v hs

abbrev Site := Cube × ℕ

def inBoard (H : ℕ) (x : Site) : Prop := 1 ≤ x.2 ∧ x.2 ≤ H
def leSite (x y : Site) : Prop := cLe x.1 y.1 ∧ x.2 ≤ y.2
def cells (h : Lab) : Set Site := {x | 1 ≤ x.2 ∧ x.2 ≤ h x.1}
def gridMin (H : ℕ) (I : Set Site) (x : Site) : Prop :=
  inBoard H x ∧ x ∉ I ∧ ∀ y, inBoard H y → leSite y x → y ≠ x → y ∈ I
def gridRow (H : ℕ) (I : Set Site) : Set Site :=
  {x | inBoard H x ∧ ∃ y, leSite x y ∧ gridMin H I y}

def foot (h : Lab) (u : Cube) (t : ℕ) : Prop :=
  h u < t ∧ t-1 ≤ h u ∧ ∀ w, edge w u → t ≤ h w

private theorem minimal_iff {H : ℕ} {h : Lab} (hh : Profile H h) (u : Cube) (t : ℕ)
    (ht : 1 ≤ t) (hu : t ≤ H) : gridMin H (cells h) (u,t) ↔ foot h u t := by
  constructor
  · rintro ⟨_,no,hm⟩
    have hlt : h u < t := by by_contra! he; exact no ⟨ht,he⟩
    refine ⟨hlt,?_,?_⟩
    · by_cases ht' : 1 ≤ t-1
      · exact (hm (u,t-1) ⟨ht',by omega⟩ ⟨Or.inl rfl,by simp⟩ (by intro eq; have := congrArg Prod.snd eq; simp at this; omega)).2
      · omega
    · intro w he; apply (hm (w,t) ⟨ht,hu⟩ ⟨Or.inr he.1,le_rfl⟩ ?_).2
      intro eq; have hw : w=u := congrArg Prod.fst eq; subst w; have hh := he.2; omega
  · rintro ⟨no,b,low⟩
    refine ⟨⟨ht,hu⟩,fun hx => (Nat.not_le_of_gt no) hx.2,?_⟩
    rintro ⟨w,z⟩ ⟨hz,hzH⟩ ⟨hw,hzt⟩ hne
    change 1 ≤ z ∧ z ≤ h w
    change cLe w u at hw; change z ≤ t at hzt
    refine ⟨hz,?_⟩
    by_cases hwu : w=u
    · subst w; have : z≠t := fun e => hne (by rw [e]); omega
    · have inter : ∀ x y : Cube, cLe x y → x≠y → ∃ v, cLe x v ∧ edge v y := by decide +kernel
      obtain ⟨v,hv,he⟩ := inter w u hw hwu
      exact hzt.trans ((low v he).trans (along hh hv))

private theorem trace_foot {H : ℕ} {a b : Lab} (hb : Profile H b) (step : Local H a b b a)
    (u : Cube) (t : ℕ) (hpos : 1 ≤ t) (ht : t ≤ b u) :
    ∃ v z, cLe u v ∧ t ≤ z ∧ 1 ≤ z ∧ z ≤ H ∧ foot a v z := by
  rcases (step u t hpos (ht.trans (hb.1 u))).mp ht with vert|⟨v,he,hv⟩|base
  · obtain ⟨v,z,c,l,z0,zH,zf⟩ := trace_foot hb step u (t+1) (by omega) vert
    exact ⟨v,z,c,by omega,z0,zH,zf⟩
  · obtain ⟨w,z,c,l,z0,zH,zf⟩ := trace_foot hb step v t hpos hv
    exact ⟨w,z,cLe_trans _ _ _ (Or.inr he.1) c,l,z0,zH,zf⟩
  · exact ⟨u,t,Or.inl rfl,le_rfl,hpos,ht.trans (hb.1 u),base⟩
termination_by (3-rk u)+(H-t)
decreasing_by
  · have := hb.1 u; omega
  · have := he.2; have := rk_le v; omega

theorem row_of_local {H : ℕ} {a b : Lab} (ha : Profile H a) (hb : Profile H b)
    (step : Local H a b b a) : gridRow H (cells a) = cells b := by
  ext ⟨u,t⟩
  constructor
  · rintro ⟨hboard,⟨v,z⟩,⟨hc,htz⟩,hm⟩
    obtain ⟨hz,hH⟩ := hm.1
    have base := (minimal_iff ha v z hz hH).mp hm
    have included := (step v z hz hH).mpr (Or.inr (Or.inr base))
    exact ⟨hboard.1,htz.trans (included.trans (along hb hc))⟩
  · rintro ⟨ht,hb'⟩
    obtain ⟨v,z,c,l,z0,zH,zf⟩ := trace_foot hb step u t ht hb'
    exact ⟨⟨ht,hb'.trans (hb.1 u)⟩,⟨v,z⟩,⟨c,l⟩,(minimal_iff ha _ _ z0 zH).mpr zf⟩

theorem cells_inj : Function.Injective cells := by
  intro h g eq
  funext u
  have key (t : ℕ) : (1 ≤ t ∧ t ≤ h u) ↔ (1 ≤ t ∧ t ≤ g u) := Set.ext_iff.mp eq (u,t)
  by_cases hh : h u=0 <;> by_cases hg : g u=0 <;>
    have hh' := key (h u) <;> have hg' := key (g u) <;> omega

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

theorem grid_orbit {H : ℕ} {f : Lab} (hf : Valid (H+4) f) (t : ℕ) :
    (gridRow H)^[t] (cells (shear H f 0)) = cells (shear H f t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih]
    exact row_of_local (zz02 hf t) (zz02 hf (t+1)) (shear_local hf t)

theorem shear_shift (H k : ℕ) (f : Lab) :
    shear H (((prom (H+4))^[k]) f) 0 = shear H f k := by
  funext u
  simp only [shear,stack,Nat.zero_add,add_comm k (3-rk u),Function.iterate_add_apply]

private theorem shear_inj {H D : ℕ} (hD : 3 ≤ D)
    (period : ∀ f, Valid (H+4) f → (prom (H+4))^[D] f = f)
    {f g : Lab} (hf : Valid (H+4) f) (hg : Valid (H+4) g) (he : shear H f 0=shear H g 0) :
    f=g := by
  have obs (t : ℕ) : shear H f t=shear H g t := by
    apply cells_inj; rw [← grid_orbit hf,← grid_orbit hg,he]
  have hh : height H (((prom (H+4))^[3]) f) = height H (((prom (H+4))^[3]) g) := by
    funext u
    have eq := congrFun (obs (rk u)) u
    simpa only [shear,stack,show rk u+(3-rk u)=3 by have := rk_le u; omega] using eq
  have eqv := congrArg (label H) hh
  rw [(height_spec (valid_iter hf 3)).2,(height_spec (valid_iter hg 3)).2] at eqv
  rw [← period f hf,← period g hg,show D=(D-3)+3 by omega,Function.iterate_add_apply,
    Function.iterate_add_apply,eqv]

private abbrev Profiles (H : ℕ) := {h : Lab // Profile H h}

private noncomputable instance (H : ℕ) : Finite (Profiles H) :=
  Finite.of_injective (fun h : Profiles H => fun u : Cube => (⟨h.val u,by have := h.property.1 u; omega⟩ : Fin (H+1)))
    (by intro h g he; apply Subtype.ext; funext u; exact congrArg Fin.val (congrFun he u))

private theorem shear_onto {H D : ℕ} (hD : 3 ≤ D)
    (period : ∀ f, Valid (H+4) f → (prom (H+4))^[D] f=f) (h : Lab) (hh : Profile H h) :
    ∃ f, Valid (H+4) f ∧ shear H f 0=h := by
  let F (v : Profiles H) : Profiles H :=
    ⟨shear H (label H v.val) 0,zz02 (label_spec v.property).1 0⟩
  have inj : Function.Injective F := by
    intro a b he
    have eq := shear_inj hD period (label_spec a.property).1 (label_spec b.property).1
      (congrArg Subtype.val he)
    apply Subtype.ext
    rw [← (label_spec a.property).2,← (label_spec b.property).2,eq]
  obtain ⟨v,hv⟩ := Finite.surjective_of_injective inj ⟨h,hh⟩
  exact ⟨label H v.val,(label_spec v.property).1,congrArg Subtype.val hv⟩

theorem grid_order {H D : ℕ} (hD : 3 ≤ D)
    (period : ∀ f, Valid (H+4) f → (prom (H+4))^[D] f=f) (k : ℕ) :
    (∀ h, Profile H h → (gridRow H)^[k] (cells h)=cells h) ↔
    ∀ f, Valid (H+4) f → (prom (H+4))^[k] f=f := by
  constructor
  · intro h f hf
    apply shear_inj hD period (valid_iter hf k) hf
    rw [shear_shift]; apply cells_inj
    rw [← grid_orbit hf]; exact h _ (zz02 hf 0)
  · intro h a ha
    obtain ⟨f,hf,rfl⟩ := shear_onto hD period a ha
    rw [grid_orbit hf,← shear_shift,h f hf]

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

structure Four where
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  P : p.Prime
  Q : q.Prime
  R : r.Prime
  S : s.Prime
  pq : p ≠ q
  pr : p ≠ r
  ps : p ≠ s
  qr : q ≠ r
  qs : q ≠ s
  rs : r ≠ s

def digit (u : Cube) (j : Fin 3) : ℕ := (u.val / 2^j.val)%2

private theorem digits : ∀ u v : Cube, cLe u v ↔
    digit u 0 ≤ digit v 0 ∧ digit u 1 ≤ digit v 1 ∧ digit u 2 ≤ digit v 2 := by decide +kernel

theorem cLe_antisymm : ∀ u v : Cube, cLe u v → cLe v u → u=v := by decide +kernel

def Four.atPower (F : Four) (a b c d : ℕ) := F.p^a*F.q^b*F.r^c*F.s^d
def Four.val (F : Four) (x : Site) := F.atPower (x.2-1) (digit x.1 0) (digit x.1 1) (digit x.1 2)
def Four.total (F : Four) (n : ℕ) := F.atPower n 1 1 1

private def Four.coeff (F : Four) (a b c d z : ℕ) :=
  (if F.p=z then a else 0)+(if F.q=z then b else 0)+(if F.r=z then c else 0)+(if F.s=z then d else 0)

private theorem Four.power_ne (F : Four) (a b c d : ℕ) : F.atPower a b c d ≠ 0 := by
  simp [atPower,F.P.ne_zero,F.Q.ne_zero,F.R.ne_zero,F.S.ne_zero]

private theorem Four.power_co (F : Four) (a b c d z : ℕ) :
    (F.atPower a b c d).factorization z = F.coeff a b c d z := by
  simp [atPower,coeff,Nat.factorization_mul,F.P.factorization_pow,F.Q.factorization_pow,
    F.R.factorization_pow,F.S.factorization_pow,F.P.ne_zero,F.Q.ne_zero,F.R.ne_zero,F.S.ne_zero,
    Finsupp.single_apply]

private theorem Four.four_inequalities (F : Four) {a b c d A B C D : ℕ}
    (h : ∀ z, F.coeff a b c d z ≤ F.coeff A B C D z) :
    a≤A ∧ b≤B ∧ c≤C ∧ d≤D := by
  have h1 := h F.p; have h2 := h F.q; have h3 := h F.r; have h4 := h F.s
  simp_all [coeff,F.pq,F.pr,F.ps,F.qr,F.qs,F.rs,Ne.symm F.pq,Ne.symm F.pr,Ne.symm F.ps,
    Ne.symm F.qr,Ne.symm F.qs,Ne.symm F.rs]

private theorem Four.dvd_iff (F : Four) (a b c d A B C D : ℕ) :
    F.atPower a b c d ∣ F.atPower A B C D ↔ a≤A ∧ b≤B ∧ c≤C ∧ d≤D := by
  rw [← Nat.factorization_le_iff_dvd (F.power_ne a b c d) (F.power_ne A B C D)]
  constructor
  · intro h; apply F.four_inequalities; intro z; simpa only [F.power_co] using h z
  · rintro ⟨ha,hb,hc,hd⟩ z; rw [F.power_co,F.power_co]; unfold coeff; split_ifs <;> omega

theorem Four.order_iff (F : Four) {x y : Site} (hx : 1≤x.2) (hy : 1≤y.2) :
    F.val x ∣ F.val y ↔ leSite x y := by
  simp only [val,Four.dvd_iff,leSite,digits]; omega

theorem Four.val_inj (F : Four) {x y : Site} (hx : 1≤x.2) (hy : 1≤y.2) (eq : F.val x=F.val y) : x=y := by
  have a := (F.order_iff hx hy).mp (eq ▸ dvd_rfl)
  have b := (F.order_iff hy hx).mp (eq ▸ dvd_rfl)
  exact Prod.ext (cLe_antisymm _ _ a.1 b.1) (le_antisymm a.2 b.2)

theorem Four.zz01 (F : Four) {n : ℕ} {x : Site} (hx : inBoard (n+1) x) :
    F.val x ∣ F.total n := by
  have hb (j : Fin 3) : digit x.1 j ≤ 1 := by unfold digit; omega
  exact (F.dvd_iff ..).mpr ⟨by have := hx.2; omega,hb _,hb _,hb _⟩

theorem Four.rep (F : Four) {d n : ℕ} (hd : d ∣ F.total n) :
    ∃ x : Site, inBoard (n+1) x ∧ F.val x=d := by
  have hd0 : d ≠ 0 := fun e => F.power_ne n 1 1 1 (by simpa [e,total] using hd)
  have co (z : ℕ) : d.factorization z ≤ F.coeff n 1 1 1 z := by
    rw [← F.power_co]
    exact (Nat.factorization_le_iff_dvd hd0 (F.power_ne n 1 1 1)).mpr hd z
  have h1 := co F.p; have h2 := co F.q; have h3 := co F.r; have h4 := co F.s
  simp only [coeff,ite_true,if_neg F.pq,if_neg F.pr,if_neg F.ps,if_neg F.qr,if_neg F.qs,
    if_neg F.rs,if_neg (Ne.symm F.pq),if_neg (Ne.symm F.pr),if_neg (Ne.symm F.ps),
    if_neg (Ne.symm F.qr),if_neg (Ne.symm F.qs),if_neg (Ne.symm F.rs),
    Nat.zero_add,Nat.add_zero] at h1 h2 h3 h4
  have covers : ∀ a b c : Fin 2, ∃ u : Cube,
      digit u 0 = a.val ∧ digit u 1 = b.val ∧ digit u 2=c.val := by decide +kernel
  obtain ⟨u,hu,hv,hw⟩ := covers ⟨d.factorization F.q,by omega⟩
    ⟨d.factorization F.r,by omega⟩ ⟨d.factorization F.s,by omega⟩
  refine ⟨(u,d.factorization F.p+1),⟨by simp,by simpa using h1⟩,?_⟩
  simp only [val,Nat.add_sub_cancel,hu,hv,hw]
  have repr (z : ℕ) : F.coeff (d.factorization F.p) (d.factorization F.q)
      (d.factorization F.r) (d.factorization F.s) z = d.factorization z := by
    have hz := co z
    by_cases e₁ : F.p=z <;> by_cases e₂ : F.q=z <;> by_cases e₃ : F.r=z <;> by_cases e₄ : F.s=z <;>
      simp only [coeff, e₁, e₂, e₃, e₄, ite_true, ite_false, Nat.zero_add, Nat.add_zero] at hz ⊢ <;>
      grind [F.pq,F.pr,F.ps,F.qr,F.qs,F.rs]
  have eq : (F.atPower (d.factorization F.p) (d.factorization F.q)
      (d.factorization F.r) (d.factorization F.s)).factorization = d.factorization := by
    ext z; rw [F.power_co,repr]
  exact (Nat.prod_factorization_pow_eq_self (F.power_ne _ _ _ _)).symm.trans
    ((congrArg (fun v : ℕ →₀ ℕ => v.prod (fun p k => p^k)) eq).trans (Nat.prod_factorization_pow_eq_self hd0))

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716

def BoundedGrid (H : ℕ) (I : Set Site) : Prop := ∀ x ∈ I, inBoard H x

def downGrid (H : ℕ) (I : Set Site) : Prop :=
  ∀ x ∈ I, ∀ y, inBoard H y → leSite y x → y ∈ I

theorem cells_bounded {H : ℕ} {h : Lab} (hh : Profile H h) : BoundedGrid H (cells h) := by
  rintro ⟨u,t⟩ ⟨h0,h1⟩; exact ⟨h0,h1.trans (hh.1 u)⟩

theorem cells_down {H : ℕ} {h : Lab} (hh : Profile H h) : downGrid H (cells h) := by
  rintro ⟨u,t⟩ ⟨_,hb⟩ ⟨v,z⟩ ⟨hz,_⟩ ⟨hv,ht⟩; exact ⟨hz,ht.trans (hb.trans (along hh hv))⟩

theorem profile_of_grid {H : ℕ} {I : Set Site} (bound : BoundedGrid H I) (down : downGrid H I) :
    ∃ h, Profile H h ∧ cells h = I := by
  classical
  let h (u : Cube) := Nat.findGreatest (fun t => (u,t)∈I) H
  have member (u : Cube) (hu : h u≠0) : (u,h u)∈I :=
    Nat.findGreatest_of_ne_zero (P := fun t => (u,t)∈I) rfl hu
  have upper (u : Cube) : h u ≤ H := Nat.findGreatest_le H
  have into {u : Cube} {t : ℕ} (hx : (u,t)∈I) : t ≤ h u :=
    Nat.le_findGreatest (P := fun t => (u,t)∈I) (bound _ hx).2 hx
  refine ⟨h,⟨upper,?_⟩,?_⟩
  · intro u v he
    by_cases hc : h v=0
    · omega
    · apply into
      exact down (v,h v) (member v hc) (u,h v) ⟨by omega,upper v⟩ ⟨Or.inr he.1,le_rfl⟩
  · ext ⟨u,t⟩; constructor
    · rintro ⟨ht,hu⟩
      change 1≤t at ht
      change t≤h u at hu
      exact down (u,h u) (member u (by omega)) (u,t) ⟨ht,hu.trans (upper u)⟩ ⟨Or.inl rfl,hu⟩
    · intro hx; exact ⟨(bound _ hx).1,into hx⟩

def Four.push (F : Four) (I : Set Site) : Set ℕ := F.val '' I

private theorem Four.mem_push (F : Four) {H : ℕ} {I : Set Site} (b : BoundedGrid H I)
    {x : Site} (hx : 1≤x.2) : F.val x ∈ F.push I ↔ x∈I := by
  constructor
  · rintro ⟨y,hy,e⟩; exact F.val_inj (b _ hy).1 hx e ▸ hy
  · exact fun h => ⟨x,h,rfl⟩

private theorem Four.push_eq (F : Four) {H : ℕ} {I J : Set Site} (a : BoundedGrid H I)
    (b : BoundedGrid H J) (e : F.push I=F.push J) : I=J := by
  apply Set.Subset.antisymm
  · intro x hx; exact (F.mem_push b (a _ hx).1).mp (e ▸ ⟨x,hx,rfl⟩)
  · intro x hx; exact (F.mem_push a (b _ hx).1).mp (e.symm ▸ ⟨x,hx,rfl⟩)

theorem Four.push_ideal (F : Four) {n : ℕ} {I : Set Site} (b : BoundedGrid (n+1) I)
    (d : downGrid (n+1) I) : DivIdeal (F.total n) (F.push I) := by
  constructor
  · rintro _ ⟨x,hx,rfl⟩; exact F.zz01 (b _ hx)
  · rintro _ ⟨x,hx,rfl⟩ c hc
    obtain ⟨y,hy,rfl⟩ := F.rep (hc.trans (F.zz01 (b _ hx)))
    exact ⟨y,d x hx y hy ((F.order_iff hy.1 (b _ hx).1).mp hc),rfl⟩

theorem Four.ideal_rep (F : Four) {n : ℕ} (I : Set ℕ) (hI : DivIdeal (F.total n) I) :
    ∃ h, Profile (n+1) h ∧ F.push (cells h)=I := by
  let J := {x : Site | inBoard (n+1) x ∧ F.val x∈I}
  have b : BoundedGrid (n+1) J := fun _ hx => hx.1
  have d : downGrid (n+1) J := fun _ hx y hy hle =>
    ⟨hy,hI.2 _ hx.2 _ ((F.order_iff hy.1 hx.1.1).mpr hle)⟩
  obtain ⟨h,hh,eq⟩ := profile_of_grid b d
  refine ⟨h,hh,?_⟩; rw [eq]; ext c
  constructor
  · rintro ⟨x,hx,rfl⟩; exact hx.2
  · intro hc; obtain ⟨x,hx,rfl⟩ := F.rep (hI.1 c hc); exact ⟨x,⟨hx,hc⟩,rfl⟩

private def DMin (N : ℕ) (I : Set ℕ) (z : ℕ) : Prop :=
  z ∣ N ∧ z ∉ I ∧ ∀ y, y ∣ z → y≠z → y∈I

private theorem Four.min_equiv (F : Four) {n : ℕ} {I : Set Site} (b : BoundedGrid (n+1) I)
    {x : Site} (hx : inBoard (n+1) x) :
    gridMin (n+1) I x ↔ DMin (F.total n) (F.push I) (F.val x) := by
  constructor
  · rintro ⟨_,hxI,lo⟩
    refine ⟨F.zz01 hx,fun h => hxI ((F.mem_push b hx.1).mp h),?_⟩
    intro c hc ne
    obtain ⟨y,hy,rfl⟩ := F.rep (hc.trans (F.zz01 hx))
    exact ⟨y,lo y hy ((F.order_iff hy.1 hx.1).mp hc) (fun e => ne (congrArg F.val e)),rfl⟩
  · rintro ⟨_,hn,lo⟩
    refine ⟨hx,fun hi => hn ⟨x,hi,rfl⟩,?_⟩
    intro y hy hle ne
    exact (F.mem_push b hy.1).mp (lo _ ((F.order_iff hy.1 hx.1).mpr hle)
      (fun e => ne (F.val_inj hy.1 hx.1 e)))

theorem Four.row_equiv (F : Four) {n : ℕ} {I : Set Site} (b : BoundedGrid (n+1) I) :
    row (F.total n) (F.push I) = F.push (gridRow (n+1) I) := by
  ext c
  constructor
  · rintro ⟨d,hcd,hN,hn,lo⟩
    obtain ⟨x,hx,rfl⟩ := F.rep (hcd.trans hN)
    obtain ⟨y,hy,rfl⟩ := F.rep hN
    exact ⟨x,⟨hx,y,(F.order_iff hx.1 hy.1).mp hcd,(F.min_equiv b hy).mpr ⟨hN,hn,lo⟩⟩,rfl⟩
  · rintro ⟨x,⟨hx,y,hxy,hy⟩,rfl⟩
    obtain ⟨hd,hn,lo⟩ := (F.min_equiv b hy.1).mp hy
    exact ⟨_,(F.order_iff hx.1 hy.1.1).mpr hxy,hd,hn,lo⟩

private theorem zz7c {H : ℕ} {I : Set Site} (b : BoundedGrid H I) (k : ℕ) :
    BoundedGrid H ((gridRow H)^[k] I) := by
  cases k with
  | zero => exact b
  | succ k => rw [Function.iterate_succ_apply']; exact fun _ h => h.1

private theorem Four.iter_equiv (F : Four) {n : ℕ} {I : Set Site} (b : BoundedGrid (n+1) I) (k : ℕ) :
    (row (F.total n))^[k] (F.push I) = F.push ((gridRow (n+1))^[k] I) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,F.row_equiv (zz7c b k)]

theorem Four.order_transfer (F : Four) (n k : ℕ) :
    (∀ I, DivIdeal (F.total n) I → (row (F.total n))^[k] I=I) ↔
      ∀ h, Profile (n+1) h → (gridRow (n+1))^[k] (cells h)=cells h := by
  constructor
  · intro H h hh
    have b:=cells_bounded hh
    have hI := H _ (F.push_ideal b (cells_down hh))
    rw [F.iter_equiv b] at hI
    exact F.push_eq (zz7c b k) b hI
  · intro H I hI
    obtain ⟨h,hh,rfl⟩ := F.ideal_rep I hI
    rw [F.iter_equiv (cells_bounded hh),H h hh]

end OMA.S_oeis_a305716

namespace OMA.S_oeis_a305716.Content
variable {α : Type*} (touch : α → α → α × α)

/-- An empty label passes its neighbor unchanged. Two occupied labels undergo
the adjacent-layer involution of the particular poset. -/
def step : Option α → Option α → Option α × Option α
  | none, b => (b,none)
  | some a, none => (none,some a)
  | some a, some b => (some (touch a b).1,some (touch a b).2)

def scan (carry : Option α) : List (Option α) → List (Option α)
  | [] => [carry]
  | b :: bs => (step touch carry b).1 :: scan (step touch carry b).2 bs

def full : List (Option α) → List (Option α)
  | [] => []
  | a :: as => scan touch a as

def packedScan (carry : α) : List α → List α
  | [] => [carry]
  | b :: bs => (touch carry b).1 :: packedScan (touch carry b).2 bs

def packed : List α → List α
  | [] => []
  | a :: as => packedScan touch a as

def mask (w : List (Option α)) := w.map Option.isSome
def used (w : List (Option α)) := w.filterMap id

theorem scan_none (bs : List (Option α)) : scan touch none bs = bs ++ [none] := by
  induction bs <;> simp_all [scan, step]

theorem scan_mask (x : Option α) (bs : List (Option α)) :
    mask (scan touch x bs) = mask bs ++ [x.isSome] := by
  induction bs generalizing x with
  | nil => simp [mask,scan]
  | cons y ys ih =>
    unfold mask at ih
    cases x <;> cases y <;> simp [scan,step,mask,ih]

theorem scan_used (x : α) (bs : List (Option α)) :
    used (scan touch (some x) bs) = packedScan touch x (used bs) := by
  induction bs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | none => exact ih x
    | some y =>
      change (touch x y).1 :: used (scan touch (some (touch x y).2) ys) =
        (touch x y).1 :: packedScan touch (touch x y).2 (used ys)
      rw [ih]

theorem next_mask {w : List (Option α)} {b : Bool} {bs : List Bool}
    (h : mask w = b :: bs) : mask (full touch w) = bs ++ [b] := by
  cases w with
  | nil => simp [mask] at h
  | cons x xs =>
    change (x.isSome :: mask xs) = b :: bs at h
    simp only [full,scan_mask,List.cons.inj h |>.1,List.cons.inj h |>.2]

theorem next_used {w : List (Option α)} {b : Bool} {bs : List Bool}
    (h : mask w = b :: bs) :
    used (full touch w) = (packed touch)^[b.toNat] (used w) := by
  cases w with
  | nil => simp [mask] at h
  | cons x xs =>
    change (x.isSome :: mask xs) = b :: bs at h
    have hb := (List.cons.inj h).1
    cases x with
    | none => subst b; simp [full,scan_none,used]
    | some a =>
      subst b
      change used (scan touch (some a) xs) = packedScan touch a (used xs)
      apply scan_used

/-- Scanning a full turn of Q labels applies one packed promotion for every
occupied label and restores the complete occupancy word. -/
theorem advance (front back : List Bool) (w : List (Option α))
    (h : mask w = front ++ back) :
    let v := (full touch)^[front.length] w
    mask v = back ++ front ∧ used v = (packed touch)^[front.count true] (used w) := by
  induction front generalizing back w with
  | nil => simpa using h
  | cons b bs ih =>
    have hm : mask (full touch w) = bs ++ (back ++ [b]) := by
      simpa [List.append_assoc] using next_mask touch (b:=b) (bs:=bs++back) h
    have hu := next_used touch (b:=b) (bs:=bs++back) h
    obtain ⟨m,u⟩ := ih (back ++ [b]) (full touch w) hm
    simp only [List.length_cons,Function.iterate_succ_apply]
    constructor
    · simpa [List.append_assoc] using m
    · rw [u,hu,←Function.iterate_add_apply]
      cases b <;> simp

theorem full_turn (w : List (Option α)) :
    let v := (full touch)^[(mask w).length] w
    mask v = mask w ∧ used v = (packed touch)^[(mask w).count true] (used w) := by
  simpa using advance touch (mask w) [] w (by simp)
end OMA.S_oeis_a305716.Content

namespace OMA.S_oeis_a305716.Census
abbrev Layer := Finset Cube
abbrev Word := List Layer

def leftHeld (a b : Layer) := a.filter fun u => ∃ v ∈ b, sub u v = true
def rightHeld (a b : Layer) := b.filter fun v => ∃ u ∈ a, sub u v = true

def touch (a b : Layer) : Layer × Layer :=
  let l := leftHeld a b
  let r := rightHeld a b
  (l ∪ (b \ r), r ∪ (a \ l))

def minimal (s : Layer) := s.filter fun u => ∀ v ∈ s, sub v u = false

def Admissible : Layer → Word → Prop
  | s,[] => s = ∅
  | s,a::as => a.Nonempty ∧ a ⊆ minimal s ∧ Admissible (s \ a) as

instance (s : Layer) (w : Word) : Decidable (Admissible s w) := by
  induction w generalizing s with
  | nil => change Decidable (s=∅); infer_instance
  | cons a as ih =>
    change Decidable (a.Nonempty ∧ a ⊆ minimal s ∧ Admissible (s \ a) as)
    letI := ih (s \ a)
    infer_instance

/-- Reconstruct the labeled layers printed by the external orbit certificate. -/
def layerOf (m : ℕ) : Layer := Finset.univ.filter fun u => m.testBit u.val

def codeLayer (s : Layer) : ℕ := ∑ i ∈ s, 2^i.val

end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
def L0 : Layer := layerOf 0
def L1 : Layer := layerOf 1
def L2 : Layer := layerOf 2
def L4 : Layer := layerOf 4
def L6 : Layer := layerOf 6
def L8 : Layer := layerOf 8
def L16 : Layer := layerOf 16
def L18 : Layer := layerOf 18
def L20 : Layer := layerOf 20
def L22 : Layer := layerOf 22
def L24 : Layer := layerOf 24
def L32 : Layer := layerOf 32
def L36 : Layer := layerOf 36
def L40 : Layer := layerOf 40
def L64 : Layer := layerOf 64
def L66 : Layer := layerOf 66
def L72 : Layer := layerOf 72
def L96 : Layer := layerOf 96
def L104 : Layer := layerOf 104
def L128 : Layer := layerOf 128
def L136 : Layer := layerOf 136
def L160 : Layer := layerOf 160
def L168 : Layer := layerOf 168
def L170 : Layer := layerOf 170
def L192 : Layer := layerOf 192
def L200 : Layer := layerOf 200
def L204 : Layer := layerOf 204
def L224 : Layer := layerOf 224
def L232 : Layer := layerOf 232
def L234 : Layer := layerOf 234
def L236 : Layer := layerOf 236
def L238 : Layer := layerOf 238
def L240 : Layer := layerOf 240
def L248 : Layer := layerOf 248
def L250 : Layer := layerOf 250
def L252 : Layer := layerOf 252
def L254 : Layer := layerOf 254
def L255 : Layer := layerOf 255
private theorem t1_2 : touch L1 L2 = (L1, L2) := by decide +kernel
private theorem t1_4 : touch L1 L4 = (L1, L4) := by decide +kernel
private theorem t1_6 : touch L1 L6 = (L1, L6) := by decide +kernel
private theorem t1_16 : touch L1 L16 = (L1, L16) := by decide +kernel
private theorem t1_18 : touch L1 L18 = (L1, L18) := by decide +kernel
private theorem t1_20 : touch L1 L20 = (L1, L20) := by decide +kernel
private theorem t1_22 : touch L1 L22 = (L1, L22) := by decide +kernel
private theorem t2_4 : touch L2 L4 = (L4, L2) := by decide +kernel
private theorem t2_8 : touch L2 L8 = (L2, L8) := by decide +kernel
private theorem t2_16 : touch L2 L16 = (L16, L2) := by decide +kernel
private theorem t2_20 : touch L2 L20 = (L20, L2) := by decide +kernel
private theorem t2_24 : touch L2 L24 = (L18, L8) := by decide +kernel
private theorem t2_32 : touch L2 L32 = (L2, L32) := by decide +kernel
private theorem t2_36 : touch L2 L36 = (L6, L32) := by decide +kernel
private theorem t2_40 : touch L2 L40 = (L2, L40) := by decide +kernel
private theorem t2_64 : touch L2 L64 = (L64, L2) := by decide +kernel
private theorem t2_72 : touch L2 L72 = (L66, L8) := by decide +kernel
private theorem t2_96 : touch L2 L96 = (L66, L32) := by decide +kernel
private theorem t2_104 : touch L2 L104 = (L66, L40) := by decide +kernel
private theorem t4_2 : touch L4 L2 = (L2, L4) := by decide +kernel
private theorem t4_8 : touch L4 L8 = (L4, L8) := by decide +kernel
private theorem t4_16 : touch L4 L16 = (L16, L4) := by decide +kernel
private theorem t4_18 : touch L4 L18 = (L18, L4) := by decide +kernel
private theorem t4_24 : touch L4 L24 = (L20, L8) := by decide +kernel
private theorem t4_32 : touch L4 L32 = (L32, L4) := by decide +kernel
private theorem t4_40 : touch L4 L40 = (L36, L8) := by decide +kernel
private theorem t4_64 : touch L4 L64 = (L4, L64) := by decide +kernel
private theorem t4_66 : touch L4 L66 = (L6, L64) := by decide +kernel
private theorem t4_72 : touch L4 L72 = (L4, L72) := by decide +kernel
private theorem t4_96 : touch L4 L96 = (L36, L64) := by decide +kernel
private theorem t4_104 : touch L4 L104 = (L36, L72) := by decide +kernel
private theorem t6_8 : touch L6 L8 = (L6, L8) := by decide +kernel
private theorem t6_16 : touch L6 L16 = (L16, L6) := by decide +kernel
private theorem t6_24 : touch L6 L24 = (L22, L8) := by decide +kernel
private theorem t6_32 : touch L6 L32 = (L2, L36) := by decide +kernel
private theorem t6_40 : touch L6 L40 = (L6, L40) := by decide +kernel
private theorem t6_64 : touch L6 L64 = (L4, L66) := by decide +kernel
private theorem t6_72 : touch L6 L72 = (L6, L72) := by decide +kernel
private theorem t6_96 : touch L6 L96 = (L6, L96) := by decide +kernel
private theorem t6_104 : touch L6 L104 = (L6, L104) := by decide +kernel
private theorem t8_16 : touch L8 L16 = (L16, L8) := by decide +kernel
private theorem t8_32 : touch L8 L32 = (L32, L8) := by decide +kernel
private theorem t8_64 : touch L8 L64 = (L64, L8) := by decide +kernel
private theorem t8_96 : touch L8 L96 = (L96, L8) := by decide +kernel
private theorem t8_128 : touch L8 L128 = (L8, L128) := by decide +kernel
private theorem t16_2 : touch L16 L2 = (L2, L16) := by decide +kernel
private theorem t16_4 : touch L16 L4 = (L4, L16) := by decide +kernel
private theorem t16_6 : touch L16 L6 = (L6, L16) := by decide +kernel
private theorem t16_8 : touch L16 L8 = (L8, L16) := by decide +kernel
private theorem t16_32 : touch L16 L32 = (L16, L32) := by decide +kernel
private theorem t16_36 : touch L16 L36 = (L20, L32) := by decide +kernel
private theorem t16_40 : touch L16 L40 = (L24, L32) := by decide +kernel
private theorem t16_64 : touch L16 L64 = (L16, L64) := by decide +kernel
private theorem t16_66 : touch L16 L66 = (L18, L64) := by decide +kernel
private theorem t16_72 : touch L16 L72 = (L24, L64) := by decide +kernel
private theorem t16_96 : touch L16 L96 = (L16, L96) := by decide +kernel
private theorem t16_104 : touch L16 L104 = (L24, L96) := by decide +kernel
private theorem t18_4 : touch L18 L4 = (L4, L18) := by decide +kernel
private theorem t18_8 : touch L18 L8 = (L2, L24) := by decide +kernel
private theorem t18_32 : touch L18 L32 = (L18, L32) := by decide +kernel
private theorem t18_36 : touch L18 L36 = (L22, L32) := by decide +kernel
private theorem t18_40 : touch L18 L40 = (L18, L40) := by decide +kernel
private theorem t18_64 : touch L18 L64 = (L16, L66) := by decide +kernel
private theorem t18_72 : touch L18 L72 = (L18, L72) := by decide +kernel
private theorem t18_96 : touch L18 L96 = (L18, L96) := by decide +kernel
private theorem t18_104 : touch L18 L104 = (L18, L104) := by decide +kernel
private theorem t20_2 : touch L20 L2 = (L2, L20) := by decide +kernel
private theorem t20_8 : touch L20 L8 = (L4, L24) := by decide +kernel
private theorem t20_32 : touch L20 L32 = (L16, L36) := by decide +kernel
private theorem t20_40 : touch L20 L40 = (L20, L40) := by decide +kernel
private theorem t20_64 : touch L20 L64 = (L20, L64) := by decide +kernel
private theorem t20_66 : touch L20 L66 = (L22, L64) := by decide +kernel
private theorem t20_72 : touch L20 L72 = (L20, L72) := by decide +kernel
private theorem t20_96 : touch L20 L96 = (L20, L96) := by decide +kernel
private theorem t20_104 : touch L20 L104 = (L20, L104) := by decide +kernel
private theorem t22_8 : touch L22 L8 = (L6, L24) := by decide +kernel
private theorem t22_32 : touch L22 L32 = (L18, L36) := by decide +kernel
private theorem t22_40 : touch L22 L40 = (L22, L40) := by decide +kernel
private theorem t22_64 : touch L22 L64 = (L20, L66) := by decide +kernel
private theorem t22_72 : touch L22 L72 = (L22, L72) := by decide +kernel
private theorem t22_96 : touch L22 L96 = (L22, L96) := by decide +kernel
private theorem t22_104 : touch L22 L104 = (L22, L104) := by decide +kernel
private theorem t24_32 : touch L24 L32 = (L16, L40) := by decide +kernel
private theorem t24_64 : touch L24 L64 = (L16, L72) := by decide +kernel
private theorem t24_96 : touch L24 L96 = (L16, L104) := by decide +kernel
private theorem t32_4 : touch L32 L4 = (L4, L32) := by decide +kernel
private theorem t32_8 : touch L32 L8 = (L8, L32) := by decide +kernel
private theorem t32_64 : touch L32 L64 = (L64, L32) := by decide +kernel
private theorem t32_72 : touch L32 L72 = (L72, L32) := by decide +kernel
private theorem t32_128 : touch L32 L128 = (L32, L128) := by decide +kernel
private theorem t36_8 : touch L36 L8 = (L4, L40) := by decide +kernel
private theorem t36_64 : touch L36 L64 = (L4, L96) := by decide +kernel
private theorem t36_72 : touch L36 L72 = (L4, L104) := by decide +kernel
private theorem t40_64 : touch L40 L64 = (L64, L40) := by decide +kernel
private theorem t40_128 : touch L40 L128 = (L40, L128) := by decide +kernel
private theorem t64_2 : touch L64 L2 = (L2, L64) := by decide +kernel
private theorem t64_8 : touch L64 L8 = (L8, L64) := by decide +kernel
private theorem t64_32 : touch L64 L32 = (L32, L64) := by decide +kernel
private theorem t64_40 : touch L64 L40 = (L40, L64) := by decide +kernel
private theorem t64_128 : touch L64 L128 = (L64, L128) := by decide +kernel
private theorem t66_8 : touch L66 L8 = (L2, L72) := by decide +kernel
private theorem t66_32 : touch L66 L32 = (L2, L96) := by decide +kernel
private theorem t66_40 : touch L66 L40 = (L2, L104) := by decide +kernel
private theorem t72_32 : touch L72 L32 = (L32, L72) := by decide +kernel
private theorem t72_128 : touch L72 L128 = (L72, L128) := by decide +kernel
private theorem t96_8 : touch L96 L8 = (L8, L96) := by decide +kernel
private theorem t96_128 : touch L96 L128 = (L96, L128) := by decide +kernel
private theorem t104_128 : touch L104 L128 = (L104, L128) := by decide +kernel
theorem p128_128 : L128.Nonempty ∧ L128 ⊆ minimal L128 ∧ L128 \ L128 = L0 := by decide +kernel
theorem p136_8 : L8.Nonempty ∧ L8 ⊆ minimal L136 ∧ L136 \ L8 = L128 := by decide +kernel
theorem p160_32 : L32.Nonempty ∧ L32 ⊆ minimal L160 ∧ L160 \ L32 = L128 := by decide +kernel
theorem p168_8 : L8.Nonempty ∧ L8 ⊆ minimal L168 ∧ L168 \ L8 = L160 := by decide +kernel
theorem p168_32 : L32.Nonempty ∧ L32 ⊆ minimal L168 ∧ L168 \ L32 = L136 := by decide +kernel
theorem p168_40 : L40.Nonempty ∧ L40 ⊆ minimal L168 ∧ L168 \ L40 = L128 := by decide +kernel
theorem p170_2 : L2.Nonempty ∧ L2 ⊆ minimal L170 ∧ L170 \ L2 = L168 := by decide +kernel
theorem p192_64 : L64.Nonempty ∧ L64 ⊆ minimal L192 ∧ L192 \ L64 = L128 := by decide +kernel
theorem p200_8 : L8.Nonempty ∧ L8 ⊆ minimal L200 ∧ L200 \ L8 = L192 := by decide +kernel
theorem p200_64 : L64.Nonempty ∧ L64 ⊆ minimal L200 ∧ L200 \ L64 = L136 := by decide +kernel
theorem p200_72 : L72.Nonempty ∧ L72 ⊆ minimal L200 ∧ L200 \ L72 = L128 := by decide +kernel
theorem p204_4 : L4.Nonempty ∧ L4 ⊆ minimal L204 ∧ L204 \ L4 = L200 := by decide +kernel
theorem p224_32 : L32.Nonempty ∧ L32 ⊆ minimal L224 ∧ L224 \ L32 = L192 := by decide +kernel
theorem p224_64 : L64.Nonempty ∧ L64 ⊆ minimal L224 ∧ L224 \ L64 = L160 := by decide +kernel
theorem p224_96 : L96.Nonempty ∧ L96 ⊆ minimal L224 ∧ L224 \ L96 = L128 := by decide +kernel
theorem p232_8 : L8.Nonempty ∧ L8 ⊆ minimal L232 ∧ L232 \ L8 = L224 := by decide +kernel
theorem p232_32 : L32.Nonempty ∧ L32 ⊆ minimal L232 ∧ L232 \ L32 = L200 := by decide +kernel
theorem p232_40 : L40.Nonempty ∧ L40 ⊆ minimal L232 ∧ L232 \ L40 = L192 := by decide +kernel
theorem p232_64 : L64.Nonempty ∧ L64 ⊆ minimal L232 ∧ L232 \ L64 = L168 := by decide +kernel
theorem p232_72 : L72.Nonempty ∧ L72 ⊆ minimal L232 ∧ L232 \ L72 = L160 := by decide +kernel
theorem p232_96 : L96.Nonempty ∧ L96 ⊆ minimal L232 ∧ L232 \ L96 = L136 := by decide +kernel
theorem p232_104 : L104.Nonempty ∧ L104 ⊆ minimal L232 ∧ L232 \ L104 = L128 := by decide +kernel
theorem p234_2 : L2.Nonempty ∧ L2 ⊆ minimal L234 ∧ L234 \ L2 = L232 := by decide +kernel
theorem p234_64 : L64.Nonempty ∧ L64 ⊆ minimal L234 ∧ L234 \ L64 = L170 := by decide +kernel
theorem p234_66 : L66.Nonempty ∧ L66 ⊆ minimal L234 ∧ L234 \ L66 = L168 := by decide +kernel
theorem p236_4 : L4.Nonempty ∧ L4 ⊆ minimal L236 ∧ L236 \ L4 = L232 := by decide +kernel
theorem p236_32 : L32.Nonempty ∧ L32 ⊆ minimal L236 ∧ L236 \ L32 = L204 := by decide +kernel
theorem p236_36 : L36.Nonempty ∧ L36 ⊆ minimal L236 ∧ L236 \ L36 = L200 := by decide +kernel
theorem p238_2 : L2.Nonempty ∧ L2 ⊆ minimal L238 ∧ L238 \ L2 = L236 := by decide +kernel
theorem p238_4 : L4.Nonempty ∧ L4 ⊆ minimal L238 ∧ L238 \ L4 = L234 := by decide +kernel
theorem p238_6 : L6.Nonempty ∧ L6 ⊆ minimal L238 ∧ L238 \ L6 = L232 := by decide +kernel
theorem p240_16 : L16.Nonempty ∧ L16 ⊆ minimal L240 ∧ L240 \ L16 = L224 := by decide +kernel
theorem p248_8 : L8.Nonempty ∧ L8 ⊆ minimal L248 ∧ L248 \ L8 = L240 := by decide +kernel
theorem p248_16 : L16.Nonempty ∧ L16 ⊆ minimal L248 ∧ L248 \ L16 = L232 := by decide +kernel
theorem p248_24 : L24.Nonempty ∧ L24 ⊆ minimal L248 ∧ L248 \ L24 = L224 := by decide +kernel
theorem p250_2 : L2.Nonempty ∧ L2 ⊆ minimal L250 ∧ L250 \ L2 = L248 := by decide +kernel
theorem p250_16 : L16.Nonempty ∧ L16 ⊆ minimal L250 ∧ L250 \ L16 = L234 := by decide +kernel
theorem p250_18 : L18.Nonempty ∧ L18 ⊆ minimal L250 ∧ L250 \ L18 = L232 := by decide +kernel
theorem p252_4 : L4.Nonempty ∧ L4 ⊆ minimal L252 ∧ L252 \ L4 = L248 := by decide +kernel
theorem p252_16 : L16.Nonempty ∧ L16 ⊆ minimal L252 ∧ L252 \ L16 = L236 := by decide +kernel
theorem p252_20 : L20.Nonempty ∧ L20 ⊆ minimal L252 ∧ L252 \ L20 = L232 := by decide +kernel
theorem p254_2 : L2.Nonempty ∧ L2 ⊆ minimal L254 ∧ L254 \ L2 = L252 := by decide +kernel
theorem p254_4 : L4.Nonempty ∧ L4 ⊆ minimal L254 ∧ L254 \ L4 = L250 := by decide +kernel
theorem p254_6 : L6.Nonempty ∧ L6 ⊆ minimal L254 ∧ L254 \ L6 = L248 := by decide +kernel
theorem p254_16 : L16.Nonempty ∧ L16 ⊆ minimal L254 ∧ L254 \ L16 = L238 := by decide +kernel
theorem p254_18 : L18.Nonempty ∧ L18 ⊆ minimal L254 ∧ L254 \ L18 = L236 := by decide +kernel
theorem p254_20 : L20.Nonempty ∧ L20 ⊆ minimal L254 ∧ L254 \ L20 = L234 := by decide +kernel
theorem p254_22 : L22.Nonempty ∧ L22 ⊆ minimal L254 ∧ L254 \ L22 = L232 := by decide +kernel
theorem p255_1 : L1.Nonempty ∧ L1 ⊆ minimal L255 ∧ L255 \ L1 = L254 := by decide +kernel
theorem empty_ok : L0 = ∅ := by decide +kernel
theorem start_ok : (Finset.univ : Layer) = L255 := by decide +kernel
def w1_2_4_8_16_32_64_128 : Word := [L1, L2, L4, L8, L16, L32, L64, L128]
def w1_2_4_8_16_64_32_128 : Word := [L1, L2, L4, L8, L16, L64, L32, L128]
def w1_2_4_8_16_96_128 : Word := [L1, L2, L4, L8, L16, L96, L128]
def w1_2_4_16_8_32_64_128 : Word := [L1, L2, L4, L16, L8, L32, L64, L128]
def w1_2_4_16_8_64_32_128 : Word := [L1, L2, L4, L16, L8, L64, L32, L128]
def w1_2_4_16_8_96_128 : Word := [L1, L2, L4, L16, L8, L96, L128]
def w1_2_4_16_32_8_64_128 : Word := [L1, L2, L4, L16, L32, L8, L64, L128]
def w1_2_4_16_32_64_8_128 : Word := [L1, L2, L4, L16, L32, L64, L8, L128]
def w1_2_4_16_32_72_128 : Word := [L1, L2, L4, L16, L32, L72, L128]
def w1_2_4_16_40_64_128 : Word := [L1, L2, L4, L16, L40, L64, L128]
def w1_2_4_16_64_8_32_128 : Word := [L1, L2, L4, L16, L64, L8, L32, L128]
def w1_2_4_16_64_32_8_128 : Word := [L1, L2, L4, L16, L64, L32, L8, L128]
def w1_2_4_16_64_40_128 : Word := [L1, L2, L4, L16, L64, L40, L128]
def w1_2_4_16_72_32_128 : Word := [L1, L2, L4, L16, L72, L32, L128]
def w1_2_4_16_96_8_128 : Word := [L1, L2, L4, L16, L96, L8, L128]
def w1_2_4_16_104_128 : Word := [L1, L2, L4, L16, L104, L128]
def w1_2_4_24_32_64_128 : Word := [L1, L2, L4, L24, L32, L64, L128]
def w1_2_4_24_64_32_128 : Word := [L1, L2, L4, L24, L64, L32, L128]
def w1_2_4_24_96_128 : Word := [L1, L2, L4, L24, L96, L128]
def w1_2_16_4_8_32_64_128 : Word := [L1, L2, L16, L4, L8, L32, L64, L128]
def w1_2_16_4_8_64_32_128 : Word := [L1, L2, L16, L4, L8, L64, L32, L128]
def w1_2_16_4_8_96_128 : Word := [L1, L2, L16, L4, L8, L96, L128]
def w1_2_16_4_32_8_64_128 : Word := [L1, L2, L16, L4, L32, L8, L64, L128]
def w1_2_16_4_32_64_8_128 : Word := [L1, L2, L16, L4, L32, L64, L8, L128]
def w1_2_16_4_32_72_128 : Word := [L1, L2, L16, L4, L32, L72, L128]
def w1_2_16_4_40_64_128 : Word := [L1, L2, L16, L4, L40, L64, L128]
def w1_2_16_4_64_8_32_128 : Word := [L1, L2, L16, L4, L64, L8, L32, L128]
def w1_2_16_4_64_32_8_128 : Word := [L1, L2, L16, L4, L64, L32, L8, L128]
def w1_2_16_4_64_40_128 : Word := [L1, L2, L16, L4, L64, L40, L128]
def w1_2_16_4_72_32_128 : Word := [L1, L2, L16, L4, L72, L32, L128]
def w1_2_16_4_96_8_128 : Word := [L1, L2, L16, L4, L96, L8, L128]
def w1_2_16_4_104_128 : Word := [L1, L2, L16, L4, L104, L128]
def w1_2_16_32_4_8_64_128 : Word := [L1, L2, L16, L32, L4, L8, L64, L128]
def w1_2_16_32_4_64_8_128 : Word := [L1, L2, L16, L32, L4, L64, L8, L128]
def w1_2_16_32_4_72_128 : Word := [L1, L2, L16, L32, L4, L72, L128]
def w1_2_16_36_8_64_128 : Word := [L1, L2, L16, L36, L8, L64, L128]
def w1_2_16_36_64_8_128 : Word := [L1, L2, L16, L36, L64, L8, L128]
def w1_2_16_36_72_128 : Word := [L1, L2, L16, L36, L72, L128]
def w1_2_20_8_32_64_128 : Word := [L1, L2, L20, L8, L32, L64, L128]
def w1_2_20_8_64_32_128 : Word := [L1, L2, L20, L8, L64, L32, L128]
def w1_2_20_8_96_128 : Word := [L1, L2, L20, L8, L96, L128]
def w1_2_20_32_8_64_128 : Word := [L1, L2, L20, L32, L8, L64, L128]
def w1_2_20_32_64_8_128 : Word := [L1, L2, L20, L32, L64, L8, L128]
def w1_2_20_32_72_128 : Word := [L1, L2, L20, L32, L72, L128]
def w1_2_20_40_64_128 : Word := [L1, L2, L20, L40, L64, L128]
def w1_2_20_64_8_32_128 : Word := [L1, L2, L20, L64, L8, L32, L128]
def w1_2_20_64_32_8_128 : Word := [L1, L2, L20, L64, L32, L8, L128]
def w1_2_20_64_40_128 : Word := [L1, L2, L20, L64, L40, L128]
def w1_2_20_72_32_128 : Word := [L1, L2, L20, L72, L32, L128]
def w1_2_20_96_8_128 : Word := [L1, L2, L20, L96, L8, L128]
def w1_2_20_104_128 : Word := [L1, L2, L20, L104, L128]
def w1_4_2_8_16_32_64_128 : Word := [L1, L4, L2, L8, L16, L32, L64, L128]
def w1_4_2_8_16_64_32_128 : Word := [L1, L4, L2, L8, L16, L64, L32, L128]
def w1_4_2_8_16_96_128 : Word := [L1, L4, L2, L8, L16, L96, L128]
def w1_4_2_16_8_32_64_128 : Word := [L1, L4, L2, L16, L8, L32, L64, L128]
def w1_4_2_16_8_64_32_128 : Word := [L1, L4, L2, L16, L8, L64, L32, L128]
def w1_4_2_16_8_96_128 : Word := [L1, L4, L2, L16, L8, L96, L128]
def w1_4_2_16_32_8_64_128 : Word := [L1, L4, L2, L16, L32, L8, L64, L128]
def w1_4_2_16_32_64_8_128 : Word := [L1, L4, L2, L16, L32, L64, L8, L128]
def w1_4_2_16_32_72_128 : Word := [L1, L4, L2, L16, L32, L72, L128]
def w1_4_2_16_40_64_128 : Word := [L1, L4, L2, L16, L40, L64, L128]
def w1_4_2_16_64_8_32_128 : Word := [L1, L4, L2, L16, L64, L8, L32, L128]
def w1_4_2_16_64_32_8_128 : Word := [L1, L4, L2, L16, L64, L32, L8, L128]
def w1_4_2_16_64_40_128 : Word := [L1, L4, L2, L16, L64, L40, L128]
def w1_4_2_16_72_32_128 : Word := [L1, L4, L2, L16, L72, L32, L128]
def w1_4_2_16_96_8_128 : Word := [L1, L4, L2, L16, L96, L8, L128]
def w1_4_2_16_104_128 : Word := [L1, L4, L2, L16, L104, L128]
def w1_4_2_24_32_64_128 : Word := [L1, L4, L2, L24, L32, L64, L128]
def w1_4_2_24_64_32_128 : Word := [L1, L4, L2, L24, L64, L32, L128]
def w1_4_2_24_96_128 : Word := [L1, L4, L2, L24, L96, L128]
def w1_4_16_2_8_32_64_128 : Word := [L1, L4, L16, L2, L8, L32, L64, L128]
def w1_4_16_2_8_64_32_128 : Word := [L1, L4, L16, L2, L8, L64, L32, L128]
def w1_4_16_2_8_96_128 : Word := [L1, L4, L16, L2, L8, L96, L128]
def w1_4_16_2_32_8_64_128 : Word := [L1, L4, L16, L2, L32, L8, L64, L128]
def w1_4_16_2_32_64_8_128 : Word := [L1, L4, L16, L2, L32, L64, L8, L128]
def w1_4_16_2_32_72_128 : Word := [L1, L4, L16, L2, L32, L72, L128]
def w1_4_16_2_40_64_128 : Word := [L1, L4, L16, L2, L40, L64, L128]
def w1_4_16_2_64_8_32_128 : Word := [L1, L4, L16, L2, L64, L8, L32, L128]
def w1_4_16_2_64_32_8_128 : Word := [L1, L4, L16, L2, L64, L32, L8, L128]
def w1_4_16_2_64_40_128 : Word := [L1, L4, L16, L2, L64, L40, L128]
def w1_4_16_2_72_32_128 : Word := [L1, L4, L16, L2, L72, L32, L128]
def w1_4_16_2_96_8_128 : Word := [L1, L4, L16, L2, L96, L8, L128]
def w1_4_16_2_104_128 : Word := [L1, L4, L16, L2, L104, L128]
def w1_4_16_64_2_8_32_128 : Word := [L1, L4, L16, L64, L2, L8, L32, L128]
def w1_4_16_64_2_32_8_128 : Word := [L1, L4, L16, L64, L2, L32, L8, L128]
def w1_4_16_64_2_40_128 : Word := [L1, L4, L16, L64, L2, L40, L128]
def w1_4_16_66_8_32_128 : Word := [L1, L4, L16, L66, L8, L32, L128]
def w1_4_16_66_32_8_128 : Word := [L1, L4, L16, L66, L32, L8, L128]
def w1_4_16_66_40_128 : Word := [L1, L4, L16, L66, L40, L128]
def w1_4_18_8_32_64_128 : Word := [L1, L4, L18, L8, L32, L64, L128]
def w1_4_18_8_64_32_128 : Word := [L1, L4, L18, L8, L64, L32, L128]
def w1_4_18_8_96_128 : Word := [L1, L4, L18, L8, L96, L128]
def w1_4_18_32_8_64_128 : Word := [L1, L4, L18, L32, L8, L64, L128]
def w1_4_18_32_64_8_128 : Word := [L1, L4, L18, L32, L64, L8, L128]
def w1_4_18_32_72_128 : Word := [L1, L4, L18, L32, L72, L128]
def w1_4_18_40_64_128 : Word := [L1, L4, L18, L40, L64, L128]
def w1_4_18_64_8_32_128 : Word := [L1, L4, L18, L64, L8, L32, L128]
def w1_4_18_64_32_8_128 : Word := [L1, L4, L18, L64, L32, L8, L128]
def w1_4_18_64_40_128 : Word := [L1, L4, L18, L64, L40, L128]
def w1_4_18_72_32_128 : Word := [L1, L4, L18, L72, L32, L128]
def w1_4_18_96_8_128 : Word := [L1, L4, L18, L96, L8, L128]
def w1_4_18_104_128 : Word := [L1, L4, L18, L104, L128]
def w1_6_8_16_32_64_128 : Word := [L1, L6, L8, L16, L32, L64, L128]
def w1_6_8_16_64_32_128 : Word := [L1, L6, L8, L16, L64, L32, L128]
def w1_6_8_16_96_128 : Word := [L1, L6, L8, L16, L96, L128]
def w1_6_16_8_32_64_128 : Word := [L1, L6, L16, L8, L32, L64, L128]
def w1_6_16_8_64_32_128 : Word := [L1, L6, L16, L8, L64, L32, L128]
def w1_6_16_8_96_128 : Word := [L1, L6, L16, L8, L96, L128]
def w1_6_16_32_8_64_128 : Word := [L1, L6, L16, L32, L8, L64, L128]
def w1_6_16_32_64_8_128 : Word := [L1, L6, L16, L32, L64, L8, L128]
def w1_6_16_32_72_128 : Word := [L1, L6, L16, L32, L72, L128]
def w1_6_16_40_64_128 : Word := [L1, L6, L16, L40, L64, L128]
def w1_6_16_64_8_32_128 : Word := [L1, L6, L16, L64, L8, L32, L128]
def w1_6_16_64_32_8_128 : Word := [L1, L6, L16, L64, L32, L8, L128]
def w1_6_16_64_40_128 : Word := [L1, L6, L16, L64, L40, L128]
def w1_6_16_72_32_128 : Word := [L1, L6, L16, L72, L32, L128]
def w1_6_16_96_8_128 : Word := [L1, L6, L16, L96, L8, L128]
def w1_6_16_104_128 : Word := [L1, L6, L16, L104, L128]
def w1_6_24_32_64_128 : Word := [L1, L6, L24, L32, L64, L128]
def w1_6_24_64_32_128 : Word := [L1, L6, L24, L64, L32, L128]
def w1_6_24_96_128 : Word := [L1, L6, L24, L96, L128]
def w1_16_2_4_8_32_64_128 : Word := [L1, L16, L2, L4, L8, L32, L64, L128]
def w1_16_2_4_8_64_32_128 : Word := [L1, L16, L2, L4, L8, L64, L32, L128]
def w1_16_2_4_8_96_128 : Word := [L1, L16, L2, L4, L8, L96, L128]
def w1_16_2_4_32_8_64_128 : Word := [L1, L16, L2, L4, L32, L8, L64, L128]
def w1_16_2_4_32_64_8_128 : Word := [L1, L16, L2, L4, L32, L64, L8, L128]
def w1_16_2_4_32_72_128 : Word := [L1, L16, L2, L4, L32, L72, L128]
def w1_16_2_4_40_64_128 : Word := [L1, L16, L2, L4, L40, L64, L128]
def w1_16_2_4_64_8_32_128 : Word := [L1, L16, L2, L4, L64, L8, L32, L128]
def w1_16_2_4_64_32_8_128 : Word := [L1, L16, L2, L4, L64, L32, L8, L128]
def w1_16_2_4_64_40_128 : Word := [L1, L16, L2, L4, L64, L40, L128]
def w1_16_2_4_72_32_128 : Word := [L1, L16, L2, L4, L72, L32, L128]
def w1_16_2_4_96_8_128 : Word := [L1, L16, L2, L4, L96, L8, L128]
def w1_16_2_4_104_128 : Word := [L1, L16, L2, L4, L104, L128]
def w1_16_2_32_4_8_64_128 : Word := [L1, L16, L2, L32, L4, L8, L64, L128]
def w1_16_2_32_4_64_8_128 : Word := [L1, L16, L2, L32, L4, L64, L8, L128]
def w1_16_2_32_4_72_128 : Word := [L1, L16, L2, L32, L4, L72, L128]
def w1_16_2_36_8_64_128 : Word := [L1, L16, L2, L36, L8, L64, L128]
def w1_16_2_36_64_8_128 : Word := [L1, L16, L2, L36, L64, L8, L128]
def w1_16_2_36_72_128 : Word := [L1, L16, L2, L36, L72, L128]
def w1_16_4_2_8_32_64_128 : Word := [L1, L16, L4, L2, L8, L32, L64, L128]
def w1_16_4_2_8_64_32_128 : Word := [L1, L16, L4, L2, L8, L64, L32, L128]
def w1_16_4_2_8_96_128 : Word := [L1, L16, L4, L2, L8, L96, L128]
def w1_16_4_2_32_8_64_128 : Word := [L1, L16, L4, L2, L32, L8, L64, L128]
def w1_16_4_2_32_64_8_128 : Word := [L1, L16, L4, L2, L32, L64, L8, L128]
def w1_16_4_2_32_72_128 : Word := [L1, L16, L4, L2, L32, L72, L128]
def w1_16_4_2_40_64_128 : Word := [L1, L16, L4, L2, L40, L64, L128]
def w1_16_4_2_64_8_32_128 : Word := [L1, L16, L4, L2, L64, L8, L32, L128]
def w1_16_4_2_64_32_8_128 : Word := [L1, L16, L4, L2, L64, L32, L8, L128]
def w1_16_4_2_64_40_128 : Word := [L1, L16, L4, L2, L64, L40, L128]
def w1_16_4_2_72_32_128 : Word := [L1, L16, L4, L2, L72, L32, L128]
def w1_16_4_2_96_8_128 : Word := [L1, L16, L4, L2, L96, L8, L128]
def w1_16_4_2_104_128 : Word := [L1, L16, L4, L2, L104, L128]
def w1_16_4_64_2_8_32_128 : Word := [L1, L16, L4, L64, L2, L8, L32, L128]
def w1_16_4_64_2_32_8_128 : Word := [L1, L16, L4, L64, L2, L32, L8, L128]
def w1_16_4_64_2_40_128 : Word := [L1, L16, L4, L64, L2, L40, L128]
def w1_16_4_66_8_32_128 : Word := [L1, L16, L4, L66, L8, L32, L128]
def w1_16_4_66_32_8_128 : Word := [L1, L16, L4, L66, L32, L8, L128]
def w1_16_4_66_40_128 : Word := [L1, L16, L4, L66, L40, L128]
def w1_16_6_8_32_64_128 : Word := [L1, L16, L6, L8, L32, L64, L128]
def w1_16_6_8_64_32_128 : Word := [L1, L16, L6, L8, L64, L32, L128]
def w1_16_6_8_96_128 : Word := [L1, L16, L6, L8, L96, L128]
def w1_16_6_32_8_64_128 : Word := [L1, L16, L6, L32, L8, L64, L128]
def w1_16_6_32_64_8_128 : Word := [L1, L16, L6, L32, L64, L8, L128]
def w1_16_6_32_72_128 : Word := [L1, L16, L6, L32, L72, L128]
def w1_16_6_40_64_128 : Word := [L1, L16, L6, L40, L64, L128]
def w1_16_6_64_8_32_128 : Word := [L1, L16, L6, L64, L8, L32, L128]
def w1_16_6_64_32_8_128 : Word := [L1, L16, L6, L64, L32, L8, L128]
def w1_16_6_64_40_128 : Word := [L1, L16, L6, L64, L40, L128]
def w1_16_6_72_32_128 : Word := [L1, L16, L6, L72, L32, L128]
def w1_16_6_96_8_128 : Word := [L1, L16, L6, L96, L8, L128]
def w1_16_6_104_128 : Word := [L1, L16, L6, L104, L128]
def w1_18_4_8_32_64_128 : Word := [L1, L18, L4, L8, L32, L64, L128]
def w1_18_4_8_64_32_128 : Word := [L1, L18, L4, L8, L64, L32, L128]
def w1_18_4_8_96_128 : Word := [L1, L18, L4, L8, L96, L128]
def w1_18_4_32_8_64_128 : Word := [L1, L18, L4, L32, L8, L64, L128]
def w1_18_4_32_64_8_128 : Word := [L1, L18, L4, L32, L64, L8, L128]
def w1_18_4_32_72_128 : Word := [L1, L18, L4, L32, L72, L128]
def w1_18_4_40_64_128 : Word := [L1, L18, L4, L40, L64, L128]
def w1_18_4_64_8_32_128 : Word := [L1, L18, L4, L64, L8, L32, L128]
def w1_18_4_64_32_8_128 : Word := [L1, L18, L4, L64, L32, L8, L128]
def w1_18_4_64_40_128 : Word := [L1, L18, L4, L64, L40, L128]
def w1_18_4_72_32_128 : Word := [L1, L18, L4, L72, L32, L128]
def w1_18_4_96_8_128 : Word := [L1, L18, L4, L96, L8, L128]
def w1_18_4_104_128 : Word := [L1, L18, L4, L104, L128]
def w1_18_32_4_8_64_128 : Word := [L1, L18, L32, L4, L8, L64, L128]
def w1_18_32_4_64_8_128 : Word := [L1, L18, L32, L4, L64, L8, L128]
def w1_18_32_4_72_128 : Word := [L1, L18, L32, L4, L72, L128]
def w1_18_36_8_64_128 : Word := [L1, L18, L36, L8, L64, L128]
def w1_18_36_64_8_128 : Word := [L1, L18, L36, L64, L8, L128]
def w1_18_36_72_128 : Word := [L1, L18, L36, L72, L128]
def w1_20_2_8_32_64_128 : Word := [L1, L20, L2, L8, L32, L64, L128]
def w1_20_2_8_64_32_128 : Word := [L1, L20, L2, L8, L64, L32, L128]
def w1_20_2_8_96_128 : Word := [L1, L20, L2, L8, L96, L128]
def w1_20_2_32_8_64_128 : Word := [L1, L20, L2, L32, L8, L64, L128]
def w1_20_2_32_64_8_128 : Word := [L1, L20, L2, L32, L64, L8, L128]
def w1_20_2_32_72_128 : Word := [L1, L20, L2, L32, L72, L128]
def w1_20_2_40_64_128 : Word := [L1, L20, L2, L40, L64, L128]
def w1_20_2_64_8_32_128 : Word := [L1, L20, L2, L64, L8, L32, L128]
def w1_20_2_64_32_8_128 : Word := [L1, L20, L2, L64, L32, L8, L128]
def w1_20_2_64_40_128 : Word := [L1, L20, L2, L64, L40, L128]
def w1_20_2_72_32_128 : Word := [L1, L20, L2, L72, L32, L128]
def w1_20_2_96_8_128 : Word := [L1, L20, L2, L96, L8, L128]
def w1_20_2_104_128 : Word := [L1, L20, L2, L104, L128]
def w1_20_64_2_8_32_128 : Word := [L1, L20, L64, L2, L8, L32, L128]
def w1_20_64_2_32_8_128 : Word := [L1, L20, L64, L2, L32, L8, L128]
def w1_20_64_2_40_128 : Word := [L1, L20, L64, L2, L40, L128]
def w1_20_66_8_32_128 : Word := [L1, L20, L66, L8, L32, L128]
def w1_20_66_32_8_128 : Word := [L1, L20, L66, L32, L8, L128]
def w1_20_66_40_128 : Word := [L1, L20, L66, L40, L128]
def w1_22_8_32_64_128 : Word := [L1, L22, L8, L32, L64, L128]
def w1_22_8_64_32_128 : Word := [L1, L22, L8, L64, L32, L128]
def w1_22_8_96_128 : Word := [L1, L22, L8, L96, L128]
def w1_22_32_8_64_128 : Word := [L1, L22, L32, L8, L64, L128]
def w1_22_32_64_8_128 : Word := [L1, L22, L32, L64, L8, L128]
def w1_22_32_72_128 : Word := [L1, L22, L32, L72, L128]
def w1_22_40_64_128 : Word := [L1, L22, L40, L64, L128]
def w1_22_64_8_32_128 : Word := [L1, L22, L64, L8, L32, L128]
def w1_22_64_32_8_128 : Word := [L1, L22, L64, L32, L8, L128]
def w1_22_64_40_128 : Word := [L1, L22, L64, L40, L128]
def w1_22_72_32_128 : Word := [L1, L22, L72, L32, L128]
def w1_22_96_8_128 : Word := [L1, L22, L96, L8, L128]
def w1_22_104_128 : Word := [L1, L22, L104, L128]
private theorem zz1w : Content.packed touch w1_2_4_8_16_32_64_128 = w1_4_2_16_32_64_8_128 := by
  simp only [w1_2_4_8_16_32_64_128, w1_4_2_16_32_64_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_8, t8_16, t8_32, t8_64, t8_128]
private theorem zz1v : Content.packed touch w1_2_4_8_16_64_32_128 = w1_4_2_16_64_32_8_128 := by
  simp only [w1_2_4_8_16_64_32_128, w1_4_2_16_64_32_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_8, t8_16, t8_64, t8_32, t8_128]
private theorem zz7w : Content.packed touch w1_2_4_8_16_96_128 = w1_4_2_16_96_8_128 := by
  simp only [w1_2_4_8_16_96_128, w1_4_2_16_96_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_8, t8_16, t8_96, t8_128]
private theorem zz1y : Content.packed touch w1_2_4_16_8_32_64_128 = w1_4_16_2_32_64_8_128 := by
  simp only [w1_2_4_16_8_32_64_128, w1_4_16_2_32_64_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_8, t8_32, t8_64, t8_128]
private theorem zz1x : Content.packed touch w1_2_4_16_8_64_32_128 = w1_4_16_2_64_32_8_128 := by
  simp only [w1_2_4_16_8_64_32_128, w1_4_16_2_64_32_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_8, t8_64, t8_32, t8_128]
private theorem zz7y : Content.packed touch w1_2_4_16_8_96_128 = w1_4_16_2_96_8_128 := by
  simp only [w1_2_4_16_8_96_128, w1_4_16_2_96_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_8, t8_96, t8_128]
private theorem zz21 : Content.packed touch w1_2_4_16_32_8_64_128 = w1_4_16_2_8_64_32_128 := by
  simp only [w1_2_4_16_32_8_64_128, w1_4_16_2_8_64_32_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_32, t32_8, t32_64, t32_128]
private theorem zz22 : Content.packed touch w1_2_4_16_32_64_8_128 = w1_4_16_2_64_8_32_128 := by
  simp only [w1_2_4_16_32_64_8_128, w1_4_16_2_64_8_32_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_32, t32_64, t32_8, t32_128]
private theorem zz5y : Content.packed touch w1_2_4_16_32_72_128 = w1_4_16_2_72_32_128 := by
  simp only [w1_2_4_16_32_72_128, w1_4_16_2_72_32_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_32, t32_72, t32_128]
private theorem zz5x : Content.packed touch w1_2_4_16_40_64_128 = w1_4_16_2_64_40_128 := by
  simp only [w1_2_4_16_40_64_128, w1_4_16_2_64_40_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_40, t40_64, t40_128]
private theorem zz1z : Content.packed touch w1_2_4_16_64_8_32_128 = w1_4_16_64_2_32_8_128 := by
  simp only [w1_2_4_16_64_8_32_128, w1_4_16_64_2_32_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_64, t2_8, t8_32, t8_128]
private theorem zz20 : Content.packed touch w1_2_4_16_64_32_8_128 = w1_4_16_64_2_8_32_128 := by
  simp only [w1_2_4_16_64_32_8_128, w1_4_16_64_2_8_32_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_64, t2_32, t32_8, t32_128]
private theorem zz5w : Content.packed touch w1_2_4_16_64_40_128 = w1_4_16_64_2_40_128 := by
  simp only [w1_2_4_16_64_40_128, w1_4_16_64_2_40_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_64, t2_40, t40_128]
private theorem zz5v : Content.packed touch w1_2_4_16_72_32_128 = w1_4_16_66_32_8_128 := by
  simp only [w1_2_4_16_72_32_128, w1_4_16_66_32_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_72, t8_32, t8_128]
private theorem zz7x : Content.packed touch w1_2_4_16_96_8_128 = w1_4_16_66_8_32_128 := by
  simp only [w1_2_4_16_96_8_128, w1_4_16_66_8_32_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_96, t32_8, t32_128]
private theorem zz9u : Content.packed touch w1_2_4_16_104_128 = w1_4_16_66_40_128 := by
  simp only [w1_2_4_16_104_128, w1_4_16_66_40_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_16, t2_104, t40_128]
private theorem zz5u : Content.packed touch w1_2_4_24_32_64_128 = w1_4_18_32_64_8_128 := by
  simp only [w1_2_4_24_32_64_128, w1_4_18_32_64_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_24, t8_32, t8_64, t8_128]
private theorem zz5t : Content.packed touch w1_2_4_24_64_32_128 = w1_4_18_64_32_8_128 := by
  simp only [w1_2_4_24_64_32_128, w1_4_18_64_32_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_24, t8_64, t8_32, t8_128]
private theorem edge_w1_2_4_24_96_128 : Content.packed touch w1_2_4_24_96_128 = w1_4_18_96_8_128 := by
  simp only [w1_2_4_24_96_128, w1_4_18_96_8_128, Content.packed, Content.packedScan, t1_2, t2_4, t2_24, t8_96, t8_128]
private theorem zz24 : Content.packed touch w1_2_16_4_8_32_64_128 = w1_16_4_2_32_64_8_128 := by
  simp only [w1_2_16_4_8_32_64_128, w1_16_4_2_32_64_8_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_8, t8_32, t8_64, t8_128]
private theorem zz23 : Content.packed touch w1_2_16_4_8_64_32_128 = w1_16_4_2_64_32_8_128 := by
  simp only [w1_2_16_4_8_64_32_128, w1_16_4_2_64_32_8_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_8, t8_64, t8_32, t8_128]
private theorem zz80 : Content.packed touch w1_2_16_4_8_96_128 = w1_16_4_2_96_8_128 := by
  simp only [w1_2_16_4_8_96_128, w1_16_4_2_96_8_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_8, t8_96, t8_128]
private theorem zz27 : Content.packed touch w1_2_16_4_32_8_64_128 = w1_16_4_2_8_64_32_128 := by
  simp only [w1_2_16_4_32_8_64_128, w1_16_4_2_8_64_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_32, t32_8, t32_64, t32_128]
private theorem zz28 : Content.packed touch w1_2_16_4_32_64_8_128 = w1_16_4_2_64_8_32_128 := by
  simp only [w1_2_16_4_32_64_8_128, w1_16_4_2_64_8_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_32, t32_64, t32_8, t32_128]
private theorem zz68 : Content.packed touch w1_2_16_4_32_72_128 = w1_16_4_2_72_32_128 := by
  simp only [w1_2_16_4_32_72_128, w1_16_4_2_72_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_32, t32_72, t32_128]
private theorem zz67 : Content.packed touch w1_2_16_4_40_64_128 = w1_16_4_2_64_40_128 := by
  simp only [w1_2_16_4_40_64_128, w1_16_4_2_64_40_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_40, t40_64, t40_128]
private theorem zz25 : Content.packed touch w1_2_16_4_64_8_32_128 = w1_16_4_64_2_32_8_128 := by
  simp only [w1_2_16_4_64_8_32_128, w1_16_4_64_2_32_8_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_64, t2_8, t8_32, t8_128]
private theorem zz26 : Content.packed touch w1_2_16_4_64_32_8_128 = w1_16_4_64_2_8_32_128 := by
  simp only [w1_2_16_4_64_32_8_128, w1_16_4_64_2_8_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_64, t2_32, t32_8, t32_128]
private theorem zz66 : Content.packed touch w1_2_16_4_64_40_128 = w1_16_4_64_2_40_128 := by
  simp only [w1_2_16_4_64_40_128, w1_16_4_64_2_40_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_64, t2_40, t40_128]
private theorem zz65 : Content.packed touch w1_2_16_4_72_32_128 = w1_16_4_66_32_8_128 := by
  simp only [w1_2_16_4_72_32_128, w1_16_4_66_32_8_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_72, t8_32, t8_128]
private theorem zz7z : Content.packed touch w1_2_16_4_96_8_128 = w1_16_4_66_8_32_128 := by
  simp only [w1_2_16_4_96_8_128, w1_16_4_66_8_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_96, t32_8, t32_128]
private theorem zz9z : Content.packed touch w1_2_16_4_104_128 = w1_16_4_66_40_128 := by
  simp only [w1_2_16_4_104_128, w1_16_4_66_40_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_4, t2_104, t40_128]
private theorem zz29 : Content.packed touch w1_2_16_32_4_8_64_128 = w1_16_2_4_8_64_32_128 := by
  simp only [w1_2_16_32_4_8_64_128, w1_16_2_4_8_64_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_32, t32_4, t32_8, t32_64, t32_128]
private theorem zz2a : Content.packed touch w1_2_16_32_4_64_8_128 = w1_16_2_4_64_8_32_128 := by
  simp only [w1_2_16_32_4_64_8_128, w1_16_2_4_64_8_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_32, t32_4, t32_64, t32_8, t32_128]
private theorem zz6b : Content.packed touch w1_2_16_32_4_72_128 = w1_16_2_4_72_32_128 := by
  simp only [w1_2_16_32_4_72_128, w1_16_2_4_72_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_32, t32_4, t32_72, t32_128]
private theorem zz69 : Content.packed touch w1_2_16_36_8_64_128 = w1_16_6_8_64_32_128 := by
  simp only [w1_2_16_36_8_64_128, w1_16_6_8_64_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_36, t32_8, t32_64, t32_128]
private theorem zz6a : Content.packed touch w1_2_16_36_64_8_128 = w1_16_6_64_8_32_128 := by
  simp only [w1_2_16_36_64_8_128, w1_16_6_64_8_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_36, t32_64, t32_8, t32_128]
private theorem zza0 : Content.packed touch w1_2_16_36_72_128 = w1_16_6_72_32_128 := by
  simp only [w1_2_16_36_72_128, w1_16_6_72_32_128, Content.packed, Content.packedScan, t1_2, t2_16, t2_36, t32_72, t32_128]
private theorem zz60 : Content.packed touch w1_2_20_8_32_64_128 = w1_20_2_32_64_8_128 := by
  simp only [w1_2_20_8_32_64_128, w1_20_2_32_64_8_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_8, t8_32, t8_64, t8_128]
private theorem zz5z : Content.packed touch w1_2_20_8_64_32_128 = w1_20_2_64_32_8_128 := by
  simp only [w1_2_20_8_64_32_128, w1_20_2_64_32_8_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_8, t8_64, t8_32, t8_128]
private theorem edge_w1_2_20_8_96_128 : Content.packed touch w1_2_20_8_96_128 = w1_20_2_96_8_128 := by
  simp only [w1_2_20_8_96_128, w1_20_2_96_8_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_8, t8_96, t8_128]
private theorem zz63 : Content.packed touch w1_2_20_32_8_64_128 = w1_20_2_8_64_32_128 := by
  simp only [w1_2_20_32_8_64_128, w1_20_2_8_64_32_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_32, t32_8, t32_64, t32_128]
private theorem zz64 : Content.packed touch w1_2_20_32_64_8_128 = w1_20_2_64_8_32_128 := by
  simp only [w1_2_20_32_64_8_128, w1_20_2_64_8_32_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_32, t32_64, t32_8, t32_128]
private theorem zz9y : Content.packed touch w1_2_20_32_72_128 = w1_20_2_72_32_128 := by
  simp only [w1_2_20_32_72_128, w1_20_2_72_32_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_32, t32_72, t32_128]
private theorem zz9x : Content.packed touch w1_2_20_40_64_128 = w1_20_2_64_40_128 := by
  simp only [w1_2_20_40_64_128, w1_20_2_64_40_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_40, t40_64, t40_128]
private theorem zz61 : Content.packed touch w1_2_20_64_8_32_128 = w1_20_64_2_32_8_128 := by
  simp only [w1_2_20_64_8_32_128, w1_20_64_2_32_8_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_64, t2_8, t8_32, t8_128]
private theorem zz62 : Content.packed touch w1_2_20_64_32_8_128 = w1_20_64_2_8_32_128 := by
  simp only [w1_2_20_64_32_8_128, w1_20_64_2_8_32_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_64, t2_32, t32_8, t32_128]
private theorem zz9w : Content.packed touch w1_2_20_64_40_128 = w1_20_64_2_40_128 := by
  simp only [w1_2_20_64_40_128, w1_20_64_2_40_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_64, t2_40, t40_128]
private theorem zz9v : Content.packed touch w1_2_20_72_32_128 = w1_20_66_32_8_128 := by
  simp only [w1_2_20_72_32_128, w1_20_66_32_8_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_72, t8_32, t8_128]
private theorem edge_w1_2_20_96_8_128 : Content.packed touch w1_2_20_96_8_128 = w1_20_66_8_32_128 := by
  simp only [w1_2_20_96_8_128, w1_20_66_8_32_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_96, t32_8, t32_128]
private theorem edge_w1_2_20_104_128 : Content.packed touch w1_2_20_104_128 = w1_20_66_40_128 := by
  simp only [w1_2_20_104_128, w1_20_66_40_128, Content.packed, Content.packedScan, t1_2, t2_20, t2_104, t40_128]
private theorem zz1g : Content.packed touch w1_4_2_8_16_32_64_128 = w1_2_4_16_32_64_8_128 := by
  simp only [w1_4_2_8_16_32_64_128, w1_2_4_16_32_64_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_8, t8_16, t8_32, t8_64, t8_128]
private theorem zz1f : Content.packed touch w1_4_2_8_16_64_32_128 = w1_2_4_16_64_32_8_128 := by
  simp only [w1_4_2_8_16_64_32_128, w1_2_4_16_64_32_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_8, t8_16, t8_64, t8_32, t8_128]
private theorem zz7r : Content.packed touch w1_4_2_8_16_96_128 = w1_2_4_16_96_8_128 := by
  simp only [w1_4_2_8_16_96_128, w1_2_4_16_96_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_8, t8_16, t8_96, t8_128]
private theorem zz1i : Content.packed touch w1_4_2_16_8_32_64_128 = w1_2_16_4_32_64_8_128 := by
  simp only [w1_4_2_16_8_32_64_128, w1_2_16_4_32_64_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_8, t8_32, t8_64, t8_128]
private theorem zz1h : Content.packed touch w1_4_2_16_8_64_32_128 = w1_2_16_4_64_32_8_128 := by
  simp only [w1_4_2_16_8_64_32_128, w1_2_16_4_64_32_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_8, t8_64, t8_32, t8_128]
private theorem zz7t : Content.packed touch w1_4_2_16_8_96_128 = w1_2_16_4_96_8_128 := by
  simp only [w1_4_2_16_8_96_128, w1_2_16_4_96_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_8, t8_96, t8_128]
private theorem zz1l : Content.packed touch w1_4_2_16_32_8_64_128 = w1_2_16_32_4_64_8_128 := by
  simp only [w1_4_2_16_32_8_64_128, w1_2_16_32_4_64_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_32, t4_8, t8_64, t8_128]
private theorem zz1m : Content.packed touch w1_4_2_16_32_64_8_128 = w1_2_16_32_4_8_64_128 := by
  simp only [w1_4_2_16_32_64_8_128, w1_2_16_32_4_8_64_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_32, t4_64, t64_8, t64_128]
private theorem zz5f : Content.packed touch w1_4_2_16_32_72_128 = w1_2_16_32_4_72_128 := by
  simp only [w1_4_2_16_32_72_128, w1_2_16_32_4_72_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_32, t4_72, t72_128]
private theorem zz5e : Content.packed touch w1_4_2_16_40_64_128 = w1_2_16_36_64_8_128 := by
  simp only [w1_4_2_16_40_64_128, w1_2_16_36_64_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_40, t8_64, t8_128]
private theorem zz1j : Content.packed touch w1_4_2_16_64_8_32_128 = w1_2_16_4_8_32_64_128 := by
  simp only [w1_4_2_16_64_8_32_128, w1_2_16_4_8_32_64_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_64, t64_8, t64_32, t64_128]
private theorem zz1k : Content.packed touch w1_4_2_16_64_32_8_128 = w1_2_16_4_32_8_64_128 := by
  simp only [w1_4_2_16_64_32_8_128, w1_2_16_4_32_8_64_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_64, t64_32, t64_8, t64_128]
private theorem zz5d : Content.packed touch w1_4_2_16_64_40_128 = w1_2_16_4_40_64_128 := by
  simp only [w1_4_2_16_64_40_128, w1_2_16_4_40_64_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_64, t64_40, t64_128]
private theorem zz5c : Content.packed touch w1_4_2_16_72_32_128 = w1_2_16_4_32_72_128 := by
  simp only [w1_4_2_16_72_32_128, w1_2_16_4_32_72_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_72, t72_32, t72_128]
private theorem zz7s : Content.packed touch w1_4_2_16_96_8_128 = w1_2_16_36_8_64_128 := by
  simp only [w1_4_2_16_96_8_128, w1_2_16_36_8_64_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_96, t64_8, t64_128]
private theorem zz9n : Content.packed touch w1_4_2_16_104_128 = w1_2_16_36_72_128 := by
  simp only [w1_4_2_16_104_128, w1_2_16_36_72_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_16, t4_104, t72_128]
private theorem zz5b : Content.packed touch w1_4_2_24_32_64_128 = w1_2_20_32_64_8_128 := by
  simp only [w1_4_2_24_32_64_128, w1_2_20_32_64_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_24, t8_32, t8_64, t8_128]
private theorem zz5a : Content.packed touch w1_4_2_24_64_32_128 = w1_2_20_64_32_8_128 := by
  simp only [w1_4_2_24_64_32_128, w1_2_20_64_32_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_24, t8_64, t8_32, t8_128]
private theorem zzbb : Content.packed touch w1_4_2_24_96_128 = w1_2_20_96_8_128 := by
  simp only [w1_4_2_24_96_128, w1_2_20_96_8_128, Content.packed, Content.packedScan, t1_4, t4_2, t4_24, t8_96, t8_128]
private theorem zz1q : Content.packed touch w1_4_16_2_8_32_64_128 = w1_16_2_4_32_64_8_128 := by
  simp only [w1_4_16_2_8_32_64_128, w1_16_2_4_32_64_8_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_8, t8_32, t8_64, t8_128]
private theorem zz1p : Content.packed touch w1_4_16_2_8_64_32_128 = w1_16_2_4_64_32_8_128 := by
  simp only [w1_4_16_2_8_64_32_128, w1_16_2_4_64_32_8_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_8, t8_64, t8_32, t8_128]
private theorem zz7v : Content.packed touch w1_4_16_2_8_96_128 = w1_16_2_4_96_8_128 := by
  simp only [w1_4_16_2_8_96_128, w1_16_2_4_96_8_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_8, t8_96, t8_128]
private theorem zz1t : Content.packed touch w1_4_16_2_32_8_64_128 = w1_16_2_32_4_64_8_128 := by
  simp only [w1_4_16_2_32_8_64_128, w1_16_2_32_4_64_8_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_32, t4_8, t8_64, t8_128]
private theorem zz1u : Content.packed touch w1_4_16_2_32_64_8_128 = w1_16_2_32_4_8_64_128 := by
  simp only [w1_4_16_2_32_64_8_128, w1_16_2_32_4_8_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_32, t4_64, t64_8, t64_128]
private theorem zz5s : Content.packed touch w1_4_16_2_32_72_128 = w1_16_2_32_4_72_128 := by
  simp only [w1_4_16_2_32_72_128, w1_16_2_32_4_72_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_32, t4_72, t72_128]
private theorem zz5r : Content.packed touch w1_4_16_2_40_64_128 = w1_16_2_36_64_8_128 := by
  simp only [w1_4_16_2_40_64_128, w1_16_2_36_64_8_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_40, t8_64, t8_128]
private theorem zz1r : Content.packed touch w1_4_16_2_64_8_32_128 = w1_16_2_4_8_32_64_128 := by
  simp only [w1_4_16_2_64_8_32_128, w1_16_2_4_8_32_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_64, t64_8, t64_32, t64_128]
private theorem zz1s : Content.packed touch w1_4_16_2_64_32_8_128 = w1_16_2_4_32_8_64_128 := by
  simp only [w1_4_16_2_64_32_8_128, w1_16_2_4_32_8_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_64, t64_32, t64_8, t64_128]
private theorem zz5q : Content.packed touch w1_4_16_2_64_40_128 = w1_16_2_4_40_64_128 := by
  simp only [w1_4_16_2_64_40_128, w1_16_2_4_40_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_64, t64_40, t64_128]
private theorem zz5p : Content.packed touch w1_4_16_2_72_32_128 = w1_16_2_4_32_72_128 := by
  simp only [w1_4_16_2_72_32_128, w1_16_2_4_32_72_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_72, t72_32, t72_128]
private theorem zz7u : Content.packed touch w1_4_16_2_96_8_128 = w1_16_2_36_8_64_128 := by
  simp only [w1_4_16_2_96_8_128, w1_16_2_36_8_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_96, t64_8, t64_128]
private theorem zz9t : Content.packed touch w1_4_16_2_104_128 = w1_16_2_36_72_128 := by
  simp only [w1_4_16_2_104_128, w1_16_2_36_72_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_2, t4_104, t72_128]
private theorem zz1n : Content.packed touch w1_4_16_64_2_8_32_128 = w1_16_4_2_8_32_64_128 := by
  simp only [w1_4_16_64_2_8_32_128, w1_16_4_2_8_32_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_64, t64_2, t64_8, t64_32, t64_128]
private theorem zz1o : Content.packed touch w1_4_16_64_2_32_8_128 = w1_16_4_2_32_8_64_128 := by
  simp only [w1_4_16_64_2_32_8_128, w1_16_4_2_32_8_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_64, t64_2, t64_32, t64_8, t64_128]
private theorem zz5o : Content.packed touch w1_4_16_64_2_40_128 = w1_16_4_2_40_64_128 := by
  simp only [w1_4_16_64_2_40_128, w1_16_4_2_40_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_64, t64_2, t64_40, t64_128]
private theorem zz5m : Content.packed touch w1_4_16_66_8_32_128 = w1_16_6_8_32_64_128 := by
  simp only [w1_4_16_66_8_32_128, w1_16_6_8_32_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_66, t64_8, t64_32, t64_128]
private theorem zz5n : Content.packed touch w1_4_16_66_32_8_128 = w1_16_6_32_8_64_128 := by
  simp only [w1_4_16_66_32_8_128, w1_16_6_32_8_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_66, t64_32, t64_8, t64_128]
private theorem zz9s : Content.packed touch w1_4_16_66_40_128 = w1_16_6_40_64_128 := by
  simp only [w1_4_16_66_40_128, w1_16_6_40_64_128, Content.packed, Content.packedScan, t1_4, t4_16, t4_66, t64_40, t64_128]
private theorem zz5h : Content.packed touch w1_4_18_8_32_64_128 = w1_18_4_32_64_8_128 := by
  simp only [w1_4_18_8_32_64_128, w1_18_4_32_64_8_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_8, t8_32, t8_64, t8_128]
private theorem zz5g : Content.packed touch w1_4_18_8_64_32_128 = w1_18_4_64_32_8_128 := by
  simp only [w1_4_18_8_64_32_128, w1_18_4_64_32_8_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_8, t8_64, t8_32, t8_128]
private theorem edge_w1_4_18_8_96_128 : Content.packed touch w1_4_18_8_96_128 = w1_18_4_96_8_128 := by
  simp only [w1_4_18_8_96_128, w1_18_4_96_8_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_8, t8_96, t8_128]
private theorem zz5k : Content.packed touch w1_4_18_32_8_64_128 = w1_18_32_4_64_8_128 := by
  simp only [w1_4_18_32_8_64_128, w1_18_32_4_64_8_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_32, t4_8, t8_64, t8_128]
private theorem zz5l : Content.packed touch w1_4_18_32_64_8_128 = w1_18_32_4_8_64_128 := by
  simp only [w1_4_18_32_64_8_128, w1_18_32_4_8_64_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_32, t4_64, t64_8, t64_128]
private theorem zz9r : Content.packed touch w1_4_18_32_72_128 = w1_18_32_4_72_128 := by
  simp only [w1_4_18_32_72_128, w1_18_32_4_72_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_32, t4_72, t72_128]
private theorem zz9q : Content.packed touch w1_4_18_40_64_128 = w1_18_36_64_8_128 := by
  simp only [w1_4_18_40_64_128, w1_18_36_64_8_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_40, t8_64, t8_128]
private theorem zz5i : Content.packed touch w1_4_18_64_8_32_128 = w1_18_4_8_32_64_128 := by
  simp only [w1_4_18_64_8_32_128, w1_18_4_8_32_64_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_64, t64_8, t64_32, t64_128]
private theorem zz5j : Content.packed touch w1_4_18_64_32_8_128 = w1_18_4_32_8_64_128 := by
  simp only [w1_4_18_64_32_8_128, w1_18_4_32_8_64_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_64, t64_32, t64_8, t64_128]
private theorem zz9p : Content.packed touch w1_4_18_64_40_128 = w1_18_4_40_64_128 := by
  simp only [w1_4_18_64_40_128, w1_18_4_40_64_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_64, t64_40, t64_128]
private theorem zz9o : Content.packed touch w1_4_18_72_32_128 = w1_18_4_32_72_128 := by
  simp only [w1_4_18_72_32_128, w1_18_4_32_72_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_72, t72_32, t72_128]
private theorem edge_w1_4_18_96_8_128 : Content.packed touch w1_4_18_96_8_128 = w1_18_36_8_64_128 := by
  simp only [w1_4_18_96_8_128, w1_18_36_8_64_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_96, t64_8, t64_128]
private theorem edge_w1_4_18_104_128 : Content.packed touch w1_4_18_104_128 = w1_18_36_72_128 := by
  simp only [w1_4_18_104_128, w1_18_36_72_128, Content.packed, Content.packedScan, t1_4, t4_18, t4_104, t72_128]
private theorem zz53 : Content.packed touch w1_6_8_16_32_64_128 = w1_6_16_32_64_8_128 := by
  simp only [w1_6_8_16_32_64_128, w1_6_16_32_64_8_128, Content.packed, Content.packedScan, t1_6, t6_8, t8_16, t8_32, t8_64, t8_128]
private theorem zz52 : Content.packed touch w1_6_8_16_64_32_128 = w1_6_16_64_32_8_128 := by
  simp only [w1_6_8_16_64_32_128, w1_6_16_64_32_8_128, Content.packed, Content.packedScan, t1_6, t6_8, t8_16, t8_64, t8_32, t8_128]
private theorem zzb8 : Content.packed touch w1_6_8_16_96_128 = w1_6_16_96_8_128 := by
  simp only [w1_6_8_16_96_128, w1_6_16_96_8_128, Content.packed, Content.packedScan, t1_6, t6_8, t8_16, t8_96, t8_128]
private theorem zz55 : Content.packed touch w1_6_16_8_32_64_128 = w1_16_6_32_64_8_128 := by
  simp only [w1_6_16_8_32_64_128, w1_16_6_32_64_8_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_8, t8_32, t8_64, t8_128]
private theorem zz54 : Content.packed touch w1_6_16_8_64_32_128 = w1_16_6_64_32_8_128 := by
  simp only [w1_6_16_8_64_32_128, w1_16_6_64_32_8_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_8, t8_64, t8_32, t8_128]
private theorem zzba : Content.packed touch w1_6_16_8_96_128 = w1_16_6_96_8_128 := by
  simp only [w1_6_16_8_96_128, w1_16_6_96_8_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_8, t8_96, t8_128]
private theorem zz58 : Content.packed touch w1_6_16_32_8_64_128 = w1_16_2_4_64_40_128 := by
  simp only [w1_6_16_32_8_64_128, w1_16_2_4_64_40_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_32, t36_8, t40_64, t40_128]
private theorem zz59 : Content.packed touch w1_6_16_32_64_8_128 = w1_16_2_4_8_96_128 := by
  simp only [w1_6_16_32_64_8_128, w1_16_2_4_8_96_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_32, t36_64, t96_8, t96_128]
private theorem zz9m : Content.packed touch w1_6_16_32_72_128 = w1_16_2_4_104_128 := by
  simp only [w1_6_16_32_72_128, w1_16_2_4_104_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_32, t36_72, t104_128]
private theorem zz9l : Content.packed touch w1_6_16_40_64_128 = w1_16_6_64_40_128 := by
  simp only [w1_6_16_40_64_128, w1_16_6_64_40_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_40, t40_64, t40_128]
private theorem zz56 : Content.packed touch w1_6_16_64_8_32_128 = w1_16_4_2_32_72_128 := by
  simp only [w1_6_16_64_8_32_128, w1_16_4_2_32_72_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_64, t66_8, t72_32, t72_128]
private theorem zz57 : Content.packed touch w1_6_16_64_32_8_128 = w1_16_4_2_8_96_128 := by
  simp only [w1_6_16_64_32_8_128, w1_16_4_2_8_96_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_64, t66_32, t96_8, t96_128]
private theorem zz9k : Content.packed touch w1_6_16_64_40_128 = w1_16_4_2_104_128 := by
  simp only [w1_6_16_64_40_128, w1_16_4_2_104_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_64, t66_40, t104_128]
private theorem zz9j : Content.packed touch w1_6_16_72_32_128 = w1_16_6_32_72_128 := by
  simp only [w1_6_16_72_32_128, w1_16_6_32_72_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_72, t72_32, t72_128]
private theorem zzb9 : Content.packed touch w1_6_16_96_8_128 = w1_16_6_8_96_128 := by
  simp only [w1_6_16_96_8_128, w1_16_6_8_96_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_96, t96_8, t96_128]
private theorem edge_w1_6_16_104_128 : Content.packed touch w1_6_16_104_128 = w1_16_6_104_128 := by
  simp only [w1_6_16_104_128, w1_16_6_104_128, Content.packed, Content.packedScan, t1_6, t6_16, t6_104, t104_128]
private theorem zz9i : Content.packed touch w1_6_24_32_64_128 = w1_22_32_64_8_128 := by
  simp only [w1_6_24_32_64_128, w1_22_32_64_8_128, Content.packed, Content.packedScan, t1_6, t6_24, t8_32, t8_64, t8_128]
private theorem zz9h : Content.packed touch w1_6_24_64_32_128 = w1_22_64_32_8_128 := by
  simp only [w1_6_24_64_32_128, w1_22_64_32_8_128, Content.packed, Content.packedScan, t1_6, t6_24, t8_64, t8_32, t8_128]
private theorem edge_w1_6_24_96_128 : Content.packed touch w1_6_24_96_128 = w1_22_96_8_128 := by
  simp only [w1_6_24_96_128, w1_22_96_8_128, Content.packed, Content.packedScan, t1_6, t6_24, t8_96, t8_128]
private theorem zz2k : Content.packed touch w1_16_2_4_8_32_64_128 = w1_2_4_8_16_64_32_128 := by
  simp only [w1_16_2_4_8_32_64_128, w1_2_4_8_16_64_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_8, t16_32, t32_64, t32_128]
private theorem zz2j : Content.packed touch w1_16_2_4_8_64_32_128 = w1_2_4_8_16_32_64_128 := by
  simp only [w1_16_2_4_8_64_32_128, w1_2_4_8_16_32_64_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_8, t16_64, t64_32, t64_128]
private theorem zz84 : Content.packed touch w1_16_2_4_8_96_128 = w1_2_4_8_16_96_128 := by
  simp only [w1_16_2_4_8_96_128, w1_2_4_8_16_96_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_8, t16_96, t96_128]
private theorem zz2n : Content.packed touch w1_16_2_4_32_8_64_128 = w1_2_4_16_8_64_32_128 := by
  simp only [w1_16_2_4_32_8_64_128, w1_2_4_16_8_64_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_32, t32_8, t32_64, t32_128]
private theorem zz2o : Content.packed touch w1_16_2_4_32_64_8_128 = w1_2_4_16_64_8_32_128 := by
  simp only [w1_16_2_4_32_64_8_128, w1_2_4_16_64_8_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_32, t32_64, t32_8, t32_128]
private theorem zz78 : Content.packed touch w1_16_2_4_32_72_128 = w1_2_4_16_72_32_128 := by
  simp only [w1_16_2_4_32_72_128, w1_2_4_16_72_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_32, t32_72, t32_128]
private theorem zz77 : Content.packed touch w1_16_2_4_40_64_128 = w1_2_4_24_64_32_128 := by
  simp only [w1_16_2_4_40_64_128, w1_2_4_24_64_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_40, t32_64, t32_128]
private theorem zz2l : Content.packed touch w1_16_2_4_64_8_32_128 = w1_2_4_16_8_32_64_128 := by
  simp only [w1_16_2_4_64_8_32_128, w1_2_4_16_8_32_64_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_64, t64_8, t64_32, t64_128]
private theorem zz2m : Content.packed touch w1_16_2_4_64_32_8_128 = w1_2_4_16_32_8_64_128 := by
  simp only [w1_16_2_4_64_32_8_128, w1_2_4_16_32_8_64_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_64, t64_32, t64_8, t64_128]
private theorem zz76 : Content.packed touch w1_16_2_4_64_40_128 = w1_2_4_16_40_64_128 := by
  simp only [w1_16_2_4_64_40_128, w1_2_4_16_40_64_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_64, t64_40, t64_128]
private theorem zz75 : Content.packed touch w1_16_2_4_72_32_128 = w1_2_4_24_32_64_128 := by
  simp only [w1_16_2_4_72_32_128, w1_2_4_24_32_64_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_72, t64_32, t64_128]
private theorem zz83 : Content.packed touch w1_16_2_4_96_8_128 = w1_2_4_16_8_96_128 := by
  simp only [w1_16_2_4_96_8_128, w1_2_4_16_8_96_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_96, t96_8, t96_128]
private theorem zzar : Content.packed touch w1_16_2_4_104_128 = w1_2_4_24_96_128 := by
  simp only [w1_16_2_4_104_128, w1_2_4_24_96_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_4, t16_104, t96_128]
private theorem zz2p : Content.packed touch w1_16_2_32_4_8_64_128 = w1_2_16_4_8_64_32_128 := by
  simp only [w1_16_2_32_4_8_64_128, w1_2_16_4_8_64_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_32, t32_4, t32_8, t32_64, t32_128]
private theorem zz2q : Content.packed touch w1_16_2_32_4_64_8_128 = w1_2_16_4_64_8_32_128 := by
  simp only [w1_16_2_32_4_64_8_128, w1_2_16_4_64_8_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_32, t32_4, t32_64, t32_8, t32_128]
private theorem zz7b : Content.packed touch w1_16_2_32_4_72_128 = w1_2_16_4_72_32_128 := by
  simp only [w1_16_2_32_4_72_128, w1_2_16_4_72_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_32, t32_4, t32_72, t32_128]
private theorem zz79 : Content.packed touch w1_16_2_36_8_64_128 = w1_2_20_8_64_32_128 := by
  simp only [w1_16_2_36_8_64_128, w1_2_20_8_64_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_36, t32_8, t32_64, t32_128]
private theorem zz7a : Content.packed touch w1_16_2_36_64_8_128 = w1_2_20_64_8_32_128 := by
  simp only [w1_16_2_36_64_8_128, w1_2_20_64_8_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_36, t32_64, t32_8, t32_128]
private theorem zzas : Content.packed touch w1_16_2_36_72_128 = w1_2_20_72_32_128 := by
  simp only [w1_16_2_36_72_128, w1_2_20_72_32_128, Content.packed, Content.packedScan, t1_16, t16_2, t16_36, t32_72, t32_128]
private theorem zz2e : Content.packed touch w1_16_4_2_8_32_64_128 = w1_4_2_8_16_64_32_128 := by
  simp only [w1_16_4_2_8_32_64_128, w1_4_2_8_16_64_32_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_8, t16_32, t32_64, t32_128]
private theorem zz2d : Content.packed touch w1_16_4_2_8_64_32_128 = w1_4_2_8_16_32_64_128 := by
  simp only [w1_16_4_2_8_64_32_128, w1_4_2_8_16_32_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_8, t16_64, t64_32, t64_128]
private theorem zz82 : Content.packed touch w1_16_4_2_8_96_128 = w1_4_2_8_16_96_128 := by
  simp only [w1_16_4_2_8_96_128, w1_4_2_8_16_96_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_8, t16_96, t96_128]
private theorem zz2h : Content.packed touch w1_16_4_2_32_8_64_128 = w1_4_2_16_8_64_32_128 := by
  simp only [w1_16_4_2_32_8_64_128, w1_4_2_16_8_64_32_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_32, t32_8, t32_64, t32_128]
private theorem zz2i : Content.packed touch w1_16_4_2_32_64_8_128 = w1_4_2_16_64_8_32_128 := by
  simp only [w1_16_4_2_32_64_8_128, w1_4_2_16_64_8_32_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_32, t32_64, t32_8, t32_128]
private theorem zz74 : Content.packed touch w1_16_4_2_32_72_128 = w1_4_2_16_72_32_128 := by
  simp only [w1_16_4_2_32_72_128, w1_4_2_16_72_32_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_32, t32_72, t32_128]
private theorem zz73 : Content.packed touch w1_16_4_2_40_64_128 = w1_4_2_24_64_32_128 := by
  simp only [w1_16_4_2_40_64_128, w1_4_2_24_64_32_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_40, t32_64, t32_128]
private theorem zz2f : Content.packed touch w1_16_4_2_64_8_32_128 = w1_4_2_16_8_32_64_128 := by
  simp only [w1_16_4_2_64_8_32_128, w1_4_2_16_8_32_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_64, t64_8, t64_32, t64_128]
private theorem zz2g : Content.packed touch w1_16_4_2_64_32_8_128 = w1_4_2_16_32_8_64_128 := by
  simp only [w1_16_4_2_64_32_8_128, w1_4_2_16_32_8_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_64, t64_32, t64_8, t64_128]
private theorem zz72 : Content.packed touch w1_16_4_2_64_40_128 = w1_4_2_16_40_64_128 := by
  simp only [w1_16_4_2_64_40_128, w1_4_2_16_40_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_64, t64_40, t64_128]
private theorem zz71 : Content.packed touch w1_16_4_2_72_32_128 = w1_4_2_24_32_64_128 := by
  simp only [w1_16_4_2_72_32_128, w1_4_2_24_32_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_72, t64_32, t64_128]
private theorem zz81 : Content.packed touch w1_16_4_2_96_8_128 = w1_4_2_16_8_96_128 := by
  simp only [w1_16_4_2_96_8_128, w1_4_2_16_8_96_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_96, t96_8, t96_128]
private theorem zzaq : Content.packed touch w1_16_4_2_104_128 = w1_4_2_24_96_128 := by
  simp only [w1_16_4_2_104_128, w1_4_2_24_96_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_2, t16_104, t96_128]
private theorem zz2b : Content.packed touch w1_16_4_64_2_8_32_128 = w1_4_16_2_8_32_64_128 := by
  simp only [w1_16_4_64_2_8_32_128, w1_4_16_2_8_32_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_64, t64_2, t64_8, t64_32, t64_128]
private theorem zz2c : Content.packed touch w1_16_4_64_2_32_8_128 = w1_4_16_2_32_8_64_128 := by
  simp only [w1_16_4_64_2_32_8_128, w1_4_16_2_32_8_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_64, t64_2, t64_32, t64_8, t64_128]
private theorem zz70 : Content.packed touch w1_16_4_64_2_40_128 = w1_4_16_2_40_64_128 := by
  simp only [w1_16_4_64_2_40_128, w1_4_16_2_40_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_64, t64_2, t64_40, t64_128]
private theorem zz6y : Content.packed touch w1_16_4_66_8_32_128 = w1_4_18_8_32_64_128 := by
  simp only [w1_16_4_66_8_32_128, w1_4_18_8_32_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_66, t64_8, t64_32, t64_128]
private theorem zz6z : Content.packed touch w1_16_4_66_32_8_128 = w1_4_18_32_8_64_128 := by
  simp only [w1_16_4_66_32_8_128, w1_4_18_32_8_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_66, t64_32, t64_8, t64_128]
private theorem zzap : Content.packed touch w1_16_4_66_40_128 = w1_4_18_40_64_128 := by
  simp only [w1_16_4_66_40_128, w1_4_18_40_64_128, Content.packed, Content.packedScan, t1_16, t16_4, t16_66, t64_40, t64_128]
private theorem zz6t : Content.packed touch w1_16_6_8_32_64_128 = w1_6_8_16_64_32_128 := by
  simp only [w1_16_6_8_32_64_128, w1_6_8_16_64_32_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_8, t16_32, t32_64, t32_128]
private theorem zz6s : Content.packed touch w1_16_6_8_64_32_128 = w1_6_8_16_32_64_128 := by
  simp only [w1_16_6_8_64_32_128, w1_6_8_16_32_64_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_8, t16_64, t64_32, t64_128]
private theorem edge_w1_16_6_8_96_128 : Content.packed touch w1_16_6_8_96_128 = w1_6_8_16_96_128 := by
  simp only [w1_16_6_8_96_128, w1_6_8_16_96_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_8, t16_96, t96_128]
private theorem zz6w : Content.packed touch w1_16_6_32_8_64_128 = w1_6_16_8_64_32_128 := by
  simp only [w1_16_6_32_8_64_128, w1_6_16_8_64_32_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_32, t32_8, t32_64, t32_128]
private theorem zz6x : Content.packed touch w1_16_6_32_64_8_128 = w1_6_16_64_8_32_128 := by
  simp only [w1_16_6_32_64_8_128, w1_6_16_64_8_32_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_32, t32_64, t32_8, t32_128]
private theorem zzao : Content.packed touch w1_16_6_32_72_128 = w1_6_16_72_32_128 := by
  simp only [w1_16_6_32_72_128, w1_6_16_72_32_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_32, t32_72, t32_128]
private theorem zzan : Content.packed touch w1_16_6_40_64_128 = w1_6_24_64_32_128 := by
  simp only [w1_16_6_40_64_128, w1_6_24_64_32_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_40, t32_64, t32_128]
private theorem zz6u : Content.packed touch w1_16_6_64_8_32_128 = w1_6_16_8_32_64_128 := by
  simp only [w1_16_6_64_8_32_128, w1_6_16_8_32_64_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_64, t64_8, t64_32, t64_128]
private theorem zz6v : Content.packed touch w1_16_6_64_32_8_128 = w1_6_16_32_8_64_128 := by
  simp only [w1_16_6_64_32_8_128, w1_6_16_32_8_64_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_64, t64_32, t64_8, t64_128]
private theorem zzam : Content.packed touch w1_16_6_64_40_128 = w1_6_16_40_64_128 := by
  simp only [w1_16_6_64_40_128, w1_6_16_40_64_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_64, t64_40, t64_128]
private theorem zzal : Content.packed touch w1_16_6_72_32_128 = w1_6_24_32_64_128 := by
  simp only [w1_16_6_72_32_128, w1_6_24_32_64_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_72, t64_32, t64_128]
private theorem edge_w1_16_6_96_8_128 : Content.packed touch w1_16_6_96_8_128 = w1_6_16_8_96_128 := by
  simp only [w1_16_6_96_8_128, w1_6_16_8_96_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_96, t96_8, t96_128]
private theorem edge_w1_16_6_104_128 : Content.packed touch w1_16_6_104_128 = w1_6_24_96_128 := by
  simp only [w1_16_6_104_128, w1_6_24_96_128, Content.packed, Content.packedScan, t1_16, t16_6, t16_104, t96_128]
private theorem zz6l : Content.packed touch w1_18_4_8_32_64_128 = w1_4_2_16_64_40_128 := by
  simp only [w1_18_4_8_32_64_128, w1_4_2_16_64_40_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_8, t24_32, t40_64, t40_128]
private theorem zz6k : Content.packed touch w1_18_4_8_64_32_128 = w1_4_2_16_32_72_128 := by
  simp only [w1_18_4_8_64_32_128, w1_4_2_16_32_72_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_8, t24_64, t72_32, t72_128]
private theorem edge_w1_18_4_8_96_128 : Content.packed touch w1_18_4_8_96_128 = w1_4_2_16_104_128 := by
  simp only [w1_18_4_8_96_128, w1_4_2_16_104_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_8, t24_96, t104_128]
private theorem zz6o : Content.packed touch w1_18_4_32_8_64_128 = w1_4_18_8_64_32_128 := by
  simp only [w1_18_4_32_8_64_128, w1_4_18_8_64_32_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_32, t32_8, t32_64, t32_128]
private theorem zz6p : Content.packed touch w1_18_4_32_64_8_128 = w1_4_18_64_8_32_128 := by
  simp only [w1_18_4_32_64_8_128, w1_4_18_64_8_32_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_32, t32_64, t32_8, t32_128]
private theorem zzah : Content.packed touch w1_18_4_32_72_128 = w1_4_18_72_32_128 := by
  simp only [w1_18_4_32_72_128, w1_4_18_72_32_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_32, t32_72, t32_128]
private theorem zzag : Content.packed touch w1_18_4_40_64_128 = w1_4_18_64_40_128 := by
  simp only [w1_18_4_40_64_128, w1_4_18_64_40_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_40, t40_64, t40_128]
private theorem zz6m : Content.packed touch w1_18_4_64_8_32_128 = w1_4_16_2_32_72_128 := by
  simp only [w1_18_4_64_8_32_128, w1_4_16_2_32_72_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_64, t66_8, t72_32, t72_128]
private theorem zz6n : Content.packed touch w1_18_4_64_32_8_128 = w1_4_16_2_8_96_128 := by
  simp only [w1_18_4_64_32_8_128, w1_4_16_2_8_96_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_64, t66_32, t96_8, t96_128]
private theorem zzaf : Content.packed touch w1_18_4_64_40_128 = w1_4_16_2_104_128 := by
  simp only [w1_18_4_64_40_128, w1_4_16_2_104_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_64, t66_40, t104_128]
private theorem zzae : Content.packed touch w1_18_4_72_32_128 = w1_4_18_32_72_128 := by
  simp only [w1_18_4_72_32_128, w1_4_18_32_72_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_72, t72_32, t72_128]
private theorem edge_w1_18_4_96_8_128 : Content.packed touch w1_18_4_96_8_128 = w1_4_18_8_96_128 := by
  simp only [w1_18_4_96_8_128, w1_4_18_8_96_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_96, t96_8, t96_128]
private theorem edge_w1_18_4_104_128 : Content.packed touch w1_18_4_104_128 = w1_4_18_104_128 := by
  simp only [w1_18_4_104_128, w1_4_18_104_128, Content.packed, Content.packedScan, t1_18, t18_4, t18_104, t104_128]
private theorem zz6q : Content.packed touch w1_18_32_4_8_64_128 = w1_18_4_8_64_32_128 := by
  simp only [w1_18_32_4_8_64_128, w1_18_4_8_64_32_128, Content.packed, Content.packedScan, t1_18, t18_32, t32_4, t32_8, t32_64, t32_128]
private theorem zz6r : Content.packed touch w1_18_32_4_64_8_128 = w1_18_4_64_8_32_128 := by
  simp only [w1_18_32_4_64_8_128, w1_18_4_64_8_32_128, Content.packed, Content.packedScan, t1_18, t18_32, t32_4, t32_64, t32_8, t32_128]
private theorem zzak : Content.packed touch w1_18_32_4_72_128 = w1_18_4_72_32_128 := by
  simp only [w1_18_32_4_72_128, w1_18_4_72_32_128, Content.packed, Content.packedScan, t1_18, t18_32, t32_4, t32_72, t32_128]
private theorem zzai : Content.packed touch w1_18_36_8_64_128 = w1_22_8_64_32_128 := by
  simp only [w1_18_36_8_64_128, w1_22_8_64_32_128, Content.packed, Content.packedScan, t1_18, t18_36, t32_8, t32_64, t32_128]
private theorem zzaj : Content.packed touch w1_18_36_64_8_128 = w1_22_64_8_32_128 := by
  simp only [w1_18_36_64_8_128, w1_22_64_8_32_128, Content.packed, Content.packedScan, t1_18, t18_36, t32_64, t32_8, t32_128]
private theorem edge_w1_18_36_72_128 : Content.packed touch w1_18_36_72_128 = w1_22_72_32_128 := by
  simp only [w1_18_36_72_128, w1_22_72_32_128, Content.packed, Content.packedScan, t1_18, t18_36, t32_72, t32_128]
private theorem zz6f : Content.packed touch w1_20_2_8_32_64_128 = w1_2_4_16_64_40_128 := by
  simp only [w1_20_2_8_32_64_128, w1_2_4_16_64_40_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_8, t24_32, t40_64, t40_128]
private theorem zz6e : Content.packed touch w1_20_2_8_64_32_128 = w1_2_4_16_32_72_128 := by
  simp only [w1_20_2_8_64_32_128, w1_2_4_16_32_72_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_8, t24_64, t72_32, t72_128]
private theorem edge_w1_20_2_8_96_128 : Content.packed touch w1_20_2_8_96_128 = w1_2_4_16_104_128 := by
  simp only [w1_20_2_8_96_128, w1_2_4_16_104_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_8, t24_96, t104_128]
private theorem zz6i : Content.packed touch w1_20_2_32_8_64_128 = w1_2_16_4_64_40_128 := by
  simp only [w1_20_2_32_8_64_128, w1_2_16_4_64_40_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_32, t36_8, t40_64, t40_128]
private theorem zz6j : Content.packed touch w1_20_2_32_64_8_128 = w1_2_16_4_8_96_128 := by
  simp only [w1_20_2_32_64_8_128, w1_2_16_4_8_96_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_32, t36_64, t96_8, t96_128]
private theorem zzad : Content.packed touch w1_20_2_32_72_128 = w1_2_16_4_104_128 := by
  simp only [w1_20_2_32_72_128, w1_2_16_4_104_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_32, t36_72, t104_128]
private theorem zzac : Content.packed touch w1_20_2_40_64_128 = w1_2_20_64_40_128 := by
  simp only [w1_20_2_40_64_128, w1_2_20_64_40_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_40, t40_64, t40_128]
private theorem zz6g : Content.packed touch w1_20_2_64_8_32_128 = w1_2_20_8_32_64_128 := by
  simp only [w1_20_2_64_8_32_128, w1_2_20_8_32_64_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_64, t64_8, t64_32, t64_128]
private theorem zz6h : Content.packed touch w1_20_2_64_32_8_128 = w1_2_20_32_8_64_128 := by
  simp only [w1_20_2_64_32_8_128, w1_2_20_32_8_64_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_64, t64_32, t64_8, t64_128]
private theorem zzab : Content.packed touch w1_20_2_64_40_128 = w1_2_20_40_64_128 := by
  simp only [w1_20_2_64_40_128, w1_2_20_40_64_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_64, t64_40, t64_128]
private theorem zzaa : Content.packed touch w1_20_2_72_32_128 = w1_2_20_32_72_128 := by
  simp only [w1_20_2_72_32_128, w1_2_20_32_72_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_72, t72_32, t72_128]
private theorem edge_w1_20_2_96_8_128 : Content.packed touch w1_20_2_96_8_128 = w1_2_20_8_96_128 := by
  simp only [w1_20_2_96_8_128, w1_2_20_8_96_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_96, t96_8, t96_128]
private theorem edge_w1_20_2_104_128 : Content.packed touch w1_20_2_104_128 = w1_2_20_104_128 := by
  simp only [w1_20_2_104_128, w1_2_20_104_128, Content.packed, Content.packedScan, t1_20, t20_2, t20_104, t104_128]
private theorem zz6c : Content.packed touch w1_20_64_2_8_32_128 = w1_20_2_8_32_64_128 := by
  simp only [w1_20_64_2_8_32_128, w1_20_2_8_32_64_128, Content.packed, Content.packedScan, t1_20, t20_64, t64_2, t64_8, t64_32, t64_128]
private theorem zz6d : Content.packed touch w1_20_64_2_32_8_128 = w1_20_2_32_8_64_128 := by
  simp only [w1_20_64_2_32_8_128, w1_20_2_32_8_64_128, Content.packed, Content.packedScan, t1_20, t20_64, t64_2, t64_32, t64_8, t64_128]
private theorem zza9 : Content.packed touch w1_20_64_2_40_128 = w1_20_2_40_64_128 := by
  simp only [w1_20_64_2_40_128, w1_20_2_40_64_128, Content.packed, Content.packedScan, t1_20, t20_64, t64_2, t64_40, t64_128]
private theorem zza7 : Content.packed touch w1_20_66_8_32_128 = w1_22_8_32_64_128 := by
  simp only [w1_20_66_8_32_128, w1_22_8_32_64_128, Content.packed, Content.packedScan, t1_20, t20_66, t64_8, t64_32, t64_128]
private theorem zza8 : Content.packed touch w1_20_66_32_8_128 = w1_22_32_8_64_128 := by
  simp only [w1_20_66_32_8_128, w1_22_32_8_64_128, Content.packed, Content.packedScan, t1_20, t20_66, t64_32, t64_8, t64_128]
private theorem edge_w1_20_66_40_128 : Content.packed touch w1_20_66_40_128 = w1_22_40_64_128 := by
  simp only [w1_20_66_40_128, w1_22_40_64_128, Content.packed, Content.packedScan, t1_20, t20_66, t64_40, t64_128]
private theorem zza2 : Content.packed touch w1_22_8_32_64_128 = w1_6_16_64_40_128 := by
  simp only [w1_22_8_32_64_128, w1_6_16_64_40_128, Content.packed, Content.packedScan, t1_22, t22_8, t24_32, t40_64, t40_128]
private theorem zza1 : Content.packed touch w1_22_8_64_32_128 = w1_6_16_32_72_128 := by
  simp only [w1_22_8_64_32_128, w1_6_16_32_72_128, Content.packed, Content.packedScan, t1_22, t22_8, t24_64, t72_32, t72_128]
private theorem edge_w1_22_8_96_128 : Content.packed touch w1_22_8_96_128 = w1_6_16_104_128 := by
  simp only [w1_22_8_96_128, w1_6_16_104_128, Content.packed, Content.packedScan, t1_22, t22_8, t24_96, t104_128]
private theorem zza5 : Content.packed touch w1_22_32_8_64_128 = w1_18_4_64_40_128 := by
  simp only [w1_22_32_8_64_128, w1_18_4_64_40_128, Content.packed, Content.packedScan, t1_22, t22_32, t36_8, t40_64, t40_128]
private theorem zza6 : Content.packed touch w1_22_32_64_8_128 = w1_18_4_8_96_128 := by
  simp only [w1_22_32_64_8_128, w1_18_4_8_96_128, Content.packed, Content.packedScan, t1_22, t22_32, t36_64, t96_8, t96_128]
private theorem edge_w1_22_32_72_128 : Content.packed touch w1_22_32_72_128 = w1_18_4_104_128 := by
  simp only [w1_22_32_72_128, w1_18_4_104_128, Content.packed, Content.packedScan, t1_22, t22_32, t36_72, t104_128]
private theorem edge_w1_22_40_64_128 : Content.packed touch w1_22_40_64_128 = w1_22_64_40_128 := by
  simp only [w1_22_40_64_128, w1_22_64_40_128, Content.packed, Content.packedScan, t1_22, t22_40, t40_64, t40_128]
private theorem zza3 : Content.packed touch w1_22_64_8_32_128 = w1_20_2_32_72_128 := by
  simp only [w1_22_64_8_32_128, w1_20_2_32_72_128, Content.packed, Content.packedScan, t1_22, t22_64, t66_8, t72_32, t72_128]
private theorem zza4 : Content.packed touch w1_22_64_32_8_128 = w1_20_2_8_96_128 := by
  simp only [w1_22_64_32_8_128, w1_20_2_8_96_128, Content.packed, Content.packedScan, t1_22, t22_64, t66_32, t96_8, t96_128]
private theorem edge_w1_22_64_40_128 : Content.packed touch w1_22_64_40_128 = w1_20_2_104_128 := by
  simp only [w1_22_64_40_128, w1_20_2_104_128, Content.packed, Content.packedScan, t1_22, t22_64, t66_40, t104_128]
private theorem edge_w1_22_72_32_128 : Content.packed touch w1_22_72_32_128 = w1_22_32_72_128 := by
  simp only [w1_22_72_32_128, w1_22_32_72_128, Content.packed, Content.packedScan, t1_22, t22_72, t72_32, t72_128]
private theorem edge_w1_22_96_8_128 : Content.packed touch w1_22_96_8_128 = w1_22_8_96_128 := by
  simp only [w1_22_96_8_128, w1_22_8_96_128, Content.packed, Content.packedScan, t1_22, t22_96, t96_8, t96_128]
private theorem edge_w1_22_104_128 : Content.packed touch w1_22_104_128 = w1_22_104_128 := by
  simp only [w1_22_104_128, Content.packed, Content.packedScan, t1_22, t22_104, t104_128]
def c0 : List Word := [w1_22_104_128]
theorem cyc_0 : (c0.map (Content.packed touch)) = c0.rotate 1 := by
  simp only [c0,List.map_cons,List.map_nil,edge_w1_22_104_128]
  rfl
def c1 : List Word := [w1_22_40_64_128, w1_22_64_40_128, w1_20_2_104_128, w1_2_20_104_128, w1_20_66_40_128]
theorem cyc_1 : (c1.map (Content.packed touch)) = c1.rotate 1 := by
  simp only [c1,List.map_cons,List.map_nil,edge_w1_22_40_64_128, edge_w1_22_64_40_128, edge_w1_20_2_104_128, edge_w1_2_20_104_128, edge_w1_20_66_40_128]
  rfl
def c2 : List Word := [w1_22_72_32_128, w1_22_32_72_128, w1_18_4_104_128, w1_4_18_104_128, w1_18_36_72_128]
theorem cyc_2 : (c2.map (Content.packed touch)) = c2.rotate 1 := by
  simp only [c2,List.map_cons,List.map_nil,edge_w1_22_72_32_128, edge_w1_22_32_72_128, edge_w1_18_4_104_128, edge_w1_4_18_104_128, edge_w1_18_36_72_128]
  rfl
def c3 : List Word := [w1_22_8_96_128, w1_6_16_104_128, w1_16_6_104_128, w1_6_24_96_128, w1_22_96_8_128]
theorem cyc_3 : (c3.map (Content.packed touch)) = c3.rotate 1 := by
  simp only [c3,List.map_cons,List.map_nil,edge_w1_22_8_96_128, edge_w1_6_16_104_128, edge_w1_16_6_104_128, edge_w1_6_24_96_128, edge_w1_22_96_8_128]
  rfl
def c4 : List Word := [w1_22_8_32_64_128, w1_6_16_64_40_128, w1_16_4_2_104_128, w1_4_2_24_96_128, w1_2_20_96_8_128, w1_20_66_8_32_128]
theorem cyc_4 : (c4.map (Content.packed touch)) = c4.rotate 1 := by
  simp only [c4,List.map_cons,List.map_nil,zza2, zz9k, zzaq, zzbb, edge_w1_2_20_96_8_128, zza7]
  rfl
def c5 : List Word := [w1_22_8_64_32_128, w1_6_16_32_72_128, w1_16_2_4_104_128, w1_2_4_24_96_128, w1_4_18_96_8_128, w1_18_36_8_64_128]
theorem cyc_5 : (c5.map (Content.packed touch)) = c5.rotate 1 := by
  simp only [c5,List.map_cons,List.map_nil,zza1, zz9m, zzar, edge_w1_2_4_24_96_128, edge_w1_4_18_96_8_128, zzai]
  rfl
def c6 : List Word := [w1_6_24_32_64_128, w1_22_32_64_8_128, w1_18_4_8_96_128, w1_4_2_16_104_128, w1_2_16_36_72_128, w1_16_6_72_32_128]
theorem cyc_6 : (c6.map (Content.packed touch)) = c6.rotate 1 := by
  simp only [c6,List.map_cons,List.map_nil,zz9i, zza6, edge_w1_18_4_8_96_128, zz9n, zza0, zzal]
  rfl
def c7 : List Word := [w1_6_24_64_32_128, w1_22_64_32_8_128, w1_20_2_8_96_128, w1_2_4_16_104_128, w1_4_16_66_40_128, w1_16_6_40_64_128]
theorem cyc_7 : (c7.map (Content.packed touch)) = c7.rotate 1 := by
  simp only [c7,List.map_cons,List.map_nil,zz9h, zza4, edge_w1_20_2_8_96_128, zz9u, zz9s, zzan]
  rfl
def c8 : List Word := [w1_6_8_16_96_128, w1_6_16_96_8_128, w1_16_6_8_96_128]
theorem cyc_8 : (c8.map (Content.packed touch)) = c8.rotate 1 := by
  simp only [c8,List.map_cons,List.map_nil,zzb8, zzb9, edge_w1_16_6_8_96_128]
  rfl
def c9 : List Word := [w1_22_32_8_64_128, w1_18_4_64_40_128, w1_4_16_2_104_128, w1_16_2_36_72_128, w1_2_20_72_32_128, w1_20_66_32_8_128]
theorem cyc_9 : (c9.map (Content.packed touch)) = c9.rotate 1 := by
  simp only [c9,List.map_cons,List.map_nil,zza5, zzaf, zz9t, zzas, zz9v, zza8]
  rfl
def c10 : List Word := [w1_22_64_8_32_128, w1_20_2_32_72_128, w1_2_16_4_104_128, w1_16_4_66_40_128, w1_4_18_40_64_128, w1_18_36_64_8_128]
theorem cyc_10 : (c10.map (Content.packed touch)) = c10.rotate 1 := by
  simp only [c10,List.map_cons,List.map_nil,zza3, zzad, zz9z, zzap, zz9q, zzaj]
  rfl
def c11 : List Word := [w1_6_16_40_64_128, w1_16_6_64_40_128]
theorem cyc_11 : (c11.map (Content.packed touch)) = c11.rotate 1 := by
  simp only [c11,List.map_cons,List.map_nil,zz9l, zzam]
  rfl
def c12 : List Word := [w1_6_16_72_32_128, w1_16_6_32_72_128]
theorem cyc_12 : (c12.map (Content.packed touch)) = c12.rotate 1 := by
  simp only [c12,List.map_cons,List.map_nil,zz9j, zzao]
  rfl
def c13 : List Word := [w1_6_16_8_96_128, w1_16_6_96_8_128]
theorem cyc_13 : (c13.map (Content.packed touch)) = c13.rotate 1 := by
  simp only [c13,List.map_cons,List.map_nil,zzba, edge_w1_16_6_96_8_128]
  rfl
def c14 : List Word := [w1_18_4_40_64_128, w1_4_18_64_40_128]
theorem cyc_14 : (c14.map (Content.packed touch)) = c14.rotate 1 := by
  simp only [c14,List.map_cons,List.map_nil,zzag, zz9p]
  rfl
def c15 : List Word := [w1_18_4_72_32_128, w1_4_18_32_72_128, w1_18_32_4_72_128]
theorem cyc_15 : (c15.map (Content.packed touch)) = c15.rotate 1 := by
  simp only [c15,List.map_cons,List.map_nil,zzae, zz9r, zzak]
  rfl
def c16 : List Word := [w1_2_20_40_64_128, w1_20_2_64_40_128]
theorem cyc_16 : (c16.map (Content.packed touch)) = c16.rotate 1 := by
  simp only [c16,List.map_cons,List.map_nil,zz9x, zzab]
  rfl
def c17 : List Word := [w1_2_20_8_96_128, w1_20_2_96_8_128]
theorem cyc_17 : (c17.map (Content.packed touch)) = c17.rotate 1 := by
  simp only [c17,List.map_cons,List.map_nil,edge_w1_2_20_8_96_128, edge_w1_20_2_96_8_128]
  rfl
def c18 : List Word := [w1_18_4_96_8_128, w1_4_18_8_96_128]
theorem cyc_18 : (c18.map (Content.packed touch)) = c18.rotate 1 := by
  simp only [c18,List.map_cons,List.map_nil,edge_w1_18_4_96_8_128, edge_w1_4_18_8_96_128]
  rfl
def c19 : List Word := [w1_18_4_32_72_128, w1_4_18_72_32_128]
theorem cyc_19 : (c19.map (Content.packed touch)) = c19.rotate 1 := by
  simp only [c19,List.map_cons,List.map_nil,zzah, zz9o]
  rfl
def c20 : List Word := [w1_2_20_32_72_128, w1_20_2_72_32_128]
theorem cyc_20 : (c20.map (Content.packed touch)) = c20.rotate 1 := by
  simp only [c20,List.map_cons,List.map_nil,zz9y, zzaa]
  rfl
def c21 : List Word := [w1_2_20_64_40_128, w1_20_64_2_40_128, w1_20_2_40_64_128]
theorem cyc_21 : (c21.map (Content.packed touch)) = c21.rotate 1 := by
  simp only [c21,List.map_cons,List.map_nil,zz9w, zza9, zzac]
  rfl
def c22 : List Word := [w1_6_8_16_32_64_128, w1_6_16_32_64_8_128, w1_16_2_4_8_96_128, w1_2_4_8_16_96_128, w1_4_2_16_96_8_128, w1_2_16_36_8_64_128, w1_16_6_8_64_32_128]
theorem cyc_22 : (c22.map (Content.packed touch)) = c22.rotate 1 := by
  simp only [c22,List.map_cons,List.map_nil,zz53, zz59, zz84, zz7w, zz7s, zz69, zz6s]
  rfl
def c23 : List Word := [w1_6_8_16_64_32_128, w1_6_16_64_32_8_128, w1_16_4_2_8_96_128, w1_4_2_8_16_96_128, w1_2_4_16_96_8_128, w1_4_16_66_8_32_128, w1_16_6_8_32_64_128]
theorem cyc_23 : (c23.map (Content.packed touch)) = c23.rotate 1 := by
  simp only [c23,List.map_cons,List.map_nil,zz52, zz57, zz82, zz7r, zz7x, zz5m, zz6t]
  rfl
def c24 : List Word := [w1_6_16_8_32_64_128, w1_16_6_32_64_8_128, w1_6_16_64_8_32_128, w1_16_4_2_32_72_128, w1_4_2_16_72_32_128, w1_2_16_4_32_72_128, w1_16_4_2_72_32_128, w1_4_2_24_32_64_128, w1_2_20_32_64_8_128, w1_20_2_64_8_32_128, w1_2_20_8_32_64_128, w1_20_2_32_64_8_128, w1_2_16_4_8_96_128, w1_16_4_2_96_8_128, w1_4_2_16_8_96_128, w1_2_16_4_96_8_128, w1_16_4_66_8_32_128, w1_4_18_8_32_64_128, w1_18_4_32_64_8_128, w1_4_18_64_8_32_128, w1_18_4_8_32_64_128, w1_4_2_16_64_40_128, w1_2_16_4_40_64_128, w1_16_4_2_64_40_128, w1_4_2_16_40_64_128, w1_2_16_36_64_8_128, w1_16_6_64_8_32_128]
theorem cyc_24 : (c24.map (Content.packed touch)) = c24.rotate 1 := by
  simp only [c24,List.map_cons,List.map_nil,zz55, zz6x, zz56, zz74, zz5c, zz68, zz71, zz5b, zz64, zz6g, zz60, zz6j, zz80, zz81, zz7t, zz7z, zz6y, zz5h, zz6p, zz5i, zz6l, zz5d, zz67, zz72, zz5e, zz6a, zz6u]
  rfl
def c25 : List Word := [w1_6_16_8_64_32_128, w1_16_6_64_32_8_128, w1_6_16_32_8_64_128, w1_16_2_4_64_40_128, w1_2_4_16_40_64_128, w1_4_16_2_64_40_128, w1_16_2_4_40_64_128, w1_2_4_24_64_32_128, w1_4_18_64_32_8_128, w1_18_4_32_8_64_128, w1_4_18_8_64_32_128, w1_18_4_64_32_8_128, w1_4_16_2_8_96_128, w1_16_2_4_96_8_128, w1_2_4_16_8_96_128, w1_4_16_2_96_8_128, w1_16_2_36_8_64_128, w1_2_20_8_64_32_128, w1_20_2_64_32_8_128, w1_2_20_32_8_64_128, w1_20_2_8_64_32_128, w1_2_4_16_32_72_128, w1_4_16_2_72_32_128, w1_16_2_4_32_72_128, w1_2_4_16_72_32_128, w1_4_16_66_32_8_128, w1_16_6_32_8_64_128]
theorem cyc_25 : (c25.map (Content.packed touch)) = c25.rotate 1 := by
  simp only [c25,List.map_cons,List.map_nil,zz54, zz6v, zz58, zz76, zz5x, zz5q, zz77, zz5t, zz5j, zz6o, zz5g, zz6n, zz7v, zz83, zz7y, zz7u, zz79, zz5z, zz6h, zz63, zz6e, zz5y, zz5p, zz78, zz5v, zz5n, zz6w]
  rfl
def c26 : List Word := [w1_18_4_8_64_32_128, w1_4_2_16_32_72_128, w1_2_16_32_4_72_128, w1_16_2_4_72_32_128, w1_2_4_24_32_64_128, w1_4_18_32_64_8_128, w1_18_32_4_8_64_128]
theorem cyc_26 : (c26.map (Content.packed touch)) = c26.rotate 1 := by
  simp only [c26,List.map_cons,List.map_nil,zz6k, zz5f, zz6b, zz75, zz5u, zz5l, zz6q]
  rfl
def c27 : List Word := [w1_18_4_64_8_32_128, w1_4_16_2_32_72_128, w1_16_2_32_4_72_128, w1_2_16_4_72_32_128, w1_16_4_66_32_8_128, w1_4_18_32_8_64_128, w1_18_32_4_64_8_128]
theorem cyc_27 : (c27.map (Content.packed touch)) = c27.rotate 1 := by
  simp only [c27,List.map_cons,List.map_nil,zz6m, zz5s, zz7b, zz65, zz6z, zz5k, zz6r]
  rfl
def c28 : List Word := [w1_2_20_64_8_32_128, w1_20_64_2_32_8_128, w1_20_2_32_8_64_128, w1_2_16_4_64_40_128, w1_16_4_64_2_40_128, w1_4_16_2_40_64_128, w1_16_2_36_64_8_128]
theorem cyc_28 : (c28.map (Content.packed touch)) = c28.rotate 1 := by
  simp only [c28,List.map_cons,List.map_nil,zz61, zz6d, zz6i, zz66, zz70, zz5r, zz7a]
  rfl
def c29 : List Word := [w1_2_20_64_32_8_128, w1_20_64_2_8_32_128, w1_20_2_8_32_64_128, w1_2_4_16_64_40_128, w1_4_16_64_2_40_128, w1_16_4_2_40_64_128, w1_4_2_24_64_32_128]
theorem cyc_29 : (c29.map (Content.packed touch)) = c29.rotate 1 := by
  simp only [c29,List.map_cons,List.map_nil,zz62, zz6c, zz6f, zz5w, zz5o, zz73, zz5a]
  rfl
def c30 : List Word := [w1_2_4_8_16_32_64_128, w1_4_2_16_32_64_8_128, w1_2_16_32_4_8_64_128, w1_16_2_4_8_64_32_128]
theorem cyc_30 : (c30.map (Content.packed touch)) = c30.rotate 1 := by
  simp only [c30,List.map_cons,List.map_nil,zz1w, zz1m, zz29, zz2j]
  rfl
def c31 : List Word := [w1_2_4_8_16_64_32_128, w1_4_2_16_64_32_8_128, w1_2_16_4_32_8_64_128, w1_16_4_2_8_64_32_128, w1_4_2_8_16_32_64_128, w1_2_4_16_32_64_8_128, w1_4_16_2_64_8_32_128, w1_16_2_4_8_32_64_128]
theorem cyc_31 : (c31.map (Content.packed touch)) = c31.rotate 1 := by
  simp only [c31,List.map_cons,List.map_nil,zz1v, zz1k, zz27, zz2d, zz1g, zz22, zz1r, zz2k]
  rfl
def c32 : List Word := [w1_2_4_16_8_32_64_128, w1_4_16_2_32_64_8_128, w1_16_2_32_4_8_64_128, w1_2_16_4_8_64_32_128, w1_16_4_2_64_32_8_128, w1_4_2_16_32_8_64_128, w1_2_16_32_4_64_8_128, w1_16_2_4_64_8_32_128]
theorem cyc_32 : (c32.map (Content.packed touch)) = c32.rotate 1 := by
  simp only [c32,List.map_cons,List.map_nil,zz1y, zz1u, zz2p, zz23, zz2g, zz1l, zz2a, zz2l]
  rfl
def c33 : List Word := [w1_2_4_16_8_64_32_128, w1_4_16_2_64_32_8_128, w1_16_2_4_32_8_64_128]
theorem cyc_33 : (c33.map (Content.packed touch)) = c33.rotate 1 := by
  simp only [c33,List.map_cons,List.map_nil,zz1x, zz1s, zz2n]
  rfl
def c34 : List Word := [w1_2_4_16_32_8_64_128, w1_4_16_2_8_64_32_128, w1_16_2_4_64_32_8_128]
theorem cyc_34 : (c34.map (Content.packed touch)) = c34.rotate 1 := by
  simp only [c34,List.map_cons,List.map_nil,zz21, zz1p, zz2m]
  rfl
def c35 : List Word := [w1_2_4_16_64_8_32_128, w1_4_16_64_2_32_8_128, w1_16_4_2_32_8_64_128, w1_4_2_16_8_64_32_128, w1_2_16_4_64_32_8_128, w1_16_4_64_2_8_32_128, w1_4_16_2_8_32_64_128, w1_16_2_4_32_64_8_128]
theorem cyc_35 : (c35.map (Content.packed touch)) = c35.rotate 1 := by
  simp only [c35,List.map_cons,List.map_nil,zz1z, zz1o, zz2h, zz1h, zz26, zz2b, zz1q, zz2o]
  rfl
def c36 : List Word := [w1_2_4_16_64_32_8_128, w1_4_16_64_2_8_32_128, w1_16_4_2_8_32_64_128, w1_4_2_8_16_64_32_128]
theorem cyc_36 : (c36.map (Content.packed touch)) = c36.rotate 1 := by
  simp only [c36,List.map_cons,List.map_nil,zz20, zz1n, zz2e, zz1f]
  rfl
def c37 : List Word := [w1_2_16_4_8_32_64_128, w1_16_4_2_32_64_8_128, w1_4_2_16_64_8_32_128]
theorem cyc_37 : (c37.map (Content.packed touch)) = c37.rotate 1 := by
  simp only [c37,List.map_cons,List.map_nil,zz24, zz2i, zz1j]
  rfl
def c38 : List Word := [w1_2_16_4_64_8_32_128, w1_16_4_64_2_32_8_128, w1_4_16_2_32_8_64_128, w1_16_2_32_4_64_8_128]
theorem cyc_38 : (c38.map (Content.packed touch)) = c38.rotate 1 := by
  simp only [c38,List.map_cons,List.map_nil,zz25, zz2c, zz1t, zz2q]
  rfl
def c39 : List Word := [w1_2_16_4_32_64_8_128, w1_16_4_2_64_8_32_128, w1_4_2_16_8_32_64_128]
theorem cyc_39 : (c39.map (Content.packed touch)) = c39.rotate 1 := by
  simp only [c39,List.map_cons,List.map_nil,zz28, zz2f, zz1i]
  rfl
end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
open Function

theorem shift_iterates {α : Type*} {F : α → α} {c : List α} (hc : c.map F = c.rotate 1)
    (k : ℕ) : c.map (F^[k]) = c.rotate k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ = (c.map (F^[k])).map F := by rw [List.map_map, Function.iterate_succ']
      _ = (c.map F).rotate k := by rw [ih,List.map_rotate]
      _ = _ := by rw [hc,List.rotate_rotate]; congr 1; omega

theorem periodic_mem {α : Type*} {F : α → α} {c : List α} (hc : c.map F = c.rotate 1)
    {w : α} (hw : w ∈ c) : IsPeriodicPt F c.length w := by
  have he := shift_iterates hc c.length
  rw [List.rotate_length] at he
  have hh : c.map (F^[c.length]) = c.map id := by simpa using he
  exact List.map_inj_left.mp hh w hw

def Good (w : Word) := IsPeriodicPt (Content.packed touch) (27*w.length) w

theorem from_cycle {c : List Word} (h : c.map (Content.packed touch)=c.rotate 1)
    {w : Word} (hw : w∈c) (d : c.length ∣ 27*w.length) : Good w :=
  (periodic_mem h hw).trans_dvd d
end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
open Function
private theorem allow128 : ((minimal L128).powerset.erase ∅) = ({L128} : Finset Layer) := by decide +kernel
private theorem possible128 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L128) : a=L128 := by
  have hh : a ∈ ((minimal L128).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow128,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non128 : L128 ≠ ∅ := by decide +kernel
private theorem allow136 : ((minimal L136).powerset.erase ∅) = ({L8} : Finset Layer) := by decide +kernel
private theorem possible136 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L136) : a=L8 := by
  have hh : a ∈ ((minimal L136).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow136,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non136 : L136 ≠ ∅ := by decide +kernel
private theorem allow160 : ((minimal L160).powerset.erase ∅) = ({L32} : Finset Layer) := by decide +kernel
private theorem possible160 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L160) : a=L32 := by
  have hh : a ∈ ((minimal L160).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow160,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non160 : L160 ≠ ∅ := by decide +kernel
private theorem allow168 : ((minimal L168).powerset.erase ∅) = ({L8, L32, L40} : Finset Layer) := by decide +kernel
private theorem possible168 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L168) : a=L8 ∨ a=L32 ∨ a=L40 := by
  have hh : a ∈ ((minimal L168).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow168,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non168 : L168 ≠ ∅ := by decide +kernel
private theorem allow170 : ((minimal L170).powerset.erase ∅) = ({L2} : Finset Layer) := by decide +kernel
private theorem possible170 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L170) : a=L2 := by
  have hh : a ∈ ((minimal L170).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow170,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non170 : L170 ≠ ∅ := by decide +kernel
private theorem allow192 : ((minimal L192).powerset.erase ∅) = ({L64} : Finset Layer) := by decide +kernel
private theorem possible192 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L192) : a=L64 := by
  have hh : a ∈ ((minimal L192).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow192,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non192 : L192 ≠ ∅ := by decide +kernel
private theorem allow200 : ((minimal L200).powerset.erase ∅) = ({L8, L64, L72} : Finset Layer) := by decide +kernel
private theorem possible200 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L200) : a=L8 ∨ a=L64 ∨ a=L72 := by
  have hh : a ∈ ((minimal L200).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow200,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non200 : L200 ≠ ∅ := by decide +kernel
private theorem allow204 : ((minimal L204).powerset.erase ∅) = ({L4} : Finset Layer) := by decide +kernel
private theorem possible204 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L204) : a=L4 := by
  have hh : a ∈ ((minimal L204).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow204,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non204 : L204 ≠ ∅ := by decide +kernel
private theorem allow224 : ((minimal L224).powerset.erase ∅) = ({L32, L64, L96} : Finset Layer) := by decide +kernel
private theorem possible224 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L224) : a=L32 ∨ a=L64 ∨ a=L96 := by
  have hh : a ∈ ((minimal L224).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow224,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non224 : L224 ≠ ∅ := by decide +kernel
private theorem allow232 : ((minimal L232).powerset.erase ∅) = ({L8, L32, L40, L64, L72, L96, L104} : Finset Layer) := by decide +kernel
private theorem possible232 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L232) : a=L8 ∨ a=L32 ∨ a=L40 ∨ a=L64 ∨ a=L72 ∨ a=L96 ∨ a=L104 := by
  have hh : a ∈ ((minimal L232).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow232,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non232 : L232 ≠ ∅ := by decide +kernel
private theorem allow234 : ((minimal L234).powerset.erase ∅) = ({L2, L64, L66} : Finset Layer) := by decide +kernel
private theorem possible234 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L234) : a=L2 ∨ a=L64 ∨ a=L66 := by
  have hh : a ∈ ((minimal L234).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow234,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non234 : L234 ≠ ∅ := by decide +kernel
private theorem allow236 : ((minimal L236).powerset.erase ∅) = ({L4, L32, L36} : Finset Layer) := by decide +kernel
private theorem possible236 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L236) : a=L4 ∨ a=L32 ∨ a=L36 := by
  have hh : a ∈ ((minimal L236).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow236,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non236 : L236 ≠ ∅ := by decide +kernel
private theorem allow238 : ((minimal L238).powerset.erase ∅) = ({L2, L4, L6} : Finset Layer) := by decide +kernel
private theorem possible238 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L238) : a=L2 ∨ a=L4 ∨ a=L6 := by
  have hh : a ∈ ((minimal L238).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow238,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non238 : L238 ≠ ∅ := by decide +kernel
private theorem allow240 : ((minimal L240).powerset.erase ∅) = ({L16} : Finset Layer) := by decide +kernel
private theorem possible240 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L240) : a=L16 := by
  have hh : a ∈ ((minimal L240).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow240,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non240 : L240 ≠ ∅ := by decide +kernel
private theorem allow248 : ((minimal L248).powerset.erase ∅) = ({L8, L16, L24} : Finset Layer) := by decide +kernel
private theorem possible248 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L248) : a=L8 ∨ a=L16 ∨ a=L24 := by
  have hh : a ∈ ((minimal L248).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow248,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non248 : L248 ≠ ∅ := by decide +kernel
private theorem allow250 : ((minimal L250).powerset.erase ∅) = ({L2, L16, L18} : Finset Layer) := by decide +kernel
private theorem possible250 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L250) : a=L2 ∨ a=L16 ∨ a=L18 := by
  have hh : a ∈ ((minimal L250).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow250,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non250 : L250 ≠ ∅ := by decide +kernel
private theorem allow252 : ((minimal L252).powerset.erase ∅) = ({L4, L16, L20} : Finset Layer) := by decide +kernel
private theorem possible252 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L252) : a=L4 ∨ a=L16 ∨ a=L20 := by
  have hh : a ∈ ((minimal L252).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow252,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non252 : L252 ≠ ∅ := by decide +kernel
private theorem allow254 : ((minimal L254).powerset.erase ∅) = ({L2, L4, L6, L16, L18, L20, L22} : Finset Layer) := by decide +kernel
private theorem possible254 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L254) : a=L2 ∨ a=L4 ∨ a=L6 ∨ a=L16 ∨ a=L18 ∨ a=L20 ∨ a=L22 := by
  have hh : a ∈ ((minimal L254).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow254,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non254 : L254 ≠ ∅ := by decide +kernel
private theorem allow255 : ((minimal L255).powerset.erase ∅) = ({L1} : Finset Layer) := by decide +kernel
private theorem possible255 {a : Layer} (non : a.Nonempty) (h : a ⊆ minimal L255) : a=L1 := by
  have hh : a ∈ ((minimal L255).powerset.erase ∅) := Finset.mem_erase.mpr ⟨non.ne_empty, Finset.mem_powerset.mpr h⟩
  simpa only [allow255,Finset.mem_insert,Finset.mem_singleton] using hh
private theorem non255 : L255 ≠ ∅ := by decide +kernel
private theorem good_w1_22_104_128 : Good w1_22_104_128 := by
  apply from_cycle cyc_0
  · exact List.mem_cons_self
  · change 1 ∣ 27*4; decide
private theorem good_w1_22_40_64_128 : Good w1_22_40_64_128 := by
  apply from_cycle cyc_1
  · exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_22_64_40_128 : Good w1_22_64_40_128 := by
  apply from_cycle cyc_1
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_20_2_104_128 : Good w1_20_2_104_128 := by
  apply from_cycle cyc_1
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_2_20_104_128 : Good w1_2_20_104_128 := by
  apply from_cycle cyc_1
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_20_66_40_128 : Good w1_20_66_40_128 := by
  apply from_cycle cyc_1
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_22_72_32_128 : Good w1_22_72_32_128 := by
  apply from_cycle cyc_2
  · exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_22_32_72_128 : Good w1_22_32_72_128 := by
  apply from_cycle cyc_2
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_18_4_104_128 : Good w1_18_4_104_128 := by
  apply from_cycle cyc_2
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_4_18_104_128 : Good w1_4_18_104_128 := by
  apply from_cycle cyc_2
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_18_36_72_128 : Good w1_18_36_72_128 := by
  apply from_cycle cyc_2
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_22_8_96_128 : Good w1_22_8_96_128 := by
  apply from_cycle cyc_3
  · exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_6_16_104_128 : Good w1_6_16_104_128 := by
  apply from_cycle cyc_3
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_16_6_104_128 : Good w1_16_6_104_128 := by
  apply from_cycle cyc_3
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_6_24_96_128 : Good w1_6_24_96_128 := by
  apply from_cycle cyc_3
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem good_w1_22_96_8_128 : Good w1_22_96_8_128 := by
  apply from_cycle cyc_3
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 5 ∣ 27*5; decide
private theorem zz8q : Good w1_22_8_32_64_128 := by
  apply from_cycle cyc_4
  · exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz88 : Good w1_6_16_64_40_128 := by
  apply from_cycle cyc_4
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz9e : Good w1_16_4_2_104_128 := by
  apply from_cycle cyc_4
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzaw : Good w1_4_2_24_96_128 := by
  apply from_cycle cyc_4
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzb0 : Good w1_2_20_96_8_128 := by
  apply from_cycle cyc_4
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8v : Good w1_20_66_8_32_128 := by
  apply from_cycle cyc_4
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8p : Good w1_22_8_64_32_128 := by
  apply from_cycle cyc_5
  · exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8a : Good w1_6_16_32_72_128 := by
  apply from_cycle cyc_5
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz9f : Good w1_16_2_4_104_128 := by
  apply from_cycle cyc_5
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzaz : Good w1_2_4_24_96_128 := by
  apply from_cycle cyc_5
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzax : Good w1_4_18_96_8_128 := by
  apply from_cycle cyc_5
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz96 : Good w1_18_36_8_64_128 := by
  apply from_cycle cyc_5
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz86 : Good w1_6_24_32_64_128 := by
  apply from_cycle cyc_6
  · exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8u : Good w1_22_32_64_8_128 := by
  apply from_cycle cyc_6
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzb5 : Good w1_18_4_8_96_128 := by
  apply from_cycle cyc_6
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8b : Good w1_4_2_16_104_128 := by
  apply from_cycle cyc_6
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8o : Good w1_2_16_36_72_128 := by
  apply from_cycle cyc_6
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz99 : Good w1_16_6_72_32_128 := by
  apply from_cycle cyc_6
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz85 : Good w1_6_24_64_32_128 := by
  apply from_cycle cyc_7
  · exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8s : Good w1_22_64_32_8_128 := by
  apply from_cycle cyc_7
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzb3 : Good w1_20_2_8_96_128 := by
  apply from_cycle cyc_7
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8i : Good w1_2_4_16_104_128 := by
  apply from_cycle cyc_7
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8g : Good w1_4_16_66_40_128 := by
  apply from_cycle cyc_7
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz9b : Good w1_16_6_40_64_128 := by
  apply from_cycle cyc_7
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zzat : Good w1_6_8_16_96_128 := by
  apply from_cycle cyc_8
  · exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zzau : Good w1_6_16_96_8_128 := by
  apply from_cycle cyc_8
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zzb7 : Good w1_16_6_8_96_128 := by
  apply from_cycle cyc_8
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz8t : Good w1_22_32_8_64_128 := by
  apply from_cycle cyc_9
  · exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz93 : Good w1_18_4_64_40_128 := by
  apply from_cycle cyc_9
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8h : Good w1_4_16_2_104_128 := by
  apply from_cycle cyc_9
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz9g : Good w1_16_2_36_72_128 := by
  apply from_cycle cyc_9
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8j : Good w1_2_20_72_32_128 := by
  apply from_cycle cyc_9
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8w : Good w1_20_66_32_8_128 := by
  apply from_cycle cyc_9
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8r : Good w1_22_64_8_32_128 := by
  apply from_cycle cyc_10
  · exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz91 : Good w1_20_2_32_72_128 := by
  apply from_cycle cyc_10
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8n : Good w1_2_16_4_104_128 := by
  apply from_cycle cyc_10
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz9d : Good w1_16_4_66_40_128 := by
  apply from_cycle cyc_10
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz8e : Good w1_4_18_40_64_128 := by
  apply from_cycle cyc_10
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz97 : Good w1_18_36_64_8_128 := by
  apply from_cycle cyc_10
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 6 ∣ 27*6; decide
private theorem zz89 : Good w1_6_16_40_64_128 := by
  apply from_cycle cyc_11
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz9a : Good w1_16_6_64_40_128 := by
  apply from_cycle cyc_11
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz87 : Good w1_6_16_72_32_128 := by
  apply from_cycle cyc_12
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz9c : Good w1_16_6_32_72_128 := by
  apply from_cycle cyc_12
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zzav : Good w1_6_16_8_96_128 := by
  apply from_cycle cyc_13
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zzb6 : Good w1_16_6_96_8_128 := by
  apply from_cycle cyc_13
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz94 : Good w1_18_4_40_64_128 := by
  apply from_cycle cyc_14
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz8d : Good w1_4_18_64_40_128 := by
  apply from_cycle cyc_14
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz92 : Good w1_18_4_72_32_128 := by
  apply from_cycle cyc_15
  · exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz8f : Good w1_4_18_32_72_128 := by
  apply from_cycle cyc_15
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz98 : Good w1_18_32_4_72_128 := by
  apply from_cycle cyc_15
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz8l : Good w1_2_20_40_64_128 := by
  apply from_cycle cyc_16
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz8z : Good w1_20_2_64_40_128 := by
  apply from_cycle cyc_16
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zzb1 : Good w1_2_20_8_96_128 := by
  apply from_cycle cyc_17
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zzb2 : Good w1_20_2_96_8_128 := by
  apply from_cycle cyc_17
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zzb4 : Good w1_18_4_96_8_128 := by
  apply from_cycle cyc_18
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zzay : Good w1_4_18_8_96_128 := by
  apply from_cycle cyc_18
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz95 : Good w1_18_4_32_72_128 := by
  apply from_cycle cyc_19
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz8c : Good w1_4_18_72_32_128 := by
  apply from_cycle cyc_19
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz8m : Good w1_2_20_32_72_128 := by
  apply from_cycle cyc_20
  · exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz8y : Good w1_20_2_72_32_128 := by
  apply from_cycle cyc_20
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 2 ∣ 27*6; decide
private theorem zz8k : Good w1_2_20_64_40_128 := by
  apply from_cycle cyc_21
  · exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz8x : Good w1_20_64_2_40_128 := by
  apply from_cycle cyc_21
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz90 : Good w1_20_2_40_64_128 := by
  apply from_cycle cyc_21
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*6; decide
private theorem zz2t : Good w1_6_8_16_32_64_128 := by
  apply from_cycle cyc_22
  · exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz2z : Good w1_6_16_32_64_8_128 := by
  apply from_cycle cyc_22
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz7q : Good w1_16_2_4_8_96_128 := by
  apply from_cycle cyc_22
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz7i : Good w1_2_4_8_16_96_128 := by
  apply from_cycle cyc_22
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz7e : Good w1_4_2_16_96_8_128 := by
  apply from_cycle cyc_22
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3z : Good w1_2_16_36_8_64_128 := by
  apply from_cycle cyc_22
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4i : Good w1_16_6_8_64_32_128 := by
  apply from_cycle cyc_22
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz2s : Good w1_6_8_16_64_32_128 := by
  apply from_cycle cyc_23
  · exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz2x : Good w1_6_16_64_32_8_128 := by
  apply from_cycle cyc_23
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz7o : Good w1_16_4_2_8_96_128 := by
  apply from_cycle cyc_23
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz7d : Good w1_4_2_8_16_96_128 := by
  apply from_cycle cyc_23
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz7j : Good w1_2_4_16_96_8_128 := by
  apply from_cycle cyc_23
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3c : Good w1_4_16_66_8_32_128 := by
  apply from_cycle cyc_23
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4j : Good w1_16_6_8_32_64_128 := by
  apply from_cycle cyc_23
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz2v : Good w1_6_16_8_32_64_128 := by
  apply from_cycle cyc_24
  · exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4n : Good w1_16_6_32_64_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz2w : Good w1_6_16_64_8_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4u : Good w1_16_4_2_32_72_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz32 : Good w1_4_2_16_72_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3y : Good w1_2_16_4_32_72_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4r : Good w1_16_4_2_72_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz31 : Good w1_4_2_24_32_64_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3u : Good w1_2_20_32_64_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz46 : Good w1_20_2_64_8_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3q : Good w1_2_20_8_32_64_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz49 : Good w1_20_2_32_64_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7m : Good w1_2_16_4_8_96_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7n : Good w1_16_4_2_96_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7f : Good w1_4_2_16_8_96_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7l : Good w1_2_16_4_96_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4o : Good w1_16_4_66_8_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz37 : Good w1_4_18_8_32_64_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4f : Good w1_18_4_32_64_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz38 : Good w1_4_18_64_8_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4b : Good w1_18_4_8_32_64_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz33 : Good w1_4_2_16_64_40_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3x : Good w1_2_16_4_40_64_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4s : Good w1_16_4_2_64_40_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz34 : Good w1_4_2_16_40_64_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz40 : Good w1_2_16_36_64_8_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4k : Good w1_16_6_64_8_32_128 := by
  apply from_cycle cyc_24
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz2u : Good w1_6_16_8_64_32_128 := by
  apply from_cycle cyc_25
  · exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4l : Good w1_16_6_64_32_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz2y : Good w1_6_16_32_8_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4w : Good w1_16_2_4_64_40_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3n : Good w1_2_4_16_40_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3g : Good w1_4_16_2_64_40_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4x : Good w1_16_2_4_40_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3j : Good w1_2_4_24_64_32_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz39 : Good w1_4_18_64_32_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4e : Good w1_18_4_32_8_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz36 : Good w1_4_18_8_64_32_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4d : Good w1_18_4_64_32_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7h : Good w1_4_16_2_8_96_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7p : Good w1_16_2_4_96_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7k : Good w1_2_4_16_8_96_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz7g : Good w1_4_16_2_96_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4z : Good w1_16_2_36_8_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3p : Good w1_2_20_8_64_32_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz47 : Good w1_20_2_64_32_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3t : Good w1_2_20_32_8_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz44 : Good w1_20_2_8_64_32_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3o : Good w1_2_4_16_32_72_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3f : Good w1_4_16_2_72_32_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4y : Good w1_16_2_4_32_72_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3l : Good w1_2_4_16_72_32_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz3d : Good w1_4_16_66_32_8_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4m : Good w1_16_6_32_8_64_128 := by
  apply from_cycle cyc_25
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 27 ∣ 27*7; decide
private theorem zz4a : Good w1_18_4_8_64_32_128 := by
  apply from_cycle cyc_26
  · exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz35 : Good w1_4_2_16_32_72_128 := by
  apply from_cycle cyc_26
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz41 : Good w1_2_16_32_4_72_128 := by
  apply from_cycle cyc_26
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4v : Good w1_16_2_4_72_32_128 := by
  apply from_cycle cyc_26
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3k : Good w1_2_4_24_32_64_128 := by
  apply from_cycle cyc_26
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3b : Good w1_4_18_32_64_8_128 := by
  apply from_cycle cyc_26
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4g : Good w1_18_32_4_8_64_128 := by
  apply from_cycle cyc_26
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4c : Good w1_18_4_64_8_32_128 := by
  apply from_cycle cyc_27
  · exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3i : Good w1_4_16_2_32_72_128 := by
  apply from_cycle cyc_27
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz51 : Good w1_16_2_32_4_72_128 := by
  apply from_cycle cyc_27
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3v : Good w1_2_16_4_72_32_128 := by
  apply from_cycle cyc_27
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4p : Good w1_16_4_66_32_8_128 := by
  apply from_cycle cyc_27
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3a : Good w1_4_18_32_8_64_128 := by
  apply from_cycle cyc_27
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4h : Good w1_18_32_4_64_8_128 := by
  apply from_cycle cyc_27
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3r : Good w1_2_20_64_8_32_128 := by
  apply from_cycle cyc_28
  · exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz43 : Good w1_20_64_2_32_8_128 := by
  apply from_cycle cyc_28
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz48 : Good w1_20_2_32_8_64_128 := by
  apply from_cycle cyc_28
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3w : Good w1_2_16_4_64_40_128 := by
  apply from_cycle cyc_28
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4q : Good w1_16_4_64_2_40_128 := by
  apply from_cycle cyc_28
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3h : Good w1_4_16_2_40_64_128 := by
  apply from_cycle cyc_28
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz50 : Good w1_16_2_36_64_8_128 := by
  apply from_cycle cyc_28
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3s : Good w1_2_20_64_32_8_128 := by
  apply from_cycle cyc_29
  · exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz42 : Good w1_20_64_2_8_32_128 := by
  apply from_cycle cyc_29
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz45 : Good w1_20_2_8_32_64_128 := by
  apply from_cycle cyc_29
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3m : Good w1_2_4_16_64_40_128 := by
  apply from_cycle cyc_29
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz3e : Good w1_4_16_64_2_40_128 := by
  apply from_cycle cyc_29
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz4t : Good w1_16_4_2_40_64_128 := by
  apply from_cycle cyc_29
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz30 : Good w1_4_2_24_64_32_128 := by
  apply from_cycle cyc_29
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 7 ∣ 27*7; decide
private theorem zz0k : Good w1_2_4_8_16_32_64_128 := by
  apply from_cycle cyc_30
  · exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0a : Good w1_4_2_16_32_64_8_128 := by
  apply from_cycle cyc_30
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0x : Good w1_2_16_32_4_8_64_128 := by
  apply from_cycle cyc_30
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz17 : Good w1_16_2_4_8_64_32_128 := by
  apply from_cycle cyc_30
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0j : Good w1_2_4_8_16_64_32_128 := by
  apply from_cycle cyc_31
  · exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz08 : Good w1_4_2_16_64_32_8_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0v : Good w1_2_16_4_32_8_64_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz11 : Good w1_16_4_2_8_64_32_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz04 : Good w1_4_2_8_16_32_64_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0q : Good w1_2_4_16_32_64_8_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0f : Good w1_4_16_2_64_8_32_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz18 : Good w1_16_2_4_8_32_64_128 := by
  apply from_cycle cyc_31
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0m : Good w1_2_4_16_8_32_64_128 := by
  apply from_cycle cyc_32
  · exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0i : Good w1_4_16_2_32_64_8_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz1d : Good w1_16_2_32_4_8_64_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0r : Good w1_2_16_4_8_64_32_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz14 : Good w1_16_4_2_64_32_8_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz09 : Good w1_4_2_16_32_8_64_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0y : Good w1_2_16_32_4_64_8_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz19 : Good w1_16_2_4_64_8_32_128 := by
  apply from_cycle cyc_32
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0l : Good w1_2_4_16_8_64_32_128 := by
  apply from_cycle cyc_33
  · exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz0g : Good w1_4_16_2_64_32_8_128 := by
  apply from_cycle cyc_33
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz1b : Good w1_16_2_4_32_8_64_128 := by
  apply from_cycle cyc_33
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz0p : Good w1_2_4_16_32_8_64_128 := by
  apply from_cycle cyc_34
  · exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz0d : Good w1_4_16_2_8_64_32_128 := by
  apply from_cycle cyc_34
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz1a : Good w1_16_2_4_64_32_8_128 := by
  apply from_cycle cyc_34
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz0n : Good w1_2_4_16_64_8_32_128 := by
  apply from_cycle cyc_35
  · exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0c : Good w1_4_16_64_2_32_8_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz15 : Good w1_16_4_2_32_8_64_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz05 : Good w1_4_2_16_8_64_32_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0u : Good w1_2_16_4_64_32_8_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0z : Good w1_16_4_64_2_8_32_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0e : Good w1_4_16_2_8_32_64_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz1c : Good w1_16_2_4_32_64_8_128 := by
  apply from_cycle cyc_35
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 8 ∣ 27*8; decide
private theorem zz0o : Good w1_2_4_16_64_32_8_128 := by
  apply from_cycle cyc_36
  · exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0b : Good w1_4_16_64_2_8_32_128 := by
  apply from_cycle cyc_36
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz12 : Good w1_16_4_2_8_32_64_128 := by
  apply from_cycle cyc_36
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz03 : Good w1_4_2_8_16_64_32_128 := by
  apply from_cycle cyc_36
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0s : Good w1_2_16_4_8_32_64_128 := by
  apply from_cycle cyc_37
  · exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz16 : Good w1_16_4_2_32_64_8_128 := by
  apply from_cycle cyc_37
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz07 : Good w1_4_2_16_64_8_32_128 := by
  apply from_cycle cyc_37
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz0t : Good w1_2_16_4_64_8_32_128 := by
  apply from_cycle cyc_38
  · exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz10 : Good w1_16_4_64_2_32_8_128 := by
  apply from_cycle cyc_38
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0h : Good w1_4_16_2_32_8_64_128 := by
  apply from_cycle cyc_38
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz1e : Good w1_16_2_32_4_64_8_128 := by
  apply from_cycle cyc_38
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 4 ∣ 27*8; decide
private theorem zz0w : Good w1_2_16_4_32_64_8_128 := by
  apply from_cycle cyc_39
  · exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz13 : Good w1_16_4_2_64_8_32_128 := by
  apply from_cycle cyc_39
  · apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem zz06 : Good w1_4_2_16_8_32_64_128 := by
  apply from_cycle cyc_39
  · apply List.mem_cons_of_mem _; apply List.mem_cons_of_mem _; exact List.mem_cons_self
  · change 3 ∣ 27*8; decide
private theorem tr1_2_4_8_16_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L8 :: L16 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0k
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_8_16_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L4 :: L8 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_4_8_16_32_64 s ht
private theorem tr1_2_4_8_16_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L8 :: L16 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0j
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_8_16_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L4 :: L8 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_4_8_16_64_32 s ht
private theorem tr1_2_4_8_16_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L8 :: L16 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7i
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_8_16 (s : Word) (h : Admissible L224 s) : Good (L1 :: L2 :: L4 :: L8 :: L16 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_2_4_8_16_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_2_4_8_16_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_2_4_8_16_96 s ht
private theorem tr1_2_4_8 (s : Word) (h : Admissible L240 s) : Good (L1 :: L2 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non240 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible240 hn hs with rfl
    rw [p240_16.2.2] at ht
    exact tr1_2_4_8_16 s ht
private theorem tr1_2_4_16_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0m
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L4 :: L16 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_4_16_8_32_64 s ht
private theorem tr1_2_4_16_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0l
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L4 :: L16 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_4_16_8_64_32 s ht
private theorem tr1_2_4_16_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7k
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L2 :: L4 :: L16 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_2_4_16_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_2_4_16_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_2_4_16_8_96 s ht
private theorem tr1_2_4_16_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0p
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L4 :: L16 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_4_16_32_8_64 s ht
private theorem tr1_2_4_16_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0q
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L4 :: L16 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_4_16_32_64_8 s ht
private theorem tr1_2_4_16_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3o
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L2 :: L4 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_2_4_16_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_2_4_16_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_2_4_16_32_72 s ht
private theorem tr1_2_4_16_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3n
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L4 :: L16 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_4_16_40_64 s ht
private theorem tr1_2_4_16_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0n
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L4 :: L16 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_4_16_64_8_32 s ht
private theorem tr1_2_4_16_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0o
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L4 :: L16 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_4_16_64_32_8 s ht
private theorem tr1_2_4_16_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3m
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L2 :: L4 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_2_4_16_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_2_4_16_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_2_4_16_64_40 s ht
private theorem tr1_2_4_16_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3l
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L4 :: L16 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_4_16_72_32 s ht
private theorem tr1_2_4_16_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7j
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L4 :: L16 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_4_16_96_8 s ht
private theorem tr1_2_4_16_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L16 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8i
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_16 (s : Word) (h : Admissible L232 s) : Good (L1 :: L2 :: L4 :: L16 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_2_4_16_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_2_4_16_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_2_4_16_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_2_4_16_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_2_4_16_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_2_4_16_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_2_4_16_104 s ht
private theorem tr1_2_4_24_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L24 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3k
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_24_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L4 :: L24 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_4_24_32_64 s ht
private theorem tr1_2_4_24_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L24 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3j
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_24_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L4 :: L24 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_4_24_64_32 s ht
private theorem tr1_2_4_24_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L4 :: L24 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzaz
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_4_24 (s : Word) (h : Admissible L224 s) : Good (L1 :: L2 :: L4 :: L24 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_2_4_24_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_2_4_24_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_2_4_24_96 s ht
private theorem tr1_2_4 (s : Word) (h : Admissible L248 s) : Good (L1 :: L2 :: L4 :: s) := by
  cases s with
  | nil => exact (non248 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible248 hn hs with rfl | rfl | rfl
    · rw [p248_8.2.2] at ht
      exact tr1_2_4_8 s ht
    · rw [p248_16.2.2] at ht
      exact tr1_2_4_16 s ht
    · rw [p248_24.2.2] at ht
      exact tr1_2_4_24 s ht
private theorem tr1_2_16_4_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0s
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L16 :: L4 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_16_4_8_32_64 s ht
private theorem tr1_2_16_4_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0r
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L16 :: L4 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_16_4_8_64_32 s ht
private theorem tr1_2_16_4_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7m
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L2 :: L16 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_2_16_4_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_2_16_4_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_2_16_4_8_96 s ht
private theorem tr1_2_16_4_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0v
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L16 :: L4 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_16_4_32_8_64 s ht
private theorem tr1_2_16_4_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0w
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L16 :: L4 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_16_4_32_64_8 s ht
private theorem tr1_2_16_4_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3y
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L2 :: L16 :: L4 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_2_16_4_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_2_16_4_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_2_16_4_32_72 s ht
private theorem tr1_2_16_4_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3x
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L16 :: L4 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_16_4_40_64 s ht
private theorem tr1_2_16_4_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0t
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L16 :: L4 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_16_4_64_8_32 s ht
private theorem tr1_2_16_4_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0u
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L16 :: L4 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_16_4_64_32_8 s ht
private theorem tr1_2_16_4_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3w
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L2 :: L16 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_2_16_4_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_2_16_4_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_2_16_4_64_40 s ht
private theorem tr1_2_16_4_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3v
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L16 :: L4 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_16_4_72_32 s ht
private theorem tr1_2_16_4_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7l
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L16 :: L4 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_16_4_96_8 s ht
private theorem tr1_2_16_4_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L4 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8n
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_4 (s : Word) (h : Admissible L232 s) : Good (L1 :: L2 :: L16 :: L4 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_2_16_4_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_2_16_4_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_2_16_4_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_2_16_4_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_2_16_4_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_2_16_4_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_2_16_4_104 s ht
private theorem tr1_2_16_32_4_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L32 :: L4 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0x
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_32_4_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L16 :: L32 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_16_32_4_8_64 s ht
private theorem tr1_2_16_32_4_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L32 :: L4 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0y
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_32_4_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L16 :: L32 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_16_32_4_64_8 s ht
private theorem tr1_2_16_32_4_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L32 :: L4 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz41
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_32_4 (s : Word) (h : Admissible L200 s) : Good (L1 :: L2 :: L16 :: L32 :: L4 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_2_16_32_4_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_2_16_32_4_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_2_16_32_4_72 s ht
private theorem tr1_2_16_32 (s : Word) (h : Admissible L204 s) : Good (L1 :: L2 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non204 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible204 hn hs with rfl
    rw [p204_4.2.2] at ht
    exact tr1_2_16_32_4 s ht
private theorem tr1_2_16_36_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L36 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3z
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_36_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L16 :: L36 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_16_36_8_64 s ht
private theorem tr1_2_16_36_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L36 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz40
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_36_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L16 :: L36 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_16_36_64_8 s ht
private theorem tr1_2_16_36_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L16 :: L36 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8o
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_16_36 (s : Word) (h : Admissible L200 s) : Good (L1 :: L2 :: L16 :: L36 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_2_16_36_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_2_16_36_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_2_16_36_72 s ht
private theorem tr1_2_16 (s : Word) (h : Admissible L236 s) : Good (L1 :: L2 :: L16 :: s) := by
  cases s with
  | nil => exact (non236 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible236 hn hs with rfl | rfl | rfl
    · rw [p236_4.2.2] at ht
      exact tr1_2_16_4 s ht
    · rw [p236_32.2.2] at ht
      exact tr1_2_16_32 s ht
    · rw [p236_36.2.2] at ht
      exact tr1_2_16_36 s ht
private theorem tr1_2_20_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3q
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L20 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_20_8_32_64 s ht
private theorem tr1_2_20_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3p
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L20 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_20_8_64_32 s ht
private theorem tr1_2_20_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb1
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L2 :: L20 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_2_20_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_2_20_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_2_20_8_96 s ht
private theorem tr1_2_20_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3t
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L20 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_20_32_8_64 s ht
private theorem tr1_2_20_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3u
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L20 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_20_32_64_8 s ht
private theorem tr1_2_20_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8m
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L2 :: L20 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_2_20_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_2_20_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_2_20_32_72 s ht
private theorem tr1_2_20_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8l
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L2 :: L20 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_2_20_40_64 s ht
private theorem tr1_2_20_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3r
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L20 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_20_64_8_32 s ht
private theorem tr1_2_20_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3s
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L20 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_20_64_32_8 s ht
private theorem tr1_2_20_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8k
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L2 :: L20 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_2_20_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_2_20_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_2_20_64_40 s ht
private theorem tr1_2_20_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8j
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L2 :: L20 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_2_20_72_32 s ht
private theorem tr1_2_20_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb0
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L2 :: L20 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_2_20_96_8 s ht
private theorem tr1_2_20_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L2 :: L20 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_2_20_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_2_20 (s : Word) (h : Admissible L232 s) : Good (L1 :: L2 :: L20 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_2_20_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_2_20_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_2_20_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_2_20_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_2_20_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_2_20_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_2_20_104 s ht
private theorem tr1_2 (s : Word) (h : Admissible L252 s) : Good (L1 :: L2 :: s) := by
  cases s with
  | nil => exact (non252 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible252 hn hs with rfl | rfl | rfl
    · rw [p252_4.2.2] at ht
      exact tr1_2_4 s ht
    · rw [p252_16.2.2] at ht
      exact tr1_2_16 s ht
    · rw [p252_20.2.2] at ht
      exact tr1_2_20 s ht
private theorem tr1_4_2_8_16_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L8 :: L16 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz04
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_8_16_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L2 :: L8 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_2_8_16_32_64 s ht
private theorem tr1_4_2_8_16_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L8 :: L16 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz03
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_8_16_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L2 :: L8 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_2_8_16_64_32 s ht
private theorem tr1_4_2_8_16_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L8 :: L16 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_8_16 (s : Word) (h : Admissible L224 s) : Good (L1 :: L4 :: L2 :: L8 :: L16 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_4_2_8_16_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_4_2_8_16_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_4_2_8_16_96 s ht
private theorem tr1_4_2_8 (s : Word) (h : Admissible L240 s) : Good (L1 :: L4 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non240 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible240 hn hs with rfl
    rw [p240_16.2.2] at ht
    exact tr1_4_2_8_16 s ht
private theorem tr1_4_2_16_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz06
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L2 :: L16 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_2_16_8_32_64 s ht
private theorem tr1_4_2_16_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz05
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L2 :: L16 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_2_16_8_64_32 s ht
private theorem tr1_4_2_16_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7f
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L4 :: L2 :: L16 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_4_2_16_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_4_2_16_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_4_2_16_8_96 s ht
private theorem tr1_4_2_16_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz09
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L2 :: L16 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_2_16_32_8_64 s ht
private theorem tr1_4_2_16_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0a
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L2 :: L16 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_2_16_32_64_8 s ht
private theorem tr1_4_2_16_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz35
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L4 :: L2 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_4_2_16_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_4_2_16_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_4_2_16_32_72 s ht
private theorem tr1_4_2_16_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz34
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L2 :: L16 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_2_16_40_64 s ht
private theorem tr1_4_2_16_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz07
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L2 :: L16 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_2_16_64_8_32 s ht
private theorem tr1_4_2_16_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz08
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L2 :: L16 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_2_16_64_32_8 s ht
private theorem tr1_4_2_16_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz33
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L4 :: L2 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_4_2_16_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_4_2_16_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_4_2_16_64_40 s ht
private theorem tr1_4_2_16_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz32
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L2 :: L16 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_2_16_72_32 s ht
private theorem tr1_4_2_16_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L2 :: L16 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_2_16_96_8 s ht
private theorem tr1_4_2_16_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L16 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8b
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_16 (s : Word) (h : Admissible L232 s) : Good (L1 :: L4 :: L2 :: L16 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_4_2_16_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_4_2_16_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_4_2_16_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_4_2_16_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_4_2_16_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_4_2_16_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_4_2_16_104 s ht
private theorem tr1_4_2_24_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L24 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz31
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_24_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L2 :: L24 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_2_24_32_64 s ht
private theorem tr1_4_2_24_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L24 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz30
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_24_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L2 :: L24 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_2_24_64_32 s ht
private theorem tr1_4_2_24_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L2 :: L24 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzaw
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_2_24 (s : Word) (h : Admissible L224 s) : Good (L1 :: L4 :: L2 :: L24 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_4_2_24_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_4_2_24_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_4_2_24_96 s ht
private theorem tr1_4_2 (s : Word) (h : Admissible L248 s) : Good (L1 :: L4 :: L2 :: s) := by
  cases s with
  | nil => exact (non248 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible248 hn hs with rfl | rfl | rfl
    · rw [p248_8.2.2] at ht
      exact tr1_4_2_8 s ht
    · rw [p248_16.2.2] at ht
      exact tr1_4_2_16 s ht
    · rw [p248_24.2.2] at ht
      exact tr1_4_2_24 s ht
private theorem tr1_4_16_2_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L16 :: L2 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_16_2_8_32_64 s ht
private theorem tr1_4_16_2_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L16 :: L2 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_16_2_8_64_32 s ht
private theorem tr1_4_16_2_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7h
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L4 :: L16 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_4_16_2_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_4_16_2_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_4_16_2_8_96 s ht
private theorem tr1_4_16_2_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0h
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L16 :: L2 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_16_2_32_8_64 s ht
private theorem tr1_4_16_2_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0i
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L16 :: L2 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_16_2_32_64_8 s ht
private theorem tr1_4_16_2_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3i
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L4 :: L16 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_4_16_2_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_4_16_2_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_4_16_2_32_72 s ht
private theorem tr1_4_16_2_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3h
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L16 :: L2 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_16_2_40_64 s ht
private theorem tr1_4_16_2_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0f
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L16 :: L2 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_16_2_64_8_32 s ht
private theorem tr1_4_16_2_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0g
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L16 :: L2 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_16_2_64_32_8 s ht
private theorem tr1_4_16_2_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3g
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L4 :: L16 :: L2 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_4_16_2_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_4_16_2_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_4_16_2_64_40 s ht
private theorem tr1_4_16_2_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3f
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L16 :: L2 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_16_2_72_32 s ht
private theorem tr1_4_16_2_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7g
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L16 :: L2 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_16_2_96_8 s ht
private theorem tr1_4_16_2_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L2 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8h
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_2 (s : Word) (h : Admissible L232 s) : Good (L1 :: L4 :: L16 :: L2 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_4_16_2_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_4_16_2_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_4_16_2_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_4_16_2_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_4_16_2_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_4_16_2_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_4_16_2_104 s ht
private theorem tr1_4_16_64_2_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L64 :: L2 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0b
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_64_2_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L16 :: L64 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_16_64_2_8_32 s ht
private theorem tr1_4_16_64_2_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L64 :: L2 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0c
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_64_2_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L16 :: L64 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_16_64_2_32_8 s ht
private theorem tr1_4_16_64_2_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L64 :: L2 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_64_2 (s : Word) (h : Admissible L168 s) : Good (L1 :: L4 :: L16 :: L64 :: L2 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_4_16_64_2_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_4_16_64_2_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_4_16_64_2_40 s ht
private theorem tr1_4_16_64 (s : Word) (h : Admissible L170 s) : Good (L1 :: L4 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non170 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible170 hn hs with rfl
    rw [p170_2.2.2] at ht
    exact tr1_4_16_64_2 s ht
private theorem tr1_4_16_66_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L66 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3c
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_66_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L16 :: L66 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_16_66_8_32 s ht
private theorem tr1_4_16_66_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L66 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_66_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L16 :: L66 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_16_66_32_8 s ht
private theorem tr1_4_16_66_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L16 :: L66 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8g
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_16_66 (s : Word) (h : Admissible L168 s) : Good (L1 :: L4 :: L16 :: L66 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_4_16_66_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_4_16_66_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_4_16_66_40 s ht
private theorem tr1_4_16 (s : Word) (h : Admissible L234 s) : Good (L1 :: L4 :: L16 :: s) := by
  cases s with
  | nil => exact (non234 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible234 hn hs with rfl | rfl | rfl
    · rw [p234_2.2.2] at ht
      exact tr1_4_16_2 s ht
    · rw [p234_64.2.2] at ht
      exact tr1_4_16_64 s ht
    · rw [p234_66.2.2] at ht
      exact tr1_4_16_66 s ht
private theorem tr1_4_18_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz37
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L18 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_18_8_32_64 s ht
private theorem tr1_4_18_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz36
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L18 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_18_8_64_32 s ht
private theorem tr1_4_18_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzay
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L4 :: L18 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_4_18_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_4_18_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_4_18_8_96 s ht
private theorem tr1_4_18_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3a
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L18 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_18_32_8_64 s ht
private theorem tr1_4_18_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz3b
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L18 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_18_32_64_8 s ht
private theorem tr1_4_18_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8f
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L4 :: L18 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_4_18_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_4_18_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_4_18_32_72 s ht
private theorem tr1_4_18_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L4 :: L18 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_4_18_40_64 s ht
private theorem tr1_4_18_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz38
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L18 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_18_64_8_32 s ht
private theorem tr1_4_18_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz39
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L18 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_18_64_32_8 s ht
private theorem tr1_4_18_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L4 :: L18 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_4_18_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_4_18_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_4_18_64_40 s ht
private theorem tr1_4_18_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8c
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L4 :: L18 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_4_18_72_32 s ht
private theorem tr1_4_18_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzax
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L4 :: L18 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_4_18_96_8 s ht
private theorem tr1_4_18_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L4 :: L18 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_4_18_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_4_18 (s : Word) (h : Admissible L232 s) : Good (L1 :: L4 :: L18 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_4_18_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_4_18_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_4_18_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_4_18_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_4_18_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_4_18_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_4_18_104 s ht
private theorem tr1_4 (s : Word) (h : Admissible L250 s) : Good (L1 :: L4 :: s) := by
  cases s with
  | nil => exact (non250 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible250 hn hs with rfl | rfl | rfl
    · rw [p250_2.2.2] at ht
      exact tr1_4_2 s ht
    · rw [p250_16.2.2] at ht
      exact tr1_4_16 s ht
    · rw [p250_18.2.2] at ht
      exact tr1_4_18 s ht
private theorem tr1_6_8_16_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L8 :: L16 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2t
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_8_16_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L6 :: L8 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_6_8_16_32_64 s ht
private theorem tr1_6_8_16_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L8 :: L16 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2s
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_8_16_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L6 :: L8 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_6_8_16_64_32 s ht
private theorem tr1_6_8_16_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L8 :: L16 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzat
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_8_16 (s : Word) (h : Admissible L224 s) : Good (L1 :: L6 :: L8 :: L16 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_6_8_16_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_6_8_16_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_6_8_16_96 s ht
private theorem tr1_6_8 (s : Word) (h : Admissible L240 s) : Good (L1 :: L6 :: L8 :: s) := by
  cases s with
  | nil => exact (non240 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible240 hn hs with rfl
    rw [p240_16.2.2] at ht
    exact tr1_6_8_16 s ht
private theorem tr1_6_16_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2v
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L6 :: L16 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_6_16_8_32_64 s ht
private theorem tr1_6_16_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2u
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L6 :: L16 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_6_16_8_64_32 s ht
private theorem tr1_6_16_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzav
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L6 :: L16 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_6_16_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_6_16_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_6_16_8_96 s ht
private theorem tr1_6_16_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2y
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L6 :: L16 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_6_16_32_8_64 s ht
private theorem tr1_6_16_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2z
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L6 :: L16 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_6_16_32_64_8 s ht
private theorem tr1_6_16_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8a
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L6 :: L16 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_6_16_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_6_16_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_6_16_32_72 s ht
private theorem tr1_6_16_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz89
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L6 :: L16 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_6_16_40_64 s ht
private theorem tr1_6_16_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2w
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L6 :: L16 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_6_16_64_8_32 s ht
private theorem tr1_6_16_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz2x
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L6 :: L16 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_6_16_64_32_8 s ht
private theorem tr1_6_16_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz88
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L6 :: L16 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_6_16_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_6_16_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_6_16_64_40 s ht
private theorem tr1_6_16_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz87
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L6 :: L16 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_6_16_72_32 s ht
private theorem tr1_6_16_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzau
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L6 :: L16 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_6_16_96_8 s ht
private theorem tr1_6_16_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L16 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_6_16_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_16 (s : Word) (h : Admissible L232 s) : Good (L1 :: L6 :: L16 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_6_16_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_6_16_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_6_16_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_6_16_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_6_16_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_6_16_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_6_16_104 s ht
private theorem tr1_6_24_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L24 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz86
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_24_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L6 :: L24 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_6_24_32_64 s ht
private theorem tr1_6_24_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L24 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz85
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_24_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L6 :: L24 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_6_24_64_32 s ht
private theorem tr1_6_24_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L6 :: L24 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_6_24_96_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_6_24 (s : Word) (h : Admissible L224 s) : Good (L1 :: L6 :: L24 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_6_24_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_6_24_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_6_24_96 s ht
private theorem tr1_6 (s : Word) (h : Admissible L248 s) : Good (L1 :: L6 :: s) := by
  cases s with
  | nil => exact (non248 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible248 hn hs with rfl | rfl | rfl
    · rw [p248_8.2.2] at ht
      exact tr1_6_8 s ht
    · rw [p248_16.2.2] at ht
      exact tr1_6_16 s ht
    · rw [p248_24.2.2] at ht
      exact tr1_6_24 s ht
private theorem tr1_16_2_4_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz18
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L2 :: L4 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_2_4_8_32_64 s ht
private theorem tr1_16_2_4_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz17
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L2 :: L4 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_2_4_8_64_32 s ht
private theorem tr1_16_2_4_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7q
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L16 :: L2 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_16_2_4_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_16_2_4_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_16_2_4_8_96 s ht
private theorem tr1_16_2_4_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz1b
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L2 :: L4 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_2_4_32_8_64 s ht
private theorem tr1_16_2_4_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz1c
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L2 :: L4 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_2_4_32_64_8 s ht
private theorem tr1_16_2_4_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4y
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L16 :: L2 :: L4 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_16_2_4_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_16_2_4_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_16_2_4_32_72 s ht
private theorem tr1_16_2_4_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4x
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L2 :: L4 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_2_4_40_64 s ht
private theorem tr1_16_2_4_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz19
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L2 :: L4 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_2_4_64_8_32 s ht
private theorem tr1_16_2_4_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz1a
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L2 :: L4 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_2_4_64_32_8 s ht
private theorem tr1_16_2_4_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4w
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L16 :: L2 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_16_2_4_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_16_2_4_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_16_2_4_64_40 s ht
private theorem tr1_16_2_4_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4v
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L2 :: L4 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_2_4_72_32 s ht
private theorem tr1_16_2_4_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7p
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L2 :: L4 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_2_4_96_8 s ht
private theorem tr1_16_2_4_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L4 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9f
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_4 (s : Word) (h : Admissible L232 s) : Good (L1 :: L16 :: L2 :: L4 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_16_2_4_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_16_2_4_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_16_2_4_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_16_2_4_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_16_2_4_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_16_2_4_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_16_2_4_104 s ht
private theorem tr1_16_2_32_4_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L32 :: L4 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz1d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_32_4_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L2 :: L32 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_2_32_4_8_64 s ht
private theorem tr1_16_2_32_4_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L32 :: L4 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz1e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_32_4_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L2 :: L32 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_2_32_4_64_8 s ht
private theorem tr1_16_2_32_4_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L32 :: L4 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz51
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_32_4 (s : Word) (h : Admissible L200 s) : Good (L1 :: L16 :: L2 :: L32 :: L4 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_16_2_32_4_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_16_2_32_4_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_16_2_32_4_72 s ht
private theorem tr1_16_2_32 (s : Word) (h : Admissible L204 s) : Good (L1 :: L16 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non204 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible204 hn hs with rfl
    rw [p204_4.2.2] at ht
    exact tr1_16_2_32_4 s ht
private theorem tr1_16_2_36_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L36 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4z
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_36_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L2 :: L36 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_2_36_8_64 s ht
private theorem tr1_16_2_36_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L36 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz50
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_36_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L2 :: L36 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_2_36_64_8 s ht
private theorem tr1_16_2_36_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L2 :: L36 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9g
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_2_36 (s : Word) (h : Admissible L200 s) : Good (L1 :: L16 :: L2 :: L36 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_16_2_36_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_16_2_36_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_16_2_36_72 s ht
private theorem tr1_16_2 (s : Word) (h : Admissible L236 s) : Good (L1 :: L16 :: L2 :: s) := by
  cases s with
  | nil => exact (non236 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible236 hn hs with rfl | rfl | rfl
    · rw [p236_4.2.2] at ht
      exact tr1_16_2_4 s ht
    · rw [p236_32.2.2] at ht
      exact tr1_16_2_32 s ht
    · rw [p236_36.2.2] at ht
      exact tr1_16_2_36 s ht
private theorem tr1_16_4_2_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz12
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L4 :: L2 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_4_2_8_32_64 s ht
private theorem tr1_16_4_2_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz11
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L4 :: L2 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_4_2_8_64_32 s ht
private theorem tr1_16_4_2_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7o
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L16 :: L4 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_16_4_2_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_16_4_2_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_16_4_2_8_96 s ht
private theorem tr1_16_4_2_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz15
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L4 :: L2 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_4_2_32_8_64 s ht
private theorem tr1_16_4_2_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz16
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L4 :: L2 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_4_2_32_64_8 s ht
private theorem tr1_16_4_2_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4u
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L16 :: L4 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_16_4_2_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_16_4_2_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_16_4_2_32_72 s ht
private theorem tr1_16_4_2_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4t
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L4 :: L2 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_4_2_40_64 s ht
private theorem tr1_16_4_2_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz13
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L4 :: L2 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_4_2_64_8_32 s ht
private theorem tr1_16_4_2_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz14
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L4 :: L2 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_4_2_64_32_8 s ht
private theorem tr1_16_4_2_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4s
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L16 :: L4 :: L2 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_16_4_2_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_16_4_2_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_16_4_2_64_40 s ht
private theorem tr1_16_4_2_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4r
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L4 :: L2 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_4_2_72_32 s ht
private theorem tr1_16_4_2_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz7n
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L4 :: L2 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_4_2_96_8 s ht
private theorem tr1_16_4_2_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L2 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_2 (s : Word) (h : Admissible L232 s) : Good (L1 :: L16 :: L4 :: L2 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_16_4_2_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_16_4_2_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_16_4_2_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_16_4_2_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_16_4_2_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_16_4_2_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_16_4_2_104 s ht
private theorem tr1_16_4_64_2_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L64 :: L2 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz0z
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_64_2_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L4 :: L64 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_4_64_2_8_32 s ht
private theorem tr1_16_4_64_2_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L64 :: L2 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz10
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_64_2_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L4 :: L64 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_4_64_2_32_8 s ht
private theorem tr1_16_4_64_2_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L64 :: L2 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4q
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_64_2 (s : Word) (h : Admissible L168 s) : Good (L1 :: L16 :: L4 :: L64 :: L2 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_16_4_64_2_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_16_4_64_2_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_16_4_64_2_40 s ht
private theorem tr1_16_4_64 (s : Word) (h : Admissible L170 s) : Good (L1 :: L16 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non170 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible170 hn hs with rfl
    rw [p170_2.2.2] at ht
    exact tr1_16_4_64_2 s ht
private theorem tr1_16_4_66_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L66 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4o
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_66_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L4 :: L66 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_4_66_8_32 s ht
private theorem tr1_16_4_66_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L66 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4p
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_66_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L4 :: L66 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_4_66_32_8 s ht
private theorem tr1_16_4_66_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L4 :: L66 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_4_66 (s : Word) (h : Admissible L168 s) : Good (L1 :: L16 :: L4 :: L66 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_16_4_66_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_16_4_66_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_16_4_66_40 s ht
private theorem tr1_16_4 (s : Word) (h : Admissible L234 s) : Good (L1 :: L16 :: L4 :: s) := by
  cases s with
  | nil => exact (non234 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible234 hn hs with rfl | rfl | rfl
    · rw [p234_2.2.2] at ht
      exact tr1_16_4_2 s ht
    · rw [p234_64.2.2] at ht
      exact tr1_16_4_64 s ht
    · rw [p234_66.2.2] at ht
      exact tr1_16_4_66 s ht
private theorem tr1_16_6_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4j
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L6 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_6_8_32_64 s ht
private theorem tr1_16_6_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4i
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L6 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_6_8_64_32 s ht
private theorem tr1_16_6_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb7
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L16 :: L6 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_16_6_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_16_6_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_16_6_8_96 s ht
private theorem tr1_16_6_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4m
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L6 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_6_32_8_64 s ht
private theorem tr1_16_6_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4n
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L6 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_6_32_64_8 s ht
private theorem tr1_16_6_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9c
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L16 :: L6 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_16_6_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_16_6_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_16_6_32_72 s ht
private theorem tr1_16_6_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9b
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L16 :: L6 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_16_6_40_64 s ht
private theorem tr1_16_6_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4k
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L6 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_6_64_8_32 s ht
private theorem tr1_16_6_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4l
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L6 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_6_64_32_8 s ht
private theorem tr1_16_6_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz9a
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L16 :: L6 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_16_6_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_16_6_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_16_6_64_40 s ht
private theorem tr1_16_6_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz99
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L16 :: L6 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_16_6_72_32 s ht
private theorem tr1_16_6_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb6
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L16 :: L6 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_16_6_96_8 s ht
private theorem tr1_16_6_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L16 :: L6 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_16_6_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_16_6 (s : Word) (h : Admissible L232 s) : Good (L1 :: L16 :: L6 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_16_6_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_16_6_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_16_6_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_16_6_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_16_6_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_16_6_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_16_6_104 s ht
private theorem tr1_16 (s : Word) (h : Admissible L238 s) : Good (L1 :: L16 :: s) := by
  cases s with
  | nil => exact (non238 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible238 hn hs with rfl | rfl | rfl
    · rw [p238_2.2.2] at ht
      exact tr1_16_2 s ht
    · rw [p238_4.2.2] at ht
      exact tr1_16_4 s ht
    · rw [p238_6.2.2] at ht
      exact tr1_16_6 s ht
private theorem tr1_18_4_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4b
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L18 :: L4 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_18_4_8_32_64 s ht
private theorem tr1_18_4_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4a
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L18 :: L4 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_18_4_8_64_32 s ht
private theorem tr1_18_4_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb5
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L18 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_18_4_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_18_4_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_18_4_8_96 s ht
private theorem tr1_18_4_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4e
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L18 :: L4 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_18_4_32_8_64 s ht
private theorem tr1_18_4_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4f
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L18 :: L4 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_18_4_32_64_8 s ht
private theorem tr1_18_4_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz95
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L18 :: L4 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_18_4_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_18_4_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_18_4_32_72 s ht
private theorem tr1_18_4_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz94
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L18 :: L4 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_18_4_40_64 s ht
private theorem tr1_18_4_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4c
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L18 :: L4 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_18_4_64_8_32 s ht
private theorem tr1_18_4_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4d
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L18 :: L4 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_18_4_64_32_8 s ht
private theorem tr1_18_4_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz93
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L18 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_18_4_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_18_4_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_18_4_64_40 s ht
private theorem tr1_18_4_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz92
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L18 :: L4 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_18_4_72_32 s ht
private theorem tr1_18_4_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb4
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L18 :: L4 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_18_4_96_8 s ht
private theorem tr1_18_4_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L4 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_18_4_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_4 (s : Word) (h : Admissible L232 s) : Good (L1 :: L18 :: L4 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_18_4_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_18_4_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_18_4_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_18_4_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_18_4_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_18_4_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_18_4_104 s ht
private theorem tr1_18_32_4_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L32 :: L4 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4g
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_32_4_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L18 :: L32 :: L4 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_18_32_4_8_64 s ht
private theorem tr1_18_32_4_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L32 :: L4 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz4h
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_32_4_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L18 :: L32 :: L4 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_18_32_4_64_8 s ht
private theorem tr1_18_32_4_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L32 :: L4 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz98
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_32_4 (s : Word) (h : Admissible L200 s) : Good (L1 :: L18 :: L32 :: L4 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_18_32_4_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_18_32_4_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_18_32_4_72 s ht
private theorem tr1_18_32 (s : Word) (h : Admissible L204 s) : Good (L1 :: L18 :: L32 :: s) := by
  cases s with
  | nil => exact (non204 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible204 hn hs with rfl
    rw [p204_4.2.2] at ht
    exact tr1_18_32_4 s ht
private theorem tr1_18_36_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L36 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz96
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_36_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L18 :: L36 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_18_36_8_64 s ht
private theorem tr1_18_36_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L36 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz97
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_36_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L18 :: L36 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_18_36_64_8 s ht
private theorem tr1_18_36_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L18 :: L36 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_18_36_72_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_18_36 (s : Word) (h : Admissible L200 s) : Good (L1 :: L18 :: L36 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_18_36_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_18_36_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_18_36_72 s ht
private theorem tr1_18 (s : Word) (h : Admissible L236 s) : Good (L1 :: L18 :: s) := by
  cases s with
  | nil => exact (non236 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible236 hn hs with rfl | rfl | rfl
    · rw [p236_4.2.2] at ht
      exact tr1_18_4 s ht
    · rw [p236_32.2.2] at ht
      exact tr1_18_32 s ht
    · rw [p236_36.2.2] at ht
      exact tr1_18_36 s ht
private theorem tr1_20_2_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz45
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L20 :: L2 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_20_2_8_32_64 s ht
private theorem tr1_20_2_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz44
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L20 :: L2 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_20_2_8_64_32 s ht
private theorem tr1_20_2_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb3
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L20 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_20_2_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_20_2_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_20_2_8_96 s ht
private theorem tr1_20_2_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz48
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L20 :: L2 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_20_2_32_8_64 s ht
private theorem tr1_20_2_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz49
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L20 :: L2 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_20_2_32_64_8 s ht
private theorem tr1_20_2_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz91
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L20 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_20_2_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_20_2_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_20_2_32_72 s ht
private theorem tr1_20_2_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz90
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L20 :: L2 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_20_2_40_64 s ht
private theorem tr1_20_2_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz46
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L20 :: L2 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_20_2_64_8_32 s ht
private theorem tr1_20_2_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz47
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L20 :: L2 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_20_2_64_32_8 s ht
private theorem tr1_20_2_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8z
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L20 :: L2 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_20_2_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_20_2_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_20_2_64_40 s ht
private theorem tr1_20_2_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8y
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L20 :: L2 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_20_2_72_32 s ht
private theorem tr1_20_2_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zzb2
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L20 :: L2 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_20_2_96_8 s ht
private theorem tr1_20_2_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L2 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_20_2_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_2 (s : Word) (h : Admissible L232 s) : Good (L1 :: L20 :: L2 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_20_2_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_20_2_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_20_2_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_20_2_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_20_2_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_20_2_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_20_2_104 s ht
private theorem tr1_20_64_2_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L64 :: L2 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz42
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_64_2_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L20 :: L64 :: L2 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_20_64_2_8_32 s ht
private theorem tr1_20_64_2_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L64 :: L2 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz43
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_64_2_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L20 :: L64 :: L2 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_20_64_2_32_8 s ht
private theorem tr1_20_64_2_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L64 :: L2 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8x
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_64_2 (s : Word) (h : Admissible L168 s) : Good (L1 :: L20 :: L64 :: L2 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_20_64_2_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_20_64_2_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_20_64_2_40 s ht
private theorem tr1_20_64 (s : Word) (h : Admissible L170 s) : Good (L1 :: L20 :: L64 :: s) := by
  cases s with
  | nil => exact (non170 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible170 hn hs with rfl
    rw [p170_2.2.2] at ht
    exact tr1_20_64_2 s ht
private theorem tr1_20_66_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L66 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8v
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_66_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L20 :: L66 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_20_66_8_32 s ht
private theorem tr1_20_66_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L66 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8w
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_66_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L20 :: L66 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_20_66_32_8 s ht
private theorem tr1_20_66_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L20 :: L66 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_20_66_40_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_20_66 (s : Word) (h : Admissible L168 s) : Good (L1 :: L20 :: L66 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_20_66_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_20_66_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_20_66_40 s ht
private theorem tr1_20 (s : Word) (h : Admissible L234 s) : Good (L1 :: L20 :: s) := by
  cases s with
  | nil => exact (non234 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible234 hn hs with rfl | rfl | rfl
    · rw [p234_2.2.2] at ht
      exact tr1_20_2 s ht
    · rw [p234_64.2.2] at ht
      exact tr1_20_64 s ht
    · rw [p234_66.2.2] at ht
      exact tr1_20_66 s ht
private theorem tr1_22_8_32_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L8 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8q
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_8_32 (s : Word) (h : Admissible L192 s) : Good (L1 :: L22 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_22_8_32_64 s ht
private theorem tr1_22_8_64_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L8 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8p
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_8_64 (s : Word) (h : Admissible L160 s) : Good (L1 :: L22 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_22_8_64_32 s ht
private theorem tr1_22_8_96 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L8 :: L96 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_8_96_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_8 (s : Word) (h : Admissible L224 s) : Good (L1 :: L22 :: L8 :: s) := by
  cases s with
  | nil => exact (non224 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible224 hn hs with rfl | rfl | rfl
    · rw [p224_32.2.2] at ht
      exact tr1_22_8_32 s ht
    · rw [p224_64.2.2] at ht
      exact tr1_22_8_64 s ht
    · rw [p224_96.2.2] at ht
      exact tr1_22_8_96 s ht
private theorem tr1_22_32_8_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L32 :: L8 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8t
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_32_8 (s : Word) (h : Admissible L192 s) : Good (L1 :: L22 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_22_32_8_64 s ht
private theorem tr1_22_32_64_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L32 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8u
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_32_64 (s : Word) (h : Admissible L136 s) : Good (L1 :: L22 :: L32 :: L64 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_22_32_64_8 s ht
private theorem tr1_22_32_72 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L32 :: L72 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_32_72_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_32 (s : Word) (h : Admissible L200 s) : Good (L1 :: L22 :: L32 :: s) := by
  cases s with
  | nil => exact (non200 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible200 hn hs with rfl | rfl | rfl
    · rw [p200_8.2.2] at ht
      exact tr1_22_32_8 s ht
    · rw [p200_64.2.2] at ht
      exact tr1_22_32_64 s ht
    · rw [p200_72.2.2] at ht
      exact tr1_22_32_72 s ht
private theorem tr1_22_40_64 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L40 :: L64 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_40_64_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_40 (s : Word) (h : Admissible L192 s) : Good (L1 :: L22 :: L40 :: s) := by
  cases s with
  | nil => exact (non192 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible192 hn hs with rfl
    rw [p192_64.2.2] at ht
    exact tr1_22_40_64 s ht
private theorem tr1_22_64_8_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L64 :: L8 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8r
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_64_8 (s : Word) (h : Admissible L160 s) : Good (L1 :: L22 :: L64 :: L8 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_22_64_8_32 s ht
private theorem tr1_22_64_32_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L64 :: L32 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact zz8s
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_64_32 (s : Word) (h : Admissible L136 s) : Good (L1 :: L22 :: L64 :: L32 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_22_64_32_8 s ht
private theorem tr1_22_64_40 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L64 :: L40 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_64_40_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_64 (s : Word) (h : Admissible L168 s) : Good (L1 :: L22 :: L64 :: s) := by
  cases s with
  | nil => exact (non168 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible168 hn hs with rfl | rfl | rfl
    · rw [p168_8.2.2] at ht
      exact tr1_22_64_8 s ht
    · rw [p168_32.2.2] at ht
      exact tr1_22_64_32 s ht
    · rw [p168_40.2.2] at ht
      exact tr1_22_64_40 s ht
private theorem tr1_22_72_32 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L72 :: L32 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_72_32_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_72 (s : Word) (h : Admissible L160 s) : Good (L1 :: L22 :: L72 :: s) := by
  cases s with
  | nil => exact (non160 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible160 hn hs with rfl
    rw [p160_32.2.2] at ht
    exact tr1_22_72_32 s ht
private theorem tr1_22_96_8 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L96 :: L8 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_96_8_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22_96 (s : Word) (h : Admissible L136 s) : Good (L1 :: L22 :: L96 :: s) := by
  cases s with
  | nil => exact (non136 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible136 hn hs with rfl
    rw [p136_8.2.2] at ht
    exact tr1_22_96_8 s ht
private theorem tr1_22_104 (s : Word) (h : Admissible L128 s) : Good (L1 :: L22 :: L104 :: s) := by
  cases s with
  | nil => exact (non128 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible128 hn hs with rfl
    rw [p128_128.2.2] at ht
    cases s with
    | nil => exact good_w1_22_104_128
    | cons b bs =>
      obtain ⟨hne,hsub,_⟩ := ht
      obtain ⟨v,hv⟩ := hne
      have hem := (Finset.mem_filter.mp (hsub hv)).1
      simp [empty_ok] at hem
private theorem tr1_22 (s : Word) (h : Admissible L232 s) : Good (L1 :: L22 :: s) := by
  cases s with
  | nil => exact (non232 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible232 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p232_8.2.2] at ht
      exact tr1_22_8 s ht
    · rw [p232_32.2.2] at ht
      exact tr1_22_32 s ht
    · rw [p232_40.2.2] at ht
      exact tr1_22_40 s ht
    · rw [p232_64.2.2] at ht
      exact tr1_22_64 s ht
    · rw [p232_72.2.2] at ht
      exact tr1_22_72 s ht
    · rw [p232_96.2.2] at ht
      exact tr1_22_96 s ht
    · rw [p232_104.2.2] at ht
      exact tr1_22_104 s ht
private theorem tr1 (s : Word) (h : Admissible L254 s) : Good (L1 :: s) := by
  cases s with
  | nil => exact (non254 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible254 hn hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [p254_2.2.2] at ht
      exact tr1_2 s ht
    · rw [p254_4.2.2] at ht
      exact tr1_4 s ht
    · rw [p254_6.2.2] at ht
      exact tr1_6 s ht
    · rw [p254_16.2.2] at ht
      exact tr1_16 s ht
    · rw [p254_18.2.2] at ht
      exact tr1_18 s ht
    · rw [p254_20.2.2] at ht
      exact tr1_20 s ht
    · rw [p254_22.2.2] at ht
      exact tr1_22 s ht
private theorem tr (s : Word) (h : Admissible L255 s) : Good (s) := by
  cases s with
  | nil => exact (non255 h).elim
  | cons a s =>
    obtain ⟨hn,hs,ht⟩ := h
    rcases possible255 hn hs with rfl
    rw [p255_1.2.2] at ht
    exact tr1 s ht
theorem packed_good {s : Word} (h : Admissible Finset.univ s) : Good s := tr s (start_ok ▸ h)
end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census

def fiber (f : Lab) (i : ℕ) : Layer := Finset.univ.filter fun u => f u=i
@[simp] theorem mem_fiber (f : Lab) (i : ℕ) (u : Cube) : u∈fiber f i ↔ f u=i := by simp [fiber]

def wrap (s : Layer) : Option Layer := if s=∅ then none else some s

theorem wrap_inj {a b : Layer} (h : wrap a=wrap b) : a=b := by
  by_cases ha : a=∅ <;> by_cases hb : b=∅ <;> simp_all [wrap]

theorem heldL (f : Lab) (i : ℕ) (u : Cube) :
    u ∈ leftHeld (fiber f i) (fiber f (i+1)) ↔
      f u=i ∧ ∃ v, sub u v=true ∧ f v=i+1 := by
  simp only [leftHeld,Finset.mem_filter,mem_fiber]
  grind

theorem heldR (f : Lab) (i : ℕ) (u : Cube) :
    u ∈ rightHeld (fiber f i) (fiber f (i+1)) ↔
      f u=i+1 ∧ ∃ v, sub v u=true ∧ f v=i := by
  simp only [rightHeld,Finset.mem_filter,mem_fiber]
  grind

theorem bk_layers (f : Lab) (i : ℕ) :
    (fiber (bk i f) i, fiber (bk i f) (i+1)) = touch (fiber f i) (fiber f (i+1)) := by
  apply Prod.ext <;> apply Finset.ext <;> intro u <;> dsimp only <;>
    simp only [touch,mem_fiber,Finset.mem_union,Finset.mem_sdiff,heldL,heldR,bk] <;>
    split_ifs <;> grind

theorem untouched (f : Lab) {i j : ℕ} (h : j≠i) (h' : j≠i+1) :
    fiber (bk i f) j=fiber f j := by
  ext u
  simp only [mem_fiber,bk]; split_ifs <;> omega

theorem nonempty_touch {a b : Layer} (ha : a.Nonempty) (hb : b.Nonempty) :
    (touch a b).1.Nonempty ∧ (touch a b).2.Nonempty := by
  by_cases h : ∃ u ∈ a, ∃ v ∈ b, sub u v=true
  · obtain ⟨u,hu,v,hv,p⟩ := h
    exact ⟨⟨u,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu,v,hv,p⟩)⟩,
      ⟨v,Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv,u,hu,p⟩)⟩⟩
  · obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    refine ⟨⟨v, Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv,?_⟩)⟩,
      ⟨u,Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hu,?_⟩)⟩⟩
    · intro y; obtain ⟨z,hz,hzv⟩ := (Finset.mem_filter.mp y).2; exact h ⟨z,hz,v,hv,hzv⟩
    · intro y; obtain ⟨z,hz,huz⟩ := (Finset.mem_filter.mp y).2; exact h ⟨u,hu,z,hz,huz⟩

theorem step_wrap (a b : Layer) :
    Content.step touch (wrap a) (wrap b) = (wrap (touch a b).1, wrap (touch a b).2) := by
  by_cases ha : a=∅
  · subst a; simp [touch,leftHeld,rightHeld,wrap,Content.step]
  by_cases hb : b=∅
  · subst b; simp [touch,leftHeld,rightHeld,wrap,Content.step,ha]
  have z := nonempty_touch (Finset.nonempty_iff_ne_empty.mpr ha) (Finset.nonempty_iff_ne_empty.mpr hb)
  simp [wrap,ha,hb,z.1.ne_empty,z.2.ne_empty,Content.step]

def segment (f : Lab) (i n : ℕ) : List (Option Layer) :=
  match n with
  | 0 => []
  | n+1 => wrap (fiber f i) :: segment f (i+1) n

def sweep (f : Lab) (i : ℕ) : ℕ → Lab
  | 0 => f
  | n+1 => sweep (bk i f) (i+1) n

theorem sweep_low (n : ℕ) (f : Lab) {i j : ℕ} (hj : j < i) :
    fiber (sweep f i n) j=fiber f j := by
  induction n generalizing f i with
  | zero => rfl
  | succ n ih =>
    rw [sweep,ih _ (show j < i+1 by omega),untouched f (by omega) (by omega)]

theorem segment_high (n : ℕ) (f : Lab) {i j : ℕ} (hj : i+1 < j) :
    segment (bk i f) j n=segment f j n := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    rw [segment,segment,untouched f (by omega) (by omega),ih (by omega)]

theorem sweep_segment (n : ℕ) (f : Lab) (i : ℕ) :
    segment (sweep f i n) i (n+1) =
      Content.scan touch (wrap (fiber f i)) (segment f (i+1) n) := by
  induction n generalizing f i with
  | zero => rfl
  | succ n ih =>
    rw [sweep,segment,sweep_low n _ (show i < i+1 by omega)]
    rw [ih (bk i f) (i+1),segment_high n f (show i+1 < i+1+1 by omega)]
    change _ = (Content.step touch (wrap (fiber f i)) (wrap (fiber f (i+1)))).1 ::
      Content.scan touch (Content.step touch (wrap (fiber f i)) (wrap (fiber f (i+1)))).2 _
    rw [step_wrap,←bk_layers f i]

theorem sweep_fold (n : ℕ) (f : Lab) (i : ℕ) :
    sweep f i n = (List.range n).foldl (fun g j => bk (j+i) g) f := by
  induction n generalizing f i with
  | zero => rfl
  | succ n ih =>
    rw [sweep, List.range_succ_eq_map, List.foldl_cons,List.foldl_map,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

def layout (Q : ℕ) (f : Lab) := segment f 1 Q

theorem layout_prom (Q : ℕ) (f : Lab) :
    layout Q (prom Q f) = Content.full touch (layout Q f) := by
  cases Q with
  | zero => rfl
  | succ n =>
    change segment ((List.range n).foldl (fun g i => bk (i+1) g) f) 1 (n+1) = _
    rw [←sweep_fold,sweep_segment]; rfl
end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
open Function

@[simp] theorem seg_length (f : Lab) (i n : ℕ) : (segment f i n).length=n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [segment,ih]

theorem recover_segment {f g : Lab} (i n : ℕ) (h : segment f i n = segment g i n)
    {j : ℕ} (lo : i≤j) (hi : j < i+n) : fiber f j=fiber g j := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    obtain ⟨a,b⟩ := List.cons.inj (show wrap (fiber f i) :: _ = wrap (fiber g i) :: _ from h)
    by_cases e : i=j
    · subst j; exact wrap_inj a
    · exact ih (i+1) b (by omega) (by omega)

theorem layout_injective {f g : Lab} {Q : ℕ} (hf : Valid Q f) (h : layout Q f=layout Q g) :
    f=g := by
  funext u
  have p := hf.1 u
  have e := recover_segment 1 Q h p.1 (by omega)
  have : u∈fiber f (f u) := (mem_fiber f _ u).2 rfl
  rw [e,mem_fiber] at this; exact this.symm

def remaining (f : Lab) (i : ℕ) : Layer := Finset.univ.filter fun u => i≤f u
@[simp] theorem zz00 (f : Lab) (i : ℕ) (u : Cube) : u ∈ remaining f i ↔ i≤f u := by
  simp [remaining]

theorem admissible_layout {Q : ℕ} {f : Lab} (hf : Valid Q f) :
    Admissible Finset.univ (Content.used (layout Q f)) := by
  have go (n i : ℕ) (eq : i+n=Q+1) : Admissible (remaining f i) (Content.used (segment f i n)) := by
    induction n generalizing i with
    | zero =>
      change remaining f i = ∅
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u h; have := (zz00 f i u).1 h; have := hf.1 u; omega
    | succ n ih =>
      have h := ih (i+1) (by omega)
      have e : remaining f i \ fiber f i = remaining f (i+1) := by
        ext u; simp only [Finset.mem_sdiff,zz00,mem_fiber]; omega
      by_cases he : fiber f i=∅
      · simp [Content.used,segment,wrap,he] at *
        exact e ▸ h
      · change Admissible (remaining f i) ((wrap (fiber f i) :: segment f (i+1) n).filterMap id)
        rw [show wrap (fiber f i)=some (fiber f i) by simp [wrap,he]]
        refine ⟨Finset.nonempty_iff_ne_empty.mpr he,?_,e ▸ h⟩
        intro u hu
        have fu := (mem_fiber f i u).1 hu
        refine Finset.mem_filter.mpr ⟨(zz00 f i u).2 fu.ge,?_⟩
        intro v hv
        cases hsub : sub v u with
        | false => rfl
        | true => have := hf.2 v u hsub; have := (zz00 f i v).1 hv; omega
  have e : remaining f 1 = Finset.univ := Finset.eq_univ_of_forall fun u => (zz00 f 1 u).2 (hf.1 u).1
  simpa only [←e,layout] using go Q 1 (by omega)

theorem recover_word {α : Type*} {u v : List (Option α)}
    (hm : Content.mask u=Content.mask v) (hu : Content.used u=Content.used v) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [Content.mask]
  | cons x xs ih =>
    cases v with
    | nil => simp [Content.mask] at hm
    | cons y ys =>
      obtain ⟨h₁,h₂⟩ := List.cons.inj (show x.isSome :: Content.mask xs = y.isSome :: Content.mask ys from hm)
      cases x with
      | none =>
        cases y with
        | none => exact congrArg (List.cons none) (ih h₂ hu)
        | some y => contradiction
      | some x =>
        cases y with
        | none => contradiction
        | some y =>
          obtain ⟨ex,et⟩ := List.cons.inj (show x :: Content.used xs = y :: Content.used ys from hu)
          subst y; exact congrArg (List.cons (some x)) (ih h₂ et)

theorem used_length {α : Type*} (w : List (Option α)) :
    (Content.used w).length = (Content.mask w).count true := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simpa [Content.mask, Content.used,List.count_cons] using ih

theorem full_shape {α : Type*} (op : α → α → α×α) (w : List (Option α)) :
    Content.mask (Content.full op w) = (Content.mask w).rotate 1 := by
  cases w with
  | nil => rfl
  | cons x xs =>
    rw [Content.next_mask op (b:=x.isSome) (bs:=Content.mask xs) rfl]
    simp [Content.mask,List.rotate_cons_succ]

theorem shape_iter {α : Type*} (op : α → α → α×α) (w : List (Option α)) (k : ℕ) :
    Content.mask ((Content.full op)^[k] w)=(Content.mask w).rotate k := by
  induction k with
  | zero => simp
  | succ k ih => rw [iterate_succ_apply',full_shape,ih,List.rotate_rotate]

theorem turn_power {α : Type*} (op : α → α → α×α) (w : List (Option α)) (Q m : ℕ)
    (hw : (Content.mask w).length=Q) (hm : (Content.used w).length=m) (s : ℕ) :
    let v := (Content.full op)^[s*Q] w
    Content.mask v = Content.mask w ∧ Content.used v=(Content.packed op)^[s*m] (Content.used w) := by
  induction s with
  | zero => simp
  | succ s ih =>
    let v := (Content.full op)^[s*Q] w
    obtain ⟨h₁,h₂⟩ := ih
    have hvl : (Content.mask v).length=Q := by change (Content.mask ((Content.full op)^[s*Q] w)).length=Q; rw [h₁,hw]
    have hvc : (Content.mask v).count true=m := by rw [show Content.mask v=Content.mask w from h₁,←used_length,hm]
    have ht := Content.full_turn op v
    change Content.mask ((Content.full op)^[(Content.mask v).length] v)=Content.mask v ∧
      Content.used ((Content.full op)^[(Content.mask v).length] v)=(Content.packed op)^[(Content.mask v).count true] (Content.used v) at ht
    rw [hvl,hvc] at ht
    rw [Nat.succ_mul,Nat.succ_mul,Nat.add_comm (s*Q) Q,Nat.add_comm (s*m) m,iterate_add_apply,iterate_add_apply]
    exact ⟨ht.1.trans h₁,ht.2.trans (congrArg _ h₂)⟩

theorem layout_iter (Q k : ℕ) (f : Lab) :
    layout Q ((prom Q)^[k] f)=(Content.full touch)^[k] (layout Q f) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply',iterate_succ_apply',layout_prom,ih]

theorem prom_upper {Q : ℕ} {f : Lab} (hf : Valid Q f) : IsPeriodicPt (prom Q) (27*Q) f := by
  let w := layout Q f
  have h := turn_power touch w Q (Content.used w).length (by simp [w,Content.mask,layout]) rfl 27
  have z := packed_good (admissible_layout hf)
  change (prom Q)^[27*Q] f = f
  symm
  apply layout_injective hf
  rw [layout_iter]
  exact (recover_word h.1 (h.2.trans z)).symm
end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
open Function

def witness : Lab := ![1,2,2,4,3,5,6,7]

private theorem witness7 : Valid 7 witness := by
  unfold Valid
  decide +kernel

theorem witness_valid {Q : ℕ} (hQ : 7≤Q) : Valid Q witness :=
  ⟨fun u => ⟨(witness7.1 u).1, (witness7.1 u).2.trans hQ⟩,witness7.2⟩

theorem concat_segment (f : Lab) (i n m : ℕ) :
    segment f i (n+m) = segment f i n ++ segment f (i+n) m := by
  induction n generalizing i with
  | zero => simp [segment]
  | succ n ih =>
    rw [Nat.succ_add,segment,segment,ih]
    simp [Nat.add_comm,Nat.add_left_comm]

theorem blank_segment (f : Lab) {i n b : ℕ} (hb : ∀ u, f u ≤ b) (hi : b < i) :
    segment f i n = List.replicate n none := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have e : fiber f i=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u h
      have := (mem_fiber f i u).mp h; have := hb u; omega
    simp [segment,wrap,e,ih (show b < i+1 by omega),List.replicate_succ]

theorem layout_extend (f : Lab) {q Q : ℕ} (hq : ∀ u, f u≤q) (hQ : q≤Q) :
    layout Q f = layout q f ++ List.replicate (Q-q) none := by
  unfold layout
  conv_lhs => rw [show Q=q+(Q-q) by omega,concat_segment]
  rw [blank_segment f (i:=1+q) (n:=Q-q) hq (by omega)]

private theorem witness_word {Q : ℕ} (hQ : 7≤Q) :
    Content.used (layout Q witness)=w1_6_16_8_32_64_128 := by
  rw [layout_extend witness (fun u => (witness7.1 u).2) hQ]
  simp only [Content.used,List.filterMap_append,List.filterMap_replicate,id_eq,
    List.append_nil]
  decide +kernel

private theorem cycle_nodup : c24.Nodup := by
  apply List.Nodup.of_map (List.map codeLayer)
  decide +kernel

theorem cycle_factor (k : ℕ)
    (h : (Content.packed touch)^[k] w1_6_16_8_32_64_128 = w1_6_16_8_32_64_128) : 27 ∣ k := by
  have e := shift_iterates cyc_24 k
  have a : 0 < (c24.map ((Content.packed touch)^[k])).length := by simp [c24]
  have b : 0 < (c24.rotate k).length := by simp [c24]
  have eq0 : (c24.map ((Content.packed touch)^[k]))[0]'a = (c24.rotate k)[0]'b := by simp only [e]
  rw [List.getElem_map,List.getElem_rotate,Nat.zero_add] at eq0
  have hk : k%27 < c24.length := Nat.mod_lt _ (by decide : 0<27)
  have h0 : 0 < c24.length := by decide
  change (Content.packed touch)^[k] w1_6_16_8_32_64_128 = c24[k%27] at eq0
  have z : c24[0] = c24[k%27] := h.symm.trans eq0
  have z' := cycle_nodup.getElem_inj_iff.mp z
  exact Nat.dvd_of_mod_eq_zero z'.symm

theorem lower27 {Q k : ℕ} (hQ : 7≤Q) (h : (prom Q)^[k*Q] witness=witness) : 27 ∣ k := by
  let w := layout Q witness
  have wu : Content.used w=w1_6_16_8_32_64_128 := witness_word hQ
  have e : (Content.full touch)^[k*Q] w=w := by rw [←layout_iter,h]
  have hturn := (turn_power touch w Q 7 (by simp [w,Content.mask,layout])
    (by rw [wu]; rfl) k).2
  rw [e,wu] at hturn
  have hp := cycle_factor (k*7) hturn.symm
  omega
end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
open Function

private def byRank (u : Cube) := rk u+1

private theorem rankValid {Q : ℕ} (hQ : 7≤Q) : Valid Q byRank := by
  constructor
  · intro u; have := rk_le u; unfold byRank; omega
  · intro u v h; have := sub_rank u v h; unfold byRank; omega

private theorem get_mask {f : Lab} (i n j : ℕ) (hj : j<n) :
    (Content.mask (segment f i n))[j]? = some (wrap (fiber f (i+j))).isSome := by
  induction n generalizing i j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [segment,Content.mask]
    | succ j =>
      simpa [segment,Content.mask,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih (i+1) j (by omega)

private theorem rank_mask (Q j : ℕ) (hj : j<Q) :
    (Content.mask (layout Q byRank))[j]? = some true ↔ j<4 := by
  rw [layout,get_mask 1 Q j hj]
  have allr : ∀ i : Fin 4, ∃ u : Cube, rk u=i.val := by decide +kernel
  constructor
  · intro ht
    by_contra! h
    have : fiber byRank (1+j)=∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro u hu; have := (mem_fiber _ _ _).mp hu; have := rk_le u
      unfold byRank at *; omega
    simp [this,wrap] at ht
  · intro h
    obtain ⟨u,hu⟩ := allr ⟨j,h⟩
    have hm : u ∈ fiber byRank (1+j) := (mem_fiber _ _ _).mpr (by unfold byRank; change rk u=j at hu; omega)
    simp [wrap,Finset.nonempty_iff_ne_empty.mp ⟨u,hm⟩]

theorem prom_modulus {Q k : ℕ} (hQ : 7≤Q)
    (per : ∀ f, Valid Q f → (prom Q)^[k] f=f) : Q ∣ k := by
  let w := layout Q byRank
  let ls := Content.mask w
  have hlen : ls.length=Q := by simp [ls,w,Content.mask,layout]
  have eq : ls.rotate k=ls := by
    rw [show ls.rotate k=Content.mask ((Content.full touch)^[k] w) from (shape_iter touch w k).symm]
    dsimp only [ls,w]; rw [←layout_iter,per _ (rankValid hQ)]
  let r := k%Q
  have hr : r<Q := Nat.mod_lt _ (by omega)
  have eqr : ls.rotate r=ls := by simpa only [r,←hlen,List.rotate_mod] using eq
  have step (j : ℕ) (hj : j<Q) : (j<4 ↔ (j+r)%Q<4) := by
    have e := List.getElem?_rotate (l:=ls) (n:=r) (show j<ls.length by omega)
    rw [eqr,hlen] at e
    have b := rank_mask Q ((j+r)%Q) (Nat.mod_lt _ (by omega))
    have a := rank_mask Q j hj
    change ls[j]?=some true ↔ j<4 at a
    change ls[(j+r)%Q]?=some true ↔ (j+r)%Q<4 at b
    rw [e] at a; exact a.symm.trans b
  have h₀ := (step 0 (by omega)).mp (by omega)
  simp only [Nat.zero_add,Nat.mod_eq_of_lt hr] at h₀
  have h₃ := (step 3 (by omega)).mp (by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at h₃
  exact Nat.dvd_of_mod_eq_zero (show r=0 by omega)

end OMA.S_oeis_a305716.Census

namespace OMA.S_oeis_a305716.Census
open Function
theorem exact_order {Q : ℕ} (hQ : 7≤Q) (k : ℕ) :
    (∀ f, Valid Q f → (prom Q)^[k] f=f) ↔ 27*Q ∣ k := by
  constructor
  · intro h
    obtain ⟨t,he⟩ := prom_modulus hQ h
    have e : k=t*Q := by simpa only [Nat.mul_comm] using he
    have w := h witness (witness_valid hQ)
    rw [e] at w
    obtain ⟨s,hs⟩ := lower27 hQ w
    exact ⟨s,by rw [e,hs]; ring⟩
  · intro h f hf
    exact (prom_upper hf).trans_dvd h
end OMA.S_oeis_a305716.Census

open OMA.S_oeis_a305716 in
theorem OMA.solution : type_of% @OMA.S_oeis_a305716.main := by
  intro p q r s n hp hq hr hs hpq hpr hps hqr hqs hrs hn k
  let F : Four := ⟨p,q,r,s,hp,hq,hr,hs,hpq,hpr,hps,hqr,hqs,hrs⟩
  have he : F.total n = p^n*q*r*s := by simp [F,Four.total,Four.atPower]
  rw [←he,F.order_transfer,grid_order (D:=27*(n+5)) (by omega)
    (fun _ hf => Census.prom_upper hf)]
  exact Census.exact_order (by omega) k
