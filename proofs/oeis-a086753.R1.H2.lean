import OMAReductions.R_oeis_a086753_R1

/-!
Finite collision bound for A086753, following the factorial-shift argument in the merged
reduction oeis-a086753.R1 (Apache-2.0). Sort each row and represent every denominator
by a triple with maximal last coordinate.
-/

open OMA.S_oeis_a086753

private abbrev Triple := ℕ × ℕ × ℕ

private def den (q : Triple) := q.1.factorial * q.2.1.factorial * q.2.2.factorial

private def rows (n : ℕ) : Finset Triple :=
  let r := Finset.range (n+1)
  (r ×ˢ r ×ˢ r).filter fun q ↦
    q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.1 + q.2.1 + q.2.2 = n

private theorem mem_rows {x y z n : ℕ} :
    (x,y,z) ∈ rows n ↔ x ≤ y ∧ y ≤ z ∧ x+y+z=n := by
  simp only [rows, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem sorted_den (x y z : ℕ) :
    ∃ q ∈ rows (x+y+z), den q = den (x,y,z) := by
  rcases le_total x y with h|h <;> rcases le_total y z with g|g <;>
    rcases le_total x z with k|k <;>
    first
    | exact ⟨(x,y,z), mem_rows.mpr ⟨by omega, by omega, by omega⟩, rfl⟩
    | exact ⟨(x,z,y), mem_rows.mpr ⟨by omega, by omega, by omega⟩, by simp [den, mul_comm, mul_left_comm, mul_assoc]⟩
    | exact ⟨(y,x,z), mem_rows.mpr ⟨by omega, by omega, by omega⟩, by simp [den, mul_comm, mul_assoc]⟩
    | exact ⟨(y,z,x), mem_rows.mpr ⟨by omega, by omega, by omega⟩, by simp [den, mul_comm, mul_assoc]⟩
    | exact ⟨(z,x,y), mem_rows.mpr ⟨by omega, by omega, by omega⟩, by simp [den, mul_comm, mul_left_comm, mul_assoc]⟩
    | exact ⟨(z,y,x), mem_rows.mpr ⟨by omega, by omega, by omega⟩, by simp [den, mul_comm, mul_assoc]⟩

private theorem den_dvd {n : ℕ} {q : Triple} (hq : q ∈ rows n) : den q ∣ n.factorial := by
  rcases q with ⟨x,y,z⟩
  obtain ⟨_,_,rfl⟩ := mem_rows.mp hq
  exact dvd_trans (mul_dvd_mul_right (Nat.factorial_mul_factorial_dvd_factorial_add x y) _)
    (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

private theorem a_rows (n : ℕ) : a n = ((rows n).image den).card := by
  let s := ((Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    (fun p : ℕ × ℕ ↦ p.1+p.2 ≤ n)
  have eqs : s.image (fun p ↦ trinom n p.1 p.2) =
      ((rows n).image den).image (fun d ↦ n.factorial/d) := by
    ext v
    constructor
    · rintro hv
      obtain ⟨⟨x,y⟩,hm,rfl⟩ := Finset.mem_image.mp hv
      have hxy : x+y ≤ n := (Finset.mem_filter.mp hm).2
      obtain ⟨q,hq,he⟩ := sorted_den x y (n-x-y)
      rw [show x+y+(n-x-y)=n by omega] at hq
      exact Finset.mem_image.mpr ⟨_, Finset.mem_image.mpr ⟨q,hq,rfl⟩, by rw [he]; rfl⟩
    · rintro hv
      obtain ⟨_,hd,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨⟨x,y,z⟩,hm,rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨_,_,hn⟩ := mem_rows.mp hm
      refine Finset.mem_image.mpr ⟨(x,y), ?_, ?_⟩
      · simp only [s, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · simp only [trinom, den, show n-x-y=z by omega]
  change (s.image _).card = _
  rw [eqs]
  apply Finset.card_image_of_injOn
  intro d hd e he eq
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp he
  dsimp at eq
  have hq' := Nat.div_mul_cancel (den_dvd hq)
  have hr' := Nat.div_mul_cancel (den_dvd hr)
  rw [eq] at hq'
  exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) (den_dvd hr))
    (by dsimp [den]; positivity)) (hq'.trans hr'.symm)

private def inc (q : Triple) : Triple := (q.1+1,q.2.1+1,q.2.2+1)

private theorem card_step (n : ℕ) : (rows (n+3)).card = (rows n).card + ((n+3)/2+1) := by
  let f := fun k : ℕ ↦ (0,k,n+3-k)
  have eqs : rows (n+3) = (rows n).image inc ∪ (Finset.range ((n+3)/2+1)).image f := by
    ext ⟨x,y,z⟩
    simp only [mem_rows, Finset.mem_union, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨ha,hb,hc⟩
      rcases x with _|x
      · exact Or.inr ⟨y, by omega, by dsimp [f]; congr 2 <;> omega⟩
      · exact Or.inl ⟨(x,y-1,z-1), mem_rows.mpr ⟨by omega,by omega,by omega⟩,
          by dsimp [inc]; congr 2 <;> omega⟩
    · rintro (⟨⟨a,b,c⟩,h,e⟩|⟨k,h,e⟩)
      · have h' := mem_rows.mp h
        simp only [inc, Prod.mk.injEq] at e
        omega
      · simp only [f, Prod.mk.injEq] at e
        omega
  have dj : Disjoint ((rows n).image inc) ((Finset.range ((n+3)/2+1)).image f) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨k,_,e⟩ := Finset.mem_image.mp hp'
    simp [inc,f] at e
  rw [eqs, Finset.card_union_of_disjoint dj, Finset.card_image_of_injective,
    Finset.card_image_of_injective, Finset.card_range]
  · intro x y h
    exact congrArg (fun q : Triple ↦ q.2.1) h
  · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
    simpa [inc] using h

private theorem row_bounds (n : ℕ) :
    n^2+6*n ≤ 12*(rows n).card ∧ 12*(rows n).card ≤ n^2+6*n+12 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 6
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+6 := ⟨n-6, by omega⟩
      obtain ⟨hl,hu⟩ := ih m (by omega)
      rw [show m+6=m+3+3 by omega, card_step, card_step]
      have d : (m+3+3)/2 + (m+3)/2 = m+4 := by omega
      constructor <;> nlinarith

private abbrev rise (x k : ℕ) := (x+1).ascFactorial k

private theorem rise_lt {a b k : ℕ} (h : a < b) (hk : 0 < k) : rise a k < rise b k := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  unfold rise
  rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
  exact Nat.mul_lt_mul_of_lt_of_le' (by omega) (Nat.ascFactorial_le _ (by omega))
    (Nat.ascFactorial_pos _ _)

private theorem shift_le {a b : ℕ} (k : ℕ) (h : a ≤ b) :
    (a+k).factorial * b.factorial ≤ a.factorial * (b+k).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, ← Nat.factorial_mul_ascFactorial b]
  have t := Nat.ascFactorial_le k (Nat.succ_le_succ h)
  nlinarith only [Nat.mul_le_mul_left (a.factorial*b.factorial) t]

private theorem shift_lt {a b k : ℕ} (h : a < b) (hk : 0 < k) :
    (a+k).factorial * b.factorial < a.factorial * (b+k).factorial := by
  rw [← Nat.factorial_mul_ascFactorial, ← Nat.factorial_mul_ascFactorial b]
  have t := rise_lt h hk
  unfold rise at t
  nlinarith only [Nat.mul_lt_mul_of_pos_left t (Nat.mul_pos a.factorial_pos b.factorial_pos)]

private theorem collision_order {x y z u v w : ℕ}
    (hxy : x ≤ y) (hyz : y ≤ z) (hs : x+y+z=u+v+w)
    (hz : z ≤ w) (he : den (x,y,z) = den (u,v,w)) (hne : (x,y,z) ≠ (u,v,w)) : x < u := by
  by_contra! hu
  dsimp [den] at he
  by_cases hv : v ≤ y
  · let a := x-u
    let b := y-v
    have ex : x=u+a := by dsimp [a]; omega
    have ey : y=v+b := by dsimp [b]; omega
    have ew : w=z+a+b := by omega
    have t := shift_le a (show u ≤ z by omega)
    have s := shift_le b (show v ≤ z+a by omega)
    have chain : (u+a).factorial*(v+b).factorial*z.factorial ≤
        u.factorial*(v+b).factorial*(z+a).factorial := by
      nlinarith only [Nat.mul_le_mul_left (v+b).factorial t]
    have chain' : u.factorial*(v+b).factorial*(z+a).factorial ≤
        u.factorial*v.factorial*(z+a+b).factorial := by
      nlinarith only [Nat.mul_le_mul_left u.factorial s]
    rw [ex,ey,ew] at he
    by_cases ha : 0 < a
    · have l := shift_lt (show u < z by omega) ha
      nlinarith only [he, chain', Nat.mul_lt_mul_of_pos_left l (v+b).factorial_pos]
    · have hb : 0 < b := by
        by_contra! h
        apply hne
        simp only [Prod.mk.injEq]
        omega
      have l := shift_lt (show v < z+a by omega) hb
      nlinarith only [he, chain, Nat.mul_lt_mul_of_pos_left l u.factorial_pos]
  · let a := v-y
    let b := w-z
    have ex : x=u+b+a := by dsimp [a,b]; omega
    have ev : v=y+a := by dsimp [a]; omega
    have ew : w=z+b := by dsimp [b]; omega
    have l := shift_lt (show u+b < y by omega) (show 0<a by omega)
    have s := shift_le b (show u ≤ z by omega)
    rw [ex,ev,ew] at he
    nlinarith only [he, Nat.mul_lt_mul_of_pos_left l z.factorial_pos,
      Nat.mul_le_mul_left (y+a).factorial s]

private theorem collision_eq {x y z s t : ℕ}
    (he : den (x,y+s+t,z) = den (x+s,y,z+t)) :
    rise x s * rise z t = rise y (s+t) := by
  dsimp [den] at he
  rw [Nat.add_assoc, ← Nat.factorial_mul_ascFactorial y, ← Nat.factorial_mul_ascFactorial x,
    ← Nat.factorial_mul_ascFactorial z] at he
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.mul_pos x.factorial_pos y.factorial_pos)
    z.factorial_pos)
  dsimp [rise]
  nlinarith only [he]

private theorem prime_shift {x y z u v w p H : ℕ} (hxy : x ≤ y) (hyz : y ≤ z)
    (hp : p.Prime) (hzp : z < p) (hpH : p ≤ z+H) (he : den (x,y,z) = den (u,v,w)) :
    w-z ≤ H := by
  by_contra! ht
  have h := hp.dvd_factorial.mpr (show p ≤ w by omega)
  have h' : p ∣ den (u,v,w) := dvd_mul_of_dvd_right h _
  rw [← he] at h'
  simp only [den, hp.dvd_mul, hp.dvd_factorial] at h'
  omega

private theorem scaled_rise (a b k : ℕ) (c d : ℝ) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ i < k, c*(a+1+(i:ℝ)) ≤ d*(b+1+(i:ℝ))) :
    c^k * (rise a k : ℝ) ≤ d^k * (rise b k : ℝ) := by
  induction k with
  | zero => simp [rise, Nat.ascFactorial_zero]
  | succ k ih =>
    have prev := ih (fun i hi ↦ h i (by omega))
    have m := mul_le_mul (h k (by omega)) prev
      (mul_nonneg (pow_nonneg hc _) (by positivity)) (by positivity)
    unfold rise at *
    simp only [pow_succ, Nat.ascFactorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    linarith only [m]

private theorem small_shift {n D K H x v z s t : ℕ}
    (hd : 0 < D) (top : 2*D*H ≤ n) (hn : x+(v+s+t)+z=n)
    (hu : x+s ≤ v) (ht : t ≤ H) (hgap : n/D < v+s+t-x)
    (hw : z+t ≤ n)
    (hk : (4*D:ℝ) ≤ (1+1/(2*(D:ℝ)))^K)
    (he : rise x s * rise z t = rise v (s+t)) : s ≤ K*H := by
  let B : ℝ := 1+1/(2*(D:ℝ))
  have dp : (0:ℝ) < D := by exact_mod_cast hd
  have B1 : 1 < B := by dsimp [B]; linarith [show (0:ℝ)<1/(2*D) by positivity]
  have hg := (Nat.div_lt_iff_lt_mul hd).mp hgap
  have Ht := Nat.mul_le_mul_left (2*D) ht
  have hdif : v+s+t-x+x=v+s+t := by omega
  have g1 : n < 2*D*(v+t-x) := by
    have eq : v+t-x+x=v+t := by omega
    have := Nat.mul_le_mul_left D (show v+s+t-x ≤ 2*(v+t-x) by omega)
    nlinarith only [hg,this]
  have g2 : n ≤ 4*D*v := by
    have l := Nat.mul_le_mul_left D (show v+s+t-x ≤ 2*v+t by omega)
    nlinarith only [hg,l,Ht,top]
  have h₁ := scaled_rise x (v+t) s B 1 (by linarith only [B1]) (by norm_num)
  have h₁' : B^s * (rise x s : ℝ) ≤ rise (v+t) s := by
    apply le_trans (h₁ ?_) (by simp)
    intro i hi
    have hi' : x+1+i ≤ n := by omega
    have l : x+1+i ≤ 2*D*(v+t-x) := by omega
    have ee : v+t-x+x=v+t := by omega
    have lc : (x:ℝ)+1+i ≤ 2*D*((v:ℝ)+t-x) := by
      have le' : (x:ℝ)+1+i ≤ 2*D*((v+t-x:ℕ):ℝ) := by exact_mod_cast l
      have eq' : ((v+t-x:ℕ):ℝ)+x=(v:ℝ)+t := by exact_mod_cast ee
      nlinarith only [le',congrArg (fun w : ℝ ↦ 2*D*w) eq']
    dsimp [B]
    push_cast
    rw [one_mul,add_mul,one_mul,one_div_mul_eq_div]
    linarith [(div_le_iff₀ (by positivity : (0:ℝ)<2*D)).mpr
      (show (x:ℝ)+1+i ≤ ((v:ℝ)+t-x)*(2*D) by linarith only [lc])]
  have h₂ : (rise z t : ℝ) ≤ (4*(D:ℝ))^t * rise v t := by
    have m := scaled_rise z v t 1 (4*D) (by norm_num) (by positivity) (by
      intro i hi
      have l : z+1+i ≤ 4*D*v := by omega
      have l' : (z:ℝ)+1+i ≤ 4*D*v := by exact_mod_cast l
      rw [one_mul]
      nlinarith [show 0 ≤ (D:ℝ)*i by positivity])
    simpa using m
  have split : rise v (s+t) = rise v t * rise (v+t) s := by
    simpa only [rise, Nat.add_right_comm, Nat.add_comm s t] using
      (Nat.ascFactorial_mul_ascFactorial (v+1) t s).symm
  rw [split] at he
  have eqr : (rise x s : ℝ) * rise z t = (rise v t : ℝ)*rise (v+t) s := by exact_mod_cast he
  have p := Nat.ascFactorial_pos x s
  have q := Nat.ascFactorial_pos v t
  have xp : (0:ℝ) < rise x s := by exact_mod_cast p
  have vp : (0:ℝ) < rise v t := by exact_mod_cast q
  have cmp : B^s ≤ (4*(D:ℝ))^t := by
    apply le_of_mul_le_mul_right (a := (rise x s:ℝ)*(rise v t:ℝ)) _ (mul_pos xp vp)
    nlinarith only [eqr,mul_le_mul_of_nonneg_left h₁' vp.le,mul_le_mul_of_nonneg_left h₂ xp.le]
  have m := pow_le_pow_left₀ (show 0 ≤ (4*(D:ℝ)) by positivity) hk t
  rw [← pow_mul] at m
  by_contra! h
  have lt := pow_lt_pow_right₀ B1 (show K*t < s from lt_of_le_of_lt (Nat.mul_le_mul_left _ ht) h)
  exact (not_lt_of_ge (cmp.trans m)) lt

private def fits (n : ℕ) (c q : Triple) : Prop :=
  q ∈ rows n ∧ q.2.2=c.1 ∧ 0<c.2.1 ∧ c.2.1+c.2.2 ≤ q.2.1 ∧
    rise q.1 c.2.1 * rise c.1 c.2.2 = rise (q.2.1-c.2.1-c.2.2) (c.2.1+c.2.2)

private theorem fits_unique (n : ℕ) (c q r : Triple) (h : fits n c q) (g : fits n c r) : q=r := by
  rcases c with ⟨z,s,t⟩
  rcases q with ⟨x,y,z₁⟩
  rcases r with ⟨u,v,z₂⟩
  obtain ⟨hq,rfl,hs,hy,he⟩ := h
  obtain ⟨hr,rfl,_,hv,hf⟩ := g
  have hq' := mem_rows.mp hq
  have hr' := mem_rows.mp hr
  dsimp only at *
  have mono : ∀ i j a b : ℕ, i<j → s+t ≤ a → s+t ≤ b → a+i=b+j →
      rise i s * rise z₂ t = rise (a-s-t) (s+t) →
      rise j s * rise z₂ t = rise (b-s-t) (s+t) → False := by
    intro i j a b hij ha hb hab ei ej
    have le := Nat.mul_le_mul_right (rise z₂ t)
      (Nat.ascFactorial_le s (Nat.succ_le_succ hij.le))
    have lt := rise_lt (show b-s-t < a-s-t by omega) (show 0<s+t by omega)
    change rise i s * rise z₂ t ≤ rise j s * rise z₂ t at le
    omega
  by_cases l : x<u
  · exact False.elim (mono x u y v l hy hv (by omega) he hf)
  by_cases l' : u<x
  · exact False.elim (mono u x v y l' hv hy (by omega) hf he)
  have hxu : x = u := by omega
  have hyv : y = v := by omega
  rw [hxu, hyv]

private noncomputable def decode (n : ℕ) (c : Triple) : Triple := by
  classical
  exact if h : ∃ q, fits n c q then h.choose else (0,0,0)

private theorem decode_eq {n c q} (h : fits n c q) : decode n c = q := by
  rw [decode, dif_pos (show ∃ q, fits n c q from ⟨q,h⟩)]
  exact fits_unique _ _ _ _ (Classical.choose_spec _) h

private theorem representatives (n : ℕ) : ∃ f : ℕ → Triple, ∀ q ∈ rows n,
    f (den q) ∈ rows n ∧ den (f (den q)) = den q ∧ q.2.2 ≤ (f (den q)).2.2 := by
  classical
  have chooseMax (v : ℕ) : ∃ r : Triple, ∀ q ∈ rows n, den q=v →
      r ∈ rows n ∧ den r=v ∧ q.2.2 ≤ r.2.2 := by
    let s := (rows n).filter fun q ↦ den q=v
    by_cases h : s.Nonempty
    · obtain ⟨r,hr,hm⟩ := s.exists_max_image (fun q ↦ q.2.2) h
      exact ⟨r, fun q hq he ↦ ⟨(Finset.mem_filter.mp hr).1,(Finset.mem_filter.mp hr).2,
        hm q (Finset.mem_filter.mpr ⟨hq,he⟩)⟩⟩
    · exact ⟨(0,0,0), fun q hq he ↦ False.elim (h ⟨q, Finset.mem_filter.mpr ⟨hq,he⟩⟩)⟩
  exact ⟨fun v ↦ (chooseMax v).choose, fun q hq ↦ (chooseMax _).choose_spec q hq rfl⟩

theorem OMA.solution : OMA.R_oeis_a086753_R1.H2 := by
  classical
  intro D hD
  have dp : (0:ℝ) < D := by exact_mod_cast hD
  have B1 : (1:ℝ) < 1+1/(2*D) := by linarith [show (0:ℝ)<1/(2*D) by positivity]
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (4*(D:ℝ)) B1
  refine ⟨K, ?_⟩
  intro n H ht
  let G := (Finset.range (n+1)).filter fun z ↦ ¬ ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H
  change n^2+6*n ≤ 12*(a n+(n+1)*G.card+(n+1)*(n/D+1)+(n+1)*((K*H+1)*(H+1))) ∧ _
  constructor
  · obtain ⟨rep,good⟩ := representatives n
    let r := Finset.range (n+1)
    let codes := r ×ˢ Finset.range (K*H+1) ×ˢ Finset.range (H+1)
    let bases := ((rows n).image den).image rep
    let gaps := (r ×ˢ G).image (fun p ↦ (p.1,n-p.1-p.2,p.2))
    let near := (r ×ˢ Finset.range (n/D+1)).image (fun p ↦ (p.1,p.1+p.2,n-p.1-(p.1+p.2)))
    let rest := codes.image (decode n)
    have sub : rows n ⊆ bases ∪ gaps ∪ near ∪ rest := by
      rintro ⟨x,y,z⟩ hq
      obtain ⟨hxy,hyz,hn⟩ := mem_rows.mp hq
      have xr : x ∈ r := Finset.mem_range.mpr (by omega)
      have zr : z ∈ r := Finset.mem_range.mpr (by omega)
      simp only [Finset.mem_union]
      by_cases hg : z ∈ G
      · exact Or.inl (Or.inl (Or.inr (Finset.mem_image.mpr
          ⟨(x,z),Finset.mem_product.mpr ⟨xr,hg⟩, by dsimp; congr 2 <;> omega⟩)))
      by_cases hd : y-x ≤ n/D
      · exact Or.inl (Or.inr (Finset.mem_image.mpr
          ⟨(x,y-x),Finset.mem_product.mpr ⟨xr,Finset.mem_range.mpr (by omega)⟩,
            by dsimp; congr 2 <;> omega⟩))
      obtain ⟨hrep,he,hz⟩ := good _ hq
      generalize er : rep (den (x,y,z)) = r' at *
      rcases r' with ⟨u,v,w⟩
      have hbase : (u,v,w) ∈ bases := Finset.mem_image.mpr
        ⟨_,Finset.mem_image_of_mem den hq,er⟩
      by_cases ee : (x,y,z)=(u,v,w)
      · exact Or.inl (Or.inl (Or.inl (ee.symm ▸ hbase)))
      obtain ⟨huv,hvw,hN⟩ := mem_rows.mp hrep
      dsimp only at hz
      have hx := collision_order hxy hyz (hn.trans hN.symm) hz he.symm ee
      have hp : ∃ p : ℕ, p.Prime ∧ z<p ∧ p≤z+H := by
        by_contra hp
        exact hg (Finset.mem_filter.mpr ⟨zr,hp⟩)
      obtain ⟨p,prime,hp,hH⟩ := hp
      have hT := prime_shift hxy hyz prime hp hH he.symm
      let s := u-x
      let t := w-z
      have ex : x+s=u := by dsimp [s]; omega
      have ez : z+t=w := by dsimp [t]; omega
      have ey : v+s+t=y := by omega
      have e := collision_eq (x:=x) (y:=v) (z:=z) (s:=s) (t:=t) (by rw [ey,ex,ez]; exact he.symm)
      have hs := small_shift hD ht (by rwa [ey]) (by rwa [ex]) hT
        (show n/D < v+s+t-x by omega) (show z+t ≤ n by omega) hK.le e
      have hf : fits n (z,s,t) (x,y,z) :=
        ⟨hq,rfl,show 0<s by omega,show s+t≤y by omega,
          show rise x s * rise z t = rise (y-s-t) (s+t) by rwa [show y-s-t=v by omega]⟩
      exact Or.inr (Finset.mem_image.mpr ⟨(z,s,t),Finset.mem_product.mpr
        ⟨zr,Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show s<K*H+1 by omega),Finset.mem_range.mpr
          (show t<H+1 by dsimp [t]; omega)⟩⟩,decode_eq hf⟩)
    have cb : bases.card ≤ a n := by rw [a_rows]; exact Finset.card_image_le
    have cg : gaps.card ≤ (n+1)*G.card := Finset.card_image_le.trans (by simp [r])
    have cn : near.card ≤ (n+1)*(n/D+1) := Finset.card_image_le.trans (by simp [r])
    have cr : rest.card ≤ (n+1)*((K*H+1)*(H+1)) := Finset.card_image_le.trans (by simp [codes,r])
    apply (row_bounds n).1.trans
    apply Nat.mul_le_mul_left
    have := Finset.card_le_card sub
    have := Finset.card_union_le (bases ∪ gaps ∪ near) rest
    have := Finset.card_union_le (bases ∪ gaps) near
    have := Finset.card_union_le bases gaps
    omega
  · rw [a_rows]
    exact (Nat.mul_le_mul_left 12 Finset.card_image_le).trans (row_bounds n).2
