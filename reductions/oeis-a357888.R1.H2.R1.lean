import OMAReductions.R_oeis_a357888_R1

-- Credit: @Deldor14. The boundary-shortening observation is due to
-- R. J. Simpson, Convex lattice polygons of minimum area (1990), Theorem 1.
namespace OMA.R_oeis_a357888_R1_H2_R1
open OMA.S_oeis_a357888 Finset

theorem side_nonneg {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    {i j : ℕ} (hi : i<n) (hj : j<n) :
    0 ≤ cross (p (i+1)-p i) (p j-p i) := by
  by_cases a : j=i
  · subst j; simp [cross]
  by_cases b : j=(i+1)%n
  · rw [b,hp.2.1.map_mod_nat]; simp [cross,mul_comm]
  exact (hp.2.2 i j hi hj a b).le

theorem cycle_cross (a b c : ℤ × ℤ) :
    cross (b-a) (c-a) = cross (c-b) (a-b) := by simp [cross]; ring

/-- All other vertices lie strictly beyond the ear diagonal. The positive
supporting functional at the tested vertex rules out an interior point
of the ear, using only the catalogue's side-by-side inequalities. -/
theorem beyond_ear {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    {j : ℕ} (hj : j<n) (hm : 2<j) :
    0 < cross (p 2-p 0) (p j-p 0) := by
  have hn := hp.1
  let L (a : ℕ) := cross (p (j+1)-p j) (p a-p j)
  have l0 : 0 ≤ L 0 := side_nonneg hp hj (by omega)
  have l1 : 0 ≤ L 1 := side_nonneg hp hj (by omega)
  have l2 : 0 ≤ L 2 := side_nonneg hp hj (by omega)
  have strict : 0 < L 0 ∨ 0 < L 2 := by
    by_cases h : 0 = (j+1)%n
    · exact Or.inr (hp.2.2 j 2 hj (by omega) (by omega) (by omega))
    · exact Or.inl (hp.2.2 j 0 hj (by omega) (by omega) h)
  have hab := hp.2.2 0 j (by omega) hj (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; omega)
  have hbc := hp.2.2 1 j (by omega) hj (by omega) (by rw [Nat.mod_eq_of_lt (by omega : 1+1<n)]; omega)
  have eq : cross (p 2-p 0) (p j-p 0)*L 1 =
      cross (p 1-p 0) (p j-p 0)*L 2 + cross (p 2-p 1) (p j-p 1)*L 0 := by
    dsimp [L,cross]; ring
  change 0 < cross (p 1-p 0) (p j-p 0) at hab
  change 0 < cross (p 2-p 1) (p j-p 1) at hbc
  have pos : 0 < cross (p 2-p 0) (p j-p 0)*L 1 := by
    rw [eq]
    exact strict.elim (fun h => add_pos_of_nonneg_of_pos (mul_nonneg hab.le l2) (mul_pos hbc h))
      (fun h => add_pos_of_pos_of_nonneg (mul_pos hab h) (mul_nonneg hbc.le l0))
  exact pos_of_mul_pos_left pos l1

theorem affine_eval (a b c q x y : ℤ × ℤ) (A B C M : ℤ)
    (mass : M=A+B+C)
    (hx : M*q.1=A*a.1+B*b.1+C*c.1) (hy : M*q.2=A*a.2+B*b.2+C*c.2) :
    M*cross (y-x) (q-x) = A*cross (y-x) (a-x)+B*cross (y-x) (b-x)+C*cross (y-x) (c-x) := by
  simp only [cross,Prod.fst_sub,Prod.snd_sub]
  linear_combination (y.1-x.1)*hy-(y.2-x.2)*hx+
    ((y.2-x.2)*x.1-(y.1-x.1)*x.2)*mass

/-- Move vertex 1 into its closed ear, retaining positive weight at vertex
1 and placing positive total weight on its neighbours. -/
theorem slide {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (q : ℤ × ℤ) {A B C M : ℤ} (ha : 0≤A) (hb : 0<B) (hc : 0≤C)
    (mass : M=A+B+C) (less : B<M)
    (hx : M*q.1=A*(p 0).1+B*(p 1).1+C*(p 2).1)
    (hy : M*q.2=A*(p 0).2+B*(p 1).2+C*(p 2).2) :
    ∃ r, IsConvexGon n r ∧ area2 n r < area2 n p := by
  have hn := hp.1
  have mpos : 0<M := by omega
  let r (i : ℕ) := if i%n=1 then q else p i
  have per : Function.Periodic r n := by
    intro i
    simp [r,hp.2.1 i]
  have at_i (i) (hi : i<n) : r i = if i=1 then q else p i := by
    simp [r,Nat.mod_eq_of_lt hi]
  have r0 : r 0 = p 0 := by simp [r]
  have r1 : r 1 = q := by simp [r,Nat.mod_eq_of_lt (by omega : 1<n)]
  have r2 : r 2 = p 2 := by simp [r,Nat.mod_eq_of_lt (by omega : 2<n)]
  have next (i) (hi : i<n) (h0 : i≠0) : r (i+1)=p (i+1) := by
    by_cases ok : i+1<n
    · simp [r,Nat.mod_eq_of_lt ok,h0]
    · simp [r,show i+1=n by omega]
  have F := affine_eval (p 0) (p 1) (p 2) q
  have lin (x y : ℤ × ℤ) := F x y A B C M mass hx hy
  have turn := hp.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  change 0 < cross (p 1-p 0) (p 2-p 0) at turn
  refine ⟨r,⟨hn,per,?_⟩,?_⟩
  · intro i j hi hj ne ns
    by_cases iz : i=0
    · subst i
      change 0 < cross (r 1-r 0) (r j-r 0)
      have j1 : j≠1 := by simpa [Nat.mod_eq_of_lt (by omega : 0+1<n)] using ns
      rw [r1,r0,at_i j hj,if_neg j1,cycle_cross,cycle_cross]
      have h := lin (p j) (p 0)
      have b : 0 < cross (p 0-p j) (p 1-p j) := by
        rw [cycle_cross]; exact hp.2.2 0 j (by omega) hj ne ns
      have c : 0 ≤ cross (p 0-p j) (p 2-p j) := by
        rw [cycle_cross]; by_cases h2 : j=2
        · subst j; simp [cross,mul_comm]
        · exact (beyond_ear hp hj (by omega)).le
      have a : cross (p 0-p j) (p 0-p j) = 0 := by simp [cross,mul_comm]
      rw [a,mul_zero,zero_add] at h
      exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_pos_of_nonneg (mul_pos hb b) (mul_nonneg hc c)) mpos.le
    by_cases io : i=1
    · subst i
      change 0 < cross (r 2-r 1) (r j-r 1)
      rw [r2,r1,at_i j hj,if_neg ne,cycle_cross]
      have h := lin (p 2) (p j)
      have b : 0 < cross (p j-p 2) (p 1-p 2) := by
        rw [←cycle_cross]; exact hp.2.2 1 j (by omega) hj ne ns
      have a : 0 ≤ cross (p j-p 2) (p 0-p 2) := by
        rw [←cycle_cross]
        by_cases z : j=0
        · subst j; simp [cross]
        · have j2 : j≠2 := by simpa [Nat.mod_eq_of_lt (by omega : 1+1<n)] using ns
          exact (beyond_ear hp hj (by omega)).le
      have c : cross (p j-p 2) (p 2-p 2)=0 := by simp [cross]
      rw [c,mul_zero,add_zero] at h
      exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_nonneg_of_pos (mul_nonneg ha a) (mul_pos hb b)) mpos.le
    rw [next i hi iz,at_i i hi,if_neg io,at_i j hj]
    split_ifs with j1
    · subst j
      have h := lin (p i) (p (i+1))
      have b := hp.2.2 i 1 hi hj ne ns
      have a := side_nonneg hp hi (j:=0) (by omega)
      have c := side_nonneg hp hi (j:=2) (by omega)
      exact pos_of_mul_pos_right (h.symm ▸ add_pos_of_pos_of_nonneg
        (add_pos_of_nonneg_of_pos (mul_nonneg ha a) (mul_pos hb b)) (mul_nonneg hc c)) mpos.le
    · exact hp.2.2 i j hi hj ne ns
  · let gain (i : ℕ) := cross (p i) (p (i+1))-cross (r i) (r (i+1))
    have sum : area2 n p-area2 n r = gain 0+gain 1 := by
      unfold area2
      rw [← sum_sub_distrib]
      change ∑ i ∈ range n, gain i = _
      rw [← sum_subset (s₁:=({0,1}:Finset ℕ)) (s₂:=range n) (by
        intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [show 1<n by omega,show 0<n by omega]) (by
        intro i hi h
        have lt := mem_range.mp hi
        simp at h
        simp [gain,next i lt h.1,at_i i lt,h.2])]
      simp
    have loss : M*(gain 0+gain 1) = (M-B)*cross (p 1-p 0) (p 2-p 0) := by
      dsimp [gain]
      rw [r0,r1,r2]
      simp only [cross,Prod.fst_sub,Prod.snd_sub]
      linear_combination ((p 0).2-(p 2).2)*hx+((p 2).1-(p 0).1)*hy+
        ((p 0).1*(p 2).2-(p 0).2*(p 2).1)*mass
    have pos := mul_pos (sub_pos.mpr less) turn
    rw [← loss] at pos
    have := pos_of_mul_pos_right pos mpos.le
    omega

theorem translated_area (n : ℕ) {p : ℕ → ℤ × ℤ} (period : Function.Periodic p n) :
    area2 n p = ∑ i ∈ range n, cross (p (i+1)-p i) (p 0-p i) := by
  let f i := cross (p 0) (p i)
  have change' (i : ℕ) : cross (p i) (p (i+1)) - cross (p (i+1)-p i) (p 0-p i) =
      f (i+1)-f i := by simp [f,cross]; ring
  have hn : p n = p 0 := by simpa using period 0
  apply sub_eq_zero.mp
  unfold area2
  rw [← sum_sub_distrib]
  simp only [change',sum_range_sub]
  simp [f,hn]

theorem has_minimum {n : ℕ} (hn : 3≤n) :
    ∃ p, IsConvexGon n p ∧ ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q := by
  let p (i : ℕ) : ℤ × ℤ := let x : ℤ := (i%n : ℕ); (x,x^2)
  have good : IsConvexGon n p := by
    refine ⟨hn,fun i => ?_,?_⟩
    · simp [p]
    intro i j hi hj ne ns
    by_cases h : i+1<n
    · rw [Nat.mod_eq_of_lt h] at ns
      simp only [p,cross,Prod.fst_sub,Prod.snd_sub,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
        Nat.mod_eq_of_lt h,Nat.cast_add,Nat.cast_one]
      rcases lt_or_gt_of_ne ne with a|a
      · have d : 0 < (i:ℤ)-j := by omega
        nlinarith [mul_pos d (by omega : 0 < (i:ℤ)+1-j)]
      · have d : 0 < (j:ℤ)-i-1 := by omega
        nlinarith [mul_pos d (by omega : 0 < (j:ℤ)-i)]
    · have hlast : i+1=n := by omega
      rw [hlast,Nat.mod_self] at ns
      simp only [p,cross,Prod.fst_sub,Prod.snd_sub,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj,
        hlast,Nat.mod_self,Nat.cast_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_sub]
      have x : 0 < (j:ℤ) := by omega
      have y : 0 < (i:ℤ)-j := by omega
      nlinarith [mul_pos (mul_pos (by omega : 0<(i:ℤ)) x) y]
  have nonneg (q) (hq : IsConvexGon n q) : 0 ≤ area2 n q := by
    rw [translated_area n hq.2.1]
    exact sum_nonneg (fun i hi => side_nonneg hq (mem_range.mp hi) (by omega))
  let P (k : ℕ) := ∃ q, IsConvexGon n q ∧ (area2 n q).toNat=k
  have someP : ∃ k, P k := ⟨_,p,good,rfl⟩
  classical
  obtain ⟨q,hq,hk⟩ := Nat.find_spec someP
  refine ⟨q,hq,fun r hr => ?_⟩
  have bound := Nat.find_min' someP (show P (area2 n r).toNat from ⟨r,hr,rfl⟩)
  rw [← hk] at bound
  have := nonneg q hq
  have := nonneg r hr
  omega

theorem rotate_min {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (t : ℕ) :
    IsConvexGon n (fun i => p (i+t)) ∧ area2 n (fun i => p (i+t)) = area2 n p := by
  have hn := hp.1
  have period := hp.2.1
  have norm (k : ℕ) : p (k%n+1) = p (k+1) := by
    rw [← period.map_mod_nat (k%n+1),Nat.mod_add_mod,period.map_mod_nat]
  constructor
  · refine ⟨hn,fun i => ?_,?_⟩
    · simpa only [Nat.add_right_comm] using period (i+t)
    intro i j hi hj ne ns
    have ne' : (j+t)%n ≠ (i+t)%n := by
      intro h
      exact ne ((Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (show j+t ≡ i+t [MOD n] from h)).eq_of_lt_of_lt hj hi)
    have ns' : (j+t)%n ≠ ((i+t)%n+1)%n := by
      rw [Nat.mod_add_mod,Nat.add_right_comm i t 1]
      intro h
      have eq := Nat.ModEq.add_right_cancel (Nat.ModEq.refl t) (show j+t ≡ (i+1)+t [MOD n] from h)
      exact ns ((Nat.mod_eq_of_lt hj).symm.trans eq)
    have side := hp.2.2 ((i+t)%n) ((j+t)%n) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) ne' ns'
    simpa only [norm,period.map_mod_nat,Nat.add_right_comm i 1 t] using side
  · let f (i : ℕ) := cross (p i) (p (i+1))
    have fp (i) : f (i+n)=f i := by
      simp only [f,Nat.add_right_comm i n 1,period i,period (i+1)]
    unfold area2
    simp_rw [Nat.add_right_comm _ 1 t]
    change ∑ i ∈ range n, f (i+t) = ∑ i ∈ range n, f i
    induction t with
    | zero => simp
    | succ t ih =>
      have eq := sum_range_succ' (fun i => f (i+t)) n
      rw [sum_range_succ] at eq
      simp only [Nat.zero_add,Nat.add_right_comm _ 1 t] at eq
      have ee : f (n+t)=f t := by rw [Nat.add_comm n t,fp]
      rw [ee] at eq
      simpa only [Nat.add_succ,← Nat.add_assoc] using (show (∑ i ∈ range n, f (i+t+1)) =
        ∑ i ∈ range n, f i by omega)

/-- For every pair of consecutive edges in a smallest-area polygon the
diagonal of their ear is its determinant times a primitive vector. Both
smaller determinants in this unimodular subdivision are exactly one. -/
theorem first_ear {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (hm : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) :
    let u := p 1-p 0
    let v := p 2-p 1
    ∃ w : ℤ × ℤ, u+v = cross u v • w ∧ cross u w=1 ∧ cross w v=1 := by
  let u := p 1-p 0
  let s := p 2-p 0
  let D := cross u s
  have hn := hp.1
  have pos : 0 < D := hp.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  have no (q : ℤ × ℤ) (A B C M : ℤ) (a : 0≤A) (b : 0<B) (c : 0≤C)
      (mass : M=A+B+C) (less : B<M)
      (hx : M*q.1=A*(p 0).1+B*(p 1).1+C*(p 2).1)
      (hy : M*q.2=A*(p 0).2+B*(p 1).2+C*(p 2).2) : False := by
    obtain ⟨r,hr,loss⟩ := slide hp q a b c mass less hx hy
    exact (not_lt_of_ge (hm _ hr)) loss
  let g := u.1.gcd u.2
  have nz : g ≠ 0 := by
    intro h
    obtain ⟨a,b⟩ := Int.gcd_eq_zero_iff.mp h
    change 0 < u.1*s.2-u.2*s.1 at pos
    simp [a,b] at pos
  have primitive : g=1 := by
    by_contra ng
    have big : 1<(g:ℤ) := by omega
    let q : ℤ × ℤ := ((p 0).1 + u.1 / g,(p 0).2 + u.2 / g)
    have X := Int.mul_ediv_cancel' (Int.gcd_dvd_left u.1 u.2)
    have Y := Int.mul_ediv_cancel' (Int.gcd_dvd_right u.1 u.2)
    apply no q (g-1) 1 0 g (by omega) (by decide) (by decide) (by omega) big
    · change (g:ℤ)*((p 0).1+u.1/g)=_
      rw [mul_add,show (g:ℤ)*(u.1/g)=u.1 from X]
      simp [u]; ring
    · change (g:ℤ)*((p 0).2+u.2/g)=_
      rw [mul_add,show (g:ℤ)*(u.2/g)=u.2 from Y]
      simp [u]; ring
  let z : ℤ × ℤ := (-u.1.gcdB u.2,u.1.gcdA u.2)
  have bz : cross u z=1 := by
    have e := Int.gcd_eq_gcd_ab u.1 u.2
    change (g:ℤ)=_ at e
    simpa [cross,z,primitive] using e.symm
  let h := cross s z
  have repr (x y : ℤ × ℤ) (uu : cross u z=1) (ex : x=s) (ey : y=u) :
      x.1 = h*y.1+D*z.1 ∧ x.2 = h*y.2+D*z.2 := by
    subst x; subst y
    dsimp [h,D,cross] at uu ⊢
    constructor
    · linear_combination -s.1*uu
    · linear_combination -s.2*uu
  obtain ⟨ex,ey⟩ := repr s u bz rfl rfl
  have div : D ∣ h := by
    by_contra nd
    let r := h%D
    let k := h/D
    have rp : 0<r := lt_of_le_of_ne (Int.emod_nonneg _ pos.ne') (by
      intro eq; apply nd; exact Int.dvd_of_emod_eq_zero eq.symm)
    have rl : r<D := Int.emod_lt_of_pos _ pos
    have rem : r+D*k=h := Int.emod_add_mul_ediv _ _
    let q : ℤ × ℤ := ((p 0).1+(k+1)*u.1+z.1,(p 0).2+(k+1)*u.2+z.2)
    apply no q (r-1) (D-r) 1 D (by omega) (by omega) (by decide) (by omega) (by omega)
    · dsimp only [q]
      have e : (p 2).1-(p 0).1=h*u.1+D*z.1 := ex
      have f : (p 1).1=(p 0).1+u.1 := by simp [u]
      rw [f]
      linear_combination u.1*rem-e
    · dsimp only [q]
      have e : (p 2).2-(p 0).2=h*u.2+D*z.2 := ey
      have f : (p 1).2=(p 0).2+u.2 := by simp [u]
      rw [f]
      linear_combination u.2*rem-e
  obtain ⟨k,hk⟩ := div
  let w : ℤ × ℤ := (k*u.1+z.1,k*u.2+z.2)
  have wx : s.1=D*w.1 := by dsimp [w]; rw [ex,hk]; ring
  have wy : s.2=D*w.2 := by dsimp [w]; rw [ey,hk]; ring
  have one : cross u w=1 := by dsimp [w,cross] at bz ⊢; linear_combination bz
  have two : cross w (s-u)=1 := by
    dsimp only [cross,Prod.fst_sub,Prod.snd_sub] at one ⊢
    rw [wx,wy]
    linear_combination one
  change ∃ w, u+(p 2-p 1)=cross u (p 2-p 1) • w ∧ cross u w=1 ∧ cross w (p 2-p 1)=1
  have hsub : p 2-p 1=s-u := by dsimp [s,u]; abel
  have det : cross u (s-u)=D := by simp [cross,D]; ring
  rw [hsub,det]
  refine ⟨w,?_,one,two⟩
  ext <;> simp [wx,wy]

theorem rigid_minimum {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (hm : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) (i : ℕ) :
    let u := p (i+1)-p i
    let v := p (i+2)-p (i+1)
    ∃ w : ℤ × ℤ, u+v = cross u v • w ∧ cross u w=1 ∧ cross w v=1 := by
  obtain ⟨good,area⟩ := rotate_min hp i
  have local' := first_ear good (fun q hq => area ▸ hm q hq)
  simpa only [Nat.zero_add,Nat.add_comm 1 i,Nat.add_comm 2 i] using local'

theorem translated_area_at {n : ℕ} {p : ℕ → ℤ × ℤ} (period : Function.Periodic p n)
    (a : ℤ × ℤ) :
    area2 n p = ∑ i ∈ range n, cross (p (i+1)-p i) (a-p i) := by
  let f i := cross a (p i)
  have change' (i : ℕ) : cross (p i) (p (i+1)) - cross (p (i+1)-p i) (a-p i) =
      f (i+1)-f i := by simp [f,cross]; ring
  have hn : p n = p 0 := by simpa using period 0
  apply sub_eq_zero.mp
  unfold area2
  rw [← sum_sub_distrib]
  simp only [change',sum_range_sub]
  simp [f,hn]

theorem anchored_min {n : ℕ} (hn : 3≤n) :
    ∃ (p : ℕ → ℤ × ℤ) (D : ℤ), IsConvexGon n p ∧
      (∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) ∧
      p 0=(0,0) ∧ p 1=(1,0) ∧ p 2=(0,D) ∧ 0<D ∧
      ∀ i, cross (p (i+1)-p i) (p (i+2)-p (i+1)) ≤ D := by
  obtain ⟨v0,good0,min0⟩ := has_minimum hn
  let T (i : ℕ) := cross (v0 (i+1)-v0 i) (v0 (i+2)-v0 (i+1))
  have perT : Function.Periodic T n := by
    intro i
    simp only [T,Nat.add_right_comm i n 1,Nat.add_right_comm i n 2,
      good0.2.1 i,good0.2.1 (i+1),good0.2.1 (i+2)]
  obtain ⟨m,_,bound⟩ := (range n).exists_max_image T ⟨0,mem_range.mpr (by omega)⟩
  let p i := v0 (i+m)
  obtain ⟨hp,ar⟩ := rotate_min good0 m
  change IsConvexGon n p at hp
  have minimal (q) (hq : IsConvexGon n q) : area2 n p ≤ area2 n q := ar ▸ min0 q hq
  let u := p 1-p 0
  let v := p 2-p 1
  let D := cross u v
  obtain ⟨w,diag,basis,_⟩ := first_ear hp minimal
  let F (z : ℤ × ℤ) : ℤ × ℤ := (cross z w,cross u z)
  have dist (a b : ℤ × ℤ) : F a-F b=F (a-b) := by ext <;> simp [F,cross] <;> ring
  have det (a b : ℤ × ℤ) : cross (F a) (F b) = cross a b := by
    change cross u w=1 at basis
    dsimp [F,cross] at basis ⊢
    linear_combination (a.1*b.2-a.2*b.1)*basis
  let r (i : ℕ) := F (p i-p 0)
  have per : Function.Periodic r n := fun i => by simp [r,hp.2.1 i]
  have sub (i j : ℕ) : r i-r j = F (p i-p j) := by
    dsimp only [r]; rw [dist]; congr 1; abel
  have good : IsConvexGon n r := ⟨hn,per,by
    intro i j hi hj ne ns
    rw [sub,sub,det]
    exact hp.2.2 i j hi hj ne ns⟩
  have area : area2 n r = area2 n p := by
    rw [translated_area n per,translated_area n hp.2.1]
    simp only [sub,det]
  have origin : r 0=(0,0) := by simp [r,F,cross]
  have axis : r 1=(1,0) := by
    change (cross u w,cross u u)=(1,0)
    exact Prod.ext basis (by simp [cross,mul_comm])
  have corner : r 2=(0,D) := by
    have dd : p 2-p 0=D • w := calc
      p 2-p 0 = u+v := by dsimp [u,v]; abel
      _ = D • w := diag
    change (cross (p 2-p 0) w,cross u (p 2-p 0))=(0,D)
    rw [dd]
    apply Prod.ext
    · change (D*w.1)*w.2-(D*w.2)*w.1=0
      ring
    · change u.1*(D*w.2)-u.2*(D*w.1)=D
      change u.1*w.2-u.2*w.1=1 at basis
      linear_combination D*basis
  have pos := good.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  change 0<cross (r 1-r 0) (r 2-r 0) at pos
  rw [origin,axis,corner] at pos
  refine ⟨r,D,good,fun q hq => area ▸ minimal q hq,origin,axis,corner,by simpa [cross] using pos,?_⟩
  intro i
  rw [sub,sub,det]
  have h := bound ((i+m)%n) (mem_range.mpr (Nat.mod_lt _ (by omega)))
  rw [perT.map_mod_nat] at h
  simpa only [p,D,u,v,T,Nat.zero_add,Nat.add_right_comm i 1 m,Nat.add_right_comm i 2 m,
    Nat.add_comm 1 m,Nat.add_comm 2 m] using h

/-- After anchoring the primitive ear, all remaining vertices belong to a
finite triangular window determined by its determinant and the area. -/
theorem window {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    {D : ℤ} (o : p 0=(0,0)) (e : p 1=(1,0)) (c : p 2=(0,D))
    {j : ℕ} (jlo : 2<j) (jhi : j<n) :
    0 < -(p j).1 ∧ 0<(p j).2 ∧ (p j).2 < D*(1-(p j).1) ∧
    D*(1-(p j).1) ≤ area2 n p := by
  have hn := hp.1
  let f (i : ℕ) := cross (p (i+1)-p i) (p j-p i)
  have f0 : f 0=(p j).2 := by change cross (p 1-p 0) (p j-p 0)=_; rw [o,e]; simp [cross]
  have f1 : f 1=D*(1-(p j).1)-(p j).2 := by
    change cross (p 2-p 1) (p j-p 1)=_; rw [e,c]; simp [cross]; ring
  have y := hp.2.2 0 j (by omega) jhi (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; omega)
  have z := hp.2.2 1 j (by omega) jhi (by omega)
    (by rw [Nat.mod_eq_of_lt (by omega : 1+1<n)]; omega)
  change 0<f 0 at y
  change 0<f 1 at z
  rw [f0] at y
  rw [f1] at z
  have dpos := hp.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  change 0<cross (p 1-p 0) (p 2-p 0) at dpos
  rw [o,e,c] at dpos
  have dp : 0<D := by simpa [cross] using dpos
  have x := beyond_ear hp jhi jlo
  rw [o,c] at x
  have xpos : 0 < -(p j).1 := by
    apply pos_of_mul_pos_right (a:=D) _ dp.le
    simpa [cross] using x
  have area := translated_area_at hp.2.1 (p j)
  change area2 n p = ∑ i ∈ range n, f i at area
  have s : ({0,1}:Finset ℕ) ⊆ range n := by
    intro i hi; simp at hi; rcases hi with rfl|rfl <;> simp [show 1<n by omega,show 0<n by omega]
  have low := sum_le_sum_of_subset_of_nonneg (f:=f) s (fun i hi _ => side_nonneg hp (mem_range.mp hi) jhi)
  simp [f0,f1] at low
  exact ⟨xpos,y,by omega,by omega⟩

theorem positive_fan {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p) (o : p 0=(0,0))
    {i : ℕ} (a : 0 < i) (b : i+1 < n) : 0 < cross (p i) (p (i+1)) := by
  have h := hp.2.2 i 0 (by omega) (by have := hp.1; omega) (by omega)
    (by rw [Nat.mod_eq_of_lt b]; omega)
  rw [←cycle_cross] at h
  simpa [o,cross] using h

/-- The area and turn determine the next lattice vertex in a positive
triangle fan. The turn divides the sum of two consecutive fan areas when
the ear has the structure forced by area minimality. -/
theorem next_site (a b c w : ℤ × ℤ) (t h d : ℤ) (ht : t=cross a b)
    (hh : h=cross b c) (hd : d=cross (b-a) (c-b)) (pos : 0<t)
    (diag : (b-a)+(c-b)=d • w) :
    (t+h)%d=0 ∧ c.1=((t+h-d)*b.1-h*a.1)/t ∧
    c.2=((t+h-d)*b.2-h*a.2)/t := by
  have x := congrArg Prod.fst diag
  have y := congrArg Prod.snd diag
  change b.1-a.1+(c.1-b.1)=d*w.1 at x
  change b.2-a.2+(c.2-b.2)=d*w.2 at y
  have turn : t+h=d*cross b w := by
    rw [ht,hh]
    dsimp [cross]
    linear_combination b.1*y-b.2*x
  refine ⟨Int.emod_eq_zero_of_dvd ⟨_,turn⟩,?_,?_⟩
  · have eq : (t+h-d)*b.1-h*a.1=c.1*t := by rw [ht,hh,hd]; simp [cross]; ring
    rw [eq,Int.mul_ediv_cancel _ pos.ne']
  · have eq : (t+h-d)*b.2-h*a.2=c.2*t := by rw [ht,hh,hd]; simp [cross]; ring
    rw [eq,Int.mul_ediv_cancel _ pos.ne']

theorem passes_turn {n : ℕ} {p : ℕ → ℤ × ℤ} (hp : IsConvexGon n p)
    (hm : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q) (i : ℕ) :
    let a := p i
    let b := p (i+1)
    let c := p (i+2)
    let d := cross (b-a) (c-b)
    0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0 := by
  obtain ⟨w,h,_,_⟩ := rigid_minimum hp hm i
  obtain ⟨good,_⟩ := rotate_min hp i
  have hn := hp.1
  have turn := good.2.2 0 2 (by omega) (by omega) (by decide)
    (by rw [Nat.mod_eq_of_lt (by omega : 0+1<n)]; decide)
  simp only [Nat.zero_add,Nat.add_comm 1 i,Nat.add_comm 2 i] at turn
  let d := cross (p (i+1)-p i) (p (i+2)-p (i+1))
  have eq : d=cross (p (i+1)-p i) (p (i+2)-p i) := by dsimp [d,cross]; ring
  change 0<d ∧ _ ∧ _
  refine ⟨eq ▸ turn,Int.emod_eq_zero_of_dvd ⟨w.1,?_⟩,Int.emod_eq_zero_of_dvd ⟨w.2,?_⟩⟩
  · have z := congrArg Prod.fst h
    change _ = d*w.1 at z ⊢
    simpa using z
  · have z := congrArg Prod.snd h
    change _ = d*w.2 at z ⊢
    simpa using z

theorem reaches {n A : ℕ} {D : ℤ} {p : ℕ → ℤ × ℤ}
    (hp : IsConvexGon n p) (hm : ∀ q, IsConvexGon n q → area2 n p ≤ area2 n q)
    (o : p 0=(0,0)) (e : p 1=(1,0)) (c : p 2=(0,D)) (dp : 0<D)
    (largest : ∀ i, cross (p (i+1)-p i) (p (i+2)-p (i+1)) ≤ D)
    (bound : area2 n p ≤ A) :
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = true := by
  intro ok children go
  have hn := hp.1
  let f (i : ℕ) := (cross (p i) (p (i+1))).toNat
  have whole : ∑ i ∈ range n, f i ≤ A := by
    apply Int.ofNat_le.mp
    push_cast
    calc ∑ i ∈ range n, (f i:ℤ) = area2 n p := by
           apply sum_congr rfl
           intro i hi
           have h := side_nonneg hp (mem_range.mp hi) (j:=0) (by omega)
           rw [←cycle_cross,o] at h
           simpa [f,cross] using Int.toNat_of_nonneg (show 0≤cross (p i) (p (i+1)) from by simpa [cross] using h)
         _ ≤ A := bound
  have closing : p n=p 0 := by simpa using hp.2.1 0
  have closing1 : p (n+1)=p 1 := by simpa [Nat.add_comm] using hp.2.1 1
  have ok_at (i : ℕ) : ok (p i) (p (i+1)) (p (i+2)) = true := by
    exact decide_eq_true (passes_turn hp hm i)
  have run (k i budget : ℕ) (start : 1 ≤ i) (span : i+k+2=n)
      (enough : ∑ j ∈ range k, f (i+1+j) ≤ budget) :
      go k (p i) (p (i+1)) budget = true := by
    induction k generalizing i budget with
    | zero =>
      change (ok (p i) (p (i+1)) (0,0) && ok (p (i+1)) (0,0) (1,0)) = true
      have a : p (i+2)=(0,0) := by rw [show i+2=n by omega,closing,o]
      have b : p (i+1+2)=(1,0) := by rw [show i+1+2=n+1 by omega,closing1,e]
      simpa only [a,b,show i+1+1=i+2 by omega,Bool.and_eq_true] using And.intro (ok_at i) (ok_at (i+1))
    | succ k ih =>
      let a := p i
      let b := p (i+1)
      let z := p (i+2)
      let t := cross a b
      let h := cross b z
      let d := cross (b-a) (z-b)
      have tp : 0<t := positive_fan hp o (by omega) (by omega)
      have hp' : 0<h := positive_fan hp o (i:=i+1) (by omega) (by omega)
      have dt : 0<d := (passes_turn hp hm i).1
      obtain ⟨w,di,_,_⟩ := rigid_minimum hp hm i
      obtain ⟨div,zx,zy⟩ := next_site a b z w t h d rfl rfl rfl tp di
      have dl : d ≤ t+h := Int.le_of_dvd (by omega) (Int.dvd_of_emod_eq_zero div)
      let s := h.toNat-1
      let l := d.toNat-1
      have sdef : (s:ℤ)+1=h := by dsimp [s]; omega
      have ldef : (l:ℤ)+1=d := by dsimp [l]; omega
      have fs : f (i+1)=s+1 := by change h.toNat=_; dsimp [s]; omega
      have sum' : (∑ j ∈ range k, f (i+1+1+j)) + (s+1) ≤ budget := by
        rw [sum_range_succ'] at enough
        have eq (j : ℕ) : i+1+(j+1) = i+1+1+j := by omega
        have rr : (∑ j ∈ range k, f (i+1+(j+1))) = ∑ j ∈ range k, f (i+1+1+j) :=
          sum_congr rfl (fun j _ => congrArg f (eq j))
        rw [rr,Nat.add_zero,fs] at enough
        exact enough
      have low : k ≤ ∑ j ∈ range k, f (i+1+1+j) := by
        calc k = ∑ _j ∈ range k, 1 := by simp
             _ ≤ _ := sum_le_sum (by
               intro j hj
               have jj := mem_range.mp hj
               have zpos := positive_fan hp o (i:=i+1+1+j) (by omega) (by omega)
               dsimp [f]; omega)
      have bounds := window hp o e c (j:=i+2) (by omega) (by omega)
      have zp : ((t+h-d)*b.1-h*a.1)/t = z.1 := zx.symm
      have zq : ((t+h-d)*b.2-h*a.2)/t = z.2 := zy.symm
      have recur := ih (i+1) (budget-(s+1)) (by omega) (by omega) (by omega)
      change ((children k a b budget).any (fun r => go k b r.1 r.2)) = true
      apply List.any_eq_true.mpr
      refine ⟨(z,budget-(s+1)),?_,recur⟩
      apply List.mem_flatMap.mpr
      refine ⟨s,List.mem_range.mpr (by omega),?_⟩
      simp only [sdef]
      apply List.mem_filterMap.mpr
      refine ⟨l,List.mem_range.mpr (by change l < min D.toNat (t+h).toNat; have hmax : d ≤ D := largest i; omega),?_⟩
      let candidate (dd : ℤ) : ℤ × ℤ :=
        (((t+h-dd)*b.1-h*a.1)/t,((t+h-dd)*b.2-h*a.2)/t)
      let test (dd : ℤ) (x : ℤ × ℤ) := decide (x.1<0 ∧ 0<x.2 ∧ x.2<D*(1-x.1) ∧
        D*(1-x.1)≤A ∧ cross b x=h ∧ cross (b-a) (x-b)=dd)
      change (if (t+h)%((l:ℤ)+1) ≠ 0 then none else
        if test ((l:ℤ)+1) (candidate ((l:ℤ)+1)) && ok a b (candidate ((l:ℤ)+1)) then
          some (candidate ((l:ℤ)+1),budget-(s+1)) else none) = some (z,budget-(s+1))
      have cand : candidate d=z := Prod.ext zp zq
      have valid : test d z = true := decide_eq_true
        ⟨by change (p (i+2)).1 < 0; omega,bounds.2.1,bounds.2.2.1,
         bounds.2.2.2.trans bound,rfl,rfl⟩
      rw [ldef,if_neg (not_not_intro div),cand,valid,ok_at i]
      rfl
  have sub : range (2+(n-3)) ⊆ range n := range_mono (by omega)
  have part := (sum_le_sum_of_subset_of_nonneg (f:=f) sub (fun _ _ _ => Nat.zero_le _)).trans whole
  rw [sum_range_add] at part
  have f0 : f 0=0 := by change (cross (p 0) (p 1)).toNat=0; rw [o,e]; decide
  have f1 : f 1=D.toNat := by change (cross (p 1) (p 2)).toNat=D.toNat; rw [e,c]; simp [cross]
  simp only [show range 2=({0,1}:Finset ℕ) by decide,sum_insert (by decide : (0:ℕ)∉({1}:Finset ℕ)),
    sum_singleton,f0,f1,zero_add] at part
  rw [← e,← c]
  apply run _ 1 _ (by decide) (by omega)
  change ∑ j ∈ range (n-3), f (2+j) ≤ A-D.toNat
  omega

theorem certified_lower (n A : ℕ) (hn : 4≤n)
    (test : ∀ D : ℤ, 0<D → 2*D≤A →
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false) :
    ∀ q, IsConvexGon n q → (A:ℤ)<area2 n q := by
  intro q hq
  obtain ⟨p,D,hp,minimal,o,e,c,pos,largest⟩ := anchored_min (by omega : 3≤n)
  by_contra! bad
  have bound := (minimal q hq).trans bad
  obtain ⟨hx,_,_,last⟩ := window hp o e c (j:=3) (by decide) (by omega)
  have cut : 2*D ≤ A := by
    have := mul_le_mul_of_nonneg_left (show 2≤1-(p 3).1 by omega) pos.le
    linarith
  have pass := reaches hp minimal o e c pos largest bound
  exact Bool.noConfusion (pass.symm.trans (test D pos cut))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_1 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 1
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,1) 19 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_2 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 2
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 5 (0,2) (-1,3) 16 = false := by decide +kernel
  have state1 : go 5 (0,2) (-1,2) 16 = false := by decide +kernel
  have state2 : go 5 (0,2) (-2,5) 14 = false := by decide +kernel
  have state3 : go 5 (0,2) (-3,7) 12 = false := by decide +kernel
  have state4 : go 5 (0,2) (-3,6) 12 = false := by decide +kernel
  have state5 : go 5 (0,2) (-4,9) 10 = false := by decide +kernel
  have state6 : go 5 (0,2) (-5,11) 8 = false := by decide +kernel
  have state7 : go 5 (0,2) (-5,10) 8 = false := by decide +kernel
  have state8 : go 5 (0,2) (-6,13) 6 = false := by decide +kernel
  have state9 : go 6 (1,0) (0,2) 18 = false := by
    change ((children 5 (1,0) (0,2) 18).any (fun r => go 5 (0,2) r.1 r.2)) = false
    rw [show children 5 (1,0) (0,2) 18 = [((-1,3),16), ((-1,2),16), ((-2,5),14), ((-3,7),12), ((-3,6),12), ((-4,9),10), ((-5,11),8), ((-5,10),8), ((-6,13),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, state2, state3, state4, state5, state6, state7, state8, Bool.or_self]
  exact state9

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_3 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 3
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 5 (0,3) (-1,5) 14 = false := by decide +kernel
  have state1 : go 5 (0,3) (-1,4) 14 = false := by decide +kernel
  have state2 : go 5 (0,3) (-2,8) 11 = false := by decide +kernel
  have state3 : go 5 (0,3) (-2,6) 11 = false := by decide +kernel
  have state4 : go 5 (0,3) (-3,11) 8 = false := by decide +kernel
  have state5 : go 5 (0,3) (-3,10) 8 = false := by decide +kernel
  have state6 : go 5 (0,3) (-4,14) 5 = false := by decide +kernel
  have state7 : go 6 (1,0) (0,3) 17 = false := by
    change ((children 5 (1,0) (0,3) 17).any (fun r => go 5 (0,3) r.1 r.2)) = false
    rw [show children 5 (1,0) (0,3) 17 = [((-1,5),14), ((-1,4),14), ((-2,8),11), ((-2,6),11), ((-3,11),8), ((-3,10),8), ((-4,14),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, state2, state3, state4, state5, state6, Bool.or_self]
  exact state7

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_4 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 4
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 5 (0,4) (-1,7) 12 = false := by decide +kernel
  have state1 : go 5 (0,4) (-1,6) 12 = false := by decide +kernel
  have state2 : go 5 (0,4) (-2,11) 8 = false := by decide +kernel
  have state3 : go 5 (0,4) (-2,9) 8 = false := by decide +kernel
  have state4 : go 6 (1,0) (0,4) 16 = false := by
    change ((children 5 (1,0) (0,4) 16).any (fun r => go 5 (0,4) r.1 r.2)) = false
    rw [show children 5 (1,0) (0,4) 16 = [((-1,7),12), ((-1,6),12), ((-2,11),8), ((-2,9),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, state2, state3, Bool.or_self]
  exact state4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_5 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 5
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,5) 15 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_6 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 6
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,6) 14 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_7 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 7
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,7) 13 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_8 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 8
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,8) 12 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_9 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 9
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,9) 11 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_9_10 :
    let n : ℕ := 9
    let A : ℕ := 20
    let D : ℤ := 10
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (1,0) (0,10) 10 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_1 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 1
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,1) (-1,1) 40 = false := by decide +kernel
  have state1 : go 6 (-2,2) (-3,2) 37 = false := by decide +kernel
  have state2 : go 5 (-5,3) (-6,3) 32 = false := by decide +kernel
  have state3 : go 5 (-5,3) (-9,4) 28 = false := by decide +kernel
  have state4 : go 5 (-5,3) (-12,5) 24 = false := by decide +kernel
  have state5 : go 5 (-5,3) (-15,6) 20 = false := by decide +kernel
  have state6 : go 5 (-5,3) (-18,7) 16 = false := by decide +kernel
  have state7 : go 5 (-5,3) (-21,8) 12 = false := by decide +kernel
  have state8 : go 5 (-5,3) (-24,9) 8 = false := by decide +kernel
  have state9 : go 6 (-2,2) (-5,3) 35 = false := by
    change ((children 5 (-2,2) (-5,3) 35).any (fun r => go 5 (-5,3) r.1 r.2)) = false
    rw [show children 5 (-2,2) (-5,3) 35 = [((-6,3),32), ((-9,4),28), ((-12,5),24), ((-15,6),20), ((-18,7),16), ((-21,8),12), ((-24,9),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state2, state3, state4, state5, state6, state7, state8, Bool.or_self]
  have state10 : go 6 (-2,2) (-7,4) 33 = false := by decide +kernel
  have state11 : go 6 (-2,2) (-9,5) 31 = false := by decide +kernel
  have state12 : go 6 (-2,2) (-11,6) 29 = false := by decide +kernel
  have state13 : go 6 (-2,2) (-13,7) 27 = false := by decide +kernel
  have state14 : go 6 (-2,2) (-15,8) 25 = false := by decide +kernel
  have state15 : go 6 (-2,2) (-17,9) 23 = false := by decide +kernel
  have state16 : go 6 (-2,2) (-19,10) 21 = false := by decide +kernel
  have state17 : go 6 (-2,2) (-21,11) 19 = false := by decide +kernel
  have state18 : go 6 (-2,2) (-23,12) 17 = false := by decide +kernel
  have state19 : go 6 (-2,2) (-25,13) 15 = false := by decide +kernel
  have state20 : go 6 (-2,2) (-27,14) 13 = false := by decide +kernel
  have state21 : go 6 (-2,2) (-29,15) 11 = false := by decide +kernel
  have state22 : go 6 (-2,2) (-31,16) 9 = false := by decide +kernel
  have state23 : go 6 (-2,2) (-33,17) 7 = false := by decide +kernel
  have state24 : go 7 (0,1) (-2,2) 39 = false := by
    change ((children 6 (0,1) (-2,2) 39).any (fun r => go 6 (-2,2) r.1 r.2)) = false
    rw [show children 6 (0,1) (-2,2) 39 = [((-3,2),37), ((-5,3),35), ((-7,4),33), ((-9,5),31), ((-11,6),29), ((-13,7),27), ((-15,8),25), ((-17,9),23), ((-19,10),21), ((-21,11),19), ((-23,12),17), ((-25,13),15), ((-27,14),13), ((-29,15),11), ((-31,16),9), ((-33,17),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state9, state10, state11, state12, state13, state14, state15, state16, state17, state18, state19, state20, state21, state22, state23, Bool.or_self]
  have state25 : go 5 (-5,4) (-4,3) 34 = false := by decide +kernel
  have state26 : go 5 (-5,4) (-6,4) 31 = false := by decide +kernel
  have state27 : go 5 (-5,4) (-8,5) 28 = false := by decide +kernel
  have state28 : go 5 (-5,4) (-10,6) 25 = false := by decide +kernel
  have state29 : go 5 (-5,4) (-12,7) 22 = false := by decide +kernel
  have state30 : go 5 (-5,4) (-14,8) 19 = false := by decide +kernel
  have state31 : go 5 (-5,4) (-16,9) 16 = false := by decide +kernel
  have state32 : go 5 (-5,4) (-18,10) 13 = false := by decide +kernel
  have state33 : go 5 (-5,4) (-20,11) 10 = false := by decide +kernel
  have state34 : go 5 (-5,4) (-22,12) 7 = false := by decide +kernel
  have state35 : go 6 (-3,3) (-5,4) 35 = false := by
    change ((children 5 (-3,3) (-5,4) 35).any (fun r => go 5 (-5,4) r.1 r.2)) = false
    rw [show children 5 (-3,3) (-5,4) 35 = [((-4,3),34), ((-6,4),31), ((-8,5),28), ((-10,6),25), ((-12,7),22), ((-14,8),19), ((-16,9),16), ((-18,10),13), ((-20,11),10), ((-22,12),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state25, state26, state27, state28, state29, state30, state31, state32, state33, state34, Bool.or_self]
  have state36 : go 6 (-3,3) (-8,6) 32 = false := by decide +kernel
  have state37 : go 6 (-3,3) (-11,8) 29 = false := by decide +kernel
  have state38 : go 6 (-3,3) (-14,10) 26 = false := by decide +kernel
  have state39 : go 6 (-3,3) (-17,12) 23 = false := by decide +kernel
  have state40 : go 6 (-3,3) (-20,14) 20 = false := by decide +kernel
  have state41 : go 6 (-3,3) (-23,16) 17 = false := by decide +kernel
  have state42 : go 6 (-3,3) (-26,18) 14 = false := by decide +kernel
  have state43 : go 6 (-3,3) (-29,20) 11 = false := by decide +kernel
  have state44 : go 6 (-3,3) (-32,22) 8 = false := by decide +kernel
  have state45 : go 7 (0,1) (-3,3) 38 = false := by
    change ((children 6 (0,1) (-3,3) 38).any (fun r => go 6 (-3,3) r.1 r.2)) = false
    rw [show children 6 (0,1) (-3,3) 38 = [((-5,4),35), ((-8,6),32), ((-11,8),29), ((-14,10),26), ((-17,12),23), ((-20,14),20), ((-23,16),17), ((-26,18),14), ((-29,20),11), ((-32,22),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state35, state36, state37, state38, state39, state40, state41, state42, state43, state44, Bool.or_self]
  have state46 : go 5 (-7,6) (-6,5) 32 = false := by decide +kernel
  have state47 : go 5 (-7,6) (-9,7) 28 = false := by decide +kernel
  have state48 : go 5 (-7,6) (-12,9) 24 = false := by decide +kernel
  have state49 : go 5 (-7,6) (-15,11) 20 = false := by decide +kernel
  have state50 : go 5 (-7,6) (-18,13) 16 = false := by decide +kernel
  have state51 : go 5 (-7,6) (-21,15) 12 = false := by decide +kernel
  have state52 : go 5 (-7,6) (-24,17) 8 = false := by decide +kernel
  have state53 : go 6 (-4,4) (-7,6) 33 = false := by
    change ((children 5 (-4,4) (-7,6) 33).any (fun r => go 5 (-7,6) r.1 r.2)) = false
    rw [show children 5 (-4,4) (-7,6) 33 = [((-6,5),32), ((-9,7),28), ((-12,9),24), ((-15,11),20), ((-18,13),16), ((-21,15),12), ((-24,17),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state46, state47, state48, state49, state50, state51, state52, Bool.or_self]
  have state54 : go 6 (-4,4) (-11,9) 29 = false := by decide +kernel
  have state55 : go 6 (-4,4) (-15,12) 25 = false := by decide +kernel
  have state56 : go 6 (-4,4) (-19,15) 21 = false := by decide +kernel
  have state57 : go 6 (-4,4) (-23,18) 17 = false := by decide +kernel
  have state58 : go 6 (-4,4) (-27,21) 13 = false := by decide +kernel
  have state59 : go 6 (-4,4) (-31,24) 9 = false := by decide +kernel
  have state60 : go 7 (0,1) (-4,4) 37 = false := by
    change ((children 6 (0,1) (-4,4) 37).any (fun r => go 6 (-4,4) r.1 r.2)) = false
    rw [show children 6 (0,1) (-4,4) 37 = [((-7,6),33), ((-11,9),29), ((-15,12),25), ((-19,15),21), ((-23,18),17), ((-27,21),13), ((-31,24),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state53, state54, state55, state56, state57, state58, state59, Bool.or_self]
  have state61 : go 6 (-5,5) (-9,8) 31 = false := by decide +kernel
  have state62 : go 6 (-5,5) (-14,12) 26 = false := by decide +kernel
  have state63 : go 6 (-5,5) (-19,16) 21 = false := by decide +kernel
  have state64 : go 6 (-5,5) (-24,20) 16 = false := by decide +kernel
  have state65 : go 6 (-5,5) (-29,24) 11 = false := by decide +kernel
  have state66 : go 6 (-5,5) (-34,28) 6 = false := by decide +kernel
  have state67 : go 7 (0,1) (-5,5) 36 = false := by
    change ((children 6 (0,1) (-5,5) 36).any (fun r => go 6 (-5,5) r.1 r.2)) = false
    rw [show children 6 (0,1) (-5,5) 36 = [((-9,8),31), ((-14,12),26), ((-19,16),21), ((-24,20),16), ((-29,24),11), ((-34,28),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state61, state62, state63, state64, state65, state66, Bool.or_self]
  have state68 : go 7 (0,1) (-6,6) 35 = false := by decide +kernel
  have state69 : go 7 (0,1) (-7,7) 34 = false := by decide +kernel
  have state70 : go 7 (0,1) (-8,8) 33 = false := by decide +kernel
  have state71 : go 7 (0,1) (-9,9) 32 = false := by decide +kernel
  have state72 : go 7 (0,1) (-10,10) 31 = false := by decide +kernel
  have state73 : go 7 (0,1) (-11,11) 30 = false := by decide +kernel
  have state74 : go 7 (0,1) (-12,12) 29 = false := by decide +kernel
  have state75 : go 7 (0,1) (-13,13) 28 = false := by decide +kernel
  have state76 : go 7 (0,1) (-14,14) 27 = false := by decide +kernel
  have state77 : go 7 (0,1) (-15,15) 26 = false := by decide +kernel
  have state78 : go 7 (0,1) (-16,16) 25 = false := by decide +kernel
  have state79 : go 7 (0,1) (-17,17) 24 = false := by decide +kernel
  have state80 : go 7 (0,1) (-18,18) 23 = false := by decide +kernel
  have state81 : go 7 (0,1) (-19,19) 22 = false := by decide +kernel
  have state82 : go 7 (0,1) (-20,20) 21 = false := by decide +kernel
  have state83 : go 7 (0,1) (-21,21) 20 = false := by decide +kernel
  have state84 : go 7 (0,1) (-22,22) 19 = false := by decide +kernel
  have state85 : go 7 (0,1) (-23,23) 18 = false := by decide +kernel
  have state86 : go 7 (0,1) (-24,24) 17 = false := by decide +kernel
  have state87 : go 7 (0,1) (-25,25) 16 = false := by decide +kernel
  have state88 : go 7 (0,1) (-26,26) 15 = false := by decide +kernel
  have state89 : go 7 (0,1) (-27,27) 14 = false := by decide +kernel
  have state90 : go 7 (0,1) (-28,28) 13 = false := by decide +kernel
  have state91 : go 7 (0,1) (-29,29) 12 = false := by decide +kernel
  have state92 : go 7 (0,1) (-30,30) 11 = false := by decide +kernel
  have state93 : go 7 (0,1) (-31,31) 10 = false := by decide +kernel
  have state94 : go 7 (0,1) (-32,32) 9 = false := by decide +kernel
  have state95 : go 7 (0,1) (-33,33) 8 = false := by decide +kernel
  have state96 : go 7 (0,1) (-34,34) 7 = false := by decide +kernel
  have state97 : go 8 (1,0) (0,1) 41 = false := by
    change ((children 7 (1,0) (0,1) 41).any (fun r => go 7 (0,1) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,1) 41 = [((-1,1),40), ((-2,2),39), ((-3,3),38), ((-4,4),37), ((-5,5),36), ((-6,6),35), ((-7,7),34), ((-8,8),33), ((-9,9),32), ((-10,10),31), ((-11,11),30), ((-12,12),29), ((-13,13),28), ((-14,14),27), ((-15,15),26), ((-16,16),25), ((-17,17),24), ((-18,18),23), ((-19,19),22), ((-20,20),21), ((-21,21),20), ((-22,22),19), ((-23,23),18), ((-24,24),17), ((-25,25),16), ((-26,26),15), ((-27,27),14), ((-28,28),13), ((-29,29),12), ((-30,30),11), ((-31,31),10), ((-32,32),9), ((-33,33),8), ((-34,34),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state24, state45, state60, state67, state68, state69, state70, state71, state72, state73, state74, state75, state76, state77, state78, state79, state80, state81, state82, state83, state84, state85, state86, state87, state88, state89, state90, state91, state92, state93, state94, state95, state96, Bool.or_self]
  exact state97

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_2 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 2
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,3) (-1,2) 37 = false := by decide +kernel
  have state1 : go 5 (-2,3) (-1,1) 34 = false := by decide +kernel
  have state2 : go 5 (-2,3) (-2,2) 33 = false := by decide +kernel
  have state3 : go 5 (-2,3) (-3,2) 30 = false := by decide +kernel
  have state4 : go 5 (-2,3) (-3,1) 28 = false := by decide +kernel
  have state5 : go 5 (-2,3) (-4,2) 27 = false := by decide +kernel
  have state6 : go 5 (-2,3) (-5,2) 24 = false := by decide +kernel
  have state7 : go 5 (-2,3) (-5,1) 22 = false := by decide +kernel
  have state8 : go 5 (-2,3) (-6,2) 21 = false := by decide +kernel
  have state9 : go 5 (-2,3) (-7,2) 18 = false := by decide +kernel
  have state10 : go 5 (-2,3) (-7,1) 16 = false := by decide +kernel
  have state11 : go 5 (-2,3) (-8,2) 15 = false := by decide +kernel
  have state12 : go 5 (-2,3) (-9,2) 12 = false := by decide +kernel
  have state13 : go 5 (-2,3) (-9,1) 10 = false := by decide +kernel
  have state14 : go 5 (-2,3) (-10,2) 9 = false := by decide +kernel
  have state15 : go 5 (-2,3) (-11,2) 6 = false := by decide +kernel
  have state16 : go 6 (-1,3) (-2,3) 35 = false := by
    change ((children 5 (-1,3) (-2,3) 35).any (fun r => go 5 (-2,3) r.1 r.2)) = false
    rw [show children 5 (-1,3) (-2,3) 35 = [((-1,1),34), ((-2,2),33), ((-3,2),30), ((-3,1),28), ((-4,2),27), ((-5,2),24), ((-5,1),22), ((-6,2),21), ((-7,2),18), ((-7,1),16), ((-8,2),15), ((-9,2),12), ((-9,1),10), ((-10,2),9), ((-11,2),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state3, state4, state5, state6, state7, state8, state9, state10, state11, state12, state13, state14, state15, Bool.or_self]
  have state17 : go 6 (-1,3) (-2,2) 34 = false := by decide +kernel
  have state18 : go 5 (-3,4) (-3,3) 30 = false := by decide +kernel
  have state19 : go 4 (-4,4) (-4,3) 25 = false := by decide +kernel
  have state20 : go 4 (-4,4) (-3,2) 25 = false := by decide +kernel
  have state21 : go 4 (-4,4) (-5,3) 21 = false := by decide +kernel
  have state22 : go 4 (-4,4) (-6,3) 17 = false := by decide +kernel
  have state23 : go 4 (-4,4) (-5,2) 17 = false := by decide +kernel
  have state24 : go 4 (-4,4) (-7,3) 13 = false := by decide +kernel
  have state25 : go 4 (-4,4) (-8,3) 9 = false := by decide +kernel
  have state26 : go 4 (-4,4) (-7,2) 9 = false := by decide +kernel
  have state27 : go 4 (-4,4) (-9,3) 5 = false := by decide +kernel
  have state28 : go 5 (-3,4) (-4,4) 29 = false := by
    change ((children 4 (-3,4) (-4,4) 29).any (fun r => go 4 (-4,4) r.1 r.2)) = false
    rw [show children 4 (-3,4) (-4,4) 29 = [((-4,3),25), ((-3,2),25), ((-5,3),21), ((-6,3),17), ((-5,2),17), ((-7,3),13), ((-8,3),9), ((-7,2),9), ((-9,3),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state19, state20, state21, state22, state23, state24, state25, state26, state27, Bool.or_self]
  have state29 : go 5 (-3,4) (-6,5) 24 = false := by decide +kernel
  have state30 : go 5 (-3,4) (-7,5) 20 = false := by decide +kernel
  have state31 : go 5 (-3,4) (-8,6) 19 = false := by decide +kernel
  have state32 : go 5 (-3,4) (-10,7) 14 = false := by decide +kernel
  have state33 : go 5 (-3,4) (-11,7) 10 = false := by decide +kernel
  have state34 : go 5 (-3,4) (-12,8) 9 = false := by decide +kernel
  have state35 : go 6 (-1,3) (-3,4) 33 = false := by
    change ((children 5 (-1,3) (-3,4) 33).any (fun r => go 5 (-3,4) r.1 r.2)) = false
    rw [show children 5 (-1,3) (-3,4) 33 = [((-3,3),30), ((-4,4),29), ((-6,5),24), ((-7,5),20), ((-8,6),19), ((-10,7),14), ((-11,7),10), ((-12,8),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state18, state28, state29, state30, state31, state32, state33, state34, Bool.or_self]
  have state36 : go 4 (-5,5) (-5,4) 21 = false := by decide +kernel
  have state37 : go 4 (-5,5) (-4,3) 21 = false := by decide +kernel
  have state38 : go 4 (-5,5) (-6,4) 16 = false := by decide +kernel
  have state39 : go 4 (-5,5) (-7,4) 11 = false := by decide +kernel
  have state40 : go 4 (-5,5) (-6,3) 11 = false := by decide +kernel
  have state41 : go 4 (-5,5) (-8,4) 6 = false := by decide +kernel
  have state42 : go 5 (-4,5) (-5,5) 26 = false := by
    change ((children 4 (-4,5) (-5,5) 26).any (fun r => go 4 (-5,5) r.1 r.2)) = false
    rw [show children 4 (-4,5) (-5,5) 26 = [((-5,4),21), ((-4,3),21), ((-6,4),16), ((-7,4),11), ((-6,3),11), ((-8,4),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state36, state37, state38, state39, state40, state41, Bool.or_self]
  have state43 : go 4 (-6,6) (-7,6) 19 = false := by decide +kernel
  have state44 : go 4 (-6,6) (-6,5) 19 = false := by decide +kernel
  have state45 : go 4 (-6,6) (-9,7) 13 = false := by decide +kernel
  have state46 : go 4 (-6,6) (-11,8) 7 = false := by decide +kernel
  have state47 : go 4 (-6,6) (-10,7) 7 = false := by decide +kernel
  have state48 : go 5 (-4,5) (-6,6) 25 = false := by
    change ((children 4 (-4,5) (-6,6) 25).any (fun r => go 4 (-6,6) r.1 r.2)) = false
    rw [show children 4 (-4,5) (-6,6) 25 = [((-7,6),19), ((-6,5),19), ((-9,7),13), ((-11,8),7), ((-10,7),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state43, state44, state45, state46, state47, Bool.or_self]
  have state49 : go 5 (-4,5) (-9,8) 18 = false := by decide +kernel
  have state50 : go 5 (-4,5) (-11,9) 12 = false := by decide +kernel
  have state51 : go 5 (-4,5) (-12,10) 11 = false := by decide +kernel
  have state52 : go 6 (-1,3) (-4,5) 31 = false := by
    change ((children 5 (-1,3) (-4,5) 31).any (fun r => go 5 (-4,5) r.1 r.2)) = false
    rw [show children 5 (-1,3) (-4,5) 31 = [((-5,5),26), ((-6,6),25), ((-9,8),18), ((-11,9),12), ((-12,10),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state42, state48, state49, state50, state51, Bool.or_self]
  have state53 : go 4 (-5,4) (-4,3) 25 = false := by decide +kernel
  have state54 : go 4 (-5,4) (-5,3) 21 = false := by decide +kernel
  have state55 : go 4 (-5,4) (-4,2) 20 = false := by decide +kernel
  have state56 : go 4 (-5,4) (-6,3) 17 = false := by decide +kernel
  have state57 : go 4 (-5,4) (-7,3) 13 = false := by decide +kernel
  have state58 : go 4 (-5,4) (-6,2) 12 = false := by decide +kernel
  have state59 : go 4 (-5,4) (-8,3) 9 = false := by decide +kernel
  have state60 : go 4 (-5,4) (-9,3) 5 = false := by decide +kernel
  have state61 : go 4 (-5,4) (-8,2) 4 = false := by decide +kernel
  have state62 : go 5 (-4,4) (-5,4) 26 = false := by
    change ((children 4 (-4,4) (-5,4) 26).any (fun r => go 4 (-5,4) r.1 r.2)) = false
    rw [show children 4 (-4,4) (-5,4) 26 = [((-4,3),25), ((-5,3),21), ((-4,2),20), ((-6,3),17), ((-7,3),13), ((-6,2),12), ((-8,3),9), ((-9,3),5), ((-8,2),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state53, state54, state55, state56, state57, state58, state59, state60, state61, Bool.or_self]
  have state63 : go 5 (-4,4) (-8,5) 18 = false := by decide +kernel
  have state64 : go 5 (-4,4) (-9,5) 14 = false := by decide +kernel
  have state65 : go 5 (-4,4) (-11,6) 10 = false := by decide +kernel
  have state66 : go 6 (-1,3) (-4,4) 30 = false := by
    change ((children 5 (-1,3) (-4,4) 30).any (fun r => go 5 (-4,4) r.1 r.2)) = false
    rw [show children 5 (-1,3) (-4,4) 30 = [((-5,4),26), ((-8,5),18), ((-9,5),14), ((-11,6),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state62, state63, state64, state65, Bool.or_self]
  have state67 : go 5 (-5,6) (-7,7) 22 = false := by decide +kernel
  have state68 : go 5 (-5,6) (-8,8) 21 = false := by decide +kernel
  have state69 : go 5 (-5,6) (-12,11) 12 = false := by decide +kernel
  have state70 : go 6 (-1,3) (-5,6) 29 = false := by
    change ((children 5 (-1,3) (-5,6) 29).any (fun r => go 5 (-5,6) r.1 r.2)) = false
    rw [show children 5 (-1,3) (-5,6) 29 = [((-7,7),22), ((-8,8),21), ((-12,11),12)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state67, state68, state69, Bool.or_self]
  have state71 : go 6 (-1,3) (-6,7) 27 = false := by decide +kernel
  have state72 : go 6 (-1,3) (-6,6) 26 = false := by decide +kernel
  have state73 : go 6 (-1,3) (-7,8) 25 = false := by decide +kernel
  have state74 : go 6 (-1,3) (-8,9) 23 = false := by decide +kernel
  have state75 : go 6 (-1,3) (-8,8) 22 = false := by decide +kernel
  have state76 : go 6 (-1,3) (-9,10) 21 = false := by decide +kernel
  have state77 : go 6 (-1,3) (-10,11) 19 = false := by decide +kernel
  have state78 : go 6 (-1,3) (-10,10) 18 = false := by decide +kernel
  have state79 : go 6 (-1,3) (-11,12) 17 = false := by decide +kernel
  have state80 : go 6 (-1,3) (-12,13) 15 = false := by decide +kernel
  have state81 : go 6 (-1,3) (-12,12) 14 = false := by decide +kernel
  have state82 : go 6 (-1,3) (-13,14) 13 = false := by decide +kernel
  have state83 : go 6 (-1,3) (-14,15) 11 = false := by decide +kernel
  have state84 : go 6 (-1,3) (-14,14) 10 = false := by decide +kernel
  have state85 : go 6 (-1,3) (-15,16) 9 = false := by decide +kernel
  have state86 : go 6 (-1,3) (-16,17) 7 = false := by decide +kernel
  have state87 : go 6 (-1,3) (-16,16) 6 = false := by decide +kernel
  have state88 : go 7 (0,2) (-1,3) 38 = false := by
    change ((children 6 (0,2) (-1,3) 38).any (fun r => go 6 (-1,3) r.1 r.2)) = false
    rw [show children 6 (0,2) (-1,3) 38 = [((-1,2),37), ((-2,3),35), ((-2,2),34), ((-3,4),33), ((-4,5),31), ((-4,4),30), ((-5,6),29), ((-6,7),27), ((-6,6),26), ((-7,8),25), ((-8,9),23), ((-8,8),22), ((-9,10),21), ((-10,11),19), ((-10,10),18), ((-11,12),17), ((-12,13),15), ((-12,12),14), ((-13,14),13), ((-14,15),11), ((-14,14),10), ((-15,16),9), ((-16,17),7), ((-16,16),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state16, state17, state35, state52, state66, state70, state71, state72, state73, state74, state75, state76, state77, state78, state79, state80, state81, state82, state83, state84, state85, state86, state87, Bool.or_self]
  have state89 : go 6 (-1,2) (-1,1) 37 = false := by decide +kernel
  have state90 : go 6 (-1,2) (-2,1) 35 = false := by decide +kernel
  have state91 : go 6 (-1,2) (-3,1) 33 = false := by decide +kernel
  have state92 : go 6 (-1,2) (-4,1) 31 = false := by decide +kernel
  have state93 : go 6 (-1,2) (-5,1) 29 = false := by decide +kernel
  have state94 : go 6 (-1,2) (-6,1) 27 = false := by decide +kernel
  have state95 : go 6 (-1,2) (-7,1) 25 = false := by decide +kernel
  have state96 : go 6 (-1,2) (-8,1) 23 = false := by decide +kernel
  have state97 : go 6 (-1,2) (-9,1) 21 = false := by decide +kernel
  have state98 : go 6 (-1,2) (-10,1) 19 = false := by decide +kernel
  have state99 : go 6 (-1,2) (-11,1) 17 = false := by decide +kernel
  have state100 : go 6 (-1,2) (-12,1) 15 = false := by decide +kernel
  have state101 : go 6 (-1,2) (-13,1) 13 = false := by decide +kernel
  have state102 : go 6 (-1,2) (-14,1) 11 = false := by decide +kernel
  have state103 : go 6 (-1,2) (-15,1) 9 = false := by decide +kernel
  have state104 : go 6 (-1,2) (-16,1) 7 = false := by decide +kernel
  have state105 : go 7 (0,2) (-1,2) 38 = false := by
    change ((children 6 (0,2) (-1,2) 38).any (fun r => go 6 (-1,2) r.1 r.2)) = false
    rw [show children 6 (0,2) (-1,2) 38 = [((-1,1),37), ((-2,1),35), ((-3,1),33), ((-4,1),31), ((-5,1),29), ((-6,1),27), ((-7,1),25), ((-8,1),23), ((-9,1),21), ((-10,1),19), ((-11,1),17), ((-12,1),15), ((-13,1),13), ((-14,1),11), ((-15,1),9), ((-16,1),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state89, state90, state91, state92, state93, state94, state95, state96, state97, state98, state99, state100, state101, state102, state103, state104, Bool.or_self]
  have state106 : go 6 (-2,5) (-2,4) 34 = false := by decide +kernel
  have state107 : go 5 (-3,6) (-3,5) 30 = false := by decide +kernel
  have state108 : go 5 (-3,6) (-2,3) 30 = false := by decide +kernel
  have state109 : go 4 (-4,6) (-3,4) 25 = false := by decide +kernel
  have state110 : go 4 (-4,6) (-4,5) 23 = false := by decide +kernel
  have state111 : go 4 (-4,6) (-5,5) 17 = false := by decide +kernel
  have state112 : go 4 (-4,6) (-5,4) 13 = false := by decide +kernel
  have state113 : go 4 (-4,6) (-6,5) 11 = false := by decide +kernel
  have state114 : go 4 (-4,6) (-7,5) 5 = false := by decide +kernel
  have state115 : go 5 (-3,6) (-4,6) 27 = false := by
    change ((children 4 (-3,6) (-4,6) 27).any (fun r => go 4 (-4,6) r.1 r.2)) = false
    rw [show children 4 (-3,6) (-4,6) 27 = [((-3,4),25), ((-4,5),23), ((-5,5),17), ((-5,4),13), ((-6,5),11), ((-7,5),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state109, state110, state111, state112, state113, state114, Bool.or_self]
  have state116 : go 5 (-3,6) (-5,7) 24 = false := by decide +kernel
  have state117 : go 5 (-3,6) (-4,5) 24 = false := by decide +kernel
  have state118 : go 5 (-3,6) (-6,8) 21 = false := by decide +kernel
  have state119 : go 5 (-3,6) (-7,9) 18 = false := by decide +kernel
  have state120 : go 5 (-3,6) (-6,7) 18 = false := by decide +kernel
  have state121 : go 5 (-3,6) (-8,10) 15 = false := by decide +kernel
  have state122 : go 5 (-3,6) (-9,11) 12 = false := by decide +kernel
  have state123 : go 5 (-3,6) (-8,9) 12 = false := by decide +kernel
  have state124 : go 5 (-3,6) (-10,12) 9 = false := by decide +kernel
  have state125 : go 5 (-3,6) (-11,13) 6 = false := by decide +kernel
  have state126 : go 5 (-3,6) (-10,11) 6 = false := by decide +kernel
  have state127 : go 6 (-2,5) (-3,6) 33 = false := by
    change ((children 5 (-2,5) (-3,6) 33).any (fun r => go 5 (-3,6) r.1 r.2)) = false
    rw [show children 5 (-2,5) (-3,6) 33 = [((-3,5),30), ((-2,3),30), ((-4,6),27), ((-5,7),24), ((-4,5),24), ((-6,8),21), ((-7,9),18), ((-6,7),18), ((-8,10),15), ((-9,11),12), ((-8,9),12), ((-10,12),9), ((-11,13),6), ((-10,11),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state107, state108, state115, state116, state117, state118, state119, state120, state121, state122, state123, state124, state125, state126, Bool.or_self]
  have state128 : go 5 (-5,9) (-4,7) 28 = false := by decide +kernel
  have state129 : go 4 (-6,10) (-5,8) 23 = false := by decide +kernel
  have state130 : go 4 (-6,10) (-6,9) 19 = false := by decide +kernel
  have state131 : go 4 (-6,10) (-5,7) 17 = false := by decide +kernel
  have state132 : go 4 (-6,10) (-7,10) 15 = false := by decide +kernel
  have state133 : go 4 (-6,10) (-8,11) 11 = false := by decide +kernel
  have state134 : go 4 (-6,10) (-7,9) 9 = false := by decide +kernel
  have state135 : go 4 (-6,10) (-9,12) 7 = false := by decide +kernel
  have state136 : go 5 (-5,9) (-6,10) 25 = false := by
    change ((children 4 (-5,9) (-6,10) 25).any (fun r => go 4 (-6,10) r.1 r.2)) = false
    rw [show children 4 (-5,9) (-6,10) 25 = [((-5,8),23), ((-6,9),19), ((-5,7),17), ((-7,10),15), ((-8,11),11), ((-7,9),9), ((-9,12),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state129, state130, state131, state132, state133, state134, state135, Bool.or_self]
  have state137 : go 5 (-5,9) (-9,14) 18 = false := by decide +kernel
  have state138 : go 5 (-5,9) (-10,15) 14 = false := by decide +kernel
  have state139 : go 5 (-5,9) (-12,18) 11 = false := by decide +kernel
  have state140 : go 6 (-2,5) (-5,9) 29 = false := by
    change ((children 5 (-2,5) (-5,9) 29).any (fun r => go 5 (-5,9) r.1 r.2)) = false
    rw [show children 5 (-2,5) (-5,9) 29 = [((-4,7),28), ((-6,10),25), ((-9,14),18), ((-10,15),14), ((-12,18),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state128, state136, state137, state138, state139, Bool.or_self]
  have state141 : go 4 (-7,11) (-4,6) 20 = false := by decide +kernel
  have state142 : go 4 (-7,11) (-6,9) 19 = false := by decide +kernel
  have state143 : go 4 (-7,11) (-7,10) 15 = false := by decide +kernel
  have state144 : go 4 (-7,11) (-6,8) 12 = false := by decide +kernel
  have state145 : go 4 (-7,11) (-8,11) 11 = false := by decide +kernel
  have state146 : go 4 (-7,11) (-9,12) 7 = false := by decide +kernel
  have state147 : go 4 (-7,11) (-8,10) 4 = false := by decide +kernel
  have state148 : go 5 (-6,10) (-7,11) 22 = false := by
    change ((children 4 (-6,10) (-7,11) 22).any (fun r => go 4 (-7,11) r.1 r.2)) = false
    rw [show children 4 (-6,10) (-7,11) 22 = [((-4,6),20), ((-6,9),19), ((-7,10),15), ((-6,8),12), ((-8,11),11), ((-9,12),7), ((-8,10),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state141, state142, state143, state144, state145, state146, state147, Bool.or_self]
  have state149 : go 5 (-6,10) (-11,16) 12 = false := by decide +kernel
  have state150 : go 5 (-6,10) (-12,17) 8 = false := by decide +kernel
  have state151 : go 6 (-2,5) (-6,10) 26 = false := by
    change ((children 5 (-2,5) (-6,10) 26).any (fun r => go 5 (-6,10) r.1 r.2)) = false
    rw [show children 5 (-2,5) (-6,10) 26 = [((-7,11),22), ((-11,16),12), ((-12,17),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state148, state149, state150, Bool.or_self]
  have state152 : go 5 (-7,12) (-8,13) 20 = false := by decide +kernel
  have state153 : go 5 (-7,12) (-10,16) 17 = false := by decide +kernel
  have state154 : go 5 (-7,12) (-15,23) 6 = false := by decide +kernel
  have state155 : go 6 (-2,5) (-7,12) 25 = false := by
    change ((children 5 (-2,5) (-7,12) 25).any (fun r => go 5 (-7,12) r.1 r.2)) = false
    rw [show children 5 (-2,5) (-7,12) 25 = [((-8,13),20), ((-10,16),17), ((-15,23),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state152, state153, state154, Bool.or_self]
  have state156 : go 6 (-2,5) (-9,15) 21 = false := by decide +kernel
  have state157 : go 6 (-2,5) (-10,16) 18 = false := by decide +kernel
  have state158 : go 6 (-2,5) (-11,18) 17 = false := by decide +kernel
  have state159 : go 6 (-2,5) (-13,21) 13 = false := by decide +kernel
  have state160 : go 6 (-2,5) (-14,22) 10 = false := by decide +kernel
  have state161 : go 6 (-2,5) (-15,24) 9 = false := by decide +kernel
  have state162 : go 7 (0,2) (-2,5) 36 = false := by
    change ((children 6 (0,2) (-2,5) 36).any (fun r => go 6 (-2,5) r.1 r.2)) = false
    rw [show children 6 (0,2) (-2,5) 36 = [((-2,4),34), ((-3,6),33), ((-5,9),29), ((-6,10),26), ((-7,12),25), ((-9,15),21), ((-10,16),18), ((-11,18),17), ((-13,21),13), ((-14,22),10), ((-15,24),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state106, state127, state140, state151, state155, state156, state157, state158, state159, state160, state161, Bool.or_self]
  have state163 : go 5 (-4,8) (-4,7) 26 = false := by decide +kernel
  have state164 : go 5 (-4,8) (-3,5) 26 = false := by decide +kernel
  have state165 : go 5 (-4,8) (-5,8) 22 = false := by decide +kernel
  have state166 : go 5 (-4,8) (-6,9) 18 = false := by decide +kernel
  have state167 : go 5 (-4,8) (-5,7) 18 = false := by decide +kernel
  have state168 : go 5 (-4,8) (-7,10) 14 = false := by decide +kernel
  have state169 : go 5 (-4,8) (-8,11) 10 = false := by decide +kernel
  have state170 : go 5 (-4,8) (-7,9) 10 = false := by decide +kernel
  have state171 : go 5 (-4,8) (-9,12) 6 = false := by decide +kernel
  have state172 : go 6 (-3,7) (-4,8) 30 = false := by
    change ((children 5 (-3,7) (-4,8) 30).any (fun r => go 5 (-4,8) r.1 r.2)) = false
    rw [show children 5 (-3,7) (-4,8) 30 = [((-4,7),26), ((-3,5),26), ((-5,8),22), ((-6,9),18), ((-5,7),18), ((-7,10),14), ((-8,11),10), ((-7,9),10), ((-9,12),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state163, state164, state165, state166, state167, state168, state169, state170, state171, Bool.or_self]
  have state173 : go 4 (-6,11) (-5,9) 23 = false := by decide +kernel
  have state174 : go 4 (-6,11) (-6,10) 18 = false := by decide +kernel
  have state175 : go 4 (-6,11) (-5,8) 17 = false := by decide +kernel
  have state176 : go 4 (-6,11) (-7,11) 13 = false := by decide +kernel
  have state177 : go 4 (-6,11) (-8,12) 8 = false := by decide +kernel
  have state178 : go 4 (-6,11) (-7,10) 7 = false := by decide +kernel
  have state179 : go 5 (-5,10) (-6,11) 24 = false := by
    change ((children 4 (-5,10) (-6,11) 24).any (fun r => go 4 (-6,11) r.1 r.2)) = false
    rw [show children 4 (-5,10) (-6,11) 24 = [((-5,9),23), ((-6,10),18), ((-5,8),17), ((-7,11),13), ((-8,12),8), ((-7,10),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state173, state174, state175, state176, state177, state178, Bool.or_self]
  have state180 : go 5 (-5,10) (-5,9) 24 = false := by decide +kernel
  have state181 : go 5 (-5,10) (-8,14) 19 = false := by decide +kernel
  have state182 : go 5 (-5,10) (-10,17) 14 = false := by decide +kernel
  have state183 : go 5 (-5,10) (-9,15) 14 = false := by decide +kernel
  have state184 : go 5 (-5,10) (-12,20) 9 = false := by decide +kernel
  have state185 : go 6 (-3,7) (-5,10) 29 = false := by
    change ((children 5 (-3,7) (-5,10) 29).any (fun r => go 5 (-5,10) r.1 r.2)) = false
    rw [show children 5 (-3,7) (-5,10) 29 = [((-6,11),24), ((-5,9),24), ((-8,14),19), ((-10,17),14), ((-9,15),14), ((-12,20),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state179, state180, state181, state182, state183, state184, Bool.or_self]
  have state186 : go 6 (-3,7) (-8,15) 23 = false := by decide +kernel
  have state187 : go 6 (-3,7) (-10,18) 18 = false := by decide +kernel
  have state188 : go 6 (-3,7) (-11,20) 17 = false := by decide +kernel
  have state189 : go 6 (-3,7) (-14,25) 11 = false := by decide +kernel
  have state190 : go 6 (-3,7) (-16,28) 6 = false := by decide +kernel
  have state191 : go 7 (0,2) (-3,7) 34 = false := by
    change ((children 6 (0,2) (-3,7) 34).any (fun r => go 6 (-3,7) r.1 r.2)) = false
    rw [show children 6 (0,2) (-3,7) 34 = [((-4,8),30), ((-5,10),29), ((-8,15),23), ((-10,18),18), ((-11,20),17), ((-14,25),11), ((-16,28),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state172, state185, state186, state187, state188, state189, state190, Bool.or_self]
  have state192 : go 5 (-4,7) (-3,5) 30 = false := by decide +kernel
  have state193 : go 5 (-4,7) (-4,6) 27 = false := by decide +kernel
  have state194 : go 5 (-4,7) (-3,4) 26 = false := by decide +kernel
  have state195 : go 5 (-4,7) (-5,7) 24 = false := by decide +kernel
  have state196 : go 5 (-4,7) (-6,8) 21 = false := by decide +kernel
  have state197 : go 5 (-4,7) (-5,6) 20 = false := by decide +kernel
  have state198 : go 5 (-4,7) (-7,9) 18 = false := by decide +kernel
  have state199 : go 5 (-4,7) (-8,10) 15 = false := by decide +kernel
  have state200 : go 5 (-4,7) (-7,8) 14 = false := by decide +kernel
  have state201 : go 5 (-4,7) (-9,11) 12 = false := by decide +kernel
  have state202 : go 5 (-4,7) (-10,12) 9 = false := by decide +kernel
  have state203 : go 5 (-4,7) (-9,10) 8 = false := by decide +kernel
  have state204 : go 5 (-4,7) (-11,13) 6 = false := by decide +kernel
  have state205 : go 6 (-3,6) (-4,7) 31 = false := by
    change ((children 5 (-3,6) (-4,7) 31).any (fun r => go 5 (-4,7) r.1 r.2)) = false
    rw [show children 5 (-3,6) (-4,7) 31 = [((-3,5),30), ((-4,6),27), ((-3,4),26), ((-5,7),24), ((-6,8),21), ((-5,6),20), ((-7,9),18), ((-8,10),15), ((-7,8),14), ((-9,11),12), ((-10,12),9), ((-9,10),8), ((-11,13),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state192, state193, state194, state195, state196, state197, state198, state199, state200, state201, state202, state203, state204, Bool.or_self]
  have state206 : go 5 (-7,11) (-8,12) 21 = false := by decide +kernel
  have state207 : go 5 (-7,11) (-12,17) 12 = false := by decide +kernel
  have state208 : go 5 (-7,11) (-13,18) 8 = false := by decide +kernel
  have state209 : go 6 (-3,6) (-7,11) 25 = false := by
    change ((children 5 (-3,6) (-7,11) 25).any (fun r => go 5 (-7,11) r.1 r.2)) = false
    rw [show children 5 (-3,6) (-7,11) 25 = [((-8,12),21), ((-12,17),12), ((-13,18),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state206, state207, state208, Bool.or_self]
  have state210 : go 6 (-3,6) (-8,12) 22 = false := by decide +kernel
  have state211 : go 6 (-3,6) (-10,15) 19 = false := by decide +kernel
  have state212 : go 6 (-3,6) (-13,19) 13 = false := by decide +kernel
  have state213 : go 6 (-3,6) (-14,20) 10 = false := by decide +kernel
  have state214 : go 6 (-3,6) (-16,23) 7 = false := by decide +kernel
  have state215 : go 7 (0,2) (-3,6) 34 = false := by
    change ((children 6 (0,2) (-3,6) 34).any (fun r => go 6 (-3,6) r.1 r.2)) = false
    rw [show children 6 (0,2) (-3,6) 34 = [((-4,7),31), ((-7,11),25), ((-8,12),22), ((-10,15),19), ((-13,19),13), ((-14,20),10), ((-16,23),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state205, state209, state210, state211, state212, state213, state214, Bool.or_self]
  have state216 : go 5 (-6,12) (-7,13) 20 = false := by decide +kernel
  have state217 : go 5 (-6,12) (-6,11) 20 = false := by decide +kernel
  have state218 : go 5 (-6,12) (-9,16) 14 = false := by decide +kernel
  have state219 : go 5 (-6,12) (-11,19) 8 = false := by decide +kernel
  have state220 : go 5 (-6,12) (-10,17) 8 = false := by decide +kernel
  have state221 : go 6 (-4,9) (-6,12) 26 = false := by
    change ((children 5 (-4,9) (-6,12) 26).any (fun r => go 5 (-6,12) r.1 r.2)) = false
    rw [show children 5 (-4,9) (-6,12) 26 = [((-7,13),20), ((-6,11),20), ((-9,16),14), ((-11,19),8), ((-10,17),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state216, state217, state218, state219, state220, Bool.or_self]
  have state222 : go 6 (-4,9) (-7,14) 25 = false := by decide +kernel
  have state223 : go 6 (-4,9) (-11,21) 17 = false := by decide +kernel
  have state224 : go 6 (-4,9) (-14,26) 10 = false := by decide +kernel
  have state225 : go 6 (-4,9) (-15,28) 9 = false := by decide +kernel
  have state226 : go 7 (0,2) (-4,9) 32 = false := by
    change ((children 6 (0,2) (-4,9) 32).any (fun r => go 6 (-4,9) r.1 r.2)) = false
    rw [show children 6 (0,2) (-4,9) 32 = [((-6,12),26), ((-7,14),25), ((-11,21),17), ((-14,26),10), ((-15,28),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state221, state222, state223, state224, state225, Bool.or_self]
  have state227 : go 7 (0,2) (-5,11) 30 = false := by decide +kernel
  have state228 : go 5 (-7,13) (-6,11) 24 = false := by decide +kernel
  have state229 : go 5 (-7,13) (-8,14) 19 = false := by decide +kernel
  have state230 : go 5 (-7,13) (-7,12) 18 = false := by decide +kernel
  have state231 : go 5 (-7,13) (-10,17) 14 = false := by decide +kernel
  have state232 : go 5 (-7,13) (-12,20) 9 = false := by decide +kernel
  have state233 : go 5 (-7,13) (-11,18) 8 = false := by decide +kernel
  have state234 : go 6 (-5,10) (-7,13) 25 = false := by
    change ((children 5 (-5,10) (-7,13) 25).any (fun r => go 5 (-7,13) r.1 r.2)) = false
    rw [show children 5 (-5,10) (-7,13) 25 = [((-6,11),24), ((-8,14),19), ((-7,12),18), ((-10,17),14), ((-12,20),9), ((-11,18),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state228, state229, state230, state231, state232, state233, Bool.or_self]
  have state235 : go 6 (-5,10) (-12,21) 15 = false := by decide +kernel
  have state236 : go 6 (-5,10) (-14,24) 10 = false := by decide +kernel
  have state237 : go 7 (0,2) (-5,10) 30 = false := by
    change ((children 6 (0,2) (-5,10) 30).any (fun r => go 6 (-5,10) r.1 r.2)) = false
    rw [show children 6 (0,2) (-5,10) 30 = [((-7,13),25), ((-12,21),15), ((-14,24),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state234, state235, state236, Bool.or_self]
  have state238 : go 7 (0,2) (-6,13) 28 = false := by decide +kernel
  have state239 : go 7 (0,2) (-7,15) 26 = false := by decide +kernel
  have state240 : go 7 (0,2) (-7,14) 26 = false := by decide +kernel
  have state241 : go 7 (0,2) (-8,17) 24 = false := by decide +kernel
  have state242 : go 7 (0,2) (-9,19) 22 = false := by decide +kernel
  have state243 : go 7 (0,2) (-9,18) 22 = false := by decide +kernel
  have state244 : go 7 (0,2) (-10,21) 20 = false := by decide +kernel
  have state245 : go 7 (0,2) (-11,23) 18 = false := by decide +kernel
  have state246 : go 7 (0,2) (-11,22) 18 = false := by decide +kernel
  have state247 : go 7 (0,2) (-12,25) 16 = false := by decide +kernel
  have state248 : go 7 (0,2) (-13,27) 14 = false := by decide +kernel
  have state249 : go 7 (0,2) (-13,26) 14 = false := by decide +kernel
  have state250 : go 7 (0,2) (-14,29) 12 = false := by decide +kernel
  have state251 : go 7 (0,2) (-15,31) 10 = false := by decide +kernel
  have state252 : go 7 (0,2) (-15,30) 10 = false := by decide +kernel
  have state253 : go 7 (0,2) (-16,33) 8 = false := by decide +kernel
  have state254 : go 8 (1,0) (0,2) 40 = false := by
    change ((children 7 (1,0) (0,2) 40).any (fun r => go 7 (0,2) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,2) 40 = [((-1,3),38), ((-1,2),38), ((-2,5),36), ((-3,7),34), ((-3,6),34), ((-4,9),32), ((-5,11),30), ((-5,10),30), ((-6,13),28), ((-7,15),26), ((-7,14),26), ((-8,17),24), ((-9,19),22), ((-9,18),22), ((-10,21),20), ((-11,23),18), ((-11,22),18), ((-12,25),16), ((-13,27),14), ((-13,26),14), ((-14,29),12), ((-15,31),10), ((-15,30),10), ((-16,33),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state88, state105, state162, state191, state215, state226, state227, state237, state238, state239, state240, state241, state242, state243, state244, state245, state246, state247, state248, state249, state250, state251, state252, state253, Bool.or_self]
  exact state254

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_3 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 3
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,5) (-1,4) 35 = false := by decide +kernel
  have state1 : go 5 (-2,6) (-2,5) 30 = false := by decide +kernel
  have state2 : go 5 (-2,6) (-1,2) 30 = false := by decide +kernel
  have state3 : go 4 (-3,6) (-3,5) 23 = false := by decide +kernel
  have state4 : go 4 (-3,6) (-2,3) 23 = false := by decide +kernel
  have state5 : go 4 (-3,6) (-4,5) 17 = false := by decide +kernel
  have state6 : go 4 (-3,6) (-4,4) 14 = false := by decide +kernel
  have state7 : go 4 (-3,6) (-5,5) 11 = false := by decide +kernel
  have state8 : go 4 (-3,6) (-6,5) 5 = false := by decide +kernel
  have state9 : go 4 (-3,6) (-5,3) 5 = false := by decide +kernel
  have state10 : go 5 (-2,6) (-3,6) 26 = false := by
    change ((children 4 (-2,6) (-3,6) 26).any (fun r => go 4 (-3,6) r.1 r.2)) = false
    rw [show children 4 (-2,6) (-3,6) 26 = [((-3,5),23), ((-2,3),23), ((-4,5),17), ((-4,4),14), ((-5,5),11), ((-6,5),5), ((-5,3),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state3, state4, state5, state6, state7, state8, state9, Bool.or_self]
  have state11 : go 4 (-3,5) (-2,3) 23 = false := by decide +kernel
  have state12 : go 4 (-3,5) (-3,4) 21 = false := by decide +kernel
  have state13 : go 4 (-3,5) (-4,3) 13 = false := by decide +kernel
  have state14 : go 4 (-3,5) (-4,2) 10 = false := by decide +kernel
  have state15 : go 4 (-3,5) (-5,2) 5 = false := by decide +kernel
  have state16 : go 5 (-2,6) (-3,5) 24 = false := by
    change ((children 4 (-2,6) (-3,5) 24).any (fun r => go 4 (-3,5) r.1 r.2)) = false
    rw [show children 4 (-2,6) (-3,5) 24 = [((-2,3),23), ((-3,4),21), ((-4,3),13), ((-4,2),10), ((-5,2),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state11, state12, state13, state14, state15, Bool.or_self]
  have state17 : go 4 (-4,7) (-4,6) 18 = false := by decide +kernel
  have state18 : go 4 (-4,7) (-5,7) 15 = false := by decide +kernel
  have state19 : go 4 (-4,7) (-5,6) 11 = false := by decide +kernel
  have state20 : go 4 (-4,7) (-7,8) 5 = false := by decide +kernel
  have state21 : go 5 (-2,6) (-4,7) 22 = false := by
    change ((children 4 (-2,6) (-4,7) 22).any (fun r => go 4 (-4,7) r.1 r.2)) = false
    rw [show children 4 (-2,6) (-4,7) 22 = [((-4,6),18), ((-5,7),15), ((-5,6),11), ((-7,8),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state17, state18, state19, state20, Bool.or_self]
  have state22 : go 5 (-2,6) (-5,8) 18 = false := by decide +kernel
  have state23 : go 5 (-2,6) (-4,5) 18 = false := by decide +kernel
  have state24 : go 5 (-2,6) (-5,7) 16 = false := by decide +kernel
  have state25 : go 5 (-2,6) (-6,9) 14 = false := by decide +kernel
  have state26 : go 5 (-2,6) (-7,10) 10 = false := by decide +kernel
  have state27 : go 5 (-2,6) (-7,9) 8 = false := by decide +kernel
  have state28 : go 5 (-2,6) (-8,11) 6 = false := by decide +kernel
  have state29 : go 5 (-2,6) (-7,8) 6 = false := by decide +kernel
  have state30 : go 6 (-1,5) (-2,6) 32 = false := by
    change ((children 5 (-1,5) (-2,6) 32).any (fun r => go 5 (-2,6) r.1 r.2)) = false
    rw [show children 5 (-1,5) (-2,6) 32 = [((-2,5),30), ((-1,2),30), ((-3,6),26), ((-3,5),24), ((-4,7),22), ((-5,8),18), ((-4,5),18), ((-5,7),16), ((-6,9),14), ((-7,10),10), ((-7,9),8), ((-8,11),6), ((-7,8),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state10, state16, state21, state22, state23, state24, state25, state26, state27, state28, state29, Bool.or_self]
  have state31 : go 5 (-2,5) (-1,2) 30 = false := by decide +kernel
  have state32 : go 5 (-2,5) (-2,4) 29 = false := by decide +kernel
  have state33 : go 5 (-2,5) (-3,4) 24 = false := by decide +kernel
  have state34 : go 5 (-2,5) (-3,3) 22 = false := by decide +kernel
  have state35 : go 5 (-2,5) (-4,4) 19 = false := by decide +kernel
  have state36 : go 5 (-2,5) (-4,2) 15 = false := by decide +kernel
  have state37 : go 5 (-2,5) (-5,4) 14 = false := by decide +kernel
  have state38 : go 5 (-2,5) (-5,3) 12 = false := by decide +kernel
  have state39 : go 5 (-2,5) (-6,4) 9 = false := by decide +kernel
  have state40 : go 6 (-1,5) (-2,5) 31 = false := by
    change ((children 5 (-1,5) (-2,5) 31).any (fun r => go 5 (-2,5) r.1 r.2)) = false
    rw [show children 5 (-1,5) (-2,5) 31 = [((-1,2),30), ((-2,4),29), ((-3,4),24), ((-3,3),22), ((-4,4),19), ((-4,2),15), ((-5,4),14), ((-5,3),12), ((-6,4),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state31, state32, state33, state34, state35, state36, state37, state38, state39, Bool.or_self]
  have state41 : go 5 (-3,8) (-3,7) 26 = false := by decide +kernel
  have state42 : go 4 (-4,9) (-3,6) 21 = false := by decide +kernel
  have state43 : go 4 (-4,9) (-4,8) 20 = false := by decide +kernel
  have state44 : go 4 (-4,9) (-3,5) 17 = false := by decide +kernel
  have state45 : go 4 (-4,9) (-5,9) 15 = false := by decide +kernel
  have state46 : go 4 (-4,9) (-5,8) 11 = false := by decide +kernel
  have state47 : go 4 (-4,9) (-6,10) 10 = false := by decide +kernel
  have state48 : go 4 (-4,9) (-7,11) 5 = false := by decide +kernel
  have state49 : go 5 (-3,8) (-4,9) 24 = false := by
    change ((children 4 (-3,8) (-4,9) 24).any (fun r => go 4 (-4,9) r.1 r.2)) = false
    rw [show children 4 (-3,8) (-4,9) 24 = [((-3,6),21), ((-4,8),20), ((-3,5),17), ((-5,9),15), ((-5,8),11), ((-6,10),10), ((-7,11),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state42, state43, state44, state45, state46, state47, state48, Bool.or_self]
  have state50 : go 4 (-4,8) (-4,7) 17 = false := by decide +kernel
  have state51 : go 4 (-4,8) (-3,5) 17 = false := by decide +kernel
  have state52 : go 4 (-4,8) (-5,7) 9 = false := by decide +kernel
  have state53 : go 4 (-4,8) (-5,6) 5 = false := by decide +kernel
  have state54 : go 5 (-3,8) (-4,8) 21 = false := by
    change ((children 4 (-3,8) (-4,8) 21).any (fun r => go 4 (-4,8) r.1 r.2)) = false
    rw [show children 4 (-3,8) (-4,8) 21 = [((-4,7),17), ((-3,5),17), ((-5,7),9), ((-5,6),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state50, state51, state52, state53, Bool.or_self]
  have state55 : go 5 (-3,8) (-6,12) 17 = false := by decide +kernel
  have state56 : go 5 (-3,8) (-7,13) 12 = false := by decide +kernel
  have state57 : go 5 (-3,8) (-8,15) 10 = false := by decide +kernel
  have state58 : go 6 (-1,5) (-3,8) 29 = false := by
    change ((children 5 (-1,5) (-3,8) 29).any (fun r => go 5 (-3,8) r.1 r.2)) = false
    rw [show children 5 (-1,5) (-3,8) 29 = [((-3,7),26), ((-4,9),24), ((-4,8),21), ((-6,12),17), ((-7,13),12), ((-8,15),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state41, state49, state54, state55, state56, state57, Bool.or_self]
  have state59 : go 5 (-3,6) (-3,5) 24 = false := by decide +kernel
  have state60 : go 4 (-4,6) (-3,4) 19 = false := by decide +kernel
  have state61 : go 4 (-4,6) (-4,5) 17 = false := by decide +kernel
  have state62 : go 4 (-4,6) (-3,3) 15 = false := by decide +kernel
  have state63 : go 4 (-4,6) (-5,5) 11 = false := by decide +kernel
  have state64 : go 4 (-4,6) (-5,4) 7 = false := by decide +kernel
  have state65 : go 4 (-4,6) (-6,5) 5 = false := by decide +kernel
  have state66 : go 5 (-3,6) (-4,6) 21 = false := by
    change ((children 4 (-3,6) (-4,6) 21).any (fun r => go 4 (-4,6) r.1 r.2)) = false
    rw [show children 4 (-3,6) (-4,6) 21 = [((-3,4),19), ((-4,5),17), ((-3,3),15), ((-5,5),11), ((-5,4),7), ((-6,5),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state60, state61, state62, state63, state64, state65, Bool.or_self]
  have state67 : go 5 (-3,6) (-4,5) 18 = false := by decide +kernel
  have state68 : go 5 (-3,6) (-6,7) 12 = false := by decide +kernel
  have state69 : go 5 (-3,6) (-7,7) 6 = false := by decide +kernel
  have state70 : go 6 (-1,5) (-3,6) 27 = false := by
    change ((children 5 (-1,5) (-3,6) 27).any (fun r => go 5 (-3,6) r.1 r.2)) = false
    rw [show children 5 (-1,5) (-3,6) 27 = [((-3,5),24), ((-4,6),21), ((-4,5),18), ((-6,7),12), ((-7,7),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state59, state66, state67, state68, state69, Bool.or_self]
  have state71 : go 4 (-5,11) (-4,8) 16 = false := by decide +kernel
  have state72 : go 4 (-5,11) (-5,10) 15 = false := by decide +kernel
  have state73 : go 4 (-5,11) (-4,7) 11 = false := by decide +kernel
  have state74 : go 4 (-5,11) (-6,11) 9 = false := by decide +kernel
  have state75 : go 4 (-5,11) (-6,10) 4 = false := by decide +kernel
  have state76 : go 5 (-4,10) (-5,11) 20 = false := by
    change ((children 4 (-4,10) (-5,11) 20).any (fun r => go 4 (-5,11) r.1 r.2)) = false
    rw [show children 4 (-4,10) (-5,11) 20 = [((-4,8),16), ((-5,10),15), ((-4,7),11), ((-6,11),9), ((-6,10),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state71, state72, state73, state74, state75, Bool.or_self]
  have state77 : go 5 (-4,10) (-6,13) 18 = false := by decide +kernel
  have state78 : go 5 (-4,10) (-7,14) 12 = false := by decide +kernel
  have state79 : go 5 (-4,10) (-9,18) 8 = false := by decide +kernel
  have state80 : go 6 (-1,5) (-4,10) 26 = false := by
    change ((children 5 (-1,5) (-4,10) 26).any (fun r => go 5 (-4,10) r.1 r.2)) = false
    rw [show children 5 (-1,5) (-4,10) 26 = [((-5,11),20), ((-6,13),18), ((-7,14),12), ((-9,18),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state76, state77, state78, state79, Bool.or_self]
  have state81 : go 5 (-4,9) (-4,8) 21 = false := by decide +kernel
  have state82 : go 4 (-5,10) (-5,9) 15 = false := by decide +kernel
  have state83 : go 4 (-5,10) (-4,7) 15 = false := by decide +kernel
  have state84 : go 4 (-5,10) (-6,10) 10 = false := by decide +kernel
  have state85 : go 4 (-5,10) (-4,6) 10 = false := by decide +kernel
  have state86 : go 4 (-5,10) (-7,11) 5 = false := by decide +kernel
  have state87 : go 4 (-5,10) (-6,9) 5 = false := by decide +kernel
  have state88 : go 5 (-4,9) (-5,10) 20 = false := by
    change ((children 4 (-4,9) (-5,10) 20).any (fun r => go 4 (-5,10) r.1 r.2)) = false
    rw [show children 4 (-4,9) (-5,10) 20 = [((-5,9),15), ((-4,7),15), ((-6,10),10), ((-4,6),10), ((-7,11),5), ((-6,9),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state82, state83, state84, state85, state86, state87, Bool.or_self]
  have state89 : go 5 (-4,9) (-8,14) 9 = false := by decide +kernel
  have state90 : go 6 (-1,5) (-4,9) 25 = false := by
    change ((children 5 (-1,5) (-4,9) 25).any (fun r => go 5 (-4,9) r.1 r.2)) = false
    rw [show children 5 (-1,5) (-4,9) 25 = [((-4,8),21), ((-5,10),20), ((-8,14),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state81, state88, state89, Bool.or_self]
  have state91 : go 6 (-1,5) (-5,12) 23 = false := by decide +kernel
  have state92 : go 6 (-1,5) (-6,14) 20 = false := by decide +kernel
  have state93 : go 6 (-1,5) (-6,13) 19 = false := by decide +kernel
  have state94 : go 6 (-1,5) (-6,12) 18 = false := by decide +kernel
  have state95 : go 6 (-1,5) (-7,16) 17 = false := by decide +kernel
  have state96 : go 6 (-1,5) (-8,18) 14 = false := by decide +kernel
  have state97 : go 6 (-1,5) (-8,17) 13 = false := by decide +kernel
  have state98 : go 6 (-1,5) (-9,20) 11 = false := by decide +kernel
  have state99 : go 6 (-1,5) (-9,18) 9 = false := by decide +kernel
  have state100 : go 6 (-1,5) (-10,22) 8 = false := by decide +kernel
  have state101 : go 6 (-1,5) (-10,21) 7 = false := by decide +kernel
  have state102 : go 7 (0,3) (-1,5) 36 = false := by
    change ((children 6 (0,3) (-1,5) 36).any (fun r => go 6 (-1,5) r.1 r.2)) = false
    rw [show children 6 (0,3) (-1,5) 36 = [((-1,4),35), ((-2,6),32), ((-2,5),31), ((-3,8),29), ((-3,6),27), ((-4,10),26), ((-4,9),25), ((-5,12),23), ((-6,14),20), ((-6,13),19), ((-6,12),18), ((-7,16),17), ((-8,18),14), ((-8,17),13), ((-9,20),11), ((-9,18),9), ((-10,22),8), ((-10,21),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state30, state40, state58, state70, state80, state90, state91, state92, state93, state94, state95, state96, state97, state98, state99, state100, state101, Bool.or_self]
  have state103 : go 6 (-1,4) (-1,3) 35 = false := by decide +kernel
  have state104 : go 5 (-2,4) (-2,3) 30 = false := by decide +kernel
  have state105 : go 5 (-2,4) (-1,1) 30 = false := by decide +kernel
  have state106 : go 5 (-2,4) (-3,3) 26 = false := by decide +kernel
  have state107 : go 5 (-2,4) (-3,2) 24 = false := by decide +kernel
  have state108 : go 5 (-2,4) (-4,3) 22 = false := by decide +kernel
  have state109 : go 5 (-2,4) (-5,3) 18 = false := by decide +kernel
  have state110 : go 5 (-2,4) (-4,1) 18 = false := by decide +kernel
  have state111 : go 5 (-2,4) (-5,2) 16 = false := by decide +kernel
  have state112 : go 5 (-2,4) (-6,3) 14 = false := by decide +kernel
  have state113 : go 5 (-2,4) (-7,3) 10 = false := by decide +kernel
  have state114 : go 5 (-2,4) (-7,2) 8 = false := by decide +kernel
  have state115 : go 5 (-2,4) (-8,3) 6 = false := by decide +kernel
  have state116 : go 5 (-2,4) (-7,1) 6 = false := by decide +kernel
  have state117 : go 6 (-1,4) (-2,4) 32 = false := by
    change ((children 5 (-1,4) (-2,4) 32).any (fun r => go 5 (-2,4) r.1 r.2)) = false
    rw [show children 5 (-1,4) (-2,4) 32 = [((-2,3),30), ((-1,1),30), ((-3,3),26), ((-3,2),24), ((-4,3),22), ((-5,3),18), ((-4,1),18), ((-5,2),16), ((-6,3),14), ((-7,3),10), ((-7,2),8), ((-8,3),6), ((-7,1),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state104, state105, state106, state107, state108, state109, state110, state111, state112, state113, state114, state115, state116, Bool.or_self]
  have state118 : go 6 (-1,4) (-2,3) 31 = false := by decide +kernel
  have state119 : go 5 (-3,5) (-3,4) 26 = false := by decide +kernel
  have state120 : go 4 (-4,5) (-3,3) 21 = false := by decide +kernel
  have state121 : go 4 (-4,5) (-4,4) 20 = false := by decide +kernel
  have state122 : go 4 (-4,5) (-3,2) 17 = false := by decide +kernel
  have state123 : go 4 (-4,5) (-5,4) 15 = false := by decide +kernel
  have state124 : go 4 (-4,5) (-5,3) 11 = false := by decide +kernel
  have state125 : go 4 (-4,5) (-6,4) 10 = false := by decide +kernel
  have state126 : go 4 (-4,5) (-7,4) 5 = false := by decide +kernel
  have state127 : go 5 (-3,5) (-4,5) 24 = false := by
    change ((children 4 (-3,5) (-4,5) 24).any (fun r => go 4 (-4,5) r.1 r.2)) = false
    rw [show children 4 (-3,5) (-4,5) 24 = [((-3,3),21), ((-4,4),20), ((-3,2),17), ((-5,4),15), ((-5,3),11), ((-6,4),10), ((-7,4),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state120, state121, state122, state123, state124, state125, state126, Bool.or_self]
  have state128 : go 5 (-3,5) (-4,4) 21 = false := by decide +kernel
  have state129 : go 5 (-3,5) (-6,6) 17 = false := by decide +kernel
  have state130 : go 5 (-3,5) (-7,6) 12 = false := by decide +kernel
  have state131 : go 5 (-3,5) (-8,7) 10 = false := by decide +kernel
  have state132 : go 6 (-1,4) (-3,5) 29 = false := by
    change ((children 5 (-1,4) (-3,5) 29).any (fun r => go 5 (-3,5) r.1 r.2)) = false
    rw [show children 5 (-1,4) (-3,5) 29 = [((-3,4),26), ((-4,5),24), ((-4,4),21), ((-6,6),17), ((-7,6),12), ((-8,7),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state119, state127, state128, state129, state130, state131, Bool.or_self]
  have state133 : go 6 (-1,4) (-3,3) 27 = false := by decide +kernel
  have state134 : go 5 (-4,6) (-5,6) 20 = false := by decide +kernel
  have state135 : go 5 (-4,6) (-6,7) 18 = false := by decide +kernel
  have state136 : go 5 (-4,6) (-7,7) 12 = false := by decide +kernel
  have state137 : go 5 (-4,6) (-9,9) 8 = false := by decide +kernel
  have state138 : go 6 (-1,4) (-4,6) 26 = false := by
    change ((children 5 (-1,4) (-4,6) 26).any (fun r => go 5 (-4,6) r.1 r.2)) = false
    rw [show children 5 (-1,4) (-4,6) 26 = [((-5,6),20), ((-6,7),18), ((-7,7),12), ((-9,9),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state134, state135, state136, state137, Bool.or_self]
  have state139 : go 5 (-4,5) (-4,4) 21 = false := by decide +kernel
  have state140 : go 5 (-4,5) (-5,5) 20 = false := by decide +kernel
  have state141 : go 5 (-4,5) (-8,6) 9 = false := by decide +kernel
  have state142 : go 6 (-1,4) (-4,5) 25 = false := by
    change ((children 5 (-1,4) (-4,5) 25).any (fun r => go 5 (-4,5) r.1 r.2)) = false
    rw [show children 5 (-1,4) (-4,5) 25 = [((-4,4),21), ((-5,5),20), ((-8,6),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state139, state140, state141, Bool.or_self]
  have state143 : go 6 (-1,4) (-5,7) 23 = false := by decide +kernel
  have state144 : go 6 (-1,4) (-6,8) 20 = false := by decide +kernel
  have state145 : go 6 (-1,4) (-6,7) 19 = false := by decide +kernel
  have state146 : go 6 (-1,4) (-6,6) 18 = false := by decide +kernel
  have state147 : go 6 (-1,4) (-7,9) 17 = false := by decide +kernel
  have state148 : go 6 (-1,4) (-8,10) 14 = false := by decide +kernel
  have state149 : go 6 (-1,4) (-8,9) 13 = false := by decide +kernel
  have state150 : go 6 (-1,4) (-9,11) 11 = false := by decide +kernel
  have state151 : go 6 (-1,4) (-9,9) 9 = false := by decide +kernel
  have state152 : go 6 (-1,4) (-10,12) 8 = false := by decide +kernel
  have state153 : go 6 (-1,4) (-10,11) 7 = false := by decide +kernel
  have state154 : go 7 (0,3) (-1,4) 36 = false := by
    change ((children 6 (0,3) (-1,4) 36).any (fun r => go 6 (-1,4) r.1 r.2)) = false
    rw [show children 6 (0,3) (-1,4) 36 = [((-1,3),35), ((-2,4),32), ((-2,3),31), ((-3,5),29), ((-3,3),27), ((-4,6),26), ((-4,5),25), ((-5,7),23), ((-6,8),20), ((-6,7),19), ((-6,6),18), ((-7,9),17), ((-8,10),14), ((-8,9),13), ((-9,11),11), ((-9,9),9), ((-10,12),8), ((-10,11),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state103, state117, state118, state132, state133, state138, state142, state143, state144, state145, state146, state147, state148, state149, state150, state151, state152, state153, Bool.or_self]
  have state155 : go 6 (-2,8) (-2,7) 31 = false := by decide +kernel
  have state156 : go 5 (-3,10) (-2,6) 27 = false := by decide +kernel
  have state157 : go 4 (-3,9) (-2,5) 23 = false := by decide +kernel
  have state158 : go 4 (-3,9) (-1,2) 23 = false := by decide +kernel
  have state159 : go 4 (-3,9) (-2,4) 20 = false := by decide +kernel
  have state160 : go 4 (-3,9) (-2,3) 17 = false := by decide +kernel
  have state161 : go 4 (-3,9) (-2,2) 14 = false := by decide +kernel
  have state162 : go 4 (-3,9) (-2,1) 11 = false := by decide +kernel
  have state163 : go 5 (-3,10) (-3,9) 26 = false := by
    change ((children 4 (-3,10) (-3,9) 26).any (fun r => go 4 (-3,9) r.1 r.2)) = false
    rw [show children 4 (-3,10) (-3,9) 26 = [((-2,5),23), ((-1,2),23), ((-2,4),20), ((-2,3),17), ((-2,2),14), ((-2,1),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state157, state158, state159, state160, state161, state162, Bool.or_self]
  have state164 : go 5 (-3,10) (-2,5) 24 = false := by decide +kernel
  have state165 : go 4 (-4,11) (-3,8) 21 = false := by decide +kernel
  have state166 : go 4 (-4,11) (-4,10) 18 = false := by decide +kernel
  have state167 : go 4 (-4,11) (-3,7) 17 = false := by decide +kernel
  have state168 : go 4 (-4,11) (-5,11) 11 = false := by decide +kernel
  have state169 : go 4 (-4,11) (-5,10) 7 = false := by decide +kernel
  have state170 : go 4 (-4,11) (-6,12) 4 = false := by decide +kernel
  have state171 : go 5 (-3,10) (-4,11) 22 = false := by
    change ((children 4 (-3,10) (-4,11) 22).any (fun r => go 4 (-4,11) r.1 r.2)) = false
    rw [show children 4 (-3,10) (-4,11) 22 = [((-3,8),21), ((-4,10),18), ((-3,7),17), ((-5,11),11), ((-5,10),7), ((-6,12),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state165, state166, state167, state168, state169, state170, Bool.or_self]
  have state172 : go 5 (-3,10) (-4,10) 19 = false := by decide +kernel
  have state173 : go 5 (-3,10) (-5,13) 18 = false := by decide +kernel
  have state174 : go 5 (-3,10) (-6,15) 14 = false := by decide +kernel
  have state175 : go 5 (-3,10) (-5,11) 12 = false := by decide +kernel
  have state176 : go 5 (-3,10) (-6,14) 11 = false := by decide +kernel
  have state177 : go 5 (-3,10) (-7,17) 10 = false := by decide +kernel
  have state178 : go 5 (-3,10) (-8,19) 6 = false := by decide +kernel
  have state179 : go 6 (-2,8) (-3,10) 29 = false := by
    change ((children 5 (-2,8) (-3,10) 29).any (fun r => go 5 (-3,10) r.1 r.2)) = false
    rw [show children 5 (-2,8) (-3,10) 29 = [((-2,6),27), ((-3,9),26), ((-2,5),24), ((-4,11),22), ((-4,10),19), ((-5,13),18), ((-6,15),14), ((-5,11),12), ((-6,14),11), ((-7,17),10), ((-8,19),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state156, state163, state164, state171, state172, state173, state174, state175, state176, state177, state178, Bool.or_self]
  have state180 : go 5 (-3,9) (-3,8) 24 = false := by decide +kernel
  have state181 : go 5 (-3,9) (-2,5) 24 = false := by decide +kernel
  have state182 : go 5 (-3,9) (-4,9) 18 = false := by decide +kernel
  have state183 : go 5 (-3,9) (-4,8) 15 = false := by decide +kernel
  have state184 : go 5 (-3,9) (-5,10) 12 = false := by decide +kernel
  have state185 : go 5 (-3,9) (-6,11) 6 = false := by decide +kernel
  have state186 : go 5 (-3,9) (-5,8) 6 = false := by decide +kernel
  have state187 : go 6 (-2,8) (-3,9) 27 = false := by
    change ((children 5 (-2,8) (-3,9) 27).any (fun r => go 5 (-3,9) r.1 r.2)) = false
    rw [show children 5 (-2,8) (-3,9) 27 = [((-3,8),24), ((-2,5),24), ((-4,9),18), ((-4,8),15), ((-5,10),12), ((-6,11),6), ((-5,8),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state180, state181, state182, state183, state184, state185, state186, Bool.or_self]
  have state188 : go 5 (-5,15) (-6,17) 18 = false := by decide +kernel
  have state189 : go 5 (-5,15) (-5,14) 18 = false := by decide +kernel
  have state190 : go 5 (-5,15) (-9,24) 8 = false := by decide +kernel
  have state191 : go 6 (-2,8) (-5,15) 23 = false := by
    change ((children 5 (-2,8) (-5,15) 23).any (fun r => go 5 (-5,15) r.1 r.2)) = false
    rw [show children 5 (-2,8) (-5,15) 23 = [((-6,17),18), ((-5,14),18), ((-9,24),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state188, state189, state190, Bool.or_self]
  have state192 : go 6 (-2,8) (-6,17) 19 = false := by decide +kernel
  have state193 : go 6 (-2,8) (-7,20) 17 = false := by decide +kernel
  have state194 : go 6 (-2,8) (-9,25) 11 = false := by decide +kernel
  have state195 : go 6 (-2,8) (-9,24) 9 = false := by decide +kernel
  have state196 : go 6 (-2,8) (-10,27) 7 = false := by decide +kernel
  have state197 : go 7 (0,3) (-2,8) 33 = false := by
    change ((children 6 (0,3) (-2,8) 33).any (fun r => go 6 (-2,8) r.1 r.2)) = false
    rw [show children 6 (0,3) (-2,8) 33 = [((-2,7),31), ((-3,10),29), ((-3,9),27), ((-5,15),23), ((-6,17),19), ((-7,20),17), ((-9,25),11), ((-9,24),9), ((-10,27),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state155, state179, state187, state191, state192, state193, state194, state195, state196, Bool.or_self]
  have state198 : go 6 (-2,6) (-2,5) 31 = false := by decide +kernel
  have state199 : go 5 (-3,7) (-2,4) 27 = false := by decide +kernel
  have state200 : go 5 (-3,7) (-3,6) 26 = false := by decide +kernel
  have state201 : go 5 (-3,7) (-2,3) 24 = false := by decide +kernel
  have state202 : go 4 (-4,7) (-3,5) 21 = false := by decide +kernel
  have state203 : go 4 (-4,7) (-3,4) 17 = false := by decide +kernel
  have state204 : go 4 (-4,7) (-5,5) 7 = false := by decide +kernel
  have state205 : go 4 (-4,7) (-6,6) 4 = false := by decide +kernel
  have state206 : go 5 (-3,7) (-4,7) 22 = false := by
    change ((children 4 (-3,7) (-4,7) 22).any (fun r => go 4 (-4,7) r.1 r.2)) = false
    rw [show children 4 (-3,7) (-4,7) 22 = [((-3,5),21), ((-4,6),18), ((-3,4),17), ((-5,6),11), ((-5,5),7), ((-6,6),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state202, state17, state203, state19, state204, state205, Bool.or_self]
  have state207 : go 5 (-3,7) (-4,6) 19 = false := by decide +kernel
  have state208 : go 5 (-3,7) (-5,8) 18 = false := by decide +kernel
  have state209 : go 5 (-3,7) (-6,9) 14 = false := by decide +kernel
  have state210 : go 5 (-3,7) (-5,6) 12 = false := by decide +kernel
  have state211 : go 5 (-3,7) (-6,8) 11 = false := by decide +kernel
  have state212 : go 5 (-3,7) (-7,10) 10 = false := by decide +kernel
  have state213 : go 5 (-3,7) (-8,11) 6 = false := by decide +kernel
  have state214 : go 6 (-2,6) (-3,7) 29 = false := by
    change ((children 5 (-2,6) (-3,7) 29).any (fun r => go 5 (-3,7) r.1 r.2)) = false
    rw [show children 5 (-2,6) (-3,7) 29 = [((-2,4),27), ((-3,6),26), ((-2,3),24), ((-4,7),22), ((-4,6),19), ((-5,8),18), ((-6,9),14), ((-5,6),12), ((-6,8),11), ((-7,10),10), ((-8,11),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state199, state200, state201, state206, state207, state208, state209, state210, state211, state212, state213, Bool.or_self]
  have state215 : go 5 (-3,6) (-2,3) 24 = false := by decide +kernel
  have state216 : go 5 (-3,6) (-4,4) 15 = false := by decide +kernel
  have state217 : go 5 (-3,6) (-5,5) 12 = false := by decide +kernel
  have state218 : go 5 (-3,6) (-6,5) 6 = false := by decide +kernel
  have state219 : go 5 (-3,6) (-5,3) 6 = false := by decide +kernel
  have state220 : go 6 (-2,6) (-3,6) 27 = false := by
    change ((children 5 (-2,6) (-3,6) 27).any (fun r => go 5 (-3,6) r.1 r.2)) = false
    rw [show children 5 (-2,6) (-3,6) 27 = [((-3,5),24), ((-2,3),24), ((-4,5),18), ((-4,4),15), ((-5,5),12), ((-6,5),6), ((-5,3),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state59, state215, state67, state216, state217, state218, state219, Bool.or_self]
  have state221 : go 5 (-5,10) (-6,11) 18 = false := by decide +kernel
  have state222 : go 5 (-5,10) (-5,9) 18 = false := by decide +kernel
  have state223 : go 5 (-5,10) (-9,15) 8 = false := by decide +kernel
  have state224 : go 6 (-2,6) (-5,10) 23 = false := by
    change ((children 5 (-2,6) (-5,10) 23).any (fun r => go 5 (-5,10) r.1 r.2)) = false
    rw [show children 5 (-2,6) (-5,10) 23 = [((-6,11),18), ((-5,9),18), ((-9,15),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state221, state222, state223, Bool.or_self]
  have state225 : go 6 (-2,6) (-6,11) 19 = false := by decide +kernel
  have state226 : go 6 (-2,6) (-7,13) 17 = false := by decide +kernel
  have state227 : go 6 (-2,6) (-9,16) 11 = false := by decide +kernel
  have state228 : go 6 (-2,6) (-9,15) 9 = false := by decide +kernel
  have state229 : go 6 (-2,6) (-10,17) 7 = false := by decide +kernel
  have state230 : go 7 (0,3) (-2,6) 33 = false := by
    change ((children 6 (0,3) (-2,6) 33).any (fun r => go 6 (-2,6) r.1 r.2)) = false
    rw [show children 6 (0,3) (-2,6) 33 = [((-2,5),31), ((-3,7),29), ((-3,6),27), ((-5,10),23), ((-6,11),19), ((-7,13),17), ((-9,16),11), ((-9,15),9), ((-10,17),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state198, state214, state220, state224, state225, state226, state227, state228, state229, Bool.or_self]
  have state231 : go 5 (-4,13) (-3,9) 22 = false := by decide +kernel
  have state232 : go 4 (-4,12) (-3,8) 17 = false := by decide +kernel
  have state233 : go 4 (-4,12) (-2,5) 17 = false := by decide +kernel
  have state234 : go 4 (-4,12) (-3,7) 13 = false := by decide +kernel
  have state235 : go 4 (-4,12) (-1,1) 13 = false := by decide +kernel
  have state236 : go 4 (-4,12) (-3,6) 9 = false := by decide +kernel
  have state237 : go 4 (-4,12) (-2,3) 9 = false := by decide +kernel
  have state238 : go 4 (-4,12) (-3,5) 5 = false := by decide +kernel
  have state239 : go 5 (-4,13) (-4,12) 21 = false := by
    change ((children 4 (-4,13) (-4,12) 21).any (fun r => go 4 (-4,12) r.1 r.2)) = false
    rw [show children 4 (-4,13) (-4,12) 21 = [((-3,8),17), ((-2,5),17), ((-3,7),13), ((-1,1),13), ((-3,6),9), ((-2,3),9), ((-3,5),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state232, state233, state234, state235, state236, state237, state238, Bool.or_self]
  have state240 : go 5 (-4,13) (-3,8) 18 = false := by decide +kernel
  have state241 : go 5 (-4,13) (-5,14) 16 = false := by decide +kernel
  have state242 : go 5 (-4,13) (-5,13) 12 = false := by decide +kernel
  have state243 : go 5 (-4,13) (-6,16) 11 = false := by decide +kernel
  have state244 : go 5 (-4,13) (-7,18) 6 = false := by decide +kernel
  have state245 : go 6 (-3,11) (-4,13) 25 = false := by
    change ((children 5 (-3,11) (-4,13) 25).any (fun r => go 5 (-4,13) r.1 r.2)) = false
    rw [show children 5 (-3,11) (-4,13) 25 = [((-3,9),22), ((-4,12),21), ((-3,8),18), ((-5,14),16), ((-5,13),12), ((-6,16),11), ((-7,18),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state231, state239, state240, state241, state242, state243, state244, Bool.or_self]
  have state246 : go 5 (-5,16) (-5,15) 18 = false := by decide +kernel
  have state247 : go 5 (-5,16) (-6,18) 17 = false := by decide +kernel
  have state248 : go 5 (-5,16) (-6,17) 12 = false := by decide +kernel
  have state249 : go 5 (-5,16) (-8,23) 10 = false := by decide +kernel
  have state250 : go 6 (-3,11) (-5,16) 23 = false := by
    change ((children 5 (-3,11) (-5,16) 23).any (fun r => go 5 (-5,16) r.1 r.2)) = false
    rw [show children 5 (-3,11) (-5,16) 23 = [((-5,15),18), ((-6,18),17), ((-6,17),12), ((-8,23),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state246, state247, state248, state249, Bool.or_self]
  have state251 : go 6 (-3,11) (-6,18) 18 = false := by decide +kernel
  have state252 : go 6 (-3,11) (-8,24) 14 = false := by decide +kernel
  have state253 : go 6 (-3,11) (-10,29) 7 = false := by decide +kernel
  have state254 : go 7 (0,3) (-3,11) 30 = false := by
    change ((children 6 (0,3) (-3,11) 30).any (fun r => go 6 (-3,11) r.1 r.2)) = false
    rw [show children 6 (0,3) (-3,11) 30 = [((-4,13),25), ((-5,16),23), ((-6,18),18), ((-8,24),14), ((-10,29),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state245, state250, state251, state252, state253, Bool.or_self]
  have state255 : go 5 (-3,9) (-1,2) 24 = false := by decide +kernel
  have state256 : go 5 (-3,9) (-2,4) 21 = false := by decide +kernel
  have state257 : go 5 (-3,9) (-2,3) 18 = false := by decide +kernel
  have state258 : go 5 (-3,9) (-2,2) 15 = false := by decide +kernel
  have state259 : go 5 (-3,9) (-2,1) 12 = false := by decide +kernel
  have state260 : go 6 (-3,10) (-3,9) 27 = false := by
    change ((children 5 (-3,10) (-3,9) 27).any (fun r => go 5 (-3,9) r.1 r.2)) = false
    rw [show children 5 (-3,10) (-3,9) 27 = [((-2,5),24), ((-1,2),24), ((-2,4),21), ((-2,3),18), ((-2,2),15), ((-2,1),12)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state181, state255, state256, state257, state258, state259, Bool.or_self]
  have state261 : go 4 (-4,11) (-2,4) 16 = false := by decide +kernel
  have state262 : go 4 (-4,11) (-3,6) 13 = false := by decide +kernel
  have state263 : go 4 (-4,11) (-3,5) 9 = false := by decide +kernel
  have state264 : go 4 (-4,11) (-2,2) 8 = false := by decide +kernel
  have state265 : go 4 (-4,11) (-3,4) 5 = false := by decide +kernel
  have state266 : go 5 (-4,12) (-4,11) 22 = false := by
    change ((children 4 (-4,12) (-4,11) 22).any (fun r => go 4 (-4,11) r.1 r.2)) = false
    rw [show children 4 (-4,12) (-4,11) 22 = [((-3,8),21), ((-3,7),17), ((-2,4),16), ((-3,6),13), ((-3,5),9), ((-2,2),8), ((-3,4),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state165, state167, state261, state262, state263, state264, state265, Bool.or_self]
  have state267 : go 5 (-4,12) (-3,8) 22 = false := by decide +kernel
  have state268 : go 5 (-4,12) (-5,13) 18 = false := by decide +kernel
  have state269 : go 5 (-4,12) (-3,7) 18 = false := by decide +kernel
  have state270 : go 5 (-4,12) (-6,15) 14 = false := by decide +kernel
  have state271 : go 5 (-4,12) (-5,12) 14 = false := by decide +kernel
  have state272 : go 5 (-4,12) (-7,17) 10 = false := by decide +kernel
  have state273 : go 5 (-4,12) (-8,19) 6 = false := by decide +kernel
  have state274 : go 5 (-4,12) (-7,16) 6 = false := by decide +kernel
  have state275 : go 5 (-4,12) (-6,13) 6 = false := by decide +kernel
  have state276 : go 6 (-3,10) (-4,12) 26 = false := by
    change ((children 5 (-3,10) (-4,12) 26).any (fun r => go 5 (-4,12) r.1 r.2)) = false
    rw [show children 5 (-3,10) (-4,12) 26 = [((-4,11),22), ((-3,8),22), ((-5,13),18), ((-3,7),18), ((-6,15),14), ((-5,12),14), ((-7,17),10), ((-8,19),6), ((-7,16),6), ((-6,13),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state266, state267, state268, state269, state270, state271, state272, state273, state274, state275, Bool.or_self]
  have state277 : go 6 (-3,10) (-7,19) 17 = false := by decide +kernel
  have state278 : go 6 (-3,10) (-8,21) 13 = false := by decide +kernel
  have state279 : go 6 (-3,10) (-10,26) 8 = false := by decide +kernel
  have state280 : go 7 (0,3) (-3,10) 30 = false := by
    change ((children 6 (0,3) (-3,10) 30).any (fun r => go 6 (-3,10) r.1 r.2)) = false
    rw [show children 6 (0,3) (-3,10) 30 = [((-3,9),27), ((-4,12),26), ((-7,19),17), ((-8,21),13), ((-10,26),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state260, state276, state277, state278, state279, Bool.or_self]
  have state281 : go 7 (0,3) (-4,14) 27 = false := by decide +kernel
  have state282 : go 7 (0,3) (-5,17) 24 = false := by decide +kernel
  have state283 : go 7 (0,3) (-5,16) 24 = false := by decide +kernel
  have state284 : go 6 (-5,15) (-6,17) 19 = false := by decide +kernel
  have state285 : go 6 (-5,15) (-8,22) 14 = false := by decide +kernel
  have state286 : go 6 (-5,15) (-9,24) 9 = false := by decide +kernel
  have state287 : go 7 (0,3) (-5,15) 24 = false := by
    change ((children 6 (0,3) (-5,15) 24).any (fun r => go 6 (-5,15) r.1 r.2)) = false
    rw [show children 6 (0,3) (-5,15) 24 = [((-6,17),19), ((-8,22),14), ((-9,24),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state284, state285, state286, Bool.or_self]
  have state288 : go 7 (0,3) (-6,20) 21 = false := by decide +kernel
  have state289 : go 7 (0,3) (-7,23) 18 = false := by decide +kernel
  have state290 : go 7 (0,3) (-7,22) 18 = false := by decide +kernel
  have state291 : go 7 (0,3) (-8,26) 15 = false := by decide +kernel
  have state292 : go 7 (0,3) (-8,24) 15 = false := by decide +kernel
  have state293 : go 7 (0,3) (-9,29) 12 = false := by decide +kernel
  have state294 : go 7 (0,3) (-9,28) 12 = false := by decide +kernel
  have state295 : go 7 (0,3) (-10,32) 9 = false := by decide +kernel
  have state296 : go 8 (1,0) (0,3) 39 = false := by
    change ((children 7 (1,0) (0,3) 39).any (fun r => go 7 (0,3) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,3) 39 = [((-1,5),36), ((-1,4),36), ((-2,8),33), ((-2,6),33), ((-3,11),30), ((-3,10),30), ((-4,14),27), ((-5,17),24), ((-5,16),24), ((-5,15),24), ((-6,20),21), ((-7,23),18), ((-7,22),18), ((-8,26),15), ((-8,24),15), ((-9,29),12), ((-9,28),12), ((-10,32),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state102, state154, state197, state230, state254, state280, state281, state282, state283, state287, state288, state289, state290, state291, state292, state293, state294, state295, Bool.or_self]
  exact state296

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_4 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 4
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,7) (-1,6) 33 = false := by decide +kernel
  have state1 : go 5 (-2,9) (-1,4) 28 = false := by decide +kernel
  have state2 : go 5 (-2,9) (-2,8) 27 = false := by decide +kernel
  have state3 : go 5 (-2,9) (-1,3) 26 = false := by decide +kernel
  have state4 : go 4 (-3,10) (-2,6) 20 = false := by decide +kernel
  have state5 : go 4 (-3,10) (-3,9) 19 = false := by decide +kernel
  have state6 : go 4 (-3,10) (-2,5) 17 = false := by decide +kernel
  have state7 : go 4 (-3,10) (-4,10) 12 = false := by decide +kernel
  have state8 : go 4 (-3,10) (-4,9) 9 = false := by decide +kernel
  have state9 : go 4 (-3,10) (-5,11) 5 = false := by decide +kernel
  have state10 : go 5 (-2,9) (-3,10) 22 = false := by
    change ((children 4 (-2,9) (-3,10) 22).any (fun r => go 4 (-3,10) r.1 r.2)) = false
    rw [show children 4 (-2,9) (-3,10) 22 = [((-2,6),20), ((-3,9),19), ((-2,5),17), ((-4,10),12), ((-4,9),9), ((-5,11),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state4, state5, state6, state7, state8, state9, Bool.or_self]
  have state11 : go 4 (-3,9) (-3,8) 17 = false := by decide +kernel
  have state12 : go 4 (-3,9) (-2,5) 17 = false := by decide +kernel
  have state13 : go 4 (-3,9) (-4,8) 8 = false := by decide +kernel
  have state14 : go 4 (-3,9) (-4,7) 5 = false := by decide +kernel
  have state15 : go 5 (-2,9) (-3,9) 20 = false := by
    change ((children 4 (-2,9) (-3,9) 20).any (fun r => go 4 (-3,9) r.1 r.2)) = false
    rw [show children 4 (-2,9) (-3,9) 20 = [((-3,8),17), ((-2,5),17), ((-4,8),8), ((-4,7),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state11, state12, state13, state14, Bool.or_self]
  have state16 : go 5 (-2,9) (-4,12) 17 = false := by decide +kernel
  have state17 : go 5 (-2,9) (-4,10) 13 = false := by decide +kernel
  have state18 : go 5 (-2,9) (-5,14) 12 = false := by decide +kernel
  have state19 : go 5 (-2,9) (-5,13) 10 = false := by decide +kernel
  have state20 : go 5 (-2,9) (-6,16) 7 = false := by decide +kernel
  have state21 : go 5 (-2,9) (-5,11) 6 = false := by decide +kernel
  have state22 : go 6 (-1,7) (-2,9) 29 = false := by
    change ((children 5 (-1,7) (-2,9) 29).any (fun r => go 5 (-2,9) r.1 r.2)) = false
    rw [show children 5 (-1,7) (-2,9) 29 = [((-1,4),28), ((-2,8),27), ((-1,3),26), ((-3,10),22), ((-3,9),20), ((-4,12),17), ((-4,10),13), ((-5,14),12), ((-5,13),10), ((-6,16),7), ((-5,11),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state3, state10, state15, state16, state17, state18, state19, state20, state21, Bool.or_self]
  have state23 : go 5 (-2,8) (-2,7) 26 = false := by decide +kernel
  have state24 : go 5 (-2,8) (-1,3) 26 = false := by decide +kernel
  have state25 : go 4 (-3,8) (-2,5) 19 = false := by decide +kernel
  have state26 : go 4 (-3,8) (-3,7) 17 = false := by decide +kernel
  have state27 : go 4 (-3,8) (-2,4) 16 = false := by decide +kernel
  have state28 : go 4 (-3,8) (-4,7) 9 = false := by decide +kernel
  have state29 : go 4 (-3,8) (-4,6) 6 = false := by decide +kernel
  have state30 : go 5 (-2,8) (-3,8) 20 = false := by
    change ((children 4 (-2,8) (-3,8) 20).any (fun r => go 4 (-3,8) r.1 r.2)) = false
    rw [show children 4 (-2,8) (-3,8) 20 = [((-2,5),19), ((-3,7),17), ((-2,4),16), ((-4,7),9), ((-4,6),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state25, state26, state27, state28, state29, Bool.or_self]
  have state31 : go 5 (-2,8) (-3,7) 18 = false := by decide +kernel
  have state32 : go 5 (-2,8) (-4,9) 14 = false := by decide +kernel
  have state33 : go 5 (-2,8) (-4,7) 10 = false := by decide +kernel
  have state34 : go 5 (-2,8) (-5,10) 8 = false := by decide +kernel
  have state35 : go 5 (-2,8) (-5,9) 6 = false := by decide +kernel
  have state36 : go 6 (-1,7) (-2,8) 28 = false := by
    change ((children 5 (-1,7) (-2,8) 28).any (fun r => go 5 (-2,8) r.1 r.2)) = false
    rw [show children 5 (-1,7) (-2,8) 28 = [((-2,7),26), ((-1,3),26), ((-3,8),20), ((-3,7),18), ((-4,9),14), ((-4,7),10), ((-5,10),8), ((-5,9),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state23, state24, state30, state31, state32, state33, state34, state35, Bool.or_self]
  have state37 : go 4 (-3,11) (-2,7) 21 = false := by decide +kernel
  have state38 : go 4 (-3,11) (-2,6) 18 = false := by decide +kernel
  have state39 : go 4 (-3,11) (-1,2) 17 = false := by decide +kernel
  have state40 : go 4 (-3,11) (-2,5) 15 = false := by decide +kernel
  have state41 : go 4 (-3,11) (-2,4) 12 = false := by decide +kernel
  have state42 : go 4 (-3,11) (-2,3) 9 = false := by decide +kernel
  have state43 : go 4 (-3,11) (-2,2) 6 = false := by decide +kernel
  have state44 : go 5 (-3,12) (-3,11) 22 = false := by
    change ((children 4 (-3,12) (-3,11) 22).any (fun r => go 4 (-3,11) r.1 r.2)) = false
    rw [show children 4 (-3,12) (-3,11) 22 = [((-2,7),21), ((-2,6),18), ((-1,2),17), ((-2,5),15), ((-2,4),12), ((-2,3),9), ((-2,2),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state37, state38, state39, state40, state41, state42, state43, Bool.or_self]
  have state45 : go 4 (-4,14) (-3,10) 17 = false := by decide +kernel
  have state46 : go 4 (-4,14) (-4,13) 15 = false := by decide +kernel
  have state47 : go 4 (-4,14) (-3,9) 13 = false := by decide +kernel
  have state48 : go 4 (-4,14) (-5,15) 9 = false := by decide +kernel
  have state49 : go 4 (-4,14) (-3,8) 9 = false := by decide +kernel
  have state50 : go 4 (-4,14) (-5,14) 5 = false := by decide +kernel
  have state51 : go 5 (-3,12) (-4,14) 19 = false := by
    change ((children 4 (-3,12) (-4,14) 19).any (fun r => go 4 (-4,14) r.1 r.2)) = false
    rw [show children 4 (-3,12) (-4,14) 19 = [((-3,10),17), ((-4,13),15), ((-3,9),13), ((-5,15),9), ((-3,8),9), ((-5,14),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state45, state46, state47, state48, state49, state50, Bool.or_self]
  have state52 : go 5 (-3,12) (-4,13) 16 = false := by decide +kernel
  have state53 : go 5 (-3,12) (-6,19) 10 = false := by decide +kernel
  have state54 : go 5 (-3,12) (-5,15) 10 = false := by decide +kernel
  have state55 : go 6 (-1,7) (-3,12) 25 = false := by
    change ((children 5 (-1,7) (-3,12) 25).any (fun r => go 5 (-3,12) r.1 r.2)) = false
    rw [show children 5 (-1,7) (-3,12) 25 = [((-3,11),22), ((-4,14),19), ((-4,13),16), ((-6,19),10), ((-5,15),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state44, state51, state52, state53, state54, Bool.or_self]
  have state56 : go 5 (-3,10) (-3,9) 20 = false := by decide +kernel
  have state57 : go 5 (-3,10) (-4,11) 16 = false := by decide +kernel
  have state58 : go 5 (-3,10) (-4,10) 13 = false := by decide +kernel
  have state59 : go 5 (-3,10) (-5,11) 6 = false := by decide +kernel
  have state60 : go 5 (-3,10) (-6,14) 5 = false := by decide +kernel
  have state61 : go 6 (-1,7) (-3,10) 23 = false := by
    change ((children 5 (-1,7) (-3,10) 23).any (fun r => go 5 (-3,10) r.1 r.2)) = false
    rw [show children 5 (-1,7) (-3,10) 23 = [((-3,9),20), ((-4,11),16), ((-4,10),13), ((-5,11),6), ((-6,14),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state56, state57, state58, state59, state60, Bool.or_self]
  have state62 : go 6 (-1,7) (-4,15) 21 = false := by decide +kernel
  have state63 : go 5 (-4,14) (-4,13) 16 = false := by decide +kernel
  have state64 : go 5 (-4,14) (-5,16) 14 = false := by decide +kernel
  have state65 : go 5 (-4,14) (-5,15) 10 = false := by decide +kernel
  have state66 : go 6 (-1,7) (-4,14) 20 = false := by
    change ((children 5 (-1,7) (-4,14) 20).any (fun r => go 5 (-4,14) r.1 r.2)) = false
    rw [show children 5 (-1,7) (-4,14) 20 = [((-4,13),16), ((-5,16),14), ((-5,15),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state63, state64, state65, Bool.or_self]
  have state67 : go 6 (-1,7) (-4,12) 18 = false := by decide +kernel
  have state68 : go 6 (-1,7) (-5,18) 17 = false := by decide +kernel
  have state69 : go 6 (-1,7) (-6,21) 13 = false := by decide +kernel
  have state70 : go 6 (-1,7) (-6,20) 12 = false := by decide +kernel
  have state71 : go 6 (-1,7) (-6,19) 11 = false := by decide +kernel
  have state72 : go 6 (-1,7) (-7,24) 9 = false := by decide +kernel
  have state73 : go 7 (0,4) (-1,7) 34 = false := by
    change ((children 6 (0,4) (-1,7) 34).any (fun r => go 6 (-1,7) r.1 r.2)) = false
    rw [show children 6 (0,4) (-1,7) 34 = [((-1,6),33), ((-2,9),29), ((-2,8),28), ((-3,12),25), ((-3,10),23), ((-4,15),21), ((-4,14),20), ((-4,12),18), ((-5,18),17), ((-6,21),13), ((-6,20),12), ((-6,19),11), ((-7,24),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state22, state36, state55, state61, state62, state66, state67, state68, state69, state70, state71, state72, Bool.or_self]
  have state74 : go 6 (-1,6) (-1,5) 33 = false := by decide +kernel
  have state75 : go 5 (-2,7) (-1,3) 28 = false := by decide +kernel
  have state76 : go 5 (-2,7) (-2,6) 27 = false := by decide +kernel
  have state77 : go 5 (-2,7) (-1,2) 26 = false := by decide +kernel
  have state78 : go 4 (-3,7) (-2,4) 20 = false := by decide +kernel
  have state79 : go 4 (-3,7) (-3,6) 19 = false := by decide +kernel
  have state80 : go 4 (-3,7) (-2,3) 17 = false := by decide +kernel
  have state81 : go 4 (-3,7) (-4,6) 12 = false := by decide +kernel
  have state82 : go 4 (-3,7) (-4,5) 9 = false := by decide +kernel
  have state83 : go 4 (-3,7) (-5,6) 5 = false := by decide +kernel
  have state84 : go 5 (-2,7) (-3,7) 22 = false := by
    change ((children 4 (-2,7) (-3,7) 22).any (fun r => go 4 (-3,7) r.1 r.2)) = false
    rw [show children 4 (-2,7) (-3,7) 22 = [((-2,4),20), ((-3,6),19), ((-2,3),17), ((-4,6),12), ((-4,5),9), ((-5,6),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state78, state79, state80, state81, state82, state83, Bool.or_self]
  have state85 : go 4 (-3,6) (-3,5) 17 = false := by decide +kernel
  have state86 : go 4 (-3,6) (-2,3) 17 = false := by decide +kernel
  have state87 : go 4 (-3,6) (-4,4) 8 = false := by decide +kernel
  have state88 : go 4 (-3,6) (-4,3) 5 = false := by decide +kernel
  have state89 : go 5 (-2,7) (-3,6) 20 = false := by
    change ((children 4 (-2,7) (-3,6) 20).any (fun r => go 4 (-3,6) r.1 r.2)) = false
    rw [show children 4 (-2,7) (-3,6) 20 = [((-3,5),17), ((-2,3),17), ((-4,4),8), ((-4,3),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state85, state86, state87, state88, Bool.or_self]
  have state90 : go 5 (-2,7) (-4,8) 17 = false := by decide +kernel
  have state91 : go 5 (-2,7) (-4,6) 13 = false := by decide +kernel
  have state92 : go 5 (-2,7) (-5,9) 12 = false := by decide +kernel
  have state93 : go 5 (-2,7) (-5,8) 10 = false := by decide +kernel
  have state94 : go 5 (-2,7) (-6,10) 7 = false := by decide +kernel
  have state95 : go 5 (-2,7) (-5,6) 6 = false := by decide +kernel
  have state96 : go 6 (-1,6) (-2,7) 29 = false := by
    change ((children 5 (-1,6) (-2,7) 29).any (fun r => go 5 (-2,7) r.1 r.2)) = false
    rw [show children 5 (-1,6) (-2,7) 29 = [((-1,3),28), ((-2,6),27), ((-1,2),26), ((-3,7),22), ((-3,6),20), ((-4,8),17), ((-4,6),13), ((-5,9),12), ((-5,8),10), ((-6,10),7), ((-5,6),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state75, state76, state77, state84, state89, state90, state91, state92, state93, state94, state95, Bool.or_self]
  have state97 : go 5 (-2,6) (-2,5) 26 = false := by decide +kernel
  have state98 : go 5 (-2,6) (-1,2) 26 = false := by decide +kernel
  have state99 : go 4 (-3,5) (-2,3) 19 = false := by decide +kernel
  have state100 : go 4 (-3,5) (-3,4) 17 = false := by decide +kernel
  have state101 : go 4 (-3,5) (-2,2) 16 = false := by decide +kernel
  have state102 : go 4 (-3,5) (-4,3) 9 = false := by decide +kernel
  have state103 : go 4 (-3,5) (-4,2) 6 = false := by decide +kernel
  have state104 : go 5 (-2,6) (-3,5) 20 = false := by
    change ((children 4 (-2,6) (-3,5) 20).any (fun r => go 4 (-3,5) r.1 r.2)) = false
    rw [show children 4 (-2,6) (-3,5) 20 = [((-2,3),19), ((-3,4),17), ((-2,2),16), ((-4,3),9), ((-4,2),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state99, state100, state101, state102, state103, Bool.or_self]
  have state105 : go 5 (-2,6) (-3,4) 18 = false := by decide +kernel
  have state106 : go 5 (-2,6) (-4,5) 14 = false := by decide +kernel
  have state107 : go 5 (-2,6) (-4,3) 10 = false := by decide +kernel
  have state108 : go 5 (-2,6) (-5,5) 8 = false := by decide +kernel
  have state109 : go 5 (-2,6) (-5,4) 6 = false := by decide +kernel
  have state110 : go 6 (-1,6) (-2,6) 28 = false := by
    change ((children 5 (-1,6) (-2,6) 28).any (fun r => go 5 (-2,6) r.1 r.2)) = false
    rw [show children 5 (-1,6) (-2,6) 28 = [((-2,5),26), ((-1,2),26), ((-3,5),20), ((-3,4),18), ((-4,5),14), ((-4,3),10), ((-5,5),8), ((-5,4),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state97, state98, state104, state105, state106, state107, state108, state109, Bool.or_self]
  have state111 : go 4 (-3,8) (-2,5) 21 = false := by decide +kernel
  have state112 : go 4 (-3,8) (-2,4) 18 = false := by decide +kernel
  have state113 : go 4 (-3,8) (-1,1) 17 = false := by decide +kernel
  have state114 : go 4 (-3,8) (-2,3) 15 = false := by decide +kernel
  have state115 : go 4 (-3,8) (-2,2) 12 = false := by decide +kernel
  have state116 : go 4 (-3,8) (-2,1) 9 = false := by decide +kernel
  have state117 : go 5 (-3,9) (-3,8) 22 = false := by
    change ((children 4 (-3,9) (-3,8) 22).any (fun r => go 4 (-3,8) r.1 r.2)) = false
    rw [show children 4 (-3,9) (-3,8) 22 = [((-2,5),21), ((-2,4),18), ((-1,1),17), ((-2,3),15), ((-2,2),12), ((-2,1),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state111, state112, state113, state114, state115, state116, Bool.or_self]
  have state118 : go 4 (-4,10) (-3,7) 17 = false := by decide +kernel
  have state119 : go 4 (-4,10) (-4,9) 15 = false := by decide +kernel
  have state120 : go 4 (-4,10) (-3,6) 13 = false := by decide +kernel
  have state121 : go 4 (-4,10) (-5,10) 9 = false := by decide +kernel
  have state122 : go 4 (-4,10) (-3,5) 9 = false := by decide +kernel
  have state123 : go 4 (-4,10) (-5,9) 5 = false := by decide +kernel
  have state124 : go 5 (-3,9) (-4,10) 19 = false := by
    change ((children 4 (-3,9) (-4,10) 19).any (fun r => go 4 (-4,10) r.1 r.2)) = false
    rw [show children 4 (-3,9) (-4,10) 19 = [((-3,7),17), ((-4,9),15), ((-3,6),13), ((-5,10),9), ((-3,5),9), ((-5,9),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state118, state119, state120, state121, state122, state123, Bool.or_self]
  have state125 : go 5 (-3,9) (-4,9) 16 = false := by decide +kernel
  have state126 : go 5 (-3,9) (-6,13) 10 = false := by decide +kernel
  have state127 : go 5 (-3,9) (-5,10) 10 = false := by decide +kernel
  have state128 : go 6 (-1,6) (-3,9) 25 = false := by
    change ((children 5 (-1,6) (-3,9) 25).any (fun r => go 5 (-3,9) r.1 r.2)) = false
    rw [show children 5 (-1,6) (-3,9) 25 = [((-3,8),22), ((-4,10),19), ((-4,9),16), ((-6,13),10), ((-5,10),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state117, state124, state125, state126, state127, Bool.or_self]
  have state129 : go 5 (-3,7) (-3,6) 20 = false := by decide +kernel
  have state130 : go 5 (-3,7) (-4,7) 16 = false := by decide +kernel
  have state131 : go 5 (-3,7) (-4,6) 13 = false := by decide +kernel
  have state132 : go 5 (-3,7) (-5,6) 6 = false := by decide +kernel
  have state133 : go 5 (-3,7) (-6,8) 5 = false := by decide +kernel
  have state134 : go 6 (-1,6) (-3,7) 23 = false := by
    change ((children 5 (-1,6) (-3,7) 23).any (fun r => go 5 (-3,7) r.1 r.2)) = false
    rw [show children 5 (-1,6) (-3,7) 23 = [((-3,6),20), ((-4,7),16), ((-4,6),13), ((-5,6),6), ((-6,8),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state129, state130, state131, state132, state133, Bool.or_self]
  have state135 : go 6 (-1,6) (-4,11) 21 = false := by decide +kernel
  have state136 : go 5 (-4,10) (-4,9) 16 = false := by decide +kernel
  have state137 : go 5 (-4,10) (-5,11) 14 = false := by decide +kernel
  have state138 : go 5 (-4,10) (-5,10) 10 = false := by decide +kernel
  have state139 : go 6 (-1,6) (-4,10) 20 = false := by
    change ((children 5 (-1,6) (-4,10) 20).any (fun r => go 5 (-4,10) r.1 r.2)) = false
    rw [show children 5 (-1,6) (-4,10) 20 = [((-4,9),16), ((-5,11),14), ((-5,10),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state136, state137, state138, Bool.or_self]
  have state140 : go 6 (-1,6) (-4,8) 18 = false := by decide +kernel
  have state141 : go 6 (-1,6) (-5,13) 17 = false := by decide +kernel
  have state142 : go 6 (-1,6) (-6,15) 13 = false := by decide +kernel
  have state143 : go 6 (-1,6) (-6,14) 12 = false := by decide +kernel
  have state144 : go 6 (-1,6) (-6,13) 11 = false := by decide +kernel
  have state145 : go 6 (-1,6) (-7,17) 9 = false := by decide +kernel
  have state146 : go 7 (0,4) (-1,6) 34 = false := by
    change ((children 6 (0,4) (-1,6) 34).any (fun r => go 6 (-1,6) r.1 r.2)) = false
    rw [show children 6 (0,4) (-1,6) 34 = [((-1,5),33), ((-2,7),29), ((-2,6),28), ((-3,9),25), ((-3,7),23), ((-4,11),21), ((-4,10),20), ((-4,8),18), ((-5,13),17), ((-6,15),13), ((-6,14),12), ((-6,13),11), ((-7,17),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state74, state96, state110, state128, state134, state135, state139, state140, state141, state142, state143, state144, state145, Bool.or_self]
  have state147 : go 6 (-2,11) (-2,10) 28 = false := by decide +kernel
  have state148 : go 5 (-3,14) (-2,9) 24 = false := by decide +kernel
  have state149 : go 4 (-3,13) (-1,4) 21 = false := by decide +kernel
  have state150 : go 4 (-3,13) (-2,8) 20 = false := by decide +kernel
  have state151 : go 4 (-3,13) (-2,7) 17 = false := by decide +kernel
  have state152 : go 4 (-3,13) (-1,2) 15 = false := by decide +kernel
  have state153 : go 4 (-3,13) (-2,6) 14 = false := by decide +kernel
  have state154 : go 4 (-3,13) (-2,5) 11 = false := by decide +kernel
  have state155 : go 4 (-3,13) (-2,4) 8 = false := by decide +kernel
  have state156 : go 4 (-3,13) (-2,3) 5 = false := by decide +kernel
  have state157 : go 5 (-3,14) (-3,13) 22 = false := by
    change ((children 4 (-3,14) (-3,13) 22).any (fun r => go 4 (-3,13) r.1 r.2)) = false
    rw [show children 4 (-3,14) (-3,13) 22 = [((-1,4),21), ((-2,8),20), ((-2,7),17), ((-1,2),15), ((-2,6),14), ((-2,5),11), ((-2,4),8), ((-2,3),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state149, state150, state151, state152, state153, state154, state155, state156, Bool.or_self]
  have state158 : go 5 (-3,14) (-2,8) 21 = false := by decide +kernel
  have state159 : go 5 (-3,14) (-2,7) 18 = false := by decide +kernel
  have state160 : go 4 (-4,16) (-4,15) 13 = false := by decide +kernel
  have state161 : go 4 (-4,16) (-3,11) 13 = false := by decide +kernel
  have state162 : go 4 (-4,16) (-3,10) 9 = false := by decide +kernel
  have state163 : go 4 (-4,16) (-5,17) 5 = false := by decide +kernel
  have state164 : go 5 (-3,14) (-4,16) 17 = false := by
    change ((children 4 (-3,14) (-4,16) 17).any (fun r => go 4 (-4,16) r.1 r.2)) = false
    rw [show children 4 (-3,14) (-4,16) 17 = [((-4,15),13), ((-3,11),13), ((-3,10),9), ((-5,17),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state160, state161, state162, state163, Bool.or_self]
  have state165 : go 5 (-3,14) (-4,15) 14 = false := by decide +kernel
  have state166 : go 5 (-3,14) (-5,19) 12 = false := by decide +kernel
  have state167 : go 5 (-3,14) (-6,22) 7 = false := by decide +kernel
  have state168 : go 5 (-3,14) (-5,17) 6 = false := by decide +kernel
  have state169 : go 6 (-2,11) (-3,14) 25 = false := by
    change ((children 5 (-2,11) (-3,14) 25).any (fun r => go 5 (-3,14) r.1 r.2)) = false
    rw [show children 5 (-2,11) (-3,14) 25 = [((-2,9),24), ((-3,13),22), ((-2,8),21), ((-2,7),18), ((-4,16),17), ((-4,15),14), ((-5,19),12), ((-6,22),7), ((-5,17),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state148, state157, state158, state159, state164, state165, state166, state167, state168, Bool.or_self]
  have state170 : go 5 (-3,13) (-2,8) 21 = false := by decide +kernel
  have state171 : go 4 (-3,12) (-2,7) 17 = false := by decide +kernel
  have state172 : go 4 (-3,12) (-1,3) 17 = false := by decide +kernel
  have state173 : go 4 (-3,12) (-2,6) 14 = false := by decide +kernel
  have state174 : go 4 (-3,12) (-2,5) 11 = false := by decide +kernel
  have state175 : go 4 (-3,12) (-1,1) 11 = false := by decide +kernel
  have state176 : go 4 (-3,12) (-2,4) 8 = false := by decide +kernel
  have state177 : go 4 (-3,12) (-2,3) 5 = false := by decide +kernel
  have state178 : go 5 (-3,13) (-3,12) 20 = false := by
    change ((children 4 (-3,13) (-3,12) 20).any (fun r => go 4 (-3,12) r.1 r.2)) = false
    rw [show children 4 (-3,13) (-3,12) 20 = [((-2,7),17), ((-1,3),17), ((-2,6),14), ((-2,5),11), ((-1,1),11), ((-2,4),8), ((-2,3),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state171, state172, state173, state174, state175, state176, state177, Bool.or_self]
  have state179 : go 5 (-3,13) (-2,7) 18 = false := by decide +kernel
  have state180 : go 5 (-3,13) (-4,14) 13 = false := by decide +kernel
  have state181 : go 5 (-3,13) (-4,13) 10 = false := by decide +kernel
  have state182 : go 5 (-3,13) (-5,16) 6 = false := by decide +kernel
  have state183 : go 6 (-2,11) (-3,13) 23 = false := by
    change ((children 5 (-2,11) (-3,13) 23).any (fun r => go 5 (-3,13) r.1 r.2)) = false
    rw [show children 5 (-2,11) (-3,13) 23 = [((-2,8),21), ((-3,12),20), ((-2,7),18), ((-4,14),13), ((-4,13),10), ((-5,16),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state170, state178, state179, state180, state181, state182, Bool.or_self]
  have state184 : go 6 (-2,11) (-4,16) 18 = false := by decide +kernel
  have state185 : go 6 (-2,11) (-5,21) 17 = false := by decide +kernel
  have state186 : go 6 (-2,11) (-6,24) 12 = false := by decide +kernel
  have state187 : go 6 (-2,11) (-7,28) 9 = false := by decide +kernel
  have state188 : go 7 (0,4) (-2,11) 30 = false := by
    change ((children 6 (0,4) (-2,11) 30).any (fun r => go 6 (-2,11) r.1 r.2)) = false
    rw [show children 6 (0,4) (-2,11) 30 = [((-2,10),28), ((-3,14),25), ((-3,13),23), ((-4,16),18), ((-5,21),17), ((-6,24),12), ((-7,28),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state147, state169, state183, state184, state185, state186, state187, Bool.or_self]
  have state189 : go 6 (-2,9) (-2,8) 28 = false := by decide +kernel
  have state190 : go 5 (-3,11) (-2,7) 24 = false := by decide +kernel
  have state191 : go 4 (-3,10) (-1,3) 21 = false := by decide +kernel
  have state192 : go 4 (-3,10) (-1,1) 15 = false := by decide +kernel
  have state193 : go 4 (-3,10) (-2,4) 14 = false := by decide +kernel
  have state194 : go 4 (-3,10) (-2,3) 11 = false := by decide +kernel
  have state195 : go 4 (-3,10) (-2,2) 8 = false := by decide +kernel
  have state196 : go 4 (-3,10) (-2,1) 5 = false := by decide +kernel
  have state197 : go 5 (-3,11) (-3,10) 22 = false := by
    change ((children 4 (-3,11) (-3,10) 22).any (fun r => go 4 (-3,10) r.1 r.2)) = false
    rw [show children 4 (-3,11) (-3,10) 22 = [((-1,3),21), ((-2,6),20), ((-2,5),17), ((-1,1),15), ((-2,4),14), ((-2,3),11), ((-2,2),8), ((-2,1),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state191, state4, state6, state192, state193, state194, state195, state196, Bool.or_self]
  have state198 : go 5 (-3,11) (-2,6) 21 = false := by decide +kernel
  have state199 : go 5 (-3,11) (-2,5) 18 = false := by decide +kernel
  have state200 : go 4 (-4,12) (-4,11) 13 = false := by decide +kernel
  have state201 : go 4 (-4,12) (-3,8) 13 = false := by decide +kernel
  have state202 : go 4 (-4,12) (-3,7) 9 = false := by decide +kernel
  have state203 : go 4 (-4,12) (-5,12) 5 = false := by decide +kernel
  have state204 : go 5 (-3,11) (-4,12) 17 = false := by
    change ((children 4 (-3,11) (-4,12) 17).any (fun r => go 4 (-4,12) r.1 r.2)) = false
    rw [show children 4 (-3,11) (-4,12) 17 = [((-4,11),13), ((-3,8),13), ((-3,7),9), ((-5,12),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state200, state201, state202, state203, Bool.or_self]
  have state205 : go 5 (-3,11) (-4,11) 14 = false := by decide +kernel
  have state206 : go 5 (-3,11) (-5,14) 12 = false := by decide +kernel
  have state207 : go 5 (-3,11) (-6,16) 7 = false := by decide +kernel
  have state208 : go 5 (-3,11) (-5,12) 6 = false := by decide +kernel
  have state209 : go 6 (-2,9) (-3,11) 25 = false := by
    change ((children 5 (-2,9) (-3,11) 25).any (fun r => go 5 (-3,11) r.1 r.2)) = false
    rw [show children 5 (-2,9) (-3,11) 25 = [((-2,7),24), ((-3,10),22), ((-2,6),21), ((-2,5),18), ((-4,12),17), ((-4,11),14), ((-5,14),12), ((-6,16),7), ((-5,12),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state190, state197, state198, state199, state204, state205, state206, state207, state208, Bool.or_self]
  have state210 : go 5 (-3,10) (-2,6) 21 = false := by decide +kernel
  have state211 : go 5 (-3,10) (-2,5) 18 = false := by decide +kernel
  have state212 : go 5 (-3,10) (-4,9) 10 = false := by decide +kernel
  have state213 : go 6 (-2,9) (-3,10) 23 = false := by
    change ((children 5 (-2,9) (-3,10) 23).any (fun r => go 5 (-3,10) r.1 r.2)) = false
    rw [show children 5 (-2,9) (-3,10) 23 = [((-2,6),21), ((-3,9),20), ((-2,5),18), ((-4,10),13), ((-4,9),10), ((-5,11),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state210, state56, state211, state58, state212, state59, Bool.or_self]
  have state214 : go 6 (-2,9) (-4,12) 18 = false := by decide +kernel
  have state215 : go 6 (-2,9) (-5,16) 17 = false := by decide +kernel
  have state216 : go 6 (-2,9) (-6,18) 12 = false := by decide +kernel
  have state217 : go 6 (-2,9) (-7,21) 9 = false := by decide +kernel
  have state218 : go 7 (0,4) (-2,9) 30 = false := by
    change ((children 6 (0,4) (-2,9) 30).any (fun r => go 6 (-2,9) r.1 r.2)) = false
    rw [show children 6 (0,4) (-2,9) 30 = [((-2,8),28), ((-3,11),25), ((-3,10),23), ((-4,12),18), ((-5,16),17), ((-6,18),12), ((-7,21),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state189, state209, state213, state214, state215, state216, state217, Bool.or_self]
  have state219 : go 5 (-4,18) (-3,13) 18 = false := by decide +kernel
  have state220 : go 5 (-4,18) (-4,17) 16 = false := by decide +kernel
  have state221 : go 5 (-4,18) (-3,12) 14 = false := by decide +kernel
  have state222 : go 5 (-4,18) (-5,20) 10 = false := by decide +kernel
  have state223 : go 5 (-4,18) (-3,11) 10 = false := by decide +kernel
  have state224 : go 5 (-4,18) (-5,19) 6 = false := by decide +kernel
  have state225 : go 6 (-3,15) (-4,18) 20 = false := by
    change ((children 5 (-3,15) (-4,18) 20).any (fun r => go 5 (-4,18) r.1 r.2)) = false
    rw [show children 5 (-3,15) (-4,18) 20 = [((-3,13),18), ((-4,17),16), ((-3,12),14), ((-5,20),10), ((-3,11),10), ((-5,19),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state219, state220, state221, state222, state223, state224, Bool.or_self]
  have state226 : go 6 (-3,15) (-5,22) 17 = false := by decide +kernel
  have state227 : go 6 (-3,15) (-6,25) 11 = false := by decide +kernel
  have state228 : go 7 (0,4) (-3,15) 26 = false := by
    change ((children 6 (0,4) (-3,15) 26).any (fun r => go 6 (-3,15) r.1 r.2)) = false
    rw [show children 6 (0,4) (-3,15) 26 = [((-4,18),20), ((-5,22),17), ((-6,25),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state225, state226, state227, Bool.or_self]
  have state229 : go 5 (-3,13) (-1,4) 22 = false := by decide +kernel
  have state230 : go 5 (-3,13) (-1,2) 16 = false := by decide +kernel
  have state231 : go 5 (-3,13) (-2,6) 15 = false := by decide +kernel
  have state232 : go 5 (-3,13) (-2,5) 12 = false := by decide +kernel
  have state233 : go 5 (-3,13) (-2,4) 9 = false := by decide +kernel
  have state234 : go 5 (-3,13) (-2,3) 6 = false := by decide +kernel
  have state235 : go 6 (-3,14) (-3,13) 23 = false := by
    change ((children 5 (-3,14) (-3,13) 23).any (fun r => go 5 (-3,13) r.1 r.2)) = false
    rw [show children 5 (-3,14) (-3,13) 23 = [((-1,4),22), ((-2,8),21), ((-2,7),18), ((-1,2),16), ((-2,6),15), ((-2,5),12), ((-2,4),9), ((-2,3),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state229, state170, state179, state230, state231, state232, state233, state234, Bool.or_self]
  have state236 : go 5 (-4,17) (-3,12) 18 = false := by decide +kernel
  have state237 : go 5 (-4,17) (-4,16) 17 = false := by decide +kernel
  have state238 : go 5 (-4,17) (-3,11) 14 = false := by decide +kernel
  have state239 : go 5 (-4,17) (-5,19) 12 = false := by decide +kernel
  have state240 : go 5 (-4,17) (-3,10) 10 = false := by decide +kernel
  have state241 : go 5 (-4,17) (-5,18) 8 = false := by decide +kernel
  have state242 : go 5 (-4,17) (-6,22) 7 = false := by decide +kernel
  have state243 : go 6 (-3,14) (-4,17) 21 = false := by
    change ((children 5 (-3,14) (-4,17) 21).any (fun r => go 5 (-4,17) r.1 r.2)) = false
    rw [show children 5 (-3,14) (-4,17) 21 = [((-3,12),18), ((-4,16),17), ((-3,11),14), ((-5,19),12), ((-3,10),10), ((-5,18),8), ((-6,22),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state236, state237, state238, state239, state240, state241, state242, Bool.or_self]
  have state244 : go 5 (-4,16) (-4,15) 14 = false := by decide +kernel
  have state245 : go 5 (-4,16) (-3,11) 14 = false := by decide +kernel
  have state246 : go 5 (-4,16) (-3,10) 10 = false := by decide +kernel
  have state247 : go 5 (-4,16) (-5,17) 6 = false := by decide +kernel
  have state248 : go 6 (-3,14) (-4,16) 18 = false := by
    change ((children 5 (-3,14) (-4,16) 18).any (fun r => go 5 (-4,16) r.1 r.2)) = false
    rw [show children 5 (-3,14) (-4,16) 18 = [((-4,15),14), ((-3,11),14), ((-3,10),10), ((-5,17),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state244, state245, state246, state247, Bool.or_self]
  have state249 : go 6 (-3,14) (-7,27) 9 = false := by decide +kernel
  have state250 : go 7 (0,4) (-3,14) 26 = false := by
    change ((children 6 (0,4) (-3,14) 26).any (fun r => go 6 (-3,14) r.1 r.2)) = false
    rw [show children 6 (0,4) (-3,14) 26 = [((-3,13),23), ((-4,17),21), ((-4,16),18), ((-7,27),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state235, state243, state248, state249, Bool.or_self]
  have state251 : go 5 (-4,14) (-3,10) 18 = false := by decide +kernel
  have state252 : go 5 (-4,14) (-3,9) 14 = false := by decide +kernel
  have state253 : go 5 (-4,14) (-3,8) 10 = false := by decide +kernel
  have state254 : go 5 (-4,14) (-5,14) 6 = false := by decide +kernel
  have state255 : go 6 (-3,12) (-4,14) 20 = false := by
    change ((children 5 (-3,12) (-4,14) 20).any (fun r => go 5 (-4,14) r.1 r.2)) = false
    rw [show children 5 (-3,12) (-4,14) 20 = [((-3,10),18), ((-4,13),16), ((-3,9),14), ((-5,15),10), ((-3,8),10), ((-5,14),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state251, state63, state252, state65, state253, state254, Bool.or_self]
  have state256 : go 6 (-3,12) (-5,17) 17 = false := by decide +kernel
  have state257 : go 6 (-3,12) (-6,19) 11 = false := by decide +kernel
  have state258 : go 7 (0,4) (-3,12) 26 = false := by
    change ((children 6 (0,4) (-3,12) 26).any (fun r => go 6 (-3,12) r.1 r.2)) = false
    rw [show children 6 (0,4) (-3,12) 26 = [((-4,14),20), ((-5,17),17), ((-6,19),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state255, state256, state257, Bool.or_self]
  have state259 : go 7 (0,4) (-4,19) 22 = false := by decide +kernel
  have state260 : go 7 (0,4) (-5,23) 18 = false := by decide +kernel
  have state261 : go 7 (0,4) (-5,22) 18 = false := by decide +kernel
  have state262 : go 7 (0,4) (-5,21) 18 = false := by decide +kernel
  have state263 : go 7 (0,4) (-6,27) 14 = false := by decide +kernel
  have state264 : go 7 (0,4) (-7,31) 10 = false := by decide +kernel
  have state265 : go 7 (0,4) (-7,30) 10 = false := by decide +kernel
  have state266 : go 7 (0,4) (-7,28) 10 = false := by decide +kernel
  have state267 : go 8 (1,0) (0,4) 38 = false := by
    change ((children 7 (1,0) (0,4) 38).any (fun r => go 7 (0,4) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,4) 38 = [((-1,7),34), ((-1,6),34), ((-2,11),30), ((-2,9),30), ((-3,15),26), ((-3,14),26), ((-3,12),26), ((-4,19),22), ((-5,23),18), ((-5,22),18), ((-5,21),18), ((-6,27),14), ((-7,31),10), ((-7,30),10), ((-7,28),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state73, state146, state188, state218, state228, state250, state258, state259, state260, state261, state262, state263, state264, state265, state266, Bool.or_self]
  exact state267

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_5 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 5
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,9) (-1,8) 31 = false := by decide +kernel
  have state1 : go 4 (-2,11) (-1,5) 23 = false := by decide +kernel
  have state2 : go 4 (-2,11) (-1,4) 21 = false := by decide +kernel
  have state3 : go 4 (-2,11) (-1,3) 19 = false := by decide +kernel
  have state4 : go 4 (-2,11) (-1,2) 17 = false := by decide +kernel
  have state5 : go 4 (-2,11) (-1,1) 15 = false := by decide +kernel
  have state6 : go 5 (-2,12) (-2,11) 24 = false := by
    change ((children 4 (-2,12) (-2,11) 24).any (fun r => go 4 (-2,11) r.1 r.2)) = false
    rw [show children 4 (-2,12) (-2,11) 24 = [((-1,5),23), ((-1,4),21), ((-1,3),19), ((-1,2),17), ((-1,1),15)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state3, state4, state5, Bool.or_self]
  have state7 : go 5 (-2,12) (-1,5) 24 = false := by decide +kernel
  have state8 : go 5 (-2,12) (-1,4) 22 = false := by decide +kernel
  have state9 : go 4 (-3,14) (-2,9) 17 = false := by decide +kernel
  have state10 : go 4 (-3,14) (-3,13) 15 = false := by decide +kernel
  have state11 : go 4 (-3,14) (-2,8) 14 = false := by decide +kernel
  have state12 : go 4 (-3,14) (-2,7) 11 = false := by decide +kernel
  have state13 : go 4 (-3,14) (-4,15) 7 = false := by decide +kernel
  have state14 : go 4 (-3,14) (-4,14) 4 = false := by decide +kernel
  have state15 : go 5 (-2,12) (-3,14) 18 = false := by
    change ((children 4 (-2,12) (-3,14) 18).any (fun r => go 4 (-3,14) r.1 r.2)) = false
    rw [show children 4 (-2,12) (-3,14) 18 = [((-2,9),17), ((-3,13),15), ((-2,8),14), ((-2,7),11), ((-4,15),7), ((-4,14),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state9, state10, state11, state12, state13, state14, Bool.or_self]
  have state16 : go 4 (-3,13) (-2,8) 14 = false := by decide +kernel
  have state17 : go 4 (-3,13) (-3,12) 13 = false := by decide +kernel
  have state18 : go 4 (-3,13) (-2,7) 11 = false := by decide +kernel
  have state19 : go 5 (-2,12) (-3,13) 16 = false := by
    change ((children 4 (-2,12) (-3,13) 16).any (fun r => go 4 (-3,13) r.1 r.2)) = false
    rw [show children 4 (-2,12) (-3,13) 16 = [((-2,8),14), ((-3,12),13), ((-2,7),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state16, state17, state18, Bool.or_self]
  have state20 : go 5 (-2,12) (-4,17) 12 = false := by decide +kernel
  have state21 : go 5 (-2,12) (-4,15) 8 = false := by decide +kernel
  have state22 : go 5 (-2,12) (-5,20) 6 = false := by decide +kernel
  have state23 : go 6 (-1,9) (-2,12) 26 = false := by
    change ((children 5 (-1,9) (-2,12) 26).any (fun r => go 5 (-2,12) r.1 r.2)) = false
    rw [show children 5 (-1,9) (-2,12) 26 = [((-2,11),24), ((-1,5),24), ((-1,4),22), ((-3,14),18), ((-3,13),16), ((-4,17),12), ((-4,15),8), ((-5,20),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state6, state7, state8, state15, state19, state20, state21, state22, Bool.or_self]
  have state24 : go 5 (-2,11) (-1,5) 24 = false := by decide +kernel
  have state25 : go 5 (-2,11) (-2,10) 23 = false := by decide +kernel
  have state26 : go 5 (-2,11) (-1,4) 22 = false := by decide +kernel
  have state27 : go 4 (-3,12) (-3,11) 13 = false := by decide +kernel
  have state28 : go 4 (-3,12) (-2,7) 13 = false := by decide +kernel
  have state29 : go 4 (-3,12) (-2,6) 10 = false := by decide +kernel
  have state30 : go 4 (-3,12) (-4,12) 4 = false := by decide +kernel
  have state31 : go 5 (-2,11) (-3,12) 16 = false := by
    change ((children 4 (-2,11) (-3,12) 16).any (fun r => go 4 (-3,12) r.1 r.2)) = false
    rw [show children 4 (-2,11) (-3,12) 16 = [((-3,11),13), ((-2,7),13), ((-2,6),10), ((-4,12),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state27, state28, state29, state30, Bool.or_self]
  have state32 : go 5 (-2,11) (-3,11) 14 = false := by decide +kernel
  have state33 : go 5 (-2,11) (-4,14) 9 = false := by decide +kernel
  have state34 : go 5 (-2,11) (-4,12) 5 = false := by decide +kernel
  have state35 : go 6 (-1,9) (-2,11) 25 = false := by
    change ((children 5 (-1,9) (-2,11) 25).any (fun r => go 5 (-2,11) r.1 r.2)) = false
    rw [show children 5 (-1,9) (-2,11) 25 = [((-1,5),24), ((-2,10),23), ((-1,4),22), ((-3,12),16), ((-3,11),14), ((-4,14),9), ((-4,12),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state24, state25, state26, state31, state32, state33, state34, Bool.or_self]
  have state36 : go 4 (-3,15) (-2,9) 15 = false := by decide +kernel
  have state37 : go 4 (-3,15) (-1,4) 15 = false := by decide +kernel
  have state38 : go 4 (-3,15) (-2,8) 12 = false := by decide +kernel
  have state39 : go 4 (-3,15) (-2,7) 9 = false := by decide +kernel
  have state40 : go 4 (-3,15) (-1,2) 9 = false := by decide +kernel
  have state41 : go 4 (-3,15) (-2,6) 6 = false := by decide +kernel
  have state42 : go 5 (-3,16) (-3,15) 18 = false := by
    change ((children 4 (-3,16) (-3,15) 18).any (fun r => go 4 (-3,15) r.1 r.2)) = false
    rw [show children 4 (-3,16) (-3,15) 18 = [((-2,9),15), ((-1,4),15), ((-2,8),12), ((-2,7),9), ((-1,2),9), ((-2,6),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state36, state37, state38, state39, state40, state41, Bool.or_self]
  have state43 : go 5 (-3,16) (-4,19) 14 = false := by decide +kernel
  have state44 : go 5 (-3,16) (-4,18) 11 = false := by decide +kernel
  have state45 : go 6 (-1,9) (-3,16) 21 = false := by
    change ((children 5 (-1,9) (-3,16) 21).any (fun r => go 5 (-3,16) r.1 r.2)) = false
    rw [show children 5 (-1,9) (-3,16) 21 = [((-3,15),18), ((-4,19),14), ((-4,18),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state42, state43, state44, Bool.or_self]
  have state46 : go 5 (-3,14) (-3,13) 16 = false := by decide +kernel
  have state47 : go 5 (-3,14) (-4,16) 11 = false := by decide +kernel
  have state48 : go 5 (-3,14) (-4,15) 8 = false := by decide +kernel
  have state49 : go 6 (-1,9) (-3,14) 19 = false := by
    change ((children 5 (-1,9) (-3,14) 19).any (fun r => go 5 (-3,14) r.1 r.2)) = false
    rw [show children 5 (-1,9) (-3,14) 19 = [((-3,13),16), ((-4,16),11), ((-4,15),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state46, state47, state48, Bool.or_self]
  have state50 : go 6 (-1,9) (-4,20) 16 = false := by decide +kernel
  have state51 : go 6 (-1,9) (-4,19) 15 = false := by decide +kernel
  have state52 : go 6 (-1,9) (-4,17) 13 = false := by decide +kernel
  have state53 : go 6 (-1,9) (-5,24) 11 = false := by decide +kernel
  have state54 : go 6 (-1,9) (-5,20) 7 = false := by decide +kernel
  have state55 : go 6 (-1,9) (-6,28) 6 = false := by decide +kernel
  have state56 : go 7 (0,5) (-1,9) 32 = false := by
    change ((children 6 (0,5) (-1,9) 32).any (fun r => go 6 (-1,9) r.1 r.2)) = false
    rw [show children 6 (0,5) (-1,9) 32 = [((-1,8),31), ((-2,12),26), ((-2,11),25), ((-3,16),21), ((-3,14),19), ((-4,20),16), ((-4,19),15), ((-4,17),13), ((-5,24),11), ((-5,20),7), ((-6,28),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state23, state35, state45, state49, state50, state51, state52, state53, state54, state55, Bool.or_self]
  have state57 : go 6 (-1,8) (-1,7) 31 = false := by decide +kernel
  have state58 : go 4 (-2,9) (-1,4) 23 = false := by decide +kernel
  have state59 : go 4 (-2,9) (-1,3) 21 = false := by decide +kernel
  have state60 : go 4 (-2,9) (-1,2) 19 = false := by decide +kernel
  have state61 : go 4 (-2,9) (-1,1) 17 = false := by decide +kernel
  have state62 : go 5 (-2,10) (-2,9) 24 = false := by
    change ((children 4 (-2,10) (-2,9) 24).any (fun r => go 4 (-2,9) r.1 r.2)) = false
    rw [show children 4 (-2,10) (-2,9) 24 = [((-1,4),23), ((-1,3),21), ((-1,2),19), ((-1,1),17)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state58, state59, state60, state61, Bool.or_self]
  have state63 : go 5 (-2,10) (-1,4) 24 = false := by decide +kernel
  have state64 : go 5 (-2,10) (-1,3) 22 = false := by decide +kernel
  have state65 : go 4 (-3,11) (-2,7) 17 = false := by decide +kernel
  have state66 : go 4 (-3,11) (-3,10) 15 = false := by decide +kernel
  have state67 : go 4 (-3,11) (-2,6) 14 = false := by decide +kernel
  have state68 : go 4 (-3,11) (-2,5) 11 = false := by decide +kernel
  have state69 : go 4 (-3,11) (-4,11) 7 = false := by decide +kernel
  have state70 : go 4 (-3,11) (-4,10) 4 = false := by decide +kernel
  have state71 : go 5 (-2,10) (-3,11) 18 = false := by
    change ((children 4 (-2,10) (-3,11) 18).any (fun r => go 4 (-3,11) r.1 r.2)) = false
    rw [show children 4 (-2,10) (-3,11) 18 = [((-2,7),17), ((-3,10),15), ((-2,6),14), ((-2,5),11), ((-4,11),7), ((-4,10),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state65, state66, state67, state68, state69, state70, Bool.or_self]
  have state72 : go 4 (-3,10) (-2,6) 14 = false := by decide +kernel
  have state73 : go 4 (-3,10) (-3,9) 13 = false := by decide +kernel
  have state74 : go 4 (-3,10) (-2,5) 11 = false := by decide +kernel
  have state75 : go 5 (-2,10) (-3,10) 16 = false := by
    change ((children 4 (-2,10) (-3,10) 16).any (fun r => go 4 (-3,10) r.1 r.2)) = false
    rw [show children 4 (-2,10) (-3,10) 16 = [((-2,6),14), ((-3,9),13), ((-2,5),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state72, state73, state74, Bool.or_self]
  have state76 : go 5 (-2,10) (-4,13) 12 = false := by decide +kernel
  have state77 : go 5 (-2,10) (-4,11) 8 = false := by decide +kernel
  have state78 : go 5 (-2,10) (-5,15) 6 = false := by decide +kernel
  have state79 : go 6 (-1,8) (-2,10) 26 = false := by
    change ((children 5 (-1,8) (-2,10) 26).any (fun r => go 5 (-2,10) r.1 r.2)) = false
    rw [show children 5 (-1,8) (-2,10) 26 = [((-2,9),24), ((-1,4),24), ((-1,3),22), ((-3,11),18), ((-3,10),16), ((-4,13),12), ((-4,11),8), ((-5,15),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state62, state63, state64, state71, state75, state76, state77, state78, Bool.or_self]
  have state80 : go 5 (-2,9) (-1,4) 24 = false := by decide +kernel
  have state81 : go 5 (-2,9) (-2,8) 23 = false := by decide +kernel
  have state82 : go 5 (-2,9) (-1,3) 22 = false := by decide +kernel
  have state83 : go 4 (-3,9) (-3,8) 13 = false := by decide +kernel
  have state84 : go 4 (-3,9) (-2,5) 13 = false := by decide +kernel
  have state85 : go 4 (-3,9) (-2,4) 10 = false := by decide +kernel
  have state86 : go 4 (-3,9) (-4,8) 4 = false := by decide +kernel
  have state87 : go 5 (-2,9) (-3,9) 16 = false := by
    change ((children 4 (-2,9) (-3,9) 16).any (fun r => go 4 (-3,9) r.1 r.2)) = false
    rw [show children 4 (-2,9) (-3,9) 16 = [((-3,8),13), ((-2,5),13), ((-2,4),10), ((-4,8),4)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state83, state84, state85, state86, Bool.or_self]
  have state88 : go 5 (-2,9) (-3,8) 14 = false := by decide +kernel
  have state89 : go 5 (-2,9) (-4,10) 9 = false := by decide +kernel
  have state90 : go 5 (-2,9) (-4,8) 5 = false := by decide +kernel
  have state91 : go 6 (-1,8) (-2,9) 25 = false := by
    change ((children 5 (-1,8) (-2,9) 25).any (fun r => go 5 (-2,9) r.1 r.2)) = false
    rw [show children 5 (-1,8) (-2,9) 25 = [((-1,4),24), ((-2,8),23), ((-1,3),22), ((-3,9),16), ((-3,8),14), ((-4,10),9), ((-4,8),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state80, state81, state82, state87, state88, state89, state90, Bool.or_self]
  have state92 : go 4 (-3,12) (-2,7) 15 = false := by decide +kernel
  have state93 : go 4 (-3,12) (-1,3) 15 = false := by decide +kernel
  have state94 : go 4 (-3,12) (-2,6) 12 = false := by decide +kernel
  have state95 : go 4 (-3,12) (-2,5) 9 = false := by decide +kernel
  have state96 : go 4 (-3,12) (-1,1) 9 = false := by decide +kernel
  have state97 : go 4 (-3,12) (-2,4) 6 = false := by decide +kernel
  have state98 : go 5 (-3,13) (-3,12) 18 = false := by
    change ((children 4 (-3,13) (-3,12) 18).any (fun r => go 4 (-3,12) r.1 r.2)) = false
    rw [show children 4 (-3,13) (-3,12) 18 = [((-2,7),15), ((-1,3),15), ((-2,6),12), ((-2,5),9), ((-1,1),9), ((-2,4),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state92, state93, state94, state95, state96, state97, Bool.or_self]
  have state99 : go 5 (-3,13) (-4,15) 14 = false := by decide +kernel
  have state100 : go 5 (-3,13) (-4,14) 11 = false := by decide +kernel
  have state101 : go 6 (-1,8) (-3,13) 21 = false := by
    change ((children 5 (-1,8) (-3,13) 21).any (fun r => go 5 (-3,13) r.1 r.2)) = false
    rw [show children 5 (-1,8) (-3,13) 21 = [((-3,12),18), ((-4,15),14), ((-4,14),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state98, state99, state100, Bool.or_self]
  have state102 : go 5 (-3,11) (-3,10) 16 = false := by decide +kernel
  have state103 : go 5 (-3,11) (-4,12) 11 = false := by decide +kernel
  have state104 : go 5 (-3,11) (-4,11) 8 = false := by decide +kernel
  have state105 : go 6 (-1,8) (-3,11) 19 = false := by
    change ((children 5 (-1,8) (-3,11) 19).any (fun r => go 5 (-3,11) r.1 r.2)) = false
    rw [show children 5 (-1,8) (-3,11) 19 = [((-3,10),16), ((-4,12),11), ((-4,11),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state102, state103, state104, Bool.or_self]
  have state106 : go 6 (-1,8) (-4,16) 16 = false := by decide +kernel
  have state107 : go 6 (-1,8) (-4,15) 15 = false := by decide +kernel
  have state108 : go 6 (-1,8) (-4,13) 13 = false := by decide +kernel
  have state109 : go 6 (-1,8) (-5,19) 11 = false := by decide +kernel
  have state110 : go 6 (-1,8) (-5,15) 7 = false := by decide +kernel
  have state111 : go 6 (-1,8) (-6,22) 6 = false := by decide +kernel
  have state112 : go 7 (0,5) (-1,8) 32 = false := by
    change ((children 6 (0,5) (-1,8) 32).any (fun r => go 6 (-1,8) r.1 r.2)) = false
    rw [show children 6 (0,5) (-1,8) 32 = [((-1,7),31), ((-2,10),26), ((-2,9),25), ((-3,13),21), ((-3,11),19), ((-4,16),16), ((-4,15),15), ((-4,13),13), ((-5,19),11), ((-5,15),7), ((-6,22),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state57, state79, state91, state101, state105, state106, state107, state108, state109, state110, state111, Bool.or_self]
  have state113 : go 5 (-2,13) (-1,6) 24 = false := by decide +kernel
  have state114 : go 5 (-2,13) (-1,5) 22 = false := by decide +kernel
  have state115 : go 5 (-2,13) (-1,4) 20 = false := by decide +kernel
  have state116 : go 5 (-2,13) (-1,3) 18 = false := by decide +kernel
  have state117 : go 5 (-2,13) (-1,2) 16 = false := by decide +kernel
  have state118 : go 5 (-2,13) (-1,1) 14 = false := by decide +kernel
  have state119 : go 6 (-2,14) (-2,13) 25 = false := by
    change ((children 5 (-2,14) (-2,13) 25).any (fun r => go 5 (-2,13) r.1 r.2)) = false
    rw [show children 5 (-2,14) (-2,13) 25 = [((-1,6),24), ((-1,5),22), ((-1,4),20), ((-1,3),18), ((-1,2),16), ((-1,1),14)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state113, state114, state115, state116, state117, state118, Bool.or_self]
  have state120 : go 4 (-3,17) (-2,11) 17 = false := by decide +kernel
  have state121 : go 4 (-3,17) (-2,10) 14 = false := by decide +kernel
  have state122 : go 4 (-3,17) (-1,4) 13 = false := by decide +kernel
  have state123 : go 4 (-3,17) (-2,9) 11 = false := by decide +kernel
  have state124 : go 4 (-3,17) (-2,8) 8 = false := by decide +kernel
  have state125 : go 4 (-3,17) (-1,2) 7 = false := by decide +kernel
  have state126 : go 4 (-3,17) (-2,7) 5 = false := by decide +kernel
  have state127 : go 5 (-3,18) (-3,17) 18 = false := by
    change ((children 4 (-3,18) (-3,17) 18).any (fun r => go 4 (-3,17) r.1 r.2)) = false
    rw [show children 4 (-3,18) (-3,17) 18 = [((-2,11),17), ((-2,10),14), ((-1,4),13), ((-2,9),11), ((-2,8),8), ((-1,2),7), ((-2,7),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state120, state121, state122, state123, state124, state125, state126, Bool.or_self]
  have state128 : go 5 (-3,18) (-2,11) 18 = false := by decide +kernel
  have state129 : go 5 (-3,18) (-2,10) 15 = false := by decide +kernel
  have state130 : go 5 (-3,18) (-4,21) 12 = false := by decide +kernel
  have state131 : go 5 (-3,18) (-2,9) 12 = false := by decide +kernel
  have state132 : go 5 (-3,18) (-4,20) 9 = false := by decide +kernel
  have state133 : go 5 (-3,18) (-5,25) 6 = false := by decide +kernel
  have state134 : go 6 (-2,14) (-3,18) 21 = false := by
    change ((children 5 (-2,14) (-3,18) 21).any (fun r => go 5 (-3,18) r.1 r.2)) = false
    rw [show children 5 (-2,14) (-3,18) 21 = [((-3,17),18), ((-2,11),18), ((-2,10),15), ((-4,21),12), ((-2,9),12), ((-4,20),9), ((-5,25),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state127, state128, state129, state130, state131, state132, state133, Bool.or_self]
  have state135 : go 5 (-3,17) (-2,11) 18 = false := by decide +kernel
  have state136 : go 5 (-3,17) (-3,16) 16 = false := by decide +kernel
  have state137 : go 5 (-3,17) (-2,10) 15 = false := by decide +kernel
  have state138 : go 5 (-3,17) (-2,9) 12 = false := by decide +kernel
  have state139 : go 5 (-3,17) (-4,19) 8 = false := by decide +kernel
  have state140 : go 5 (-3,17) (-4,18) 5 = false := by decide +kernel
  have state141 : go 6 (-2,14) (-3,17) 19 = false := by
    change ((children 5 (-2,14) (-3,17) 19).any (fun r => go 5 (-3,17) r.1 r.2)) = false
    rw [show children 5 (-2,14) (-3,17) 19 = [((-2,11),18), ((-3,16),16), ((-2,10),15), ((-2,9),12), ((-4,19),8), ((-4,18),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state135, state136, state137, state138, state139, state140, Bool.or_self]
  have state142 : go 6 (-2,14) (-4,21) 13 = false := by decide +kernel
  have state143 : go 6 (-2,14) (-5,27) 11 = false := by decide +kernel
  have state144 : go 6 (-2,14) (-5,25) 7 = false := by decide +kernel
  have state145 : go 7 (0,5) (-2,14) 27 = false := by
    change ((children 6 (0,5) (-2,14) 27).any (fun r => go 6 (-2,14) r.1 r.2)) = false
    rw [show children 6 (0,5) (-2,14) 27 = [((-2,13),25), ((-3,18),21), ((-3,17),19), ((-4,21),13), ((-5,27),11), ((-5,25),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state119, state134, state141, state142, state143, state144, Bool.or_self]
  have state146 : go 5 (-2,11) (-1,3) 20 = false := by decide +kernel
  have state147 : go 5 (-2,11) (-1,2) 18 = false := by decide +kernel
  have state148 : go 5 (-2,11) (-1,1) 16 = false := by decide +kernel
  have state149 : go 6 (-2,12) (-2,11) 25 = false := by
    change ((children 5 (-2,12) (-2,11) 25).any (fun r => go 5 (-2,11) r.1 r.2)) = false
    rw [show children 5 (-2,12) (-2,11) 25 = [((-1,5),24), ((-1,4),22), ((-1,3),20), ((-1,2),18), ((-1,1),16)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state24, state26, state146, state147, state148, Bool.or_self]
  have state150 : go 4 (-3,14) (-1,3) 13 = false := by decide +kernel
  have state151 : go 4 (-3,14) (-2,6) 8 = false := by decide +kernel
  have state152 : go 4 (-3,14) (-1,1) 7 = false := by decide +kernel
  have state153 : go 4 (-3,14) (-2,5) 5 = false := by decide +kernel
  have state154 : go 5 (-3,15) (-3,14) 18 = false := by
    change ((children 4 (-3,15) (-3,14) 18).any (fun r => go 4 (-3,14) r.1 r.2)) = false
    rw [show children 4 (-3,15) (-3,14) 18 = [((-2,9),17), ((-2,8),14), ((-1,3),13), ((-2,7),11), ((-2,6),8), ((-1,1),7), ((-2,5),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state9, state11, state150, state12, state151, state152, state153, Bool.or_self]
  have state155 : go 5 (-3,15) (-2,9) 18 = false := by decide +kernel
  have state156 : go 5 (-3,15) (-2,8) 15 = false := by decide +kernel
  have state157 : go 5 (-3,15) (-4,17) 12 = false := by decide +kernel
  have state158 : go 5 (-3,15) (-2,7) 12 = false := by decide +kernel
  have state159 : go 5 (-3,15) (-4,16) 9 = false := by decide +kernel
  have state160 : go 5 (-3,15) (-5,20) 6 = false := by decide +kernel
  have state161 : go 6 (-2,12) (-3,15) 21 = false := by
    change ((children 5 (-2,12) (-3,15) 21).any (fun r => go 5 (-3,15) r.1 r.2)) = false
    rw [show children 5 (-2,12) (-3,15) 21 = [((-3,14),18), ((-2,9),18), ((-2,8),15), ((-4,17),12), ((-2,7),12), ((-4,16),9), ((-5,20),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state154, state155, state156, state157, state158, state159, state160, Bool.or_self]
  have state162 : go 5 (-3,14) (-2,9) 18 = false := by decide +kernel
  have state163 : go 5 (-3,14) (-2,8) 15 = false := by decide +kernel
  have state164 : go 5 (-3,14) (-2,7) 12 = false := by decide +kernel
  have state165 : go 5 (-3,14) (-4,14) 5 = false := by decide +kernel
  have state166 : go 6 (-2,12) (-3,14) 19 = false := by
    change ((children 5 (-2,12) (-3,14) 19).any (fun r => go 5 (-3,14) r.1 r.2)) = false
    rw [show children 5 (-2,12) (-3,14) 19 = [((-2,9),18), ((-3,13),16), ((-2,8),15), ((-2,7),12), ((-4,15),8), ((-4,14),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state162, state46, state163, state164, state48, state165, Bool.or_self]
  have state167 : go 6 (-2,12) (-4,17) 13 = false := by decide +kernel
  have state168 : go 6 (-2,12) (-5,22) 11 = false := by decide +kernel
  have state169 : go 6 (-2,12) (-5,20) 7 = false := by decide +kernel
  have state170 : go 7 (0,5) (-2,12) 27 = false := by
    change ((children 6 (0,5) (-2,12) 27).any (fun r => go 6 (-2,12) r.1 r.2)) = false
    rw [show children 6 (0,5) (-2,12) 27 = [((-2,11),25), ((-3,15),21), ((-3,14),19), ((-4,17),13), ((-5,22),11), ((-5,20),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state149, state161, state166, state167, state168, state169, Bool.or_self]
  have state171 : go 6 (-3,19) (-4,23) 15 = false := by decide +kernel
  have state172 : go 6 (-3,19) (-5,28) 11 = false := by decide +kernel
  have state173 : go 7 (0,5) (-3,19) 22 = false := by
    change ((children 6 (0,5) (-3,19) 22).any (fun r => go 6 (-3,19) r.1 r.2)) = false
    rw [show children 6 (0,5) (-3,19) 22 = [((-4,23),15), ((-5,28),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state171, state172, Bool.or_self]
  have state174 : go 5 (-3,17) (-1,4) 14 = false := by decide +kernel
  have state175 : go 5 (-3,17) (-2,8) 9 = false := by decide +kernel
  have state176 : go 5 (-3,17) (-1,2) 8 = false := by decide +kernel
  have state177 : go 5 (-3,17) (-2,7) 6 = false := by decide +kernel
  have state178 : go 6 (-3,18) (-3,17) 19 = false := by
    change ((children 5 (-3,18) (-3,17) 19).any (fun r => go 5 (-3,17) r.1 r.2)) = false
    rw [show children 5 (-3,18) (-3,17) 19 = [((-2,11),18), ((-2,10),15), ((-1,4),14), ((-2,9),12), ((-2,8),9), ((-1,2),8), ((-2,7),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state135, state137, state174, state138, state175, state176, state177, Bool.or_self]
  have state179 : go 5 (-4,22) (-3,16) 14 = false := by decide +kernel
  have state180 : go 5 (-4,22) (-4,21) 12 = false := by decide +kernel
  have state181 : go 5 (-4,22) (-3,15) 10 = false := by decide +kernel
  have state182 : go 5 (-4,22) (-5,25) 6 = false := by decide +kernel
  have state183 : go 5 (-4,22) (-3,14) 6 = false := by decide +kernel
  have state184 : go 6 (-3,18) (-4,22) 16 = false := by
    change ((children 5 (-3,18) (-4,22) 16).any (fun r => go 5 (-4,22) r.1 r.2)) = false
    rw [show children 5 (-3,18) (-4,22) 16 = [((-3,16),14), ((-4,21),12), ((-3,15),10), ((-5,25),6), ((-3,14),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state179, state180, state181, state182, state183, Bool.or_self]
  have state185 : go 6 (-3,18) (-4,21) 13 = false := by decide +kernel
  have state186 : go 6 (-3,18) (-5,25) 7 = false := by decide +kernel
  have state187 : go 7 (0,5) (-3,18) 22 = false := by
    change ((children 6 (0,5) (-3,18) 22).any (fun r => go 6 (-3,18) r.1 r.2)) = false
    rw [show children 6 (0,5) (-3,18) 22 = [((-3,17),19), ((-4,22),16), ((-4,21),13), ((-5,25),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state178, state184, state185, state186, Bool.or_self]
  have state188 : go 6 (-3,16) (-4,19) 15 = false := by decide +kernel
  have state189 : go 6 (-3,16) (-5,23) 11 = false := by decide +kernel
  have state190 : go 7 (0,5) (-3,16) 22 = false := by
    change ((children 6 (0,5) (-3,16) 22).any (fun r => go 6 (-3,16) r.1 r.2)) = false
    rw [show children 6 (0,5) (-3,16) 22 = [((-4,19),15), ((-5,23),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state188, state189, Bool.or_self]
  have state191 : go 7 (0,5) (-4,24) 17 = false := by decide +kernel
  have state192 : go 7 (0,5) (-4,20) 17 = false := by decide +kernel
  have state193 : go 7 (0,5) (-5,29) 12 = false := by decide +kernel
  have state194 : go 7 (0,5) (-5,28) 12 = false := by decide +kernel
  have state195 : go 7 (0,5) (-5,27) 12 = false := by decide +kernel
  have state196 : go 7 (0,5) (-6,34) 7 = false := by decide +kernel
  have state197 : go 8 (1,0) (0,5) 37 = false := by
    change ((children 7 (1,0) (0,5) 37).any (fun r => go 7 (0,5) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,5) 37 = [((-1,9),32), ((-1,8),32), ((-2,14),27), ((-2,12),27), ((-3,19),22), ((-3,18),22), ((-3,16),22), ((-4,24),17), ((-4,20),17), ((-5,29),12), ((-5,28),12), ((-5,27),12), ((-6,34),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state56, state112, state145, state170, state173, state187, state190, state191, state192, state193, state194, state195, state196, Bool.or_self]
  exact state197

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_6 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 6
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,11) (-1,10) 29 = false := by decide +kernel
  have state1 : go 5 (-2,15) (-1,7) 22 = false := by decide +kernel
  have state2 : go 4 (-2,14) (-1,6) 19 = false := by decide +kernel
  have state3 : go 4 (-2,14) (-1,5) 17 = false := by decide +kernel
  have state4 : go 4 (-2,14) (-1,4) 15 = false := by decide +kernel
  have state5 : go 4 (-2,14) (-1,3) 13 = false := by decide +kernel
  have state6 : go 4 (-2,14) (-1,2) 11 = false := by decide +kernel
  have state7 : go 4 (-2,14) (-1,1) 9 = false := by decide +kernel
  have state8 : go 5 (-2,15) (-2,14) 21 = false := by
    change ((children 4 (-2,15) (-2,14) 21).any (fun r => go 4 (-2,14) r.1 r.2)) = false
    rw [show children 4 (-2,15) (-2,14) 21 = [((-1,6),19), ((-1,5),17), ((-1,4),15), ((-1,3),13), ((-1,2),11), ((-1,1),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state2, state3, state4, state5, state6, state7, Bool.or_self]
  have state9 : go 5 (-2,15) (-1,6) 20 = false := by decide +kernel
  have state10 : go 5 (-2,15) (-1,5) 18 = false := by decide +kernel
  have state11 : go 5 (-2,15) (-3,18) 14 = false := by decide +kernel
  have state12 : go 5 (-2,15) (-3,17) 12 = false := by decide +kernel
  have state13 : go 5 (-2,15) (-4,22) 7 = false := by decide +kernel
  have state14 : go 6 (-1,11) (-2,15) 23 = false := by
    change ((children 5 (-1,11) (-2,15) 23).any (fun r => go 5 (-2,15) r.1 r.2)) = false
    rw [show children 5 (-1,11) (-2,15) 23 = [((-1,7),22), ((-2,14),21), ((-1,6),20), ((-1,5),18), ((-3,18),14), ((-3,17),12), ((-4,22),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state8, state9, state10, state11, state12, state13, Bool.or_self]
  have state15 : go 4 (-2,13) (-1,6) 19 = false := by decide +kernel
  have state16 : go 4 (-2,13) (-1,5) 17 = false := by decide +kernel
  have state17 : go 4 (-2,13) (-1,4) 15 = false := by decide +kernel
  have state18 : go 4 (-2,13) (-1,3) 13 = false := by decide +kernel
  have state19 : go 4 (-2,13) (-1,2) 11 = false := by decide +kernel
  have state20 : go 4 (-2,13) (-1,1) 9 = false := by decide +kernel
  have state21 : go 5 (-2,14) (-2,13) 20 = false := by
    change ((children 4 (-2,14) (-2,13) 20).any (fun r => go 4 (-2,13) r.1 r.2)) = false
    rw [show children 4 (-2,14) (-2,13) 20 = [((-1,6),19), ((-1,5),17), ((-1,4),15), ((-1,3),13), ((-1,2),11), ((-1,1),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state15, state16, state17, state18, state19, state20, Bool.or_self]
  have state22 : go 5 (-2,14) (-1,6) 20 = false := by decide +kernel
  have state23 : go 5 (-2,14) (-1,5) 18 = false := by decide +kernel
  have state24 : go 5 (-2,14) (-3,16) 12 = false := by decide +kernel
  have state25 : go 5 (-2,14) (-3,15) 10 = false := by decide +kernel
  have state26 : go 6 (-1,11) (-2,14) 22 = false := by
    change ((children 5 (-1,11) (-2,14) 22).any (fun r => go 5 (-2,14) r.1 r.2)) = false
    rw [show children 5 (-1,11) (-2,14) 22 = [((-2,13),20), ((-1,6),20), ((-1,5),18), ((-3,16),12), ((-3,15),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state21, state22, state23, state24, state25, Bool.or_self]
  have state27 : go 5 (-3,20) (-3,19) 14 = false := by decide +kernel
  have state28 : go 5 (-3,20) (-4,24) 9 = false := by decide +kernel
  have state29 : go 5 (-3,20) (-4,23) 6 = false := by decide +kernel
  have state30 : go 6 (-1,11) (-3,20) 17 = false := by
    change ((children 5 (-1,11) (-3,20) 17).any (fun r => go 5 (-3,20) r.1 r.2)) = false
    rw [show children 5 (-1,11) (-3,20) 17 = [((-3,19),14), ((-4,24),9), ((-4,23),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state27, state28, state29, Bool.or_self]
  have state31 : go 6 (-1,11) (-3,18) 15 = false := by decide +kernel
  have state32 : go 6 (-1,11) (-4,25) 11 = false := by decide +kernel
  have state33 : go 6 (-1,11) (-4,24) 10 = false := by decide +kernel
  have state34 : go 6 (-1,11) (-4,22) 8 = false := by decide +kernel
  have state35 : go 7 (0,6) (-1,11) 30 = false := by
    change ((children 6 (0,6) (-1,11) 30).any (fun r => go 6 (-1,11) r.1 r.2)) = false
    rw [show children 6 (0,6) (-1,11) 30 = [((-1,10),29), ((-2,15),23), ((-2,14),22), ((-3,20),17), ((-3,18),15), ((-4,25),11), ((-4,24),10), ((-4,22),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state14, state26, state30, state31, state32, state33, state34, Bool.or_self]
  have state36 : go 6 (-1,10) (-1,9) 29 = false := by decide +kernel
  have state37 : go 5 (-2,13) (-1,6) 22 = false := by decide +kernel
  have state38 : go 4 (-2,12) (-1,5) 19 = false := by decide +kernel
  have state39 : go 4 (-2,12) (-1,4) 17 = false := by decide +kernel
  have state40 : go 4 (-2,12) (-1,3) 15 = false := by decide +kernel
  have state41 : go 4 (-2,12) (-1,2) 13 = false := by decide +kernel
  have state42 : go 4 (-2,12) (-1,1) 11 = false := by decide +kernel
  have state43 : go 5 (-2,13) (-2,12) 21 = false := by
    change ((children 4 (-2,13) (-2,12) 21).any (fun r => go 4 (-2,12) r.1 r.2)) = false
    rw [show children 4 (-2,13) (-2,12) 21 = [((-1,5),19), ((-1,4),17), ((-1,3),15), ((-1,2),13), ((-1,1),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state38, state39, state40, state41, state42, Bool.or_self]
  have state44 : go 5 (-2,13) (-1,5) 20 = false := by decide +kernel
  have state45 : go 5 (-2,13) (-1,4) 18 = false := by decide +kernel
  have state46 : go 5 (-2,13) (-3,15) 14 = false := by decide +kernel
  have state47 : go 5 (-2,13) (-3,14) 12 = false := by decide +kernel
  have state48 : go 5 (-2,13) (-4,18) 7 = false := by decide +kernel
  have state49 : go 6 (-1,10) (-2,13) 23 = false := by
    change ((children 5 (-1,10) (-2,13) 23).any (fun r => go 5 (-2,13) r.1 r.2)) = false
    rw [show children 5 (-1,10) (-2,13) 23 = [((-1,6),22), ((-2,12),21), ((-1,5),20), ((-1,4),18), ((-3,15),14), ((-3,14),12), ((-4,18),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state37, state43, state44, state45, state46, state47, state48, Bool.or_self]
  have state50 : go 4 (-2,11) (-1,5) 19 = false := by decide +kernel
  have state51 : go 4 (-2,11) (-1,4) 17 = false := by decide +kernel
  have state52 : go 4 (-2,11) (-1,3) 15 = false := by decide +kernel
  have state53 : go 4 (-2,11) (-1,2) 13 = false := by decide +kernel
  have state54 : go 4 (-2,11) (-1,1) 11 = false := by decide +kernel
  have state55 : go 5 (-2,12) (-2,11) 20 = false := by
    change ((children 4 (-2,12) (-2,11) 20).any (fun r => go 4 (-2,11) r.1 r.2)) = false
    rw [show children 4 (-2,12) (-2,11) 20 = [((-1,5),19), ((-1,4),17), ((-1,3),15), ((-1,2),13), ((-1,1),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state50, state51, state52, state53, state54, Bool.or_self]
  have state56 : go 5 (-2,12) (-1,5) 20 = false := by decide +kernel
  have state57 : go 5 (-2,12) (-1,4) 18 = false := by decide +kernel
  have state58 : go 5 (-2,12) (-3,13) 12 = false := by decide +kernel
  have state59 : go 5 (-2,12) (-3,12) 10 = false := by decide +kernel
  have state60 : go 6 (-1,10) (-2,12) 22 = false := by
    change ((children 5 (-1,10) (-2,12) 22).any (fun r => go 5 (-2,12) r.1 r.2)) = false
    rw [show children 5 (-1,10) (-2,12) 22 = [((-2,11),20), ((-1,5),20), ((-1,4),18), ((-3,13),12), ((-3,12),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state55, state56, state57, state58, state59, Bool.or_self]
  have state61 : go 5 (-3,17) (-3,16) 14 = false := by decide +kernel
  have state62 : go 5 (-3,17) (-4,20) 9 = false := by decide +kernel
  have state63 : go 5 (-3,17) (-4,19) 6 = false := by decide +kernel
  have state64 : go 6 (-1,10) (-3,17) 17 = false := by
    change ((children 5 (-1,10) (-3,17) 17).any (fun r => go 5 (-3,17) r.1 r.2)) = false
    rw [show children 5 (-1,10) (-3,17) 17 = [((-3,16),14), ((-4,20),9), ((-4,19),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state61, state62, state63, Bool.or_self]
  have state65 : go 6 (-1,10) (-3,15) 15 = false := by decide +kernel
  have state66 : go 6 (-1,10) (-4,21) 11 = false := by decide +kernel
  have state67 : go 6 (-1,10) (-4,20) 10 = false := by decide +kernel
  have state68 : go 6 (-1,10) (-4,18) 8 = false := by decide +kernel
  have state69 : go 7 (0,6) (-1,10) 30 = false := by
    change ((children 6 (0,6) (-1,10) 30).any (fun r => go 6 (-1,10) r.1 r.2)) = false
    rw [show children 6 (0,6) (-1,10) 30 = [((-1,9),29), ((-2,13),23), ((-2,12),22), ((-3,17),17), ((-3,15),15), ((-4,21),11), ((-4,20),10), ((-4,18),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state36, state49, state60, state64, state65, state66, state67, state68, Bool.or_self]
  have state70 : go 5 (-2,16) (-1,7) 20 = false := by decide +kernel
  have state71 : go 5 (-2,16) (-1,6) 18 = false := by decide +kernel
  have state72 : go 5 (-2,16) (-1,5) 16 = false := by decide +kernel
  have state73 : go 5 (-2,16) (-1,4) 14 = false := by decide +kernel
  have state74 : go 5 (-2,16) (-1,3) 12 = false := by decide +kernel
  have state75 : go 5 (-2,16) (-1,2) 10 = false := by decide +kernel
  have state76 : go 5 (-2,16) (-1,1) 8 = false := by decide +kernel
  have state77 : go 6 (-2,17) (-2,16) 22 = false := by
    change ((children 5 (-2,17) (-2,16) 22).any (fun r => go 5 (-2,16) r.1 r.2)) = false
    rw [show children 5 (-2,17) (-2,16) 22 = [((-1,7),20), ((-1,6),18), ((-1,5),16), ((-1,4),14), ((-1,3),12), ((-1,2),10), ((-1,1),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state70, state71, state72, state73, state74, state75, state76, Bool.or_self]
  have state78 : go 5 (-3,22) (-2,14) 15 = false := by decide +kernel
  have state79 : go 5 (-3,22) (-3,21) 14 = false := by decide +kernel
  have state80 : go 5 (-3,22) (-2,13) 12 = false := by decide +kernel
  have state81 : go 5 (-3,22) (-2,12) 9 = false := by decide +kernel
  have state82 : go 5 (-3,22) (-4,26) 7 = false := by decide +kernel
  have state83 : go 5 (-3,22) (-2,11) 6 = false := by decide +kernel
  have state84 : go 6 (-2,17) (-3,22) 17 = false := by
    change ((children 5 (-2,17) (-3,22) 17).any (fun r => go 5 (-3,22) r.1 r.2)) = false
    rw [show children 5 (-2,17) (-3,22) 17 = [((-2,14),15), ((-3,21),14), ((-2,13),12), ((-2,12),9), ((-4,26),7), ((-2,11),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state78, state79, state80, state81, state82, state83, Bool.or_self]
  have state85 : go 6 (-2,17) (-3,21) 15 = false := by decide +kernel
  have state86 : go 6 (-2,17) (-4,26) 8 = false := by decide +kernel
  have state87 : go 7 (0,6) (-2,17) 24 = false := by
    change ((children 6 (0,6) (-2,17) 24).any (fun r => go 6 (-2,17) r.1 r.2)) = false
    rw [show children 6 (0,6) (-2,17) 24 = [((-2,16),22), ((-3,22),17), ((-3,21),15), ((-4,26),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state77, state84, state85, state86, Bool.or_self]
  have state88 : go 5 (-2,14) (-1,4) 16 = false := by decide +kernel
  have state89 : go 5 (-2,14) (-1,3) 14 = false := by decide +kernel
  have state90 : go 5 (-2,14) (-1,2) 12 = false := by decide +kernel
  have state91 : go 5 (-2,14) (-1,1) 10 = false := by decide +kernel
  have state92 : go 6 (-2,15) (-2,14) 22 = false := by
    change ((children 5 (-2,15) (-2,14) 22).any (fun r => go 5 (-2,14) r.1 r.2)) = false
    rw [show children 5 (-2,15) (-2,14) 22 = [((-1,6),20), ((-1,5),18), ((-1,4),16), ((-1,3),14), ((-1,2),12), ((-1,1),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state22, state23, state88, state89, state90, state91, Bool.or_self]
  have state93 : go 5 (-3,19) (-2,12) 15 = false := by decide +kernel
  have state94 : go 5 (-3,19) (-3,18) 14 = false := by decide +kernel
  have state95 : go 5 (-3,19) (-2,11) 12 = false := by decide +kernel
  have state96 : go 5 (-3,19) (-2,10) 9 = false := by decide +kernel
  have state97 : go 5 (-3,19) (-4,22) 7 = false := by decide +kernel
  have state98 : go 5 (-3,19) (-2,9) 6 = false := by decide +kernel
  have state99 : go 6 (-2,15) (-3,19) 17 = false := by
    change ((children 5 (-2,15) (-3,19) 17).any (fun r => go 5 (-3,19) r.1 r.2)) = false
    rw [show children 5 (-2,15) (-3,19) 17 = [((-2,12),15), ((-3,18),14), ((-2,11),12), ((-2,10),9), ((-4,22),7), ((-2,9),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state93, state94, state95, state96, state97, state98, Bool.or_self]
  have state100 : go 6 (-2,15) (-3,18) 15 = false := by decide +kernel
  have state101 : go 6 (-2,15) (-4,22) 8 = false := by decide +kernel
  have state102 : go 7 (0,6) (-2,15) 24 = false := by
    change ((children 6 (0,6) (-2,15) 24).any (fun r => go 6 (-2,15) r.1 r.2)) = false
    rw [show children 6 (0,6) (-2,15) 24 = [((-2,14),22), ((-3,19),17), ((-3,18),15), ((-4,22),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state92, state99, state100, state101, Bool.or_self]
  have state103 : go 7 (0,6) (-3,23) 18 = false := by decide +kernel
  have state104 : go 6 (-3,22) (-3,21) 15 = false := by decide +kernel
  have state105 : go 6 (-3,22) (-4,27) 11 = false := by decide +kernel
  have state106 : go 6 (-3,22) (-4,26) 8 = false := by decide +kernel
  have state107 : go 7 (0,6) (-3,22) 18 = false := by
    change ((children 6 (0,6) (-3,22) 18).any (fun r => go 6 (-3,22) r.1 r.2)) = false
    rw [show children 6 (0,6) (-3,22) 18 = [((-3,21),15), ((-4,27),11), ((-4,26),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state104, state105, state106, Bool.or_self]
  have state108 : go 7 (0,6) (-3,20) 18 = false := by decide +kernel
  have state109 : go 7 (0,6) (-4,29) 12 = false := by decide +kernel
  have state110 : go 7 (0,6) (-4,25) 12 = false := by decide +kernel
  have state111 : go 8 (1,0) (0,6) 36 = false := by
    change ((children 7 (1,0) (0,6) 36).any (fun r => go 7 (0,6) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,6) 36 = [((-1,11),30), ((-1,10),30), ((-2,17),24), ((-2,15),24), ((-3,23),18), ((-3,22),18), ((-3,20),18), ((-4,29),12), ((-4,25),12)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state35, state69, state87, state102, state103, state107, state108, state109, state110, Bool.or_self]
  exact state111

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_7 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 7
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,13) (-1,12) 27 = false := by decide +kernel
  have state1 : go 4 (-2,17) (-1,8) 17 = false := by decide +kernel
  have state2 : go 4 (-2,17) (-1,7) 15 = false := by decide +kernel
  have state3 : go 4 (-2,17) (-1,6) 13 = false := by decide +kernel
  have state4 : go 4 (-2,17) (-1,5) 11 = false := by decide +kernel
  have state5 : go 4 (-2,17) (-1,4) 9 = false := by decide +kernel
  have state6 : go 4 (-2,17) (-1,3) 7 = false := by decide +kernel
  have state7 : go 4 (-2,17) (-1,2) 5 = false := by decide +kernel
  have state8 : go 5 (-2,18) (-2,17) 18 = false := by
    change ((children 4 (-2,18) (-2,17) 18).any (fun r => go 4 (-2,17) r.1 r.2)) = false
    rw [show children 4 (-2,18) (-2,17) 18 = [((-1,8),17), ((-1,7),15), ((-1,6),13), ((-1,5),11), ((-1,4),9), ((-1,3),7), ((-1,2),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state3, state4, state5, state6, state7, Bool.or_self]
  have state9 : go 5 (-2,18) (-1,8) 18 = false := by decide +kernel
  have state10 : go 5 (-2,18) (-1,7) 16 = false := by decide +kernel
  have state11 : go 5 (-2,18) (-1,6) 14 = false := by decide +kernel
  have state12 : go 5 (-2,18) (-3,22) 10 = false := by decide +kernel
  have state13 : go 5 (-2,18) (-3,21) 8 = false := by decide +kernel
  have state14 : go 6 (-1,13) (-2,18) 20 = false := by
    change ((children 5 (-1,13) (-2,18) 20).any (fun r => go 5 (-2,18) r.1 r.2)) = false
    rw [show children 5 (-1,13) (-2,18) 20 = [((-2,17),18), ((-1,8),18), ((-1,7),16), ((-1,6),14), ((-3,22),10), ((-3,21),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state8, state9, state10, state11, state12, state13, Bool.or_self]
  have state15 : go 5 (-2,17) (-1,8) 18 = false := by decide +kernel
  have state16 : go 5 (-2,17) (-2,16) 17 = false := by decide +kernel
  have state17 : go 5 (-2,17) (-1,7) 16 = false := by decide +kernel
  have state18 : go 5 (-2,17) (-1,6) 14 = false := by decide +kernel
  have state19 : go 5 (-2,17) (-3,20) 8 = false := by decide +kernel
  have state20 : go 5 (-2,17) (-3,19) 6 = false := by decide +kernel
  have state21 : go 6 (-1,13) (-2,17) 19 = false := by
    change ((children 5 (-1,13) (-2,17) 19).any (fun r => go 5 (-2,17) r.1 r.2)) = false
    rw [show children 5 (-1,13) (-2,17) 19 = [((-1,8),18), ((-2,16),17), ((-1,7),16), ((-1,6),14), ((-3,20),8), ((-3,19),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state15, state16, state17, state18, state19, state20, Bool.or_self]
  have state22 : go 6 (-1,13) (-3,24) 13 = false := by decide +kernel
  have state23 : go 6 (-1,13) (-3,22) 11 = false := by decide +kernel
  have state24 : go 6 (-1,13) (-4,30) 6 = false := by decide +kernel
  have state25 : go 7 (0,7) (-1,13) 28 = false := by
    change ((children 6 (0,7) (-1,13) 28).any (fun r => go 6 (-1,13) r.1 r.2)) = false
    rw [show children 6 (0,7) (-1,13) 28 = [((-1,12),27), ((-2,18),20), ((-2,17),19), ((-3,24),13), ((-3,22),11), ((-4,30),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state14, state21, state22, state23, state24, Bool.or_self]
  have state26 : go 6 (-1,12) (-1,11) 27 = false := by decide +kernel
  have state27 : go 4 (-2,15) (-1,7) 17 = false := by decide +kernel
  have state28 : go 4 (-2,15) (-1,6) 15 = false := by decide +kernel
  have state29 : go 4 (-2,15) (-1,5) 13 = false := by decide +kernel
  have state30 : go 4 (-2,15) (-1,4) 11 = false := by decide +kernel
  have state31 : go 4 (-2,15) (-1,3) 9 = false := by decide +kernel
  have state32 : go 4 (-2,15) (-1,2) 7 = false := by decide +kernel
  have state33 : go 4 (-2,15) (-1,1) 5 = false := by decide +kernel
  have state34 : go 5 (-2,16) (-2,15) 18 = false := by
    change ((children 4 (-2,16) (-2,15) 18).any (fun r => go 4 (-2,15) r.1 r.2)) = false
    rw [show children 4 (-2,16) (-2,15) 18 = [((-1,7),17), ((-1,6),15), ((-1,5),13), ((-1,4),11), ((-1,3),9), ((-1,2),7), ((-1,1),5)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state27, state28, state29, state30, state31, state32, state33, Bool.or_self]
  have state35 : go 5 (-2,16) (-1,7) 18 = false := by decide +kernel
  have state36 : go 5 (-2,16) (-1,6) 16 = false := by decide +kernel
  have state37 : go 5 (-2,16) (-1,5) 14 = false := by decide +kernel
  have state38 : go 5 (-2,16) (-3,19) 10 = false := by decide +kernel
  have state39 : go 5 (-2,16) (-3,18) 8 = false := by decide +kernel
  have state40 : go 6 (-1,12) (-2,16) 20 = false := by
    change ((children 5 (-1,12) (-2,16) 20).any (fun r => go 5 (-2,16) r.1 r.2)) = false
    rw [show children 5 (-1,12) (-2,16) 20 = [((-2,15),18), ((-1,7),18), ((-1,6),16), ((-1,5),14), ((-3,19),10), ((-3,18),8)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state34, state35, state36, state37, state38, state39, Bool.or_self]
  have state41 : go 5 (-2,15) (-1,7) 18 = false := by decide +kernel
  have state42 : go 5 (-2,15) (-2,14) 17 = false := by decide +kernel
  have state43 : go 5 (-2,15) (-1,6) 16 = false := by decide +kernel
  have state44 : go 5 (-2,15) (-1,5) 14 = false := by decide +kernel
  have state45 : go 5 (-2,15) (-3,17) 8 = false := by decide +kernel
  have state46 : go 5 (-2,15) (-3,16) 6 = false := by decide +kernel
  have state47 : go 6 (-1,12) (-2,15) 19 = false := by
    change ((children 5 (-1,12) (-2,15) 19).any (fun r => go 5 (-2,15) r.1 r.2)) = false
    rw [show children 5 (-1,12) (-2,15) 19 = [((-1,7),18), ((-2,14),17), ((-1,6),16), ((-1,5),14), ((-3,17),8), ((-3,16),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state41, state42, state43, state44, state45, state46, Bool.or_self]
  have state48 : go 6 (-1,12) (-3,21) 13 = false := by decide +kernel
  have state49 : go 6 (-1,12) (-3,19) 11 = false := by decide +kernel
  have state50 : go 6 (-1,12) (-4,26) 6 = false := by decide +kernel
  have state51 : go 7 (0,7) (-1,12) 28 = false := by
    change ((children 6 (0,7) (-1,12) 28).any (fun r => go 6 (-1,12) r.1 r.2)) = false
    rw [show children 6 (0,7) (-1,12) 28 = [((-1,11),27), ((-2,16),20), ((-2,15),19), ((-3,21),13), ((-3,19),11), ((-4,26),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state26, state40, state47, state48, state49, state50, Bool.or_self]
  have state52 : go 5 (-2,19) (-1,9) 18 = false := by decide +kernel
  have state53 : go 5 (-2,19) (-1,8) 16 = false := by decide +kernel
  have state54 : go 5 (-2,19) (-1,7) 14 = false := by decide +kernel
  have state55 : go 5 (-2,19) (-1,6) 12 = false := by decide +kernel
  have state56 : go 5 (-2,19) (-1,5) 10 = false := by decide +kernel
  have state57 : go 5 (-2,19) (-1,4) 8 = false := by decide +kernel
  have state58 : go 5 (-2,19) (-1,3) 6 = false := by decide +kernel
  have state59 : go 6 (-2,20) (-2,19) 19 = false := by
    change ((children 5 (-2,20) (-2,19) 19).any (fun r => go 5 (-2,19) r.1 r.2)) = false
    rw [show children 5 (-2,20) (-2,19) 19 = [((-1,9),18), ((-1,8),16), ((-1,7),14), ((-1,6),12), ((-1,5),10), ((-1,4),8), ((-1,3),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state52, state53, state54, state55, state56, state57, state58, Bool.or_self]
  have state60 : go 6 (-2,20) (-3,26) 13 = false := by decide +kernel
  have state61 : go 6 (-2,20) (-3,25) 11 = false := by decide +kernel
  have state62 : go 7 (0,7) (-2,20) 21 = false := by
    change ((children 6 (0,7) (-2,20) 21).any (fun r => go 6 (-2,20) r.1 r.2)) = false
    rw [show children 6 (0,7) (-2,20) 21 = [((-2,19),19), ((-3,26),13), ((-3,25),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state59, state60, state61, Bool.or_self]
  have state63 : go 5 (-2,17) (-1,5) 12 = false := by decide +kernel
  have state64 : go 5 (-2,17) (-1,4) 10 = false := by decide +kernel
  have state65 : go 5 (-2,17) (-1,3) 8 = false := by decide +kernel
  have state66 : go 5 (-2,17) (-1,2) 6 = false := by decide +kernel
  have state67 : go 6 (-2,18) (-2,17) 19 = false := by
    change ((children 5 (-2,18) (-2,17) 19).any (fun r => go 5 (-2,17) r.1 r.2)) = false
    rw [show children 5 (-2,18) (-2,17) 19 = [((-1,8),18), ((-1,7),16), ((-1,6),14), ((-1,5),12), ((-1,4),10), ((-1,3),8), ((-1,2),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state15, state17, state18, state63, state64, state65, state66, Bool.or_self]
  have state68 : go 6 (-2,18) (-3,23) 13 = false := by decide +kernel
  have state69 : go 6 (-2,18) (-3,22) 11 = false := by decide +kernel
  have state70 : go 7 (0,7) (-2,18) 21 = false := by
    change ((children 6 (0,7) (-2,18) 21).any (fun r => go 6 (-2,18) r.1 r.2)) = false
    rw [show children 6 (0,7) (-2,18) 21 = [((-2,17),19), ((-3,23),13), ((-3,22),11)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state67, state68, state69, Bool.or_self]
  have state71 : go 7 (0,7) (-3,27) 14 = false := by decide +kernel
  have state72 : go 7 (0,7) (-3,26) 14 = false := by decide +kernel
  have state73 : go 7 (0,7) (-3,24) 14 = false := by decide +kernel
  have state74 : go 7 (0,7) (-4,34) 7 = false := by decide +kernel
  have state75 : go 7 (0,7) (-4,30) 7 = false := by decide +kernel
  have state76 : go 8 (1,0) (0,7) 35 = false := by
    change ((children 7 (1,0) (0,7) 35).any (fun r => go 7 (0,7) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,7) 35 = [((-1,13),28), ((-1,12),28), ((-2,20),21), ((-2,18),21), ((-3,27),14), ((-3,26),14), ((-3,24),14), ((-4,34),7), ((-4,30),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state25, state51, state62, state70, state71, state72, state73, state74, state75, Bool.or_self]
  exact state76

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_8 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 8
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,15) (-1,14) 25 = false := by decide +kernel
  have state1 : go 5 (-2,21) (-1,10) 16 = false := by decide +kernel
  have state2 : go 5 (-2,21) (-2,20) 15 = false := by decide +kernel
  have state3 : go 5 (-2,21) (-1,9) 14 = false := by decide +kernel
  have state4 : go 5 (-2,21) (-1,8) 12 = false := by decide +kernel
  have state5 : go 5 (-2,21) (-1,7) 10 = false := by decide +kernel
  have state6 : go 5 (-2,21) (-3,26) 6 = false := by decide +kernel
  have state7 : go 6 (-1,15) (-2,21) 17 = false := by
    change ((children 5 (-1,15) (-2,21) 17).any (fun r => go 5 (-2,21) r.1 r.2)) = false
    rw [show children 5 (-1,15) (-2,21) 17 = [((-1,10),16), ((-2,20),15), ((-1,9),14), ((-1,8),12), ((-1,7),10), ((-3,26),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state3, state4, state5, state6, Bool.or_self]
  have state8 : go 5 (-2,20) (-2,19) 14 = false := by decide +kernel
  have state9 : go 5 (-2,20) (-1,9) 14 = false := by decide +kernel
  have state10 : go 5 (-2,20) (-1,8) 12 = false := by decide +kernel
  have state11 : go 5 (-2,20) (-1,7) 10 = false := by decide +kernel
  have state12 : go 6 (-1,15) (-2,20) 16 = false := by
    change ((children 5 (-1,15) (-2,20) 16).any (fun r => go 5 (-2,20) r.1 r.2)) = false
    rw [show children 5 (-1,15) (-2,20) 16 = [((-2,19),14), ((-1,9),14), ((-1,8),12), ((-1,7),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state8, state9, state10, state11, Bool.or_self]
  have state13 : go 6 (-1,15) (-3,28) 9 = false := by decide +kernel
  have state14 : go 6 (-1,15) (-3,26) 7 = false := by decide +kernel
  have state15 : go 7 (0,8) (-1,15) 26 = false := by
    change ((children 6 (0,8) (-1,15) 26).any (fun r => go 6 (-1,15) r.1 r.2)) = false
    rw [show children 6 (0,8) (-1,15) 26 = [((-1,14),25), ((-2,21),17), ((-2,20),16), ((-3,28),9), ((-3,26),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state7, state12, state13, state14, Bool.or_self]
  have state16 : go 6 (-1,14) (-1,13) 25 = false := by decide +kernel
  have state17 : go 5 (-2,19) (-1,9) 16 = false := by decide +kernel
  have state18 : go 5 (-2,19) (-2,18) 15 = false := by decide +kernel
  have state19 : go 5 (-2,19) (-1,8) 14 = false := by decide +kernel
  have state20 : go 5 (-2,19) (-1,7) 12 = false := by decide +kernel
  have state21 : go 5 (-2,19) (-1,6) 10 = false := by decide +kernel
  have state22 : go 5 (-2,19) (-3,23) 6 = false := by decide +kernel
  have state23 : go 6 (-1,14) (-2,19) 17 = false := by
    change ((children 5 (-1,14) (-2,19) 17).any (fun r => go 5 (-2,19) r.1 r.2)) = false
    rw [show children 5 (-1,14) (-2,19) 17 = [((-1,9),16), ((-2,18),15), ((-1,8),14), ((-1,7),12), ((-1,6),10), ((-3,23),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state17, state18, state19, state20, state21, state22, Bool.or_self]
  have state24 : go 5 (-2,18) (-2,17) 14 = false := by decide +kernel
  have state25 : go 5 (-2,18) (-1,8) 14 = false := by decide +kernel
  have state26 : go 5 (-2,18) (-1,7) 12 = false := by decide +kernel
  have state27 : go 5 (-2,18) (-1,6) 10 = false := by decide +kernel
  have state28 : go 6 (-1,14) (-2,18) 16 = false := by
    change ((children 5 (-1,14) (-2,18) 16).any (fun r => go 5 (-2,18) r.1 r.2)) = false
    rw [show children 5 (-1,14) (-2,18) 16 = [((-2,17),14), ((-1,8),14), ((-1,7),12), ((-1,6),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state24, state25, state26, state27, Bool.or_self]
  have state29 : go 6 (-1,14) (-3,25) 9 = false := by decide +kernel
  have state30 : go 6 (-1,14) (-3,23) 7 = false := by decide +kernel
  have state31 : go 7 (0,8) (-1,14) 26 = false := by
    change ((children 6 (0,8) (-1,14) 26).any (fun r => go 6 (-1,14) r.1 r.2)) = false
    rw [show children 6 (0,8) (-1,14) 26 = [((-1,13),25), ((-2,19),17), ((-2,18),16), ((-3,25),9), ((-3,23),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state16, state23, state28, state29, state30, Bool.or_self]
  have state32 : go 6 (-2,23) (-2,22) 16 = false := by decide +kernel
  have state33 : go 6 (-2,23) (-3,30) 9 = false := by decide +kernel
  have state34 : go 6 (-2,23) (-3,29) 7 = false := by decide +kernel
  have state35 : go 7 (0,8) (-2,23) 18 = false := by
    change ((children 6 (0,8) (-2,23) 18).any (fun r => go 6 (-2,23) r.1 r.2)) = false
    rw [show children 6 (0,8) (-2,23) 18 = [((-2,22),16), ((-3,30),9), ((-3,29),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state32, state33, state34, Bool.or_self]
  have state36 : go 6 (-2,21) (-2,20) 16 = false := by decide +kernel
  have state37 : go 6 (-2,21) (-3,27) 9 = false := by decide +kernel
  have state38 : go 6 (-2,21) (-3,26) 7 = false := by decide +kernel
  have state39 : go 7 (0,8) (-2,21) 18 = false := by
    change ((children 6 (0,8) (-2,21) 18).any (fun r => go 6 (-2,21) r.1 r.2)) = false
    rw [show children 6 (0,8) (-2,21) 18 = [((-2,20),16), ((-3,27),9), ((-3,26),7)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state36, state37, state38, Bool.or_self]
  have state40 : go 7 (0,8) (-3,31) 10 = false := by decide +kernel
  have state41 : go 7 (0,8) (-3,30) 10 = false := by decide +kernel
  have state42 : go 7 (0,8) (-3,28) 10 = false := by decide +kernel
  have state43 : go 8 (1,0) (0,8) 34 = false := by
    change ((children 7 (1,0) (0,8) 34).any (fun r => go 7 (0,8) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,8) 34 = [((-1,15),26), ((-1,14),26), ((-2,23),18), ((-2,21),18), ((-3,31),10), ((-3,30),10), ((-3,28),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state15, state31, state35, state39, state40, state41, state42, Bool.or_self]
  exact state43

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_9 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 9
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,17) (-1,16) 23 = false := by decide +kernel
  have state1 : go 5 (-2,24) (-2,23) 12 = false := by decide +kernel
  have state2 : go 5 (-2,24) (-1,11) 12 = false := by decide +kernel
  have state3 : go 5 (-2,24) (-1,10) 10 = false := by decide +kernel
  have state4 : go 5 (-2,24) (-1,9) 8 = false := by decide +kernel
  have state5 : go 5 (-2,24) (-1,8) 6 = false := by decide +kernel
  have state6 : go 6 (-1,17) (-2,24) 14 = false := by
    change ((children 5 (-1,17) (-2,24) 14).any (fun r => go 5 (-2,24) r.1 r.2)) = false
    rw [show children 5 (-1,17) (-2,24) 14 = [((-2,23),12), ((-1,11),12), ((-1,10),10), ((-1,9),8), ((-1,8),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state1, state2, state3, state4, state5, Bool.or_self]
  have state7 : go 6 (-1,17) (-2,23) 13 = false := by decide +kernel
  have state8 : go 7 (0,9) (-1,17) 24 = false := by
    change ((children 6 (0,9) (-1,17) 24).any (fun r => go 6 (-1,17) r.1 r.2)) = false
    rw [show children 6 (0,9) (-1,17) 24 = [((-1,16),23), ((-2,24),14), ((-2,23),13)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state6, state7, Bool.or_self]
  have state9 : go 6 (-1,16) (-1,15) 23 = false := by decide +kernel
  have state10 : go 5 (-2,22) (-2,21) 12 = false := by decide +kernel
  have state11 : go 5 (-2,22) (-1,10) 12 = false := by decide +kernel
  have state12 : go 5 (-2,22) (-1,9) 10 = false := by decide +kernel
  have state13 : go 5 (-2,22) (-1,8) 8 = false := by decide +kernel
  have state14 : go 5 (-2,22) (-1,7) 6 = false := by decide +kernel
  have state15 : go 6 (-1,16) (-2,22) 14 = false := by
    change ((children 5 (-1,16) (-2,22) 14).any (fun r => go 5 (-2,22) r.1 r.2)) = false
    rw [show children 5 (-1,16) (-2,22) 14 = [((-2,21),12), ((-1,10),12), ((-1,9),10), ((-1,8),8), ((-1,7),6)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state10, state11, state12, state13, state14, Bool.or_self]
  have state16 : go 6 (-1,16) (-2,21) 13 = false := by decide +kernel
  have state17 : go 7 (0,9) (-1,16) 24 = false := by
    change ((children 6 (0,9) (-1,16) 24).any (fun r => go 6 (-1,16) r.1 r.2)) = false
    rw [show children 6 (0,9) (-1,16) 24 = [((-1,15),23), ((-2,22),14), ((-2,21),13)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state9, state15, state16, Bool.or_self]
  have state18 : go 7 (0,9) (-2,26) 15 = false := by decide +kernel
  have state19 : go 7 (0,9) (-2,24) 15 = false := by decide +kernel
  have state20 : go 8 (1,0) (0,9) 33 = false := by
    change ((children 7 (1,0) (0,9) 33).any (fun r => go 7 (0,9) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,9) 33 = [((-1,17),24), ((-1,16),24), ((-2,26),15), ((-2,24),15)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state8, state17, state18, state19, Bool.or_self]
  exact state20

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_10 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 10
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 6 (-1,19) (-1,18) 21 = false := by decide +kernel
  have state1 : go 6 (-1,19) (-2,27) 11 = false := by decide +kernel
  have state2 : go 6 (-1,19) (-2,26) 10 = false := by decide +kernel
  have state3 : go 7 (0,10) (-1,19) 22 = false := by
    change ((children 6 (0,10) (-1,19) 22).any (fun r => go 6 (-1,19) r.1 r.2)) = false
    rw [show children 6 (0,10) (-1,19) 22 = [((-1,18),21), ((-2,27),11), ((-2,26),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, state2, Bool.or_self]
  have state4 : go 6 (-1,18) (-1,17) 21 = false := by decide +kernel
  have state5 : go 6 (-1,18) (-2,25) 11 = false := by decide +kernel
  have state6 : go 6 (-1,18) (-2,24) 10 = false := by decide +kernel
  have state7 : go 7 (0,10) (-1,18) 22 = false := by
    change ((children 6 (0,10) (-1,18) 22).any (fun r => go 6 (-1,18) r.1 r.2)) = false
    rw [show children 6 (0,10) (-1,18) 22 = [((-1,17),21), ((-2,25),11), ((-2,24),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state4, state5, state6, Bool.or_self]
  have state8 : go 7 (0,10) (-2,29) 12 = false := by decide +kernel
  have state9 : go 7 (0,10) (-2,27) 12 = false := by decide +kernel
  have state10 : go 8 (1,0) (0,10) 32 = false := by
    change ((children 7 (1,0) (0,10) 32).any (fun r => go 7 (0,10) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,10) 32 = [((-1,19),22), ((-1,18),22), ((-2,29),12), ((-2,27),12)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state3, state7, state8, state9, Bool.or_self]
  exact state10

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_11 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 11
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,11) (-1,21) 20 = false := by decide +kernel
  have state1 : go 7 (0,11) (-1,20) 20 = false := by decide +kernel
  have state2 : go 7 (0,11) (-2,32) 9 = false := by decide +kernel
  have state3 : go 7 (0,11) (-2,30) 9 = false := by decide +kernel
  have state4 : go 8 (1,0) (0,11) 31 = false := by
    change ((children 7 (1,0) (0,11) 31).any (fun r => go 7 (0,11) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,11) 31 = [((-1,21),20), ((-1,20),20), ((-2,32),9), ((-2,30),9)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, state2, state3, Bool.or_self]
  exact state4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_12 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 12
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,12) (-1,23) 18 = false := by decide +kernel
  have state1 : go 7 (0,12) (-1,22) 18 = false := by decide +kernel
  have state2 : go 8 (1,0) (0,12) 30 = false := by
    change ((children 7 (1,0) (0,12) 30).any (fun r => go 7 (0,12) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,12) 30 = [((-1,23),18), ((-1,22),18)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, Bool.or_self]
  exact state2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_13 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 13
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,13) (-1,25) 16 = false := by decide +kernel
  have state1 : go 7 (0,13) (-1,24) 16 = false := by decide +kernel
  have state2 : go 8 (1,0) (0,13) 29 = false := by
    change ((children 7 (1,0) (0,13) 29).any (fun r => go 7 (0,13) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,13) 29 = [((-1,25),16), ((-1,24),16)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, Bool.or_self]
  exact state2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_14 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 14
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,14) (-1,27) 14 = false := by decide +kernel
  have state1 : go 7 (0,14) (-1,26) 14 = false := by decide +kernel
  have state2 : go 8 (1,0) (0,14) 28 = false := by
    change ((children 7 (1,0) (0,14) 28).any (fun r => go 7 (0,14) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,14) 28 = [((-1,27),14), ((-1,26),14)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, Bool.or_self]
  exact state2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_15 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 15
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,15) (-1,29) 12 = false := by decide +kernel
  have state1 : go 7 (0,15) (-1,28) 12 = false := by decide +kernel
  have state2 : go 8 (1,0) (0,15) 27 = false := by
    change ((children 7 (1,0) (0,15) 27).any (fun r => go 7 (0,15) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,15) 27 = [((-1,29),12), ((-1,28),12)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, Bool.or_self]
  exact state2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_16 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 16
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 7 (0,16) (-1,31) 10 = false := by decide +kernel
  have state1 : go 7 (0,16) (-1,30) 10 = false := by decide +kernel
  have state2 : go 8 (1,0) (0,16) 26 = false := by
    change ((children 7 (1,0) (0,16) 26).any (fun r => go 7 (0,16) r.1 r.2)) = false
    rw [show children 7 (1,0) (0,16) 26 = [((-1,31),10), ((-1,30),10)] by decide +kernel]
    simp only [List.any_cons, List.any_nil, state0, state1, Bool.or_self]
  exact state2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_17 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 17
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 8 (1,0) (0,17) 25 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_18 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 18
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 8 (1,0) (0,18) 24 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_19 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 19
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 8 (1,0) (0,19) 23 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_20 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 20
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 8 (1,0) (0,20) 22 = false := by decide +kernel
  exact state0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem exclude_11_21 :
    let n : ℕ := 11
    let A : ℕ := 42
    let D : ℤ := 21
    let ok (a b c : ℤ × ℤ) := decide (
      let d := cross (b-a) (c-b)
      0<d ∧ (c.1-a.1)%d=0 ∧ (c.2-a.2)%d=0)
    let children (k : ℕ) (a b : ℤ × ℤ) (budget : ℕ) : List ((ℤ × ℤ) × ℕ) :=
      let t := cross a b
      (List.range (budget-k)).flatMap fun (s : ℕ) =>
        let h : ℤ := (s:ℤ)+1
        (List.range (min D.toNat (t+h).toNat)).filterMap fun (l : ℕ) =>
          let d : ℤ := (l:ℤ)+1
          if (t+h)%d ≠ 0 then none else
          let z : ℤ × ℤ := (((t+h-d)*b.1-h*a.1)/t,((t+h-d)*b.2-h*a.2)/t)
          if decide (z.1<0 ∧ 0<z.2 ∧ z.2<D*(1-z.1) ∧ D*(1-z.1)≤A ∧
              cross b z=h ∧ cross (b-a) (z-b)=d) && ok a b z then some (z,(budget-(s+1) : ℕ)) else none
    let go := Nat.rec (motive:=fun _ => (ℤ × ℤ) → (ℤ × ℤ) → ℕ → Bool)
      (fun a b _ => ok a b (0,0) && ok b (0,0) (1,0))
      (fun k sub a b budget => (children k a b budget).any fun r => sub b r.1 r.2)
    go (n-3) (1,0) (0,D) (A-D.toNat) = false := by
  intro n A D ok children go
  have state0 : go 8 (1,0) (0,21) 21 = false := by decide +kernel
  exact state0

theorem minimum_9 :
    ∃ p, IsConvexGon 9 p ∧ (∀ q, IsConvexGon 9 q → area2 9 p ≤ area2 9 q) ∧
      area2 9 p = 21 ∧ numSides 9 p 1=4 := by
  have lower := certified_lower 9 20 (by decide) (by
    intro d pos cut
    have hi : d≤10 := by omega
    interval_cases d
    · exact exclude_9_1
    · exact exclude_9_2
    · exact exclude_9_3
    · exact exclude_9_4
    · exact exclude_9_5
    · exact exclude_9_6
    · exact exclude_9_7
    · exact exclude_9_8
    · exact exclude_9_9
    · exact exclude_9_10
  )
  let verts : Fin 9 → ℤ × ℤ := ![(0,0), (1,0), (2,1), (3,3), (3,4), (2,4), (0,3), (-1,2), (-1,1)]
  let p (i : ℕ) := verts ⟨i%9,Nat.mod_lt _ (by decide)⟩
  have good : IsConvexGon 9 p := by
    refine ⟨by decide,fun i => ?_,?_⟩
    · simp [p]
    have check : ∀ i j : Fin 9, j.val≠i.val → j.val≠(i.val+1)%9 →
        0 < cross (p (i.val+1)-p i.val) (p j.val-p i.val) := by decide +kernel
    intro i j hi hj
    exact check ⟨i,hi⟩ ⟨j,hj⟩
  have ar : area2 9 p = 21 := by decide +kernel
  exact ⟨p,good,fun q hq => by have := lower q hq; omega,ar,by decide +kernel⟩

theorem minimum_11 :
    ∃ p, IsConvexGon 11 p ∧ (∀ q, IsConvexGon 11 q → area2 11 p ≤ area2 11 q) ∧
      area2 11 p = 43 ∧ numSides 11 p 1=4 := by
  have lower := certified_lower 11 42 (by decide) (by
    intro d pos cut
    have hi : d≤21 := by omega
    interval_cases d
    · exact exclude_11_1
    · exact exclude_11_2
    · exact exclude_11_3
    · exact exclude_11_4
    · exact exclude_11_5
    · exact exclude_11_6
    · exact exclude_11_7
    · exact exclude_11_8
    · exact exclude_11_9
    · exact exclude_11_10
    · exact exclude_11_11
    · exact exclude_11_12
    · exact exclude_11_13
    · exact exclude_11_14
    · exact exclude_11_15
    · exact exclude_11_16
    · exact exclude_11_17
    · exact exclude_11_18
    · exact exclude_11_19
    · exact exclude_11_20
    · exact exclude_11_21
  )
  let verts : Fin 11 → ℤ × ℤ := ![(0,0), (1,0), (4,2), (5,3), (6,5), (6,6), (5,6), (3,5), (0,3), (-1,2), (-1,1)]
  let p (i : ℕ) := verts ⟨i%11,Nat.mod_lt _ (by decide)⟩
  have good : IsConvexGon 11 p := by
    refine ⟨by decide,fun i => ?_,?_⟩
    · simp [p]
    have check : ∀ i j : Fin 11, j.val≠i.val → j.val≠(i.val+1)%11 →
        0 < cross (p (i.val+1)-p i.val) (p j.val-p i.val) := by decide +kernel
    intro i j hi hj
    exact check ⟨i,hi⟩ ⟨j,hj⟩
  have ar : area2 11 p = 43 := by decide +kernel
  exact ⟨p,good,fun q hq => by have := lower q hq; omega,ar,by decide +kernel⟩

/-- The outstanding axial question admits a bounded, normalized input.
The replacement only needs a unimodular pair of opposite edge pairs and
can have any starting vertex or lattice basis. -/
def H1 : Prop := ∀ (n : ℕ), 13≤n → Odd n → ∀ (p : ℕ → ℤ × ℤ) (D : ℤ),
  IsConvexGon n p → p 0=(0,0) → p 1=(1,0) → p 2=(0,D) → 0<D →
  (∀ j, 2<j → j<n → (p j).1<0 ∧ 0<(p j).2 ∧
    (p j).2<D*(1-(p j).1) ∧ D*(1-(p j).1)≤area2 n p) →
  (∀ i, let u:=p (i+1)-p i
        let v:=p (i+2)-p (i+1)
        cross u v≤D ∧ ∃ w : ℤ × ℤ, u+v=cross u v • w ∧ cross u w=1 ∧ cross w v=1) →
  ∃ (q : ℕ → ℤ × ℤ) (u v : ℤ × ℤ), IsConvexGon n q ∧ area2 n q≤area2 n p ∧ cross u v=1 ∧
    ({u,-u,v,-v} : Finset (ℤ × ℤ)) ⊆ (range n).image (fun i => q (i+1)-q i)

/-- Inside the class containing all four axis edges, insert the four
diagonal edges without increasing area. No comparison with polygons
outside the axis class is required. -/
def H2 : Prop := ∀ (n : ℕ), 13≤n → Odd n → ∀ q : ℕ → ℤ × ℤ, IsConvexGon n q →
  let axes : Finset (ℤ × ℤ) := {(1,0),(-1,0),(0,1),(0,-1)}
  axes ⊆ (range n).image (fun i => q (i+1)-q i) →
  ∃ p : ℕ → ℤ × ℤ, IsConvexGon n p ∧ area2 n p ≤ area2 n q ∧
    axes ∪ ({(1,1),(-1,-1),(1,-1),(-1,1)} : Finset (ℤ × ℤ)) ⊆
      (range n).image (fun i => p (i+1)-p i)

theorem axes_from_frame {n : ℕ} (p : ℕ → ℤ × ℤ) (hp : IsConvexGon n p) (u v : ℤ × ℤ)
    (basis : cross u v=1)
    (included : ({u,-u,v,-v} : Finset (ℤ × ℤ)) ⊆ (range n).image (fun i => p (i+1)-p i)) :
    ∃ r : ℕ → ℤ × ℤ, IsConvexGon n r ∧ area2 n r=area2 n p ∧
      ({(1,0),(-1,0),(0,1),(0,-1)} : Finset (ℤ × ℤ)) ⊆ (range n).image (fun i => r (i+1)-r i) := by
  let F (z : ℤ × ℤ) : ℤ × ℤ := (cross z v,cross u z)
  have sub (a b : ℤ × ℤ) : F a-F b=F (a-b) := by ext <;> simp [F,cross] <;> ring
  have det (a b : ℤ × ℤ) : cross (F a) (F b) = cross a b := by
    dsimp [F,cross] at basis ⊢
    linear_combination (a.1*b.2-a.2*b.1)*basis
  have good : IsConvexGon n (F ∘ p) := ⟨hp.1,fun i => congrArg F (hp.2.1 i),by
    intro i j hi hj ni nj
    simp only [Function.comp_apply,sub,det]
    exact hp.2.2 i j hi hj ni nj⟩
  have img (z : ℤ × ℤ) (hz : z ∈ ({u,-u,v,-v} : Finset (ℤ × ℤ))) :
      F z ∈ (range n).image (fun i => (F ∘ p) (i+1)-(F ∘ p) i) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (included hz)
    exact mem_image.mpr ⟨i,hi,sub _ _⟩
  have Fu : F u=(1,0) := Prod.ext basis (by simp [F,cross,mul_comm])
  have Fv : F v=(0,1) := Prod.ext (by simp [F,cross,mul_comm]) basis
  have neg (z : ℤ × ℤ) : F (-z) = -F z := by ext <;> simp [F,cross] <;> ring
  refine ⟨_,good,by simp [area2,det],?_⟩
  intro x hx
  simp only [mem_insert,mem_singleton] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · rw [← Fu]; exact img _ (by simp)
  · simpa only [neg,Fu,Prod.neg_mk,neg_zero] using img (-u) (by simp)
  · rw [← Fv]; exact img _ (by simp)
  · simpa only [neg,Fv,Prod.neg_mk,neg_zero] using img (-v) (by simp)

theorem large (axial : H1) (diagonal : H2) {n : ℕ} (hn : 13≤n) (odd : Odd n) :
    ∃ p, IsConvexGon n p ∧ (∀ r, IsConvexGon n r → area2 n p≤area2 n r) ∧
      numSides n p 1=4 ∧ numSides n p 2=4 := by
  obtain ⟨p,D,hp,opt,o,e,c,pos,bound⟩ := anchored_min (by omega : 3≤n)
  obtain ⟨q,u,v,hq,aq,det,edges⟩ := axial n hn odd p D hp o e c pos (by
    intro j lo hi
    obtain ⟨x,rest⟩ := window hp o e c lo hi
    exact ⟨by omega,rest⟩) (fun i => ⟨bound i,rigid_minimum hp opt i⟩)
  obtain ⟨s,hs,ar,axes⟩ := axes_from_frame q hq u v det edges
  obtain ⟨r,hr,br,short⟩ := diagonal n hn odd s hs axes
  have counts := OMA.R_oeis_a357888_R1.exact_counts hr short
  exact ⟨r,hr,fun z hz => br.trans (ar ▸ aq.trans (opt z hz)),counts⟩

theorem main : H1 → H2 → OMA.R_oeis_a357888_R1.H2 := by
  intro axial diagonal n hn odd
  by_cases largeOrder : 13≤n
  · obtain ⟨p,hp,opt,unit,diag⟩ := large axial diagonal largeOrder odd
    exact ⟨p,hp,opt,unit,fun _ => diag⟩
  · obtain ⟨k,hk⟩ := odd
    have choices : n=9 ∨ n=11 := by omega
    rcases choices with rfl|rfl
    · obtain ⟨p,hp,opt,_,unit⟩ := minimum_9
      exact ⟨p,hp,opt,unit,by omega⟩
    · obtain ⟨p,hp,opt,_,unit⟩ := minimum_11
      exact ⟨p,hp,opt,unit,by omega⟩

end OMA.R_oeis_a357888_R1_H2_R1
