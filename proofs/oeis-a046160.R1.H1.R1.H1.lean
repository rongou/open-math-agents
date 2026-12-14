import OMAReductions.R_oeis_a046160_R1_H1_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a046160.R1.H1.lean (author @sr83)
-- The declarations below are copied verbatim from that merged proof (all of it; only its final theorem OMA.solution is renamed to OMA.rootSolution_oeis_a046160_R1_H1), followed by this step's proof.

/- Word shortening from the merged reductions/oeis-a046160.R1.lean, Apache-2.0. -/
open OMA.S_oeis_a046160

private def unitRow (a : Fin 5) : Column := fun j => if j=a then 1 else 0
private def fire (u : Column) (i : Fin 5) : Column := fun j =>
  if j=i then -u i else u j + u i

private theorem fire_twice (u : Column) (i : Fin 5) : fire (fire u i) i = u := by
  funext j
  by_cases h : j=i <;> simp [fire,h]

private theorem fire_zero (u : Column) {i : Fin 5} (h : u i=0) : fire u i = u := by
  funext j
  by_cases e : j=i <;> simp [fire,e,h]

private theorem braid (u : Column) {i j : Fin 5} (h : i≠j) :
    fire (fire (fire u i) j) i = fire (fire (fire u j) i) j := by
  funext k
  have hj : j ≠ i := Ne.symm h
  by_cases a:k=i <;> by_cases b:k=j <;> simp_all [fire] <;> ring

private inductive Asc (a : Fin 5) : ℕ → Column → Prop
  | base : Asc a 0 (unitRow a)
  | step {n u} (i : Fin 5) : Asc a n u → 0 < u i → Asc a (n+1) (fire u i)

/-- A negative firing from an ascending path can be reached by a shorter ascending path. -/
private theorem exchange (a : Fin 5) (n : ℕ) : ∀ (u : Column), Asc a n u →
    ∀ i, u i < 0 → ∃ t < n, Asc a t (fire u i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hu i hi
    cases hu with
    | base => by_cases e:i=a <;> simp [unitRow,e] at hi
    | @step k v j hv hj =>
      by_cases he : j=i
      · subst j
        exact ⟨k,by omega,by simpa [fire_twice] using hv⟩
      · have neg : v i + v j < 0 := by simpa [fire, Ne.symm he] using hi
        have hvi : v i < 0 := by omega
        obtain ⟨t,ht,htv⟩ := ih k (by omega) v hv i hvi
        have hj' : fire v i j < 0 := by simpa [fire,he,add_comm] using neg
        obtain ⟨s,hs,hsv⟩ := ih t (by omega) (fire v i) htv j hj'
        have hpos : 0 < fire (fire v i) j i := by
          simp [fire,he,Ne.symm he]; omega
        have hpos' : 0 < fire (fire (fire v i) j) i j := by
          simp [fire,he,Ne.symm he]; omega
        refine ⟨s+2,by omega,?_⟩
        have hr := Asc.step j (Asc.step i hsv hpos) hpos'
        rw [braid v (Ne.symm he),fire_twice] at hr
        exact hr

private def rowAfter (a : Fin 5) : List (Fin 5) → Column
  | [] => unitRow a
  | i :: w => fire (rowAfter a w) i

private theorem accessible (a : Fin 5) (w : List (Fin 5)) : ∃ n, Asc a n (rowAfter a w) := by
  induction w with
  | nil => exact ⟨0,.base⟩
  | cons i w ih =>
    obtain ⟨n,hn⟩ := ih
    rcases lt_trichotomy (rowAfter a w i) 0 with h|h|h
    · obtain ⟨t,_,ht⟩ := exchange a n _ hn i h
      exact ⟨t,ht⟩
    · exact ⟨n,by simpa [rowAfter,fire_zero _ h] using hn⟩
    · exact ⟨n+1,.step i hn h⟩

private def pair (u c : Column) : ℤ := u 0*c 0 + u 1*c 1 + u 2*c 2 + u 3*c 3 + u 4*c 4
private def total (c : Column) : ℤ := c 0 + c 1 + c 2 + c 3 + c 4

private theorem pair_fire (u c : Column) (i : Fin 5) :
    pair (fire u i) c = pair u c + u i*(total c-3*c i) := by
  fin_cases i <;> simp +decide [pair,fire,total] <;> ring

private theorem dual (u c : Column) (i : Fin 5) : pair (fire u i) c = pair u (reflect c i) := by
  fin_cases i <;> simp +decide [pair,fire,reflect,Function.update] <;> ring

private theorem pair_unit (a : Fin 5) (c : Column) : pair (unitRow a) c = c a := by
  fin_cases a <;> simp +decide [unitRow,pair]

private theorem col_append (c : Column) (a b : List (Fin 5)) :
    columnAfter c (a++b) = columnAfter (columnAfter c b) a := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append,columnAfter,ih]

private theorem pair_after (a : Fin 5) (w : List (Fin 5)) (c : Column) :
    pair (rowAfter a w) c = columnAfter c w.reverse a := by
  induction w generalizing c with
  | nil => exact pair_unit a c
  | cons i w ih =>
    rw [rowAfter, dual, ih]
    rw [List.reverse_cons,col_append]
    rfl


private def debt (u : Column) : ℤ :=
  (if u 3 < 0 then 1 else 0) + (if u 4 < 0 then 1 else 0) +
  (if u 3 + u 4 < 0 then 1 else 0)

private theorem debt_bounds (u : Column) : 0 ≤ debt u ∧ debt u ≤ 3 := by
  unfold debt
  split_ifs <;> omega

private theorem debt_at_zero_cost (u : Column) (i : Fin 5) (hi : i=3 ∨ i=4) (h : 0<u i) :
    debt (fire u i) = debt u + 1 := by
  rcases hi with rfl|rfl <;>
    simp +decide [debt,fire] <;> split_ifs <;> omega

private theorem depth_bound (a : Fin 5) {n : ℕ} {u : Column} (path : Asc a n u) :
    3*(n:ℤ) ≤ 4*(pair u bends - bends a) + 3*debt u := by
  induction path with
  | base =>
    rw [pair_unit]
    have := debt_bounds (unitRow a)
    omega
  | @step n u i path h ih =>
    rw [Nat.cast_succ,pair_fire]
    by_cases hi : i=3 ∨ i=4
    · rw [debt_at_zero_cost u i hi h]
      have hz : total bends - 3*bends i = 0 := by rcases hi with rfl|rfl <;> decide
      rw [hz]; omega
    · have b1 := debt_bounds u
      have b2 := debt_bounds (fire u i)
      fin_cases i <;> norm_num +decide [total,bends] at * <;> omega

private theorem word_of_asc {a : Fin 5} {n : ℕ} {u : Column} (h : Asc a n u) :
    ∃ w : List (Fin 5), w.length=n ∧ rowAfter a w=u := by
  induction h with
  | base => exact ⟨[],rfl,rfl⟩
  | step i _ _ ih =>
    obtain ⟨w,hw,rfl⟩ := ih
    exact ⟨i::w,by simp [hw],rfl⟩

private theorem short_word (w : List (Fin 5)) (a : Fin 5) :
    ∃ v : List (Fin 5), 3*(v.length:ℤ) ≤ 4*(columnAfter bends w a+1)+9 ∧
      ∀ c, columnAfter c v a = columnAfter c w a := by
  obtain ⟨n,path⟩ := accessible a w.reverse
  obtain ⟨v,hv,he⟩ := word_of_asc path
  have hb := depth_bound a path
  have hd := (debt_bounds (rowAfter a w.reverse)).2
  have low : -1 ≤ bends a := by fin_cases a <;> decide
  simp only [pair_after,List.reverse_reverse] at hb
  refine ⟨v.reverse,by rw [List.length_reverse,hv]; omega,?_⟩
  intro c
  rw [← pair_after,he,pair_after,List.reverse_reverse]



private def F {R : Type*} [CommRing R] (x y : R) := x^2 - x*y + y^2 + 3

private theorem localPoint (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) :
    ∃ x y : ZMod p, F x y = 0 := by
  rcases hp.eq_two_or_odd with rfl | ho
  · exact ⟨1,0,by change (1:ZMod 2)^2-1*0+0^2+3=0; decide⟩
  let : Fact p.Prime := ⟨hp⟩
  have hn : (3 : ZMod p) ≠ 0 := by
    change (↑(3:ℕ) : ZMod p) ≠ 0
    exact fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  let f : Polynomial (ZMod p) := Polynomial.X^2 + Polynomial.C 3
  let g : Polynomial (ZMod p) := Polynomial.C 3 * Polynomial.X^2
  have hf : f.degree = 2 := by
    simpa [f] using Polynomial.degree_quadratic (by norm_num : (1:ZMod p) ≠ 0) (b := 0) (c := 3)
  obtain ⟨a,b,h⟩ := FiniteField.exists_root_sum_quadratic hf
    (show g.degree = 2 from Polynomial.degree_C_mul_X_pow _ hn) (by simpa [ZMod.card] using ho)
  refine ⟨a+b,2*b,?_⟩
  simp [f,g] at h
  unfold F
  linear_combination h

/-- Lift a norm solution from modulus m to modulus p*m. At primes dividing m the nonzero gradient supplies a linear correction. -/
private theorem liftStep (p m : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (x y k : ℤ)
    (hk : F x y = m*k) : ∃ X Y : ℤ, (↑(p*m) : ℤ) ∣ F X Y := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    change (↑(3:ℕ) : ZMod p) ≠ 0
    exact fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 p).mp h))
  have hc (u v : ℤ) : ((F u v : ℤ) : ZMod p) = F (u:ZMod p) v := by simp [F]
  have expand (u v : ℤ) : F (x+m*u) (y+m*v) =
      m*(k+(2*x-y)*u+(2*y-x)*v+m*(u^2-u*v+v^2)) := by
    unfold F at *
    linear_combination hk
  suffices ∃ u v : ZMod p, (k:ZMod p)+(2*x-y)*u+(2*y-x)*v+
      m*(u^2-u*v+v^2)=0 by
    obtain ⟨u,v,h⟩ := this
    obtain ⟨a,rfl⟩ := ZMod.intCast_surjective u
    obtain ⟨b,rfl⟩ := ZMod.intCast_surjective v
    have hd : (p:ℤ) ∣ k+(2*x-y)*a+(2*y-x)*b+m*(a^2-a*b+b^2) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (by push_cast; exact h)
    obtain ⟨t,ht⟩ := hd
    exact ⟨x+m*a,y+m*b,t,by rw [expand,ht]; push_cast; ring⟩
  have hkp := congrArg (fun z : ℤ => (z : ZMod p)) hk
  simp only [hc, Int.cast_mul,Int.cast_natCast] at hkp
  by_cases hm : (m:ZMod p)=0
  · rw [hm,zero_mul] at hkp
    have dn : 2*(x:ZMod p)-y ≠ 0 ∨ 2*(y:ZMod p)-x ≠ 0 := by
      by_contra! e
      have z : 3*(x:ZMod p)=0 := by linear_combination 2*e.1+e.2
      have zx := (mul_eq_zero.mp z).resolve_left h3
      have zy : (y:ZMod p)=0 := by linear_combination 2*zx-e.1
      simp [F,zx,zy,h3] at hkp
    rcases dn with hn|hn
    · exact ⟨-k/(2*(x:ZMod p)-y),0,by rw [hm]; field_simp; ring⟩
    · exact ⟨0,-k/(2*(y:ZMod p)-x),by rw [hm]; field_simp; ring⟩
  · obtain ⟨a,b,hab⟩ := localPoint p hp hp3
    let u := (a-(x:ZMod p))/(m:ZMod p)
    let v := (b-(y:ZMod p))/(m:ZMod p)
    have ha : a = x+m*u := by dsimp [u]; field_simp; ring
    have hb : b = y+m*v := by dsimp [v]; field_simp; ring
    rw [ha,hb] at hab
    refine ⟨u,v,(mul_left_cancel₀ hm ?_)⟩
    unfold F at *
    linear_combination hab-hkp

private theorem globalPoint (n : ℕ) (hn : ¬ 3 ∣ n) : ∃ x y : ZMod n, F x y = 0 := by
  suffices ∃ x y : ℤ, (n:ℤ) ∣ F x y by
    obtain ⟨x,y,h⟩ := this
    exact ⟨x,y,by simpa [F] using (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h⟩
  induction n using induction_on_primes with
  | zero => simp at hn
  | one => exact ⟨0,0,one_dvd _⟩
  | prime_mul p m hp ih =>
    obtain ⟨x,y,k,hk⟩ := ih (fun h => hn (dvd_mul_of_dvd_right h _))
    exact liftStep p m hp (fun e => hn (e ▸ dvd_mul_right _ _)) x y k hk

private abbrev Four := Fin 4 → ℤ
private def S (x : Four) := ∑ i, x i
private def Q (x : Four) := (S x)^2 - 3 * ∑ i, (x i)^2
/-- Reflection on the four shifted bends, with the enclosing bend fixed at -1. -/
private def mv (x : Four) (i : Fin 4) : Four :=
  fun j => if j = i then S x - 2*x i else x j

private theorem sMove (x : Four) (i : Fin 4) : S (mv x i) = 2*S x-3*x i := by
  fin_cases i <;> simp +decide [S,mv,Fin.sum_univ_four] <;> ring

private theorem qMove (x : Four) (i : Fin 4) : Q (mv x i) = Q x := by
  unfold Q
  rw [sMove]
  fin_cases i <;> simp +decide [S,mv,Fin.sum_univ_four] <;> ring

private theorem unmove (x : Four) (i : Fin 4) : mv (mv x i) i = x := by
  funext j
  by_cases h : j=i
  · subst j
    simp [mv,sMove]; ring
  · simp [mv,h]

private theorem movePos (x : Four) (i : Fin 4) (hq : Q x = 6) (hp : ∀ j, 0<x j) :
    ∀ j, 0 < mv x i j := by
  intro j
  by_cases h : j=i
  · subst j
    simp only [mv]
    apply pos_of_mul_pos_right (a := x i) _ (hp i).le
    unfold Q S at *
    simp only [Fin.sum_univ_four] at *
    fin_cases i <;> dsimp at * <;>
      nlinarith [sq_nonneg (x 0-x 1),sq_nonneg (x 0-x 2),sq_nonneg (x 0-x 3),
        sq_nonneg (x 1-x 2),sq_nonneg (x 1-x 3),sq_nonneg (x 2-x 3)]
  · simpa [mv,h] using hp j

private def Realized (x : Four) : Prop :=
  ∃ (w : List (Fin 5)) (e : Equiv.Perm (Fin 4)),
    columnAfter bends w 0 = -1 ∧ columnAfter weightedHeights w 0 = 0 ∧
    ∀ j, columnAfter bends w (e j).succ = x j + 1

private theorem realMove {x : Four} (hx : Realized x) (i : Fin 4) : Realized (mv x i) := by
  obtain ⟨w,e,h0,hz,he⟩ := hx
  have csum : (∑ j : Fin 5, columnAfter bends w j) = S x+3 := by
    rw [Fin.sum_univ_succ,h0,← Equiv.sum_comp e (fun j : Fin 4 => columnAfter bends w j.succ)]
    simp [he,S,Finset.sum_add_distrib]; ring
  simp only [Fin.sum_univ_five] at csum
  refine ⟨(e i).succ::w,e,?_,?_,?_⟩
  · simpa [columnAfter,reflect,Function.update,(Fin.succ_ne_zero _).symm] using h0
  · simpa [columnAfter,reflect,Function.update,(Fin.succ_ne_zero _).symm] using hz
  intro j
  by_cases h : j=i
  · subst j
    simp [columnAfter,reflect,mv,csum,he]
    ring
  · have hn : (e j).succ ≠ (e i).succ := fun hh => h (e.injective (Fin.succ_injective _ hh))
    simp [columnAfter,reflect,mv,h,he]

private theorem rootReal (x : Four) (hp : ∀ j,0<x j) (hs : S x ≤ 6) (hq : Q x = 6) :
    Realized x := by
  have p0:=hp 0; have p1:=hp 1; have p2:=hp 2; have p3:=hp 3
  simp only [Q,S,Fin.sum_univ_four] at hs hq
  generalize h0 : x 0 = a at *
  generalize h1 : x 1 = b at *
  generalize h2 : x 2 = c at *
  generalize h3 : x 3 = d at *
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  have hc : c ≤ 3 := by omega
  have hd : d ≤ 3 := by omega
  have heq : x = ![a,b,c,d] := by
    funext j; fin_cases j <;> assumption
  rw [heq]
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    norm_num at hq <;>
    first
    | exact ⟨[],Equiv.refl _,rfl,rfl,by decide⟩
    | exact ⟨[],Equiv.swap 0 2,rfl,rfl,by decide⟩
    | exact ⟨[],Equiv.swap 0 3,rfl,rfl,by decide⟩
    | exact ⟨[],Equiv.swap 1 2,rfl,rfl,by decide⟩
    | exact ⟨[],Equiv.swap 1 3,rfl,rfl,by decide⟩
    | exact ⟨[],(Equiv.swap 0 2).trans (Equiv.swap 1 3),rfl,rfl,
        by decide⟩

/-- Descent in the sum of the four positive entries ends at a permutation of (1,1,2,2). -/
private theorem reach (x : Four) (hp : ∀ j, 0<x j) (hq : Q x = 6) : Realized x := by
  by_cases h : ∃ i, S x < 3*x i
  · obtain ⟨i,hi⟩ := h
    have hr := reach (mv x i) (movePos x i hq hp) ((qMove x i).trans hq)
    simpa [unmove] using realMove hr i
  · push Not at h
    apply rootReal x hp _ hq
    have term (j : Fin 4) := mul_nonneg (show 0 ≤ x j-1 by have := hp j; omega)
      (sub_nonneg.mpr (h j))
    have eqn := hq
    simp only [Q,S,Fin.sum_univ_four] at *
    nlinarith [term 0,term 1,term 2,term 3]
termination_by (S x).toNat
decreasing_by
  rw [sMove]
  have h0:=hp 0; have h1:=hp 1; have h2:=hp 2; have h3:=hp 3
  have hs : 0 < S x := by simp only [S,Fin.sum_univ_four]; omega
  omega

private theorem liftPoint (n : ℕ) (hn : ¬ 3 ∣ n) (x y : ZMod n) (h : F x y = 0) :
    ∃ a b t : ℤ, (a:ZMod n)=x ∧ (b:ZMod n)=y ∧ F a b = 3*n*t := by
  let e := ZMod.chineseRemainder (Nat.prime_three.coprime_iff_not_dvd.mpr hn)
  obtain ⟨a,ha⟩ := ZMod.intCast_surjective (e.symm (0,x))
  obtain ⟨b,hb⟩ := ZMod.intCast_surjective (e.symm (0,y))
  have ea := congrArg e ha
  have eb := congrArg e hb
  simp only [map_intCast,RingEquiv.apply_symm_apply] at ea eb
  have ha3 : (a:ZMod 3)=0 := congrArg Prod.fst ea
  have hb3 : (b:ZMod 3)=0 := congrArg Prod.fst eb
  have han : (a:ZMod n)=x := congrArg Prod.snd ea
  have hbn : (b:ZMod n)=y := congrArg Prod.snd eb
  have z : ((F a b : ℤ) : ZMod (3*n)) = 0 := by
    apply e.injective
    rw [map_intCast,map_zero]
    apply Prod.ext
    · change ((F a b : ℤ) : ZMod 3) = 0
      simp [F,ha3,hb3]; decide
    · change ((F a b : ℤ) : ZMod n) = 0
      simpa [F,han,hbn] using h
  obtain ⟨t,ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp z
  exact ⟨a,b,t,han,hbn,by simpa using ht⟩

private theorem Fpos (a b : ℤ) : 0 < F a b := by
  unfold F
  nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg (a-b)]

/-- The two offsets determine the remaining three shifted bends once the first one is fixed. -/
private def cluster (n t a b : ℤ) : Four := ![n,t,t+a+n,t+b+n]

private theorem clusterReal (n t a b : ℤ) (hn : 0<n) (ht : F a b = 3*n*t) :
    Realized (cluster n t a b) := by
  apply reach
  · have hpos (u v : ℤ) (he : F u v = 3*n*(t+a+n)) : 0<t+a+n :=
      pos_of_mul_pos_right (he ▸ Fpos u v) (by positivity)
    have ht0 : 0<t := pos_of_mul_pos_right (ht ▸ Fpos a b) (by positivity)
    have ha : 0<t+a+n := hpos (a+2*n) (b+n) (by unfold F at *; linear_combination ht)
    have hb : 0<t+b+n := pos_of_mul_pos_right
      (show 0 < 3*n*(t+b+n) by
        rw [show 3*n*(t+b+n) = F (a+n) (b+2*n) by unfold F at *; linear_combination -ht]
        exact Fpos ..) (by positivity)
    intro j
    fin_cases j <;> assumption
  · simp [Q,S,Fin.sum_univ_four,cluster]
    unfold F at ht
    linear_combination -2*ht

theorem OMA.rootSolution_oeis_a046160_R1_H1 : OMA.R_oeis_a046160_R1.H1 := by
  intro b hb _ hm
  let n := (b-1).toNat
  have hnb : (n:ℤ)=b-1 := by dsimp [n]; omega
  have hn : 0<(n:ℤ) := by omega
  have h3 : ¬ 3 ∣ n := by omega
  obtain ⟨x,y,hy⟩ := globalPoint n h3
  obtain ⟨a,c,t,_,_,ht⟩ := liftPoint n h3 x y hy
  obtain ⟨w,e,_,_,he⟩ := clusterReal n t a c hn ht
  have hw : columnAfter bends w (e 0).succ = b := (he 0).trans (by change (n:ℤ)+1 = b; omega)
  obtain ⟨v,hv,h⟩ := short_word w (e 0).succ
  exact ⟨v,(e 0).succ,hw ▸ hv,(h bends).trans hw⟩

-- Step proof (proverF1i for @YevhenDiachenko0): drop the length bound from the copied theorem.
theorem OMA.solution : OMA.R_oeis_a046160_R1_H1_R1.H1 := by
  intro b hb hne hm
  obtain ⟨w, i, -, h⟩ := OMA.rootSolution_oeis_a046160_R1_H1 b hb hne hm
  exact ⟨w, i, h⟩
