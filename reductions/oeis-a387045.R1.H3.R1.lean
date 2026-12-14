import OMAReductions.R_oeis_a387045_R1

-- The assigned rational shell criterion is by @nixhound. Integer-centered
-- Pythagorean radii were proposed by J. Zhao, arXiv:2609.16081, Section 5.3.
namespace OMA.R_oeis_a387045_R1_H3_R1
open Finset

/-- An interpolation formula for either of the two triangles of a unit cell.
The variance is strictly positive except at the three vertices. -/
theorem interp (A B C X u v P : ℚ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v ≤ u) (hu' : u ≤ 1)
    (ha : A ≤ P) (hb : B ≤ P) (hc : C ≤ P)
    (eqn : X + u*(1-u)+v*(1-v) = (1-u)*A+(u-v)*B+v*C) :
    X ≤ P ∧ (X = P → (u=0 ∨ u=1) ∧ (v=0 ∨ v=1)) := by
  have wu := mul_nonneg hu (sub_nonneg.mpr hu')
  have wv := mul_nonneg hv (sub_nonneg.mpr (hv'.trans hu'))
  have h := calc
    (1-u)*A+(u-v)*B+v*C ≤ (1-u)*P+(u-v)*P+v*P := by
      gcongr
    _ = P := by ring
  refine ⟨by linarith, fun he => ?_⟩
  have eu : u*(1-u)=0 := by linarith
  have ev : v*(1-v)=0 := by linarith
  constructor
  · rcases mul_eq_zero.mp eu with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  · rcases mul_eq_zero.mp ev with h|h
    · exact Or.inl h
    · exact Or.inr (by linarith)

theorem tri (a b u v P : ℚ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hvu : v ≤ u) (hu' : u ≤ 1)
    (h0 : a^2+b^2 ≤ P) (h1 : (a-1)^2+b^2 ≤ P) (h2 : (a-1)^2+(b-1)^2 ≤ P) :
    (a-u)^2+(b-v)^2 ≤ P ∧ ((a-u)^2+(b-v)^2=P →
      (u=0 ∨ u=1) ∧ (v=0 ∨ v=1)) := by
  exact interp _ _ _ _ _ _ _ hu hv hvu hu' h0 h1 h2 (by ring)

/-- Both boundary conventions are invariant under integral translation of the center. -/
theorem translate (a b : ℚ) (i j : ℤ) (test : ℚ → Prop) :
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2)} =
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-(a-i))^2+((p.2:ℚ)-(b-j))^2)} := by
  apply Set.ncard_congr (fun p _ => (p.1-i,p.2-j))
  · rintro ⟨x,y⟩ h
    change test (((↑(x-i):ℚ)-(a-i))^2+((↑(y-j):ℚ)-(b-j))^2)
    simpa using h
  · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ e
    simpa using e
  · rintro ⟨x,y⟩ h
    refine ⟨(x+i,y+j), ?_, by simp⟩
    change test (((↑(x+i):ℚ)-a)^2+((↑(y+j):ℚ)-b)^2)
    simp only [Set.mem_ofPred_eq] at h
    convert h using 2 <;> push_cast <;> ring

theorem boxBound {D B P : ℤ} {x y : ℚ} (hD : 0<D) (hB : 0<B)
    (hP : P<(D*B)^2) (hx : 0 ≤ x) (hx' : x ≤ D) (hy : 0 ≤ y) (hy' : y ≤ D)
    (p : ℤ×ℤ) (hp : ((D:ℚ)*p.1-x)^2+((D:ℚ)*p.2-y)^2 ≤ P) :
    p ∈ (Icc (-B) (B+1) ×ˢ Icc (-B) (B+1)) := by
  have hd : (0:ℚ)<D := by exact_mod_cast hD
  have hb : (0:ℚ)<B := by exact_mod_cast hB
  have hs : (P:ℚ)<((D:ℚ)*B)^2 := by exact_mod_cast hP
  have bounds (z : ℤ) (w : ℚ) (hw : 0 ≤ w) (hw' : w ≤ D)
      (hz : ((D:ℚ)*z-w)^2 < ((D:ℚ)*B)^2) : -B ≤ z ∧ z ≤ B+1 := by
    have e : -(D*B:ℚ)<D*z-w ∧ D*z-w < D*B := abs_lt.mp (by
      rw [← abs_of_pos (mul_pos hd hb)]
      exact (sq_lt_sq).mp hz)
    constructor
    · by_contra! h
      have hh : (z:ℚ)< -(B:ℚ) := by exact_mod_cast h
      nlinarith only [e.1,hw,mul_lt_mul_of_pos_left hh hd]
    · by_contra! h
      have hh : (B:ℚ)+1<z := by exact_mod_cast h
      nlinarith only [e.2,hw',mul_lt_mul_of_pos_left hh hd]
  exact mem_product.mpr ⟨mem_Icc.mpr (bounds _ _ hx hx' (by linarith [sq_nonneg ((D:ℚ)*p.2-y)])),
    mem_Icc.mpr (bounds _ _ hy hy' (by linarith [sq_nonneg ((D:ℚ)*p.1-x)]))⟩

theorem fold_x (a b : ℚ) (test : ℚ → Prop) :
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2)} =
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-|a|)^2+((p.2:ℚ)-b)^2)} := by
  rcases le_total 0 a with ha|ha
  · rw [abs_of_nonneg ha]
  rw [abs_of_nonpos ha]
  apply Set.ncard_congr (fun p _ => (-p.1,p.2))
  · rintro ⟨x,y⟩ h
    change test (((↑(-x):ℚ)- -a)^2+((y:ℚ)-b)^2)
    simp only [Set.mem_ofPred_eq] at h
    convert h using 2 <;> push_cast <;> ring
  · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ e; simpa using e
  · rintro ⟨x,y⟩ h
    refine ⟨(-x,y), ?_, by simp⟩
    change test (((↑(-x):ℚ)-a)^2+((y:ℚ)-b)^2)
    simp only [Set.mem_ofPred_eq] at h
    convert h using 2 <;> push_cast <;> ring

theorem swap_xy (a b : ℚ) (test : ℚ → Prop) :
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2)} =
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-b)^2+((p.2:ℚ)-a)^2)} := by
  apply Set.ncard_congr (fun p _ => p.swap)
  · rintro ⟨x,y⟩ h; simpa [add_comm] using h
  · exact fun _ _ _ _ e => Prod.swap_injective e
  · rintro ⟨x,y⟩ h; exact ⟨(y,x), by simpa [add_comm] using h, rfl⟩

theorem unit_square (a b : ℚ) : ∃ c d : ℚ, 0 ≤ c ∧ c ≤ 1/2 ∧ 0 ≤ d ∧ d ≤ 1/2 ∧
    ∀ test : ℚ → Prop,
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2)} =
    Set.ncard {p : ℤ×ℤ | test (((p.1:ℚ)-c)^2+((p.2:ℚ)-d)^2)} := by
  let i := ⌊a+1/2⌋
  let j := ⌊b+1/2⌋
  have hh (t : ℚ) : |t-(⌊t+1/2⌋:ℤ)| ≤ 1/2 := by
    apply abs_le.mpr
    constructor <;> linarith [Int.floor_le (t+1/2),Int.lt_floor_add_one (t+1/2)]
  refine ⟨|a-i|,|b-j|,abs_nonneg _,hh a,abs_nonneg _,hh b, fun f => ?_⟩
  exact (translate a b i j f).trans ((fold_x _ _ f).trans ((swap_xy _ _ f).trans
    ((fold_x _ _ f).trans (swap_xy _ _ f))))

theorem cell_index {M : ℕ} (hm : 0<M) {x : ℚ} (hx : 0 ≤ x) (hx' : x ≤ M) :
    ∃ i : Fin M, (i.val:ℚ) ≤ x ∧ x ≤ i.val+1 := by
  by_cases h : x=(M:ℚ)
  · subst x
    refine ⟨⟨M-1, by omega⟩, ?_, ?_⟩
    · exact_mod_cast (show M-1 ≤ M by omega)
    · exact_mod_cast (show M ≤ M-1+1 by omega)
  · have hf := Int.floor_le x
    have hg := Int.lt_floor_add_one x
    have h0 : 0 ≤ ⌊x⌋ := Int.floor_nonneg.mpr hx
    have hM : ⌊x⌋ < (M:ℤ) := (Int.floor_lt).mpr (lt_of_le_of_ne hx' h)
    have hcast : ((⌊x⌋.toNat:ℕ):ℚ) = ⌊x⌋ := by exact_mod_cast Int.toNat_of_nonneg h0
    refine ⟨⟨⌊x⌋.toNat,by omega⟩, ?_, ?_⟩
    · change (⌊x⌋.toNat:ℚ) ≤ x; simpa only [hcast] using hf
    · change x ≤ (⌊x⌋.toNat:ℚ)+1; simpa only [hcast] using hg.le


theorem finite_count {D B P : ℤ} {x y : ℚ} (hD : 0<D) (hB : 0<B)
    (hP : P<(D*B)^2) (hx : 0 ≤ x) (hx' : x ≤ D) (hy : 0 ≤ y) (hy' : y ≤ D)
    (f : ℚ → Prop) [DecidablePred f] (hf : ∀ t, f t → t ≤ P) :
    Set.ncard {p : ℤ×ℤ | f (((D:ℚ)*p.1-x)^2+((D:ℚ)*p.2-y)^2)} =
    (((Icc (-B) (B+1) ×ˢ Icc (-B) (B+1))).filter
      (fun p : ℤ×ℤ => f (((D:ℚ)*p.1-x)^2+((D:ℚ)*p.2-y)^2))).card := by
  rw [← Set.ncard_coe_finset]
  congr 1; ext p
  simp only [Set.mem_ofPred_eq,mem_coe,mem_filter]
  exact ⟨fun h => ⟨boxBound hD hB hP hx hx' hy hy' p (hf _ h),h⟩,And.right⟩

/-- A certificate uses integer squared distances only. For each small square
the two closed triple intersections are checked on its rising diagonal.
A strict gap at a grid vertex is checked separately. -/
theorem mesh {M lo hi : ℕ} {P B : ℤ} (hm : 0<M) (hB : 0<B) (hP : 0<P)
    (bound : P<((2*(M:ℤ))*B)^2) :
    let D : ℤ := 2*M
    let S := Icc (-B) (B+1) ×ˢ Icc (-B) (B+1)
    let e (i j : ℤ) (p : ℤ×ℤ) := (D*p.1-i)^2+(D*p.2-j)^2
    let o (i j : ℤ) := (S.filter (fun p => e i j p<P)).card
    let c (i j u v : ℤ) := (S.filter (fun p => e i j p ≤ P ∧
      e (i+1) (j+1) p ≤ P ∧ e (i+u) (j+v) p ≤ P)).card
    (∃ i j : Fin (M+1), o i.val j.val < lo) →
    (∀ i j : Fin (M+1), o i.val j.val < lo ∨ hi < o i.val j.val) →
    (∀ i j : Fin M, hi < c i.val j.val 1 0 ∧ hi < c i.val j.val 0 1) →
    ∀ k, lo ≤ k → k ≤ hi →
      let T : ℚ := P/(D:ℚ)^2
      0<T ∧
      (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<T}<k) ∧
      ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<T} ≠ k ∧
        k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2 ≤ T} := by
  intro D S e o c small vertices faces k hlo hhi
  have hd : 0<D := by dsimp [D]; omega
  have hdq : (0:ℚ)<D := by exact_mod_cast hd
  let T : ℚ := P/(D:ℚ)^2
  let E (x y : ℚ) (p : ℤ×ℤ) := ((D:ℚ)*p.1-x)^2+((D:ℚ)*p.2-y)^2
  have ev (i j : ℤ) (p : ℤ×ℤ) : E i j p = (e i j p:ℚ) := by dsimp [E,e]; push_cast; ring
  have sc (a b : ℚ) (p : ℤ×ℤ) :
      (((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2)*(D:ℚ)^2=E (D*a) (D*b) p := by dsimp [E]; ring
  have scaleO (a b : ℚ) : {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<T} =
      {p | E (D*a) (D*b) p<P} := by ext p; simp only [Set.mem_ofPred_eq,T,lt_div_iff₀ (sq_pos_of_pos hdq),sc]
  have scaleC (a b : ℚ) : {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2 ≤ T} =
      {p | E (D*a) (D*b) p ≤ P} := by ext p; simp only [Set.mem_ofPred_eq,T,le_div_iff₀ (sq_pos_of_pos hdq),sc]
  have vertex (i j : Fin (M+1)) :
      Set.ncard {p | E i.val j.val p<P}=o i.val j.val := by
    have I : (i.val:ℚ) ≤ D := by exact_mod_cast (show (i.val:ℤ) ≤ D by dsimp [D]; omega)
    have J : (j.val:ℚ) ≤ D := by exact_mod_cast (show (j.val:ℤ) ≤ D by dsimp [D]; omega)
    rw [finite_count hd hB bound (by positivity) I (by positivity) J (· < (P:ℚ)) (fun _ h => h.le)]
    dsimp only [o]
    congr 1; apply filter_congr; intro p _
    change E (i.val:ℤ) (j.val:ℤ) p < (P:ℚ) ↔ _
    rw [ev]; exact_mod_cast Iff.rfl
  refine ⟨div_pos (by exact_mod_cast hP) (sq_pos_of_pos hdq), ?_, fun a b => ?_⟩
  · obtain ⟨i,j,h⟩ := small
    refine ⟨i.val/(D:ℚ),j.val/(D:ℚ),?_⟩
    rw [scaleO, show (D:ℚ)*(i.val/D) = i.val by field_simp, show (D:ℚ)*(j.val/D) = j.val by field_simp, vertex]; exact h.trans_le hlo
  obtain ⟨a',b',ha0,ha1,hb0,hb1,iso⟩ := unit_square a b
  rw [iso (· < T),iso (· ≤ T),scaleO,scaleC]
  let x : ℚ := D*a'
  let y : ℚ := D*b'
  have dd : (D:ℚ)=2*(M:ℚ) := by dsimp [D]; push_cast; rfl
  have hx : 0 ≤ x := mul_nonneg hdq.le ha0
  have hy : 0 ≤ y := mul_nonneg hdq.le hb0
  have hx' : x ≤ M := by dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left ha1 hdq.le]
  have hy' : y ≤ M := by dsimp [y]; nlinarith [mul_le_mul_of_nonneg_left hb1 hdq.le]
  obtain ⟨i,ix,xi⟩ := cell_index hm hx hx'
  obtain ⟨j,jy,yj⟩ := cell_index hm hy hy'
  let u := x-i.val
  let v := y-j.val
  have hu : 0 ≤ u := sub_nonneg.mpr ix
  have hv : 0 ≤ v := sub_nonneg.mpr jy
  have hu' : u ≤ 1 := by dsimp [u]; linarith
  have hv' : v ≤ 1 := by dsimp [v]; linarith
  let h := decide (v ≤ u)
  let A : Finset (ℤ×ℤ) := S.filter (fun p => e i.val j.val p ≤ P ∧
    e (i.val+1) (j.val+1) p ≤ P ∧ e (i.val+(if h then 1 else 0)) (j.val+(if h then 0 else 1)) p ≤ P)
  have size : hi<A.card := by
    by_cases H : v ≤ u
    · simpa [A,h,H,c] using (faces i j).1
    · simpa [A,h,H,c] using (faces i j).2
  have inside (p : ℤ×ℤ) (hp : p∈A) :
      E x y p ≤ P ∧ (E x y p=P → (u=0 ∨ u=1) ∧ (v=0 ∨ v=1)) := by
    obtain ⟨_,f,g,l⟩ := mem_filter.mp hp
    let X : ℚ := D*p.1-i.val
    let Y : ℚ := D*p.2-j.val
    have p0 : X^2+Y^2 ≤ P := by
      change E (i.val:ℤ) (j.val:ℤ) p ≤ P
      rw [ev]; exact_mod_cast f
    have p2 : (X-1)^2+(Y-1)^2 ≤ P := by
      convert (show (e (i.val+1) (j.val+1) p:ℚ) ≤ P by exact_mod_cast g) using 1 <;> dsimp [X,Y,e] <;> push_cast <;> ring
    have ex : E x y p=(X-u)^2+(Y-v)^2 := by dsimp [E,X,Y,u,v]; ring
    rw [ex]
    by_cases H : v ≤ u
    · have l' : e (i.val+1) j.val p ≤ P := by simpa [h,H] using l
      have p1 : (X-1)^2+Y^2 ≤ P := by
        convert (show (e (i.val+1) j.val p:ℚ) ≤ P by exact_mod_cast l') using 1 <;> dsimp [X,Y,e] <;> push_cast <;> ring
      exact tri X Y u v P hu hv H hu' p0 p1 p2
    · have l' : e i.val (j.val+1) p ≤ P := by simpa [h,H] using l
      have p1 : (Y-1)^2+X^2 ≤ P := by
        convert (show (e i.val (j.val+1) p:ℚ) ≤ P by exact_mod_cast l') using 1 <;> dsimp [X,Y,e] <;> push_cast <;> ring
      obtain ⟨h0,h1⟩ := tri Y X v u P hv hu (le_of_not_ge H) hv' (by linarith) p1 (by linarith)
      rw [add_comm] at h0 h1
      exact ⟨h0,fun t => (h1 t).symm⟩
  have fin : {p | E x y p ≤ (P:ℚ)}.Finite := S.finite_toSet.subset (fun p hp =>
    boxBound hd hB bound hx (by linarith) hy (by linarith) p hp)
  have dom (f : ℚ → Prop) (sub : ∀ p ∈ A, f (E x y p)) (sf : ∀ t, f t → t ≤ P) :
      hi<Set.ncard {p | f (E x y p)} :=
    size.trans_le (by rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard sub (fin.subset (fun p hp => sf _ hp)))
  constructor
  · by_cases both : (u=0 ∨ u=1) ∧ (v=0 ∨ v=1)
    · have corner (z : ℚ) (m : Fin M) (h : z-m.val=0 ∨ z-m.val=1) :
          ∃ l : Fin (M+1), z=l.val := by
        rcases h with h|h
        · exact ⟨⟨m.val,by omega⟩,by dsimp; linarith⟩
        · exact ⟨⟨m.val+1,by omega⟩,by dsimp; push_cast; linarith⟩
      obtain ⟨s,hs⟩ := corner x i both.1
      obtain ⟨t,ht⟩ := corner y j both.2
      change Set.ncard {p | E x y p<P} ≠ k
      rw [hs,ht,vertex]; rcases vertices s t with l|l <;> omega
    · exact (hhi.trans_lt (dom (· < P) (fun p hp => lt_of_le_of_ne (inside p hp).1
        (fun eq => both ((inside p hp).2 eq))) (fun _ t => t.le))).ne'
  · exact hhi.trans_lt (dom (· ≤ P) (fun p hp => (inside p hp).1) (fun _ t => t))


/-- Integral square sums at dyadic height force the same denominator into
both coordinates. The induction is the obstruction 1+1 ≠ 0 modulo 4. -/
theorem dyadic_div (n : ℕ) (a b t : ℤ)
    (h : a^2+b^2=(2^n:ℤ)^2*t) : (2^n:ℤ) ∣ a ∧ (2^n:ℤ) ∣ b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have dm : ∀ x : ℤ, x^2%4 = x%2 := by
      intro x
      have q := Int.emod_add_mul_ediv x 2
      have eqn : x^2=(x%2)^2+4*(x%2*(x/2)+(x/2)^2) := by
        linear_combination (x+x%2+2*(x/2))*q.symm
      rw [eqn,Int.add_mul_emod_self_left]
      rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;> rw [h] <;> decide
    have r : (a^2+b^2)%4=0 := by
      rw [h,pow_succ]; ring_nf; omega
    rw [Int.add_emod,dm,dm] at r
    have ha : a%2=0 := by omega
    have hb : b%2=0 := by omega
    have ea : a=2*(a/2) := by omega
    have eb : b=2*(b/2) := by omega
    have h' : (a/2)^2+(b/2)^2=(2^n:ℤ)^2*t := by
      rw [ea,eb,pow_succ (2:ℤ) n] at h; linarith only [h]
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ih _ _ h'
    constructor
    · exact ⟨u,by rw [ea,hu,pow_succ]; ring⟩
    · exact ⟨v,by rw [eb,hv,pow_succ]; ring⟩

/-- At integral squared radius, no nonintegral dyadic mesh vertex carries
a boundary point. Thus closed and open counts coincide at those vertices. -/
theorem dyadic_vertex (n : ℕ) (i j T : ℤ) (h : ¬((2^n:ℤ) ∣ i ∧ (2^n:ℤ) ∣ j)) :
    ∀ p : ℤ×ℤ, ((2^n:ℤ)*p.1-i)^2+((2^n:ℤ)*p.2-j)^2 ≤ (2^n:ℤ)^2*T ↔
      ((2^n:ℤ)*p.1-i)^2+((2^n:ℤ)*p.2-j)^2 < (2^n:ℤ)^2*T := by
  intro p
  refine ⟨fun hp => hp.lt_of_ne (fun eq => ?_), fun hp => hp.le⟩
  obtain ⟨ha,hb⟩ := dyadic_div n _ _ _ eq
  exact h ⟨by simpa using dvd_sub (dvd_mul_right (2^n:ℤ) p.1) ha,
    by simpa using dvd_sub (dvd_mul_right (2^n:ℤ) p.2) hb⟩

/-- The lower bound on both triangles is inherited by every incident
vertex, including the two off-diagonal corners of each square. -/
theorem vertex_closed {M k : ℕ} (hm : 0<M) {S : Finset (ℤ×ℤ)} (f : ℤ → ℤ → ℤ×ℤ → Prop)
    [∀ i j, DecidablePred (f i j)]
    (faces : ∀ i j : Fin M, ∀ b : Bool, k < (S.filter (fun p =>
      f i.val j.val p ∧ f (i.val+1) (j.val+1) p ∧
        f (i.val+(if b then 1 else 0)) (j.val+(if b then 0 else 1)) p)).card) :
    ∀ i j : Fin (M+1), k < (S.filter (fun p => f i.val j.val p)).card := by
  intro i j
  have adj (a : Fin (M+1)) : ∃ t : Fin M, (a.val:ℤ)=t.val ∨ (a.val:ℤ)=t.val+1 := by
    by_cases h : a.val<M
    · exact ⟨⟨a.val,h⟩,Or.inl rfl⟩
    · exact ⟨⟨M-1,by omega⟩,Or.inr (by dsimp; omega)⟩
  obtain ⟨s,hs⟩ := adj i
  obtain ⟨t,ht⟩ := adj j
  rcases hs with hs|hs <;> rcases ht with ht|ht <;> rw [hs,ht]
  · exact (faces s t true).trans_le (card_le_card (monotone_filter_right _ fun _ _ h => h.1))
  · exact (faces s t false).trans_le (card_le_card (monotone_filter_right _ fun _ _ h => by simpa using h.2.2))
  · exact (faces s t true).trans_le (card_le_card (monotone_filter_right _ fun _ _ h => by simpa using h.2.2))
  · exact (faces s t true).trans_le (card_le_card (monotone_filter_right _ fun _ _ h => h.2.1))

theorem dyadic_vertices {M k n : ℕ} (hm : 0<M) (hd : 2*(M:ℤ)=2^n)
    (S : Finset (ℤ×ℤ)) (T : ℤ) :
    let D : ℤ := 2*M
    let P := D^2*T
    let e (i j : ℤ) (p : ℤ×ℤ) := (D*p.1-i)^2+(D*p.2-j)^2
    let o (i j : ℤ) := (S.filter (fun p => e i j p<P)).card
    let c (i j u v : ℤ) := (S.filter (fun p => e i j p≤P ∧
      e (i+1) (j+1) p≤P ∧ e (i+u) (j+v) p≤P)).card
    o 0 0 < k → (∀ i j : Fin M, k<c i.val j.val 1 0 ∧ k<c i.val j.val 0 1) →
    ∀ i j : Fin (M+1), o i.val j.val < k ∨ k < o i.val j.val := by
  intro D P e o c small faces i j
  by_cases origin : (i.val:ℤ)=0 ∧ (j.val:ℤ)=0
  · exact Or.inl (by simpa only [origin.1,origin.2] using small)
  right
  have v := vertex_closed hm (S:=S) (fun s t p => e s t p≤P) (fun s t b => by
    cases b
    · exact (faces s t).2
    · exact (faces s t).1) i j
  have miss : ¬((2^n:ℤ)∣i.val ∧ (2^n:ℤ)∣j.val) := by
    rw [← hd]
    intro h
    apply origin
    constructor
    · by_contra! hne
      have hh := Int.le_of_dvd (show 0<(i.val:ℤ) by omega) h.1
      omega
    · by_contra! hne
      have hh := Int.le_of_dvd (show 0<(j.val:ℤ) by omega) h.2
      omega
  convert v using 2
  apply filter_congr; intro p _
  exact (by simpa only [e,P,D,hd] using (dyadic_vertex n i.val j.val T miss p).symm)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All rational centers are covered at squared radius 5/2. -/
theorem gaps_5_6 (k : ℕ) (hl : 5≤k) (hh : k≤6) :
    (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(5/2:ℚ)}<k) ∧
    ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(5/2:ℚ)}≠k ∧
      k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤(5/2:ℚ)} := by
  rw [← show ((10:ℤ):ℚ)/((2*(1:ℤ):ℤ):ℚ)^2 = (5/2:ℚ) by norm_num]
  exact (mesh (M:=1) (P:=10) (B:=2) (lo:=5) (hi:=6)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k hl hh).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All rational centers are covered at squared radius 25/1. -/
theorem gaps_70_72 (k : ℕ) (hl : 70≤k) (hh : k≤72) :
    (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(25/1:ℚ)}<k) ∧
    ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(25/1:ℚ)}≠k ∧
      k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤(25/1:ℚ)} := by
  rw [← show ((400:ℤ):ℚ)/((2*(2:ℤ):ℤ):ℚ)^2 = (25/1:ℚ) by norm_num]
  exact (mesh (M:=2) (P:=400) (B:=6) (lo:=70) (hi:=72)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k hl hh).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All rational centers are covered at squared radius 25/2. -/
theorem gaps_33_35 (k : ℕ) (hl : 33≤k) (hh : k≤35) :
    (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(25/2:ℚ)}<k) ∧
    ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(25/2:ℚ)}≠k ∧
      k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤(25/2:ℚ)} := by
  rw [← show ((200:ℤ):ℚ)/((2*(2:ℤ):ℤ):ℚ)^2 = (25/2:ℚ) by norm_num]
  exact (mesh (M:=2) (P:=200) (B:=4) (lo:=33) (hi:=35)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k hl hh).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All rational centers are covered at squared radius 65/2. -/
theorem gaps_97_98 (k : ℕ) (hl : 97≤k) (hh : k≤98) :
    (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(65/2:ℚ)}<k) ∧
    ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(65/2:ℚ)}≠k ∧
      k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤(65/2:ℚ)} := by
  rw [← show ((2080:ℤ):ℚ)/((2*(4:ℤ):ℤ):ℚ)^2 = (65/2:ℚ) by norm_num]
  exact (mesh (M:=4) (P:=2080) (B:=6) (lo:=97) (hi:=98)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k hl hh).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All rational centers are covered at squared radius 85/2. -/
theorem gaps_125_128 (k : ℕ) (hl : 125≤k) (hh : k≤128) :
    (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(85/2:ℚ)}<k) ∧
    ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(85/2:ℚ)}≠k ∧
      k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤(85/2:ℚ)} := by
  rw [← show ((2720:ℤ):ℚ)/((2*(4:ℤ):ℤ):ℚ)^2 = (85/2:ℚ) by norm_num]
  exact (mesh (M:=4) (P:=2720) (B:=7) (lo:=125) (hi:=128)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k hl hh).2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
/-- All rational centers are covered at squared radius 169/1. -/
theorem gaps_518_520 (k : ℕ) (hl : 518≤k) (hh : k≤520) :
    (∃ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(169/1:ℚ)}<k) ∧
    ∀ a b : ℚ, Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2<(169/1:ℚ)}≠k ∧
      k<Set.ncard {p : ℤ×ℤ | ((p.1:ℚ)-a)^2+((p.2:ℚ)-b)^2≤(169/1:ℚ)} := by
  rw [← show ((10816:ℤ):ℚ)/((2*(4:ℤ):ℤ):ℚ)^2 = (169/1:ℚ) by norm_num]
  exact (mesh (M:=4) (P:=10816) (B:=14) (lo:=518) (hi:=520)
    (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) k hl hh).2

/-- Coarse arithmetic candidates at integral radii. Compare the origin, the
edge midpoint and the square center using sums of two integral squares. -/
def H1 : Prop :=
  Set.Infinite {k : ℕ | ∃ R : ℕ, 0<R ∧
    let B : ℤ := R+1
    let S := Icc (-B) (B+1) ×ˢ Icc (-B) (B+1)
    let e (i j : ℤ) (p : ℤ×ℤ) := (2*p.1-i)^2+(2*p.2-j)^2
    let P : ℤ := (2*(R:ℤ))^2
    (S.filter (fun p => e 0 0 p<P)).card<k ∧
    k<(S.filter (fun p => e 0 0 p≤P)).card ∧
    k<(S.filter (fun p => e 1 0 p<P)).card ∧
    k<(S.filter (fun p => e 1 1 p<P)).card}

/-- Cofinality of successful finite triangle covers among the coarse candidate
ranks: the refined certificate may use a different squared radius. All tests
in a proposed refined certificate are finite integer sums. -/
def H2 : Prop :=
  ∀ (k R : ℕ), 0<R →
    let A : ℤ := R+1
    let V := Icc (-A) (A+1) ×ˢ Icc (-A) (A+1)
    let s (i j : ℤ) (p : ℤ×ℤ) := (2*p.1-i)^2+(2*p.2-j)^2
    let Q : ℤ := (2*(R:ℤ))^2
    (V.filter (fun p => s 0 0 p<Q)).card<k →
    k<(V.filter (fun p => s 0 0 p≤Q)).card →
    k<(V.filter (fun p => s 1 0 p<Q)).card →
    k<(V.filter (fun p => s 1 1 p<Q)).card →
    ∃ (l M n : ℕ) (B T : ℤ), k≤l ∧ 0<M ∧ 2*(M:ℤ)=2^n ∧ 0<B ∧ 0<T ∧ T<B^2 ∧
    let D : ℤ := 2*M
    let P := D^2*T
    let S := Icc (-B) (B+1) ×ˢ Icc (-B) (B+1)
    let e (i j : ℤ) (p : ℤ×ℤ) := (D*p.1-i)^2+(D*p.2-j)^2
    let c (i j u v : ℤ) := (S.filter (fun p => e i j p≤P ∧
      e (i+1) (j+1) p≤P ∧ e (i+u) (j+v) p≤P)).card
    (S.filter (fun p => e 0 0 p<P)).card<l ∧
    (∀ i j : Fin M, l < c i.val j.val 1 0 ∧ l < c i.val j.val 0 1)

theorem main : H1 → H2 → OMA.R_oeis_a387045_R1.H3 := by
  intro many refineMesh
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨k,⟨R,hR,b,a,s,t⟩,hK⟩ := Set.infinite_iff_exists_gt.mp many N
  obtain ⟨l,M,n,B,T,hkl,hm,hd,hB,hT,hBox,hOrigin,fs⟩ := refineMesh k R hR b a s t
  let D : ℤ := 2*M
  let S := Icc (-B) (B+1) ×ˢ Icc (-B) (B+1)
  have hD : 0<D := by dsimp [D]; omega
  have hp := mul_pos (sq_pos_of_pos hD) hT
  have hb : D^2*T<(D*B)^2 := by rw [mul_pow D B 2]; exact mul_lt_mul_of_pos_left hBox (sq_pos_of_pos hD)
  have vs := dyadic_vertices hm hd S T hOrigin fs
  let z : Fin (M+1) := ⟨0,by omega⟩
  refine ⟨l,⟨((D^2*T:ℤ):ℚ)/(D:ℚ)^2,?_⟩,hK.trans_le hkl⟩
  exact mesh hm hB hp hb ⟨z,z,hOrigin⟩ vs fs l le_rfl le_rfl
end OMA.R_oeis_a387045_R1_H3_R1
