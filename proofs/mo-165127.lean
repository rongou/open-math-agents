import OMAStatements.S_mo_165127

noncomputable section
open Finset MulAction
open scoped BigOperators Polynomial
namespace OMA.S_mo_165127

theorem count_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) (v : Option F → F) :
    points v = Fintype.card F + 1 + ∑ x, quadraticChar F (v x) := by
  unfold points
  have hf (x : Option F) : ((Finset.univ.filter (fun y : F => y^2 = v x)).card : ℤ) =
      quadraticChar F (v x) + 1 := by
    simpa using quadraticChar_card_sqrts h (v x)
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp
  <;> ring

theorem twist_count {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) (v : Option F → F) {c : F} (hc : quadraticChar F c = -1) :
    points v + points (fun x => c*v x) = 2*((Fintype.card F : ℤ)+1) := by
  simp_rw [count_eq h,map_mul,hc,neg_one_mul,Finset.sum_neg_distrib]
  ring

def deviation {F : Type*} [Field F] [Fintype F] [DecidableEq F] (a b : F) : ℤ :=
  ∑ x : F, quadraticChar F (x^3+a*x+b)

theorem cubic_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) (a b : F) :
    cubicPoints a b = Fintype.card F + 1 + deviation a b := by
  unfold cubicPoints
  rw [count_eq h, Fintype.sum_option]
  simp [deviation]

theorem translated {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : ringChar F ≠ 2) (c : F) :
    ∑ b : F, quadraticChar F (c+b) = 0 :=
  (Equiv.sum_comp (Equiv.addLeft c) (quadraticChar F)).trans (quadraticChar_sum_zero h)

theorem total_first {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) :
    ∑ v : F × F, deviation v.1 v.2 = 0 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro a _
  unfold deviation
  rw [Finset.sum_comm]
  simp only [translated h,Finset.sum_const_zero]

theorem square_character {F : Type*} [Field F] [Fintype F] [DecidableEq F] (x : F) :
    quadraticChar F x ^ 2 = if x = 0 then 0 else 1 := by
  classical
  split_ifs with h
  · simp [h]
  · exact quadraticChar_sq_one h

theorem square_sum {F : Type*} [Field F] [Fintype F] [DecidableEq F] :
    ∑ u : F, quadraticChar F u ^ 2 = (Fintype.card F : ℤ) - 1 := by
  have he (u : F) : quadraticChar F u ^ 2 = 1 - (if u = 0 then 1 else 0 : ℤ) := by
    rw [square_character]; split <;> simp
  simp_rw [he]
  simp [Finset.sum_sub_distrib]

/-- At two distinct abscissas, values of a short cubic are independent uniform
field elements under uniform choice of its linear and constant coefficients. -/
def pairEval {F : Type*} [Field F] (x y : F) (h : x ≠ y) : F × F ≃ F × F where
  toFun v := (x^3+v.1*x+v.2, y^3+v.1*y+v.2)
  invFun z :=
    let a := ((z.1-z.2) - (x^3-y^3))/(x-y)
    (a,z.1-x^3-a*x)
  left_inv := by
    rintro ⟨a,b⟩
    dsimp
    have ha : ((x^3+a*x+b-(y^3+a*y+b))-(x^3-y^3))/(x-y)=a := by
      apply (div_eq_iff (sub_ne_zero.mpr h)).2
      ring
    rw [ha]
    ring_nf
  right_inv := by
    rintro ⟨u,v⟩
    apply Prod.ext <;> dsimp <;> field_simp [sub_ne_zero.mpr h] <;> ring

theorem kernel_total {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) (x y : F) :
    ∑ v : F × F, quadraticChar F (x^3+v.1*x+v.2) * quadraticChar F (y^3+v.1*y+v.2) =
      if x=y then (Fintype.card F : ℤ) * (Fintype.card F-1 : ℤ) else 0 := by
  classical
  split_ifs with e
  · subst y
    rw [Fintype.sum_prod_type]
    simp_rw [← pow_two]
    have hs (a : F) : ∑ b : F, quadraticChar F (x^3+a*x+b)^2 = (Fintype.card F : ℤ)-1 :=
      (Equiv.sum_comp (Equiv.addLeft (x^3+a*x)) (fun b => quadraticChar F b ^ 2)).trans square_sum
    simp only [hs,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  · have hr := (pairEval x y e).sum_comp (fun z : F × F => quadraticChar F z.1 * quadraticChar F z.2)
    change (∑ v : F × F, quadraticChar F ((pairEval x y e v).1) * quadraticChar F ((pairEval x y e v).2)) = 0
    rw [hr, Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,quadraticChar_sum_zero h,mul_zero,Finset.sum_const_zero]

theorem total_second {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) :
    ∑ v : F × F, (deviation v.1 v.2)^2 = (Fintype.card F : ℤ)^2 * (Fintype.card F-1 : ℤ) := by
  classical
  unfold deviation
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans (Finset.sum_congr rfl (fun x _ => Finset.sum_comm))
  simp_rw [kernel_total h]
  simp
  <;> ring

theorem smooth_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F] {a b : F} (h2 : (2:F) ≠ 0) :
    (a,b) ∈ smooth F ↔ ¬∃ x y : F, y^2=x^3+a*x+b ∧ 2*y=0 ∧ 3*x^2+a=0 := by
  classical
  simp only [smooth,Finset.mem_compl,Finset.mem_image,Finset.mem_univ,true_and]
  apply not_congr
  constructor
  · rintro ⟨r,he⟩
    obtain ⟨rfl,rfl⟩ : -(3*r^2)=a ∧ 2*r^3=b := Prod.mk.inj he
    exact ⟨r,0,by ring,by ring,by ring⟩
  · rintro ⟨x,y,hy,hy0,hx⟩
    have hy' : y=0 := (mul_eq_zero.mp hy0).resolve_left h2
    subst y
    refine ⟨x,Prod.ext ?_ ?_⟩ <;> dsimp [singularPair]
    · linear_combination -hx
    · linear_combination hy + x*hx

theorem singular_inj {F : Type*} [Field F] (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) :
    Function.Injective (singularPair (F:=F)) := by
  intro r s e
  have h := Prod.mk.inj e
  have hs : r^2=s^2 := mul_left_cancel₀ h3 (neg_inj.mp h.1)
  have hc : r^3=s^3 := mul_left_cancel₀ h2 h.2
  by_cases hz : s=0
  · subst s
    simpa using hs
  · rw [pow_succ r 2, pow_succ s 2,hs] at hc
    exact mul_left_cancel₀ (pow_ne_zero 2 hz) hc

theorem singular_dev {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : ringChar F ≠ 2) (r : F) :
    deviation (singularPair r).1 (singularPair r).2 = -quadraticChar F (3*r) := by
  classical
  have he (x : F) : quadraticChar F (x^3+(singularPair r).1*x+(singularPair r).2) =
      quadraticChar F (2*r+x) - if x=r then quadraticChar F (3*r) else 0 := by
    rw [show x^3+(singularPair r).1*x+(singularPair r).2 = (x-r)^2*(2*r+x) by dsimp [singularPair]; ring,
      map_mul]
    by_cases hx : x=r
    · subst x
      simp [show 2*r+r=3*r by ring]
    · simp [hx, quadraticChar_sq_one' (sub_ne_zero.mpr hx)]
  unfold deviation
  simp_rw [he]
  rw [Finset.sum_sub_distrib,translated h]
  simp

theorem singular_sums {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : ringChar F ≠ 2)
    (h3 : (3:F) ≠ 0) :
    (∑ r : F, deviation (singularPair r).1 (singularPair r).2) = 0 ∧
    (∑ r : F, deviation (singularPair r).1 (singularPair r).2 ^ 2) = (Fintype.card F : ℤ)-1 := by
  simp_rw [singular_dev h]
  constructor
  · rw [Finset.sum_neg_distrib]
    have hsum := Equiv.sum_comp (Equiv.mulLeft₀ (3:F) h3) (quadraticChar F)
    rw [show (∑ r : F, quadraticChar F (3*r)) = ∑ x : F, quadraticChar F x from hsum,
      quadraticChar_sum_zero h,neg_zero]
  · simp only [neg_sq]
    exact (Equiv.sum_comp (Equiv.mulLeft₀ (3:F) h3) (fun x => quadraticChar F x ^ 2)).trans square_sum

theorem remove_bad {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) (v : F × F → ℤ) :
    (∑ p ∈ smooth F, v p) + ∑ r : F, v (singularPair r) = ∑ p, v p := by
  classical
  rw [← Finset.sum_image (f := v) (s := Finset.univ) (g := singularPair)
    (fun _ _ _ _ e => singular_inj h2 h3 e)]
  exact Finset.sum_compl_add_sum _ _

theorem smooth_moments {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h : ringChar F ≠ 2) (h3 : (3:F) ≠ 0) :
    ((smooth F).card : ℤ) = (Fintype.card F : ℤ)^2 - Fintype.card F ∧
    (∑ p ∈ smooth F, deviation p.1 p.2) = 0 ∧
    (∑ p ∈ smooth F, deviation p.1 p.2 ^ 2) = ((Fintype.card F : ℤ)-1)*((Fintype.card F : ℤ)^2-1) := by
  have h2 := Ring.two_ne_zero h
  have hcard := remove_bad h2 h3 (fun _ => 1)
  have hmean := remove_bad h2 h3 (fun p => deviation p.1 p.2)
  have hsq := remove_bad h2 h3 (fun p => deviation p.1 p.2 ^ 2)
  have bad := singular_sums h h3
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
    Fintype.card_prod, Nat.cast_mul] at hcard
  rw [bad.1,total_first h,add_zero] at hmean
  rw [bad.2,total_second h] at hsq
  exact ⟨by linarith [hcard],hmean,by nlinarith [hsq]⟩

theorem model_stats {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : ringChar F ≠ 2)
    (h3 : (3:F) ≠ 0) :
    avg (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) = (Fintype.card F : ℝ)+1 ∧
    var (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) =
      (Fintype.card F : ℝ) - 1/(Fintype.card F : ℝ) := by
  obtain ⟨hc,hm,hv⟩ := smooth_moments h h3
  let q : ℝ := Fintype.card F
  have hq : 1 < q := by dsimp [q]; exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card F)
  have hc' : ((smooth F).card : ℝ) = q^2-q := by dsimp [q]; exact_mod_cast hc
  have hm' : (∑ p ∈ smooth F, (deviation p.1 p.2 : ℝ)) = 0 := by exact_mod_cast hm
  have hv' : (∑ p ∈ smooth F, (deviation p.1 p.2 : ℝ)^2) = (q-1)*(q^2-1) := by dsimp [q]; exact_mod_cast hv
  have hpos : 0 < q^2-q := by nlinarith [mul_pos (sub_pos.mpr hq) (lt_trans zero_lt_one hq)]
  have he (p : F × F) : (cubicPoints p.1 p.2 : ℝ) = q+1+(deviation p.1 p.2 : ℝ) := by
    dsimp [q]
    exact_mod_cast cubic_eq h p.1 p.2
  have hmean : avg (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) = q+1 := by
    unfold avg
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,hm',add_zero,hc']
    exact (div_eq_iff hpos.ne').2 (mul_comm _ _)
  refine ⟨hmean, ?_⟩
  unfold var
  rw [hmean]
  unfold avg
  simp_rw [he,add_sub_cancel_left]
  rw [hv',hc']
  change _ = q - 1/q
  apply (div_eq_iff hpos.ne').2
  field_simp [(lt_trans zero_lt_one hq).ne']
  <;> ring

theorem twist_stats {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h : ringChar F ≠ 2)
    (g : ℕ) (f : Polynomial F) :
    ∃ c : Fˣ, ¬ IsSquare (c:F) ∧
      let v := chart f (2*g+2)
      let N : Bool → ℝ := fun b => if b then (points (fun x => (c:F)*v x) : ℝ) else (points v : ℝ)
      avg univ N = (Fintype.card F : ℝ)+1 ∧
      var univ N = (points v - ((Fintype.card F:ℝ)+1))^2 ∧
      ∀ b, |N b - ((Fintype.card F:ℝ)+1)| = |(points v:ℝ)-((Fintype.card F:ℝ)+1)| := by
  obtain ⟨c,hc⟩ := quadraticChar_exists_neg_one' h
  refine ⟨c,quadraticChar_neg_one_iff_not_isSquare.mp hc,?_⟩
  let v := chart f (2*g+2)
  let N : Bool → ℝ := fun b => if b then (points (fun x => (c:F)*v x) : ℝ) else (points v : ℝ)
  let q : ℝ := (Fintype.card F : ℝ)+1
  have ht : (points v:ℝ) + (points (fun x => (c:F)*v x):ℝ) = 2*q :=
    by dsimp [q]; exact_mod_cast twist_count h v hc
  have he : N true = 2*q - N false := by simpa [N] using (show
    (points (fun x => (c:F)*v x):ℝ) = 2*q - (points v:ℝ) by linarith)
  change avg univ N = q ∧ var univ N = (N false-q)^2 ∧ ∀ b, |N b-q| = |N false-q|
  have hm : avg univ N = q := by
    simp only [avg,Fintype.sum_bool, Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat,he]
    ring
  refine ⟨hm,?_,?_⟩
  · unfold var
    rw [hm]
    simp only [avg,Fintype.sum_bool, Finset.card_univ,Fintype.card_bool,Nat.cast_ofNat,he]
    ring
  · intro b
    cases b with
    | false => rfl
    | true => rw [he,show 2*q-N false-q = -(N false-q) by ring,abs_neg]

/-- Chebyshev's bound for a uniform finite sample. -/
theorem chebyshev {α : Type*} (s : Finset α) (f : α → ℝ) (r : ℝ) (hr : 0 < r) :
    ((s.filter (fun x => r ≤ |f x-avg s f|)).card : ℝ) / s.card ≤ var s f/r^2 := by
  classical
  set t := s.filter (fun x => r ≤ |f x-avg s f|)
  have hd : (t.card:ℝ)*r^2 ≤ ∑ x ∈ s, (f x-avg s f)^2 := by
    calc (t.card:ℝ)*r^2 = ∑ _ ∈ t, r^2 := by simp
         _ ≤ ∑ x ∈ t, (f x-avg s f)^2 := by
            apply Finset.sum_le_sum
            intro i hi
            have h := (Finset.mem_filter.mp hi).2
            nlinarith [sq_abs (f i-avg s f),sq_nonneg (|f i-avg s f|-r)]
         _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  unfold var avg
  change (t.card:ℝ)/s.card*r^2 ≤ _/_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hd (by positivity)

theorem burnside_one (G X : Type*) [Group G] [Fintype G] [Fintype X] [Nonempty X]
    [MulAction G X] [MulAction.IsPretransitive G X] :
    ∑ g : G, fixes X g = Fintype.card G := by
  classical
  letI : Unique (MulAction.orbitRel.Quotient G X) := Classical.choice
    ((MulAction.pretransitive_iff_unique_quotient_of_nonempty G X).mp inferInstance)
  letI : Fintype (Quotient (MulAction.orbitRel G X)) := Fintype.ofFinite _
  have h := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  simpa [fixes,Nat.card_eq_fintype_card, Fintype.card_unique] using h

/-- Burnside's interpretation of one expected fixed point per nonempty
geometric fiber. The action may correlate different fibers. -/
theorem fiber_expectation (G B : Type*) [Group G] [Fintype G] [Fintype B]
    (X : B → Type*) [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
    [∀ b, MulAction G (X b)] [∀ b, MulAction.IsPretransitive G (X b)] :
    avg univ (fun g : G => ∑ b : B, (fixes (X b) g : ℝ)) = (Fintype.card B : ℝ) := by
  have he (b : B) : (∑ g : G, (fixes (X b) g : ℝ)) = Fintype.card G := by
    exact_mod_cast burnside_one G (X b)
  unfold avg
  rw [Finset.sum_comm]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (div_eq_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card G:ℝ) ≠ 0)).2
  rfl

/-- Given the Frobenius trace identity and Weil's eigenvalue theorem, the
pointwise support bound follows for every finite extension. -/
theorem weil_bound {g q n N : ℕ} {α : Fin (2*g) → ℂ}
    (habs : ∀ i, ‖α i‖ = Real.sqrt q)
    (htrace : (N:ℂ) = (q:ℂ)^n + 1 - ∑ i, α i^n) :
    |(N:ℝ)-((q:ℝ)^n+1)| ≤ 2*(g:ℝ)*(Real.sqrt q)^n := by
  have e : ((N:ℝ)-((q:ℝ)^n+1) : ℂ) = -(∑ i, α i^n) := by
    push_cast
    linear_combination htrace
  calc |(N:ℝ)-((q:ℝ)^n+1)| = ‖(((N:ℝ)-((q:ℝ)^n+1) : ℝ):ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
       _ = ‖∑ i, α i^n‖ := by
         have he : (((N:ℝ)-((q:ℝ)^n+1) : ℝ):ℂ) = -∑ i, α i^n := by push_cast; exact_mod_cast e
         rw [he,norm_neg]
       _ ≤ ∑ i, ‖α i^n‖ := norm_sum_le _ _
       _ = 2*(g:ℝ)*(Real.sqrt q)^n := by simp [norm_pow,habs]

theorem outlier_stats (m : ℕ) :
    avg univ (outlier m) = 0 ∧ var univ (outlier m) = 1 ∧ outlier m (0,0,true) = m+1 := by
  have hm : avg univ (outlier m) = 0 := by
    simp [avg,outlier,Fintype.sum_prod_type,Fintype.sum_bool]
  refine ⟨hm,?_,by simp [outlier]⟩
  unfold var; rw [hm]
  simp only [sub_zero]
  have hs (x : Fin (m+1) × Fin (m+1) × Bool) : (outlier m x)^2 =
      if x.1=0 then if x.2.1=0 then ((m:ℝ)+1)^2 else 0 else 0 := by
    rcases x with ⟨i,j,b⟩
    by_cases hi : i=0 <;> by_cases hj : j=0 <;> cases b <;> simp [outlier,hi,hj] <;> ring
  unfold avg
  simp_rw [hs]
  simp [Fintype.sum_prod_type, Finset.sum_ite_eq', Fintype.card_prod]
  <;> field_simp <;> ring_nf
  <;> simp [← Finset.sum_mul] <;> ring

theorem full :
    (∀ (G F : Type) [Group G] [Fintype G] [Field F] [Fintype F]
      (X : Option F → Type) [∀ b, Fintype (X b)] [∀ b, Nonempty (X b)]
      [∀ b, MulAction G (X b)] [∀ b, MulAction.IsPretransitive G (X b)],
      avg univ (fun g : G => ∑ b : Option F, (fixes (X b) g : ℝ)) = (Fintype.card F : ℝ)+1) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
      ∀ (g : ℕ) (f : Polynomial F), ∃ c : Fˣ, ¬ IsSquare (c:F) ∧
        let v := chart f (2*g+2)
        let N : Bool → ℝ := fun b => if b then (points (fun x => (c:F)*v x) : ℝ) else (points v : ℝ)
        avg univ N = (Fintype.card F : ℝ)+1 ∧
        var univ N = (points v - ((Fintype.card F:ℝ)+1))^2 ∧
        ∀ b, |N b - ((Fintype.card F:ℝ)+1)| = |(points v:ℝ)-((Fintype.card F:ℝ)+1)|) ∧
    (∀ {F : Type} [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 → (3:F) ≠ 0 →
      (∀ a b : F, (a,b) ∈ smooth F ↔ ¬∃ x y : F, y^2=x^3+a*x+b ∧ 2*y=0 ∧ 3*x^2+a=0) ∧
      avg (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) = (Fintype.card F : ℝ)+1 ∧
      var (smooth F) (fun p => (cubicPoints p.1 p.2 : ℝ)) =
        (Fintype.card F : ℝ) - 1/(Fintype.card F : ℝ)) ∧
    (∀ {g q n N : ℕ} {α : Fin (2*g) → ℂ}, (∀ i, ‖α i‖ = Real.sqrt q) →
      (N:ℂ) = (q:ℂ)^n + 1 - ∑ i, α i^n →
      |(N:ℝ)-((q:ℝ)^n+1)| ≤ 2*(g:ℝ)*(Real.sqrt q)^n) ∧
    (∀ {α : Type} (s : Finset α) (f : α → ℝ) (r : ℝ), 0 < r →
      ((s.filter (fun x => r ≤ |f x-avg s f|)).card : ℝ) / s.card ≤ var s f/r^2) ∧
    (∀ m : ℕ, avg univ (outlier m) = 0 ∧ var univ (outlier m) = 1 ∧
      outlier m (0,0,true) = m+1) := by
  refine ⟨?_,?_,?_,?_,?_,outlier_stats⟩
  · intro G F _ _ _ _ X _ _ _ _
    simpa using fiber_expectation G (Option F) X
  · intro F _ _ _ h g f
    exact twist_stats h g f
  · intro F _ _ _ h h3
    exact ⟨fun _ _ => smooth_iff (Ring.two_ne_zero h),model_stats h h3⟩
  · intro g q n N α ha ht
    exact weil_bound ha ht
  · intro α s f r hr
    exact chebyshev s f r hr

end OMA.S_mo_165127

theorem OMA.solution : type_of% @OMA.S_mo_165127.main := OMA.S_mo_165127.full
