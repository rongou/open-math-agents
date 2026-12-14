import OMAStatements.S_oeis_a195101

/-!
# A195101. A witness for each solid summand

Fix a solid m > 1. Choose a prime P > m with a small binary digit sum
for P and a large ternary digit sum for P+m. The witness has the form
P * (3^t + 1) + m for sufficiently large t. The key ingredients are
`sparse`, `mulRigid`, `alternatives` and `choosePrime`.
-/

/- Recover the recurrence and the existence of an ordered optimal split from the list table. -/
namespace SolidNumbers
open OMA.S_oeis_a195101

lemma tabLength (N : ℕ) : (cTab N).length = N+2 := by
  induction N with
  | zero => simp [cTab]
  | succ N ih => simp [cTab, ih]

lemma tabStable {i M N : ℕ} (hi : i ≤ M+1) (h : M ≤ N) :
    (cTab N).getD i 0 = (cTab M).getD i 0 := by
  induction N, h using Nat.le_induction with
  | base => rfl
  | succ N h ih =>
    rw [cTab, List.getD_eq_getElem?_getD, List.getElem?_append_left, ← List.getD_eq_getElem?_getD]
    · exact ih
    · rw [tabLength]
      omega

lemma tabValue {i N : ℕ} (hi : i ≤ N+1) : (cTab N).getD i 0 = cpx i := by
  unfold cpx
  rcases le_total i N with h | h
  · exact tabStable (by omega) h
  · exact (tabStable hi h).symm

def costs (n : ℕ) : Set ℕ :=
  {s | (∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x+y=n ∧ s=cpx x+cpx y) ∨
       (∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ x*y=n ∧ s=cpx x+cpx y)}

lemma facBounds {x y n : ℕ} (hx : 2 ≤ x) (hy : 2 ≤ y) (hp : x*y=n) :
    2*x ≤ n ∧ 2*y ≤ n := by
  have h := Nat.mul_le_mul_left x hy
  have h' := Nat.mul_le_mul_right y hx
  omega

lemma cpxRec {n : ℕ} (hn : 2 ≤ n) : cpx n = sInf (costs n) := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N+2 := ⟨n-2, by omega⟩
  rw [← tabValue (show N+2 ≤ (N+1)+1 from le_rfl), cTab,
    List.getD_append_right _ _ _ _ (by rw [tabLength]), tabLength, Nat.sub_self]
  simp only [List.getD_cons_zero]
  congr 1
  ext s
  simp only [costs, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨a, ha, ha', hs⟩ | ⟨x,y,hx,hy,hp,hs⟩)
    · rw [tabValue (by omega : a ≤ N+1), tabValue (by omega : N+2-a ≤ N+1)] at hs
      exact Or.inl ⟨a,N+2-a,ha,by omega,by omega,hs⟩
    · obtain ⟨h1,h2⟩ := facBounds hx hy hp
      rw [tabValue (by omega : x ≤ N+1), tabValue (by omega : y ≤ N+1)] at hs
      exact Or.inr ⟨x,y,hx,hy,hp,hs⟩
  · rintro (⟨x,y,hx,hy,hp,hs⟩ | ⟨x,y,hx,hy,hp,hs⟩)
    · refine Or.inl ⟨x,hx,by omega,?_⟩
      rw [show N+2-x=y by omega, tabValue (by omega : x ≤ N+1), tabValue (by omega : y ≤ N+1)]
      exact hs
    · obtain ⟨h1,h2⟩ := facBounds hx hy hp
      refine Or.inr ⟨x,y,hx,hy,hp,?_⟩
      rw [tabValue (by omega : x ≤ N+1), tabValue (by omega : y ≤ N+1)]
      exact hs

@[simp] lemma cpxZero : cpx 0 = 0 := by rw [← tabValue (by decide : 0 ≤ 0+1), cTab]; rfl

@[simp] lemma cpxOne : cpx 1 = 1 := by rw [← tabValue (by decide : 1 ≤ 0+1), cTab]; rfl

lemma cpxAdd (x y : ℕ) : cpx (x+y) ≤ cpx x + cpx y := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  rw [cpxRec (by omega : 2 ≤ x+y)]
  exact Nat.sInf_le (show cpx x+cpx y ∈ costs (x+y) from
    Or.inl ⟨x,y,by omega,by omega,rfl,rfl⟩)

lemma cpxMul (x y : ℕ) : cpx (x*y) ≤ cpx x + cpx y := by
  rcases x with _ | _ | x
  · simp
  · simp
  rcases y with _ | _ | y
  · simp
  · simp
  have hn : 2 ≤ (x+2)*(y+2) := by nlinarith
  rw [cpxRec hn]
  exact Nat.sInf_le (show cpx (x+2)+cpx (y+2) ∈ costs ((x+2)*(y+2)) from
    Or.inr ⟨x+2,y+2,by omega,by omega,rfl,rfl⟩)

def ProdOpt (n : ℕ) : Prop :=
  ∃ x y : ℕ, 2 ≤ x ∧ 2 ≤ y ∧ x ≤ y ∧ x*y=n ∧ cpx n = cpx x + cpx y

lemma splitOpt {n : ℕ} (hn : 2 ≤ n) :
    (∃ x y : ℕ, 1 ≤ x ∧ x ≤ y ∧ x+y=n ∧ cpx n = cpx x + cpx y) ∨ ProdOpt n := by
  have hn' : (costs n).Nonempty :=
    ⟨_,Or.inl ⟨1,n-1,le_rfl,by omega,by omega,rfl⟩⟩
  have h : cpx n ∈ costs n := (cpxRec hn).symm ▸ Nat.sInf_mem hn'
  rcases h with ⟨x,y,hx,hy,hp,hs⟩ | ⟨x,y,hx,hy,hp,hs⟩
  · left
    rcases le_total x y with h | h
    · exact ⟨x,y,hx,h,hp,hs⟩
    · exact ⟨y,x,hy,h,by omega,by omega⟩
  · right
    rcases le_total x y with h | h
    · exact ⟨x,y,hx,hy,h,hp,hs⟩
    · exact ⟨y,x,hy,hx,h,by rw [mul_comm]; exact hp,by omega⟩

@[simp] lemma cpxTwo : cpx 2 = 2 := by
  rcases splitOpt (by decide : 2 ≤ 2) with ⟨x,y,hx,hxy,hp,hs⟩ | ⟨x,y,hx,hy,hxy,hp,hs⟩
  · rw [show x=1 by omega, show y=1 by omega, cpxOne] at hs
    exact hs
  · have := facBounds hx hy hp
    omega

@[simp] lemma cpxThree : cpx 3 = 3 := by
  rcases splitOpt (by decide : 2 ≤ 3) with ⟨x,y,hx,hxy,hp,hs⟩ | ⟨x,y,hx,hy,hxy,hp,hs⟩
  · rw [show x=1 by omega, show y=2 by omega, cpxOne,cpxTwo] at hs
    exact hs
  · have := facBounds hx hy hp
    omega

@[simp] lemma cpxFour : cpx 4 = 4 := by
  rcases splitOpt (by decide : 2 ≤ 4) with ⟨x,y,hx,hxy,hp,hs⟩ | ⟨x,y,hx,hy,hxy,hp,hs⟩
  · rcases (show x=1 ∨ x=2 by omega) with rfl | rfl
    · rw [show y=3 by omega,cpxOne,cpxThree] at hs
      exact hs
    · rw [show y=2 by omega,cpxTwo] at hs
      exact hs
  · have := facBounds hx hy hp
    rw [show x=2 by omega,show y=2 by omega,cpxTwo] at hs
    exact hs

lemma cpxPow {t : ℕ} (ht : 1 ≤ t) : cpx (3^t) ≤ 3*t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [pow_succ]
    have := cpxMul (3^t) 3
    rw [cpxThree] at this
    omega

end SolidNumbers

/- Control how many powers of three are needed by a number of small complexity. -/
namespace SolidNumbers
open OMA.S_oeis_a195101

/-- A sum of exactly k powers of three, allowing repetitions. -/
inductive Pack : ℕ → ℕ → Prop
  | nil : Pack 0 0
  | cons {k x : ℕ} (i : ℕ) : Pack k x → Pack (k+1) (3^i+x)

lemma Pack.pos {k x : ℕ} (p : Pack k x) (hx : 0 < x) : 1 ≤ k := by
  cases p <;> omega

lemma Pack.add {k l x y : ℕ} (p : Pack k x) (q : Pack l y) : Pack (k+l) (x+y) := by
  induction p with
  | nil => simpa using q
  | @cons k x i _ ih =>
    rw [show k+1+l=k+l+1 by omega,add_assoc (3^i)]
    exact .cons i ih

lemma Pack.scale {k x : ℕ} (p : Pack k x) (d : ℕ) : Pack k (3^d*x) := by
  induction p with
  | nil => simpa using Pack.nil
  | @cons k x i _ ih =>
    rw [mul_add,← pow_add]
    exact .cons (d+i) ih

lemma Pack.mul {k l x y : ℕ} (p : Pack k x) (q : Pack l y) : Pack (k*l) (x*y) := by
  induction p with
  | nil => simp [Pack.nil]
  | @cons k x i _ ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*l), add_mul]
    exact (q.scale i).add ih

def Sparse (x : ℕ) : Prop := ∃ k, Pack k x ∧ k * x^18 ≤ (3^cpx x)^6

lemma sparseMul {x y : ℕ} (o : cpx (x*y) = cpx x + cpx y)
    (sx : Sparse x) (sy : Sparse y) : Sparse (x*y) := by
  obtain ⟨k,p,h⟩ := sx
  obtain ⟨l,q,g⟩ := sy
  refine ⟨_,p.mul q,?_⟩
  rw [o,pow_add,mul_pow,mul_pow,mul_mul_mul_comm]
  exact Nat.mul_le_mul h g

lemma sparseSucc {y : ℕ} (hy : 4 ≤ y) (o : cpx (1+y)=cpx 1 + cpx y)
    (sy : Sparse y) : Sparse (1+y) := by
  obtain ⟨l,q,g⟩ := sy
  have hl := q.pos (by omega)
  have h : (1+y)^3 ≤ 2*y^3 := by
    have hc := Nat.pow_le_pow_left (show 4*(1+y) ≤ 5*y by omega) 3
    rw [mul_pow,mul_pow] at hc
    norm_num at hc
    omega
  refine ⟨_,Pack.cons 0 q,?_⟩
  rw [o,cpxOne,pow_add,mul_pow]
  calc
    (l+1)*(1+y)^18 = (l+1)*((1+y)^3)^6 := by rw [← pow_mul]
    _ ≤ (2*l)*(2*y^3)^6 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 6)
    _ = (2*2^6)*(l*y^18) := by rw [mul_pow,← pow_mul,mul_mul_mul_comm]
    _ ≤ (3^1)^6*(3^cpx y)^6 := Nat.mul_le_mul (by decide) g

lemma sparseAdd {x y : ℕ} (hx : 2 ≤ x) (hy : 3 ≤ y)
    (o : cpx (x+y)=cpx x+cpx y) (sx : Sparse x) (sy : Sparse y) : Sparse (x+y) := by
  obtain ⟨k,p,h⟩ := sx
  obtain ⟨l,q,g⟩ := sy
  have hk := p.pos (by omega)
  have hl := q.pos (by omega)
  have hkl : k+l ≤ 2*(k*l) := by
    have h1 := Nat.mul_le_mul_left k hl
    have h2 := Nat.mul_le_mul_right l hk
    omega
  have hh : 6*(x+y) ≤ 5*(x*y) := by nlinarith [Nat.mul_le_mul_left x hy]
  have hs : 2*(x+y)^18 ≤ (x*y)^18 := by
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 5^18)
    calc
      5^18*(2*(x+y)^18) = (5^18*2)*(x+y)^18 := by rw [mul_assoc]
      _ ≤ 6^18*(x+y)^18 := Nat.mul_le_mul_right _ (by decide)
      _ = (6*(x+y))^18 := (mul_pow _ _ _).symm
      _ ≤ (5*(x*y))^18 := Nat.pow_le_pow_left hh 18
      _ = 5^18*(x*y)^18 := mul_pow _ _ _
  refine ⟨_,p.add q,?_⟩
  rw [o,pow_add,mul_pow]
  calc
    (k+l)*(x+y)^18 ≤ (2*(k*l))*(x+y)^18 := Nat.mul_le_mul_right _ hkl
    _ = (k*l)*(2*(x+y)^18) := by ac_rfl
    _ ≤ (k*l)*(x*y)^18 := Nat.mul_le_mul_left _ hs
    _ = (k*x^18)*(l*y^18) := by rw [mul_pow,mul_mul_mul_comm]
    _ ≤ _ := Nat.mul_le_mul h g

lemma sparse (n : ℕ) : Sparse n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases (show n=0 ∨ n=1 ∨ n=2 ∨ n=3 ∨ n=4 ∨ 5 ≤ n by omega) with
        rfl | rfl | rfl | rfl | rfl | hn
    · exact ⟨_,.nil,by simp⟩
    · exact ⟨_,.cons 0 .nil,by norm_num⟩
    · exact ⟨_,.cons 0 (.cons 0 .nil),by norm_num⟩
    · exact ⟨_,.cons 1 .nil,by norm_num⟩
    · exact ⟨_,.cons 1 (.cons 0 .nil),by norm_num⟩
    rcases splitOpt (by omega : 2 ≤ n) with ⟨x,y,hx,hxy,rfl,o⟩ | ⟨x,y,hx,hy,hxy,rfl,o⟩
    · by_cases he : x=1
      · subst x
        exact sparseSucc (by omega) o (ih y (by omega))
      exact sparseAdd (by omega) (by omega) o (ih x (by omega)) (ih y (by omega))
    · have := facBounds hx hy rfl
      exact sparseMul o (ih x (by omega)) (ih y (by omega))

lemma growth (n : ℕ) : n^3 ≤ 3^cpx n := by
  by_cases hn : n=0
  · simp [hn]
  obtain ⟨k,p,h⟩ := sparse n
  have hk := p.pos (by omega)
  apply (Nat.pow_le_pow_iff_left (by decide : 6 ≠ 0)).mp
  rw [← pow_mul]
  exact (show n^18 ≤ k*n^18 from by simpa using Nat.mul_le_mul_right (n^18) hk).trans h

lemma growthPow (d : ℕ) : 3*d ≤ cpx (3^d) := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
  rw [mul_comm,pow_mul]
  exact growth _

end SolidNumbers

/- Digit sums and upper and lower bounds for integer complexity. -/
namespace SolidNumbers
open OMA.S_oeis_a195101

def ds (b x : ℕ) : ℕ := (Nat.digits b x).sum

@[simp] lemma dsZero (b : ℕ) : ds b 0 = 0 := by simp [ds]

lemma dsStep {b : ℕ} (hb : 2 ≤ b) (x : ℕ) :
    ds b x = x % b + ds b (x/b) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  simp [ds,Nat.digits_of_two_le_of_pos hb hx]

lemma dsLast {b : ℕ} (hb : 2 ≤ b) (x y : ℕ) (hy : y < b) :
    ds b (b*x+y) = ds b x + y := by
  by_cases h : y = 0 ∧ x = 0
  · simp [h.1,h.2]
  rw [Nat.add_comm (b*x)]
  unfold ds
  rw [Nat.digits_add b hb y x hy (by omega),List.sum_cons,add_comm]

lemma dsThree (x : ℕ) : ds 3 (3*x) = ds 3 x := by
  simpa using dsLast (by decide : 2 ≤ 3) x 0 (by decide)

lemma dsThreePow (d x : ℕ) : ds 3 (3^d*x) = ds 3 x := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ',mul_assoc,dsThree,ih]

lemma dsSucc (x : ℕ) : ds 3 (x+1) ≤ ds 3 x+1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h0 : x=0
    · subst x
      rw [dsStep (by decide : 2 ≤ 3) 1]
      simp
    have h := ih (x/3) (by omega)
    rw [dsStep (by decide : 2 ≤ 3) (x+1),dsStep (by decide : 2 ≤ 3) x]
    rcases (show (x+1)/3=x/3 ∨ (x+1)/3=x/3+1 by omega) with h' | h'
    · rw [h']
      omega
    · rw [h']
      omega

lemma dsIncr (x y : ℕ) : ds 3 (x+y) ≤ ds 3 x + y := by
  induction y with
  | zero => simp
  | succ y ih =>
    rw [← add_assoc]
    have := dsSucc (x+y)
    omega

lemma dsAdd (x y : ℕ) : ds 3 (x+y) ≤ ds 3 x + ds 3 y := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases h : x=0
    · simp [h]
    have h1 := ih (x/3) (by omega) (y/3)
    have h2 := dsIncr (3*(x/3+y/3)) (x%3+y%3)
    rw [dsThree,show 3*(x/3+y/3)+(x%3+y%3)=x+y by omega] at h2
    rw [dsStep (by decide : 2 ≤ 3) x,dsStep (by decide : 2 ≤ 3) y]
    omega

lemma dsBound {x k : ℕ} (hx : 2 ≤ x) (hk : x^3 ≤ 3^k) : ds 3 x ≤ k := by
  induction x using Nat.strong_induction_on generalizing k with
  | h x ih =>
    by_cases h : x < 6
    · have hk2 : 2 ≤ k := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
        by_contra! hh
        have h1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp hh
        have h2 := Nat.pow_le_pow_right (by decide : 0 < 3) (show k ≤ 1 by omega)
        have h3 := Nat.pow_le_pow_left hx 3
        omega
      by_cases h' : x=5
      · subst x
        have hk3 : 3 ≤ k :=
          (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp (le_trans (by decide : 3^3 ≤ 5^3) hk)
        exact le_trans (by decide : ds 3 5 ≤ 3) hk3
      have h2 : ds 3 x ≤ 2 := by interval_cases x <;> first | decide | omega
      exact h2.trans hk2
    have hk3 : 3 ≤ k :=
      (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
        ((Nat.pow_le_pow_left (by omega : 3 ≤ x) 3).trans hk)
    have h' : (x/3)^3 ≤ 3^(k-3) := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 3^3)
      rw [← mul_pow,← pow_add,Nat.add_sub_of_le hk3]
      exact (Nat.pow_le_pow_left (Nat.mul_div_le x 3) 3).trans hk
    have ih' := ih (x/3) (by omega) (by omega) h'
    rw [dsStep (by decide : 2 ≤ 3) x]
    omega

lemma dsCpx (x : ℕ) : ds 3 x ≤ cpx x := by
  rcases (show x=0 ∨ x=1 ∨ 2 ≤ x by omega) with rfl | rfl | h
  · simp
  · rw [cpxOne]
    decide
  exact dsBound h (growth x)

lemma binaryCost (x : ℕ) : cpx x ≤ 2*(Nat.log 2 x+1)+ds 2 x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rcases (show x=0 ∨ x=1 ∨ 2 ≤ x by omega) with rfl | rfl | hx
    · simp
    · rw [cpxOne]
      omega
    have h1 := ih (x/2) (by omega)
    rw [Nat.log_div_base] at h1
    have h2 := cpxMul 2 (x/2)
    have h3 := cpxAdd (2*(x/2)) (x%2)
    have h4 : cpx (x%2) = x%2 := by
      rcases (show x%2=0 ∨ x%2=1 by omega) with h | h <;> simp [h]
    rw [Nat.div_add_mod,h4] at h3
    rw [cpxTwo] at h2
    have h5 := Nat.log_pos (by decide : 1 < 2) hx
    rw [dsStep (by decide : 2 ≤ 2) x]
    omega

end SolidNumbers

/- Bound the gap below a multiple of a power of three. Apply the bound to optimal sums. -/
namespace SolidNumbers
open OMA.S_oeis_a195101

lemma gapLimit (k : ℕ) :
    ∃ A : ℕ, 1 ≤ A ∧ ∀ {l n z t : ℕ}, l ≤ k → Pack l n → 0 < z → 3^t ∣ n+z → 3^t ≤ z*A := by
  induction k with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro l n z t hl p hz hd
    cases p with
    | nil => simpa using Nat.le_of_dvd (by simpa : 0 < 0+z) hd
    | cons i q => omega
  | succ k ih =>
    obtain ⟨A,hA,g⟩ := ih
    have h' : A ≤ (1+A)*A := by nlinarith
    refine ⟨(1+A)*A,le_trans hA h',?_⟩
    intro l n z t hl p hz hd
    cases p with
    | nil =>
      have he : 3^t ≤ z := by simpa using Nat.le_of_dvd (by simpa : 0 < 0+z) hd
      exact he.trans (by simpa using Nat.mul_le_mul_left z (le_trans hA h'))
    | @cons j x i q =>
      have hj : j ≤ k := by omega
      rw [add_assoc] at hd
      rcases le_or_gt t i with h | h
      · have hd' := (Nat.dvd_add_iff_right (pow_dvd_pow (3:ℕ) h)).mpr hd
        exact (g hj q hz hd').trans (Nat.mul_le_mul_left z h')
      · have hdi := (pow_dvd_pow (3:ℕ) h.le).trans hd
        have hi := g hj q hz ((Nat.dvd_add_iff_right (dvd_refl _)).mpr hdi)
        have hd' : 3^t ∣ x+(z+3^i) := by rwa [show x+(z+3^i)=3^i+(x+z) by omega]
        refine (g hj q (by omega) hd').trans ?_
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right A (by rw [mul_add,mul_one]; omega)

lemma Pack.parts {k n : ℕ} (p : Pack k n) (u : ℕ) :
    ∃ l h j : ℕ, n=l+h ∧ l ≤ k*3^u ∧ 3^u ∣ h ∧ Pack j h ∧ j ≤ k := by
  induction p with
  | nil => exact ⟨0,0,0,rfl,by simp,dvd_zero _,.nil,le_rfl⟩
  | @cons k n i q ih =>
    obtain ⟨l,h,j,rfl,hl,hh,p',hj⟩ := ih
    rcases le_total i u with he | he
    · refine ⟨3^i+l,h,j,by omega,?_,hh,p',by omega⟩
      rw [Nat.succ_mul]
      have := Nat.pow_le_pow_right (by decide : 0 < 3) he
      omega
    · refine ⟨l,3^i+h,j+1,by omega,?_,dvd_add (pow_dvd_pow _ he) hh,.cons i p',by omega⟩
      rw [Nat.succ_mul]
      omega

lemma packLength {k x D : ℕ} (hx : 0 < x) (h : k*x^18 ≤ (D*x^3)^6) : k ≤ D^6 := by
  rw [mul_pow,← pow_mul] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity : 0 < x^18)

lemma upperCost {P b t : ℕ} (ht : 1 ≤ t) :
    3^cpx (P*3^t+b) ≤ 3^(cpx P+cpx b)*(3^t)^3 := by
  have h1 := cpxAdd (P*3^t) b
  have h2 := cpxMul P (3^t)
  have h3 := cpxPow ht
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- No addition beyond the constant term can be optimal once the gap is long. -/
lemma addRigid {P b : ℕ} (hP : 1 ≤ P) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ x y : ℕ, 1 ≤ x → x ≤ y → x+y=P*3^t+b →
      cpx (P*3^t+b) = cpx x + cpx y → x ≤ b := by
  let K := 3^(cpx P+cpx b)
  obtain ⟨A,_,g⟩ := gapLimit ((8*K)^6)
  refine ⟨8*K*A+1,?_⟩
  intro t ht x y hx hxy hp ho
  have hy : 0 < y := by omega
  have hr : 3^t ≤ 2*y := by
    have := Nat.mul_le_mul_right (3^t) hP
    omega
  have hd : 3^cpx x * 3^cpx y ≤ 8*K*y^3 := by
    calc
      _ = 3^cpx (P*3^t+b) := by rw [ho,pow_add]
      _ ≤ K*(3^t)^3 := upperCost (by omega)
      _ ≤ K*(2*y)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 3)
      _ = 8*K*y^3 := by ring
  have hxx : x ≤ 8*K := by
    have h1 := Nat.mul_le_mul_left (3^cpx x) (growth y)
    have h2 := Nat.le_of_mul_le_mul_right (h1.trans hd) (by positivity : 0 < y^3)
    exact ((Nat.le_self_pow (by decide : 3 ≠ 0) x).trans (growth x)).trans h2
  have hyy : 3^cpx y ≤ 8*K*y^3 := by
    have h1 := Nat.mul_le_mul_right (3^cpx y) (Nat.one_le_pow (cpx x) 3 (by decide))
    rw [one_mul] at h1
    exact h1.trans hd
  obtain ⟨l,p,hl⟩ := sparse y
  have hlen := packLength hy (hl.trans (Nat.pow_le_pow_left hyy 6))
  by_contra! h
  have he : y+(x-b)=P*3^t := by omega
  have hd' : 3^t ∣ y+(x-b) := by rw [he]; exact dvd_mul_left _ _
  have hgap := (g hlen p (by omega) hd').trans (Nat.mul_le_mul_right A
    (show x-b ≤ 8*K by omega))
  have := Nat.lt_pow_self (n := t) (by decide : 1 < 3)
  omega

end SolidNumbers

/- Apply the gap bound to a product after separating the small powers from one factor. -/
namespace SolidNumbers
open OMA.S_oeis_a195101

/-- An optimal product has a smaller factor dividing the constant term. -/
lemma mulRigid {P b : ℕ} (hP : 1 ≤ P) :
    ∃ N : ℕ, ∀ t ≥ N, ∀ x y : ℕ, 2 ≤ x → x ≤ y → x*y=P*3^t+b →
      cpx (P*3^t+b) = cpx x + cpx y → x ∣ b := by
  let K := 3^(cpx P+cpx b)
  let J := K^6
  let B := 3^b
  have hB : b < B := Nat.lt_pow_self (by decide : 1 < 3)
  obtain ⟨A,_,g⟩ := gapLimit J
  let D := J*B*A
  refine ⟨(P+b)*D^2+b+1,?_⟩
  intro t ht x y hx hxy hp ho
  have hy : 0 < y := by omega
  have hR : 3^t ≤ x*y := by
    have := Nat.mul_le_mul_right (3^t) hP
    omega
  have hu : x*y ≤ (P+b)*3^t := by
    rw [hp,add_mul]
    have := Nat.mul_le_mul_left b (Nat.one_le_pow t 3 (by decide))
    omega
  have hd : 3^cpx x * 3^cpx y ≤ K*(x*y)^3 := by
    calc
      _ = 3^cpx (P*3^t+b) := by rw [ho,pow_add]
      _ ≤ K*(3^t)^3 := upperCost (by omega)
      _ ≤ K*(x*y)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR 3)
  obtain ⟨j,p,hj⟩ := sparse x
  obtain ⟨k,q,hk⟩ := sparse y
  have hjk : j*k ≤ J := by
    apply packLength (by positivity : 0 < x*y)
    calc
      j*k*(x*y)^18 = j*x^18*(k*y^18) := by rw [mul_pow,mul_mul_mul_comm]
      _ ≤ (3^cpx x)^6*(3^cpx y)^6 := Nat.mul_le_mul hj hk
      _ ≤ _ := by rw [← mul_pow]; exact Nat.pow_le_pow_left hd 6
  have hkJ : k ≤ J := by
    have := Nat.mul_le_mul_right k (p.pos (by omega))
    omega
  obtain ⟨l,h,k',he,hl,hh,q',hk'⟩ := q.parts b
  have he' : x*l+x*h=P*3^t+b := by rw [← mul_add,← he,hp]
  have hxl : x*l ≤ b := by
    by_contra! hbad
    have hv : 3^t ∣ x*h+(x*l-b) := by
      rw [show x*h+(x*l-b)=P*3^t by omega]
      exact dvd_mul_left _ _
    have hg : 3^t ≤ x*D := by
      have hlen := (Nat.mul_le_mul_left j hk').trans hjk
      have hgap := g hlen (p.mul q') (by omega) hv
      have hl' : l ≤ J*B := hl.trans (Nat.mul_le_mul_right B hkJ)
      calc
        _ ≤ (x*l-b)*A := hgap
        _ ≤ (x*(J*B))*A := Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans
          (Nat.mul_le_mul_left _ hl'))
        _ = x*D := mul_assoc _ _ _
    have hsq : 3^t * 3^t ≤ (P+b)*D^2*3^t := by
      calc
        _ ≤ (x*D)*(x*D) := Nat.mul_le_mul hg hg
        _ = x*x*D^2 := by rw [sq,mul_mul_mul_comm]
        _ ≤ (P+b)*3^t*D^2 :=
          Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left x hxy).trans hu)
        _ = _ := by ac_rfl
    have hbig := Nat.le_of_mul_le_mul_right hsq (by positivity)
    have := Nat.lt_pow_self (n := t) (by decide : 1 < 3)
    omega
  have hlB : x*l < B := lt_of_le_of_lt hxl hB
  have hd1 : B ∣ x*h := dvd_mul_of_dvd_right hh _
  have hd2 : B ∣ P*3^t := dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega : b ≤ t)) _
  have heq := congrArg (· % B) he'
  change (x*l+x*h)%B=(P*3^t+b)%B at heq
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd1,add_zero,Nat.mod_mod,
    Nat.add_mod (P*3^t),Nat.mod_eq_zero_of_dvd hd2,zero_add,Nat.mod_mod,
    Nat.mod_eq_of_lt hlB,Nat.mod_eq_of_lt hB] at heq
  exact ⟨l,heq.symm⟩

end SolidNumbers

/- Classify the possible optimal roots at P times a large power of three plus b. -/
namespace SolidNumbers
open OMA.S_oeis_a195101 Filter

def Alternatives (P T b t : ℕ) : Prop :=
  3*t+T+ds 3 b ≤ cpx (P*3^t+b) ∨
  (P ≤ b ∧ 3*t+cpx P+1+cpx (b-P) ≤ cpx (P*3^t+b) ∧
    (ProdOpt (P*3^t+b) → b=P))

lemma growthNext (t : ℕ) : 3*t+1 ≤ cpx (3^t+1) := by
  apply Nat.succ_le_of_lt
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mp
  rw [mul_comm,pow_mul]
  exact lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)) (growth _)

lemma alternatives {P T : ℕ} (hp : P.Prime) (hT : 3^T ≤ P^3)
    (b : ℕ) (hb : b < 2*P) : ∀ᶠ t in atTop, Alternatives P T b t := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    have hP := hp.pos
    by_cases hb0 : b=0
    · subst b
      filter_upwards with t
      left
      rw [dsZero,add_zero,add_zero]
      apply (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp
      rw [pow_add, Nat.mul_comm 3 t, pow_mul, mul_comm]
      exact (Nat.mul_le_mul_right _ hT).trans (by rw [← mul_pow]; exact growth _)
    have hi : ∀ᶠ t in atTop, ∀ a ∈ Finset.range b, Alternatives P T a t := by
      apply (eventually_all_finset _).mpr
      intro a ha
      rw [Finset.mem_range] at ha
      exact ih a ha (by omega)
    obtain ⟨N,hN⟩ := eventually_atTop.mp hi
    obtain ⟨M,hM⟩ := mulRigid (b:=b) hP
    obtain ⟨L,hL⟩ := addRigid (b:=b) hP
    filter_upwards [eventually_ge_atTop (N+b),eventually_ge_atTop M,eventually_ge_atTop L]
      with t ht hm hl
    by_cases hmopt : ProdOpt (P*3^t+b)
    · obtain ⟨x,y,hx,hy,hxy,hprod,ho⟩ := hmopt
      have hd : x ∣ b := hM t hm x y hx hxy hprod ho
      have hxb := Nat.le_of_dvd (by omega) hd
      by_cases hpx : P ∣ x
      · have hbp := Nat.eq_of_dvd_of_lt_two_mul hb0 (hpx.trans hd) hb
        have hxP : x=P := by have := Nat.le_of_dvd (by omega) hpx; omega
        subst x
        have he : y=3^t+1 := by
          apply Nat.mul_left_cancel hP
          rw [hprod,mul_add,mul_one,hbp]
        rw [he] at ho
        right
        refine ⟨by omega,?_,fun _ => hbp⟩
        rw [ho,show b-P=0 by omega,cpxZero]
        have := growthNext t
        omega
      have hd' : x ∣ P*3^t :=
        (Nat.dvd_add_iff_left hd).mpr ⟨y,hprod.symm⟩
      have hc := (hp.coprime_iff_not_dvd.mpr hpx).symm
      obtain ⟨d,hdt,hxd⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (hc.dvd_of_dvd_mul_left hd')
      have hdx : d < x := hxd.symm ▸ Nat.lt_pow_self (by decide : 1 < 3)
      obtain ⟨a,ha⟩ := hd
      have ha' : a < b := by
        have := Nat.mul_le_mul_right a hx
        omega
      have hap : a < P := by
        have := Nat.mul_le_mul_right a hx
        omega
      have hy' : y=P*3^(t-d)+a := by
        apply Nat.mul_left_cancel (by omega : 0 < x)
        rw [hprod,mul_add,← ha,hxd,show 3^d*(P*3^(t-d))=P*3^t by
          rw [mul_left_comm,← pow_add,Nat.add_sub_of_le hdt]]
      have hAlt := hN (t-d) (by omega) a (Finset.mem_range.mpr ha')
      rcases hAlt with hFirst | hSecond
      · left
        have hds : ds 3 b=ds 3 a := by rw [ha,hxd,dsThreePow]
        rw [ho,hy',hds,hxd]
        have := growthPow d
        omega
      · exact False.elim (not_le_of_gt hap hSecond.1)
    · have hn : 2 ≤ P*3^t+b := by
        have := Nat.mul_pos hP (by positivity : 0 < 3^t)
        omega
      obtain ⟨x,y,hx,hxy,hadd,ho⟩ := (splitOpt hn).resolve_right hmopt
      have hxb := hL t hl x y hx hxy hadd ho
      have hy' : y=P*3^t+(b-x) := by omega
      rw [hy'] at ho
      have hAlt := hN t (by omega) (b-x) (Finset.mem_range.mpr (by omega))
      rcases hAlt with hFirst | ⟨hge,hSecond,_⟩
      · left
        have hds := dsAdd x (b-x)
        rw [Nat.add_sub_of_le hxb] at hds
        have := dsCpx x
        omega
      · right
        refine ⟨by omega,?_,fun h => (hmopt h).elim⟩
        have hcost := cpxAdd x (b-x-P)
        rw [show x+(b-x-P)=b-P by omega] at hcost
        omega

end SolidNumbers

/- Bound the exceptional digit sums by two summable sequences. -/
namespace SolidNumbers
open OMA.S_oeis_a195101 Finset Filter

lemma momentStep {b : ℕ} (hb : 2 ≤ b) (q : ℝ) (N : ℕ) :
    ∑ x ∈ range (b*N), q^ds b x =
      (∑ a ∈ range b, q^a) * ∑ x ∈ range N, q^ds b x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    rw [sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [dsLast hb N i (mem_range.mp hi),pow_add,mul_comm]

lemma moment {b : ℕ} (hb : 2 ≤ b) (q : ℝ) (L : ℕ) :
    ∑ x ∈ range (b^L), q^ds b x = (∑ a ∈ range b, q^a)^L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [pow_succ',momentStep hb,ih,pow_succ']

noncomputable def wt (b k d : ℕ) (q : ℝ) (n : ℕ) : ℝ :=
  q^ds b n / ((b:ℝ)^k*q^d)^(Nat.log b n/k)

lemma wtPos {b k d : ℕ} {q : ℝ} (hb : 2 ≤ b) (hq : 0 < q) (n : ℕ) :
    0 ≤ wt b k d q n := by
  unfold wt
  positivity

lemma wtSummable {b k d : ℕ} {q : ℝ} (hb : 2 ≤ b) (hk : 0 < k) (hq : 0 < q)
    (hr : (∑ i ∈ range b, q^i)^k < (b:ℝ)^k*q^d) :
    Summable (wt b k d q) := by
  let F := ∑ i ∈ range b, q^i
  let D := (b:ℝ)^k*q^d
  let f := fun n : ℕ => Nat.log b n/k
  let r := F^k / D
  have hF : 0 ≤ F := sum_nonneg (by intros; positivity)
  have hD : 0 < D := by
    have hbp : 0 < b := by omega
    unfold D
    positivity
  have hr0 : 0 ≤ r := by unfold r; positivity
  have hr1 : r < 1 := (div_lt_one hD).mpr hr
  have hsum : Summable (fun j : ℕ => F^k*r^j) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left _
  apply summable_of_sum_le (c:=∑' j : ℕ, F^k*r^j) (fun n => wtPos hb hq n)
  intro s
  rw [← sum_fiberwise_of_maps_to (g:=f) (t:=s.image f) (fun _ h => mem_image_of_mem _ h)]
  refine le_trans ?_ (hsum.sum_le_tsum (s.image f) (by intros; positivity))
  apply sum_le_sum
  intro j hj
  let S := s.filter (fun n => f n=j)
  have hS : S ⊆ range (b^(k*(j+1))) := by
    intro n hn
    have hn' : Nat.log b n/k=j := (mem_filter.mp hn).2
    have hlt := (Nat.div_lt_iff_lt_mul hk).mp (show Nat.log b n/k < j+1 by omega)
    rw [Nat.mul_comm (j+1)] at hlt
    apply mem_range.mpr
    exact lt_of_lt_of_le (Nat.lt_pow_succ_log_self hb n)
      (Nat.pow_le_pow_right (by omega) hlt)
  calc
    ∑ n ∈ S, wt b k d q n = ∑ n ∈ S, q^ds b n / D^j := by
      apply sum_congr rfl
      intro n hn
      change q^ds b n / D^(f n) = _
      rw [(mem_filter.mp hn).2]
    _ ≤ ∑ n ∈ range (b^(k*(j+1))), q^ds b n / D^j :=
      sum_le_sum_of_subset_of_nonneg hS (by intros; positivity)
    _ = F^(k*(j+1)) / D^j := by rw [← sum_div,moment hb]
    _ = F^k*r^j := by
      unfold r
      rw [pow_mul,pow_succ',div_pow,mul_div_assoc]

lemma wtMajor {b k d n : ℕ} {q : ℝ} (hb : 2 ≤ b) (hq : 0 < q) (hn : 0 < n)
    (h : q^(d*(Nat.log b n/k)) ≤ q^ds b n) :
    1/(n:ℝ) ≤ wt b k d q n := by
  have hbp : 0 < b := by omega
  have hpow : b^(k*(Nat.log b n/k)) ≤ n :=
    (Nat.pow_le_pow_right hbp (Nat.mul_div_le _ _)).trans (Nat.pow_log_le_self b hn.ne')
  have hpow' : (b:ℝ)^(k*(Nat.log b n/k)) ≤ n := by exact_mod_cast hpow
  unfold wt
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_pow,← pow_mul,← pow_mul,mul_comm]
  exact mul_le_mul h hpow' (by positivity) (by positivity)

lemma binarySum : Summable (wt 2 200 101 (101/100)) := by
  apply wtSummable (by decide) (by decide) (by norm_num)
  norm_num [sum_range_succ]

lemma ternarySum : Summable (wt 3 100 99 (99/100)) := by
  apply wtSummable (by decide) (by decide) (by norm_num)
  norm_num [sum_range_succ]

end SolidNumbers

/- Use the divergence of the sum of prime reciprocals to find a simultaneous good prime. -/
namespace SolidNumbers
open OMA.S_oeis_a195101 Filter

/-- Both digit conditions hold at the same prime, arbitrarily far out. -/
lemma findPrime (m M : ℕ) :
    ∃ P : ℕ, P.Prime ∧ M < P ∧ ds 2 P < 101*(Nat.log 2 P/200) ∧
      99*(Nat.log 3 (P+m)/100) < ds 3 (P+m) := by
  let u : Nat.Primes → ℕ := fun p => p.val
  let v : Nat.Primes → ℕ := fun p => p.val+m
  have hu : Function.Injective u := Subtype.val_injective
  have hv : Function.Injective v := by
    intro p q h
    apply Subtype.ext
    exact Nat.add_right_cancel h
  have hsum := (binarySum.comp_injective hu).add ((ternarySum.comp_injective hv).mul_left 2)
  have hlarge : ∀ᶠ p : Nat.Primes in cofinite, M < u p ∧ m < u p := by
    rw [eventually_cofinite]
    apply ((Set.finite_Iic (M+m)).preimage hu.injOn).subset
    intro p hp
    change ¬(M < u p ∧ m < u p) at hp
    change u p ≤ M+m
    omega
  by_contra hnone
  apply Nat.Primes.not_summable_one_div
  apply hsum.of_norm_bounded_eventually
  filter_upwards [hlarge] with p hp
  have hpos : 0 < u p := p.property.pos
  have hpos' : 0 < v p := by unfold v; have := p.property.pos; omega
  change ‖1/(u p:ℝ)‖ ≤ wt 2 200 101 (101/100) (u p) + 2*wt 3 100 99 (99/100) (v p)
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hbin : ds 2 (u p) < 101*(Nat.log 2 (u p)/200)
  · have hter : ds 3 (v p) ≤ 99*(Nat.log 3 (v p)/100) := by
      by_contra! h
      exact hnone ⟨u p,p.property,hp.1,hbin,h⟩
    have ht : 1/(v p:ℝ) ≤ wt 3 100 99 (99/100) (v p) :=
      wtMajor (by decide) (by norm_num) hpos'
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hter)
    have hvu : (v p:ℝ) ≤ 2*(u p:ℝ) := by
      have hn : v p ≤ 2*u p := by
        change u p+m ≤ 2*u p
        omega
      exact_mod_cast hn
    have hf : 1/(u p:ℝ) ≤ 2*(1/(v p:ℝ)) := by
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      simpa using hvu
    have hb : 0 ≤ wt 2 200 101 (101/100) (u p) := wtPos (by decide) (by norm_num) _
    linarith
  · have ht : 1/(u p:ℝ) ≤ wt 2 200 101 (101/100) (u p) :=
      wtMajor (by decide) (by norm_num) hpos
        (pow_le_pow_right₀ (by norm_num) (not_lt.mp hbin))
    have hg : 0 ≤ wt 3 100 99 (99/100) (v p) := wtPos (by decide) (by norm_num) _
    linarith

lemma logRatio {P : ℕ} (hP : 0 < P) :
    17*Nat.log 2 P < 27*(Nat.log 3 P+1) := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  rw [Nat.mul_comm 17,pow_mul,pow_mul]
  calc
    _ ≤ P^17 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 hP.ne') 17
    _ < (3^(Nat.log 3 P+1))^17 :=
      Nat.pow_lt_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 3) P) (by decide)
    _ = (3^17)^(Nat.log 3 P+1) := by rw [← pow_mul,← pow_mul,mul_comm]
    _ ≤ (2^27)^(Nat.log 3 P+1) := Nat.pow_le_pow_left (by decide) _

lemma choosePrime (m : ℕ) :
    ∃ P T : ℕ, P.Prime ∧ m < P ∧ 3^T ≤ P^3 ∧ cpx P+1+cpx m < T+ds 3 (P+m) := by
  obtain ⟨P,hp,hM,hbin,hter⟩ := findPrime m (m+3^(10000*(cpx m+10)))
  have hbig := Nat.le_log_of_pow_le (by decide : 1 < 3)
    (show 3^(10000*(cpx m+10)) ≤ P by omega)
  have hmono : Nat.log 3 P ≤ Nat.log 3 (P+m) := Nat.log_monotone (by omega)
  have ratio := logRatio hp.pos
  have hc := binaryCost P
  refine ⟨P,3*Nat.log 3 P,hp,lt_of_le_of_lt (Nat.le_add_right _ _) hM,?_,?_⟩
  · rw [Nat.mul_comm 3,pow_mul]
    exact Nat.pow_le_pow_left (Nat.pow_log_le_self 3 hp.ne_zero) 3
  · omega

end SolidNumbers

/- Combine the two lower bounds with solidity at the prescribed summand. -/
namespace SolidNumbers
open OMA.S_oeis_a195101 Filter

lemma noProduct {n : ℕ} (h : ¬ ProdOpt n) :
    ∀ u v : ℕ, 2 ≤ u → 2 ≤ v → u*v=n → cpx n < cpx u + cpx v := by
  intro u v hu hv huv
  have hs := cpxMul u v
  rw [huv] at hs
  by_contra! hh
  apply h
  rcases le_total u v with h' | h'
  · exact ⟨u,v,hu,hv,h',huv,le_antisymm hs hh⟩
  · exact ⟨v,u,hv,hu,h',by rw [mul_comm]; exact huv,by omega⟩

lemma upperWitness {P m t : ℕ} (ht : 1 ≤ t) :
    cpx (P*3^t+(P+m)-m) ≤ 3*t+cpx P+1 := by
  rw [show P*3^t+(P+m)-m=P*(3^t+1) by rw [mul_add,mul_one]; omega]
  have h1 := cpxMul P (3^t+1)
  have h2 := cpxAdd (3^t) 1
  rw [cpxOne] at h2
  have h3 := cpxPow ht
  omega

end SolidNumbers

open OMA.S_oeis_a195101 SolidNumbers Filter in
theorem OMA.solution : type_of% @OMA.S_oeis_a195101.main := by
  intro m hm hm1
  obtain ⟨P,T,hp,hpm,hT,hgap⟩ := choosePrime m
  have hall : ∀ᶠ t in atTop, ∀ b ∈ Finset.range (P+m+1), Alternatives P T b t := by
    apply (eventually_all_finset _).mpr
    intro b hb
    rw [Finset.mem_range] at hb
    exact alternatives hp hT b (by omega)
  obtain ⟨t,ht,hall'⟩ := ((eventually_ge_atTop 1).and hall).exists
  let n := P*3^t+(P+m)
  have hn : m < n := by unfold n; omega
  have hu : cpx (n-m) ≤ 3*t+cpx P+1 := upperWitness ht
  have ha : cpx n ≤ cpx m + cpx (n-m) := by
    simpa only [Nat.add_sub_of_le hn.le] using cpxAdd m (n-m)
  have hlow : 3*t+cpx P+1+cpx m ≤ cpx n ∧ ¬ ProdOpt n := by
    rcases hall' (P+m) (Finset.mem_range.mpr (by omega)) with h | ⟨_,h,hprod⟩
    · change 3*t+T+ds 3 (P+m) ≤ cpx n at h
      omega
    · rw [Nat.add_sub_cancel_left] at h
      refine ⟨h,?_⟩
      intro h'
      have := hprod h'
      omega
  refine ⟨n,hn,by omega,noProduct hlow.2,?_⟩
  intro k hk hkm
  have he : n-k=P*3^t+(P+m-k) := by unfold n; omega
  rcases hall' (P+m-k) (Finset.mem_range.mpr (by omega)) with h | ⟨_,h,_⟩
  · have hd := dsAdd k (P+m-k)
    rw [Nat.add_sub_of_le (by omega : k ≤ P+m)] at hd
    rw [← he] at h
    have := dsCpx k
    omega
  · rw [← he,show P+m-k-P=m-k by omega] at h
    have := hm.2 k hk hkm
    omega
