import OMAReductions.R_mo_461569_R1

/-!
Reduction of the square-ending-in-four step of MathOverflow 461569.
Classify suffixes below 10000 by weight and quadratic residues. The 04
suffix gives quadratic digit-weight-five problems. For 24 the two residual
exponential equations have restricted parities. The 44 suffix is exhausted.
The digit lemmas adapt the merged R1 by RobVanProd. The modular and
square-gap arguments specialize the project's SuffixExclusions and Even1024.
-/
namespace OMA.R_mo_461569_R1_H3_R1

private theorem one_digit (x : ℕ) :
    (Nat.digits 10 x).sum = x % 10 + (Nat.digits 10 (x / 10)).sum := by
  by_cases hz : x = 0
  · simp [hz]
  · rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz, List.sum_cons]

private theorem digit_sum_pos (x : ℕ) (hx : 0 < x) : 0 < (Nat.digits 10 x).sum := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [one_digit]
    by_cases h : x < 10
    · rw [Nat.mod_eq_of_lt h]; omega
    · have ha : 0 < x/10 := by omega
      have hh := ih (x/10) (Nat.div_lt_self hx (by decide)) ha
      omega

private theorem weight_one_two (x : ℕ) :
    ((Nat.digits 10 x).sum = 1 → ∃ a : ℕ, x = 10^a) ∧
    ((Nat.digits 10 x).sum = 2 → ∃ a b : ℕ, b ≤ a ∧ x = 10^a + 10^b) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · simp [hx]
    have hr := one_digit x
    have hdiv := Nat.mod_add_div x 10
    obtain ⟨i1, i2⟩ := ih (x/10) (Nat.div_lt_self (by omega) (by decide))
    have hz : (Nat.digits 10 (x/10)).sum = 0 → x/10 = 0 := by
      intro h
      by_contra hn
      have := digit_sum_pos (x/10) (by omega)
      omega
    constructor
    · intro h
      by_cases hu : x%10 = 0
      · obtain ⟨a, ha⟩ := i1 (by omega)
        exact ⟨a+1, by rw [pow_succ]; omega⟩
      · have := hz (by omega)
        exact ⟨0, by simp; omega⟩
    · intro h
      by_cases hu : x%10 = 0
      · obtain ⟨a,b,hab,ha⟩ := i2 (by omega)
        exact ⟨a+1,b+1,by omega,by simp only [pow_succ]; omega⟩
      · by_cases hv : x%10 = 1
        · obtain ⟨a,ha⟩ := i1 (by omega)
          exact ⟨a+1,0,by omega,by simp only [pow_succ,pow_zero]; omega⟩
        · have := hz (by omega)
          exact ⟨0,0,le_rfl,by simp; omega⟩

private theorem ten_mod_eleven (m : ℕ) :
    10^m%11 = if m%2=0 then 1 else 10 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    have r : m%2=0 ∨ m%2=1 := by omega
    rcases r with r | r
    · have next : (m+1)%2=1 := by omega
      simp [r, next]
    · have next : (m+1)%2=0 := by omega
      simp [r, next]

private theorem excluded_eleven (x : ℕ) :
    x^2%11≠6 ∧ x^2%11≠8 ∧ x^2%11≠10 := by
  have test : ∀ r : Fin 11, r.val^2%11≠6 ∧ r.val^2%11≠8 ∧ r.val^2%11≠10 := by decide
  simpa only [← Nat.pow_mod] using test ⟨x%11, Nat.mod_lt _ (by decide)⟩

/-- A square of the form 10^m+44 is uniquely 144=12². -/
theorem square_add_44 (x m : ℕ) (eq : x^2=10^m+44) : m=2 ∧ x=12 := by
  have reduced := congrArg (fun z : ℕ => z%11) eq
  rw [Nat.add_mod, ten_mod_eleven] at reduced
  have even : m%2=0 := by
    by_contra h
    simp [h] at reduced
    exact (excluded_eleven x).2.2 reduced
  obtain ⟨h, rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have hsq : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul, Nat.mul_comm h 2]
  rw [hsq] at eq
  have hsmall : h≤1 := by
    by_contra hneg
    have big : 100≤(10:ℕ)^h := by
      have := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 2≤h by omega)
      simpa using this
    have low : 10^h<x := by nlinarith only [eq]
    have sq := Nat.pow_le_pow_left (show 10^h+1≤x by omega) 2
    nlinarith only [eq, sq, big]
  interval_cases h
  · norm_num at eq
    have bounds : 6<x ∧ x<7 := by constructor <;> nlinarith only [eq]
    omega
  · norm_num at eq ⊢
    nlinarith only [eq]

private theorem ten_mod_seven (m : ℕ) :
    (m%2=0 ∧ (10^m%7=1 ∨ 10^m%7=2 ∨ 10^m%7=4)) ∨
    (m%2=1 ∧ (10^m%7=3 ∨ 10^m%7=5 ∨ 10^m%7=6)) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases ih with ⟨hp,hv⟩ | ⟨hp,hv⟩
    · right
      constructor
      · omega
      · rcases hv with hv | hv | hv <;> rw [pow_succ, Nat.mul_mod, hv] <;> norm_num
    · left
      constructor
      · omega
      · rcases hv with hv | hv | hv <;> rw [pow_succ, Nat.mul_mod, hv] <;> norm_num

/-- In the suffix-24 split, the 224 branch has only the old root 18. -/
theorem square_add_224 (x m : ℕ) (hm : 2 ≤ m) (eq : x^2=10^m+224) :
    m=2 ∧ x=18 := by
  have excluded : ∀ r : Fin 7, r.val^2%7≠3 ∧ r.val^2%7≠5 ∧ r.val^2%7≠6 := by decide
  have notodd := excluded ⟨x%7, Nat.mod_lt _ (by decide)⟩
  simp only [← Nat.pow_mod] at notodd
  have reduced := congrArg (fun z : ℕ => z%7) eq
  norm_num only [Nat.add_mod, show 224%7=0 by decide, Nat.add_zero, Nat.mod_mod] at reduced
  have even : m%2=0 := by
    rcases ten_mod_seven m with ⟨he,_⟩ | ⟨_,hv⟩
    · exact he
    · rcases hv with hv | hv | hv <;> omega
  obtain ⟨h,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have hsq : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul, Nat.mul_comm h 2]
  rw [hsq] at eq
  have small : h≤2 := by
    by_contra neg
    have big : 1000≤(10:ℕ)^h := by
      have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 3≤h by omega)
      simpa using p
    have low : 10^h<x := by nlinarith only [eq]
    have sq := Nat.pow_le_pow_left (show 10^h+1≤x by omega) 2
    nlinarith only [eq, sq, big]
  interval_cases h
  · omega
  · norm_num at eq ⊢
    nlinarith only [eq]
  · have no : ∀ r : Fin 19, r.val^2%19≠2 := by decide
    have r := congrArg (fun z : ℕ => z%19) eq
    norm_num at r
    exact False.elim (no ⟨x%19, Nat.mod_lt _ (by decide)⟩ (by simpa only [← Nat.pow_mod] using r))

/-- Once the largest exponent of the 1024 branch is odd, the smaller
exponent must be even. -/
theorem even_lower_1024 (x a b : ℕ) (ha : a%2=1)
    (eq : x^2=10^a+10^b+1024) : b%2=0 := by
  by_contra neg
  have hane : a%2≠0 := by omega
  have reduced := congrArg (fun z : ℕ => z%11) eq
  simp [Nat.add_mod,ten_mod_eleven,hane,neg] at reduced
  exact (excluded_eleven x).2.2 reduced

/-- The univariate 1124 branch can only have odd highest exponent. -/
theorem odd_power_1124 (x m : ℕ) (hm : 4 ≤ m)
    (eq : x^2=10^m+1124) : m%2=1 := by
  by_contra neg
  have even : m%2=0 := by omega
  obtain ⟨h,rfl⟩ := Nat.dvd_of_mod_eq_zero even
  have hsq : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul,Nat.mul_comm h 2]
  rw [hsq] at eq
  have small : h≤2 := by
    by_contra hneg
    have big : 1000≤(10:ℕ)^h := by
      have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 3≤h by omega)
      simpa using p
    have low : 10^h<x := by nlinarith only [eq]
    have sq := Nat.pow_le_pow_left (show 10^h+1≤x by omega) 2
    nlinarith only [eq,sq,big]
  have he : h=2 := by omega
  subst h
  have test : ∀ r : Fin 17, r.val^2%17≠6 := by decide
  have reduced := congrArg (fun z : ℕ => z%17) eq
  norm_num at reduced
  exact test ⟨x%17,Nat.mod_lt _ (by decide)⟩ (by simpa only [← Nat.pow_mod] using reduced)

private theorem five_power_bound (x b k : ℕ) (hxt : 32<x)
    (hx : x^2=1024+10^k*b) : 5^k≤x+32 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hxt.le
  have hu : 0<u := by omega
  have ten : (10:ℕ)^k=5^k*2^k := by rw [← mul_pow]; norm_num
  rw [ten] at hx
  have prod : 5^k ∣ u*(32+u+32) := by
    refine ⟨2^k*b,?_⟩
    nlinarith only [hx]
  have prime : Prime (5:ℕ) := Nat.prime_iff.mp (by decide : Nat.Prime 5)
  by_cases hd : 5 ∣ u
  · have hn : ¬5 ∣ 32+u+32 := by omega
    have h := prime.pow_dvd_of_dvd_mul_right k hn prod
    exact (Nat.le_of_dvd hu h).trans (by omega)
  · exact Nat.le_of_dvd (by omega) (prime.pow_dvd_of_dvd_mul_left k hd prod)

private theorem growth (h : ℕ) (hh : 30≤h) :
    625*10^(2*h)<(5:ℕ)^(3*h) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hh
  have aux : 625*100^(30+k)<(125:ℕ)^(30+k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 30+(k+1)=(30+k)+1 by omega,pow_succ,pow_succ]
      omega
  simpa only [pow_mul,show (10:ℕ)^2=100 by decide,show (5:ℕ)^3=125 by decide] using aux

private theorem close_squares (z q a b : ℕ) (ha : a<q) (hb : b<q)
    (h : z^2+a=q^2+b) : z=q := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with hl|hl
  · have one := Nat.mul_le_mul_left q (show z+1≤q by omega)
    have two := Nat.mul_le_mul_left z (show z≤q by omega)
    nlinarith only [one,two,ha,h]
  · have sq := Nat.pow_le_pow_left (show q+1≤z by omega) 2
    nlinarith only [sq,hb,h]

private theorem square_lt_root (x y : ℕ) (h : x^2<y^2) : x<y := by
  by_contra neg
  have sq := Nat.pow_le_pow_left (show y≤x by omega) 2
  omega

private theorem add_tail_gt (a b c : ℕ) (ha : 0<a) : c<a+b+c := by omega

set_option maxHeartbeats 1000000 in
private theorem exclude_large (h n Y : ℕ) (hh : 30≤h) (hn : n≤2*h)
    (eq : Y^2=10^(2*h)+10^n+1024) : False := by
  have hT : 10000≤(10:ℕ)^h := by
    have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 4≤h by omega)
    simpa using p
  have hT2 : (10:ℕ)^(2*h)=(10^h)^2 := by rw [← pow_mul,Nat.mul_comm h 2]
  have hpow : (10:ℕ)^n≤(10^h)^2 := by
    rw [← hT2]
    exact Nat.pow_le_pow_right (by decide) hn
  have root_sq : Y^2≤2*(10^h)^2+1024 := by
    rw [hT2] at eq
    omega
  have upper : Y+32<2*10^h := by
    have rough : Y<2*10^h := by
      by_contra neg
      have sq := Nat.pow_le_pow_left (show 2*10^h≤Y by omega) 2
      nlinarith only [sq,root_sq,hT]
    by_contra neg
    have sq := Nat.pow_le_pow_left (show 2*10^h≤Y+32 by omega) 2
    nlinarith only [sq,rough,root_sq,hT]
  have yc : 32<Y := by
    have p : 0<(10:ℕ)^(2*h) := by positivity
    apply square_lt_root
    rw [eq]
    exact add_tail_gt _ _ _ p
  have split : (10:ℕ)^(2*h)=10^n*10^(2*h-n) := by
    rw [← pow_add,Nat.add_sub_of_le hn]
  have tail : Y^2=1024+10^n*(10^(2*h-n)+1) := by
    rw [split] at eq
    nlinarith only [eq]
  have five := five_power_bound Y (10^(2*h-n)+1) n yc tail
  have low : 2*n+3≤3*h := by
    by_contra neg
    have pg := Nat.pow_le_pow_right (by decide : 1≤(5:ℕ)) (show 3*h≤2*n+2 by omega)
    have sq := Nat.pow_lt_pow_left (show 5^n<5*10^h by omega) (by decide : (2:ℕ)≠0)
    have rearr : (5:ℕ)^(2*n+2)=25*(5^n)^2 := by
      rw [pow_add,show (5:ℕ)^(2*n)=(5^n)^2 by rw [← pow_mul,Nat.mul_comm n 2]]
      norm_num
      ring
    rw [rearr] at pg
    have g := growth h hh
    rw [hT2] at g
    nlinarith only [pg,sq,g]
  have nh : h≤n := by
    by_contra neg
    have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show n+1≤h by omega)
    rw [pow_succ] at p
    have lower : 10^h<Y := by
      apply square_lt_root
      rw [hT2] at eq
      omega
    have sq := Nat.pow_le_pow_left (show 10^h+1≤Y by omega) 2
    rw [hT2] at eq
    nlinarith only [sq,eq,p,hT]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le nh
  have hp : (10:ℕ)^(2*k)*1000≤10^h := by
    have p := Nat.pow_le_pow_right (by decide : 1≤(10:ℕ)) (show 2*k+3≤h by omega)
    simpa only [pow_add,show (10:ℕ)^3=1000 by decide] using p
  have ident : (2*Y)^2+10^(2*k)=(2*10^h+10^k)^2+4096 := by
    have ex := congrArg (fun z : ℕ => 4*z) eq
    rw [pow_add,hT2] at ex
    rw [show (10:ℕ)^(2*k)=(10^k)^2 by rw [← pow_mul,Nat.mul_comm k 2]]
    nlinarith only [ex]
  have pos : 0<(10:ℕ)^(2*k) := by positivity
  have same := close_squares (2*Y) (2*10^h+10^k) (10^(2*k)) 4096
    (by nlinarith only [hp,pos,Nat.zero_le ((10:ℕ)^k)])
    (by nlinarith only [hT,Nat.zero_le ((10:ℕ)^k)]) ident
  rw [same] at ident
  have cancel := Nat.add_left_cancel ident
  have digit : (10:ℕ)^k=64 := by
    apply (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp
    rw [← pow_mul,Nat.mul_comm k 2]
    exact cancel
  by_cases hk : k=0
  · simp [hk] at digit
  · have dvd : 5 ∣ (10:ℕ)^k := dvd_trans (by decide : 5 ∣ (10:ℕ)) (dvd_pow_self 10 hk)
    rw [digit] at dvd
    norm_num at dvd

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem small_even : ∀ h : Fin 30, ∀ b : Fin 59, 4 ≤ b.val → b.val ≤ 2*h.val →
    ∃ q : ℕ, q^2 < 10^(2*h.val)+10^b.val+1024 ∧ 10^(2*h.val)+10^b.val+1024 < (q+1)^2 := by
  let estimate (h b : ℕ) : ℕ :=
    let N := 10^(2*h)+10^b+1024
    Nat.rec (motive := fun _ => ℕ) (4*10^(h+1)) (fun _ g => min g ((g+N/g)/2)) 20
  have checked : ∀ h : Fin 30, ∀ b : Fin 59, 4 ≤ b.val → b.val ≤ 2*h.val →
      let N := 10^(2*h.val)+10^b.val+1024
      let q := estimate h.val b.val
      q^2 < N ∧ N < (q+1)^2 := by decide
  intro h b low high
  exact ⟨estimate h.val b.val, checked h b low high⟩

private theorem suffix_branch_impossible (h b x : ℕ) (_hh : 1 ≤ h) (hb : b ≤ 2*h)
    (hb' : 4 ≤ b) : x^2 ≠ 10^(2*h)+10^b+1024 := by
  intro eqn
  by_cases large : 30 ≤ h
  · exact exclude_large h b x large hb eqn
  · obtain ⟨q,lo,hi⟩ := small_even ⟨h,by omega⟩ ⟨b,by omega⟩ hb' hb
    change q^2 < 10^(2*h)+10^b+1024 at lo
    change 10^(2*h)+10^b+1024 < (q+1)^2 at hi
    rw [← eqn] at lo hi
    have a := square_lt_root q x lo
    have c := Nat.pow_le_pow_left (show q+1 ≤ x by omega) 2
    omega

/-- A square ending in 04 has root congruent to +2 or -2 modulo 50.
For the positive sign the usual root has k = 2*10^a. -/
def H1 : Prop := ∀ k : ℕ, 375501 < 50*k+2 →
    (Nat.digits 10 (k*(25*k+2))).sum = 5 → ∃ a : ℕ, k = 2*10^a

/-- The negative-sign product must have decimal weight different from five. -/
def H2 : Prop := ∀ k : ℕ, 375501 < 50*k-2 →
    (Nat.digits 10 (k*(25*k-2))).sum ≠ 5

/-- The surviving single-power equation in the 24 branch. -/
def H3 : Prop := ∀ x m : ℕ, 375501 < x → 4 ≤ m → m%2 = 1 → x^2 ≠ 10^m+1124

/-- The surviving two-power equation in the 24 branch. -/
def H4 : Prop := ∀ x a b : ℕ, 375501 < x → 4 ≤ b → b ≤ a →
    a%2 = 1 → b%2 = 0 → x^2 ≠ 10^a+10^b+1024

theorem ends04 (h1 : H1) (h2 : H2) (n : ℕ) (hn : 375501 < n)
    (hs : n^2%100=4) (hw : (Nat.digits 10 (n^2/100)).sum = 5) :
    ∃ a : ℕ, n=10^a+2 := by
  have table : ∀ r : Fin 100, r.val^2%100=4 → r.val%50=2 ∨ r.val%50=48 := by decide
  have cases := table ⟨n%100, Nat.mod_lt _ (by decide)⟩ (by simpa only [← Nat.pow_mod] using hs)
  change n%100%50=2 ∨ n%100%50=48 at cases
  rcases cases with plus | minus
  · let k := n/50
    have eqn : n=50*k+2 := by dsimp [k]; omega
    have sq : n^2=100*(k*(25*k+2))+4 := by rw [eqn]; ring
    have q : n^2/100=k*(25*k+2) := by omega
    rw [q] at hw
    obtain ⟨a, ha⟩ := h1 k (by omega) hw
    refine ⟨a+2, ?_⟩
    rw [eqn, ha, pow_add]; ring
  · let k := n/50+1
    have eqn : n+2=50*k := by dsimp [k]; omega
    have hk : 0<k := by omega
    have plus : 25*k-2+2=25*k := by omega
    have sq : n^2=100*(k*(25*k-2))+4 := by
      nlinarith only [congrArg (·^2) eqn, congrArg (k * ·) plus, eqn]
    have q : n^2/100=k*(25*k-2) := by omega
    exact False.elim (h2 k (by omega) (q ▸ hw))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_461569_R1.H3 := by
  intro h1 h2 h3 h4 n hn hend _ hw
  let z := n^2
  have large : 10000 ≤ z := by dsimp [z]; nlinarith
  have units : z%10=4 := by
    dsimp [z]; rw [Nat.pow_mod]; rcases hend with h|h <;> norm_num [h]
  have evenSq : z%16 = 0 ∨ z%16 = 4 := by
    have test : ∀ r : Fin 16, r.val%2=0 → r.val^2%16=0 ∨ r.val^2%16=4 := by decide
    have neven : n%16%2=0 := by omega
    simpa only [← Nat.pow_mod] using test ⟨n%16, Nat.mod_lt _ (by decide)⟩ neven
  have s0 := one_digit z
  have s1 := one_digit (z/10)
  have s2 := one_digit (z/100)
  have s3 := one_digit (z/1000)
  norm_num only [Nat.div_div_eq_div_mul, Nat.reduceMul] at s1 s2 s3
  change (Nat.digits 10 z).sum=9 at hw
  have upper := digit_sum_pos (z/10000) (by omega)
  have tensEven : z/10%10%2=0 := by
    have table : ∀ r : Fin 100, r.val^2%10=4 → r.val^2%100/10%2=0 := by decide
    have h := table ⟨n%100, Nat.mod_lt _ (by decide)⟩ (by
      have mod100 := (Nat.pow_mod n 2 100).symm
      change (n%100)^2%10=4
      change n^2%10=4 at units
      omega)
    change (n%100)^2%100/10%2=0 at h
    rw [← Nat.pow_mod] at h
    omega
  have val4 : z%10000 = 1000*(z/1000%10)+100*(z/100%10)+10*(z/10%10)+4 := by
    have e1 := Nat.mod_add_div (z/10) 10
    have e2 := Nat.mod_add_div (z/100) 10
    have e3 := Nat.mod_add_div (z/1000) 10
    norm_num only [Nat.div_div_eq_div_mul, Nat.reduceMul] at e1 e2 e3
    have e0 := Nat.mod_add_div z 10
    have e4 := Nat.mod_add_div z 10000
    omega
  have budget : z/1000%10 + z/100%10 + z/10%10 ≤ 4 := by omega
  have test : ∀ a b c : Fin 10, a.val%2=0 → c.val+b.val+a.val ≤ 4 →
      let r := 1000*c.val+100*b.val+10*a.val+4
      (r%16=0 ∨ r%16=4) → r%100=4 ∨ r%100=44 ∨ r=224 ∨ r=1124 ∨ r=1024 := by decide
  have key := test ⟨_,Nat.mod_lt (z/10) (by decide : 0 < 10)⟩
    ⟨_,Nat.mod_lt (z/100) (by decide : 0 < 10)⟩
    ⟨_,Nat.mod_lt (z/1000) (by decide : 0 < 10)⟩ tensEven budget
  change ( _ %16=0 ∨ _ %16=4) → _ at key
  simp only [← val4, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 10000),
    Nat.mod_mod_of_dvd _ (by decide : 100 ∣ 10000)] at key
  have cases : z%100=4 ∨ z%100=44 ∨ z%10000=224 ∨ z%10000=1124 ∨ z%10000=1024 := key evenSq
  rcases cases with h | h | h | h | h
  · exact ends04 h1 h2 n hn h (by change (Nat.digits 10 (z/100)).sum = 5; omega)
  · have above : (Nat.digits 10 (z/100)).sum=1 := by omega
    obtain ⟨a, ha⟩ := (weight_one_two _).1 above
    have sq : n^2=10^(a+2)+44 := by
      change z=_
      rw [pow_add]; norm_num; omega
    exact False.elim (by have := (square_add_44 _ _ sq).2; omega)
  · obtain ⟨a, ha⟩ := (weight_one_two _).1 (show (Nat.digits 10 (z/10000)).sum=1 by omega)
    have sq : n^2=10^(a+4)+224 := by change z=_; rw [pow_add]; norm_num; omega
    exact False.elim (by have := (square_add_224 _ _ (by omega) sq).2; omega)
  · obtain ⟨a, ha⟩ := (weight_one_two _).1 (show (Nat.digits 10 (z/10000)).sum=1 by omega)
    have sq : n^2=10^(a+4)+1124 := by change z=_; rw [pow_add]; norm_num; omega
    exact False.elim (h3 n (a+4) hn (by omega) (odd_power_1124 _ _ (by omega) sq) sq)
  · obtain ⟨a,b,hab,he⟩ := (weight_one_two _).2
      (show (Nat.digits 10 (z/10000)).sum=2 by omega)
    have sq : n^2=10^(a+4)+10^(b+4)+1024 := by change z=_; rw [pow_add,pow_add]; norm_num; omega
    have odd : (a+4)%2=1 := by
      by_contra bad
      have par : (a+4)%2=0 := by omega
      obtain ⟨j,hj⟩ := Nat.dvd_of_mod_eq_zero par
      rw [hj] at sq
      exact suffix_branch_impossible j (b+4) n (by omega) (by omega) (by omega) sq
    exact False.elim (h4 n _ _ hn (by omega) (by omega) odd (even_lower_1024 _ _ _ odd sq) sq)

end OMA.R_mo_461569_R1_H3_R1
