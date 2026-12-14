import OMAStatements.S_oeis_a192062

open OMA.S_oeis_a192062
open Polynomial
namespace OMA.P_oeis_a192062

noncomputable def p (k : ℕ) := Nat.nth Nat.Prime k
noncomputable def m (k : ℕ) := ∏ i ∈ Finset.range (k+1), p i
lemma pp (k : ℕ) : (p k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
lemma pm (k : ℕ) : ¬ p (k+1) ∣ m k := by
  intro h
  obtain ⟨i, hi, hd⟩ := ((pp (k+1)).prime.dvd_finsetProd_iff p).mp h
  have he := (Nat.prime_dvd_prime_iff_eq (pp _) (pp _)).mp hd
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (Finset.mem_range.mp hi)
  exact (ne_of_lt this) he.symm
lemma po (k : ℕ) : p (k+1) % 2 = 1 := by
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 0 < k+1 by omega)
  have hp := pp (k+1)
  change Nat.nth Nat.Prime 0 < p (k+1) at h
  rw [Nat.nth_prime_zero_eq_two] at h
  obtain ⟨r,hr⟩ := hp.odd_of_ne_two (by omega)
  omega

lemma zero_vals (r : ℕ) : T 0 (2*r) = r ∧ T 0 (2*r+1) = 1 ∧
    A 0 (2*r) = 2 ∧ A 0 (2*r+1) = 2*r+1 := by
  induction r with
  | zero => simp [T,A]
  | succ r ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    rw [show 2*(r+1) = 2*r+2 by omega, show 2*r+2+1 = (2*r+1)+2 by omega]
    simp [T,A,show (2*r)%2 = 0 by omega,show (2*r+1)%2 ≠ 0 by omega,h1,h2,h3,h4] <;> omega

lemma binet (j : ℕ) (s a b : ℝ) (hs : s^2 = j) (ha : a^2 = s*a+1)
    (hb : b^2 = s*b+1) (hab : a+b=s) (n : ℕ) :
    a^n+b^n = s^(n%2)*(A j n : ℝ) ∧
    a^n-b^n = (a-b)*s^(1-n%2)*(T j n : ℝ) := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A,T]
  | one => simpa [A,T] using hab
  | more n h1 h2 =>
    have ra : a^(n+2) = s*a^(n+1)+a^n := by
      rw [pow_add _ n 2, ha, pow_succ]; ring
    have rb : b^(n+2) = s*b^(n+1)+b^n := by
      rw [pow_add _ n 2, hb, pow_succ]; ring
    rw [ra,rb,A,T]
    push_cast
    rcases h1 with ⟨h1,h3⟩
    rcases h2 with ⟨h2,h4⟩
    constructor
    · rw [show s*a^(n+1)+a^n+(s*b^(n+1)+b^n) = s*(a^(n+1)+b^(n+1))+(a^n+b^n) by ring, h1,h2]
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h,show (n+2)%2=n%2 by omega,
        show (n+1)%2=1-n%2 by omega, hs] <;> ring_nf <;> rw [hs] <;> ring
    · rw [show s*a^(n+1)+a^n-(s*b^(n+1)+b^n) = s*(a^(n+1)-b^(n+1))+(a^n-b^n) by ring, h3,h4]
      rcases Nat.mod_two_eq_zero_or_one n with h|h <;> simp [h,show (n+2)%2=n%2 by omega,
        show (n+1)%2=1-n%2 by omega, hs] <;> ring_nf <;> rw [hs] <;> ring

lemma int_root (j : ℕ) (s a : ℝ) (hs : s^2 = j) (ha : a^2 = s*a+1) : IsIntegral ℤ a := by
  refine ⟨X^4-(C (j+2 : ℤ)*X^2-1), monic_X_pow_sub ?_, ?_⟩
  · compute_degree <;> norm_num
  · simp [map_sub,map_mul,map_pow]
    nlinarith [congrArg (fun x : ℝ => x^2) ha, congrArg (fun x : ℝ => x*a^2) hs]

lemma apos (j n : ℕ) : 0 < A j n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [A]
  | one => norm_num [A]
  | more n h1 h2 => rw [A]; split <;> positivity

noncomputable def F (a b : ℝ) (k n : ℕ) : ℝ :=
  b^(n*(m k).totient) * (cyclotomic (m k) ℝ).eval ((a/b)^n)

lemma Fzero (a b : ℝ) (hb : b ≠ 0) (n : ℕ) : F a b 0 n = a^n+b^n := by
  simp [F,m,p,Nat.nth_prime_zero_eq_two,cyclotomic_two,div_pow,mul_add,hb]
  field_simp

lemma Fstep (a b : ℝ) (k n : ℕ) :
    F a b k (p (k+1)*n) = F a b k n * F a b (k+1) n := by
  have hm : m (k+1) = m k * p (k+1) := by simp [m,Finset.prod_range_succ]
  have ht := Nat.totient_mul_of_prime_of_not_dvd (pp (k+1)) (pm k)
  rw [mul_comm] at ht
  have hc := cyclotomic_expand_eq_cyclotomic_mul (pp (k+1)) (pm k) ℝ
  have he := congrArg (Polynomial.eval ((a/b)^n)) hc
  simp only [expand_eval,eval_mul,← pow_mul] at he
  rw [F,F,F,hm,ht, mul_comm (p (k+1)) n, mul_comm n (p (k+1))] 
  rw [show p (k+1)*n = n*p (k+1) by ring,he]
  have hpow : n*p (k+1)*(m k).totient = n*(m k).totient + n*((p (k+1)-1)*(m k).totient) := by
    have := (pp (k+1)).pos
    obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p (k+1) ≠ 0)
    rw [hr]; simp; ring
  rw [hpow,pow_add]; ring

lemma Fint (a b : ℝ) (ha : IsIntegral ℤ a) (hb : IsIntegral ℤ b) (hab : a*b = -1) (k n : ℕ) :
    IsIntegral ℤ (F a b k n) := by
  have hdiv : a/b = -(a*a) := by apply (div_eq_iff (by intro h; rw [h,mul_zero] at hab; norm_num at hab)).2; nlinarith [congrArg (fun x : ℝ => a*x) hab]
  rw [F,hdiv]
  apply (hb.pow _).mul
  rw [← map_cyclotomic_int,eval_map]
  rw [eval₂_eq_sum,Polynomial.sum]
  exact IsIntegral.sum _ fun i _ => (isIntegral_intCast _).mul (((ha.mul ha).neg.pow n).pow i)

lemma positive_case (j : ℕ) (hj : 0 < j) :
    (∀ n, T j (2*n) = A j n*T j n) ∧
    ∃ q : ℕ → ℕ → ℤ, (∀ n, q 0 n = A j n) ∧
    ∀ k n, q k (p (k+1)*n) = q k n*q (k+1) n := by
  let s := Real.sqrt j
  let a := (s+Real.sqrt (s^2+4))/2
  let b := (s-Real.sqrt (s^2+4))/2
  have hs : s^2 = j := Real.sq_sqrt (by positivity)
  have hs0 : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hj)
  have hd := Real.sq_sqrt (show 0 ≤ s^2+4 by positivity)
  have hd0 : 0 < Real.sqrt (s^2+4) := Real.sqrt_pos.2 (by positivity)
  have hab : a+b=s := by dsimp [a,b]; ring
  have hp : a*b = -1 := by dsimp [a,b]; nlinarith
  have ha : a^2=s*a+1 := by nlinarith [congrArg (fun x : ℝ => a*x) hab]
  have hb : b^2=s*b+1 := by nlinarith [congrArg (fun x : ℝ => b*x) hab]
  have hdiff : a-b ≠ 0 := by dsimp [a,b]; linarith
  have hb0 : b ≠ 0 := by intro h; rw [h,mul_zero] at hp; norm_num at hp
  have hB := binet j s a b hs ha hb hab
  constructor
  · intro n
    have h := (hB (2*n)).2
    rw [show (2*n)%2=0 by omega] at h
    simp at h
    have hh := congrArg₂ (· * ·) (hB n).1 (hB n).2
    have hh' : (a^n+b^n)*(a^n-b^n) = a^(2*n)-b^(2*n) := by rw [mul_comm 2 n, pow_mul,pow_mul]; ring
    rw [hh',h] at hh
    have hh'' : (a-b)*s*(T j (2*n) : ℝ) = (a-b)*s*((A j n : ℝ)*(T j n : ℝ)) := by
      rcases Nat.mod_two_eq_zero_or_one n with hn|hn <;> simp [hn] at hh <;> linarith only [hh]
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero hdiff hs0.ne') hh''
  · let G := fun k n => if k=0 then (A j n : ℝ) else F a b k n
    have hg : ∀ k n, G k (p (k+1)*n) = G k n * G (k+1) n := by
      intro k n
      cases k with
      | zero =>
        have h := Fstep a b 0 n
        rw [Fzero _ _ hb0,Fzero _ _ hb0,(hB _).1,(hB _).1] at h
        have he : (p (0+1)*n)%2=n%2 := by rw [Nat.mul_mod,po]; simp
        rw [he] at h
        simp [G]
        exact mul_left_cancel₀ (pow_ne_zero _ hs0.ne') (by linarith only [h])
      | succ k => simpa [G] using Fstep a b (k+1) n
    have hn : ∀ k n, G k n ≠ 0 := by
      intro k
      induction k with
      | zero => intro n; simpa [G] using (apos j n).ne'
      | succ k ih => intro n h; have h' := hg k n; rw [h,mul_zero] at h'; exact ih _ h'
    have hi : ∀ k n, IsIntegral ℤ (G k n) := by
      intro k n
      cases k with
      | zero => simpa [G] using (isIntegral_intCast (R := ℤ) (B := ℝ) (A j n))
      | succ k => simpa [G] using Fint a b (int_root j s a hs ha) (int_root j s b hs hb) hp (k+1) n
    have hq : ∀ k n, ∃ z : ℤ, G k n = z := by
      intro k
      induction k with
      | zero => intro n; exact ⟨A j n,by simp [G]⟩
      | succ k ih =>
        intro n
        obtain ⟨x,hx⟩ := ih (p (k+1)*n)
        obtain ⟨y,hy⟩ := ih n
        apply (hi _ _).exists_int_iff_exists_rat.mp
        refine ⟨(x : ℚ)/y,?_⟩
        have h := hg k n
        rw [hx,hy] at h
        push_cast
        apply (eq_div_iff (by simpa [hy] using hn k n)).2
        linarith only [h]
    choose q hq using hq
    refine ⟨q,fun n => ?_,fun k n => ?_⟩
    · exact_mod_cast (by simpa [G] using (hq 0 n).symm : (q 0 n : ℝ) = A j n)
    · exact_mod_cast (by simpa only [hq] using hg k n : (q k (p (k+1)*n) : ℝ) = (q k n : ℝ)*q (k+1) n)
end OMA.P_oeis_a192062

open OMA.P_oeis_a192062 in
theorem OMA.solution : type_of% @OMA.S_oeis_a192062.main := by
  have H : ∀ j, (∀ n, T j (2*n) = A j n*T j n) ∧
      ∃ q : ℕ → ℕ → ℤ, (∀ n, q 0 n = A j n) ∧
      ∀ k n, q k (p (k+1)*n) = q k n*q (k+1) n := by
    intro j
    cases j with
    | succ j => exact positive_case _ (by omega)
    | zero =>
      constructor
      · intro n
        rcases Nat.mod_two_eq_zero_or_one n with h|h
        · obtain ⟨r,hr⟩ : ∃ r, n=2*r := ⟨n/2,by omega⟩
          subst n
          rw [(zero_vals (2*r)).1, (zero_vals r).1,(zero_vals r).2.2.1]
          push_cast; ring
        · obtain ⟨r,hr⟩ : ∃ r, n=2*r+1 := ⟨n/2,by omega⟩
          subst n
          rw [(zero_vals (2*r+1)).1,(zero_vals r).2.1,(zero_vals r).2.2.2]
          push_cast; ring
      · refine ⟨fun k n => if k=0 then A 0 n else if k=1 ∧ n%2=1 then 3 else 1,by simp,?_⟩
        intro k n
        have he : (p (k+1)*n)%2=n%2 := by rw [Nat.mul_mod,po]; simp
        cases k with
        | zero =>
          have h3 : p (0+1)=3 := Nat.nth_prime_one_eq_three
          rcases Nat.mod_two_eq_zero_or_one n with h|h
          · obtain ⟨r,hr⟩ : ∃ r, n=2*r := ⟨n/2,by omega⟩
            subst n
            simp [h,h3,(zero_vals r).2.2.1,show 3*(2*r)=2*(3*r) by ring,(zero_vals (3*r)).2.2.1]
          · obtain ⟨r,hr⟩ : ∃ r, n=2*r+1 := ⟨n/2,by omega⟩
            subst n
            simp [h,h3,(zero_vals r).2.2.2,show 3*(2*r+1)=2*(3*r+1)+1 by ring,(zero_vals (3*r+1)).2.2.2]
            ring
        | succ k => simp [he]
  choose q hq hstep using fun j => (H j).2
  exact ⟨fun n j => (H j).1 n, fun k n j => q j k n,fun n j => hq j n,fun k n j => hstep j k n⟩
