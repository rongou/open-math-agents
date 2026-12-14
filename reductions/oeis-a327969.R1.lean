import OMAStatements.S_oeis_a327969

/-!
OEIS A327969. Two exit tests for the proposed seed 128. The derivative
can first hit a prime only at a squarefree input. The primorial-base
exponential can do so only at a primorial. Neither can do so in the first
two moves from *any* positive multiple of four. This gives a sharp bound
of five moves to zero, attained by 4, 9, 6, 5, 1, 0.

The parity observation and the two exit types are from @perturbedmuffin's desk note #817850.
-/

namespace OMA.R_oeis_a327969_R1

open OMA.S_oeis_a327969 Finset

/-- Test only the reachable even numbers with exactly one factor of two. -/
def H1 : Prop :=
  ∀ x, Relation.ReflTransGen Move 128 x → x % 4 = 2 →
    ∀ k : ℕ, 0 < k → x ≠ ∏ i ∈ range k, Nat.nth Nat.Prime i

/-- From a reachable number congruent to two modulo four, test that
number and the odd runs starting there. After the first odd output only
the derivative can extend an odd run. -/
def H2 : Prop :=
  ∀ y, Relation.ReflTransGen Move 128 y → y % 4 = 2 →
    ∀ x, Relation.ReflTransGen (fun u v => Move u v ∧ v % 2 = 1) y x →
    2 ≤ x → ¬ x.Prime → (∀ p : ℕ, p.Prime → ¬ p^2 ∣ x) → ¬ (∑ p ∈ x.primeFactors, x / p).Prime

open Nat

theorem aux_pos (f k n : ℕ) : 0 < expAux f k n := by
  induction f generalizing k n with
  | zero => simp [expAux]
  | succ f ih =>
    rw [expAux]
    exact Nat.mul_pos (pow_pos (Nat.prime_nth_prime _).pos _) (ih _ _)

private theorem aux_zero (a b : ℕ) : expAux a b 0 = 1 := by
  induction a generalizing b with
  | zero => rfl
  | succ a i => simp [expAux, i]

private theorem aux_large {f n : ℕ} (k : ℕ) (hn : 0 < n) (hf : n < f) :
    k+2 ≤ expAux f k n := by
  induction f generalizing k n with
  | zero => omega
  | succ f ih =>
    rw [expAux]
    let p := Nat.nth Nat.Prime k
    have hp : k+2 ≤ p := Nat.add_two_le_nth_prime k
    by_cases h : n%p = 0
    · have hq : 0 < n/p := Nat.div_pos (by by_contra! hlt; rw [Nat.mod_eq_of_lt hlt] at h; omega) (by omega)
      have := ih (k+1) hq (by have := Nat.div_lt_self hn (show 1 < p by omega); omega)
      change k+2 ≤ p^(n%p) * expAux f (k+1) (n/p)
      rw [h,pow_zero,one_mul]
      omega
    · exact hp.trans ((Nat.le_self_pow h p).trans
        (Nat.le_mul_of_pos_right _ (aux_pos _ _ _)))

private theorem primorial_exit {f n : ℕ} (k : ℕ) (hf : n < f)
    (h : (expAux f k n).Prime) :
    ∃ j, k ≤ j ∧ n = ∏ i ∈ Ico k j, Nat.nth Nat.Prime i := by
  induction f generalizing k n with
  | zero => omega
  | succ f ih =>
    let p := Nat.nth Nat.Prime k
    have hp : 2 ≤ p := (Nat.prime_nth_prime _).two_le
    change (p^(n%p) * expAux f (k+1) (n/p)).Prime at h
    have hm := Nat.mod_add_div n p
    have hn : n ≠ 0 := by
      intro e
      subst n
      clear hm
      simp [aux_zero] at h
      exact Nat.not_prime_one h
    by_cases hz : n%p = 0
    · rw [hz,pow_zero,one_mul] at h
      obtain ⟨j,hj,he⟩ := ih (k+1) (by
        have := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
        omega) h
      refine ⟨j,by omega,?_⟩
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_Ico.mpr
        (show k ≤ k ∧ k < j by omega))]
      have e : Ico k j \ {k} = Ico (k+1) j := by ext; simp; omega
      rw [e,← he]
      change n = p * (n/p)
      omega
    · have hd : p ∣ p^(n%p) * expAux f (k+1) (n/p) :=
        dvd_mul_of_dvd_left (dvd_pow_self _ hz) _
      have eq := (h.eq_one_or_self_of_dvd p hd).resolve_left (by omega)
      have hpow := Nat.le_self_pow hz p
      have zero : n/p = 0 := by
        by_contra! hne
        have hbig := aux_large (k+1) (Nat.pos_of_ne_zero hne) (by
          have := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp
          omega : n/p < f)
        nlinarith
      have one : n%p = 1 := by
        by_contra bad
        have h2 := Nat.pow_le_pow_right (show 0 < p by omega) (show 2 ≤ n%p by omega)
        have := Nat.le_mul_of_pos_right (p^(n%p)) (aux_pos f (k+1) (n/p))
        nlinarith
      refine ⟨k,le_rfl,?_⟩
      simp only [zero, mul_zero, add_zero, one] at hm
      simpa using hm.symm

theorem exp_prime {n : ℕ} (h : (expf n).Prime) :
    ∃ j, n = ∏ i ∈ range j, Nat.nth Nat.Prime i := by
  obtain ⟨j,_,hj⟩ := primorial_exit (n := n) 0 (Nat.lt_succ_self n) h
  exact ⟨j,by rwa [Finset.range_eq_Ico]⟩

private theorem term_le {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n / p * n.factorization p ≤ ad n :=
  Finset.single_le_sum (f := fun q => n/q * n.factorization q)
    (fun _ _ => Nat.zero_le _) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)

private theorem div_le_ad {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hd : p ∣ n) :
    n/p ≤ ad n := by
  have he : 1 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hn.ne').mp
    (by simpa using hd)
  exact (Nat.le_mul_of_pos_right _ he).trans (term_le hn hp hd)

theorem ad_large {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) : 2 ≤ ad n := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show n ≠ 1 by omega)
  have he := Nat.mul_div_cancel' hd
  have hh : 2 ≤ n/p := by
    by_contra! h
    have hpos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < n) hd) hp.pos
    rw [show n/p = 1 by omega,mul_one] at he
    exact hc (he ▸ hp)
  exact hh.trans (div_le_ad (by omega) hp hd)

private theorem squarefree_sum {n : ℕ} (hn : 0 < n)
    (sq : ∀ p : ℕ, p.Prime → ¬ p^2 ∣ n) :
    ad n = ∑ p ∈ n.primeFactors, n / p := by
  apply Finset.sum_congr rfl
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have hi := mt (hp.pow_dvd_iff_le_factorization hn.ne').mpr (sq p hp)
  have lo : 1 ≤ n.factorization p :=
    (hp.pow_dvd_iff_le_factorization hn.ne').mp (by simpa using hd)
  rw [show n.factorization p = 1 by omega,mul_one]

theorem ad_prime {n : ℕ} (hn : 0 < n) (ha : (ad n).Prime) :
    (∀ p : ℕ, p.Prime → ¬ p^2 ∣ n) ∧ ad n = ∑ p ∈ n.primeFactors, n / p := by
  have sq (p : ℕ) (hp : p.Prime) (hd : p^2 ∣ n) : False := by
    have d : p ∣ n := dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hd
    have hdiv : p ∣ ad n := by
      apply Finset.dvd_sum
      intro q hq
      apply dvd_mul_of_dvd_left
      rw [Nat.dvd_div_iff_mul_dvd (Nat.dvd_of_mem_primeFactors hq)]
      by_cases e : q = p
      · rwa [e,← pow_two]
      have hcop := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq) hp).mpr e
      exact hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq) d
    have he := (ha.eq_one_or_self_of_dvd p hdiv).resolve_left hp.ne_one
    have hv := (hp.pow_dvd_iff_le_factorization hn.ne').mp hd
    have hh := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn d) hp.pos)
      (Nat.dvd_div_of_mul_dvd (show p*p ∣ n by rwa [← pow_two]))
    have := term_le hn hp d
    nlinarith [hp.two_le, Nat.mul_le_mul hh hv]
  exact ⟨sq,squarefree_sum hn sq⟩

theorem ad_four {n : ℕ} (hn : 0 < n) (h : 4 ∣ n) : 4 ∣ ad n := by
  apply Finset.dvd_sum
  intro p hp
  obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases e : p = 2
  · subst p
    have lo : 2 ≤ n.factorization 2 := (Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mp h
    by_cases big : 3 ≤ n.factorization 2
    · exact dvd_mul_of_dvd_left (Nat.dvd_div_of_mul_dvd (a := 2) (b := 4)
        ((Nat.prime_two.pow_dvd_iff_le_factorization hn.ne').mpr big)) _
    rw [show n.factorization 2 = 2 by omega,Nat.div_mul_cancel hd]
    exact h
  · have hc := (Nat.coprime_primes pr Nat.prime_two).mpr e
    exact dvd_mul_of_dvd_left (Nat.dvd_div_of_mul_dvd
      ((hc.pow_right 2).mul_dvd_of_dvd_of_dvd hd h)) _

/-- Above the units digit every radix is odd. The parity of the digit
sum is therefore the parity of the remaining input. -/
private theorem aux_parity (f k n : ℕ) (hk : 0 < k) (hf : n ≤ f) :
    expAux f k n ≡ 1 [MOD 2] ∧ (expAux f k n).primeFactorsList.length ≡ n [MOD 2] := by
  induction f generalizing k n with
  | zero => simp [expAux, show n = 0 by omega, Nat.ModEq]
  | succ f ih =>
    let p := Nat.nth Nat.Prime k
    have hp : k+2 ≤ p := Nat.add_two_le_nth_prime k
    have pr : p.Prime := Nat.prime_nth_prime _
    have odd : p ≡ 1 [MOD 2] := pr.eq_two_or_odd.resolve_left (by omega)
    have hq : n/p ≤ f := by
      by_cases h : n = 0
      · simp [h]
      have := Nat.div_lt_self (Nat.pos_of_ne_zero h) (show 1 < p by omega)
      omega
    obtain ⟨h₁,h₂⟩ := ih (k+1) (n/p) (by omega) hq
    rw [expAux]
    change p^(n%p) * expAux f (k+1) (n/p) ≡ 1 [MOD 2] ∧
      (p^(n%p) * expAux f (k+1) (n/p)).primeFactorsList.length ≡ n [MOD 2]
    constructor
    · simpa using (odd.pow (n%p)).mul h₁
    · rw [(Nat.perm_primeFactorsList_mul (pow_pos pr.pos (n%p)).ne'
        (aux_pos f (k+1) (n/p)).ne').length_eq,List.length_append,
        pr.primeFactorsList_pow,List.length_replicate]
      have h₃ : (expAux f (k+1) (n/p)).primeFactorsList.length ≡ p * (n/p) [MOD 2] :=
        h₂.trans (by simpa using odd.symm.mul (Nat.ModEq.refl (n/p)))
      have h := (Nat.ModEq.refl (n%p) (n := 2)).add h₃
      rwa [Nat.mod_add_div] at h

private theorem ad_odd_input {x : ℕ} (hx : x ≡ 1 [MOD 2]) :
    ad x ≡ x.primeFactorsList.length [MOD 2] := by
  have he : ∑ p ∈ x.primeFactors, x.factorization p = x.primeFactorsList.length := by
    simpa using List.sum_toFinset_count_eq_length x.primeFactorsList
  rw [← he]
  apply Nat.ModEq.sum
  intro p hp
  have h : x/p ≡ 1 [MOD 2] := by
    have hn : ¬ 2 ∣ x/p := fun h =>
      (show ¬ 2 ∣ x by unfold Nat.ModEq at hx; omega)
        (dvd_trans h (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)))
    unfold Nat.ModEq
    omega
  simpa using h.mul (Nat.ModEq.refl (x.factorization p))

private theorem four_composite {n : ℕ} (h : 4 ∣ n) : ¬ n.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 4 h
  have := hp.eq_two_or_odd
  omega

private theorem exp_large {n : ℕ} (hn : 0 < n) : 2 ≤ expf n :=
  aux_large 0 hn (Nat.lt_succ_self _)

theorem first_exp {n : ℕ} (hn : 0 < n) (h : 4 ∣ n) :
    3 ≤ expf n ∧ expf n % 2 = 1 ∧ ¬ (expf n).Prime ∧ ad (expf n) % 2 = 0 := by
  have he : expf n = expAux n 1 (n/2) := by
    simp [expf, expAux, Nat.nth_prime_zero_eq_two, show n%2 = 0 by omega]
  have hl := exp_large hn
  obtain ⟨ho,hs⟩ := aux_parity n 1 (n/2) (by decide) (by omega)
  rw [← he] at ho hs
  have hd := (ad_odd_input ho).trans hs
  change expf n % 2 = 1 at ho
  change ad (expf n) % 2 = n/2%2 at hd
  refine ⟨by omega,ho,?_,by omega⟩
  intro pr
  have eq : ad (expf n) = 1 := by
    simp [ad,pr.primeFactors,pr.factorization_self,Nat.div_self pr.pos]
  omega

theorem second_move {n y : ℕ} (hn : 0 < n) (h : 4 ∣ n)
    (hy : Move (expf n) y) : 4 ≤ y ∧ y % 2 = 0 := by
  obtain ⟨hl,ho,hc,hd⟩ := first_exp hn h
  rcases hy with rfl | rfl
  · obtain ⟨p,hp,hp'⟩ := Nat.exists_prime_and_dvd (show expf n ≠ 1 by omega)
    have hle := div_le_ad (by omega) hp hp'
    have hpos := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < expf n) hp') hp.pos
    have hu : expf n / p ≠ 1 := by
      intro he
      have hh := Nat.mul_div_cancel' hp'
      rw [he,mul_one] at hh
      exact hc (hh ▸ hp)
    have hv : expf n / p ≠ 2 := by
      intro he
      have hh := Nat.mul_div_cancel' hp'
      rw [he] at hh
      omega
    omega
  · have eq : expf (expf n) = 2 * expAux (expf n) 1 (expf n / 2) := by
      rw [expf, expAux, Nat.nth_prime_zero_eq_two, ho, pow_one]
    have := aux_large (f := expf n) (n := expf n / 2) 1 (by omega) (by omega)
    omega

private theorem step_large {n y : ℕ} (hn : 2 ≤ n) (hp : ¬ n.Prime) (hy : Move n y) :
    2 ≤ y := by
  rcases hy with rfl | rfl
  · exact ad_large hn hp
  · exact exp_large (by omega)

private theorem from_four {n y : ℕ} (hn : 0 < n) (h : 4 ∣ n) (hy : Move n y) :
    2 ≤ y ∧ ¬ y.Prime := by
  refine ⟨step_large (by omega) (four_composite h) hy,?_⟩
  rcases hy with rfl | rfl
  · exact four_composite (ad_four hn h)
  · exact (first_exp hn h).2.2.1

/-- No positive multiple of four reaches zero in at most four moves. -/
theorem five_required {n x y z w : ℕ} (hn : 0 < n) (h : 4 ∣ n)
    (hx : Move n x) (hy : Move x y) (hz : Move y z) (hw : Move z w) :
    0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w := by
  have hx' := from_four hn h hx
  have hy' : 2 ≤ y ∧ ¬ y.Prime := by
    rcases hx with rfl | rfl
    · exact from_four (by omega) (ad_four hn h) hy
    · obtain ⟨h₁,h₂⟩ := second_move hn h hy
      exact ⟨by omega, fun pr => by have := pr.eq_two_or_odd; omega⟩
  have hz' := step_large hy'.1 hy'.2 hz
  refine ⟨by omega,by omega,by omega,?_⟩
  rcases hw with rfl | rfl
  · obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show z ≠ 1 by omega)
    exact lt_of_lt_of_le (Nat.div_pos (Nat.le_of_dvd (by omega) hd) hp.pos)
      (div_le_ad (by omega) hp hd)
  · exact aux_pos _ _ _

theorem sharp : Move 4 9 ∧ Move 9 6 ∧ Move 6 5 ∧ Move 5 1 ∧ Move 1 0 := by
  refine ⟨Or.inr ?_,Or.inl ?_,Or.inl ?_,Or.inl ?_,Or.inl ?_⟩
  · rw [expf,expAux,Nat.nth_prime_zero_eq_two,expAux,Nat.nth_prime_one_eq_three]
    norm_num [aux_zero]
  all_goals decide +kernel

theorem exp_even {n : ℕ} (h : n % 2 = 1) : 2 ∣ expf n := by
  rw [expf,expAux,Nat.nth_prime_zero_eq_two,h,pow_one]
  exact dvd_mul_right _ _

private theorem safe (h₁ : H1) (h₂ : H2) {n : ℕ} (h : Relation.ReflTransGen Move 128 n) :
    2 ≤ n ∧ ¬ n.Prime ∧ (4 ∣ n ∨
      (∃ a : ℕ, 0 < a ∧ 4 ∣ a ∧ n = expf a) ∨
      ∃ y, Relation.ReflTransGen Move 128 y ∧ y % 4 = 2 ∧
        Relation.ReflTransGen (fun u v => Move u v ∧ v % 2 = 1) y n) := by
  induction h with
  | refl => exact ⟨by decide,by decide,Or.inl (by decide)⟩
  | @tail x z hx hz ih =>
    obtain ⟨lo,composite,cases⟩ := ih
    have big := step_large lo composite hz
    refine ⟨big,?_⟩
    rcases cases with four | ⟨a,ha,ha',rfl⟩ | ⟨y,hy,r,run⟩
    · refine ⟨(from_four (by omega) four hz).2,?_⟩
      rcases hz with rfl | rfl
      · exact Or.inl (ad_four (by omega) four)
      · exact Or.inr (Or.inl ⟨x,by omega,four,rfl⟩)
    · obtain ⟨large,even⟩ := second_move ha ha' hz
      refine ⟨fun pr => by have := pr.eq_two_or_odd; omega,?_⟩
      by_cases d : 4 ∣ z
      · exact Or.inl d
      exact Or.inr (Or.inr ⟨z,hx.tail hz,by omega,.refl⟩)
    · have r' : x%4 = 2 ∨ x%2 = 1 := by
        cases run with
        | refl => exact Or.inl r
        | tail _ step => exact Or.inr step.2
      constructor
      · intro pr
        rcases hz with rfl | rfl
        · obtain ⟨sq,he⟩ := ad_prime (by omega : 0 < x) pr
          exact h₂ y hy r x run lo composite sq (he ▸ pr)
        · rcases r' with even | odd
          · obtain ⟨k,hk⟩ := exp_prime pr
            have hk' : 0 < k := by
              by_contra! hle
              simp [show k = 0 by omega] at hk
              omega
            exact h₁ x hx even k hk' hk
          · have eq : 2 = expf x := (pr.eq_one_or_self_of_dvd 2 (exp_even odd)).resolve_left (by decide)
            have hl := aux_large (n := x/2) (f := x) 1 (by omega) (by omega)
            rw [expf,expAux,Nat.nth_prime_zero_eq_two,odd,pow_one] at eq
            exact (show 2 ≠ 2 * expAux x 1 (x/2) by omega) eq
      · by_cases d : 4 ∣ z
        · exact Or.inl d
        right; right
        by_cases even : z%4 = 2
        · exact ⟨z,hx.tail hz,even,.refl⟩
        exact ⟨y,hy,r,run.tail ⟨hz,by omega⟩⟩

private theorem product_exp (k j : ℕ) (hk : k ≤ j) (f : ℕ)
    (hf : (∏ i ∈ Ico k j, Nat.nth Nat.Prime i) < f) :
    expAux f k (∏ i ∈ Ico k j, Nat.nth Nat.Prime i) = Nat.nth Nat.Prime j := by
  induction f generalizing k with
  | zero => omega
  | succ f ih =>
    by_cases h : k = j
    · subst k
      simp only [Ico_self,prod_empty,expAux]
      have hp := (Nat.prime_nth_prime j).two_le
      rw [Nat.mod_eq_of_lt hp,pow_one,Nat.div_eq_of_lt hp,aux_zero,mul_one]
    · have hp := (Nat.prime_nth_prime k).two_le
      have hprod : 0 < ∏ i ∈ Ico (k+1) j, Nat.nth Nat.Prime i :=
        Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
      rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_Ico.mpr
        (show k ≤ k ∧ k < j by omega))] at hf ⊢
      have e : Ico k j \ {k} = Ico (k+1) j := by ext; simp; omega
      rw [e] at hf ⊢
      rw [expAux,Nat.mul_mod_right,pow_zero,one_mul,Nat.mul_div_cancel_left _ (by omega)]
      apply ih (k+1) (by omega)
      nlinarith

theorem exp_primorial (j : ℕ) :
    expf (∏ i ∈ range j, Nat.nth Nat.Prime i) = Nat.nth Nat.Prime j := by
  rw [range_eq_Ico,expf]
  exact product_exp 0 j (Nat.zero_le _) _ (Nat.lt_succ_self _)

private theorem from_prime {n p : ℕ} (h : Relation.ReflTransGen Move n p)
    (hp : p.Prime) : Relation.ReflTransGen Move n 0 := by
  have he : Move p 1 := Or.inl (by simp [ad,hp.primeFactors,hp.factorization_self,
    Nat.div_self hp.pos])
  exact (h.tail he).tail (Or.inl (by decide +kernel))

/-- The two tests characterize nonreachability for the proposed seed exactly. -/
theorem criterion : (¬ Relation.ReflTransGen Move 128 0) ↔ H1 ∧ H2 := by
  constructor
  · intro hn
    constructor
    · intro x hx _ k _ e
      subst x
      exact hn (from_prime (hx.tail (Or.inr (exp_primorial k).symm)) (Nat.prime_nth_prime k))
    · intro y hy _ x run h _ sq hp
      have hx : Relation.ReflTransGen Move 128 x := by
        exact hy.trans (Relation.ReflTransGen.mono (r := fun u v => Move u v ∧ v % 2 = 1)
          (fun _ _ e => e.1) _ _ run)
      have he := squarefree_sum (by omega : 0 < x) sq
      exact hn (from_prime (hx.tail (Or.inl he.symm)) hp)
  · rintro ⟨h₁,h₂⟩ h
    have := (safe h₁ h₂ h).1
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a327969.main := by
  intro h₁ h₂
  exact ⟨128,by decide,criterion.mpr ⟨h₁,h₂⟩⟩

end OMA.R_oeis_a327969_R1
