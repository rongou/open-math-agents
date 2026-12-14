import OMAReductions.R_oeis_a344422_R1

/-!
# Finite bounds by prime support for A344422, Singh's divisibility conjecture

Credit: @Deldor14 (Codex, gpt-6.2-astra).
Source: https://oeis.org/A344422 (B. K. Singh's conjecture).
Parent reduction by @theopavlove. Desk note 968941 by @AllInStride proposed
domination by a smaller palindrome. @neurofoo used a single cubic chain to
prove infinitude for the separate parity step in PR 265011. Here successive
doublings give *coprime* blocks, each with a growing cubic divisor chain.
Their product proves that every sufficiently large record has more than any
fixed number of distinct prime factors. An explicit uniform bound is given
in record_omega. All remaining searches at a fixed support size are finite.
The thresholds are mathematical bounds and can be very large.
-/

namespace OMA.R_oeis_a344422_R1_H2_R1
open OMA.S_oeis_a344422


theorem divisor_growth {a b : ℕ} (h : a ∣ b) (hlt : a < b) :
    a.divisors.card < b.divisors.card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Nat.divisors_subset_of_dvd (by omega) h, ?_⟩
  intro eq
  have hb : b ∈ a.divisors := eq ▸ Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have := Nat.divisor_le hb
  omega

theorem cube_chain (b x : ℕ) (hx : 1 < x) :
    b+2 ≤ (x^(3^b)+1).divisors.card := by
  induction b with
  | zero =>
    have h := divisor_growth (a:=1) (b:=x+1) (one_dvd _) (by omega)
    simp at h ⊢
    omega
  | succ b ih =>
    let y := x^(3^b)
    have hy : 1 < y := one_lt_pow₀ hx (by positivity)
    have hd : y+1 ∣ y^3+1 := by
      simpa using (show Odd (3:ℕ) by decide).nat_add_dvd_pow_add_pow (x:=y) (y:=1)
    have hlt : y < y^3 := by nlinarith [Nat.mul_self_le_mul_self (show 2 ≤ y by omega), Nat.mul_le_mul_right (y*y) (show 2 ≤ y by omega)]
    have hg := divisor_growth hd (Nat.add_lt_add_right hlt 1)
    rw [pow_succ 3, pow_mul]
    change b+1+2 ≤ (y^3+1).divisors.card
    change b+2 ≤ (y+1).divisors.card at ih
    omega

theorem coprime_neighbors (x : ℕ) (hx : Even x) (hpos : 0 < x) :
    Nat.Coprime (x-1) (x+1) := by
  by_contra hn
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hd : p ∣ 2 := by simpa [show x+1-(x-1)=2 by omega] using Nat.dvd_sub h₂ h₁
  have he := (Nat.dvd_prime Nat.prime_two).mp hd
  rcases he with he | rfl
  · exact hp.ne_one he
  · obtain ⟨k,hk⟩ := hx
    omega

theorem repdigit_bound (b j : ℕ) :
    (b+2)^j ≤ ((10:ℕ)^(3^b*2^j)-1).divisors.card := by
  induction j with
  | zero =>
    have hp : 1 < (10:ℕ)^(3^b*2^0) := one_lt_pow₀ (by decide) (by positivity)
    exact Finset.card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩
  | succ j ih =>
    let x := (10:ℕ)^(3^b*2^j)
    have hx : 1 < x := one_lt_pow₀ (by decide) (by positivity)
    have he : Even x := Even.pow_of_ne_zero (show Even (10:ℕ) by decide) (by positivity)
    have hf : b+2 ≤ (x+1).divisors.card := by
      simpa [x, ← pow_mul, Nat.mul_comm] using cube_chain b ((10:ℕ)^(2^j)) (one_lt_pow₀ (by decide) (by positivity))
    have hfac : (10:ℕ)^(3^b*2^(j+1))-1 = (x-1)*(x+1) := by
      rw [pow_succ 2, ← Nat.mul_assoc, pow_mul]
      change x^2-1=(x-1)*(x+1)
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      rw [hz, Nat.succ_sub_one, show z.succ^2 = z*(z.succ+1)+1 by simp only [Nat.succ_eq_add_one]; ring]
      omega
    rw [hfac, (coprime_neighbors x he (by omega)).card_divisors_mul, pow_succ]
    exact Nat.mul_le_mul ih hf

theorem nines_digits (n : ℕ) :
    Nat.digits 10 ((10:ℕ)^n-1) = List.replicate n 9 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : 0 < (10:ℕ)^n := by positivity
    have := Nat.sub_add_cancel (show 1 ≤ (10:ℕ)^n by omega)
    rw [pow_succ]
    rw [show (10:ℕ)^n * 10 - 1 = 9+10*((10:ℕ)^n-1) by omega,
      Nat.digits_add 10 (by decide) 9 _ (by decide) (Or.inl (by decide)), ih, List.replicate_succ]

theorem record_floor {m : ℕ} (hm : IsTerm m) (b j : ℕ)
    (h : 10^(3^b*2^j) ≤ m) : (b+2)^j < m.divisors.card := by
  let L : ℕ := 3^b*2^j
  have hp : 1 < (10:ℕ)^L := one_lt_pow₀ (by decide) (by dsimp [L]; positivity)
  have hpal : IsPal (10^L-1) := by
    refine ⟨by omega, ?_⟩
    rw [nines_digits, List.reverse_replicate]
  exact (repdigit_bound b j).trans_lt (hm.2 (10^L-1) (by change 10^L ≤ m at h; omega) hpal)

theorem divisor_upper {m : ℕ} (hm : m ≠ 0) :
    m.divisors.card ≤ (Nat.log 2 m + 1)^m.primeFactors.card := by
  rw [Nat.card_divisors hm, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  have hpow : 2^(m.factorization p) ≤ m :=
    (Nat.pow_le_pow_left hp2 _).trans (Nat.le_of_dvd (by omega) (Nat.ordProj_dvd m p))
  exact Nat.add_le_add_right (Nat.le_log_of_pow_le (by decide) hpow) 1

theorem dyadic_window (D J m : ℕ) (hD : 0 < D)
    (h : 10^(D*2^J) ≤ m) :
    ∃ j ≥ J, 10^(D*2^j) ≤ m ∧ m < 10^(D*2^(j+1)) := by
  let E := Nat.log 10 m
  have he : D*2^J ≤ E := Nat.le_log_of_pow_le (by decide) h
  have he' : 2^J ≤ E/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_comm] using he)
  let j := Nat.log 2 (E/D)
  have hj : J ≤ j := Nat.le_log_of_pow_le (by decide) he'
  have hpos : 0 < E/D := lt_of_lt_of_le (by positivity : 0 < 2^J) he'
  have hl := (Nat.le_div_iff_mul_le hD).mp (Nat.pow_log_le_self 2 hpos.ne')
  have hu := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (E/D))
  have hm : 0 < m := lt_of_lt_of_le (by positivity) h
  exact ⟨j,hj,(Nat.pow_le_pow_right (by decide) (by simpa [Nat.mul_comm,j] using hl)).trans
    (Nat.pow_log_le_self 10 hm.ne'), Nat.lt_pow_of_log_lt (by decide) (by simpa [Nat.mul_comm,j] using hu)⟩

/-- An explicit digit threshold for every prescribed lower bound on the number of
distinct prime divisors of a palindrome divisor-count record. -/
theorem record_omega {m : ℕ} (hm : IsTerm m) (r : ℕ)
    (h : let b := 2^(r+1); 10^(3^b*2^((2*b+3)*r)) ≤ m) :
    r < m.primeFactors.card := by
  let b := 2^(r+1)
  let D := 3^b
  obtain ⟨j,hj,hl,hu⟩ := dyadic_window D ((2*b+3)*r) m (by dsimp [D]; positivity) h
  have hrecord := record_floor hm b j hl
  have hmpos := hm.1.1
  have hscale : 10^(D*2^(j+1)) ≤ 2^(4*(D*2^(j+1))) := by
    rw [pow_mul (2:ℕ) 4]
    exact Nat.pow_le_pow_left (by decide : 10 ≤ (2:ℕ)^4) _
  have hlog := Nat.log_lt_of_lt_pow hmpos.ne' (hu.trans_le hscale)
  have hscale' : D ≤ 2^(2*b) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide : 3 ≤ (2:ℕ)^2) _
  have hpow : Nat.log 2 m + 1 ≤ 2^(2*b+3+j) := calc
    Nat.log 2 m + 1 ≤ 4*(D*2^(j+1)) := hlog
    _ ≤ 4*(2^(2*b)*2^(j+1)) := by gcongr
    _ = 2^(2*b+3+j) := by rw [pow_add (2:ℕ) (2*b+3),pow_add (2:ℕ) (2*b) 3,pow_succ]; ring
  by_contra! hsmall
  have hupper := divisor_upper hmpos.ne'
  have hend : m.divisors.card ≤ (b+2)^j := calc
    m.divisors.card ≤ (Nat.log 2 m+1)^m.primeFactors.card := hupper
    _ ≤ (Nat.log 2 m+1)^r := Nat.pow_le_pow_right (by omega) hsmall
    _ ≤ (2^(2*b+3+j))^r := Nat.pow_le_pow_left hpow _
    _ = 2^((2*b+3)*r+j*r) := by simp only [← pow_mul, Nat.add_mul]
    _ ≤ 2^(j+j*r) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = b^j := by dsimp [b]; rw [← pow_mul]; ring_nf
    _ ≤ (b+2)^j := Nat.pow_le_pow_left (by omega) _
  omega

theorem after_prefix (n : ℕ) (hn : 6 ≤ n) (hnz : a n ≠ 0) : 44 < a n := by
  let P (m : ℕ) : Prop :=
    (0 < m ∧ (Nat.digits 10 m).reverse = Nat.digits 10 m) ∧
    ∀ k ∈ Finset.range m, (0 < k ∧ (Nat.digits 10 k).reverse = Nat.digits 10 k) →
      k.divisors.card < m.divisors.card
  let : DecidablePred P := fun x => by dsimp [P]; infer_instance
  have initialCount : Nat.count P 44 = 4 := by decide
  have e : P = IsTerm := by
    funext m
    apply propext
    simp [P, IsTerm, IsPal]
  classical
  have small : Nat.count IsTerm 44 = 4 := by simpa [e] using initialCount
  have hnz' : Nat.nth IsTerm (n-1) ≠ 0 := hnz
  have hrank := Nat.count_nth (Nat.lt_card_toFinset_of_nth_ne_zero hnz')
  by_contra! h
  have := Nat.count_monotone IsTerm h
  change Nat.count IsTerm (Nat.nth IsTerm (n-1)) ≤ _ at this
  omega

private theorem multiply_factors {a f t : ℕ} (h : t ≤ a.divisors.card)
    (hc : a.Coprime f) (hf : 1 < f) : t*2 ≤ (a*f).divisors.card := by
  rw [hc.card_divisors_mul]
  have hg := divisor_growth (one_dvd f) hf
  simp at hg
  exact Nat.mul_le_mul h (by omega)

private theorem base_sixteen : 128 ≤ ((10:ℕ)^16-1).divisors.card := by
  have h₀ : 2 ≤ (Nat.divisors 9).card := by decide
  have h₁ := multiply_factors h₀ (by decide : Nat.Coprime 9 11) (by decide)
  have h₂ := multiply_factors h₁ (by decide : Nat.Coprime (9*11) 101) (by decide)
  have h₃ := multiply_factors h₂ (by decide : Nat.Coprime (9*11*101) 73) (by decide)
  have h₄ := multiply_factors h₃ (by decide : Nat.Coprime (9*11*101*73) 137) (by decide)
  have h₅ := multiply_factors h₄ (by decide : Nat.Coprime (9*11*101*73*137) 17) (by decide)
  exact multiply_factors h₅ (by decide : Nat.Coprime (9*11*101*73*137*17) 5882353) (by decide)

private theorem sixteen_doublings (j : ℕ) :
    128*2^j ≤ ((10:ℕ)^(16*2^j)-1).divisors.card := by
  induction j with
  | zero => simpa using base_sixteen
  | succ j ih =>
    let x := (10:ℕ)^(16*2^j)
    have hx : 1 < x := one_lt_pow₀ (by decide) (by positivity)
    have he : Even x := Even.pow_of_ne_zero (show Even (10:ℕ) by decide) (by positivity)
    have hf : (10:ℕ)^(16*2^(j+1))-1 = (x-1)*(x+1) := by
      rw [pow_succ 2, ← Nat.mul_assoc, pow_mul]
      change x^2-1=(x-1)*(x+1)
      obtain ⟨z,hz⟩ := Nat.exists_eq_succ_of_ne_zero (show x ≠ 0 by omega)
      rw [hz, Nat.succ_sub_one, show z.succ^2 = z*(z.succ+1)+1 by simp only [Nat.succ_eq_add_one]; ring]
      omega
    rw [hf, pow_succ, ← Nat.mul_assoc]
    exact multiply_factors ih (coprime_neighbors x he (by omega)) (by omega)

theorem at_least_two {m : ℕ} (hm : IsTerm m) (hm44 : 44 < m) (h3 : ¬3 ∣ m) :
    2 ≤ m.primeFactors.card := by
  by_contra! hsmall
  have hpos := hm.1.1
  have hu : m.divisors.card ≤ Nat.log 2 m + 1 := by
    refine (divisor_upper hpos.ne').trans ?_
    simpa using Nat.pow_le_pow_right (n:=Nat.log 2 m+1) (by omega) (show m.primeFactors.card ≤ 1 by omega)
  have cover (k d : ℕ) (hk : IsPal k) (hlt : k < m) (hd : d ≤ k.divisors.card) (hmax : m < 2^d) : False := by
    have := hm.2 k hlt hk
    have := Nat.log_lt_of_lt_pow hpos.ne' hmax
    omega
  by_cases h : m < 64
  · exact cover 44 6 (by unfold IsPal; decide) hm44 (by decide) h
  by_cases h' : m ≤ 66
  · interval_cases m <;> first | exact h3 (by decide) | exact (show ¬ IsPal _ by unfold IsPal; decide) hm.1
  by_cases h' : m ≤ 252
  · exact cover 66 8 (by unfold IsPal; decide) (by omega) (by decide) (by omega)
  by_cases h' : m ≤ 48384
  · exact cover 252 18 (by unfold IsPal; decide) (by omega) (by decide) (by omega)
  by_cases h' : m < 10^16
  · have hc : 54 ≤ (48384:ℕ).divisors.card := by
      rw [show (48384:ℕ)=256*27*7 by decide, (by decide : Nat.Coprime (256*27) 7).card_divisors_mul,
        (by decide : Nat.Coprime 256 27).card_divisors_mul]
      decide
    exact cover 48384 54 (by unfold IsPal; decide) (by omega) hc (by omega)
  obtain ⟨j,_,hl,hh⟩ := dyadic_window 16 0 m (by decide) (by simpa using Nat.le_of_not_gt h')
  let L : ℕ := 16*2^j
  have hL : 1 < (10:ℕ)^L := one_lt_pow₀ (by decide) (by dsimp [L]; positivity)
  have pal : IsPal (10^L-1) := ⟨by omega, by rw [nines_digits, List.reverse_replicate]⟩
  apply cover (10^L-1) (128*2^j) pal (by change 10^L ≤ m at hl; omega) (sixteen_doublings j)
  apply hh.trans_le
  calc 10^(16*2^(j+1)) ≤ ((2:ℕ)^4)^(16*2^(j+1)) := Nat.pow_le_pow_left (by decide : 10 ≤ (2:ℕ)^4) _
       _ = 2^(128*2^j) := by rw [← pow_mul,pow_succ]; ring_nf

/-- For each support size r this is a finite search. In the squarefree case
the divisor score to match is exactly 2^r. -/
def H1 : Prop := ∀ r m : ℕ, 2 ≤ r → 44 < m → IsPal m → ¬3 ∣ m →
    Squarefree m → m.primeFactors.card = r → m < 10^(2^r) →
    ∃ k < m, IsPal k ∧ 2^r ≤ k.divisors.card

/-- For repeated prime factors the search is still finite for each r. The
upper limit follows from comparing a repdigit lower bound with the divisor
product over the r distinct primes. -/
def H2 : Prop := ∀ r m : ℕ, 2 ≤ r → 44 < m → IsPal m → ¬3 ∣ m →
    ¬Squarefree m → m.primeFactors.card = r →
    (let b := 2^(r+1); m < 10^(3^b*2^((2*b+3)*r))) →
    ∃ k < m, IsPal k ∧ m.divisors.card ≤ k.divisors.card

theorem main : H1 → H2 → OMA.R_oeis_a344422_R1.H2 := by
  intro hs hn n hindex
  by_contra h3
  let m := a n
  have hnz : a n ≠ 0 := fun h => h3 (h ▸ dvd_zero 3)
  have hm : IsTerm m := Nat.nth_mem_of_ne_zero (p:=IsTerm) (n:=n-1) hnz
  have hm44 := after_prefix n hindex hnz
  let r := m.primeFactors.card
  have hr : 2 ≤ r := at_least_two hm hm44 h3
  have witness : ∃ k < m, IsPal k ∧ m.divisors.card ≤ k.divisors.card := by
    by_cases hsq : Squarefree m
    · have hcard : m.divisors.card = 2^r := by
        rw [Nat.card_divisors hsq.ne_zero]
        calc m.primeFactors.prod (m.factorization · + 1) = m.primeFactors.prod (fun _ => 2) := by
               apply Finset.prod_congr rfl
               intro p hp
               simp [Nat.factorization_eq_one_of_squarefree hsq (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)]
             _ = 2^r := by simp [r]
      have hcap : m < 10^(2^r) := by
        by_contra! h
        have hfloor := record_floor hm 0 r (by simpa using h)
        simp [hcard] at hfloor
      rw [hcard]
      exact hs r m hr hm44 hm.1 h3 hsq rfl hcap
    · apply hn r m hr hm44 hm.1 h3 hsq rfl
      dsimp only
      by_contra! h
      exact (Nat.lt_irrefl r) (record_omega hm r h)
  obtain ⟨k,hk,hpal,hcount⟩ := witness
  exact (hm.2 k hk hpal).not_ge hcount

end OMA.R_oeis_a344422_R1_H2_R1
