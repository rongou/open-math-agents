-- Credit: @zhibuzhibu
import OMAReductions.R_oeis_a103959_R1
import Mathlib

-- Credit: @zhibuzhibu

namespace OMA.A103959H1Certificate

def trialOdd (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if n < d * d then true
      else decide (n % d ≠ 0) && trialOdd n fuel (d + 2)

theorem trial_sound (n fuel : ℕ) :
    ∀ d, trialOdd n fuel d = true →
      ∀ m, d ≤ m → m < d + 2 * fuel →
        m % 2 = d % 2 → m * m ≤ n → n % m ≠ 0 := by
  induction fuel with
  | zero =>
      intro d _ m hdm hmf _ _
      omega
  | succ fuel ih =>
      intro d ht m hdm hmf hparity hsq
      by_cases hstop : n < d * d
      · have hmul : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
        omega
      · simp only [trialOdd, if_neg hstop] at ht
        obtain ⟨hmod, htail⟩ := Bool.and_eq_true_iff.mp ht
        by_cases heq : m = d
        · subst m
          exact of_decide_eq_true hmod
        · exact ih (d + 2) htail m
            (by omega) (by omega) (by omega) hsq

theorem trial_complete (n : ℕ) (hp : n.Prime) (fuel : ℕ) :
    ∀ d, 2 ≤ d → trialOdd n fuel d = true := by
  induction fuel with
  | zero =>
      intro d _
      rfl
  | succ fuel ih =>
      intro d hd
      by_cases hstop : n < d * d
      · simp only [trialOdd, if_pos hstop]
      · have hdn : d < n := by
          calc
            d = d * 1 := by simp
            _ < d * d :=
              Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
            _ ≤ n := by omega
        have hmod : n % d ≠ 0 := by
          intro hz
          exact ((Nat.prime_def_lt'.mp hp).2 d hd hdn)
            (Nat.dvd_of_mod_eq_zero hz)
        simp only [trialOdd, if_neg hstop, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hmod, ih (d + 2) (by omega)⟩

def fastPrime (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else trialOdd n n 3

theorem fastPrime_iff (n : ℕ) :
    fastPrime n = true ↔ n.Prime := by
  constructor
  · intro h
    by_cases hsmall : n < 2
    · simp [fastPrime, hsmall] at h
    by_cases htwo : n = 2
    · subst n
      exact Nat.prime_two
    by_cases heven : n % 2 = 0
    · simp [fastPrime, hsmall, htwo, heven] at h
    have ht : trialOdd n n 3 = true := by
      simpa only [fastPrime, if_neg hsmall, if_neg htwo,
        if_neg heven] using h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro m hm hms hdvd
    have hmodtwo : m % 2 ≠ 0 := by
      intro hz
      have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero hz
      have h2n : 2 ∣ n := dvd_trans h2m hdvd
      exact heven (Nat.mod_eq_zero_of_dvd h2n)
    have hmr : m % 2 < 2 := Nat.mod_lt m (by decide)
    have hm3 : 3 ≤ m := by omega
    have hparity : m % 2 = 3 % 2 := by omega
    have hmn : m ≤ n := hms.trans (Nat.sqrt_le_self n)
    have hmod : n % m ≠ 0 :=
      trial_sound n n 3 ht m hm3 (by omega) hparity
        (Nat.le_sqrt.mp hms)
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  · intro hp
    have hn : 2 ≤ n := hp.two_le
    have hsmall : ¬ n < 2 := by omega
    by_cases htwo : n = 2
    · simp [fastPrime, htwo]
    have heven : n % 2 ≠ 0 := by
      intro hz
      exact ((Nat.prime_def_lt'.mp hp).2 2 (by decide) (by omega))
        (Nat.dvd_of_mod_eq_zero hz)
    simpa only [fastPrime, if_neg hsmall, if_neg htwo,
      if_neg heven] using
      (trial_complete n hp n 3 (by decide))

def search (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, start =>
      (fastPrime start && fastPrime (q * start - 2)) ||
        search q fuel (start + 1)

theorem search_sound (q fuel : ℕ) :
    ∀ start, search q fuel start = true →
      ∃ p : ℕ, start ≤ p ∧ p < start + fuel ∧
        p.Prime ∧ (q * p - 2).Prime := by
  induction fuel with
  | zero =>
      intro start h
      simp [search] at h
  | succ fuel ih =>
      intro start h
      change
        ((fastPrime start && fastPrime (q * start - 2)) ||
          search q fuel (start + 1)) = true at h
      rcases Bool.or_eq_true_iff.mp h with hnow | htail
      · obtain ⟨hp, hprod⟩ := Bool.and_eq_true_iff.mp hnow
        refine ⟨start, le_rfl, ?_,
          (fastPrime_iff start).mp hp,
          (fastPrime_iff (q * start - 2)).mp hprod⟩
        omega
      · obtain ⟨p, hlo, hhi, hp, hprod⟩ :=
          ih (start + 1) htail
        exact ⟨p, by omega, by omega, hp, hprod⟩

def smallPrimes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19]

def smallSearch (q : ℕ) : List ℕ → Bool
  | [] => false
  | p :: ps =>
      (decide (p ≤ q) && fastPrime (q * p - 2)) ||
        smallSearch q ps

theorem smallPrimes_prime :
    ∀ p ∈ smallPrimes, p.Prime := by
  intro p hp
  simp [smallPrimes] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

theorem smallSearch_sound (q : ℕ) (ps : List ℕ) :
    (∀ p ∈ ps, p.Prime) →
    smallSearch q ps = true →
    ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ (q * p - 2).Prime := by
  induction ps with
  | nil =>
      intro _ h
      simp [smallSearch] at h
  | cons p ps ih =>
      intro hall h
      change
        ((decide (p ≤ q) && fastPrime (q * p - 2)) ||
          smallSearch q ps) = true at h
      rcases Bool.or_eq_true_iff.mp h with hnow | htail
      · obtain ⟨hle, hprod⟩ := Bool.and_eq_true_iff.mp hnow
        exact ⟨p, hall p (by simp), of_decide_eq_true hle,
          (fastPrime_iff (q * p - 2)).mp hprod⟩
      · refine ih ?_ htail
        intro p' hp'
        exact hall p' (by simp [hp'])

def good (q : ℕ) : Bool :=
  if fastPrime q = true then
    smallSearch q smallPrimes || search q (q - 1) 2
  else true

theorem good_sound (q : ℕ) (hq : q.Prime) (hg : good q = true) :
    ∃ p : ℕ, p.Prime ∧ p ≤ q ∧ (q * p - 2).Prime := by
  have hb : fastPrime q = true := (fastPrime_iff q).mpr hq
  have hs :
      (smallSearch q smallPrimes || search q (q - 1) 2) = true := by
    simpa [good, hb] using hg
  rcases Bool.or_eq_true_iff.mp hs with hsmall | hsearch
  · exact smallSearch_sound q smallPrimes smallPrimes_prime hsmall
  · have hn : 2 ≤ q := hq.two_le
    obtain ⟨p, hlo, hhi, hp, hprod⟩ :=
      search_sound q (q - 1) 2 hsearch
    exact ⟨p, hp, by omega, hprod⟩

def allRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | start, len + 1 =>
      f start && allRange f (start + 1) len

theorem allRange_sound (f : ℕ → Bool) (len : ℕ) :
    ∀ start, allRange f start len = true →
      ∀ q, start ≤ q → q < start + len → f q = true := by
  induction len with
  | zero =>
      intro start _ q hlo hhi
      omega
  | succ len ih =>
      intro start h q hlo hhi
      change (f start && allRange f (start + 1) len) = true at h
      obtain ⟨hfirst, htail⟩ := Bool.and_eq_true_iff.mp h
      by_cases heq : q = start
      · simpa only [heq] using hfirst
      · exact ih (start + 1) htail q (by omega) (by omega)

def tally : ℕ → ℕ → ℕ
  | _, 0 => 0
  | start, len + 1 =>
      (if fastPrime start = true then 1 else 0) +
        tally (start + 1) len

theorem tally_spec (len : ℕ) :
    ∀ start,
      Nat.count Nat.Prime (start + len) =
        Nat.count Nat.Prime start + tally start len := by
  induction len with
  | zero =>
      intro start
      simp [tally]
  | succ len ih =>
      intro start
      calc
        Nat.count Nat.Prime (start + (len + 1)) =
            Nat.count Nat.Prime ((start + 1) + len) :=
          congrArg (Nat.count Nat.Prime) (by omega)
        _ = Nat.count Nat.Prime (start + 1) +
            tally (start + 1) len := ih (start + 1)
        _ = Nat.count Nat.Prime start + tally start (len + 1) := by
          rw [Nat.count_succ]
          simp only [tally, fastPrime_iff, Nat.add_assoc]

def chunkTotal : ℕ → ℕ
  | 0 => 0
  | b + 1 => chunkTotal b + tally (2000 * b) 2000

theorem chunkTotal_spec (b : ℕ) :
    chunkTotal b = Nat.count Nat.Prime (2000 * b) := by
  induction b with
  | zero =>
      simp [chunkTotal]
  | succ b ih =>
      change
        chunkTotal b + tally (2000 * b) 2000 =
          Nat.count Nat.Prime (2000 * (b + 1))
      rw [ih, show 2000 * (b + 1) = 2000 * b + 2000 by omega,
        tally_spec 2000 (2000 * b)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally0 : 300 ≤ tally (2000 * 0) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally1 : 240 ≤ tally (2000 * 1) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally2 : 230 ≤ tally (2000 * 2) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally3 : 220 ≤ tally (2000 * 3) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally4 : 220 ≤ tally (2000 * 4) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally5 : 200 ≤ tally (2000 * 5) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally6 : 210 ≤ tally (2000 * 6) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally7 : 210 ≤ tally (2000 * 7) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally8 : 200 ≤ tally (2000 * 8) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally9 : 190 ≤ tally (2000 * 9) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally10 : 200 ≤ tally (2000 * 10) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally11 : 200 ≤ tally (2000 * 11) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally12 : 190 ≤ tally (2000 * 12) 2000 := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem tally13 : 190 ≤ tally (2000 * 13) 2000 := by
  decide +kernel

theorem count_bound :
    3000 ≤ Nat.count Nat.Prime 28000 := by
  have h0 := tally0
  have h1 := tally1
  have h2 := tally2
  have h3 := tally3
  have h4 := tally4
  have h5 := tally5
  have h6 := tally6
  have h7 := tally7
  have h8 := tally8
  have h9 := tally9
  have h10 := tally10
  have h11 := tally11
  have h12 := tally12
  have h13 := tally13
  have h : 3000 ≤ chunkTotal 14 := by
    simp only [chunkTotal]
    omega
  simpa only [chunkTotal_spec] using h

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good0 : allRange good 0 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good1 : allRange good 2000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good2 : allRange good 4000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good3 : allRange good 6000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good4 : allRange good 8000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good5 : allRange good 10000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good6 : allRange good 12000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good7 : allRange good 14000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good8 : allRange good 16000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good9 : allRange good 18000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good10 : allRange good 20000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good11 : allRange good 22000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good12 : allRange good 24000 2000 = true := by
  decide +kernel

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem good13 : allRange good 26000 2000 = true := by
  decide +kernel

theorem good_blocks :
    ∀ b : Fin 14, allRange good (2000 * b.val) 2000 = true := by
  intro b
  fin_cases b
  · exact good0
  · exact good1
  · exact good2
  · exact good3
  · exact good4
  · exact good5
  · exact good6
  · exact good7
  · exact good8
  · exact good9
  · exact good10
  · exact good11
  · exact good12
  · exact good13

theorem good_below (q : ℕ) (hq : q < 28000) :
    good q = true := by
  let b : Fin 14 := ⟨q / 2000, by omega⟩
  refine allRange_sound good 2000 (2000 * b.val) (good_blocks b) q ?_ ?_
  · dsimp [b]
    omega
  · dsimp [b]
    omega

theorem nth_prime_bound (n : ℕ) (hn : n ≤ 3000) :
    Nat.nth Nat.Prime (n - 1) < 28000 := by
  apply Nat.nth_lt_of_lt_count
  exact lt_of_lt_of_le (by omega : n - 1 < 3000) count_bound

end OMA.A103959H1Certificate

theorem OMA.solution : OMA.R_oeis_a103959_R1.H1 := by
  intro n _hn hn
  have hq : (OMA.S_oeis_a103959.prime n).Prime := by
    change (Nat.nth Nat.Prime (n - 1)).Prime
    exact Nat.prime_nth_prime (n - 1)
  have hbound : OMA.S_oeis_a103959.prime n < 28000 := by
    change Nat.nth Nat.Prime (n - 1) < 28000
    exact OMA.A103959H1Certificate.nth_prime_bound n hn
  exact OMA.A103959H1Certificate.good_sound
    (OMA.S_oeis_a103959.prime n) hq
    (OMA.A103959H1Certificate.good_below _ hbound)
