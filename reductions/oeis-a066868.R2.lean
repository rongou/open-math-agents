import OMAStatements.S_oeis_a066868
/-!
The prime-translate conjecture is equivalent to the absence of all finite
prime obstructions arbitrarily far along each sequence of translates, together
with a finite-cover property for a progression containing only composites.
The factorial construction also proves infinitely many safe primes are necessary.
A sharp unconditional local sieve uses the first 25 safe-prime sums for 210p.
Enumeration via Nat.count and Nat.nth_count credits @antigravity (PR #211780).
Credit: @Deldor14. @perturbedmuffin discussed the modulus six in note #852027.
-/
namespace OMA.R_oeis_a066868_R2
open OMA.S_oeis_a066868 Finset

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem safePredicate :
    IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime) := by
  funext q; apply propext
  constructor
  · rintro ⟨hp,r,hr,rfl⟩
    exact ⟨by omega, by rwa [show (2*r+1-1)/2=r by omega], hp⟩
  · rintro ⟨ho,hr,hq⟩
    exact ⟨hq,_,hr,by omega⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem firstFive : Nat.nth IsSafePrime 0 = 5 := by
  rw [safePredicate]
  let P := fun q : ℕ => q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime
  change Nat.nth P 0 = 5
  rw [←show Nat.count P 5=0 by decide]
  exact Nat.nth_count (by decide : P 5)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem positivePrefix (first : Nat.nth IsSafePrime 0 = 5) {k : ℕ} (hk : 0 < k) :
    1 < ∑ i ∈ range k, Nat.nth IsSafePrime i := by
  have small := Finset.single_le_sum (f:=Nat.nth IsSafePrime) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem finiteWindow (K H a m : ℕ) (hm : 0 < m) :
    ∃ B : ℕ, 0 < B ∧ ∀ t : ℕ, 0 < t → ∀ h ≤ H, ∀ k ≤ K, 0 < k →
    ¬ (a+t*m*B+h+∑ i ∈ range k, Nat.nth IsSafePrime i).Prime := by
  let S := fun k => ∑ i ∈ range k, Nat.nth IsSafePrime i
  refine ⟨(a+H+S K).factorial,Nat.factorial_pos _,?_⟩
  intro t ht h hh k hk hp
  let v := a+h+S k
  have hv : 1 < v := by have := positivePrefix firstFive hp; dsimp [v,S]; omega
  have leS : S k ≤ S K := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk); intros; positivity
  have d : v ∣ (a+H+S K).factorial := Nat.dvd_factorial (by omega) (by dsimp [v]; omega)
  have dv : v ∣ a+t*m*(a+H+S K).factorial+h+S k := by
    rw [show a+t*m*(a+H+S K).factorial+h+S k = v+t*m*(a+H+S K).factorial by dsimp [v]; omega]
    exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right d _)
  intro pr
  rcases (Nat.dvd_prime pr).mp dv with he|he
  · omega
  · have positive : 0 < t*m*(a+H+S K).factorial := by positivity
    change v = a+t*m*(a+H+S K).factorial+h+S k at he
    dsimp only [v] at he; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem necessaryInfinitude
    (h : type_of% @OMA.S_oeis_a066868.main) : (Set.ofPred IsSafePrime).Infinite := by
  intro fin
  let K := fin.toFinset.card
  obtain ⟨B,hB,hole⟩ := finiteWindow K 0 0 1 (by decide)
  obtain ⟨k,hk,hpr⟩ := h B
  have stab (l : ℕ) : (∑ i ∈ range (K+l), Nat.nth IsSafePrime i) =
      ∑ i ∈ range K, Nat.nth IsSafePrime i := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [←Nat.add_assoc,Finset.sum_range_succ,ih,Nat.nth_of_card_le fin (by dsimp [K]; omega),add_zero]
  have hK : 0 < K := by
    by_contra! hz
    have := Nat.nth_of_card_le fin (n:=0) (by change K≤0; omega)
    have := firstFive
    omega
  by_cases le : k≤K
  · exact hole 1 (by decide) 0 (by decide) k le hk (by simpa using hpr)
  · have hs := stab (k-K)
    rw [show K+(k-K)=k by omega] at hs
    rw [hs] at hpr
    exact hole 1 (by decide) 0 (by decide) K le_rfl hK (by simpa using hpr)

theorem late_rough_of_prime_translates (s : ℕ → ℕ) (mono : Monotone s) (first : 1 < s 1)
    (all : ∀ a : ℕ, ∃ k : ℕ, 1 ≤ k ∧ (a+s k).Prime) (n b K : ℕ) :
    ∃ k : ℕ, K < k ∧ (n+s k).Coprime (Nat.factorial b) := by
  let d := max b (n+s K)
  let c := d.factorial
  have pos : 0 < c := Nat.factorial_pos _
  obtain ⟨k,hk,hp⟩ := all (n+c)
  have size := mono hk
  have rough : (n+s k).Coprime c := by
    by_contra h
    obtain ⟨p,prime,hd,hc⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have div : p ∣ n+c+s k := by
      simpa only [Nat.add_right_comm n c (s k)] using (dvd_add hd hc)
    have le := Nat.le_of_dvd pos hc
    rcases (Nat.dvd_prime hp).mp div with h|h
    · have := prime.two_le; omega
    · omega
  have late : K < k := by
    by_contra! bounded
    have sk := mono bounded
    have hdiv : n+s k ∣ c := Nat.dvd_factorial (by omega) (by change n+s k ≤ max b (n+s K); exact le_trans (by omega) (le_max_right _ _))
    have impossible := rough.coprime_dvd_right hdiv
    rw [Nat.coprime_self] at impossible
    omega
  exact ⟨k,late,rough.coprime_dvd_right (Nat.factorial_dvd_factorial (le_max_left _ _))⟩

theorem safe_prime_late_rough (h : type_of% @OMA.S_oeis_a066868.main) (n b K : ℕ) :
    ∃ k : ℕ, K < k ∧ (n+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime b.factorial := by
  let s := fun k => ∑ i ∈ range k, Nat.nth IsSafePrime i
  have mono : Monotone s := fun _ _ hab => sum_le_sum_of_subset_of_nonneg (range_mono hab) (by intros; positivity)
  have first : 1 < s 1 := by
    have eqp : IsSafePrime = (fun q : ℕ => q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime) := by
      funext q; apply propext
      constructor
      · rintro ⟨hp,r,hr,rfl⟩; exact ⟨by omega,by rwa [show (2*r+1-1)/2=r by omega],hp⟩
      · rintro ⟨odd,hr,hp⟩; exact ⟨hp,_,hr,by omega⟩
    simp only [s,sum_range_one,eqp]
    let P := fun q : ℕ => q % 2 = 1 ∧ ((q-1)/2).Prime ∧ q.Prime
    change 1 < Nat.nth P 0
    rw [←show Nat.count P 5=0 by decide,Nat.nth_count (by decide : P 5)]
    decide
  exact late_rough_of_prime_translates s mono first h n b K


set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem enumeratePrefix (P : ℕ → Prop) [DecidablePred P]
    (heq : IsSafePrime = P) (xs : List ℕ) :
    let scan := fun (l : List ℕ) => l.foldr (fun q rest lo =>
      decide (lo ≤ q ∧ P q ∧ Nat.count (fun t => P (lo+t)) (q-lo) = 0) && rest (q+1))
      (fun _ : ℕ => true)
    scan xs 0 = true →
    ∀ k ≤ xs.length, ∑ i ∈ range k, Nat.nth IsSafePrime i = (xs.take k).sum := by
  intro scan verified
  rw [heq]
  have aux (l : List ℕ) (lo j : ℕ) (hc : Nat.count P lo=j) (hv : scan l lo=true) :
      ∀ k ≤ l.length, ∑ i ∈ range k, Nat.nth P (j+i) = (l.take k).sum := by
    induction l generalizing lo j with
    | nil => intro k hk; simp_all
    | cons x l ih =>
      change (_ && scan l (x+1))=true at hv
      rw [Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hle,hx,hzero⟩,ht⟩ := hv
      have cx : Nat.count P x=j := by
        have hg := Nat.count_add P lo (x-lo)
        rw [show lo+(x-lo)=x by omega,hzero,hc,add_zero] at hg
        exact hg
      have nx : Nat.nth P j=x := cx ▸ Nat.nth_count hx
      have cnext : Nat.count P (x+1)=j+1 := by rw [Nat.count_succ,if_pos hx,cx]
      intro k hk; cases k with
      | zero => simp
      | succ k =>
        rw [Finset.sum_range_succ']
        simp only [List.take_succ_cons,List.sum_cons,Nat.add_zero,nx]
        rw [add_comm]
        congr 1
        simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (x+1) (j+1) cnext ht k (by simpa using hk)
  simpa only [Nat.zero_add] using aux xs 0 0 (Nat.count_zero P) verified


private theorem first25 : ∀ k ≤ 25, ∑ i ∈ range k, Nat.nth IsSafePrime i = (([5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983] : List ℕ).take k).sum := by
  exact enumeratePrefix _ safePredicate ([5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983] : List ℕ) (by decide +kernel)

private theorem triple (n p : ℕ) (hp : p.Prime) (x : Fin 3 → ℕ)
    (wheel : ∀ j, (n+x j).Coprime 210)
    (delta : (x 1-x 0).gcd (x 2-x 0) ∣ 210) :
    ∃ j, (n+x j).Coprime (210*p) := by
  by_contra! h
  have div (i : Fin 3) : p ∣ n+x i := by
    by_contra hd
    exact h i (Nat.coprime_mul_iff_right.mpr ⟨wheel i,(hp.coprime_iff_not_dvd.mpr hd).symm⟩)
  have sub (i : Fin 3) : p ∣ x i-x 0 := by
    simpa only [Nat.add_sub_add_left] using (Nat.dvd_sub (div i) (div 0))
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,div 0,(Nat.dvd_gcd (sub 1) (sub 2)).trans delta⟩) (wheel 0)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem window25 (n p : ℕ) (hp : p.Prime) : ∃ k : ℕ, 1 ≤ k ∧ k ≤ 25 ∧
    (n+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (210*p) := by
  let rows : Array ℕ := #[14594,9313,23182,17769,10436,7329,6208,7265,4160,15721,23044,7329,8384,15651,4160,9379,12484,7329,6208,13537,8322,9379,24902,17835,12352,7265,16704,15523,10436,11425,25026,9441,10496,17891,10436,7329,6208,13539,4160,11557,25296,7329,8384,13603,14466,11557,10436,7329,6208,9441,8322,11555,18826,17835,8384,7265,4160,15523,12484,7329,14594,7265,10496,11555,10436,13671,12352,7265,10496,11557,25156,11425,14726,19881,4160,15523,10436,7329,6208,13607,8322,9379,12614,24107,6208,9313,14466,24101,10436,7329,14594,7265,10496,11555,12612,7329,12480,7265,4160,11557,23044,7329,8384,15779,4160,9379,10436,17831,12352,9441,16840,9379,12614,19883,12482,9441,4160,15523,10436,7329,18690,9443,10496,11555,12614,7329,6208,13409,16514,11557,23044,7329,8384,13603,4160,11555,12612,7329,8384,9441,8322,9379,18822,17835,6208,7265,4160,15523,10436,13671,14594,7265,10496,11555,10436,11425,12482,13537,4160,21989,23044,7329,8384,13603,4160,9379,12614,7329,6208,15649,14466,11557,12614,20013,6208,7265,4160,17891,12612,7329,25032,7265,10496,11555,12484,7329,6208,7265,4160,11557,23044,17767,14592,13603,10496,9379,10436,19617,12482,9441,8322,17571,12614,17835,6208,9443,4160,15523,12614,7329]
  let idx := fun (a j : ℕ) => (rows[a]! >>> (5*j)) % 32 + 1
  let x := fun (a j : ℕ) => (([5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983] : List ℕ).take (idx a j)).sum
  have table : ((List.range 210).all fun a => ((List.range 3).all fun j =>
    decide (idx a j ≤ 25 ∧ (a+x a j).Coprime 210)) && decide ((x a 1-x a 0).gcd (x a 2-x a 0) ∣ 210))=true := by decide +kernel
  let a := n%210
  have ha : a < 210 := Nat.mod_lt _ (by decide)
  have row := List.all_eq_true.mp table a (List.mem_range.mpr ha)
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at row
  have wh (j : Fin 3) : (n+x a j).Coprime 210 := by
    have h := (row.1 j j.isLt).2
    change Nat.gcd _ 210 = 1 at h ⊢
    rw [Nat.gcd_comm,Nat.gcd_rec 210 (n+x a j)]
    rw [Nat.gcd_comm,Nat.gcd_rec 210 (a+x a j)] at h
    simpa only [a,Nat.add_mod,Nat.mod_mod] using h
  obtain ⟨j,hj⟩ := triple n p hp (fun i => x a i) wh row.2
  have bound := (row.1 j j.isLt).1
  exact ⟨idx a j,by dsimp only [idx]; omega,bound,by rwa [first25 _ bound]⟩

theorem sharp : Nat.Prime 97 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ 24 →
    ¬ (4450+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime (210*97) := by
  refine ⟨by decide,?_⟩
  intro k hk hle
  rw [first25 _ (by omega)]
  have tab : ((List.range 24).all fun i => !decide ((4450+(([5, 7, 11, 23, 47, 59, 83, 107, 167, 179, 227, 263, 347, 359, 383, 467, 479, 503, 563, 587, 719, 839, 863, 887, 983] : List ℕ).take (i+1)).sum).Coprime (210*97)))=true := by decide +kernel
  have h := List.all_eq_true.mp tab (k-1) (List.mem_range.mpr (by omega))
  simpa only [show k-1+1=k by omega,Bool.not_eq_true',decide_eq_false_iff_not] using h

def H1 : Prop := ∀ n b K : ℕ, ∃ k : ℕ, K < k ∧
  (n+∑ i ∈ range k, Nat.nth IsSafePrime i).Coprime b.factorial

def H2 : Prop := ∀ n : ℕ, (∀ k : ℕ, 1 ≤ k → ¬ (n+∑ i ∈ range k, Nat.nth IsSafePrime i).Prime) →
  ∃ B : ℕ, ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ p ≤ B ∧ p ∣ n+∑ i ∈ range k, Nat.nth IsSafePrime i

theorem necessaryConditions (h : type_of% @OMA.S_oeis_a066868.main) : H1 ∧ H2 := by
  refine ⟨safe_prime_late_rough h,?_⟩
  intro n bad
  obtain ⟨k,hk,hp⟩ := h n
  exact False.elim (bad k hk hp)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066868.main := by
  intro rough cover n
  by_contra! h
  obtain ⟨B,hB⟩ := cover n h
  obtain ⟨k,hk,hc⟩ := rough n B 0
  obtain ⟨p,hp,hle,hd⟩ := hB k hk
  exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,hd,Nat.dvd_factorial hp.pos hle⟩) hc
end OMA.R_oeis_a066868_R2
