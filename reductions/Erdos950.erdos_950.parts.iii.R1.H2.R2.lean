import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prime reciprocal sums in dyadic windows

For Erdős problem 950(iii), we prove a uniform bound for distant prime
shifts using the product of the primes dividing a binomial coefficient.
The full asymptotic estimate is equivalent to its restriction to short
windows at prime successors. That restricted estimate remains open.

Problem and historical context: https://www.erdosproblems.com/950
-/

namespace OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R2
open Finset
open scoped BigOperators

private def shifts (n : ℕ) : Finset ℕ := (Icc 1 n).filter fun d => (n-d).Prime
private def shell (n k : ℕ) : Finset ℕ := (shifts n).filter fun d => 2^k ≤ d ∧ d < 2^(k+1)
private def weight (S : Finset ℕ) : ℚ := ∑ d ∈ S,(1:ℚ)/(d:ℚ)

private theorem dyadic_factorial (j : ℕ) : 2^(j*2^j) ≤ 2^(2*2^j)*(2^j).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    let h := 2^j
    have inv : 2^(j*h) ≤ 2^(2*h)*h.factorial := ih
    have hf : h.factorial*h^h ≤ (h*2).factorial := by
      calc _ ≤ h.factorial*(h+1)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
           _ ≤ (h+h).factorial := Nat.factorial_mul_pow_le_factorial
           _ = _ := by rw [show h+h=h*2 by omega]
    rw [pow_succ (2:ℕ) j]
    change 2^((j+1)*(h*2)) ≤ 2^(2*(h*2))*(h*2).factorial
    calc _ = 2^(j*h)*h^h*2^(2*h) := by
              dsimp only [h]; rw [←pow_mul,←pow_add,←pow_add]; congr 1; ring
         _ ≤ (2^(2*h)*h.factorial)*h^h*2^(2*h) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ inv)
         _ = 2^(2*(h*2))*(h.factorial*h^h) := by
              rw [show 2*(h*2)=2*h+2*h by ring,pow_add]; ring
         _ ≤ _ := Nat.mul_le_mul_left _ hf

private theorem choose_upper {n a j : ℕ} (hna : n ≤ 2^a) (hj : j ≤ a) :
    n.choose (2^j) ≤ 2^((a+2-j)*2^j) := by
  let h := 2^j
  have fac := dyadic_factorial j
  change 2^(j*h) ≤ 2^(2*h)*h.factorial at fac
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (2:ℕ)^(j*h))).mp
  calc n.choose h*2^(j*h) ≤ n.choose h*(2^(2*h)*h.factorial) := Nat.mul_le_mul_left _ fac
    _ = 2^(2*h)*(h.factorial*n.choose h) := by ring
    _ ≤ 2^(2*h)*n^h := by
      rw [←Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
    _ ≤ 2^(2*h)*(2^a)^h := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hna _)
    _ = 2^((a+2-j)*h)*2^(j*h) := by
      rw [←pow_mul,←pow_add,←pow_add]
      congr 1
      calc 2*h+a*h = (a+2)*h := by ring
        _ = (a+2-j+j)*h := by rw [show a+2-j+j=a+2 by omega]
        _ = _ := by ring

/-- For each dyadic shell, the corresponding distinct primes divide
one binomial coefficient. This gives a uniform local count. -/
theorem binomial_shell {n K k : ℕ} (nl : 2^K ≤ n) (nu : n < 2^(K+1)) (hk : k+2 ≤ K) :
    (K-1)*(shell n k).card ≤ (K+2-k)*2^(k+1) := by
  let S := shell n k
  let H := 2^(k+1)
  let P := S.image fun d => n-d
  have KS : 2^(K-1)*2 = 2^K := by rw [←pow_succ,show K-1+1=K by omega]
  have Hsmall : H ≤ 2^(K-1) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have Hn : H ≤ n := by omega
  have cp : 0 < n.choose H := Nat.choose_pos Hn
  have facts {d : ℕ} (hd : d ∈ S) : d ≤ n ∧ (n-d).Prime ∧ d < H := by
    obtain ⟨ss,_,high⟩ := mem_filter.mp hd
    obtain ⟨bd,prime⟩ := mem_filter.mp ss
    exact ⟨(mem_Icc.mp bd).2,prime,high⟩
  have inj : Set.InjOn (fun d => n-d) (S : Set ℕ) := by
    intro d hd e he eq
    have := (facts hd).1
    have := (facts he).1
    dsimp only at eq; omega
  have sz : P.card = S.card := card_image_of_injOn inj
  have big {p : ℕ} (hp : p ∈ P) : 2^(K-1) ≤ p := by
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have := (facts hd).2.2
    omega
  have subset : P ⊆ (n.choose H).primeFactors := by
    intro p hp
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    obtain ⟨bd,prime,hi⟩ := facts hd
    refine Nat.mem_primeFactors.mpr ⟨prime,prime.dvd_choose (by omega) (by omega) (Nat.sub_le _ _),cp.ne'⟩
  have pr : (∏ p ∈ P,p) ≤ n.choose H := by
    apply Nat.le_of_dvd cp
    exact (Finset.prod_dvd_prod_of_subset P (n.choose H).primeFactors id subset).trans (Nat.prod_primeFactors_dvd _)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc 2^((K-1)*S.card) = ∏ _p ∈ P,2^(K-1) := by simp [sz,pow_mul]
    _ ≤ ∏ p ∈ P,p := prod_le_prod' fun p hp => big hp
    _ ≤ n.choose H := pr
    _ ≤ 2^((K+1+2-(k+1))*2^(k+1)) := choose_upper (Nat.le_of_lt nu) (by omega)
    _ = 2^((K+2-k)*2^(k+1)) := by rw [show K+1+2-(k+1)=K+2-k by omega]

private theorem weight_le {S : Finset ℕ} {h : ℕ} (hp : 0 < h) (hs : ∀ d ∈ S,h ≤ d) :
    weight S ≤ (S.card:ℚ)/h := by
  unfold weight
  calc (∑ d ∈ S,(1:ℚ)/d) ≤ ∑ _ ∈ S,(1:ℚ)/h := sum_le_sum fun d hd =>
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hs d hd)
    _ = _ := by simp [div_eq_mul_inv]

private theorem shell_weight {n K k : ℕ} (nl : 2^K ≤ n) (nu : n < 2^(K+1)) (hk : k+2 ≤ K) :
    weight (shell n k) ≤ (2:ℚ)*(K+2-k:ℕ)/(K-1:ℕ) := by
  have cap := binomial_shell nl nu hk
  have low : 0 < K-1 := by omega
  apply (weight_le (show 0 < 2^k by positivity) (fun _ hd => (mem_filter.mp hd).2.1)).trans
  rw [div_le_div_iff₀ (by positivity) (by exact_mod_cast low : (0:ℚ)<(K-1:ℕ))]
  have c : ((K-1:ℕ):ℚ)*(shell n k).card ≤ ((K+2-k:ℕ):ℚ)*(2:ℚ)^(k+1) := by exact_mod_cast cap
  rw [pow_succ] at c
  push_cast
  linarith only [c]

private def cutoff (n : ℕ) : ℕ := 2^(Nat.log 2 n-(Nat.log 2 n).sqrt)
private def short (n : ℕ) := (shifts n).filter fun d => d < cutoff n
private def far (n : ℕ) := (shifts n).filter fun d => cutoff n ≤ d

/-- The contribution from distances at least 2^(K−s) is at most
8 + 2s(s+2)/(K−1), uniformly throughout the block 2^K ≤ n < 2^(K+1). -/
theorem tail_estimate (n s : ℕ) (large : 16 ≤ Nat.log 2 n) (sk : s ≤ Nat.log 2 n) :
    weight ((shifts n).filter fun d => 2^(Nat.log 2 n-s) ≤ d) ≤
      8+(s:ℚ)*(2*(s+2)/(Nat.log 2 n-1:ℕ)) := by
  let K := Nat.log 2 n
  have npos : n≠0 := by rintro rfl; norm_num at large
  have nl : 2^K ≤ n := Nat.pow_log_le_self 2 npos
  have nu : n < 2^(K+1) := Nat.lt_pow_succ_log_self (by decide) _
  have high : 16 ≤ K := large
  change s ≤ K at sk
  let B := (shifts n).filter fun d => 2^(K-2) ≤ d
  let I := Ico (K-s) (K-2)
  have nbound : n ≤ 8*2^(K-2) := by
    have id : K+1=(K-2)+3 := by omega
    rw [id,pow_add] at nu
    omega
  have bsize : B.card ≤ n := by
    have sub : B ⊆ Icc 1 n := fun _ hd => (mem_filter.mp (mem_filter.mp hd).1).1
    simpa using card_le_card sub
  have wb : weight B ≤ 8 := by
    apply (weight_le (show 0 < 2^(K-2) by positivity) (fun _ hd => (mem_filter.mp hd).2)).trans
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast bsize.trans nbound
  have part : ((shifts n).filter fun d => 2^(K-s) ≤ d) ⊆ B ∪ I.biUnion (shell n) := by
    intro d hd
    obtain ⟨window,farther⟩ := mem_filter.mp hd
    by_cases inB : 2^(K-2) ≤ d
    · exact mem_union_left _ (mem_filter.mpr ⟨window,inB⟩)
    · have pos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp window).1).1
      have low : K-s ≤ Nat.log 2 d := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr farther
      have up : Nat.log 2 d < K-2 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega)
      exact mem_union_right _ (mem_biUnion.mpr ⟨Nat.log 2 d,mem_Ico.mpr ⟨low,up⟩,
        mem_filter.mpr ⟨window,Nat.pow_log_le_self 2 (by omega),Nat.lt_pow_succ_log_self (by decide) _⟩⟩)
  have shell_index {k d : ℕ} (hd : d ∈ shell n k) : Nat.log 2 d=k := by
    obtain ⟨_,lo,up⟩ := mem_filter.mp hd
    have pos := lt_of_lt_of_le (by positivity : 0 < 2^k) lo
    have a := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos.ne').mpr lo
    have b := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) pos.ne').mpr up
    omega
  have disj : (I : Set ℕ).PairwiseDisjoint (shell n) := by
    intro i _ j _ ne
    exact Finset.disjoint_left.mpr fun _ hi hj => ne ((shell_index hi).symm.trans (shell_index hj))
  have sep : Disjoint B (I.biUnion (shell n)) := by
    apply Finset.disjoint_left.mpr
    intro d hd hb
    obtain ⟨k,hk,hs⟩ := mem_biUnion.mp hb
    have low := (mem_filter.mp hd).2
    have up := (mem_filter.mp hs).2.2
    have small := (mem_Ico.mp hk).2
    have powers := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ K-2 by omega)
    omega
  have union : weight ((shifts n).filter fun d => 2^(K-s) ≤ d) ≤ weight B+∑ k ∈ I,weight (shell n k) := by
    unfold weight
    calc _ ≤ ∑ d ∈ B ∪ I.biUnion (shell n),(1:ℚ)/d :=
        sum_le_sum_of_subset_of_nonneg part (fun _ _ _ => by positivity)
      _ ≤ _ := by
        rw [sum_union sep,sum_biUnion disj]
  have cap (k : ℕ) (hk : k ∈ I) : weight (shell n k) ≤ (2:ℚ)*(s+2)/(K-1:ℕ) := by
    obtain ⟨lo,up⟩ := mem_Ico.mp hk
    apply (shell_weight nl nu (by omega : k+2 ≤ K)).trans
    apply div_le_div_of_nonneg_right _ (by positivity)
    have e : K+2-k ≤ s+2 := by omega
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast e) (by norm_num)
  have ci : I.card ≤ s := by dsimp [I]; rw [Nat.card_Ico]; omega
  have ws : (∑ k ∈ I,weight (shell n k)) ≤ (s:ℚ)*(2*(s+2)/(K-1:ℕ)) := by
    calc _ ≤ ∑ _ ∈ I,(2:ℚ)*(s+2)/(K-1:ℕ) := sum_le_sum cap
      _ = (I.card:ℚ)*(2*(s+2)/(K-1:ℕ)) := by simp
      _ ≤ (s:ℚ)*(2*(s+2)/(K-1:ℕ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast ci) (by positivity)
  exact union.trans (add_le_add wb ws)

/-- Contributions from distances at least 2^(K−⌊√K⌋) are bounded by
an absolute constant, where K = ⌊log₂ n⌋. -/
theorem tail_le_sixteen (n : ℕ) (large : 16 ≤ Nat.log 2 n) : weight (far n) ≤ 16 := by
  let K := Nat.log 2 n
  let s := K.sqrt
  have high : 16 ≤ K := large
  have sk : s ≤ K := Nat.sqrt_le_self _
  have sq : s*s ≤ K := Nat.sqrt_le K
  have cap := tail_estimate n s large sk
  change weight (far n) ≤ 8+(s:ℚ)*(2*(s+2)/(K-1:ℕ)) at cap
  have ws : (s:ℚ)*(2*(s+2)/(K-1:ℕ)) ≤ 8 := by
    rw [←mul_div_assoc,div_le_iff₀ (by exact_mod_cast (by omega : 0 < K-1) : (0:ℚ)<(K-1:ℕ))]
    have h0 : (s:ℚ)*s ≤ K := by exact_mod_cast sq
    have h1 : (s:ℚ) ≤ K := by exact_mod_cast sk
    have h2 : (16:ℚ) ≤ K := by exact_mod_cast high
    rw [Nat.cast_sub (by omega : 1 ≤ K),Nat.cast_one]
    nlinarith only [h0,h1,h2]
  linarith only [cap,ws]

private theorem split_weight (n : ℕ) : weight (shifts n)=weight (short n)+weight (far n) := by
  unfold weight short far
  rw [←sum_filter_add_sum_filter_not (s:=shifts n) (p:=fun d => d < cutoff n) (f:=fun d => (1:ℚ)/d)]
  simp only [not_lt]

/-- The reciprocal sum decreases whenever no new prime enters. -/
theorem between_primes (n : ℕ) (hn : ¬n.Prime) : weight (shifts (n+1)) ≤ weight (shifts n) := by
  let S := shifts (n+1)
  have valid {d : ℕ} (hd : d ∈ S) : 2 ≤ d ∧ d-1 ∈ shifts n := by
    obtain ⟨h,prime⟩ := mem_filter.mp hd
    obtain ⟨low,hi⟩ := mem_Icc.mp h
    have two : 2 ≤ d := by
      by_contra! bad
      have he : d=1 := by omega
      rw [he] at prime
      exact hn (by simpa using prime)
    refine ⟨two,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩⟩
    simpa only [show n-(d-1)=n+1-d by omega] using prime
  let T := S.image fun d => d-1
  have sub : T ⊆ shifts n := by
    intro t ht
    obtain ⟨d,hd,rfl⟩ := mem_image.mp ht
    exact (valid hd).2
  have inj : Set.InjOn (fun d => d-1) (S:Set ℕ) := by
    intro a ha b hb eq
    have := (valid ha).1
    have := (valid hb).1
    dsimp only at eq
    omega
  calc weight S ≤ ∑ d ∈ S,(1:ℚ)/(d-1:ℕ) := sum_le_sum fun d hd =>
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast (show 0 < d-1 by have := (valid hd).1; omega))
        (by exact_mod_cast Nat.sub_le d 1)
    _ = weight T := by unfold weight T; rw [sum_image (fun _ ha _ hb => inj ha hb)]
    _ ≤ weight (shifts n) := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

private def scale (n : ℕ) := Nat.log 2 (Nat.log 2 n)

/-- Uniform control of the far part and of every gap between primes. -/
def H1 : Prop := (∀ n : ℕ, 16 ≤ Nat.log 2 n → weight (far n) ≤ 16) ∧
  ∀ n : ℕ, ¬n.Prime → weight (shifts (n+1)) ≤ weight (shifts n)

theorem H1_holds : H1 := ⟨tail_le_sixteen,between_primes⟩

/-- Test only at successors of primes, and only in the shorter window. -/
def H2 : Prop := ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ p : ℕ, p.Prime → N ≤ p+1 →
  (m:ℚ)*weight (short (p+1)) ≤ (scale (p+1):ℚ)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_iii_R1.H2 := by
  rintro ⟨tails,gaps⟩ shortBound m hm
  obtain ⟨N,hN⟩ := shortBound (2*m) (by omega)
  let B := max N (2^(2^(32*m+16)))
  have high {n : ℕ} (hn : B ≤ n) : 16 ≤ Nat.log 2 n ∧ 32*m ≤ scale n := by
    have pos : 0 < n := lt_of_lt_of_le (by positivity : 0 < 2^(2^(32*m+16))) ((le_max_right _ _).trans hn)
    have pow := (Nat.le_log_iff_pow_le (by decide : 1 < 2) pos.ne').mpr ((le_max_right _ _).trans hn)
    have exp : 16 ≤ 2^(32*m+16) := by
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ 32*m+16 by omega)
      norm_num at h; exact h
    have nz : Nat.log 2 n ≠ 0 := by omega
    exact ⟨exp.trans pow,(show 32*m ≤ 32*m+16 by omega).trans ((Nat.le_log_iff_pow_le (by decide) nz).mpr pow)⟩
  have test {p : ℕ} (hp : p.Prime) (cut : B ≤ p+1) :
      (m:ℚ)*weight (shifts (p+1)) ≤ (scale (p+1):ℚ) := by
    obtain ⟨logLarge,scaleLarge⟩ := high cut
    have s := hN p hp ((le_max_left _ _).trans cut)
    have t := tails (p+1) logLarge
    have tm := mul_le_mul_of_nonneg_left t (by positivity : (0:ℚ) ≤ m)
    have r : (32:ℚ)*m ≤ scale (p+1) := by exact_mod_cast scaleLarge
    push_cast at s
    rw [split_weight]
    linarith only [s,tm,r]
  obtain ⟨p,bp,prime⟩ := Nat.exists_infinite_primes B
  refine ⟨p+1,?_⟩
  intro n hpn
  change (m:ℚ)*weight (shifts n) ≤ (scale n:ℚ)
  induction n,hpn using Nat.le_induction with
  | base => exact test prime (by omega)
  | succ n lower ih =>
    by_cases hp : n.Prime
    · exact test hp (by omega)
    · have step := mul_le_mul_of_nonneg_left (gaps n hp) (by positivity : (0:ℚ) ≤ m)
      exact step.trans (ih.trans (by exact_mod_cast Nat.log_mono_right (b:=2) (Nat.log_mono_right (b:=2) (Nat.le_succ n))))

theorem equivalent : H2 ↔ OMA.R_Erdos950_erdos_950_parts_iii_R1.H2 := by
  refine ⟨main H1_holds,?_⟩
  intro full m hm
  obtain ⟨N,hN⟩ := full m hm
  refine ⟨N,fun p _ hp => ?_⟩
  have h : weight (short (p+1)) ≤ weight (shifts (p+1)) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0:ℚ) ≤ m)).trans (hN _ hp)

end OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R2
