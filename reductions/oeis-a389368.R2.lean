import OMAStatements.S_oeis_a389368
import Mathlib

/-!
# Iteration of A389368

After one step every value is coprime to six. The next step from such an x
satisfies 2^e y = 5x − 3. Suppose a t-cycle has least point at least 1800.
Each factor 2^e y/x then belongs to [8997/1800, 5). Multiplying around the
cycle gives (8997/1800)^t ≤ 2^E < 5^t. Comparing with the largest power of
two below 5^t rules this out for 1 ≤ t ≤ 86. For smaller least points,
bounded iteration certifies the first 86 steps or stops upon descent.
Every step in the finite check verifies its exact power-of-two identity.

An injective sequence of natural numbers tends to infinity. Any orbit
which does not escape must therefore repeat and contain a cycle. The
two remaining possibilities are escape to infinity and a first return
to the least point of a nontrivial cycle after more than 86 steps.
-/
namespace OMA.R_oeis_a389368_R2

open OMA.S_oeis_a389368

private def regular (n : ℕ) : Prop := 0<n ∧ ¬ 2∣n ∧ ¬ 3∣n

private lemma split_a (n : ℕ) : a n=ordCompl[3] (ordCompl[2] (5*A007310 n+1)) := by
  let m := 5*A007310 n+1
  change m / (2 ^ (m.factorization 2) * 3 ^ (m.factorization 3)) =
    (ordCompl[2] m) / (3^((ordCompl[2] m).factorization 3))
  rw [Nat.factorization_ordCompl,Finsupp.erase_ne (by decide : 3≠2)]
  exact (Nat.div_div_eq_div_mul _ _ _).symm

private lemma regular_next (n : ℕ) : regular (a n) := by
  let m := 5*A007310 n+1
  have hm : m≠0 := by dsimp [m]; omega
  have h2 := Nat.ordCompl_pos 2 hm
  have h3 := Nat.ordCompl_pos 3 h2.ne'
  rw [split_a]
  change regular (ordCompl[3] (ordCompl[2] m))
  exact ⟨h3,fun h => (Nat.not_dvd_ordCompl Nat.prime_two hm)
    (h.trans (Nat.ordCompl_dvd _ 3)),Nat.not_dvd_ordCompl Nat.prime_three h2.ne'⟩

private lemma odd_step (x : ℕ) (h : regular x) : a x=ordCompl[2] (5*x-3) := by
  obtain ⟨hp,h2,h3⟩ := h
  have hx : x%2=1 := by omega
  have hnum : 5*A007310 x+1 = 3*(5*x-3) := by simp [A007310,hx]; omega
  have nd3 : ¬ 3∣(5*x-3) := by omega
  rw [split_a,hnum,Nat.ordCompl_mul]
  have k : ordCompl[2] 3=3 := (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr (by decide))
  rw [k,Nat.ordCompl_mul]
  have m : ordCompl[3] 3=1 := by simpa using (Nat.ordCompl_self_pow (k:=1) Nat.prime_three)
  rw [m,one_mul]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).2
    (Or.inr (fun h => nd3 (h.trans (Nat.ordCompl_dvd _ 2))))

private lemma edge (x : ℕ) (hr : regular x) :
    2^((5*x-3).factorization 2)*a x+3=5*x := by
  rw [odd_step x hr,Nat.ordProj_mul_ordCompl_eq_self]
  have := hr.1; omega

private lemma edge_of_certificate (x y e : ℕ) (h : regular x) (hn : ¬2∣y)
    (he : 2^e*y+3=5*x) : a x=y := by
  rw [odd_step x h,show 5*x-3=2^e*y by omega,Nat.ordCompl_self_pow_mul _ _ Nat.prime_two]
  exact (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).2 (Or.inr hn)

private def avoid (m : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, x =>
    let z := 5*x-3
    let e := (z ^^^ (z-1)).log2
    let y := z >>> e
    decide (2^e*y+3=5*x ∧ y%2=1 ∧ y≠m) && (decide (y < m) || avoid m k y)

private lemma avoid_sound (m k x t : ℕ) (h : regular x) (ht : 0<t) (bound : t≤k)
    (hc : avoid m k x=true) (hmin : ∀ i≤t, m≤a^[i] x) : a^[t] x≠m := by
  induction k generalizing x t with
  | zero => omega
  | succ k ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
    simp only [avoid,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at hc
    let z := 5*x-3
    let e := (z ^^^ (z-1)).log2
    let y := z >>> e
    change (2^e*y+3=5*x ∧ y%2=1 ∧ y≠m) ∧ (y < m ∨ avoid m k y=true) at hc
    have step : a x=y := edge_of_certificate x y e h (by have := hc.1.2.1; omega) hc.1.1
    have le : m≤y := by simpa [step] using hmin 1 (by omega)
    rw [Function.iterate_succ_apply,step]
    by_cases hj : j=0
    · simpa [hj] using hc.1.2.2
    · apply ih y j (step ▸ regular_next x) (by omega) (by omega) (hc.2.resolve_left (by omega))
      intro i hi
      simpa [Function.iterate_succ_apply,step] using hmin (i+1) (by omega)

private lemma brackets (k x : ℕ) (rx : regular x)
    (above : ∀ i≤k, 1800≤a^[i] x) :
    ∃ E : ℕ, 2^E*a^[k] x≤5^k*x ∧ (0<k → 2^E*a^[k] x<5^k*x) ∧
      8997^k*x≤1800^k*2^E*a^[k] x := by
  induction k generalizing x with
  | zero => exact ⟨0,by simp,by simp,by simp⟩
  | succ k ih =>
    let y := a x
    let e := (5*x-3).factorization 2
    have eq : 2^e*y+3=5*x := edge x rx
    have xbig : 1800≤x := by simpa using above 0 (by omega)
    have below : 2^e*y<5*x := by omega
    have scaled : 8997*x≤1800*(2^e*y) := by omega
    have later (i : ℕ) (hi : i≤k) : 1800≤a^[i] y := by
      simpa [y,Function.iterate_succ_apply] using above (i+1) (by omega)
    obtain ⟨F,hupper,_,hlower⟩ := ih y (regular_next x) later
    have up : 2^(e+F)*a^[k] y<5^(k+1)*x := calc
      _ = 2^e*(2^F*a^[k] y) := by rw [pow_add]; ring
      _ ≤ 2^e*(5^k*y) := Nat.mul_le_mul_left _ hupper
      _ = 5^k*(2^e*y) := by ring
      _ < 5^k*(5*x) := (Nat.mul_lt_mul_left (by positivity)).mpr below
      _ = _ := by ring
    rw [Function.iterate_succ_apply]
    refine ⟨e+F,up.le,fun _ => up,?_⟩
    change 8997^(k+1)*x ≤ 1800^(k+1)*2^(e+F)*a^[k] y
    calc
      _ = 8997^k*(8997*x) := by ring
      _ ≤ 8997^k*(1800*(2^e*y)) := Nat.mul_le_mul_left _ scaled
      _ = (1800*2^e)*(8997^k*y) := by ring
      _ ≤ (1800*2^e)*(1800^k*2^F*a^[k] y) := Nat.mul_le_mul_left _ hlower
      _ = _ := by rw [pow_add]; ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private lemma finite_brackets : (List.range 86).all (fun i =>
    decide (1800^(i+1) * 2^((5^(i+1)-1).log2) < 8997^(i+1))) = true := by decide

private lemma big_cycle (x t : ℕ) (rx : regular x) (ht : 0<t) (small : t≤86)
    (above : ∀ i≤t, 1800≤a^[i] x) (ret : a^[t] x=x) : False := by
  obtain ⟨E,_,upper,lower⟩ := brackets t x rx above
  rw [ret] at upper lower
  have powLt : 2^E<5^t := (Nat.mul_lt_mul_right rx.1).mp (upper ht)
  have powLe := Nat.le_of_mul_le_mul_right lower rx.1
  have nonzero : 5^t-1≠0 := by
    have pos : 0<2^E := Nat.pow_pos (by decide)
    omega
  have logBound : E≤(5^t-1).log2 := (Nat.le_log2 nonzero).2 (by omega)
  have up := Nat.mul_le_mul_left (1800^t) (Nat.pow_le_pow_right (by decide : 0<2) logBound)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t≠0)
  have cert := (List.all_eq_true.mp finite_brackets) i (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at cert
  exact (not_lt_of_ge (le_trans powLe up)) cert
private def tested (x : ℕ) := !(decide (1<x) && x%2==1 && x%3!=0) || avoid x 86 x
private def batch (i : ℕ) := (List.range 30).all fun j => tested (30*i+j)

set_option maxRecDepth 8192 in
private lemma group0 : batch 0 = true := by decide
set_option maxRecDepth 8192 in
private lemma group1 : batch 1 = true := by decide
set_option maxRecDepth 8192 in
private lemma group2 : batch 2 = true := by decide
set_option maxRecDepth 8192 in
private lemma group3 : batch 3 = true := by decide
set_option maxRecDepth 8192 in
private lemma group4 : batch 4 = true := by decide
set_option maxRecDepth 8192 in
private lemma group5 : batch 5 = true := by decide
set_option maxRecDepth 8192 in
private lemma group6 : batch 6 = true := by decide
set_option maxRecDepth 8192 in
private lemma group7 : batch 7 = true := by decide
set_option maxRecDepth 8192 in
private lemma group8 : batch 8 = true := by decide
set_option maxRecDepth 8192 in
private lemma group9 : batch 9 = true := by decide
set_option maxRecDepth 8192 in
private lemma group10 : batch 10 = true := by decide
set_option maxRecDepth 8192 in
private lemma group11 : batch 11 = true := by decide
set_option maxRecDepth 8192 in
private lemma group12 : batch 12 = true := by decide
set_option maxRecDepth 8192 in
private lemma group13 : batch 13 = true := by decide
set_option maxRecDepth 8192 in
private lemma group14 : batch 14 = true := by decide
set_option maxRecDepth 8192 in
private lemma group15 : batch 15 = true := by decide
set_option maxRecDepth 8192 in
private lemma group16 : batch 16 = true := by decide
set_option maxRecDepth 8192 in
private lemma group17 : batch 17 = true := by decide
set_option maxRecDepth 8192 in
private lemma group18 : batch 18 = true := by decide
set_option maxRecDepth 8192 in
private lemma group19 : batch 19 = true := by decide
set_option maxRecDepth 8192 in
private lemma group20 : batch 20 = true := by decide
set_option maxRecDepth 8192 in
private lemma group21 : batch 21 = true := by decide
set_option maxRecDepth 8192 in
private lemma group22 : batch 22 = true := by decide
set_option maxRecDepth 8192 in
private lemma group23 : batch 23 = true := by decide
set_option maxRecDepth 8192 in
private lemma group24 : batch 24 = true := by decide
set_option maxRecDepth 8192 in
private lemma group25 : batch 25 = true := by decide
set_option maxRecDepth 8192 in
private lemma group26 : batch 26 = true := by decide
set_option maxRecDepth 8192 in
private lemma group27 : batch 27 = true := by decide
set_option maxRecDepth 8192 in
private lemma group28 : batch 28 = true := by decide
set_option maxRecDepth 8192 in
private lemma group29 : batch 29 = true := by decide
set_option maxRecDepth 8192 in
private lemma group30 : batch 30 = true := by decide
set_option maxRecDepth 8192 in
private lemma group31 : batch 31 = true := by decide
set_option maxRecDepth 8192 in
private lemma group32 : batch 32 = true := by decide
set_option maxRecDepth 8192 in
private lemma group33 : batch 33 = true := by decide
set_option maxRecDepth 8192 in
private lemma group34 : batch 34 = true := by decide
set_option maxRecDepth 8192 in
private lemma group35 : batch 35 = true := by decide
set_option maxRecDepth 8192 in
private lemma group36 : batch 36 = true := by decide
set_option maxRecDepth 8192 in
private lemma group37 : batch 37 = true := by decide
set_option maxRecDepth 8192 in
private lemma group38 : batch 38 = true := by decide
set_option maxRecDepth 8192 in
private lemma group39 : batch 39 = true := by decide
set_option maxRecDepth 8192 in
private lemma group40 : batch 40 = true := by decide
set_option maxRecDepth 8192 in
private lemma group41 : batch 41 = true := by decide
set_option maxRecDepth 8192 in
private lemma group42 : batch 42 = true := by decide
set_option maxRecDepth 8192 in
private lemma group43 : batch 43 = true := by decide
set_option maxRecDepth 8192 in
private lemma group44 : batch 44 = true := by decide
set_option maxRecDepth 8192 in
private lemma group45 : batch 45 = true := by decide
set_option maxRecDepth 8192 in
private lemma group46 : batch 46 = true := by decide
set_option maxRecDepth 8192 in
private lemma group47 : batch 47 = true := by decide
set_option maxRecDepth 8192 in
private lemma group48 : batch 48 = true := by decide
set_option maxRecDepth 8192 in
private lemma group49 : batch 49 = true := by decide
set_option maxRecDepth 8192 in
private lemma group50 : batch 50 = true := by decide
set_option maxRecDepth 8192 in
private lemma group51 : batch 51 = true := by decide
set_option maxRecDepth 8192 in
private lemma group52 : batch 52 = true := by decide
set_option maxRecDepth 8192 in
private lemma group53 : batch 53 = true := by decide
set_option maxRecDepth 8192 in
private lemma group54 : batch 54 = true := by decide
set_option maxRecDepth 8192 in
private lemma group55 : batch 55 = true := by decide
set_option maxRecDepth 8192 in
private lemma group56 : batch 56 = true := by decide
set_option maxRecDepth 8192 in
private lemma group57 : batch 57 = true := by decide
set_option maxRecDepth 8192 in
private lemma group58 : batch 58 = true := by decide
set_option maxRecDepth 8192 in
private lemma group59 : batch 59 = true := by decide

set_option maxRecDepth 8192 in
private lemma batches (i : ℕ) (hi : i<60) : batch i=true := by
  interval_cases i
  · exact group0
  · exact group1
  · exact group2
  · exact group3
  · exact group4
  · exact group5
  · exact group6
  · exact group7
  · exact group8
  · exact group9
  · exact group10
  · exact group11
  · exact group12
  · exact group13
  · exact group14
  · exact group15
  · exact group16
  · exact group17
  · exact group18
  · exact group19
  · exact group20
  · exact group21
  · exact group22
  · exact group23
  · exact group24
  · exact group25
  · exact group26
  · exact group27
  · exact group28
  · exact group29
  · exact group30
  · exact group31
  · exact group32
  · exact group33
  · exact group34
  · exact group35
  · exact group36
  · exact group37
  · exact group38
  · exact group39
  · exact group40
  · exact group41
  · exact group42
  · exact group43
  · exact group44
  · exact group45
  · exact group46
  · exact group47
  · exact group48
  · exact group49
  · exact group50
  · exact group51
  · exact group52
  · exact group53
  · exact group54
  · exact group55
  · exact group56
  · exact group57
  · exact group58
  · exact group59

private lemma small_cycle (m t : ℕ) (rm : regular m) (hm : 1 < m) (hb : m < 1800)
    (ht : 0<t) (hs : t≤86) (hle : ∀ i≤t, m≤a^[i] m) : a^[t] m≠m := by
  have b := (List.all_eq_true.mp (batches (m/30) (by omega))) (m%30) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have hm2 : m%2=1 := by have h := rm.2.1; omega
  have hm3 : m%3≠0 := by have h := rm.2.2; omega
  simp only [show 30*(m/30)+m%30=m by omega,tested,hm,decide_true,hm2,beq_self_eq_true,
    bne_iff_ne.mpr hm3,Bool.and_self,Bool.not_true,Bool.false_or] at b
  exact avoid_sound m 86 m t rm ht hs b hle
open Filter

private lemma add_orbit (x k j : ℕ) : a^[j] (a^[k] x)=a^[k+j] x := by
  rw [Nat.add_comm k j,Function.iterate_add_apply]

private lemma regular_iter (x j : ℕ) (rx : regular x) : regular (a^[j] x) := by
  cases j with
  | zero => exact rx
  | succ j => rw [Function.iterate_succ_apply']; exact regular_next _

private lemma repeated (x : ℕ) (h : ¬ Tendsto (fun j : ℕ => a^[j] x) atTop atTop) :
    ∃ k t : ℕ, 0 < t ∧ a^[k+t] x=a^[k] x := by
  have fail : ¬ Function.Injective (fun j : ℕ => a^[j] x) :=
    fun inj => h inj.nat_tendsto_atTop
  simp only [Function.Injective,not_forall] at fail
  obtain ⟨i,j,hh⟩ := fail
  push Not at hh
  rcases lt_or_gt_of_ne hh.2 with hlt|hlt
  · exact ⟨i,j-i,by omega,by simpa [show i+(j-i)=j by omega] using hh.1.symm⟩
  · exact ⟨j,i-j,by omega,by simpa [show j+(i-j)=i by omega] using hh.1⟩

/-- Exclude orbits escaping every finite interval, after the map has removed factors two and three. -/
def H1 : Prop := ∀ x : ℕ, 1 < x → ¬2∣x → ¬3∣x →
    ¬ Tendsto (fun j : ℕ => a^[j] x) atTop atTop

/-- Exclude a first return to the least point of a nontrivial cycle after at least 87 accelerated steps. -/
def H2 : Prop := ∀ m t : ℕ, 1 < m → ¬2∣m → ¬3∣m → 86 < t →
    (∀ i : ℕ, 0 < i → i < t → m < a^[i] m) → a^[t] m≠m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a389368.main := by
  intro noEscape noLong n hn
  classical
  let x := a n
  have rx : regular x := regular_next n
  by_contra! no
  have nox (j : ℕ) : a^[j] x≠1 := by simpa [x,Function.iterate_succ_apply] using no (j+1)
  have hx : 1 < x := by have p := rx.1; have h := nox 0; simp at h; omega
  obtain ⟨k,T,hT,hrep⟩ := repeated x (noEscape x hx rx.2.1 rx.2.2)
  let y := a^[k] x
  have periodic : a^[T] y=y := by simpa [y,add_orbit] using hrep
  let visit := fun v : ℕ => ∃ i : ℕ, a^[i] y=v
  have visited : ∃ v, visit v := ⟨y,0,rfl⟩
  let m := Nat.find visited
  obtain ⟨j,hj⟩ := Nat.find_spec visited
  change a^[j] y=m at hj
  have minall (i : ℕ) : m ≤ a^[i] m := by
    apply Nat.find_min' visited
    exact ⟨j+i,by rw [← add_orbit,hj]⟩
  have mret : a^[T] m=m := by
    rw [← hj,add_orbit,Nat.add_comm,← add_orbit,periodic]
  have m_in : a^[k+j] x=m := by simpa [y,add_orbit] using hj
  have rm : regular m := m_in ▸ regular_iter x (k+j) rx
  have hm : 1 < m := by have p := rm.1; have h := nox (k+j); omega
  let returnTime := fun u : ℕ => 0 < u ∧ a^[u] m=m
  have returns : ∃ u, returnTime u := ⟨T,hT,mret⟩
  let t := Nat.find returns
  have ht : returnTime t := Nat.find_spec returns
  have hstrict (i : ℕ) (hi : 0 < i) (hlt : i < t) : m < a^[i] m := by
    have lower := minall i
    by_contra! le
    have small := Nat.find_min' returns (show returnTime i from ⟨hi,by omega⟩)
    change t ≤ i at small
    omega
  by_cases large : 86 < t
  · exact noLong m t hm rm.2.1 rm.2.2 large hstrict ht.2
  by_cases small : m < 1800
  · exact small_cycle m t rm hm small ht.1 (by omega) (fun i _ => minall i) ht.2
  · exact big_cycle m t rm ht.1 (by omega) (fun i _ => le_trans (by omega) (minall i)) ht.2

end OMA.R_oeis_a389368_R2
