import OMAReductions.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R2

/-! A finite ratio search for small odd binary valuations of unitary perfect numbers. -/

open Finset
open scoped BigOperators
namespace SurgeOddValuation

private def cost (x : ℕ) := padicValNat 2 (x + 1)
private def baseProd (S : Finset ℕ) := ∏ x ∈ S, x
private def succProd (S : Finset ℕ) := ∏ x ∈ S, (x + 1)

private theorem cost_pos {x : ℕ} (h : x % 2 = 1) : 1 ≤ cost x := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact one_le_padicValNat_of_dvd (by omega) (by omega)

private theorem base_pos {S : Finset ℕ} (h : ∀ x ∈ S, 0 < x) : 0 < baseProd S :=
  Finset.prod_pos h

private theorem product_lt {S : Finset ℕ} (ne : S.Nonempty) (_h : ∀ x ∈ S, 0 < x) :
    baseProd S < succProd S := by
  classical
  obtain ⟨x,hx⟩ := ne
  have split₁ := Finset.mul_prod_erase S (fun x : ℕ => x) hx
  have split₂ := Finset.mul_prod_erase S (fun x : ℕ => x+1) hx
  change x * baseProd (S.erase x) = baseProd S at split₁
  change (x+1) * succProd (S.erase x) = succProd S at split₂
  rw [←split₁, ←split₂]
  have t : baseProd (S.erase x) ≤ succProd (S.erase x) := by
    unfold baseProd succProd
    gcongr with j hj
    omega
  exact (Nat.mul_le_mul_left x t).trans_lt (Nat.mul_lt_mul_of_pos_right (by omega)
    (Finset.prod_pos fun _ _ => Nat.succ_pos _))

-- A subtraction-free form of Bernoulli's inequality for the reciprocal product.
private theorem bern (S : Finset ℕ) (l : ℕ) (hl : ∀ x ∈ S, l ≤ x) :
    l * succProd S ≤ l * baseProd S + S.card * succProd S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [succProd, baseProd]
  | @insert x S hx ih =>
    have hx' : l ≤ x := hl x (mem_insert_self _ _)
    have h := ih (fun y hy => hl y (mem_insert_of_mem hy))
    simp only [succProd, baseProd, prod_insert hx, card_insert_of_notMem hx] at *
    exact calc
      _ = x * (l * ∏ x ∈ S, (x + 1)) + l * (∏ x ∈ S, (x + 1)) := by ring
      _ ≤ x * (l * (∏ x ∈ S, x) + S.card * (∏ x ∈ S, (x + 1))) +
          x * (∏ x ∈ S, (x + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left x h) (Nat.mul_le_mul_right _ hx')
      _ = l * (x * ∏ x ∈ S, x) + (S.card+1) * (x * ∏ x ∈ S, (x+1)) := by ring
      _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))) _

private theorem ratio_hi {S : Finset ℕ} {u v b x : ℕ}
    (uv : v < u) (hs : 0 < baseProd S) (hx : ∀ y ∈ S, x ≤ y) (hc : S.card ≤ b)
    (r : v * succProd S = u * baseProd S) : x ≤ b*u/(u-v) := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < u-v)).mpr
  have h := (bern S x hx).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
  have t : (x*u) * baseProd S ≤ (x*v+b*u)*baseProd S := calc
    _ = x * (u * baseProd S) := by ring
    _ = x * (v * succProd S) := by rw [r]
    _ = v * (x * succProd S) := by ring
    _ ≤ v * (x * baseProd S + b * succProd S) := Nat.mul_le_mul_left _ h
    _ = _ := by rw [mul_add, ← mul_assoc v b, mul_comm v b, mul_assoc b v, r]; ring
  have hxu : x*u ≤ x*v + b*u := le_of_mul_le_mul_right t (by omega)
  calc
    x*(u-v) = x*u-x*v := Nat.mul_sub_left_distrib ..
    _ ≤ b*u := by omega

private theorem ratio_lo {S : Finset ℕ} {u v x : ℕ} (hx : x ∈ S)
    (hs : ∀ x ∈ S, 0 < x) (uv : v < u)
    (r : v * succProd S = u * baseProd S) : (u-1)/(u-v) ≤ x := by
  classical
  have p := Finset.mul_prod_erase S (fun x : ℕ => x) hx
  have q := Finset.mul_prod_erase S (fun x : ℕ => x + 1) hx
  change x * baseProd (S.erase x) = baseProd S at p
  change (x+1) * succProd (S.erase x) = succProd S at q
  have t : baseProd (S.erase x) ≤ succProd (S.erase x) := by
    unfold baseProd succProd
    gcongr with j hj
    omega
  have h : (v*(x+1)) * baseProd (S.erase x) ≤ (u*x) * baseProd (S.erase x) := calc
    _ ≤ (v*(x+1)) * succProd (S.erase x) := Nat.mul_le_mul_left _ t
    _ = _ := by rw [mul_assoc, q, r, mul_assoc, p]
  have hp := base_pos (S := S.erase x) (fun y hy => hs y (mem_of_mem_erase hy))
  have h' : v*(x+1) ≤ u*x := le_of_mul_le_mul_right h (by omega)
  have ht : x*(u-v) = x*u-x*v := Nat.mul_sub_left_distrib ..
  have hv : v ≤ x*(u-v) := by rw [mul_add, mul_one, mul_comm v x, mul_comm u x] at h'; omega
  apply Nat.lt_succ_iff.mp
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < u-v)).mpr
  rw [Nat.succ_eq_add_one, Nat.add_mul, Nat.one_mul]
  omega

private theorem den_coprime {S : Finset ℕ} {u v used : ℕ} (hu : 0 < u)
    (hc : ∀ x ∈ S, Nat.Coprime x used) (r : v * succProd S = u * baseProd S) :
    Nat.Coprime (v / Nat.gcd u v) used := by
  let g := Nat.gcd u v
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have h₁ : v / g * g = v := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have h₂ : u / g * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have e : v / g * succProd S = u / g * baseProd S := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc, mul_comm g (v/g), h₁, ←mul_assoc, mul_comm g (u/g), h₂, r]
  have t : v/g ∣ baseProd S :=
    (Nat.coprime_div_gcd_div_gcd hg).symm.dvd_of_dvd_mul_left ⟨_, e.symm⟩
  exact Nat.Coprime.coprime_dvd_left t ((Nat.coprime_prod_left_iff).mpr hc)

private def admiss (x used : ℕ) : Bool :=
  x % 2 == 1 && x.minFac ^ Nat.log x.minFac x == x && decide (Nat.Coprime x used)

private def reject (cap : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, b, _, _, u, v => b == 0 && u != v
  | f+1, b, lo, used, u, v =>
    if b == 0 then u != v else if u ≤ v then true else
    if !decide (Nat.Coprime (v / Nat.gcd u v) used) then true else
    let hi := b*u/(u-v)
    let l := max lo ((u-1)/(u-v))
    if cap < hi then false else
    (List.range' l (hi+1-l)).all fun x =>
      if admiss x used && decide (cost x ≤ b) then
        reject cap f (b-cost x) (x+1) (used*x) (u*x) (v*(x+1))
      else true


private theorem pow_repr {x : ℕ} (h : IsPrimePow x) : x.minFac ^ Nat.log x.minFac x = x := by
  obtain ⟨p, k, hp, hk, rfl⟩ := h
  have hp' : Nat.Prime p := Nat.prime_iff.mpr hp
  rw [hp'.pow_minFac hk.ne', Nat.log_pow hp'.one_lt]

private theorem cost_zero_empty {S : Finset ℕ} (h : ∀ x ∈ S, x % 2 = 1)
    (b : (∑ x ∈ S, cost x) = 0) : S = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have := cost_pos (h x hx)
  have t := Finset.single_le_sum (f := cost) (fun _ _ => Nat.zero_le _) hx
  omega

private theorem reject_sound (cap f : ℕ) {b lo used u v : ℕ} {S : Finset ℕ}
    (hr : reject cap f b lo used u v = true) (hv : 0 < v)
    (hlo : ∀ x ∈ S, 3 ≤ x ∧ lo ≤ x)
    (hodd : ∀ x ∈ S, x % 2 = 1)
    (hpp : ∀ x ∈ S, IsPrimePow x)
    (hc : ∀ x ∈ S, Nat.Coprime x used)
    (hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y)
    (hs : (∑ x ∈ S, cost x) = b)
    (he : v * succProd S = u * baseProd S) : False := by
  classical
  induction f generalizing b lo used u v S with
  | zero =>
    simp [reject] at hr
    obtain ⟨hb0, hne⟩ := hr
    rw [hb0] at hs
    have hz := cost_zero_empty hodd hs
    simp [hz, succProd, baseProd] at he
    exact hne he.symm
  | succ f ih =>
    by_cases h0 : b = 0
    · rw [h0] at hs hr
      have hz := cost_zero_empty hodd hs
      simp [hz, succProd, baseProd] at he
      simpa [reject, he] using hr
    have hne : S.Nonempty := by
      by_contra hn
      rw [Finset.not_nonempty_iff_eq_empty.mp hn] at hs
      simp at hs
      exact h0 hs.symm
    have hp : ∀ x ∈ S, 0 < x := fun x hx => by have := (hlo x hx).1; omega
    have huv : v < u := by
      have h := (Nat.mul_lt_mul_of_pos_left (product_lt hne hp) hv)
      rw [he] at h
      exact lt_of_mul_lt_mul_right h (Nat.zero_le _)
    have hg := den_coprime (by omega : 0 < u) hc he
    let x := S.min' hne
    have hx : x ∈ S := Finset.min'_mem S hne
    have hlx : ∀ y ∈ S, x ≤ y := fun y hy => Finset.min'_le S y hy
    have hb : S.card ≤ b := by
      have h := Finset.sum_le_sum (s := S) (f := fun _ => (1 : ℕ)) (g := cost)
        (fun y hy => cost_pos (hodd y hy))
      simpa [hs] using h
    have hhi := ratio_hi huv (base_pos hp) hlx hb he
    have hlow := ratio_lo hx hp huv he
    let hi := b*u/(u-v)
    let l := max lo ((u-1)/(u-v))
    have hxl : l ≤ x := max_le (hlo x hx).2 hlow
    have ht : x ∈ List.range' l (hi+1-l) := List.mem_range'_1.mpr ⟨hxl, by omega⟩
    have hcap : ¬ cap < hi := by
      intro h
      simpa [reject, h0, not_le_of_gt huv, hg, hi, h] using hr
    have hall : (List.range' l (hi+1-l)).all (fun t =>
        if admiss t used && decide (cost t ≤ b) then
          reject cap f (b-cost t) (t+1) (used*t) (u*t) (v*(t+1)) else true) = true := by
      simpa [reject, h0, not_le_of_gt huv, hg, hi, l, hcap] using hr
    have hbₓ : cost x ≤ b := by
      rw [← hs]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx
    have hcₓ := List.all_eq_true.mp hall x ht
    have hk : reject cap f (b-cost x) (x+1) (used*x) (u*x) (v*(x+1)) = true := by
      simpa [admiss, hodd x hx, pow_repr (hpp x hx), hc x hx, hbₓ] using hcₓ
    have hm : ∀ y ∈ S.erase x, y ∈ S := fun _ hy => mem_of_mem_erase hy
    refine ih hk (by positivity) ?_ (fun y hy => hodd y (hm y hy))
      (fun y hy => hpp y (hm y hy)) ?_ (fun y hy z hz hn => hd y (hm y hy) z (hm z hz) hn) ?_ ?_
    · intro y hy
      exact ⟨(hlo y (hm y hy)).1, Finset.min'_lt_of_mem_erase_min' S hne hy⟩
    · intro y hy
      exact Nat.coprime_mul_iff_right.mpr ⟨hc y (hm y hy), hd y (hm y hy) x hx (Finset.ne_of_mem_erase hy)⟩
    · have h := Finset.sum_erase_add S cost hx
      omega
    · have p := Finset.mul_prod_erase S (fun x : ℕ => x) hx
      have q := Finset.mul_prod_erase S (fun x : ℕ => x+1) hx
      change x * baseProd (S.erase x) = baseProd S at p
      change (x+1) * succProd (S.erase x) = succProd S at q
      rw [←p, ←q] at he
      simpa only [← mul_assoc] using he


open OMA.R_Erdos1052_erdos_1052_R8_H2_R1 in
private theorem applyCert {n a : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n = a) (ha1 : 1 ≤ a)
    (hr : reject 30000 (a+1) (a+1) 3 1 (2^(a+1)) (2^a+1) = true) : False := by
  classical
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := n.primeFactors.erase 2
  let F := fun p : ℕ => p ^ n.factorization p
  let S := P.image F
  have sub : P ⊆ n.primeFactors := Finset.erase_subset _ _
  have inj : Set.InjOn F (P : Set ℕ) := prime_pow_injOn sub
  have hp (p : ℕ) (h : p ∈ P) : p.Prime := Nat.prime_of_mem_primeFactors (sub h)
  have hpos (p : ℕ) (h : p ∈ P) : 1 ≤ n.factorization p :=
    ((hp p h).dvd_iff_one_le_factorization hn.2.ne').mp (Nat.dvd_of_mem_primeFactors (sub h))
  have odd (p : ℕ) (h : p ∈ P) : Odd (F p) := ((hp p h).odd_of_ne_two (ne_of_mem_erase h)).pow
  have fact : n.factorization 2 = a := (Nat.factorization_def n Nat.prime_two).trans ha
  have twoMem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by omega), hn.2.ne'⟩
  have ba : n = 2^a * baseProd S := by
    rw [Nat.prod_primeFactors_pow_factorization hn.2.ne', ←Finset.mul_prod_erase _ _ twoMem, fact]
    rw [baseProd, Finset.prod_image inj]
  have sc : (2^a+1) * succProd S = 2*n := by
    have hb := prod_eq_two_mul hn
    rw [←Finset.mul_prod_erase _ _ twoMem, fact] at hb
    rw [succProd, Finset.prod_image inj]
    simpa only [P, F, Nat.add_comm] using hb
  have sum : ∑ x ∈ S, cost x = a+1 := by
    rw [Finset.sum_image inj]
    rw [← ha]
    simpa only [P, F, cost, Nat.add_comm] using sum_padicValNat_two_eq hn (by omega)
  refine reject_sound 30000 (a+1) hr (by positivity) ?_ ?_ ?_ ?_ ?_ sum ?_
  · intro x hx
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    have pp1 := (hp p hp').two_le
    have pp3 : 3 ≤ p := by have := ne_of_mem_erase hp'; omega
    have le : p ≤ F p := by
      change p ≤ p ^ n.factorization p
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < p) (hpos p hp')
    exact ⟨pp3.trans le, pp3.trans le⟩
  · intro x hx
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    exact Nat.odd_iff.mp (odd p hp')
  · intro x hx
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    exact ⟨p, n.factorization p, (hp p hp').prime, hpos p hp', rfl⟩
  · simp
  · intro x hx y hy hne
    obtain ⟨p,hp',rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q,hq',rfl⟩ := Finset.mem_image.mp hy
    exact Nat.coprime_pow_primes _ _ (hp p hp') (hp q hq') (fun he => hne (congrArg F he))
  · rw [sc, ba, pow_succ]
    ring

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert7 : reject 30000 8 8 3 1 256 129 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert9 : reject 30000 10 10 3 1 1024 513 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert11 : reject 30000 12 12 3 1 4096 2049 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert13 : reject 30000 14 14 3 1 16384 8193 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert15 : reject 30000 16 16 3 1 65536 32769 = true := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 32768 in
private theorem cert17 : reject 30000 18 18 3 1 262144 131073 = true := by decide +kernel

end SurgeOddValuation

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R8_H2_R1_H2_R2.H1 := by
  intro n hn hlow hodd
  by_contra hhigh
  let a := padicValNat 2 n
  have ha : padicValNat 2 n = a := rfl
  change 7 ≤ a at hlow
  change Odd a at hodd
  change ¬19 ≤ a at hhigh
  have cases : a = 7 ∨ a = 9 ∨ a = 11 ∨ a = 13 ∨ a = 15 ∨ a = 17 := by
    obtain ⟨k,hk⟩ := hodd
    omega
  rcases cases with h | h | h | h | h | h
  · exact SurgeOddValuation.applyCert hn (ha.trans h) (by decide) SurgeOddValuation.cert7
  · exact SurgeOddValuation.applyCert hn (ha.trans h) (by decide) SurgeOddValuation.cert9
  · exact SurgeOddValuation.applyCert hn (ha.trans h) (by decide) SurgeOddValuation.cert11
  · exact SurgeOddValuation.applyCert hn (ha.trans h) (by decide) SurgeOddValuation.cert13
  · exact SurgeOddValuation.applyCert hn (ha.trans h) (by decide) SurgeOddValuation.cert15
  · exact SurgeOddValuation.applyCert hn (ha.trans h) (by decide) SurgeOddValuation.cert17

