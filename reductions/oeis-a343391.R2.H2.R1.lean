import OMAReductions.R_oeis_a343391_R2

/-!
# A local sieve and eight products for A343391

Credit: @Ethant35
Source: https://oeis.org/A343391

The test through 6Z is local, where Z is the length of the shift range.
The odd part must also be 1 modulo 4. Each failed survivor costs at least
two distinct primes congruent to 3 modulo 4 above 6Z. For each branch and
each remainder of z^4 modulo 6 such a prime can appear only once. Indeed
the fourth-power map is injective up to sign modulo these primes and
the whole interval lies inside half a period. Thus counting prime divisors
of grouped products gives a bound for the number of losses.

Only 0, 1, 3 and 4 occur as fourth-power remainders. We use twelve indices
to keep the indexing simple, with four empty products. When both branches
pass, one global tie-breaking bit suffices in the second estimate.
-/

namespace OMA.R_oeis_a343391_R2_H2_R1

/-- Sift only by the odd part modulo four and inert primes up to 6Z. -/
def H1 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n →
    let Z := (6*n+5).sqrt.sqrt
    let T (z : ℕ) := n - z^4/6
    let S := (Finset.Icc 1 Z).filter fun z => z^4/6 < n
    let pass (m : ℕ) := (m / 2^m.factorization 2) % 4 = 1 ∧
      ∀ p ∈ Finset.range (6*Z+1), p.Prime → p % 4 = 3 → Even (padicValNat p m)
    let G := S.filter fun z => pass (T z) ∨ pass (4*T z+1)
    2*n.sqrt.sqrt.sqrt < G.card

/-- A large-prime estimate. Count distinct inert factors of the grouped
products, without checking valuations or the norm condition in the tail. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000000 ≤ n →
    let Z := (6*n+5).sqrt.sqrt
    let T (z : ℕ) := n - z^4/6
    let S := (Finset.Icc 1 Z).filter fun z => z^4/6 < n
    let pass (m : ℕ) := (m / 2^m.factorization 2) % 4 = 1 ∧
      ∀ p ∈ Finset.range (6*Z+1), p.Prime → p % 4 = 3 → Even (padicValNat p m)
    let G := S.filter fun z => pass (T z) ∨ pass (4*T z+1)
    ∃ first : Bool,
      let useT (z : ℕ) := pass (T z) ∧ (first = true ∨ ¬ pass (4*T z+1))
      let M (z : ℕ) := if useT z then T z else 4*T z+1
      let tag (z : ℕ) := 2*(z^4%6) + if useT z then 0 else 1
      let P (j : ℕ) := ∏ z ∈ G with tag z = j, M z
      (∑ j ∈ Finset.range 12, ((P j).primeFactors.filter fun p =>
        6*Z < p ∧ p%4 = 3).card) ≤ G.card

section

private theorem sqmod (x : ℕ) : x^2%4 = 0 ∨ x^2%4 = 1 := by
  rw [Nat.pow_mod]
  have : x%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases x%4 <;> decide

/-- A single odd valuation at an inert prime is incompatible with the
odd part being 1 modulo four. Divide the odd part by that prime once. -/
theorem two_large_primes {m Y : ℕ} (hm : 0 < m)
    (ho : (m / 2^m.factorization 2) % 4 = 1)
    (small : ∀ p ∈ Finset.range (Y+1), p.Prime → p%4 = 3 → Even (padicValNat p m))
    (fail : ¬ ∀ p ∈ m.primeFactors, p%4 = 3 → Even (padicValNat p m)) :
    2 ≤ (m.primeFactors.filter fun p => Y < p ∧ p%4 = 3).card := by
  let u := m / 2^m.factorization 2
  have val : ∀ q : ℕ, q%4 = 3 → u.factorization q = m.factorization q := by
    intro q hq
    have ne : q ≠ 2 := by omega
    simp [u,Nat.factorization_ordCompl,ne]
  push Not at fail
  obtain ⟨p,hp,pm,odd⟩ := fail
  have prime := Nat.prime_of_mem_primeFactors hp
  have hp' : Y < p := by
    by_contra! h
    exact odd (small p (Finset.mem_range.mpr (by omega)) prime pm)
  have dv : p ∣ u := Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors hp)
    (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  by_contra! loose
  have one : (m.primeFactors.filter fun p => Y < p ∧ p%4 = 3).card ≤ 1 := by omega
  have rep : ∃ x y : ℕ, u/p = x^2+y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq qm
    have pq := Nat.prime_of_mem_primeFactors hq
    rw [← Nat.factorization_def _ pq, Nat.factorization_div dv, Finsupp.tsub_apply,
      val q qm]
    by_cases e : q = p
    · subst q
      rw [prime.factorization_self,Nat.factorization_def _ prime]
      rw [Nat.even_iff] at odd ⊢
      omega
    have qmemb := Nat.primeFactors_mono
      ((Nat.div_dvd_of_dvd dv).trans (Nat.ordCompl_dvd m 2)) hm.ne' hq
    have le : q ≤ Y := by
      by_contra! h
      exact e (Finset.card_le_one.mp one q (Finset.mem_filter.mpr ⟨qmemb,h,qm⟩)
        p (Finset.mem_filter.mpr ⟨hp,hp',pm⟩))
    have z : p.factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun d => e ((Nat.prime_dvd_prime_iff_eq pq prime).mp d))
    rw [z,Nat.sub_zero,Nat.factorization_def _ pq]
    exact small q (Finset.mem_range.mpr (by omega)) pq qm
  obtain ⟨x,y,hxy⟩ := rep
  have bad : (p*(x^2+y^2))%4 = 1 := by
    rw [← hxy,Nat.mul_div_cancel' dv]
    exact ho
  rw [Nat.mul_mod,pm,Nat.add_mod] at bad
  rcases sqmod x with h|h <;> rcases sqmod y with g|g <;>
    rw [h,g] at bad <;> contradiction

private theorem quartic_height {n Z : ℕ} (hn : 1000000 ≤ n)
    (hZ : Z = (6*n+5).sqrt.sqrt) :
    49 ≤ Z ∧ 49*(4*n+1) < 36*Z^4 := by
  have hz : 49 ≤ Z := by
    rw [hZ,Nat.le_sqrt',Nat.le_sqrt']
    omega
  have hi : 6*n+5 < (Z+1)^4 := by
    have lt : (6*n+5).sqrt.sqrt < Z+1 := by omega
    rw [Nat.sqrt_lt',Nat.sqrt_lt'] at lt
    convert lt using 1
    ring
  have pow := Nat.pow_le_pow_left (show 49*(Z+1) ≤ 50*Z by omega) 4
  rw [mul_pow,mul_pow] at pow
  exact ⟨hz,by omega⟩

private theorem prime_pair {m Y : ℕ}
    (h : 2 ≤ (m.primeFactors.filter fun p => Y < p ∧ p%4 = 3).card) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ Y < p ∧ Y < q ∧ p%4 = 3 ∧
      q%4 = 3 ∧ p*q ∣ m / 2^m.factorization 2 := by
  obtain ⟨p,hp,q,hq,ne⟩ := Finset.one_lt_card.mp h
  obtain ⟨dp,lp,mp⟩ := Finset.mem_filter.mp hp
  obtain ⟨dq,lq,mq⟩ := Finset.mem_filter.mp hq
  have pp := Nat.prime_of_mem_primeFactors dp
  have pq := Nat.prime_of_mem_primeFactors dq
  refine ⟨p,q,pp,pq,ne,lp,lq,mp,mq,?_⟩
  apply ((Nat.coprime_primes pp pq).mpr ne).mul_dvd_of_dvd_of_dvd
  · exact Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors dp)
      (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  · exact Nat.dvd_ordCompl_of_dvd_not_dvd (Nat.dvd_of_mem_primeFactors dq)
      (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)

private theorem pair_large {Y p q : ℕ} (hp : Y < p) (hq : Y < q) :
    Y^2 < p*q := by
  rw [pow_two]
  exact (Nat.mul_le_mul_right Y hp.le).trans_lt (Nat.mul_lt_mul_of_pos_left hq (by omega))

private theorem short_norm {w Y : ℕ} (pos : 0 < w) (odd : w%4 = 1)
    (small : ∀ r ∈ Finset.range (Y+1), r.Prime → r%4 = 3 → Even (padicValNat r w))
    (hi : w ≤ Y^2) : ∃ x y : ℕ, w = x^2+y^2 := by
  have hz : w.factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => by have := Nat.mod_eq_zero_of_dvd h; omega)
  have red : w / 2^w.factorization 2 = w := by simp [hz]
  apply Nat.eq_sq_add_sq_iff.mpr
  by_contra fail
  obtain ⟨p,q,_,_,_,hp,hq,_,_,d⟩ :=
    prime_pair (two_large_primes pos (by rw [red]; exact odd) small fail)
  rw [red] at d
  exact (not_lt.mpr ((Nat.le_of_dvd pos d).trans hi)) (pair_large hp hq)

/-- A more precise description independent of either new hypothesis.
After removing powers of two, a failed survivor is an inert semiprime
times a sum of two squares with both coordinates less than Z/7. -/
theorem obstruction_shape {n Z m : ℕ} (hn : 1000000 ≤ n)
    (hZ : Z = (6*n+5).sqrt.sqrt) (hm : 0 < m) (ht : m ≤ 4*n+1)
    (ho : (m / 2^m.factorization 2) % 4 = 1)
    (small : ∀ r ∈ Finset.range (6*Z+1), r.Prime → r%4 = 3 → Even (padicValNat r m))
    (fail : ¬ ∀ r ∈ m.primeFactors, r%4 = 3 → Even (padicValNat r m)) :
    ∃ p q x y : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 6*Z < p ∧ 6*Z < q ∧
      p%4 = 3 ∧ q%4 = 3 ∧ 49*(x^2+y^2) < Z^2 ∧
      m / 2^m.factorization 2 = p*q*(x^2+y^2) := by
  obtain ⟨p,q,pp,pq,ne,bp,bq,mp,mq,d⟩ := prime_pair (two_large_primes hm ho small fail)
  obtain ⟨hz,hi⟩ := quartic_height hn hZ
  let u := m / 2^m.factorization 2
  have up : 0 < u := Nat.ordCompl_pos 2 hm.ne'
  have hu : u ≤ m := Nat.div_le_self _ _
  let w := u / (p*q)
  have mul : p*q*w = u := Nat.mul_div_cancel' d
  have wp : 0 < w := Nat.div_pos (Nat.le_of_dvd up d) (Nat.mul_pos pp.pos pq.pos)
  have bound : 49*w < Z^2 := by
    have big := pair_large bp bq
    by_contra! bad
    have lower := Nat.mul_le_mul big.le bad
    rw [show (6*Z)^2*Z^2 = 36*Z^4 by ring,
      show p*q*(49*w) = 49*(p*q*w) by ring,mul] at lower
    omega
  have odd : w%4 = 1 := by
    have e : (p*q*w)%4 = 1 := by rw [mul]; exact ho
    rw [Nat.mul_mod,Nat.mul_mod p q,mp,mq] at e
    omega
  have localw : ∀ r ∈ Finset.range (6*Z+1), r.Prime → r%4 = 3 → Even (padicValNat r w) := by
    intro r hr prime mr
    have lt := Finset.mem_range.mp hr
    have neq : r ≠ 2 := by omega
    have nd : ¬ r ∣ p*q := by
      rw [prime.dvd_mul,Nat.prime_dvd_prime_iff_eq prime pp,Nat.prime_dvd_prime_iff_eq prime pq]
      omega
    rw [← Nat.factorization_def _ prime]
    unfold w u
    rw [Nat.factorization_div d,Finsupp.tsub_apply,Nat.factorization_eq_zero_of_not_dvd nd,
      Nat.sub_zero,Nat.factorization_ordCompl,Finsupp.erase_ne neq,Nat.factorization_def _ prime]
    exact small r hr prime mr
  obtain ⟨x,y,rep⟩ := short_norm wp odd localw (by rw [mul_pow]; norm_num; omega)
  exact ⟨p,q,x,y,pp,pq,ne,bp,bq,mp,mq,by rw [← rep]; exact bound,
    by rw [← rep]; exact mul.symm⟩

/-- Raising a fourth power to (p+1)/4 recovers a square modulo p.
On the short interval there is no collision between opposite roots. -/
theorem fourth_injective {x y p : ℕ} (pp : p.Prime) (pm : p%4 = 3)
    (short : x + y < p) (eq : x^4 ≡ y^4 [MOD p]) : x = y := by
  let _ : Fact p.Prime := ⟨pp⟩
  have e : (x:ZMod p)^4 = (y:ZMod p)^4 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr eq
  have f (a : ZMod p) : (a^4)^(p/4+1) = a^2 := by
    rw [← pow_mul,show 4*(p/4+1) = p+1 by omega,pow_succ,ZMod.pow_card,pow_two]
  have sq : (x:ZMod p)^2 = (y:ZMod p)^2 := by rw [← f,← f (y:ZMod p),e]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with h|h
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).eq_of_lt_of_lt (by omega) (by omega)
  · have zero : ((x+y:ℕ):ZMod p) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
    have dv := (ZMod.natCast_eq_zero_iff _ _).mp zero
    have eqz := (Nat.mod_eq_of_lt short).symm.trans (Nat.mod_eq_zero_of_dvd dv)
    omega

private theorem strip_lift {s t p : ℕ} (pp : p.Prime) (pm : p%4 = 3)
    (a : p ∣ 4*s+1) (b : p ∣ 4*t+1) : s ≡ t [MOD p] := by
  have cp : p.Coprime 4 := pp.coprime_iff_not_dvd.mpr fun h => by
    have low := Nat.le_of_dvd (by decide : 0 < 4) h
    have eq : p = 3 := by omega
    subst p
    exact (by decide : ¬ 3 ∣ 4) h
  exact Nat.ModEq.cancel_left_of_coprime cp (Nat.ModEq.add_right_cancel' 1
    ((Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm))

/-- Subtraction is exact for admissible shifts. The remainder tag
turns equality of residuals back into a fourth-power congruence. -/
theorem shift_injective {x y p n : ℕ} (pp : p.Prime) (pm : p%4 = 3)
    (short : x+y < p) (hx : x^4/6 < n) (hy : y^4/6 < n)
    (tag : x^4%6 = y^4%6)
    (eq : n-x^4/6 ≡ n-y^4/6 [MOD p]) : x = y := by
  have mod : x^4/6 ≡ y^4/6 [MOD p] := by
    apply Nat.ModEq.add_left_cancel eq
    rw [Nat.sub_add_cancel hx.le,Nat.sub_add_cancel hy.le]
  have h := (mod.mul_left 6).add_left (x^4%6)
  rw [Nat.mod_add_div,tag,Nat.mod_add_div] at h
  exact fourth_injective pp pm short h

theorem same_bucket {x y p n Z : ℕ} (take : ℕ → Prop) [DecidablePred take]
    (hx : x ≤ Z) (hy : y ≤ Z) (hx' : x^4/6 < n) (hy' : y^4/6 < n)
    (pp : p.Prime) (pm : p%4 = 3) (big : 6*Z < p)
    (tag : 2*(x^4%6) + (if take x then 0 else 1) =
      2*(y^4%6) + (if take y then 0 else 1))
    (a : p ∣ (if take x then n-x^4/6 else 4*(n-x^4/6)+1))
    (b : p ∣ (if take y then n-y^4/6 else 4*(n-y^4/6)+1)) :
    x = y := by
  apply shift_injective pp pm (by omega) hx' hy'
  · split_ifs at tag <;> omega
  by_cases ha : take x <;> by_cases hb : take y <;>
    simp only [ha,hb,if_pos,if_neg,not_false_eq_true] at tag a b
  · exact (Nat.modEq_zero_iff_dvd.mpr a).trans (Nat.modEq_zero_iff_dvd.mpr b).symm
  · omega
  · omega
  · exact strip_lift pp pm a b

/-- Within each class, pairwise disjoint large-prime sets turn a sum
over individual shifts into a bound by a single radical count. -/
theorem grouped_count (G : Finset ℕ) (tag M : ℕ → ℕ) (Y K : ℕ)
    (pos : ∀ z ∈ G, 0 < M z) (tags : ∀ z ∈ G, tag z ∈ Finset.range K)
    (unique : ∀ x ∈ G, ∀ y ∈ G, tag x = tag y →
      ∀ p : ℕ, p.Prime → p%4 = 3 → Y < p → p ∣ M x → p ∣ M y → x = y) :
    (∑ z ∈ G, ((M z).primeFactors.filter fun p => Y < p ∧ p%4 = 3).card) ≤
      ∑ j ∈ Finset.range K, ((∏ z ∈ G with tag z = j, M z).primeFactors.filter
        fun p => Y < p ∧ p%4 = 3).card := by
  let D (z : ℕ) := (M z).primeFactors.filter fun p => Y < p ∧ p%4 = 3
  rw [← Finset.sum_fiberwise_of_maps_to tags (fun z => (D z).card)]
  apply Finset.sum_le_sum
  intro j _
  let U := G.filter fun z => tag z = j
  have disj : (↑U : Set ℕ).PairwiseDisjoint D := by
    intro x hx y hy ne
    obtain ⟨mx,tx⟩ := Finset.mem_filter.mp hx
    obtain ⟨my,ty⟩ := Finset.mem_filter.mp hy
    apply Finset.disjoint_left.mpr
    intro p a b
    obtain ⟨d,hi,pm⟩ := Finset.mem_filter.mp a
    exact ne (unique x mx y my (tx.trans ty.symm) p (Nat.prime_of_mem_primeFactors d)
      pm hi (Nat.dvd_of_mem_primeFactors d)
      (Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp b).1))
  rw [← Finset.card_biUnion disj]
  apply Finset.card_le_card
  intro p hp
  obtain ⟨z,hz,h⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨d,hi,pm⟩ := Finset.mem_filter.mp h
  have nz : 0 < ∏ z ∈ U, M z := Finset.prod_pos fun z h => pos z (Finset.mem_filter.mp h).1
  exact Finset.mem_filter.mpr ⟨Nat.primeFactors_mono
    (Finset.dvd_prod_of_mem M hz) nz.ne' d,hi,pm⟩

/-- A general two-prime charge. No assumption of independence among
the small congruences or among the two branches is needed. -/
theorem sift_count (G : Finset ℕ) (M : ℕ → ℕ) (Y : ℕ)
    (pos : ∀ z ∈ G, 0 < M z)
    (pass : ∀ z ∈ G, ((M z) / 2^(M z).factorization 2) % 4 = 1 ∧
      ∀ p ∈ Finset.range (Y+1), p.Prime → p%4 = 3 → Even (padicValNat p (M z))) :
    2 * G.card ≤
      2 * (G.filter fun z => ∀ p ∈ (M z).primeFactors,
        p%4 = 3 → Even (padicValNat p (M z))).card +
      ∑ z ∈ G, ((M z).primeFactors.filter fun p => Y < p ∧ p%4 = 3).card := by
  let good (z : ℕ) := ∀ p ∈ (M z).primeFactors, p%4 = 3 → Even (padicValNat p (M z))
  let cost (z : ℕ) := ((M z).primeFactors.filter fun p => Y < p ∧ p%4 = 3).card
  have loss : 2 * (G.filter fun z => ¬ good z).card ≤ ∑ z ∈ G, cost z := by
    have step : ∀ z ∈ G.filter (fun z => ¬ good z), 2 ≤ cost z := by
      intro z hz
      obtain ⟨h,no⟩ := Finset.mem_filter.mp hz
      exact two_large_primes (pos z h) (pass z h).1 (pass z h).2 no
    have sum := Finset.sum_le_sum step
    rw [Finset.sum_const,smul_eq_mul,mul_comm] at sum
    exact sum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => Nat.zero_le _))
  have split := Finset.card_filter_add_card_filter_not (s := G) good
  change 2 * G.card ≤ 2 * (G.filter good).card + ∑ z ∈ G, cost z
  omega

end

theorem main : H1 → H2 → OMA.R_oeis_a343391_R2.H2 := by
  intro localBound tail n hn
  let Z := (6*n+5).sqrt.sqrt
  let T (z : ℕ) := n - z^4/6
  let S := (Finset.Icc 1 Z).filter fun z => z^4/6 < n
  let pass (m : ℕ) := (m / 2^m.factorization 2) % 4 = 1 ∧
      ∀ p ∈ Finset.range (6*Z+1), p.Prime → p % 4 = 3 → Even (padicValNat p m)
  let G := S.filter fun z => pass (T z) ∨ pass (4*T z+1)
  have lo : 2*n.sqrt.sqrt.sqrt < G.card := localBound n hn
  obtain ⟨first,hp⟩ := tail n hn
  let useT (z : ℕ) := pass (T z) ∧ (first = true ∨ ¬ pass (4*T z+1))
  let M (z : ℕ) := if useT z then T z else 4*T z+1
  let tag (z : ℕ) := 2*(z^4%6) + if useT z then 0 else 1
  have domain : ∀ z ∈ G, z ≤ Z ∧ z^4/6 < n := by
    intro z hz
    obtain ⟨h,f⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    exact ⟨(Finset.mem_Icc.mp h).2,f⟩
  have pos : ∀ z ∈ G, 0 < M z := by
    intro z hz
    have h := (domain z hz).2
    unfold M T
    split <;> omega
  have valid : ∀ z ∈ G, pass (M z) := by
    intro z hz
    have h : pass (T z) ∨ pass (4*T z+1) := (Finset.mem_filter.mp hz).2
    unfold M
    split
    · exact ‹useT z›.1
    · exact Classical.byContradiction fun bad => ‹¬ useT z› ⟨h.resolve_right bad,Or.inr bad⟩
  have tags : ∀ z ∈ G, tag z ∈ Finset.range 12 := by
    intro z _
    rw [Finset.mem_range]
    unfold tag
    split <;> omega
  have prices : (∑ z ∈ G, ((M z).primeFactors.filter fun p =>
      6*Z < p ∧ p%4 = 3).card) ≤ G.card := by
    apply le_trans (grouped_count G tag M (6*Z) 12 pos tags ?_) hp
    intro x hx y hy e p pp pm big a b
    exact same_bucket useT (domain x hx).1 (domain y hy).1 (domain x hx).2
      (domain y hy).2 pp pm big e a b
  let good (m : ℕ) := ∀ p ∈ m.primeFactors, p%4 = 3 → Even (padicValNat p m)
  have aux := sift_count G M (6*Z) pos valid
  have wins : n.sqrt.sqrt.sqrt < (G.filter fun z => good (M z)).card := by
    change 2 * G.card ≤ 2 * (G.filter fun z => good (M z)).card + _ at aux
    omega
  change n.sqrt.sqrt.sqrt < (S.filter fun z => good (T z) ∨ good (4*T z+1)).card
  apply wins.trans_le
  apply Finset.card_le_card
  intro z hz
  obtain ⟨g,h⟩ := Finset.mem_filter.mp hz
  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp g).1,?_⟩
  unfold M at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

end OMA.R_oeis_a343391_R2_H2_R1
