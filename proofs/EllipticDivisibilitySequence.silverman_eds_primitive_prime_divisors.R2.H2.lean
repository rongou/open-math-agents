import OMAReductions.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R2
import Mathlib

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.lean (author @ttoino)
-- The declarations below are copied verbatim from that merged proof (all of it except its final OMA.solution), followed by this step's proof.
/-
A local rank-of-apparition formula and an archimedean height estimate imply
the primitive divisor theorem. Both inputs concern the part supported away
from a finite exceptional set, so they accommodate a change of model.
-/
namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1

open EllipticDivisibilitySequence Filter Finset Real

/-- Good primes divide precisely the multiples of their first index, with
the usual additive valuation increment under multiplication of that index. -/
def H1 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) → ∃ S : Finset ℕ,
    ∀ p ∉ S, p.Prime → (∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) →
    ∃ r : ℕ, 0 < r ∧ (∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n)) ∧
      ∀ k : ℕ, 0 < k → (W (↑(r*k):ℤ)).natAbs.factorization p =
        (W (r:ℤ)).natAbs.factorization p + k.factorization p

/-- After removing exceptional primes, the logarithmic size divided by
the square of the index tends to a positive height. Further finite
exclusions are allowed. -/
def H2 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
    (∀ n : ℤ, n ≠ 0 → W n ≠ 0) → ∃ S₀ : Finset ℕ, ∀ S : Finset ℕ, S₀ ⊆ S →
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ =>
      let z := (W n).natAbs
      (∑ p ∈ z.primeFactors \ S, (z.factorization p:ℝ)*log p)/(n:ℝ)^2)
      atTop (nhds c)


/-- An old prime can be charged to an immediate proper divisor, apart
from its valuation in the index itself. -/
theorem oldCharge {w : ℕ → ℕ} {p r n k : ℕ}
    (_hr : 0 < r) (hk : 0 < k) (hkn : k < n) (hpk : p ∣ w k) (hpn : p ∣ w n)
    (rank : ∀ m, 0 < m → (p ∣ w m ↔ r ∣ m))
    (lift : ∀ a : ℕ, 0 < a → (w (r*a)).factorization p =
        (w r).factorization p + a.factorization p) :
    ∃ q ∈ Finset.Icc 2 n, (w n).factorization p ≤
      n.factorization p + (w (n/q)).factorization p := by
  have hn : 0 < n := hk.trans hkn
  have rk : r ≤ k := Nat.le_of_dvd hk ((rank k hk).mp hpk)
  obtain ⟨a,ha⟩ := (rank n hn).mp hpn
  have a1 : 1 < a := by
    by_contra! h
    interval_cases a <;> simp_all
    omega
  obtain ⟨q,pq,dq⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
  obtain ⟨b,hb⟩ := dq
  have bp : 0 < b := by by_contra! h; simp_all
  have qn : q ≤ n := (Nat.le_of_dvd (by omega : 0 < a) ⟨b,hb⟩).trans
    (Nat.le_of_dvd hn ⟨r,by simpa [Nat.mul_comm] using ha⟩)
  have quo : n/q = r*b := by
    rw [ha,hb,show r*(q*b)=(r*b)*q by ring,Nat.mul_div_cancel _ pq.pos]
  have v := lift a (by omega)
  have small := lift b bp
  have va := (Nat.factorization_le_iff_dvd (by omega : a ≠ 0) hn.ne').mpr
    (show a ∣ n from ⟨r,by simpa [Nat.mul_comm] using ha⟩) p
  refine ⟨q,Finset.mem_Icc.mpr ⟨pq.two_le,qn⟩,?_⟩
  rw [quo,small]
  rw [←ha] at v
  omega

/-- Summing only selected primes cannot increase the log of the retained
part, even when the selected primes came from another sequence term. -/
theorem weightSubset (z : ℕ) (U S : Finset ℕ) (away : ∀ p ∈ U, p ∉ S) :
    ∑ p ∈ U, (z.factorization p:ℝ)*log p ≤
    ∑ p ∈ z.primeFactors \ S, (z.factorization p:ℝ)*log p := by
  classical
  let V := z.primeFactors \ S
  let f (p : ℕ) : ℝ := (z.factorization p:ℝ)*log p
  have non (p : ℕ) : 0 ≤ f p := mul_nonneg (by positivity) (log_natCast_nonneg p)
  have eqn : ∑ p ∈ U ∩ V, f p = ∑ p ∈ U, f p := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hp hnot
    have nf : p ∉ z.primeFactors := by
      intro hf
      exact hnot (Finset.mem_inter.mpr ⟨hp,Finset.mem_sdiff.mpr ⟨hf,away p hp⟩⟩)
    have zero : z.factorization p = 0 := by
      by_contra h
      exact nf (by change p ∈ z.factorization.support; exact Finsupp.mem_support_iff.mpr h)
    simp [f,zero]
  change ∑ p ∈ U, f p ≤ ∑ p ∈ V, f p
  rw [←eqn]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun p _ _ => non p)


/-- Without a new prime, the retained logarithm is bounded by the log of
the index plus the retained logarithms at smaller quotients. -/
theorem oldSum (w : ℕ → ℕ) (S : Finset ℕ) (n : ℕ)
    (charge : ∀ p ∈ (w n).primeFactors \ S, ∃ q ∈ Finset.Icc 2 n,
      (w n).factorization p ≤ n.factorization p + (w (n/q)).factorization p) :
    let L (m : ℕ) := ∑ p ∈ (w m).primeFactors \ S, ((w m).factorization p:ℝ)*log p
    L n ≤ log n + ∑ q ∈ Finset.Icc 2 n, L (n/q) := by
  classical
  let U := (w n).primeFactors \ S
  let Q := Finset.Icc 2 n
  let f (z p : ℕ) : ℝ := (z.factorization p:ℝ)*log p
  let L (m : ℕ) := ∑ p ∈ (w m).primeFactors \ S, f (w m) p
  have non (z p : ℕ) : 0 ≤ f z p := mul_nonneg (by positivity) (log_natCast_nonneg p)
  have away : ∀ p ∈ U, p ∉ S := fun _ hp => (Finset.mem_sdiff.mp hp).2
  have single (p : ℕ) (hp : p ∈ U) :
      f (w n) p ≤ f n p + ∑ q ∈ Q, f (w (n/q)) p := by
    obtain ⟨q,hq,h⟩ := charge p hp
    have v : ((w n).factorization p:ℝ) ≤ (n.factorization p:ℝ)+((w (n/q)).factorization p:ℝ) := by exact_mod_cast h
    have pick := Finset.single_le_sum (f := fun i => f (w (n/i)) p) (fun i _ => non _ _) hq
    calc f (w n) p ≤ f n p + f (w (n/q)) p := by
            simpa [f,add_mul] using mul_le_mul_of_nonneg_right v (log_natCast_nonneg p)
         _ ≤ _ := add_le_add_right pick _
  have correction : ∑ p ∈ U, f n p ≤ log n := by
    have t := weightSubset n U ∅ (by simp)
    simpa [f,Real.log_nat_eq_sum_factorization n,Finsupp.sum,Nat.support_factorization] using t
  change ∑ p ∈ U, f (w n) p ≤ log n + ∑ q ∈ Q, L (n/q)
  calc
    _ ≤ ∑ p ∈ U, (f n p + ∑ q ∈ Q, f (w (n/q)) p) := Finset.sum_le_sum single
    _ = (∑ p ∈ U, f n p) + ∑ q ∈ Q, ∑ p ∈ U, f (w (n/q)) p := by
      rw [Finset.sum_add_distrib,Finset.sum_comm (s := U) (t := Q)]
    _ ≤ _ := add_le_add correction (Finset.sum_le_sum fun q _ => weightSubset (w (n/q)) U S away)


/-- A finite initial segment contributes a single uniform additive error
when a positive quadratic limit is used at smaller divisor indices. -/
theorem quadraticApprox (L : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (lim : Tendsto (fun n : ℕ => L n/(n:ℝ)^2) atTop (nhds c)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, 0 < n →
      |L n-c*(n:ℝ)^2| ≤ c/10*(n:ℝ)^2+D := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim (c/10) (by positivity)
  let D := ∑ i ∈ Finset.range N, |L i-c*(i:ℝ)^2|
  have hD : 0 ≤ D := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨D,hD,?_⟩
  intro n hn
  by_cases h : N ≤ n
  · have near := (hN n h).le
    rw [Real.dist_eq] at near
    have sq : 0 < (n:ℝ)^2 := by positivity
    have eqn : L n-c*(n:ℝ)^2 = (L n/(n:ℝ)^2-c)*(n:ℝ)^2 := by
      field_simp
    rw [eqn,abs_mul,abs_of_pos sq]
    linarith [mul_le_mul_of_nonneg_right near sq.le]
  · have mem := Finset.mem_range.mpr (lt_of_not_ge h)
    have bound : |L n-c*(n:ℝ)^2| ≤ D := Finset.single_le_sum (fun i _ => abs_nonneg (L i-c*(i:ℝ)^2)) mem
    linarith [show 0 ≤ c/10*(n:ℝ)^2 by positivity]


/-- An elementary telescoping bound, retaining the saving in the first term. -/
theorem reciprocalSquares (n : ℕ) (hn : 2 ≤ n) :
    ∑ q ∈ Finset.Icc 2 n, 1/(q:ℝ)^2 ≤ 3/4 - 1/(n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ n+1)]
    have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have step : 1/((n:ℝ)+1)^2 ≤ 1/(n:ℝ) - 1/((n:ℝ)+1) := by
      field_simp
      nlinarith
    push_cast
    linarith

/-- A uniformly quadratically approximated size eventually exceeds the
entire divisor bound, including all additive errors from small indices. -/
theorem heightGap (L : ℕ → ℝ) (c D : ℝ) (hc : 0 < c) (hD : 0 ≤ D)
    (height : ∀ m : ℕ, 0 < m → |L m-c*(m:ℝ)^2| ≤ c/10*(m:ℝ)^2+D) :
    ∀ᶠ n : ℕ in atTop, log n + ∑ q ∈ Finset.Icc 2 n, L (n/q) < L n := by
  obtain ⟨M,hM⟩ := exists_nat_gt (40*(1+2*D)/c)
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop 2] with n hm hn
  let Q := Finset.Icc 2 n
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have np : (0:ℝ) < n := by linarith
  have size : 40*(1+2*D) < c*n := by
    have h := hM.trans_le (show (M:ℝ) ≤ n by exact_mod_cast hm)
    simpa [mul_comm] using (div_lt_iff₀ hc).mp h
  have each (q : ℕ) (hq : q ∈ Q) : L (n/q) ≤
      (11*c/10*(n:ℝ)^2)*(1/(q:ℝ)^2)+D := by
    obtain ⟨q2,qn⟩ := Finset.mem_Icc.mp hq
    have qpos : 0 < q := by omega
    have hsmall := (abs_le.mp (height (n/q) (Nat.div_pos qn qpos))).2
    have qR : (0:ℝ) < q := by exact_mod_cast qpos
    have divR : (↑(n/q):ℝ) ≤ (n:ℝ)/q := by
      apply (le_div_iff₀ qR).mpr
      exact_mod_cast Nat.div_mul_le_self n q
    have sq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ ↑(n/q)) divR 2
    have step := mul_le_mul_of_nonneg_left sq (show 0 ≤ 11*c/10 by positivity)
    rw [div_pow] at step
    nlinarith [show (11*c/10*(n:ℝ)^2)*(1/(q:ℝ)^2) = 11*c/10*((n:ℝ)^2/(q:ℝ)^2) by ring]
  have total := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,←Finset.mul_sum] at total
  have weight : ∑ q ∈ Q, 1/(q:ℝ)^2 ≤ 3/4 := (reciprocalSquares n hn).trans (sub_le_self _ (by positivity))
  have weighted := mul_le_mul_of_nonneg_left weight (show 0 ≤ 11*c/10*(n:ℝ)^2 by positivity)
  have count : Q.card ≤ n := by simp [Q,Nat.card_Icc]
  have drift : (Q.card:ℝ)*D ≤ (n:ℝ)*D := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hD
  simp only [Finset.sum_const,nsmul_eq_mul] at total
  have low := (abs_le.mp (height n (by omega))).1
  have logle : log (n:ℝ) ≤ n := (Real.log_le_sub_one_of_pos np).trans (by linarith)
  have big := mul_lt_mul_of_pos_right size np
  have err := mul_le_mul_of_nonneg_right n1 hD
  change log (n:ℝ) + ∑ q ∈ Q, L (n/q) < L n
  nlinarith only [total,weighted,drift,low,logle,big,err,hD]


theorem main : H1 → H2 → type_of% @EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors := by
  classical
  intro localLaw globalHeight W hW hz
  obtain ⟨A,good⟩ := localLaw W hW hz
  obtain ⟨B,measure⟩ := globalHeight W hW hz
  let S := A ∪ B
  obtain ⟨c,hc,lim⟩ := measure S Finset.subset_union_right
  let w (n : ℕ) := (W n).natAbs
  let L (n : ℕ) := ∑ p ∈ (w n).primeFactors \ S, ((w n).factorization p:ℝ)*log p
  obtain ⟨D,hD,est⟩ := quadraticApprox L c hc lim
  have gap := heightGap L c D hc hD est
  filter_upwards [gap,eventually_ge_atTop 1] with n top hn
  by_contra none
  apply (not_le.mpr top)
  apply oldSum w S n
  intro p hp
  obtain ⟨member,away⟩ := Finset.mem_sdiff.mp hp
  have prime := Nat.prime_of_mem_primeFactors member
  have divides := Nat.dvd_of_mem_primeFactors member
  have outside : p ∉ A := fun h => away (Finset.mem_union_left _ h)
  obtain ⟨r,hr,rank,lift⟩ := good p outside prime ⟨n,hn,divides⟩
  have earlier : ∃ k : ℕ, 0 < k ∧ k < n ∧ p ∣ w k := by
    by_contra! no
    apply none
    exact ⟨p,prime,Int.natCast_dvd.mpr divides,fun k hk lt dvd => no k hk lt (Int.natCast_dvd.mp dvd)⟩
  obtain ⟨k,hk,lt,prev⟩ := earlier
  exact oldCharge (w := w) hr hk lt prev divides rank lift

end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1
namespace Sol_0
/-
# Ward's local p-adic valuation law for nonsingular elliptic divisibility sequences

We prove `EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H1` directly
by elementary arithmetic on the Ward recurrence modulo `p ^ (2 * e)`.

For any prime `p` not dividing `2 * 3 * W 2 * W 3`:
1. `ward_rank_local` gives the rank of apparition `r ≥ 2` with `p ∣ |W n| ↔ r ∣ n`.
2. `eds_sum_identity` proves the exact Ward invariant identity
   `W 2 * W 3 * (W (n+2) * W (n-1)^2 + W (n-2) * W (n+1)^2 + W 2^2 * W n^3)`
   `= (W 4 + W 2^5) * W (n-1) * W n * W (n+1)` for all `n ≥ 2`.
3. Whenever `p ∣ |W n|` with valuation `e ≥ 1`, setting `u k = W (k * n) / W n` and
   `q = - W (n + 1) * W (n - 1)`, the invariant identity yields `u 2 ^ 2 ≡ 4 * q ^ 3 [MOD p ^ (2 * e)]`,
   providing a unit `c` in `ZMod (p ^ (2 * e))` with `c ^ 2 = q` and `u 2 = 2 * c ^ 3`.
4. The neighbor recurrences give `W (k * n + 1) * W (k * n - 1) ≡ - q ^ (k ^ 2) [MOD p ^ (2 * e)]`.
5. Strong induction on `k ≥ 1`, using the step-1 Ward recurrence when `p ∤ (k - 2)` and the
   step-2 Ward recurrence when `p ∣ (k - 2)` (hence `p ∤ (k - 4)` as `p ≥ 5`), proves
   `u k ≡ c ^ (k ^ 2 - 1) * k [MOD p ^ (2 * e)]` for all `k ≥ 1`.
6. Since `2 * e ≥ 2`, this immediately gives `v_p(W (n * k)) = v_p(W n)` for `p.Coprime k`
   and `v_p(W (n * p)) = v_p(W n) + 1`, from which `v_p(W (r * k)) = v_p(W r) + v_p(k)` follows.
-/

namespace OMA.EDSR1H1

open EllipticDivisibilitySequence

private def tri (k : ℕ) : ℕ := k * (k - 1) / 2

private lemma two_mul_tri (k : ℕ) : 2 * tri k = k * (k - 1) := by
  dsimp [tri]
  have hev : Even (k * (k - 1)) := Nat.even_mul_pred_self k
  rcases hev with ⟨m, hm⟩
  omega

private lemma tri_zero : tri 0 = 0 := rfl

private lemma tri_one : tri 1 = 0 := rfl

private lemma tri_step {k : ℕ} (hk : 1 ≤ k) : tri (k + 1) + tri (k - 1) = 2 * tri k + 1 := by
  have h1 := two_mul_tri (k + 1)
  have h2 := two_mul_tri (k - 1)
  have h3 := two_mul_tri k
  have hz : (k + 1) * k + (k - 1) * (k - 2) = 2 * (k * (k - 1)) + 2 := by
    rcases k with _ | _ | t
    · omega
    · decide
    · have hsub1 : t + 1 + 1 - 1 = t + 1 := by omega
      have hsub2 : t + 1 + 1 - 2 = t := by omega
      rw [hsub1, hsub2]
      ring
  have h1' : 2 * tri (k + 1) = (k + 1) * k := by simpa using h1
  have h2' : 2 * tri (k - 1) = (k - 1) * (k - 2) := by
    simpa [Nat.sub_sub] using h2
  omega

private lemma add_two_mul_tri (k : ℕ) : k + 2 * tri k = k ^ 2 := by
  rw [two_mul_tri]
  cases k with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    ring

private lemma nat_dvd_sub_of_dvd {a b c : ℕ} (hab : a ∣ b) (hac : a ∣ c) : a ∣ b - c := by
  rcases hab with ⟨x, rfl⟩
  rcases hac with ⟨y, rfl⟩
  exact ⟨x - y, by rw [Nat.mul_sub_left_distrib]⟩

private lemma exp_step2_A {k : ℕ} (hk : 5 ≤ k) :
    ((k - 1) ^ 2 - 1) + ((k - 3) ^ 2 - 1) + 2 * (2 ^ 2 - 1) =
      (k ^ 2 - 1) + ((k - 4) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h3 : 5 + t - 3 = t + 2 := by omega
  have h4 : 5 + t - 4 = t + 1 := by omega
  rw [h1, h3, h4]
  have hs1 : (t + 4) ^ 2 = (t ^ 2 + 8 * t + 15) + 1 := by ring
  have hs3 : (t + 2) ^ 2 = (t ^ 2 + 4 * t + 3) + 1 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs4 : (t + 1) ^ 2 = (t ^ 2 + 2 * t) + 1 := by ring
  rw [hs1, hs3, hs0, hs4]
  omega

private lemma exp_step2_B {k : ℕ} (hk : 5 ≤ k) :
    (3 ^ 2 - 1) + 2 * ((k - 2) ^ 2 - 1) = (k ^ 2 - 1) + ((k - 4) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h2 : 5 + t - 2 = t + 3 := by omega
  have h4 : 5 + t - 4 = t + 1 := by omega
  rw [h2, h4]
  have hs2 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs4 : (t + 1) ^ 2 = (t ^ 2 + 2 * t) + 1 := by ring
  rw [hs2, hs0, hs4]
  omega

private lemma exp_step1_A {k : ℕ} (hk : 5 ≤ k) :
    2 * (k - 1) ^ 2 = (k ^ 2 - 1) + ((k - 2) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h2 : 5 + t - 2 = t + 3 := by omega
  rw [h1, h2]
  have hs1 : 2 * (t + 4) ^ 2 = 2 * t ^ 2 + 16 * t + 32 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs2 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  rw [hs1, hs0, hs2]
  omega

private lemma exp_step1_B {k : ℕ} (hk : 5 ≤ k) :
    2 + 2 * ((k - 1) ^ 2 - 1) = (k ^ 2 - 1) + ((k - 2) ^ 2 - 1) := by
  rcases Nat.exists_eq_add_of_le hk with ⟨t, rfl⟩
  have h1 : 5 + t - 1 = t + 4 := by omega
  have h2 : 5 + t - 2 = t + 3 := by omega
  rw [h1, h2]
  have hs1 : (t + 4) ^ 2 = (t ^ 2 + 8 * t + 15) + 1 := by ring
  have hs0 : (5 + t) ^ 2 = (t ^ 2 + 10 * t + 24) + 1 := by ring
  have hs2 : (t + 3) ^ 2 = (t ^ 2 + 6 * t + 8) + 1 := by ring
  rw [hs1, hs0, hs2]
  omega

private lemma isUnit_intCast_zmod_pow {p m : ℕ} (hp : p.Prime) {x : ℤ}
    (hx : ¬ (p : ℤ) ∣ x) : IsUnit (x : ZMod (p ^ m)) := by
  have hnd : ¬ p ∣ x.natAbs := fun h => hx (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))
  have hcop : Nat.Coprime x.natAbs p := (hp.coprime_iff_not_dvd.mpr hnd).symm
  have hcopm : Nat.Coprime x.natAbs (p ^ m) := hcop.pow_right m
  have hic : IsCoprime x ((p ^ m : ℕ) : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using hcopm
  rcases hic with ⟨a, b, hab⟩
  have hcast := congrArg (fun t : ℤ => (t : ZMod (p ^ m))) hab
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
    ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact isUnit_iff_exists_inv.mpr ⟨(a : ZMod (p ^ m)), by rw [mul_comm]; exact hcast⟩

private lemma isUnit_natCast_zmod_pow {p m : ℕ} (a : ℕ) (hp : p.Prime) (ha : ¬ p ∣ a) :
    IsUnit (a : ZMod (p ^ m)) := by
  have h : ¬ (p : ℤ) ∣ (a : ℤ) := fun hd => ha (Int.natCast_dvd_natCast.mp hd)
  simpa using isUnit_intCast_zmod_pow (m := m) hp h

private lemma w_zero_and_neg {W : ℤ → ℤ} (hW : IsNonsingularEDS W) :
    W 0 = 0 ∧ ∀ m : ℤ, W (-m) = -W m := by
  rcases hW with ⟨_, _, E, x, y, _, _, heval⟩
  constructor
  · have h0 : (W 0 : ℚ) = 0 := by
      rw [heval 0, WeierstrassCurve.ψ_zero, Polynomial.evalEval_zero]
    exact_mod_cast h0
  · intro m
    have hm : (W (-m) : ℚ) = -(W m : ℚ) := by
      rw [heval (-m), WeierstrassCurve.ψ_neg, Polynomial.evalEval_neg, ← heval m]
    exact_mod_cast hm

private lemma ward_rel3 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (a b c : ℤ) :
    W (a + b) * W (a - b) * W c ^ 2 =
      W (a + c) * W (a - c) * W b ^ 2 - W (b + c) * W (b - c) * W a ^ 2 := by
  have h := hw.1 a b c
  simp only [IsEllipticNet.rel, add_zero] at h
  linear_combination h

private lemma ward_rel1 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have h := ward_rel3 hw a b 1
  rw [h1, one_pow, mul_one] at h
  exact h

/-- Exact Ward invariant identity for all `n ≥ 2`. -/
private lemma eds_sum_identity {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h0 : W 0 = 0) (h1 : W 1 = 1) (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∀ n : ℕ, 2 ≤ n →
      W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
        W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) =
      (W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [h0, h1]
    ring
  | succ n hn ih =>
    let N : ℤ → ℤ := fun m =>
      W (m + 2) * W (m - 1) ^ 2 + W (m - 2) * W (m + 1) ^ 2 + W 2 ^ 2 * W m ^ 3
    have hrel_hi : W ((n : ℤ) + 3) * W ((n : ℤ) - 1) =
        W ((n : ℤ) + 2) * W (n : ℤ) * W 2 ^ 2 - W 3 * W ((n : ℤ) + 1) ^ 2 := by
      have h := ward_rel1 hw h1 ((n : ℤ) + 1) 2
      have h_a1 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have h_a2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have h_a3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have h_a4 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [h_a1, h_a2, h_a3, h_a4] at h
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hrel_lo : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := ward_rel1 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hstep : W ((n : ℤ) - 1) * N ((n : ℤ) + 1) = W ((n : ℤ) + 2) * N (n : ℤ) := by
      dsimp only [N]
      have h1' : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have h2' : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      have h3' : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have h4' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      rw [h1', h2', h3', h4']
      linear_combination W (n : ℤ) ^ 2 * hrel_hi - W ((n : ℤ) + 1) ^ 2 * hrel_lo
    have hwn1 : W ((n : ℤ) - 1) ≠ 0 := hnz ((n : ℤ) - 1) (by omega)
    have hmul : W ((n : ℤ) - 1) * (W 2 * W 3 * N ((n : ℤ) + 1)) =
        W ((n : ℤ) - 1) * ((W 4 + W 2 ^ 5) * W (n : ℤ) * W ((n : ℤ) + 1) * W ((n : ℤ) + 2)) := by
      calc W ((n : ℤ) - 1) * (W 2 * W 3 * N ((n : ℤ) + 1))
          = W 2 * W 3 * (W ((n : ℤ) - 1) * N ((n : ℤ) + 1)) := by ring
        _ = W ((n : ℤ) + 2) * (W 2 * W 3 * N (n : ℤ)) := by rw [hstep]; ring
        _ = W ((n : ℤ) + 2) * ((W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1)) := by
            rw [ih]
        _ = W ((n : ℤ) - 1) * ((W 4 + W 2 ^ 5) * W (n : ℤ) * W ((n : ℤ) + 1) * W ((n : ℤ) + 2)) := by
            ring
    have hres := mul_left_cancel₀ hwn1 hmul
    have hcast : ((↑(n + 1) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have h1' : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
    have h2' : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have h3' : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
    have h4' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    simpa only [N, h1', h2', h3', h4'] using hres

/-- Rank of apparition modulo a prime `p ∤ W 3`. -/
private lemma ward_rank_local {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    {p : ℕ} (hp : p.Prime) (h3 : ¬ p ∣ (W 3).natAbs)
    (ex : ∃ n : ℕ, 0 < n ∧ p ∣ (W n).natAbs) :
    ∃ r : ℕ, 2 ≤ r ∧ ∀ n : ℕ, 0 < n → (p ∣ (W n).natAbs ↔ r ∣ n) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let z : ℤ → ZMod p := fun i => (W i : ZMod p)
  have hzero (i : ℤ) : z i = 0 ↔ p ∣ (W i).natAbs := by
    change ((W i : ℤ) : ZMod p) = 0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have hz1 : z 1 = 1 := by simp [z, h1]
  have hz3 : z 3 ≠ 0 := fun e => h3 ((hzero 3).mp e)
  have hward (a b : ℤ) : z (a + b) * z (a - b) =
      z (a + 1) * z (a - 1) * z b ^ 2 - z (b + 1) * z (b - 1) * z a ^ 2 := by
    have h := ward_rel1 hw h1 a b
    simpa only [z, Int.cast_mul, Int.cast_sub, Int.cast_pow] using
      congrArg (fun t : ℤ => (t : ZMod p)) h
  let r := Nat.find ex
  have hfound : 0 < r ∧ p ∣ (W r).natAbs := Nat.find_spec ex
  have hzr : z (r : ℤ) = 0 := (hzero _).mpr hfound.2
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1] at hzr
    exact one_ne_zero (hz1.symm.trans hzr)
  have hlt_nz (j : ℕ) (hj : 0 < j) (hjr : j < r) : z (j : ℤ) ≠ 0 := fun e =>
    Nat.find_min ex hjr ⟨hj, (hzero _).mp e⟩
  have hzm : z ((r : ℤ) - 1) ≠ 0 := by
    have hcast : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [← hcast]
    exact hlt_nz (r - 1) (by omega) (by omega)
  have hzp : z ((r : ℤ) + 1) ≠ 0 := by
    intro h0
    have h := hward ((r : ℤ) - 1) 2
    have h1' : (r : ℤ) - 1 + 2 = (r : ℤ) + 1 := by ring
    have h2' : (r : ℤ) - 1 + 1 = (r : ℤ) := by ring
    rw [h1', h2', h0, hzr] at h
    norm_num [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, hz1] at h
    rcases h with h3' | hm'
    · exact hz3 h3'
    · exact hzm hm'
  have hadv (a : ℤ) (ha : z a ≠ 0) : z (a + (r : ℤ)) ≠ 0 := by
    intro h0
    have h := hward a (r : ℤ)
    rw [h0, hzr, zero_mul, zero_pow two_ne_zero, mul_zero, zero_sub] at h
    have hprod : z ((r : ℤ) + 1) * z ((r : ℤ) - 1) * z a ^ 2 = 0 := neg_eq_zero.mp h.symm
    exact mul_ne_zero (mul_ne_zero hzp hzm) (pow_ne_zero 2 ha) hprod
  have hprog (j : ℕ) (hj : 0 < j) (hjr : j < r) (k : ℕ) : z ((k * r + j : ℕ) : ℤ) ≠ 0 := by
    induction k with
    | zero => simpa using hlt_nz j hj hjr
    | succ k ih =>
      have hidx : ((k + 1) * r + j : ℕ) = (k * r + j) + r := by ring
      rw [hidx, Nat.cast_add]
      exact hadv _ ih
  refine ⟨r, hr2, fun n hn => ⟨fun hpn => ?_, fun hrn => ?_⟩⟩
  · by_contra hnd
    have hrem_pos : 0 < n % r := Nat.pos_of_ne_zero (fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0))
    have hrem_lt : n % r < r := Nat.mod_lt n (by omega)
    have hbad := hprog (n % r) hrem_pos hrem_lt (n / r)
    have hdiv : n / r * r + n % r = n := by rw [mul_comm, Nat.div_add_mod]
    rw [hdiv] at hbad
    exact hbad ((hzero _).mpr hpn)
  · have hZ : (r : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr hrn
    have hW := hw.2 _ _ hZ
    rw [← Int.natCast_dvd_natCast, Int.dvd_natAbs] at hfound ⊢
    exact dvd_trans hfound.2 hW

/-- Neighbor product formula `W (k * n + 1) * W (k * n - 1) = - qZ ^ (k ^ 2)` in `ZMod M`. -/
private lemma neighbor_product_mod {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h1 : W 1 = 1) (hneg : ∀ m : ℤ, W (-m) = -W m)
    {n M : ℕ} (hM_dvd_wn2 : (M : ℤ) ∣ W (n : ℤ) ^ 2)
    (hα_unit : IsUnit (W ((n : ℤ) + 1) : ZMod M))
    (hβ_unit : IsUnit (W ((n : ℤ) - 1) : ZMod M)) :
    ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) *
      (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) =
      - (-(W ((n : ℤ) + 1) : ZMod M) * (W ((n : ℤ) - 1) : ZMod M)) ^ (k ^ 2) := by
  let αZ : ZMod M := (W ((n : ℤ) + 1) : ZMod M)
  let βZ : ZMod M := (W ((n : ℤ) - 1) : ZMod M)
  let qZ : ZMod M := -(αZ * βZ)
  have hq_unit : IsUnit qZ := (hα_unit.mul hβ_unit).neg
  have hM_dvd_wn3 : ∀ k : ℕ, (M : ℤ) ∣ W ((k * n : ℕ) : ℤ) * W (n : ℤ) ^ 2 := fun k =>
    dvd_mul_of_dvd_right hM_dvd_wn2 _
  have hA : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) = αZ ^ k * qZ ^ (tri k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 => simp [tri_zero, h1]
      | 1 => simp [tri_one, αZ]
      | m + 2 =>
        have hrel := ward_rel1 hw h1 ((((m + 1) * n : ℕ) : ℤ) + 1) (n : ℤ)
        have ha1 : (((m + 1) * n : ℕ) : ℤ) + 1 + (n : ℤ) = (((m + 2) * n : ℕ) : ℤ) + 1 := by
          push_cast; ring
        have ha2 : (((m + 1) * n : ℕ) : ℤ) + 1 - (n : ℤ) = (((m * n : ℕ) : ℤ)) + 1 := by
          push_cast; ring
        have ha3 : (((m + 1) * n : ℕ) : ℤ) + 1 - 1 = (((m + 1) * n : ℕ) : ℤ) := by ring
        rw [ha1, ha2, ha3] at hrel
        have hzero_term : ((W ((((m + 1) * n : ℕ) : ℤ) + 1 + 1) *
            W (((m + 1) * n : ℕ) : ℤ) * W (n : ℤ) ^ 2 : ℤ) : ZMod M) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd, mul_assoc]
          exact dvd_mul_of_dvd_right (hM_dvd_wn3 (m + 1)) _
        have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hrel
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
        have hzero' : (W ((((m + 1) * n : ℕ) : ℤ) + 1 + 1) : ZMod M) *
            (W (((m + 1) * n : ℕ) : ℤ) : ZMod M) * (W (n : ℤ) : ZMod M) ^ 2 = 0 := by
          simpa only [Int.cast_mul, Int.cast_pow] using hzero_term
        rw [hzero', zero_sub] at hcast
        have hih1 := ih (m + 1) (by omega)
        have hih0 := ih m (by omega)
        rw [hih1, hih0] at hcast
        have hunit : IsUnit (αZ ^ m * qZ ^ (tri m)) := (hα_unit.pow m).mul (hq_unit.pow (tri m))
        have hts := tri_step (k := m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hts
        apply hunit.mul_right_cancel
        calc (W ((((m + 2) * n : ℕ) : ℤ) + 1) : ZMod M) * (αZ ^ m * qZ ^ (tri m))
            = - (αZ * βZ * (αZ ^ (m + 1) * qZ ^ (tri (m + 1))) ^ 2) := hcast
          _ = qZ * (αZ ^ (m + 1) * qZ ^ (tri (m + 1))) ^ 2 := by dsimp [qZ]; ring
          _ = αZ ^ (m + 2) * αZ ^ m * qZ ^ (2 * tri (m + 1) + 1) := by ring
          _ = αZ ^ (m + 2) * αZ ^ m * qZ ^ (tri (m + 2) + tri m) := by rw [← hts]
          _ = (αZ ^ (m + 2) * qZ ^ (tri (m + 2))) * (αZ ^ m * qZ ^ (tri m)) := by
              rw [pow_add]; ring
  have hB : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) = - ((-βZ) ^ k * qZ ^ (tri k)) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      match k with
      | 0 =>
        have hwm1 : W (-1) = -1 := by rw [hneg 1, h1]
        simp [tri_zero, hwm1]
      | 1 => simp [tri_one, βZ]
      | m + 2 =>
        have hrel := ward_rel1 hw h1 ((((m + 1) * n : ℕ) : ℤ) - 1) (n : ℤ)
        have ha1 : (((m + 1) * n : ℕ) : ℤ) - 1 + (n : ℤ) = (((m + 2) * n : ℕ) : ℤ) - 1 := by
          push_cast; ring
        have ha2 : (((m + 1) * n : ℕ) : ℤ) - 1 - (n : ℤ) = (((m * n : ℕ) : ℤ)) - 1 := by
          push_cast; ring
        have ha3 : (((m + 1) * n : ℕ) : ℤ) - 1 + 1 = (((m + 1) * n : ℕ) : ℤ) := by ring
        rw [ha1, ha2, ha3] at hrel
        have hzero_term : ((W (((m + 1) * n : ℕ) : ℤ) *
            W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * W (n : ℤ) ^ 2 : ℤ) : ZMod M) = 0 := by
          rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
          have : W (((m + 1) * n : ℕ) : ℤ) * W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * W (n : ℤ) ^ 2 =
              W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) * (W (((m + 1) * n : ℕ) : ℤ) * W (n : ℤ) ^ 2) := by
            ring
          rw [this]
          exact dvd_mul_of_dvd_right (hM_dvd_wn3 (m + 1)) _
        have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hrel
        simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
        have hzero' : (W (((m + 1) * n : ℕ) : ℤ) : ZMod M) *
            (W ((((m + 1) * n : ℕ) : ℤ) - 1 - 1) : ZMod M) * (W (n : ℤ) : ZMod M) ^ 2 = 0 := by
          simpa only [Int.cast_mul, Int.cast_pow] using hzero_term
        rw [hzero', zero_sub] at hcast
        have hih1 := ih (m + 1) (by omega)
        have hih0 := ih m (by omega)
        rw [hih1, hih0] at hcast
        have hunit : IsUnit (- ((-βZ) ^ m * qZ ^ (tri m))) :=
          ((hβ_unit.neg.pow m).mul (hq_unit.pow (tri m))).neg
        have hts := tri_step (k := m + 1) (by omega)
        simp only [Nat.add_sub_cancel] at hts
        apply hunit.mul_right_cancel
        calc (W ((((m + 2) * n : ℕ) : ℤ) - 1) : ZMod M) * (- ((-βZ) ^ m * qZ ^ (tri m)))
            = - (αZ * βZ * (- ((-βZ) ^ (m + 1) * qZ ^ (tri (m + 1)))) ^ 2) := hcast
          _ = qZ * ((-βZ) ^ (m + 1) * qZ ^ (tri (m + 1))) ^ 2 := by dsimp [qZ]; ring
          _ = (-βZ) ^ (m + 2) * (-βZ) ^ m * qZ ^ (2 * tri (m + 1) + 1) := by ring
          _ = (-βZ) ^ (m + 2) * (-βZ) ^ m * qZ ^ (tri (m + 2) + tri m) := by rw [← hts]
          _ = (- ((-βZ) ^ (m + 2) * qZ ^ (tri (m + 2)))) * (- ((-βZ) ^ m * qZ ^ (tri m))) := by
              rw [pow_add]; ring
  intro k
  rw [hA k, hB k]
  have hq_exp : k + 2 * tri k = k ^ 2 := add_two_mul_tri k
  have hneg_q : -αZ * βZ = qZ := by dsimp [qZ]; ring
  rw [hneg_q]
  calc (αZ ^ k * qZ ^ (tri k)) * (- ((-βZ) ^ k * qZ ^ (tri k)))
      = - ((αZ * (-βZ)) ^ k * qZ ^ (2 * tri k)) := by rw [mul_pow]; ring
    _ = - (qZ ^ k * qZ ^ (2 * tri k)) := by
        have : αZ * (-βZ) = qZ := by dsimp [qZ]; ring
        rw [this]
    _ = - qZ ^ (k + 2 * tri k) := by rw [← pow_add]
    _ = - qZ ^ (k ^ 2) := by rw [hq_exp]

/-- Master congruence `(u k : ZMod (p ^ m)) = cZ ^ (k^2 - 1) * k` for all `k ≥ 1`. -/
private lemma u_zmod_formula {p m : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (u : ℕ → ℤ) (cZ : ZMod (p ^ m))
    (hc_unit : IsUnit cZ) (h2_unit : IsUnit (2 : ZMod (p ^ m)))
    (hu1 : u 1 = 1) (hu2_val : ((u 2 : ℤ) : ZMod (p ^ m)) = cZ ^ 3 * 2)
    (hstep1 : ∀ j : ℕ, 1 ≤ j →
      ((u (j + 1) : ℤ) : ZMod (p ^ m)) * ((u (j - 1) : ℤ) : ZMod (p ^ m)) =
        - (cZ ^ 2) ^ (j ^ 2) + cZ ^ 2 * ((u j : ℤ) : ZMod (p ^ m)) ^ 2)
    (hstep2 : ∀ j : ℕ, 2 ≤ j →
      ((u (j + 2) : ℤ) : ZMod (p ^ m)) * ((u (j - 2) : ℤ) : ZMod (p ^ m)) =
        ((u (j + 1) : ℤ) : ZMod (p ^ m)) * ((u (j - 1) : ℤ) : ZMod (p ^ m)) *
          ((u 2 : ℤ) : ZMod (p ^ m)) ^ 2 -
        ((u 3 : ℤ) : ZMod (p ^ m)) * ((u j : ℤ) : ZMod (p ^ m)) ^ 2) :
    ∀ k : ℕ, 1 ≤ k → ((u k : ℤ) : ZMod (p ^ m)) = cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    by_cases hk1 : k = 1
    · subst hk1; simp [hu1]
    by_cases hk2 : k = 2
    · subst hk2; simpa using hu2_val
    by_cases hk3 : k = 3
    · subst hk3
      have hs := hstep1 2 (by decide)
      rw [show (2 : ℕ) + 1 = 3 by rfl, show (2 : ℕ) - 1 = 1 by rfl,
        hu1, Int.cast_one, mul_one, hu2_val] at hs
      rw [hs]
      norm_num
      ring
    by_cases hk4 : k = 4
    · subst hk4
      have hs := hstep1 3 (by decide)
      rw [show (3 : ℕ) + 1 = 4 by rfl, show (3 : ℕ) - 1 = 2 by rfl] at hs
      have h3v := ih 3 (by omega) (by omega)
      rw [h3v, hu2_val] at hs
      have hu2_u : IsUnit (cZ ^ 3 * (2 : ZMod (p ^ m))) := (hc_unit.pow 3).mul h2_unit
      apply hu2_u.mul_right_cancel
      rw [hs]
      norm_num
      ring
    have hk5 : 5 ≤ k := by omega
    by_cases hdiv : p ∣ (k - 2)
    · -- Step-2 recurrence: `p ∤ (k - 4)` since `p ≥ 5`
      have hnd4 : ¬ p ∣ (k - 4) := by
        intro hd4
        have hsub : p ∣ (k - 2) - (k - 4) := nat_dvd_sub_of_dvd hdiv hd4
        have heq : (k - 2) - (k - 4) = 2 := by omega
        rw [heq] at hsub
        have := Nat.le_of_dvd (by decide : 0 < 2) hsub
        omega
      have hs := hstep2 (k - 2) (by omega)
      have he1' : k - 2 + 2 = k := by omega
      have he2' : k - 2 - 2 = k - 4 := by omega
      have he3' : k - 2 + 1 = k - 1 := by omega
      have he4' : k - 2 - 1 = k - 3 := by omega
      rw [he1', he2', he3', he4'] at hs
      rw [ih (k - 4) (by omega) (by omega), ih (k - 1) (by omega) (by omega),
          ih (k - 3) (by omega) (by omega), ih (k - 2) (by omega) (by omega),
          ih 2 (by omega) (by omega), ih 3 (by omega) (by omega)] at hs
      have hunit4 : IsUnit (cZ ^ ((k - 4) ^ 2 - 1) * ((k - 4 : ℕ) : ZMod (p ^ m))) :=
        (hc_unit.pow _).mul (isUnit_natCast_zmod_pow (m := m) (k - 4) hp hnd4)
      have hcast_k1 : ((k - 1 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k2 : ((k - 2 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k3 : ((k - 3 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 3 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k4 : ((k - 4 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 4 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hexpA := exp_step2_A hk5
      have hexpB := exp_step2_B hk5
      apply hunit4.mul_right_cancel
      rw [hs, hcast_k1, hcast_k2, hcast_k3, hcast_k4]
      calc (cZ ^ ((k - 1) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 1)) *
            (cZ ^ ((k - 3) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 3)) *
            (cZ ^ (2 ^ 2 - 1) * (2 : ZMod (p ^ m))) ^ 2 -
            (cZ ^ (3 ^ 2 - 1) * (3 : ZMod (p ^ m))) *
            (cZ ^ ((k - 2) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 2)) ^ 2
          = cZ ^ (((k - 1) ^ 2 - 1) + ((k - 3) ^ 2 - 1) + 2 * (2 ^ 2 - 1)) *
              (4 * ((k : ZMod (p ^ m)) - 1) * ((k : ZMod (p ^ m)) - 3)) -
            cZ ^ ((3 ^ 2 - 1) + 2 * ((k - 2) ^ 2 - 1)) *
              (3 * ((k : ZMod (p ^ m)) - 2) ^ 2) := by
              simp only [mul_pow, ← pow_mul, ← pow_add]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 4) ^ 2 - 1)) *
              (4 * ((k : ZMod (p ^ m)) - 1) * ((k : ZMod (p ^ m)) - 3) -
                3 * ((k : ZMod (p ^ m)) - 2) ^ 2) := by
              rw [hexpA, hexpB]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 4) ^ 2 - 1)) *
              ((k : ZMod (p ^ m)) * ((k : ZMod (p ^ m)) - 4)) := by
              ring
        _ = (cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m))) *
              (cZ ^ ((k - 4) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 4)) := by
              rw [pow_add]; ring
    · -- Step-1 recurrence: `p ∤ (k - 2)`
      have hs := hstep1 (k - 1) (by omega)
      have he1' : k - 1 + 1 = k := by omega
      have he2' : k - 1 - 1 = k - 2 := by omega
      rw [he1', he2'] at hs
      rw [ih (k - 2) (by omega) (by omega), ih (k - 1) (by omega) (by omega)] at hs
      have hunit2 : IsUnit (cZ ^ ((k - 2) ^ 2 - 1) * ((k - 2 : ℕ) : ZMod (p ^ m))) :=
        (hc_unit.pow _).mul (isUnit_natCast_zmod_pow (m := m) (k - 2) hp hdiv)
      have hcast_k1 : ((k - 1 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hcast_k2 : ((k - 2 : ℕ) : ZMod (p ^ m)) = (k : ZMod (p ^ m)) - 2 := by
        rw [Nat.cast_sub (by omega)]; simp
      have hexp := exp_step1_A hk5
      have hexp2 := exp_step1_B hk5
      apply hunit2.mul_right_cancel
      rw [hs, hcast_k1, hcast_k2]
      calc - (cZ ^ 2) ^ ((k - 1) ^ 2) +
            cZ ^ 2 * (cZ ^ ((k - 1) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 1)) ^ 2
          = - cZ ^ (2 * (k - 1) ^ 2) +
              cZ ^ (2 + 2 * ((k - 1) ^ 2 - 1)) * ((k : ZMod (p ^ m)) - 1) ^ 2 := by
              rw [← pow_mul, mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
              ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 2) ^ 2 - 1)) * (((k : ZMod (p ^ m)) - 1) ^ 2 - 1) := by
              rw [hexp, hexp2]; ring
        _ = cZ ^ ((k ^ 2 - 1) + ((k - 2) ^ 2 - 1)) *
              ((k : ZMod (p ^ m)) * ((k : ZMod (p ^ m)) - 2)) := by
              ring
        _ = (cZ ^ (k ^ 2 - 1) * (k : ZMod (p ^ m))) *
              (cZ ^ ((k - 2) ^ 2 - 1) * ((k : ZMod (p ^ m)) - 2)) := by
              rw [pow_add]; ring

/-- Core local valuation law: for `p ∤ 2 * 3 * W 2 * W 3` and `p ∣ |W n|`,
we have `v_p(W (n * k)) = v_p(W n)` for `p.Coprime k` and `v_p(W (n * p)) = v_p(W n) + 1`. -/
private lemma valuation_lift_core {W : ℤ → ℤ} (hW : IsNonsingularEDS W)
    (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (h2 : ¬ p ∣ (W 2).natAbs) (h3 : ¬ p ∣ (W 3).natAbs)
    {n : ℕ} (hn : 0 < n) (hpn : p ∣ (W n).natAbs) :
    (∀ k : ℕ, 0 < k → p.Coprime k →
      (W ((n * k : ℕ) : ℤ)).natAbs.factorization p = (W (n : ℤ)).natAbs.factorization p) ∧
    (W ((n * p : ℕ) : ℤ)).natAbs.factorization p = (W (n : ℤ)).natAbs.factorization p + 1 := by
  have hw : IsEllipticDvdSequence W := hW.1
  have h1 : W 1 = 1 := hW.2.1
  obtain ⟨h0, hneg⟩ := w_zero_and_neg hW
  obtain ⟨r, hr2, hrank⟩ := ward_rank_local hw h1 hp h3 ⟨n, hn, hpn⟩
  have hrn : r ∣ n := (hrank n hn).mp hpn
  have hn2 : 2 ≤ n := le_trans hr2 (Nat.le_of_dvd hn hrn)
  have hwn_ne : W (n : ℤ) ≠ 0 := hnz (n : ℤ) (by omega)
  have hwn_abs_ne : (W (n : ℤ)).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hwn_ne
  set e : ℕ := (W (n : ℤ)).natAbs.factorization p
  have he1 : 1 ≤ e := by
    have hpos : 0 < (W (n : ℤ)).natAbs.factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hwn_abs_ne hpn
    omega
  set M : ℕ := p ^ (2 * e)
  have hpe_dvd_nat : p ^ e ∣ (W (n : ℤ)).natAbs := Nat.ordProj_dvd _ p
  have hpe_dvd : ((p : ℤ) ^ e) ∣ W (n : ℤ) := by
    have h : ((p ^ e : ℕ) : ℤ) ∣ W (n : ℤ) := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hpe_dvd_nat)
    simpa using h
  have hM_dvd_wn2 : (M : ℤ) ∣ W (n : ℤ) ^ 2 := by
    rcases hpe_dvd with ⟨t, ht⟩
    refine ⟨t ^ 2, ?_⟩
    rw [ht]
    simp only [M, Nat.cast_pow]
    rw [pow_mul]
    ring
  -- `W (n + 1)` and `W (n - 1)` are not divisible by `p`
  have hnd_np1 : ¬ (p : ℤ) ∣ W ((n : ℤ) + 1) := by
    intro hd
    have hpn1 : p ∣ (W ((n + 1 : ℕ) : ℤ)).natAbs := by
      have : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
      rw [this]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hr1 : r ∣ n + 1 := (hrank (n + 1) (by omega)).mp hpn1
    have h1r : r ∣ 1 := by
      have := nat_dvd_sub_of_dvd hr1 hrn
      simpa using this
    have := Nat.le_of_dvd one_pos h1r
    omega
  have hnd_nm1 : ¬ (p : ℤ) ∣ W ((n : ℤ) - 1) := by
    intro hd
    have hcast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
    have hpn1 : p ∣ (W ((n - 1 : ℕ) : ℤ)).natAbs := by
      rw [hcast]
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd)
    have hr1 : r ∣ n - 1 := (hrank (n - 1) (by omega)).mp hpn1
    have h1r : r ∣ 1 := by
      have := nat_dvd_sub_of_dvd hrn hr1
      have heq : n - (n - 1) = 1 := by omega
      rwa [heq] at this
    have := Nat.le_of_dvd one_pos h1r
    omega
  have hnd_w2 : ¬ (p : ℤ) ∣ W 2 := fun hd => h2 (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  have hnd_w3 : ¬ (p : ℤ) ∣ W 3 := fun hd => h3 (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hd))
  -- Define integer quotients `u k = W (k * n) / W n`
  let u : ℕ → ℤ := fun k => W ((k * n : ℕ) : ℤ) / W (n : ℤ)
  have hu_mul : ∀ k : ℕ, W ((k * n : ℕ) : ℤ) = W (n : ℤ) * u k := by
    intro k
    have hdvd : W (n : ℤ) ∣ W ((k * n : ℕ) : ℤ) :=
      hw.2 (n : ℤ) ((k * n : ℕ) : ℤ) ⟨(k : ℤ), by push_cast; ring⟩
    exact (Int.mul_ediv_cancel' hdvd).symm
  have hu1 : u 1 = 1 := by
    dsimp [u]
    rw [one_mul, Int.ediv_self hwn_ne]
  -- Unit elements in `ZMod M`
  let αZ : ZMod M := (W ((n : ℤ) + 1) : ZMod M)
  let βZ : ZMod M := (W ((n : ℤ) - 1) : ZMod M)
  let qZ : ZMod M := -(αZ * βZ)
  have hα_unit : IsUnit αZ := isUnit_intCast_zmod_pow (m := 2 * e) hp hnd_np1
  have hβ_unit : IsUnit βZ := isUnit_intCast_zmod_pow (m := 2 * e) hp hnd_nm1
  have hq_unit : IsUnit qZ := (hα_unit.mul hβ_unit).neg
  have h2_ndvd : ¬ p ∣ 2 := fun hd => by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have h2_unit : IsUnit (2 : ZMod M) := by
    simpa using isUnit_natCast_zmod_pow (m := 2 * e) 2 hp h2_ndvd
  have hw2_unit : IsUnit (W 2 : ZMod M) := isUnit_intCast_zmod_pow (m := 2 * e) hp hnd_w2
  -- Prove `W 2 * u 2 = W (n + 2) * W (n - 1)^2 - W (n - 2) * W (n + 1)^2`
  have hw2_u2 : W 2 * u 2 =
      W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 - W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 := by
    have h := ward_rel1 hw h1 ((n : ℤ) + 1) ((n : ℤ) - 1)
    have hadd : (n : ℤ) + 1 + ((n : ℤ) - 1) = ((2 * n : ℕ) : ℤ) := by push_cast; ring
    have hsub : (n : ℤ) + 1 - ((n : ℤ) - 1) = 2 := by ring
    have h_a1 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    have h_a2 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have h_b1 : (n : ℤ) - 1 + 1 = (n : ℤ) := by ring
    have h_b2 : (n : ℤ) - 1 - 1 = (n : ℤ) - 2 := by ring
    rw [hadd, hsub, h_a1, h_a2, h_b1, h_b2, hu_mul 2] at h
    apply mul_left_cancel₀ hwn_ne
    linear_combination h
  -- Prove `(u 2 : ZMod M) ^ 2 = 4 * qZ ^ 3`
  have hu2_sq : ((u 2 : ℤ) : ZMod M) ^ 2 = 4 * qZ ^ 3 := by
    have hsum_id := eds_sum_identity hw h0 h1 hnz n hn2
    have hpe_sum : ((p : ℤ) ^ e) ∣
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) := by
      have hdvd_rhs : ((p : ℤ) ^ e) ∣
          W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
            W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) := by
        rw [hsum_id]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpe_dvd _) _
      have hcop23 : IsCoprime (W 2 * W 3) ((p : ℤ) ^ e) := by
        have hnd23 : ¬ (p : ℤ) ∣ W 2 * W 3 := fun hd => by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hpZ.dvd_or_dvd hd with h | h
          · exact hnd_w2 h
          · exact hnd_w3 h
        have hcop_p : Nat.Coprime (W 2 * W 3).natAbs p :=
          (hp.coprime_iff_not_dvd.mpr (fun hd =>
            hnd23 (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))).symm
        rw [Int.isCoprime_iff_gcd_eq_one]
        simpa [Int.gcd] using hcop_p.pow_right e
      have hdvd_tot : ((p : ℤ) ^ e) ∣
          (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
            W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) :=
        hcop23.symm.dvd_of_dvd_mul_left hdvd_rhs
      have hdvd_cube : ((p : ℤ) ^ e) ∣ W 2 ^ 2 * W (n : ℤ) ^ 3 :=
        dvd_mul_of_dvd_right (dvd_pow hpe_dvd (by decide : 3 ≠ 0)) _
      exact (dvd_add_left hdvd_cube).mp hdvd_tot
    have hM_sum_sq : (M : ℤ) ∣
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) ^ 2 := by
      rcases hpe_sum with ⟨t, ht⟩
      refine ⟨t ^ 2, ?_⟩
      rw [ht]
      simp only [M, Nat.cast_pow]
      rw [pow_mul]
      ring
    have hrel_n2 : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := ward_rel1 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hdiff_id : W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) =
        (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 + W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2) ^ 2 +
        4 * W 3 * (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) ^ 2 * W (n : ℤ) ^ 2 := by
      linear_combination
        (W 2 * u 2 + (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 - W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2)) * hw2_u2 -
        4 * W ((n : ℤ) + 1) ^ 2 * W ((n : ℤ) - 1) ^ 2 * hrel_n2
    have hM_dvd_lhs : (M : ℤ) ∣
        W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) := by
      rw [hdiff_id]
      exact dvd_add hM_sum_sq (dvd_mul_of_dvd_right hM_dvd_wn2 _)
    have hcast0 : ((W 2 ^ 2 * (u 2 ^ 2 - 4 * (-(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))) ^ 3) : ℤ) : ZMod M) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hM_dvd_lhs
    push_cast at hcast0
    change (W 2 : ZMod M) ^ 2 * (((u 2 : ℤ) : ZMod M) ^ 2 - 4 * qZ ^ 3) = 0 at hcast0
    have hsub0 : ((u 2 : ℤ) : ZMod M) ^ 2 - 4 * qZ ^ 3 = 0 :=
      (hw2_unit.pow 2).mul_left_cancel (by rw [mul_zero]; exact hcast0)
    exact sub_eq_zero.mp hsub0
  -- Construct the unit `cZ` in `ZMod M` with `cZ^2 = qZ` and `(u 2 : ZMod M) = cZ^3 * 2`
  obtain ⟨u2q, hu2q⟩ := (h2_unit.mul hq_unit).exists_right_inv
  let cZ : ZMod M := ((u 2 : ℤ) : ZMod M) * u2q
  have hc_mul : 2 * qZ * cZ = ((u 2 : ℤ) : ZMod M) := by
    calc 2 * qZ * cZ = ((u 2 : ℤ) : ZMod M) * (2 * qZ * u2q) := by dsimp [cZ]; ring
      _ = ((u 2 : ℤ) : ZMod M) := by rw [hu2q, mul_one]
  have hc_sq : cZ ^ 2 = qZ := by
    have h4q : (2 * qZ) ^ 2 * cZ ^ 2 = (2 * qZ) ^ 2 * qZ := by
      calc (2 * qZ) ^ 2 * cZ ^ 2 = (2 * qZ * cZ) ^ 2 := by ring
        _ = ((u 2 : ℤ) : ZMod M) ^ 2 := by rw [hc_mul]
        _ = 4 * qZ ^ 3 := hu2_sq
        _ = (2 * qZ) ^ 2 * qZ := by ring
    exact ((h2_unit.mul hq_unit).pow 2).mul_left_cancel h4q
  have hc_unit : IsUnit cZ := by
    rcases hq_unit with ⟨qu, hqu⟩
    refine isUnit_iff_exists_inv.mpr ⟨cZ * (qu⁻¹ : (ZMod M)ˣ), ?_⟩
    calc cZ * (cZ * (qu⁻¹ : (ZMod M)ˣ)) = cZ ^ 2 * (qu⁻¹ : (ZMod M)ˣ) := by ring
      _ = (qu : ZMod M) * (qu⁻¹ : (ZMod M)ˣ) := by rw [hc_sq, hqu]
      _ = 1 := Units.mul_inv qu
  have hu2_val : ((u 2 : ℤ) : ZMod M) = cZ ^ 3 * 2 := by
    calc ((u 2 : ℤ) : ZMod M) = 2 * qZ * cZ := hc_mul.symm
      _ = 2 * cZ ^ 2 * cZ := by rw [hc_sq]
      _ = cZ ^ 3 * 2 := by ring
  -- Neighbor product mod `M`
  have hAB : ∀ k : ℕ, (W (((k * n : ℕ) : ℤ) + 1) : ZMod M) *
      (W (((k * n : ℕ) : ℤ) - 1) : ZMod M) = - qZ ^ (k ^ 2) := by
    intro k
    have h := neighbor_product_mod hw h1 hneg hM_dvd_wn2 hα_unit hβ_unit k
    have hneg_q : -αZ * βZ = qZ := by dsimp [qZ]; ring
    simpa only [αZ, βZ, hneg_q] using h
  -- Exact recurrences for `u` mod `M`
  have hu_step1 : ∀ m : ℕ, 1 ≤ m →
      ((u (m + 1) : ℤ) : ZMod M) * ((u (m - 1) : ℤ) : ZMod M) =
        - (cZ ^ 2) ^ (m ^ 2) + cZ ^ 2 * ((u m : ℤ) : ZMod M) ^ 2 := by
    intro m hm
    have h := ward_rel1 hw h1 ((m * n : ℕ) : ℤ) (n : ℤ)
    have h1' : ((m * n : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n : ℕ) : ℤ) := by push_cast; ring
    have h2' : ((m * n : ℕ) : ℤ) - (n : ℤ) = (((m - 1) * n : ℕ) : ℤ) := by
      have : (m - 1) * n + n = m * n := by
        cases m with
        | zero => omega
        | succ t => simp [Nat.add_mul]
      omega
    rw [h1', h2', hu_mul (m + 1), hu_mul (m - 1), hu_mul m] at h
    have hint : u (m + 1) * u (m - 1) =
        W (((m * n : ℕ) : ℤ) + 1) * W (((m * n : ℕ) : ℤ) - 1) -
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * u m ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 2 hwn_ne)
      linear_combination h
    have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hint
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow] at hcast
    rw [hcast, hAB m, hc_sq]
    change - qZ ^ (m ^ 2) - αZ * βZ * ((u m : ℤ) : ZMod M) ^ 2 = _
    dsimp [qZ]
    ring
  have hu_step2 : ∀ m : ℕ, 2 ≤ m →
      ((u (m + 2) : ℤ) : ZMod M) * ((u (m - 2) : ℤ) : ZMod M) =
        ((u (m + 1) : ℤ) : ZMod M) * ((u (m - 1) : ℤ) : ZMod M) * ((u 2 : ℤ) : ZMod M) ^ 2 -
        ((u 3 : ℤ) : ZMod M) * ((u m : ℤ) : ZMod M) ^ 2 := by
    intro m hm
    have h := ward_rel3 hw ((m * n : ℕ) : ℤ) ((2 * n : ℕ) : ℤ) (n : ℤ)
    have h1' : ((m * n : ℕ) : ℤ) + ((2 * n : ℕ) : ℤ) = (((m + 2) * n : ℕ) : ℤ) := by
      push_cast; ring
    have h2' : ((m * n : ℕ) : ℤ) - ((2 * n : ℕ) : ℤ) = (((m - 2) * n : ℕ) : ℤ) := by
      have : (m - 2) * n + 2 * n = m * n := by
        have := Nat.sub_add_cancel hm
        calc (m - 2) * n + 2 * n = (m - 2 + 2) * n := by rw [Nat.add_mul]
          _ = m * n := by rw [this]
      omega
    have h3' : ((m * n : ℕ) : ℤ) + (n : ℤ) = (((m + 1) * n : ℕ) : ℤ) := by push_cast; ring
    have h4' : ((m * n : ℕ) : ℤ) - (n : ℤ) = (((m - 1) * n : ℕ) : ℤ) := by
      have : (m - 1) * n + n = m * n := by
        have := Nat.sub_add_cancel (by omega : 1 ≤ m)
        calc (m - 1) * n + n = (m - 1 + 1) * n := by rw [Nat.add_mul, one_mul]
          _ = m * n := by rw [this]
      omega
    have h5' : ((2 * n : ℕ) : ℤ) + (n : ℤ) = (((3 * n : ℕ) : ℤ)) := by push_cast; ring
    have h6' : ((2 * n : ℕ) : ℤ) - (n : ℤ) = (n : ℤ) := by push_cast; ring
    rw [h1', h2', h3', h4', h5', h6', hu_mul (m + 2), hu_mul (m - 2), hu_mul (m + 1),
      hu_mul (m - 1), hu_mul 2, hu_mul 3, hu_mul m] at h
    have hint : u (m + 2) * u (m - 2) =
        u (m + 1) * u (m - 1) * u 2 ^ 2 - u 3 * u m ^ 2 := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hwn_ne)
      linear_combination h
    have hcast := congrArg (fun t : ℤ => (t : ZMod M)) hint
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_pow] using hcast
  -- Master formula: `(u k : ZMod M) = cZ ^ (k^2 - 1) * k` for all `k ≥ 1`
  have hu_formula : ∀ k : ℕ, 1 ≤ k → ((u k : ℤ) : ZMod M) = cZ ^ (k ^ 2 - 1) * (k : ZMod M) :=
    u_zmod_formula (m := 2 * e) hp hp5 u cZ hc_unit h2_unit hu1 hu2_val hu_step1 hu_step2
  -- Helper: factorization of `|W (n * k)| = factorization |W n| + factorization |u k|`
  have hfac_split : ∀ k : ℕ, 0 < k →
      (W ((n * k : ℕ) : ℤ)).natAbs.factorization p =
        (W (n : ℤ)).natAbs.factorization p + (u k).natAbs.factorization p := by
    intro k hk
    have hmul_eq : W ((n * k : ℕ) : ℤ) = W (n : ℤ) * u k := by
      rw [Nat.mul_comm]; exact hu_mul k
    have hwnk_ne : W ((n * k : ℕ) : ℤ) ≠ 0 := hnz _ (by exact_mod_cast (Nat.mul_pos hn hk).ne')
    have huk_ne : (u k).natAbs ≠ 0 := by
      intro h0
      apply hwnk_ne
      rw [hmul_eq, Int.natAbs_eq_zero.mp h0, mul_zero]
    rw [hmul_eq, Int.natAbs_mul, Nat.factorization_mul hwn_abs_ne huk_ne, Finsupp.add_apply]
  -- Deduce both parts
  constructor
  · intro k hk hcop
    rw [hfac_split k hk]
    have hnd_k : ¬ p ∣ k := fun hd => by
      have := Nat.dvd_gcd dvd_rfl hd
      rw [hcop.gcd_eq_one] at this
      exact hp.ne_one (Nat.eq_one_of_dvd_one this)
    have hu_unit : IsUnit ((u k : ℤ) : ZMod M) := by
      rw [hu_formula k hk]
      exact (hc_unit.pow _).mul (isUnit_natCast_zmod_pow (m := 2 * e) k hp hnd_k)
    have hnd_uk : ¬ p ∣ (u k).natAbs := by
      intro hd
      have hdZ : (p : ℤ) ∣ u k := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have hM_div : p ∣ M := dvd_pow_self p (by omega : 2 * e ≠ 0)
      have hf : ZMod.castHom hM_div (ZMod p) ((u k : ℤ) : ZMod M) = 0 := by
        rw [map_intCast]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdZ
      have hu_p : IsUnit (ZMod.castHom hM_div (ZMod p) ((u k : ℤ) : ZMod M)) :=
        hu_unit.map (ZMod.castHom hM_div (ZMod p))
      rw [hf] at hu_p
      have : NeZero p := ⟨hp.ne_zero⟩
      have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
      exact not_isUnit_zero hu_p
    rw [Nat.factorization_eq_zero_of_not_dvd hnd_uk, add_zero]
  · rw [hfac_split p hp.pos]
    have hup : ((u p : ℤ) : ZMod M) = cZ ^ (p ^ 2 - 1) * (p : ZMod M) := hu_formula p hp.pos
    have hp2_dvd_M : p ^ 2 ∣ M := Nat.pow_dvd_pow p (by omega : 2 ≤ 2 * e)
    have hup_p2 : ((u p : ℤ) : ZMod (p ^ 2)) =
        (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2)) (cZ ^ (p ^ 2 - 1))) * (p : ZMod (p ^ 2)) := by
      have h := congrArg (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2))) hup
      simpa [map_mul, map_intCast, map_natCast] using h
    have hp_dvd_up : p ∣ (u p).natAbs := by
      have hp_dvd_M : p ∣ M := dvd_pow_self p (by omega : 2 * e ≠ 0)
      have h := congrArg (ZMod.castHom hp_dvd_M (ZMod p)) hup
      simp only [map_mul, map_intCast, map_natCast, ZMod.natCast_self, mul_zero] at h
      exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h))
    have hp2_ndvd_up : ¬ p ^ 2 ∣ (u p).natAbs := by
      intro hd
      have hdZ : ((p ^ 2 : ℕ) : ℤ) ∣ u p := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)
      have h0 : ((u p : ℤ) : ZMod (p ^ 2)) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdZ
      rw [h0] at hup_p2
      have hcu : IsUnit (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2)) (cZ ^ (p ^ 2 - 1))) :=
        (hc_unit.pow _).map (ZMod.castHom hp2_dvd_M (ZMod (p ^ 2)))
      have hp0 : (p : ZMod (p ^ 2)) = 0 :=
        hcu.mul_left_cancel (by rw [mul_zero]; exact hup_p2.symm)
      have hdvd : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hp0
      have hle : p ^ 2 ≤ p := Nat.le_of_dvd hp.pos hdvd
      nlinarith [hp.two_le]
    have hup_ne : (u p).natAbs ≠ 0 := by
      intro h0
      apply hp2_ndvd_up
      rw [h0]; exact dvd_zero _
    have hge1 : 1 ≤ (u p).natAbs.factorization p := by
      have := Nat.Prime.factorization_pos_of_dvd hp hup_ne hp_dvd_up
      omega
    have hlt2 : (u p).natAbs.factorization p < 2 := by
      by_contra hge2
      push Not at hge2
      exact hp2_ndvd_up (dvd_trans (Nat.pow_dvd_pow p hge2) (Nat.ordProj_dvd _ p))
    have hfac1 : (u p).natAbs.factorization p = 1 := by omega
    rw [hfac1]

end OMA.EDSR1H1

theorem solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1.H1 := by
  classical
  intro W hW hnz
  refine ⟨({2, 3} : Finset ℕ) ∪ (W 2).natAbs.primeFactors ∪ (W 3).natAbs.primeFactors, ?_⟩
  intro p hp hprime hex
  have hnot2 : p ≠ 2 := fun h => hp (by simp [h])
  have hnot3 : p ≠ 3 := fun h => hp (by simp [h])
  have hp5 : 5 ≤ p := by
    have h2 := hprime.two_le
    by_contra hlt
    interval_cases p
    · exact hnot2 rfl
    · exact hnot3 rfl
    · exact absurd hprime (by decide)
  have hw2_ne : (W 2).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 2 (by decide))
  have hw3_ne : (W 3).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hnz 3 (by decide))
  have hnd2 : ¬ p ∣ (W 2).natAbs := fun hd =>
    hp (Finset.mem_union_left _ (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hd, hw2_ne⟩)))
  have hnd3 : ¬ p ∣ (W 3).natAbs := fun hd =>
    hp (Finset.mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hprime, hd, hw3_ne⟩))
  obtain ⟨r, hr2, hrank⟩ := OMA.EDSR1H1.ward_rank_local hW.1 hW.2.1 hprime hnd3 hex
  have hr_pos : 0 < r := by omega
  refine ⟨r, hr_pos, hrank, ?_⟩
  have hpowLift : ∀ t : ℕ,
      (W ((r * p ^ t : ℕ) : ℤ)).natAbs.factorization p =
        (W (r : ℤ)).natAbs.factorization p + t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpos : 0 < r * p ^ t := Nat.mul_pos hr_pos (pow_pos hprime.pos t)
      have hdiv : p ∣ (W ((r * p ^ t : ℕ) : ℤ)).natAbs := (hrank _ hpos).mpr (dvd_mul_right r _)
      have hstep := (OMA.EDSR1H1.valuation_lift_core hW hnz hprime hp5 hnd2 hnd3 hpos hdiv).2
      rw [pow_succ, ← Nat.mul_assoc, hstep, ih, Nat.add_assoc]
  intro k hk
  let t := k.factorization p
  let c := ordCompl[p] k
  have hdecomp : p ^ t * c = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hpos : 0 < r * p ^ t := Nat.mul_pos hr_pos (pow_pos hprime.pos t)
  have hdiv : p ∣ (W ((r * p ^ t : ℕ) : ℤ)).natAbs := (hrank _ hpos).mpr (dvd_mul_right r _)
  have hcop : p.Coprime c := Nat.coprime_ordCompl hprime hk.ne'
  have hc_pos : 0 < c := Nat.ordCompl_pos p hk.ne'
  have hunit := (OMA.EDSR1H1.valuation_lift_core hW hnz hprime hp5 hnd2 hnd3 hpos hdiv).1 c hc_pos hcop
  have hidx : r * p ^ t * c = r * k := by rw [Nat.mul_assoc, hdecomp]
  rw [hidx] at hunit
  exact hunit.trans (hpowLift t)
end Sol_0
namespace Sol_1
section RedScope
/- Compare the reduced denominator of the difference x(nP)−x(P) with
W(n)² using the Ward recurrence. Only primes dividing W(3) can cancel
a pair of consecutive positive-index terms. The global denominator
height and subquadratic contribution at each fixed prime are separate inputs. -/
namespace OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1
open EllipticDivisibilitySequence Filter Finset Real

/-- Global quadratic growth of the reduced denominator of the abscissa difference. -/
def H1 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) →
    let d (n : ℕ) := (W (n:ℤ)).natAbs^2 /
      Nat.gcd ((W (↑(n+1):ℤ)).natAbs * (W (↑(n-1):ℤ)).natAbs) ((W (n:ℤ)).natAbs^2)
    ∃ c : ℝ, 0<c ∧ Tendsto (fun n : ℕ ↦ log (d n)/(n:ℝ)^2) atTop (nhds c)

/-- A fixed finite place contributes subquadratically to that denominator. -/
def H2 : Prop := ∀ W : ℤ → ℤ, IsNonsingularEDS W →
  (∀ i : ℤ, i ≠ 0 → W i ≠ 0) →
    let d (n : ℕ) := (W (n:ℤ)).natAbs^2 /
      Nat.gcd ((W (↑(n+1):ℤ)).natAbs * (W (↑(n-1):ℤ)).natAbs) ((W (n:ℤ)).natAbs^2)
    ∀ p : ℕ, Tendsto (fun n : ℕ ↦ ((d n).factorization p:ℝ)/(n:ℝ)^2) atTop (nhds 0)

theorem noAdjacent {W : ℤ → ℤ} (hw : IsEllipticSequence W) (h1 : W 1=1)
    {p : ℕ} (hp : p.Prime) (h3 : ¬p ∣ (W 3).natAbs) (n : ℕ) (hn : 0<n) :
    ¬ (p ∣ (W (n:ℤ)).natAbs ∧ p ∣ (W (↑(n+1):ℤ)).natAbs) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let z (a : ℤ) : ZMod p := W a
  have zero (a : ℤ) : z a=0 ↔ p ∣ (W a).natAbs := by
    change ((W a : ℤ) : ZMod p)=0 ↔ _
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd, ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  have one : z 1=1 := by simp [z,h1]
  have three : z 3≠0 := fun e ↦ h3 ((zero 3).mp e)
  have advance (a : ℤ) (h : z a≠0) (e : z (a+1)=0) : z (a+2)≠0 := by
    intro f
    have rel := hw a 2 1
    norm_num only [IsEllipticNet.rel,add_zero,h1,mul_one,
      show (2:ℤ)+1=3 by decide,show (2:ℤ)-1=1 by decide] at rel
    have v := congrArg (fun b : ℤ ↦ (b : ZMod p)) rel
    simp only [Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_zero] at v
    change z (a+2)*z (a-2) - z (a+1)*z (a-1)*z 2*z 2 + z 3*z a*z a = 0 at v
    simp [f,e,three,h] at v
  have step (k : ℕ) : ¬ (z ((k:ℤ)+1)=0 ∧ z ((k:ℤ)+2)=0) := by
    induction k with
    | zero => simp [one]
    | succ k ih =>
      intro h
      have e : z ((k:ℤ)+2)=0 := by simpa [Nat.cast_succ,add_assoc] using h.1
      have a : z ((k:ℤ)+1)≠0 := fun eq ↦ ih ⟨eq,e⟩
      have f := advance ((k:ℤ)+1) a (by simpa [add_assoc] using e)
      exact f (by simpa only [Nat.cast_succ] using h.2)
  cases n with
  | zero => omega
  | succ k =>
    intro ⟨a,b⟩
    exact step k ⟨by simpa using (zero _).mpr a,by simpa [Nat.cast_succ,add_assoc] using (zero _).mpr b⟩

theorem log_on_support (z : ℕ) (T : Finset ℕ) (h : z.primeFactors ⊆ T) :
    ∑ p ∈ T, (z.factorization p:ℝ)*log p = log z := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  symm
  apply Finset.sum_subset h
  intro p hp hn
  have hz : z.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using hn)
  simp [hz]

theorem main : H1 → H2 → OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1.H2 := by
  classical
  intro globalHeight localHeight W hw hn
  let w (n : ℕ) := (W (n:ℤ)).natAbs
  let g (n : ℕ) := Nat.gcd (w (n+1)*w (n-1)) (w n^2)
  let d (n : ℕ) := w n^2/g n
  obtain ⟨c,hc,lim⟩ := globalHeight W hw hn
  change Tendsto (fun n : ℕ ↦ log (d n)/(n:ℝ)^2) atTop (nhds c) at lim
  have loc (p : ℕ) : Tendsto (fun n : ℕ ↦ ((d n).factorization p:ℝ)/(n:ℝ)^2) atTop (nhds 0) :=
    localHeight W hw hn p
  let bad := (W 3).natAbs.primeFactors
  have w3 : (W 3).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (hn 3 (by decide))
  refine ⟨bad,?_⟩
  intro S hS
  have factor (n p : ℕ) (hn2 : 2≤n) (pp : p.Prime) (hout : p ∉ S) :
      (d n).factorization p = 2 * (w n).factorization p := by
    have no3 : ¬ p ∣ (W 3).natAbs := fun h ↦ hout (hS (Nat.mem_primeFactors.mpr ⟨pp,h,w3⟩))
    have clean : ¬p ∣ g n := by
      intro h
      have a : p ∣ w n := pp.dvd_of_dvd_pow (h.trans (Nat.gcd_dvd_right _ _))
      have b := pp.dvd_mul.mp (h.trans (Nat.gcd_dvd_left (w (n+1)*w (n-1)) (w n^2)))
      rcases b with plus | minus
      · exact noAdjacent hw.1.1 hw.2.1 pp no3 n (by omega) ⟨a,plus⟩
      · apply noAdjacent hw.1.1 hw.2.1 pp no3 (n-1) (by omega)
        refine ⟨minus,?_⟩
        have idx : n-1+1=n := by omega
        simpa only [idx] using a
    dsimp only [d]
    rw [Nat.factorization_div (Nat.gcd_dvd_right _ _),Finsupp.tsub_apply,
      Nat.factorization_eq_zero_of_not_dvd clean, Nat.sub_zero, Nat.factorization_pow,
      Finsupp.smul_apply,nsmul_eq_mul]
    norm_num
  have removed : Tendsto (fun n : ℕ ↦ (∑ p ∈ S, ((d n).factorization p:ℝ)*log p)/(n:ℝ)^2)
      atTop (nhds 0) := by
    have each (p : ℕ) : Tendsto (fun n : ℕ ↦ ((d n).factorization p:ℝ)/(n:ℝ)^2 * log p)
        atTop (nhds 0) := by simpa using (loc p).mul_const (log p)
    have all := tendsto_finsetSum S (fun p _ ↦ each p)
    simp only [Finset.sum_const_zero] at all
    convert all using 1
    funext n
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p _
    ring
  refine ⟨c/2,by positivity,?_⟩
  have hlim := (lim.sub removed).div_const 2
  simp only [sub_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn2
  let T := (w n).primeFactors ∪ S
  have wpos : w n ≠ 0 := Int.natAbs_ne_zero.mpr (hn _ (by exact_mod_cast (show n≠0 by omega)))
  have sub : (d n).primeFactors ⊆ T := by
    intro p h
    obtain ⟨pp,pd,_⟩ := Nat.mem_primeFactors.mp h
    apply Finset.mem_union_left
    refine Nat.mem_primeFactors.mpr ⟨pp,?_,wpos⟩
    exact pp.dvd_of_dvd_pow (pd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)))
  have split : (∑ p ∈ (w n).primeFactors \ S, ((d n).factorization p:ℝ)*log p) +
      (∑ p ∈ S, ((d n).factorization p:ℝ)*log p) = log (d n) := by
    rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_self_eq_union]
    exact log_on_support _ T sub
  have twice : (∑ p ∈ (w n).primeFactors \ S, ((d n).factorization p:ℝ)*log p) =
      2 * ∑ p ∈ (w n).primeFactors \ S, ((w n).factorization p:ℝ)*log p := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hpos,hout⟩ := Finset.mem_sdiff.mp hp
    rw [factor n p hn2 (Nat.prime_of_mem_primeFactors hpos) hout, Nat.cast_mul]
    push_cast
    ring
  change (log (d n)/(n:ℝ)^2 - (∑ p ∈ S, ((d n).factorization p:ℝ)*log p)/(n:ℝ)^2)/2 =
    (∑ p ∈ (w n).primeFactors \ S, ((w n).factorization p:ℝ)*log p)/(n:ℝ)^2
  rw [twice] at split
  rw [← split]
  ring

end OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1
end RedScope

namespace ChildH1
-- Step EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H1: hypothesis H1 of reduction EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1
-- Credit: @yus100
-- H1 := ∀ W : ℤ → ℤ, IsNonsingularEDS W →   (∀ i : ℤ, i ≠ 0 → W i ≠ 0) →     let d (n : ℕ) := (W (n:ℤ)).natAbs^2 /       Nat.gcd ((W (↑(n+1):ℤ)).natAbs * (W (↑(n-1):ℤ)).natAbs) ((W (n:ℤ)).natAbs^2)     ∃ c : ℝ, 0<c ∧ Tendsto (fun n : ℕ ↦ log (d n)/(n:ℝ)^2) atTop (nhds c)

/-
# Quadratic growth of the denominators of `x(nP)` for a non-torsion rational point

Write `X n = x - W (n+1) * W (n-1) / W n ^ 2`, so that `d n = den (x - X n)`.

1. Thue–Siegel (`thue_siegel`): a real root `β` of a monic integer polynomial of degree `d` has
   only finitely many rational approximations with `|z - β| < den z ^ (-κ)` when
   `κ > 2 d / (s + 1) + s`. Auxiliary polynomial from Siegel's lemma (`aux_poly`), non-vanishing
   by iterated Wronskians (`nonvanishing`).
2. Bridge (`bridge`): `X n` is the x-coordinate of `n • P`, so it satisfies the add/sub and
   duplication laws of x-coordinates (`IsMultSeq`), by Mathlib's group law and Ward's sum identity.
3. Heights (`height_quadratic`): `h (X n) = c n ^ 2 + O(1)` with `c > 0`, from the height bound for
   Mathlib's `addSubMap`, Tate's limit and Northcott.
4. Archimedean part (`arch_small`): `log max 1 |X n| = o(n ^ 2)`. For `n = 2 ^ k * q + r`, a large
   `|X n|` puts `X q` close to a simple real root of the degree `4 ^ k` polynomial of the `k`-fold
   duplication map over `X r`; Thue–Siegel with `s + 1 = 2 ^ k` and step 3 bound the closeness.
5. `log den (x - X n) = h (x - X n) - log max 1 |x - X n|` gives the limit (`den_limit`).
-/

namespace OMA.SilvermanEDS

open Polynomial Filter


/-- Numerator of the duplication map on x-coordinates. -/
def dblN (E : WeierstrassCurve ℚ) (x : ℚ) : ℚ := x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈
/-- Denominator of the duplication map on x-coordinates. -/
def dblM (E : WeierstrassCurve ℚ) (x : ℚ) : ℚ := 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
/-- First coordinate of the add-sub map, at `(s, t, 1)`. -/
def asF0 (E : WeierstrassCurve ℚ) (s t : ℚ) : ℚ := s ^ 2 - E.b₄ * s - E.b₆ * t - E.b₈
/-- Second coordinate of the add-sub map, at `(s, t, 1)`. -/
def asF1 (E : WeierstrassCurve ℚ) (s t : ℚ) : ℚ := 2 * t * s + E.b₂ * s + E.b₄ * t + E.b₆

/-- `X n` behaves like the x-coordinate of `n • P` for a non-torsion point `P` (indices `≥ 1`). -/
def IsMultSeq (E : WeierstrassCurve ℚ) (X : ℕ → ℚ) : Prop :=
  (∀ a b : ℕ, 0 < b → b < a → X a ≠ X b ∧
    (X a - X b) ^ 2 * (X (a + b) * X (a - b)) = asF0 E (X a * X b) (X a + X b) ∧
    (X a - X b) ^ 2 * (X (a + b) + X (a - b)) = asF1 E (X a * X b) (X a + X b)) ∧
  (∀ a : ℕ, 0 < a → dblM E (X a) ≠ 0 ∧ X (2 * a) * dblM E (X a) = dblN E (X a))




-- ===== Non-vanishing lemma (copied verbatim from Nonvanishing.lean) =====

/-- Bound used in the non-vanishing lemma. -/
def nvBound (l D H : ℕ) : ℕ := ((2 ^ l * D + 1) ^ 2 * 2 * H) ^ (2 ^ l)

lemma nvBound_ge (l D H : ℕ) : H ≤ nvBound l D H := by
  unfold nvBound
  have h0 : 0 < (2 ^ l * D + 1) ^ 2 * 2 := by positivity
  have h1 : H ≤ (2 ^ l * D + 1) ^ 2 * 2 * H := Nat.le_mul_of_pos_left H h0
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · exact Nat.zero_le _
  · calc H ≤ (2 ^ l * D + 1) ^ 2 * 2 * H := h1
      _ = ((2 ^ l * D + 1) ^ 2 * 2 * H) ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by positivity) (Nat.one_le_two_pow)

lemma nvBound_step (l D H : ℕ) :
    nvBound l (2 * D) (2 * D * (D + 1) * H ^ 2) ≤ nvBound (l + 1) D H := by
  unfold nvBound
  have e : 2 ^ (l + 1) = 2 * 2 ^ l := pow_succ' 2 l
  rw [e, pow_mul]
  apply Nat.pow_le_pow_left
  have h2 : 2 ^ l * (2 * D) + 1 = 2 * 2 ^ l * D + 1 := by ring
  rw [h2]
  set A := 2 * 2 ^ l * D + 1 with hA
  have h0 : 0 < 2 * 2 ^ l := by positivity
  have hDA : D + 1 ≤ A := by
    have : D ≤ 2 * 2 ^ l * D := Nat.le_mul_of_pos_left D h0
    omega
  have key : D * (D + 1) ≤ A ^ 2 := by nlinarith
  calc A ^ 2 * 2 * (2 * D * (D + 1) * H ^ 2)
      = 4 * A ^ 2 * H ^ 2 * (D * (D + 1)) := by ring
    _ ≤ 4 * A ^ 2 * H ^ 2 * A ^ 2 := Nat.mul_le_mul_left _ key
    _ = (A ^ 2 * 2 * H) ^ 2 := by ring

lemma nvBound_mono (l D H : ℕ) (hH : 1 ≤ H) : nvBound l D H ≤ nvBound (l + 1) D H := by
  unfold nvBound
  have h1 : (2 ^ l * D + 1) ^ 2 * 2 * H ≤ (2 ^ (l + 1) * D + 1) ^ 2 * 2 * H := by
    have : 2 ^ l * D + 1 ≤ 2 ^ (l + 1) * D + 1 := by
      have : 2 ^ l ≤ 2 ^ (l + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l)
      nlinarith
    gcongr
  have h3 : 0 < (2 ^ (l + 1) * D + 1) ^ 2 * 2 * H := by positivity
  calc ((2 ^ l * D + 1) ^ 2 * 2 * H) ^ 2 ^ l
      ≤ ((2 ^ (l + 1) * D + 1) ^ 2 * 2 * H) ^ 2 ^ l := Nat.pow_le_pow_left h1 _
    _ ≤ ((2 ^ (l + 1) * D + 1) ^ 2 * 2 * H) ^ 2 ^ (l + 1) :=
        Nat.pow_le_pow_right h3 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ l))

/-- A high power of `X - p/q` dividing an integer polynomial forces `q ^ M` to be small. -/
lemma pow_den_le_of_dvd (F : ℤ[X]) (hF : F ≠ 0) (H : ℕ) (hH : ∀ j, |F.coeff j| ≤ (H : ℤ))
    (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) (M : ℕ)
    (hM : (X - C ((p : ℚ) / q)) ^ M ∣ F.map (Int.castRingHom ℚ)) : q ^ M ≤ H := by
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  set L : ℤ[X] := C (q : ℤ) * X + C (-p) with hL
  have hLlead : L.leadingCoeff = (q : ℤ) := leadingCoeff_linear hqZ
  have hLprim : L.IsPrimitive := by
    intro r hr
    have h1 : r ∣ L.coeff 1 := (C_dvd_iff_dvd_coeff r L).mp hr 1
    have h0 : r ∣ L.coeff 0 := (C_dvd_iff_dvd_coeff r L).mp hr 0
    have c1 : L.coeff 1 = (q : ℤ) := by
      rw [hL, coeff_add, coeff_C_mul, coeff_X_one, coeff_C, if_neg one_ne_zero]; ring
    have c0 : L.coeff 0 = -p := by
      rw [hL, coeff_add, coeff_C_mul, coeff_X_zero, coeff_C_zero]; ring
    rw [c1] at h1
    rw [c0] at h0
    exact hpq.isUnit_of_dvd' ((dvd_neg).mp h0) h1
  have hLpow : ∀ k : ℕ, (L ^ k).IsPrimitive := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact isPrimitive_one
    | succ k ih =>
      rw [pow_succ]
      exact ih.mul hLprim
  have hmap : L.map (Int.castRingHom ℚ) = C (q : ℚ) * (X - C ((p : ℚ) / q)) := by
    rw [hL, Polynomial.map_add, Polynomial.map_mul, map_C, map_C, map_X]
    simp only [eq_intCast, Int.cast_natCast, Int.cast_neg]
    rw [mul_sub, ← C_mul, mul_div_cancel₀ _ hq0, C_neg]
    ring
  have hdvd : (L ^ M).map (Int.castRingHom ℚ) ∣ F.map (Int.castRingHom ℚ) := by
    rw [Polynomial.map_pow, hmap, mul_pow, ← C_pow]
    exact (isUnit_C.mpr (IsUnit.mk0 _ (pow_ne_zero M hq0))).mul_left_dvd.mpr hM
  have hdvdZ : L ^ M ∣ F := (IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast _ _ (hLpow M)).mpr hdvd
  obtain ⟨R, hR⟩ := hdvdZ
  have hlead : F.leadingCoeff = (q : ℤ) ^ M * R.leadingCoeff := by
    rw [hR, leadingCoeff_mul, leadingCoeff_pow, hLlead]
  have hRne : R.leadingCoeff ≠ 0 := by
    intro h
    apply hF
    rw [hR, leadingCoeff_eq_zero.mp h, mul_zero]
  have habs : ((q : ℤ) ^ M) ≤ |F.leadingCoeff| := by
    rw [hlead, abs_mul, abs_pow, Nat.abs_cast]
    have h1 : (1 : ℤ) ≤ |R.leadingCoeff| := Int.one_le_abs hRne
    have hqM : (0 : ℤ) ≤ (q : ℤ) ^ M := by positivity
    nlinarith
  have := habs.trans (hH F.natDegree)
  exact_mod_cast this

/-- If the Wronskian of `f ≠ 0` and `u` vanishes, both nonzero, the degrees agree. -/
lemma natDegree_eq_of_wronskian_zero (f u : ℚ[X]) (hf : f ≠ 0) (hu : u ≠ 0)
    (h : f * derivative u = derivative f * u) : u.natDegree = f.natDegree := by
  have hl := congrArg leadingCoeff h
  by_cases hu0 : u.natDegree = 0
  · have hdu : derivative u = 0 := derivative_eq_zero.mpr hu0
    rw [hdu, mul_zero] at h
    have h2 : derivative f = 0 := by
      rcases mul_eq_zero.mp h.symm with h2 | h2
      · exact h2
      · exact absurd h2 hu
    rw [hu0, derivative_eq_zero.mp h2]
  by_cases hf0 : f.natDegree = 0
  · have hdf : derivative f = 0 := derivative_eq_zero.mpr hf0
    rw [hdf, zero_mul] at h
    have h2 : derivative u = 0 := by
      rcases mul_eq_zero.mp h with h2 | h2
      · exact absurd h2 hf
      · exact h2
    exact absurd (derivative_eq_zero.mp h2) hu0
  rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_derivative, leadingCoeff_derivative] at hl
  have hfl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hul : u.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hu
  have h4 : (u.natDegree : ℚ) = f.natDegree := by
    have h3 : f.leadingCoeff * u.leadingCoeff * (u.natDegree : ℚ) =
        f.leadingCoeff * u.leadingCoeff * (f.natDegree : ℚ) := by linear_combination hl
    exact mul_left_cancel₀ (mul_ne_zero hfl hul) h3
  exact_mod_cast h4

/-- If the Wronskian of `f ≠ 0` and `u` vanishes then `u` is a constant multiple of `f`. -/
lemma eq_C_mul_of_wronskian_zero (f u : ℚ[X]) (hf : f ≠ 0)
    (h : f * derivative u - derivative f * u = 0) : ∃ c : ℚ, u = C c * f := by
  have h' : f * derivative u = derivative f * u := sub_eq_zero.mp h
  by_cases hu : u = 0
  · exact ⟨0, by simp [hu]⟩
  have hdeg := natDegree_eq_of_wronskian_zero f u hf hu h'
  have hfl : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  set c := u.leadingCoeff / f.leadingCoeff with hc
  have hc0 : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hu) hfl
  refine ⟨c, ?_⟩
  by_contra hne
  set v := u - C c * f with hv
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hne
  have hw : f * derivative v = derivative f * v := by
    simp only [hv, derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add]
    linear_combination h'
  have hdegv := natDegree_eq_of_wronskian_zero f v hf hv0 hw
  have hlt : v.degree < u.degree := by
    apply degree_sub_lt_left
    · rw [degree_eq_natDegree hu, degree_C_mul hc0, degree_eq_natDegree hf, hdeg]
    · exact hu
    · rw [leadingCoeff_mul, leadingCoeff_C, hc, div_mul_cancel₀ _ hfl]
  have := natDegree_lt_natDegree hv0 hlt
  omega

/-- Coefficient bound for a product of integer polynomials. -/
lemma abs_coeff_mul_le (f g : ℤ[X]) (D A B : ℕ) (hd : f.natDegree ≤ D)
    (hf : ∀ j, |f.coeff j| ≤ (A : ℤ)) (hg : ∀ j, |g.coeff j| ≤ (B : ℤ)) (n : ℕ) :
    |(f * g).coeff n| ≤ ((D + 1) * A * B : ℕ) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j)]
  have hterm : ∀ i ∈ Finset.range (n + 1), |f.coeff i * g.coeff (n - i)| ≤
      if i ∈ Finset.range (D + 1) then ((A * B : ℕ) : ℤ) else 0 := by
    intro i _
    split_ifs with hi
    · rw [abs_mul]
      push_cast
      exact mul_le_mul (hf i) (hg _) (abs_nonneg _) (by positivity)
    · have hz : f.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by
        simp only [Finset.mem_range, not_lt] at hi; omega)
      simp [hz]
  calc |∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i)|
      ≤ ∑ i ∈ Finset.range (n + 1), |f.coeff i * g.coeff (n - i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (n + 1), if i ∈ Finset.range (D + 1) then ((A * B : ℕ) : ℤ) else 0 :=
        Finset.sum_le_sum hterm
    _ = ∑ i ∈ Finset.range (n + 1) ∩ Finset.range (D + 1), ((A * B : ℕ) : ℤ) := by
        rw [Finset.sum_ite_mem]
    _ ≤ ∑ i ∈ Finset.range (D + 1), ((A * B : ℕ) : ℤ) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => by positivity)
    _ = ((D + 1) * A * B : ℕ) := by
        rw [Finset.sum_const, Finset.card_range]; push_cast; ring

/-- Coefficient bound for the derivative. -/
lemma abs_coeff_derivative_le (f : ℤ[X]) (D A : ℕ) (hd : f.natDegree ≤ D)
    (hf : ∀ j, |f.coeff j| ≤ (A : ℤ)) (n : ℕ) : |(derivative f).coeff n| ≤ ((D * A : ℕ) : ℤ) := by
  rw [coeff_derivative]
  by_cases hn : n + 1 ≤ D
  · rw [abs_mul]
    have h1 : |((n : ℤ) + 1)| ≤ (D : ℤ) := by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast hn
    push_cast
    calc |f.coeff (n + 1)| * |((n : ℤ) + 1)| ≤ (A : ℤ) * (D : ℤ) :=
          mul_le_mul (hf _) h1 (abs_nonneg _) (by positivity)
      _ = (D : ℤ) * A := mul_comm _ _
  · have hz : f.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hz, zero_mul, abs_zero]
    positivity

/-- The Wronskian-type family used in the induction, with its degree and coefficient bounds. -/
lemma wronskian_family_bounds (f g : ℤ[X]) (D H : ℕ) (hfd : f.natDegree ≤ D) (hgd : g.natDegree ≤ D)
    (hf : ∀ j, |f.coeff j| ≤ (H : ℤ)) (hg : ∀ j, |g.coeff j| ≤ (H : ℤ)) :
    (f * derivative g - derivative f * g).natDegree ≤ 2 * D ∧
      ∀ j, |(f * derivative g - derivative f * g).coeff j| ≤ ((2 * D * (D + 1) * H ^ 2 : ℕ) : ℤ) := by
  constructor
  · refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le g
      omega
    · refine natDegree_mul_le.trans ?_
      have := natDegree_derivative_le f
      omega
  · intro j
    have h1 := abs_coeff_mul_le f (derivative g) D H (D * H) hfd hf
      (abs_coeff_derivative_le g D H hgd hg) j
    have h2 := abs_coeff_mul_le g (derivative f) D H (D * H) hgd hg
      (abs_coeff_derivative_le f D H hfd hf) j
    rw [coeff_sub]
    have h3 : derivative f * g = g * derivative f := mul_comm _ _
    rw [h3]
    calc |(f * derivative g).coeff j - (g * derivative f).coeff j|
        ≤ |(f * derivative g).coeff j| + |(g * derivative f).coeff j| := abs_sub _ _
      _ ≤ (((D + 1) * H * (D * H) : ℕ) : ℤ) + (((D + 1) * H * (D * H) : ℕ) : ℤ) := add_le_add h1 h2
      _ = ((2 * D * (D + 1) * H ^ 2 : ℕ) : ℤ) := by push_cast; ring

theorem nonvanishing (l D H : ℕ) (F : Fin (l + 1) → ℤ[X])
    (hdeg : ∀ i, (F i).natDegree ≤ D) (hH : ∀ i j, |(F i).coeff j| ≤ (H : ℤ))
    (g : Fin (l + 1) → ℚ) (p : ℤ) (q : ℕ) (hq : 0 < q) (hpq : IsCoprime p (q : ℤ)) (M : ℕ)
    (hU : ∑ i, C (g i) * (F i).map (Int.castRingHom ℚ) ≠ 0)
    (hM : (X - C ((p : ℚ) / q)) ^ M ∣ ∑ i, C (g i) * (F i).map (Int.castRingHom ℚ)) :
    q ^ M ≤ q ^ l * nvBound l D H := by
  induction l generalizing D H M with
  | zero =>
    simp only [Nat.reduceAdd, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton] at hU hM
    have hg0 : g 0 ≠ 0 := by
      intro h; apply hU; simp [h]
    have hF0 : F 0 ≠ 0 := by
      intro h; apply hU; simp [h]
    have hM' : (X - C ((p : ℚ) / q)) ^ M ∣ (F 0).map (Int.castRingHom ℚ) :=
      (isUnit_C.mpr (IsUnit.mk0 _ hg0)).dvd_mul_left.mp hM
    have := pow_den_le_of_dvd (F 0) hF0 H (hH 0) p q hq hpq M hM'
    simpa using this.trans (nvBound_ge 0 D H)
  | succ l ih =>
    have hH1 : 1 ≤ H := by
      by_contra hH0
      have hH0' : H = 0 := by omega
      apply hU
      apply Finset.sum_eq_zero
      intro i _
      have hz : F i = 0 := by
        ext j
        have := hH i j
        rw [hH0'] at this
        simpa using this
      simp [hz]
    have hB1 : 1 ≤ nvBound (l + 1) D H := hH1.trans (nvBound_ge _ _ _)
    rw [Fin.sum_univ_succ] at hU hM
    by_cases hF0 : F 0 = 0
    · simp only [hF0, Polynomial.map_zero, mul_zero, zero_add] at hU hM
      have := ih D H (fun i => F i.succ) (fun i => hdeg _) (fun i j => hH _ j)
        (fun i => g i.succ) M hU hM
      calc q ^ M ≤ q ^ l * nvBound l D H := this
        _ ≤ q ^ (l + 1) * nvBound (l + 1) D H :=
            Nat.mul_le_mul (Nat.pow_le_pow_right hq (Nat.le_succ l)) (nvBound_mono l D H hH1)
    · rcases Nat.eq_zero_or_pos M with rfl | hMpos
      · simpa using Nat.mul_le_mul (Nat.one_le_pow (l + 1) q hq) hB1
      set f₀ : ℚ[X] := (F 0).map (Int.castRingHom ℚ) with hf₀
      have hf₀ne : f₀ ≠ 0 := by
        rw [hf₀, Ne, Polynomial.map_eq_zero_iff (RingHom.injective_int _)]
        exact hF0
      set U : ℚ[X] := C (g 0) * f₀ + ∑ i : Fin (l + 1), C (g i.succ) * (F i.succ).map (Int.castRingHom ℚ)
        with hUdef
      set F' : Fin (l + 1) → ℤ[X] := fun i =>
        F 0 * derivative (F i.succ) - derivative (F 0) * F i.succ with hF'
      have hU1 : f₀ * derivative U - derivative f₀ * U =
          ∑ i : Fin (l + 1), C (g i.succ) * (F' i).map (Int.castRingHom ℚ) := by
        have e1 : derivative U = C (g 0) * derivative f₀ +
            ∑ i : Fin (l + 1), C (g i.succ) * derivative ((F i.succ).map (Int.castRingHom ℚ)) := by
          simp only [hUdef, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_sum]
        rw [e1, hUdef]
        have e2 : f₀ * (C (g 0) * derivative f₀ + ∑ i : Fin (l + 1), C (g i.succ) *
            derivative ((F i.succ).map (Int.castRingHom ℚ))) - derivative f₀ * (C (g 0) * f₀ +
            ∑ i : Fin (l + 1), C (g i.succ) * (F i.succ).map (Int.castRingHom ℚ))
          = ∑ i : Fin (l + 1), (f₀ * (C (g i.succ) * derivative ((F i.succ).map (Int.castRingHom ℚ)))
            - derivative f₀ * (C (g i.succ) * (F i.succ).map (Int.castRingHom ℚ))) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          ring
        rw [e2]
        apply Finset.sum_congr rfl
        intro i _
        have e3 : derivative f₀ = (derivative (F 0)).map (Int.castRingHom ℚ) := by
          rw [hf₀, derivative_map]
        simp only [hF', Polynomial.map_sub, Polynomial.map_mul, derivative_map]
        rw [e3]
        ring
      have hdvd1 : (X - C ((p : ℚ) / q)) ^ (M - 1) ∣ f₀ * derivative U - derivative f₀ * U := by
        apply dvd_sub
        · exact (pow_sub_one_dvd_derivative_of_pow_dvd hM).mul_left _
        · exact ((pow_dvd_pow _ (Nat.sub_le M 1)).trans hM).mul_left _
      by_cases hU1z : f₀ * derivative U - derivative f₀ * U = 0
      · obtain ⟨c, hc⟩ := eq_C_mul_of_wronskian_zero f₀ U hf₀ne hU1z
        have hc0 : c ≠ 0 := by
          intro h; apply hU; rw [hc, h]; simp
        have hM' : (X - C ((p : ℚ) / q)) ^ M ∣ (F 0).map (Int.castRingHom ℚ) := by
          have h5 : (X - C ((p : ℚ) / q)) ^ M ∣ C c * f₀ := hc ▸ hM
          exact (isUnit_C.mpr (IsUnit.mk0 _ hc0)).dvd_mul_left.mp h5
        have := pow_den_le_of_dvd (F 0) hF0 H (hH 0) p q hq hpq M hM'
        calc q ^ M ≤ H := this
          _ ≤ nvBound (l + 1) D H := nvBound_ge _ _ _
          _ ≤ q ^ (l + 1) * nvBound (l + 1) D H :=
              Nat.le_mul_of_pos_left _ (Nat.pow_pos hq)
      · rw [hU1] at hU1z hdvd1
        have hb := fun i : Fin (l + 1) =>
          wronskian_family_bounds (F 0) (F i.succ) D H (hdeg 0) (hdeg _) (hH 0) (hH _)
        have := ih (2 * D) (2 * D * (D + 1) * H ^ 2) F' (fun i => (hb i).1) (fun i j => (hb i).2 j)
          (fun i => g i.succ) (M - 1) hU1z hdvd1
        have hMeq : M = (M - 1) + 1 := by omega
        calc q ^ M = q ^ (M - 1) * q := by rw [← pow_succ, ← hMeq]
          _ ≤ q ^ l * nvBound l (2 * D) (2 * D * (D + 1) * H ^ 2) * q := Nat.mul_le_mul_right q this
          _ ≤ q ^ l * nvBound (l + 1) D H * q :=
              Nat.mul_le_mul_right q (Nat.mul_le_mul_left _ (nvBound_step l D H))
          _ = q ^ (l + 1) * nvBound (l + 1) D H := by ring

-- ===== Auxiliary polynomial from the Siegel lemma =====

/-- One reduction step modulo a monic polynomial. -/
lemma ts_X_mul_modByMonic_eq (G : ℤ[X]) (hG : G.Monic) (hd : 0 < G.natDegree) (R : ℤ[X])
    (hR : R.degree < G.degree) :
    (X * R) %ₘ G = X * R - C (R.coeff (G.natDegree - 1)) * G := by
  refine (div_modByMonic_unique (C (R.coeff (G.natDegree - 1))) _ hG ⟨by ring, ?_⟩).2
  rw [degree_eq_natDegree hG.ne_zero, degree_lt_iff_coeff_zero]
  intro m hm
  have hm' : G.natDegree ≤ m := by exact_mod_cast hm
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [coeff_sub, coeff_X_mul, coeff_C_mul]
  rcases Nat.lt_or_ge G.natDegree (n + 1) with h | h
  · have h1 : R.coeff n = 0 := by
      apply coeff_eq_zero_of_degree_lt
      refine hR.trans_le ?_
      rw [degree_eq_natDegree hG.ne_zero]
      exact_mod_cast (by omega : G.natDegree ≤ n)
    rw [h1, coeff_eq_zero_of_natDegree_lt h, mul_zero, sub_zero]
  · have h2 : n + 1 = G.natDegree := le_antisymm h hm'
    have h3 : G.natDegree - 1 = n := by omega
    rw [h3, h2, hG.coeff_natDegree, mul_one, sub_self]

/-- Coefficients of `X ^ k` reduced modulo a monic `G` grow at most geometrically. -/
lemma ts_abs_coeff_X_pow_modByMonic (G : ℤ[X]) (hG : G.Monic) (hd : 0 < G.natDegree) (HG : ℕ)
    (hHG : ∀ j, |G.coeff j| ≤ (HG : ℤ)) (k j : ℕ) :
    |((X : ℤ[X]) ^ k %ₘ G).coeff j| ≤ ((1 + HG : ℕ) : ℤ) ^ k := by
  induction k generalizing j with
  | zero =>
    have h1 : (1 : ℤ[X]) %ₘ G = 1 := by
      rw [modByMonic_eq_self_iff hG, degree_one, degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hd
    rw [pow_zero, pow_zero, h1, coeff_one]
    split_ifs <;> simp
  | succ k ih =>
    have hdeg : ((X : ℤ[X]) ^ k %ₘ G).degree < G.degree := degree_modByMonic_lt _ hG
    have e : (X : ℤ[X]) ^ (k + 1) %ₘ G = (X * (X ^ k %ₘ G)) %ₘ G := by
      apply modByMonic_eq_of_dvd_sub hG
      rw [pow_succ', ← mul_sub]
      apply Dvd.dvd.mul_left
      refine ⟨X ^ k /ₘ G, ?_⟩
      have := modByMonic_add_div ((X : ℤ[X]) ^ k) G
      linear_combination -this
    rw [e, ts_X_mul_modByMonic_eq G hG hd _ hdeg, coeff_sub, coeff_C_mul]
    have hB : (0 : ℤ) ≤ ((1 + HG : ℕ) : ℤ) ^ k := by positivity
    have h1 : |(X * ((X : ℤ[X]) ^ k %ₘ G)).coeff j| ≤ ((1 + HG : ℕ) : ℤ) ^ k := by
      cases j with
      | zero => rw [coeff_X_mul_zero, abs_zero]; exact hB
      | succ j => rw [coeff_X_mul]; exact ih j
    have h2 : |((X : ℤ[X]) ^ k %ₘ G).coeff (G.natDegree - 1) * G.coeff j| ≤
        ((1 + HG : ℕ) : ℤ) ^ k * (HG : ℤ) := by
      rw [abs_mul]
      exact mul_le_mul (ih _) (hHG j) (abs_nonneg _) hB
    calc |(X * ((X : ℤ[X]) ^ k %ₘ G)).coeff j - ((X : ℤ[X]) ^ k %ₘ G).coeff (G.natDegree - 1) * G.coeff j|
        ≤ |(X * ((X : ℤ[X]) ^ k %ₘ G)).coeff j| + |((X : ℤ[X]) ^ k %ₘ G).coeff (G.natDegree - 1) * G.coeff j| :=
          abs_sub _ _
      _ ≤ ((1 + HG : ℕ) : ℤ) ^ k + ((1 + HG : ℕ) : ℤ) ^ k * (HG : ℤ) := add_le_add h1 h2
      _ = ((1 + HG : ℕ) : ℤ) ^ (k + 1) := by push_cast; ring

/-- Sup-norm estimate extracted from Siegel's lemma when the system has at most half as many
equations as unknowns. -/
lemma ts_siegel_half {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℤ) (K : ℕ) (hK : 1 ≤ K)
    (hA : ∀ i j, |A i j| ≤ (K : ℤ)) (hn : 2 * Fintype.card α ≤ Fintype.card β)
    (hm : 0 < Fintype.card α) :
    ∃ c : β → ℤ, c ≠ 0 ∧ A.mulVec c = 0 ∧ ∀ j, |c j| ≤ ((Fintype.card β * K : ℕ) : ℤ) := by
  obtain ⟨c, hc0, hAc, hnorm⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le A (by omega) hm
  refine ⟨c, hc0, hAc, fun j => ?_⟩
  have hKr : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hAn : @norm _ (Matrix.seminormedAddCommGroup).toNorm A ≤ (K : ℝ) := by
    rw [Matrix.norm_le_iff (by positivity)]
    intro i j
    rw [Int.norm_eq_abs]
    exact_mod_cast hA i j
  have hmax : max 1 (@norm _ (Matrix.seminormedAddCommGroup).toNorm A) ≤ (K : ℝ) := max_le hKr hAn
  have hnpos : (1 : ℝ) ≤ (Fintype.card β : ℝ) := by
    have : 1 ≤ Fintype.card β := by omega
    exact_mod_cast this
  have hbase1 : (1 : ℝ) ≤ (Fintype.card β : ℝ) * max 1 (@norm _ (Matrix.seminormedAddCommGroup).toNorm A) := by
    have := le_max_left (1 : ℝ) (@norm _ (Matrix.seminormedAddCommGroup).toNorm A)
    nlinarith
  have hexp : (Fintype.card α : ℝ) / ((Fintype.card β : ℝ) - Fintype.card α) ≤ 1 := by
    have h2 : (2 : ℝ) * Fintype.card α ≤ Fintype.card β := by exact_mod_cast hn
    have h3 : (0 : ℝ) < Fintype.card α := by exact_mod_cast hm
    rw [div_le_one (by linarith)]
    linarith
  have h4 : ‖c‖ ≤ (Fintype.card β : ℝ) * (K : ℝ) := by
    refine hnorm.trans ?_
    refine (Real.rpow_le_rpow_of_exponent_le hbase1 hexp).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_left hmax (by positivity)
  have h5 : ‖c j‖ ≤ ‖c‖ := norm_le_pi_norm c j
  rw [Int.norm_eq_abs] at h5
  have h6 : ((|c j| : ℤ) : ℝ) ≤ ((Fintype.card β * K : ℕ) : ℝ) := by
    push_cast
    exact h5.trans h4
  exact_mod_cast h6

theorem aux_poly (G : ℤ[X]) (hG : G.Monic) (HG : ℕ) (hHG : ∀ j, |G.coeff j| ≤ (HG : ℤ))
    (r s t : ℕ) (ht : 0 < t) (hd : 0 < G.natDegree)
    (hdim : 2 * G.natDegree * t ≤ (r + 1) * (s + 1)) :
    ∃ F : ℕ → ℤ[X], (∃ b, F b ≠ 0) ∧ (∀ b, s < b → F b = 0) ∧ (∀ b, (F b).natDegree ≤ r) ∧
      (∀ b j, |(F b).coeff j| ≤ (((r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) : ℕ) : ℤ)) ∧
      ∀ i < t, G ∣ ∑ b ∈ Finset.range (s + 1), Polynomial.hasseDeriv i (F b) * X ^ b := by
  classical
  -- the entries of the linear system, as a function of natural numbers
  set e : ℕ → ℕ → ℕ → ℕ → ℤ := fun i j a b =>
    ((a.choose i : ℕ) : ℤ) * ((X : ℤ[X]) ^ (a - i + b) %ₘ G).coeff j with he
  set A : Matrix (Fin t × Fin G.natDegree) (Fin (r + 1) × Fin (s + 1)) ℤ :=
    fun ij ab => e ij.1 ij.2 ab.1 ab.2 with hA
  have hK1 : 1 ≤ 2 ^ r * (1 + HG) ^ (r + s) := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hentry : ∀ ij ab, |A ij ab| ≤ ((2 ^ r * (1 + HG) ^ (r + s) : ℕ) : ℤ) := by
    rintro ⟨i, j⟩ ⟨a, b⟩
    simp only [hA, he]
    rw [abs_mul, Nat.abs_cast]
    have h1 : (((a : ℕ).choose (i : ℕ) : ℕ) : ℤ) ≤ ((2 ^ r : ℕ) : ℤ) := by
      have h2 : (a : ℕ).choose (i : ℕ) ≤ 2 ^ (a : ℕ) := Nat.choose_le_two_pow _ _
      have h3 : 2 ^ (a : ℕ) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact_mod_cast h2.trans h3
    have h4 := ts_abs_coeff_X_pow_modByMonic G hG hd HG hHG ((a : ℕ) - (i : ℕ) + (b : ℕ)) (j : ℕ)
    have h5 : ((1 + HG : ℕ) : ℤ) ^ ((a : ℕ) - (i : ℕ) + (b : ℕ)) ≤ (((1 + HG) ^ (r + s) : ℕ) : ℤ) := by
      have : (1 + HG) ^ ((a : ℕ) - (i : ℕ) + (b : ℕ)) ≤ (1 + HG) ^ (r + s) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      exact_mod_cast this
    push_cast
    exact mul_le_mul h1 (h4.trans (by exact_mod_cast h5)) (abs_nonneg _) (by positivity)
  obtain ⟨c, hc0, hAc, hcb⟩ := ts_siegel_half A _ hK1 hentry
    (by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; positivity)
  simp only [Fintype.card_prod, Fintype.card_fin] at hcb
  -- extend the solution by zero
  set c' : ℕ → ℕ → ℤ := fun a b =>
    if h : a < r + 1 ∧ b < s + 1 then c (⟨a, h.1⟩, ⟨b, h.2⟩) else 0 with hc'
  have hc'b : ∀ a b, |c' a b| ≤ (((r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) : ℕ) : ℤ) := by
    intro a b
    simp only [hc']
    split_ifs with h
    · refine (hcb _).trans (le_of_eq ?_)
      congr 1
      ring
    · rw [abs_zero]; positivity
  set F : ℕ → ℤ[X] := fun b => ∑ a ∈ Finset.range (r + 1), monomial a (c' a b) with hF
  have hcoeff : ∀ b j, (F b).coeff j = c' j b := by
    intro b j
    simp only [hF, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · simp only [hc']
      rw [dif_neg (fun h' => h h'.1)]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
  · by_contra hall
    simp only [not_exists, not_not] at hall
    apply hc0
    funext ⟨a, b⟩
    have h1 := hcoeff (b : ℕ) (a : ℕ)
    rw [hall, coeff_zero] at h1
    simp only [hc'] at h1
    rw [dif_pos ⟨a.2, b.2⟩] at h1
    exact h1.symm
  · intro b hb
    ext j
    rw [hcoeff, coeff_zero]
    simp only [hc']
    rw [dif_neg (fun h' => by omega)]
  · intro b
    refine natDegree_sum_le_of_forall_le _ _ (fun a ha => ?_)
    exact (natDegree_monomial_le _).trans (by simpa [Finset.mem_range] using Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
  · intro b j
    rw [hcoeff]
    exact hc'b j b
  · intro i hi
    rw [← modByMonic_eq_zero_iff_dvd hG]
    have hsum : ∑ b ∈ Finset.range (s + 1), hasseDeriv i (F b) * X ^ b =
        ∑ b ∈ Finset.range (s + 1), ∑ a ∈ Finset.range (r + 1),
          (((a.choose i : ℕ) : ℤ) * c' a b) • (X : ℤ[X]) ^ (a - i + b) := by
      refine Finset.sum_congr rfl (fun b _ => ?_)
      simp only [hF, map_sum, hasseDeriv_monomial, Finset.sum_mul, monomial_mul_X_pow,
        smul_X_eq_monomial]
    have hmod : (∑ b ∈ Finset.range (s + 1), hasseDeriv i (F b) * X ^ b) %ₘ G =
        ∑ b ∈ Finset.range (s + 1), ∑ a ∈ Finset.range (r + 1),
          (((a.choose i : ℕ) : ℤ) * c' a b) • ((X : ℤ[X]) ^ (a - i + b) %ₘ G) := by
      rw [hsum, ← modByMonicHom_apply, map_sum]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_smul, modByMonicHom_apply]
    ext j
    rw [coeff_zero]
    rcases Nat.lt_or_ge j G.natDegree with hj | hj
    · have hrow := congrFun hAc (⟨i, hi⟩, ⟨j, hj⟩)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
      rw [Fintype.sum_prod_type_right] at hrow
      have h1 : ∀ b : Fin (s + 1), ∑ a : Fin (r + 1), A (⟨i, hi⟩, ⟨j, hj⟩) (a, b) * c (a, b) =
          ∑ a ∈ Finset.range (r + 1), e i j a b * c' a b := by
        intro b
        rw [← Fin.sum_univ_eq_sum_range (fun a => e i j a b * c' a b) (r + 1)]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        simp only [hc', hA]
        rw [dif_pos ⟨a.2, b.2⟩]
      simp only [h1] at hrow
      rw [Fin.sum_univ_eq_sum_range (fun b => ∑ a ∈ Finset.range (r + 1), e i j a b * c' a b)
        (s + 1)] at hrow
      rw [hmod, finsetSum_coeff, ← hrow]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [finsetSum_coeff]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [coeff_smul, smul_eq_mul]
      simp only [he]
      ring
    · apply coeff_eq_zero_of_degree_lt
      refine (degree_modByMonic_lt _ hG).trans_le ?_
      rw [degree_eq_natDegree hG.ne_zero]
      exact_mod_cast hj

-- ===== Upper bound near (β, β) =====

/-- Trivial bound for the value of a real polynomial. -/
lemma ts_abs_eval_le (f : ℝ[X]) (r : ℕ) (H B x : ℝ) (hdeg : f.natDegree ≤ r)
    (hH : ∀ a, |f.coeff a| ≤ H) (hB : 1 ≤ B) (hx : |x| ≤ B) :
    |f.eval x| ≤ (r + 1) * H * B ^ r := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  calc |∑ i ∈ Finset.range (r + 1), f.coeff i * x ^ i|
      ≤ ∑ i ∈ Finset.range (r + 1), |f.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (r + 1), H * B ^ r := by
        refine Finset.sum_le_sum (fun i hi => ?_)
        rw [abs_mul, abs_pow]
        have h1 : |x| ^ i ≤ B ^ i := pow_le_pow_left₀ (abs_nonneg _) hx i
        have h2 : B ^ i ≤ B ^ r :=
          pow_le_pow_right₀ hB (by have := Finset.mem_range.mp hi; omega)
        exact mul_le_mul (hH i) (h1.trans h2) (by positivity) hH0
    _ = (r + 1) * H * B ^ r := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring

/-- Coefficients of a Hasse derivative. -/
lemma ts_abs_coeff_hasseDeriv_le (f : ℝ[X]) (r : ℕ) (H : ℝ) (hdeg : f.natDegree ≤ r)
    (hH : ∀ a, |f.coeff a| ≤ H) (k a : ℕ) : |(hasseDeriv k f).coeff a| ≤ 2 ^ r * H := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  rw [hasseDeriv_coeff]
  rcases Nat.lt_or_ge r (a + k) with h | h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, abs_zero]; positivity
  · rw [abs_mul, Nat.abs_cast]
    have h1 : (((a + k).choose k : ℕ) : ℝ) ≤ 2 ^ r := by
      have h2 : (a + k).choose k ≤ 2 ^ (a + k) := Nat.choose_le_two_pow _ _
      have h3 : 2 ^ (a + k) ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) h
      exact_mod_cast h2.trans h3
    exact mul_le_mul h1 (hH _) (abs_nonneg _) (by positivity)

lemma ts_natDegree_hasseDeriv_le (f : ℝ[X]) (r : ℕ) (hdeg : f.natDegree ≤ r) (k : ℕ) :
    (hasseDeriv k f).natDegree ≤ r :=
  (natDegree_hasseDeriv_le f k).trans ((Nat.sub_le _ _).trans hdeg)

/-- Taylor estimate: a polynomial whose first `t` Hasse derivatives vanish at `β` has small
Hasse derivatives near `β`. -/
lemma ts_abs_eval_hasseDeriv_le_of_vanish (V : ℝ[X]) (r t k : ℕ) (H B β x : ℝ)
    (hdeg : V.natDegree ≤ r) (hH : ∀ a, |V.coeff a| ≤ H) (hB : 1 ≤ B) (hβ : |β| ≤ B)
    (hvan : ∀ i < t, (hasseDeriv i V).eval β = 0) (hx : |x - β| ≤ 1) :
    |(hasseDeriv k V).eval x| ≤ |x - β| ^ (t - k) * ((r + 1) ^ 2 * 4 ^ r * H * B ^ r) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  have e : (hasseDeriv k V).eval x = (taylor β (hasseDeriv k V)).eval (x - β) := by
    rw [taylor_eval, sub_add_cancel]
  have hdk : (hasseDeriv k V).natDegree ≤ r := ts_natDegree_hasseDeriv_le V r hdeg k
  rw [e, eval_eq_sum_range' (n := r + 1) (by rw [natDegree_taylor]; omega)]
  have hterm : ∀ j ∈ Finset.range (r + 1),
      |(taylor β (hasseDeriv k V)).coeff j * (x - β) ^ j| ≤
        |x - β| ^ (t - k) * ((r + 1) * (2 ^ r * (2 ^ r * H)) * B ^ r) := by
    intro j _
    rw [taylor_coeff, abs_mul, abs_pow, mul_comm]
    rcases Nat.lt_or_ge (j + k) t with h | h
    · have h1 : hasseDeriv j (hasseDeriv k V) = (j + k).choose j • hasseDeriv (j + k) V :=
        LinearMap.congr_fun (hasseDeriv_comp j k) V
      rw [h1, eval_smul, hvan _ h, smul_zero, abs_zero, mul_zero]
      positivity
    · have h2 : |x - β| ^ j ≤ |x - β| ^ (t - k) :=
        pow_le_pow_of_le_one (abs_nonneg _) hx (by omega)
      have h3 : |(hasseDeriv j (hasseDeriv k V)).eval β| ≤ (r + 1) * (2 ^ r * (2 ^ r * H)) * B ^ r :=
        ts_abs_eval_le _ r _ B β (ts_natDegree_hasseDeriv_le _ r hdk j)
          (ts_abs_coeff_hasseDeriv_le _ r _ hdk (ts_abs_coeff_hasseDeriv_le V r H hdeg hH k) j) hB hβ
      exact mul_le_mul h2 h3 (abs_nonneg _) (by positivity)
  calc |∑ j ∈ Finset.range (r + 1), (taylor β (hasseDeriv k V)).coeff j * (x - β) ^ j|
      ≤ ∑ j ∈ Finset.range (r + 1), |(taylor β (hasseDeriv k V)).coeff j * (x - β) ^ j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.range (r + 1), |x - β| ^ (t - k) * ((r + 1) * (2 ^ r * (2 ^ r * H)) * B ^ r) :=
        Finset.sum_le_sum hterm
    _ = |x - β| ^ (t - k) * ((r + 1) ^ 2 * 4 ^ r * H * B ^ r) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have h4 : (4 : ℝ) ^ r = 2 ^ r * 2 ^ r := by rw [← mul_pow]; norm_num
        rw [h4]; push_cast; ring

/-- Difference of powers. -/
lemma ts_abs_pow_sub_pow_le_mul (y β B : ℝ) (hB : 1 ≤ B) (hy : |y| ≤ B) (hβ : |β| ≤ B) (b : ℕ) :
    |y ^ b - β ^ b| ≤ |y - β| * (b * B ^ b) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have e : y ^ (b + 1) - β ^ (b + 1) = y * (y ^ b - β ^ b) + (y - β) * β ^ b := by ring
    rw [e]
    have hB0 : 0 ≤ B := by linarith
    have h1 : |y * (y ^ b - β ^ b)| ≤ B * (|y - β| * (b * B ^ b)) := by
      rw [abs_mul]; exact mul_le_mul hy ih (abs_nonneg _) hB0
    have h2 : |(y - β) * β ^ b| ≤ |y - β| * B ^ (b + 1) := by
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (pow_le_pow_left₀ (abs_nonneg _) hβ b).trans (pow_le_pow_right₀ hB (Nat.le_succ b))
    calc |y * (y ^ b - β ^ b) + (y - β) * β ^ b|
        ≤ |y * (y ^ b - β ^ b)| + |(y - β) * β ^ b| := abs_add_le _ _
      _ ≤ B * (|y - β| * (b * B ^ b)) + |y - β| * B ^ (b + 1) := add_le_add h1 h2
      _ = |y - β| * (((b + 1 : ℕ) : ℝ) * B ^ (b + 1)) := by push_cast; ring

/-- The upper bound for the value of the auxiliary polynomial near `(β, β)`. -/
lemma ts_upper_bound (f : ℕ → ℝ[X]) (r s t k : ℕ) (H β x y : ℝ)
    (hdeg : ∀ b, (f b).natDegree ≤ r) (hH : ∀ b a, |(f b).coeff a| ≤ H)
    (hvan : ∀ i < t, ∑ b ∈ Finset.range (s + 1), β ^ b * (hasseDeriv i (f b)).eval β = 0)
    (hx : |x - β| ≤ 1) (hy : |y - β| ≤ 1) :
    |∑ b ∈ Finset.range (s + 1), y ^ b * (hasseDeriv k (f b)).eval x| ≤
      ((((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * ((|β| + 1) ^ (r + s) * H)) *
        (|x - β| ^ (t - k) + |y - β|) := by
  have hH0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 0)
  set B : ℝ := |β| + 1 with hBdef
  have hB : 1 ≤ B := by have := abs_nonneg β; linarith
  have hB0 : 0 ≤ B := by linarith
  have hβB : |β| ≤ B := by linarith
  have hxB : |x| ≤ B := by
    have h1 : |x| ≤ |x - β| + |β| := by
      have := abs_add_le (x - β) β
      rwa [sub_add_cancel] at this
    linarith
  have hyB : |y| ≤ B := by
    have h1 : |y| ≤ |y - β| + |β| := by
      have := abs_add_le (y - β) β
      rwa [sub_add_cancel] at this
    linarith
  set P : ℝ := B ^ (r + s) * H with hP
  have hP0 : 0 ≤ P := by positivity
  set V : ℝ[X] := ∑ b ∈ Finset.range (s + 1), (β ^ b) • f b with hV
  have hVdeg : V.natDegree ≤ r :=
    natDegree_sum_le_of_forall_le _ _ (fun b _ => (natDegree_smul_le _ _).trans (hdeg b))
  have hVH : ∀ a, |V.coeff a| ≤ (s + 1) * (B ^ s * H) := by
    intro a
    simp only [hV, finsetSum_coeff, coeff_smul, smul_eq_mul]
    calc |∑ b ∈ Finset.range (s + 1), β ^ b * (f b).coeff a|
        ≤ ∑ b ∈ Finset.range (s + 1), |β ^ b * (f b).coeff a| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.range (s + 1), B ^ s * H := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          rw [abs_mul, abs_pow]
          have h1 : |β| ^ b ≤ B ^ b := pow_le_pow_left₀ (abs_nonneg _) hβB b
          have h2 : B ^ b ≤ B ^ s :=
            pow_le_pow_right₀ hB (by have := Finset.mem_range.mp hb; omega)
          exact mul_le_mul (h1.trans h2) (hH b a) (abs_nonneg _) (by positivity)
      _ = (s + 1) * (B ^ s * H) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hVeval : ∀ i z, (hasseDeriv i V).eval z =
      ∑ b ∈ Finset.range (s + 1), β ^ b * (hasseDeriv i (f b)).eval z := by
    intro i z
    simp only [hV, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul]
  have hVvan : ∀ i < t, (hasseDeriv i V).eval β = 0 := fun i hi => by rw [hVeval]; exact hvan i hi
  have hmain := ts_abs_eval_hasseDeriv_le_of_vanish V r t k _ B β x hVdeg hVH hB hβB hVvan hx
  rw [hVeval] at hmain
  -- the difference between `y` and `β`
  have hdiff : |∑ b ∈ Finset.range (s + 1), (y ^ b - β ^ b) * (hasseDeriv k (f b)).eval x| ≤
      (s + 1) * (|y - β| * (s * B ^ s) * ((r + 1) * (2 ^ r * H) * B ^ r)) := by
    calc |∑ b ∈ Finset.range (s + 1), (y ^ b - β ^ b) * (hasseDeriv k (f b)).eval x|
        ≤ ∑ b ∈ Finset.range (s + 1), |(y ^ b - β ^ b) * (hasseDeriv k (f b)).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b ∈ Finset.range (s + 1), |y - β| * (s * B ^ s) * ((r + 1) * (2 ^ r * H) * B ^ r) := by
          refine Finset.sum_le_sum (fun b hb => ?_)
          have hbs : b ≤ s := by have := Finset.mem_range.mp hb; omega
          rw [abs_mul]
          have h1 : |y ^ b - β ^ b| ≤ |y - β| * (s * B ^ s) := by
            refine (ts_abs_pow_sub_pow_le_mul y β B hB hyB hβB b).trans ?_
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have h2 : (b : ℝ) ≤ s := by exact_mod_cast hbs
            exact mul_le_mul h2 (pow_le_pow_right₀ hB hbs) (by positivity) (by positivity)
          have h3 : |(hasseDeriv k (f b)).eval x| ≤ (r + 1) * (2 ^ r * H) * B ^ r :=
            ts_abs_eval_le _ r _ B x (ts_natDegree_hasseDeriv_le _ r (hdeg b) k)
              (ts_abs_coeff_hasseDeriv_le _ r H (hdeg b) (hH b) k) hB hxB
          exact mul_le_mul h1 h3 (abs_nonneg _) (by positivity)
      _ = (s + 1) * (|y - β| * (s * B ^ s) * ((r + 1) * (2 ^ r * H) * B ^ r)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have hsplit : ∑ b ∈ Finset.range (s + 1), y ^ b * (hasseDeriv k (f b)).eval x =
      ∑ b ∈ Finset.range (s + 1), β ^ b * (hasseDeriv k (f b)).eval x +
        ∑ b ∈ Finset.range (s + 1), (y ^ b - β ^ b) * (hasseDeriv k (f b)).eval x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    ring
  have hc1 : (((r + 1) ^ 2 * 4 ^ r * (s + 1) : ℕ) : ℝ) ≤
      (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) := by
    have : (r + 1) ^ 2 * 4 ^ r * (s + 1) ≤ (r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (by nlinarith)
    exact_mod_cast this
  have hc2 : (((s + 1) * s * (r + 1) * 2 ^ r : ℕ) : ℝ) ≤
      (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) := by
    have h1 : 2 ^ r ≤ 4 ^ r := Nat.pow_le_pow_left (by norm_num) r
    have h2 : (s + 1) * s ≤ (s + 1) ^ 2 := by nlinarith
    have h3 : r + 1 ≤ (r + 1) ^ 2 := by nlinarith
    have : (s + 1) * s * (r + 1) * 2 ^ r ≤ (r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 :=
      calc (s + 1) * s * (r + 1) * 2 ^ r ≤ (s + 1) ^ 2 * (r + 1) ^ 2 * 4 ^ r :=
            Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h1
        _ = (r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 := by ring
    exact_mod_cast this
  have hxn : 0 ≤ |x - β| ^ (t - k) := by positivity
  have hyn : 0 ≤ |y - β| := abs_nonneg _
  rw [hsplit]
  calc |∑ b ∈ Finset.range (s + 1), β ^ b * (hasseDeriv k (f b)).eval x +
        ∑ b ∈ Finset.range (s + 1), (y ^ b - β ^ b) * (hasseDeriv k (f b)).eval x|
      ≤ |∑ b ∈ Finset.range (s + 1), β ^ b * (hasseDeriv k (f b)).eval x| +
        |∑ b ∈ Finset.range (s + 1), (y ^ b - β ^ b) * (hasseDeriv k (f b)).eval x| :=
        abs_add_le _ _
    _ ≤ |x - β| ^ (t - k) * ((r + 1) ^ 2 * 4 ^ r * ((s + 1) * (B ^ s * H)) * B ^ r) +
        (s + 1) * (|y - β| * (s * B ^ s) * ((r + 1) * (2 ^ r * H) * B ^ r)) :=
        add_le_add hmain hdiff
    _ = (((r + 1) ^ 2 * 4 ^ r * (s + 1) : ℕ) : ℝ) * P * |x - β| ^ (t - k) +
        (((s + 1) * s * (r + 1) * 2 ^ r : ℕ) : ℝ) * P * |y - β| := by
        rw [hP]; push_cast; ring
    _ ≤ (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * P * |x - β| ^ (t - k) +
        (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * P * |y - β| :=
        add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc1 hP0) hxn)
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc2 hP0) hyn)
    _ = _ := by ring

-- ===== Lower bound and the combined estimate =====

/-- Hasse derivatives commute with base change from the integers. -/
lemma ts_hasseDeriv_map_int {K : Type*} [CommRing K] (k : ℕ) (p : ℤ[X]) :
    hasseDeriv k (p.map (Int.castRingHom K)) = (hasseDeriv k p).map (Int.castRingHom K) := by
  ext n
  simp only [hasseDeriv_coeff, coeff_map, map_mul, map_natCast]

lemma ts_cast_eval_map_int (p : ℤ[X]) (x : ℚ) :
    (((p.map (Int.castRingHom ℚ)).eval x : ℚ) : ℝ) = (p.map (Int.castRingHom ℝ)).eval (x : ℝ) := by
  rw [eval_map, eval_map]
  have h := hom_eval₂ p (Int.castRingHom ℚ) (Rat.castHom ℝ) x
  rw [RingHom.ext_int ((Rat.castHom ℝ).comp (Int.castRingHom ℚ)) (Int.castRingHom ℝ)] at h
  exact h

lemma ts_isCoprime_num_den_int (y : ℚ) : IsCoprime y.num (y.den : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have := y.reduced
  simpa [Int.gcd, Nat.Coprime] using this

/-- Clearing denominators in the value of an integer polynomial at a rational point. -/
lemma ts_eval_map_mul_den_pow_int (f : ℤ[X]) (r : ℕ) (hdeg : f.natDegree ≤ r) (x : ℚ) :
    ∃ N : ℤ, (f.map (Int.castRingHom ℚ)).eval x * (x.den : ℚ) ^ r = N := by
  refine ⟨∑ a ∈ Finset.range (r + 1), f.coeff a * x.num ^ a * (x.den : ℤ) ^ (r - a), ?_⟩
  rw [eval_eq_sum_range' (n := r + 1) (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_of_le hdeg)),
    Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl (fun a ha => ?_)
  have ha' : a ≤ r := by have := Finset.mem_range.mp ha; omega
  have h1 : x ^ a * (x.den : ℚ) ^ r = (x.num : ℚ) ^ a * (x.den : ℚ) ^ (r - a) := by
    rw [← Rat.mul_den_eq_num x, mul_pow, mul_assoc, ← pow_add]
    congr 2; omega
  rw [coeff_map, eq_intCast, mul_assoc, h1, mul_assoc]

/-- A nonzero value of the auxiliary polynomial at a rational point is not too small. -/
lemma ts_lower_bound (F : ℕ → ℤ[X]) (r s k : ℕ) (hdeg : ∀ b, (F b).natDegree ≤ r) (x y : ℚ)
    (hne : ∑ b ∈ Finset.range (s + 1),
      y ^ b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x ≠ 0) :
    1 ≤ |∑ b ∈ Finset.range (s + 1),
      y ^ b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x| *
      ((x.den : ℚ) ^ r * (y.den : ℚ) ^ s) := by
  have hE : ∀ b, ∃ N : ℤ,
      ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x * (x.den : ℚ) ^ r = N :=
    fun b => ts_eval_map_mul_den_pow_int _ r
      ((natDegree_hasseDeriv_le _ k).trans ((Nat.sub_le _ _).trans (hdeg b))) x
  choose N hN using hE
  have hxd : (0 : ℚ) < x.den := by exact_mod_cast x.den_pos
  have hyd : (0 : ℚ) < y.den := by exact_mod_cast y.den_pos
  have hpos : (0 : ℚ) < (x.den : ℚ) ^ r * (y.den : ℚ) ^ s := by positivity
  have hint : (∑ b ∈ Finset.range (s + 1),
      y ^ b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x) *
      ((x.den : ℚ) ^ r * (y.den : ℚ) ^ s) =
      ((∑ b ∈ Finset.range (s + 1), y.num ^ b * (y.den : ℤ) ^ (s - b) * N b : ℤ) : ℚ) := by
    rw [Finset.sum_mul]
    push_cast
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb' : b ≤ s := by have := Finset.mem_range.mp hb; omega
    have h1 : y ^ b * (y.den : ℚ) ^ s = (y.num : ℚ) ^ b * (y.den : ℚ) ^ (s - b) := by
      rw [← Rat.mul_den_eq_num y, mul_pow, mul_assoc, ← pow_add]
      congr 2; omega
    rw [← hN b, ← h1]; ring
  have hNne : (∑ b ∈ Finset.range (s + 1), y.num ^ b * (y.den : ℤ) ^ (s - b) * N b : ℤ) ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hint
    exact hne ((mul_eq_zero.mp hint).resolve_right hpos.ne')
  have h2 : |∑ b ∈ Finset.range (s + 1),
      y ^ b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x| *
      ((x.den : ℚ) ^ r * (y.den : ℚ) ^ s) =
      ((|∑ b ∈ Finset.range (s + 1), y.num ^ b * (y.den : ℤ) ^ (s - b) * N b| : ℤ) : ℚ) := by
    rw [Int.cast_abs, ← hint, abs_mul, abs_of_pos hpos]
  rw [h2]
  exact_mod_cast Int.one_le_abs hNne

/-- A nonzero polynomial has a nonvanishing Hasse derivative at the order of vanishing. -/
lemma ts_exists_hasseDeriv_ne_zero (U : ℚ[X]) (hU : U ≠ 0) (x : ℚ) :
    ∃ k, (X - C x) ^ k ∣ U ∧ (hasseDeriv k U).eval x ≠ 0 := by
  refine ⟨U.rootMultiplicity x, pow_rootMultiplicity_dvd U x, fun h => ?_⟩
  have h1 : (X - C x) ^ (U.rootMultiplicity x + 1) ∣ U := by
    rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    intro d hd
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hd' | rfl
    · have h2 := pow_rootMultiplicity_dvd U x
      rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff] at h2
      exact h2 d hd'
    · rw [← taylor_apply, taylor_coeff]; exact h
  have h3 := (le_rootMultiplicity_iff hU).mpr h1
  omega

/-- The specialisation of the auxiliary polynomial at a rational with large denominator is
nonzero. -/
lemma ts_spec_ne_zero (F : ℕ → ℤ[X]) (s H : ℕ) (hF : ∃ b, F b ≠ 0) (hFs : ∀ b, s < b → F b = 0)
    (hH : ∀ b j, |(F b).coeff j| ≤ (H : ℤ)) (y : ℚ) (hy : H < y.den) :
    ∑ i : Fin (s + 1), C (y ^ (i : ℕ)) * (F i).map (Int.castRingHom ℚ) ≠ 0 := by
  intro hU
  obtain ⟨b₀, hb₀⟩ := hF
  have hb₀s : b₀ ≤ s := by
    by_contra h
    exact hb₀ (hFs b₀ (by omega))
  obtain ⟨a, ha⟩ : ∃ a, (F b₀).coeff a ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hb₀ (Polynomial.ext (fun n => by rw [h n, coeff_zero]))
  set R : ℤ[X] := ∑ b ∈ Finset.range (s + 1), monomial b ((F b).coeff a) with hR
  have hRc : ∀ j, R.coeff j = if j < s + 1 then (F j).coeff a else 0 := by
    intro j
    simp only [hR, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  have hRne : R ≠ 0 := by
    intro h0
    have := hRc b₀
    rw [h0, coeff_zero, if_pos (by omega)] at this
    exact ha this.symm
  have hRH : ∀ j, |R.coeff j| ≤ (H : ℤ) := by
    intro j
    rw [hRc]
    split_ifs
    · exact hH j a
    · rw [abs_zero]; positivity
  have hroot : (R.map (Int.castRingHom ℚ)).eval y = 0 := by
    have h1 := congrArg (fun p => p.coeff a) hU
    simp only [finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero, eq_intCast] at h1
    rw [Fin.sum_univ_eq_sum_range (fun b => y ^ b * ((F b).coeff a : ℚ)) (s + 1)] at h1
    rw [hR, Polynomial.map_sum, eval_finsetSum, ← h1]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [map_monomial, eval_monomial, eq_intCast, mul_comm]
  have hdvd : (X - C ((y.num : ℚ) / (y.den : ℚ))) ^ 1 ∣ R.map (Int.castRingHom ℚ) := by
    rw [pow_one, Rat.num_div_den, dvd_iff_isRoot]
    exact hroot
  have := pow_den_le_of_dvd R hRne H hRH y.num y.den y.den_pos (ts_isCoprime_num_den_int y) 1 hdvd
  rw [pow_one] at this
  omega

lemma ts_eval_hasseDeriv_spec (F : ℕ → ℤ[X]) (s k : ℕ) (g : ℕ → ℚ) (x : ℚ) :
    (hasseDeriv k (∑ i : Fin (s + 1), C (g i) * (F i).map (Int.castRingHom ℚ))).eval x =
      ∑ b ∈ Finset.range (s + 1), g b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x := by
  rw [← Fin.sum_univ_eq_sum_range
    (fun b => g b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x) (s + 1)]
  rw [map_sum, eval_finsetSum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← smul_eq_C_mul, map_smul, eval_smul, smul_eq_mul, ts_hasseDeriv_map_int]

/-- The two bounds for the value of the auxiliary polynomial, put together. -/
lemma ts_core (G : ℤ[X]) (hG : G.Monic) (β : ℝ) (hβ : aeval β G = 0) (hd : 0 < G.natDegree)
    (HG : ℕ) (hHG : ∀ j, |G.coeff j| ≤ (HG : ℤ)) (r s t : ℕ) (ht : 0 < t)
    (hdim : 2 * G.natDegree * t ≤ (r + 1) * (s + 1)) (x y : ℚ)
    (hx : |(x : ℝ) - β| ≤ 1) (hy : |(y : ℝ) - β| ≤ 1)
    (hden : (r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) < y.den) :
    ∃ k, x.den ^ k ≤ x.den ^ s * nvBound s r ((r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s)) ∧
      1 ≤ ((((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * ((|β| + 1) ^ (r + s) *
          (((r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) : ℕ) : ℝ))) *
        (|(x : ℝ) - β| ^ (t - k) + |(y : ℝ) - β|) * ((x.den : ℝ) ^ r * (y.den : ℝ) ^ s) := by
  obtain ⟨F, hF0, hFs, hFdeg, hFH, hFdvd⟩ := aux_poly G hG HG hHG r s t ht hd hdim
  set H : ℕ := (r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) with hHdef
  have hU := ts_spec_ne_zero F s H hF0 hFs hFH y hden
  obtain ⟨k, hkdvd, hkne⟩ := ts_exists_hasseDeriv_ne_zero _ hU x
  refine ⟨k, ?_, ?_⟩
  · have hkdvd' : (X - C ((x.num : ℚ) / (x.den : ℚ))) ^ k ∣
        ∑ i : Fin (s + 1), C (y ^ (i : ℕ)) * (F i).map (Int.castRingHom ℚ) := by
      rw [Rat.num_div_den]; exact hkdvd
    exact nonvanishing s r H (fun i => F i) (fun i => hFdeg i) (fun i j => hFH i j)
      (fun i => y ^ (i : ℕ)) x.num x.den x.den_pos (ts_isCoprime_num_den_int x) k hU hkdvd'
  · rw [ts_eval_hasseDeriv_spec F s k (fun b => y ^ b) x] at hkne
    have hlow := ts_lower_bound F r s k hFdeg x y hkne
    have hlowR : (1 : ℝ) ≤ |∑ b ∈ Finset.range (s + 1),
        (y : ℝ) ^ b * (hasseDeriv k ((F b).map (Int.castRingHom ℝ))).eval (x : ℝ)| *
        ((x.den : ℝ) ^ r * (y.den : ℝ) ^ s) := by
      have h1 : ((1 : ℚ) : ℝ) ≤ ((|∑ b ∈ Finset.range (s + 1),
          y ^ b * ((hasseDeriv k (F b)).map (Int.castRingHom ℚ)).eval x| *
          ((x.den : ℚ) ^ r * (y.den : ℚ) ^ s) : ℚ) : ℝ) := by exact_mod_cast hlow
      push_cast at h1
      simp only [ts_cast_eval_map_int] at h1
      simp only [ts_hasseDeriv_map_int]
      exact h1
    have hvan : ∀ i < t, ∑ b ∈ Finset.range (s + 1),
        β ^ b * (hasseDeriv i ((F b).map (Int.castRingHom ℝ))).eval β = 0 := by
      intro i hi
      obtain ⟨Q, hQ⟩ := hFdvd i hi
      have h1 := congrArg (aeval β) hQ
      rw [map_mul, hβ, zero_mul, map_sum] at h1
      rw [← h1]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [map_mul, map_pow, aeval_X, ts_hasseDeriv_map_int, eval_map, aeval_def, algebraMap_int_eq,
        mul_comm]
    have hup := ts_upper_bound (fun b => (F b).map (Int.castRingHom ℝ)) r s t k (H : ℝ) β x y
      (fun b => natDegree_map_le.trans (hFdeg b))
      (fun b a => by
        rw [coeff_map, eq_intCast, ← Int.cast_abs]
        exact_mod_cast hFH b a) hvan hx hy
    have hpos : (0 : ℝ) ≤ (x.den : ℝ) ^ r * (y.den : ℝ) ^ s := by positivity
    exact hlowR.trans (mul_le_mul_of_nonneg_right hup hpos)

-- ===== Choice of parameters and the theorem =====

/-- The height of the auxiliary polynomial is at most exponential in `r`. -/
lemma ts_aux_height_le (r s HG : ℕ) :
    (r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) ≤ (2 * (s + 1) * 2 * (1 + HG) ^ (s + 1)) ^ (r + 1) := by
  have h1 : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
  have h2 : s + 1 ≤ (s + 1) ^ (r + 1) := Nat.le_self_pow (by omega) _
  have h3 : 2 ^ r ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (1 + HG) ^ (r + s) ≤ ((1 + HG) ^ (s + 1)) ^ (r + 1) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by nlinarith [Nat.zero_le (s * r)])
  calc (r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s)
      ≤ 2 ^ (r + 1) * (s + 1) ^ (r + 1) * 2 ^ (r + 1) * ((1 + HG) ^ (s + 1)) ^ (r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4
    _ = _ := by rw [mul_pow, mul_pow, mul_pow]

/-- The bound of the non-vanishing lemma is at most exponential in `r`. -/
lemma ts_nvBound_le_pow (s r H A : ℕ) (hH : H ≤ A ^ (r + 1)) :
    nvBound s r H ≤ (((2 ^ (s + 1)) ^ 2 * 2 * A) ^ (2 ^ s)) ^ (r + 1) := by
  unfold nvBound
  rw [← pow_mul, mul_comm (2 ^ s) (r + 1), pow_mul]
  apply Nat.pow_le_pow_left
  have h1 : 2 ^ s * r + 1 ≤ (2 ^ (s + 1)) ^ (r + 1) := by
    have ha : 2 ^ s * r + 1 ≤ 2 ^ s * (r + 1) := by
      have := Nat.one_le_two_pow (n := s)
      nlinarith
    have hb : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
    calc 2 ^ s * r + 1 ≤ 2 ^ s * (r + 1) := ha
      _ ≤ 2 ^ s * 2 ^ (r + 1) := Nat.mul_le_mul_left _ hb
      _ = 2 ^ (s + (r + 1)) := (pow_add 2 s (r + 1)).symm
      _ ≤ 2 ^ ((s + 1) * (r + 1)) :=
          Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (s * r)])
      _ = (2 ^ (s + 1)) ^ (r + 1) := pow_mul 2 (s + 1) (r + 1)
  have h2 : 2 ≤ 2 ^ (r + 1) := Nat.le_self_pow (by omega) 2
  calc (2 ^ s * r + 1) ^ 2 * 2 * H
      ≤ ((2 ^ (s + 1)) ^ (r + 1)) ^ 2 * 2 ^ (r + 1) * A ^ (r + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left h1 2) h2) hH
    _ = ((2 ^ (s + 1)) ^ 2 * 2 * A) ^ (r + 1) := by
        rw [mul_pow, mul_pow, pow_right_comm (2 ^ (s + 1)) (r + 1) 2]

/-- The constant of the upper bound is at most exponential in `r`. -/
lemma ts_upper_const_le_pow (r s : ℕ) (B : ℝ) (hB : 1 ≤ B) (H A : ℕ) (hH : H ≤ A ^ (r + 1)) :
    (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * (B ^ (r + s) * (H : ℝ)) ≤
      (4 * 4 * ((s : ℝ) + 1) ^ 2 * B ^ (s + 1) * (A : ℝ)) ^ (r + 1) := by
  have hB0 : 0 ≤ B := by linarith
  have h1 : (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) ≤ ((4 * 4 * (s + 1) ^ 2 : ℕ) : ℝ) ^ (r + 1) := by
    have h : (r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 ≤ (4 * 4 * (s + 1) ^ 2) ^ (r + 1) := by
      have ha : (r + 1) ^ 2 ≤ 4 ^ (r + 1) := by
        have hb : r + 1 ≤ 2 ^ (r + 1) := Nat.lt_two_pow_self.le
        calc (r + 1) ^ 2 ≤ (2 ^ (r + 1)) ^ 2 := Nat.pow_le_pow_left hb 2
          _ = (2 ^ 2) ^ (r + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = 4 ^ (r + 1) := by norm_num
      have hc : 4 ^ r ≤ 4 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hd : (s + 1) ^ 2 ≤ ((s + 1) ^ 2) ^ (r + 1) := Nat.le_self_pow (by omega) _
      calc (r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2
          ≤ 4 ^ (r + 1) * 4 ^ (r + 1) * ((s + 1) ^ 2) ^ (r + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul ha hc) hd
        _ = _ := by rw [mul_pow, mul_pow]
    exact_mod_cast h
  have h2 : B ^ (r + s) ≤ (B ^ (s + 1)) ^ (r + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hB (by nlinarith [Nat.zero_le (s * r)])
  have h3 : (H : ℝ) ≤ (A : ℝ) ^ (r + 1) := by exact_mod_cast hH
  calc (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * (B ^ (r + s) * (H : ℝ))
      ≤ ((4 * 4 * (s + 1) ^ 2 : ℕ) : ℝ) ^ (r + 1) * ((B ^ (s + 1)) ^ (r + 1) * (A : ℝ) ^ (r + 1)) :=
        mul_le_mul h1 (mul_le_mul h2 h3 (by positivity) (by positivity)) (by positivity)
          (by positivity)
    _ = _ := by
        rw [← mul_pow, ← mul_pow]
        congr 1
        push_cast
        ring

/-- Taking logarithms in an inequality between products of powers. -/
lemma ts_log_ineq_of_pow_le (q A k s n : ℕ) (hq : 0 < q) (hA : 0 < A) (h : q ^ k ≤ q ^ s * A ^ n) :
    (k : ℝ) * Real.log q ≤ s * Real.log q + n * Real.log A := by
  have h' : (q : ℝ) ^ k ≤ (q : ℝ) ^ s * (A : ℝ) ^ n := by exact_mod_cast h
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have := Real.log_le_log (by positivity) h'
  rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    at this

/-- The comparison of the upper and the lower bound, in logarithmic form. -/
lemma ts_endgame_exp (κ a₅ q₁ q₂ M ξ υ : ℝ) (r s t k : ℕ) (hκ : 0 ≤ κ) (hq₁ : 1 ≤ q₁)
    (hq₂ : 0 < q₂) (hkt : k ≤ t) (htL : t * Real.log q₁ ≤ Real.log q₂)
    (hM : M ≤ Real.exp ((r + 1) * a₅)) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ q₁ ^ (-κ)) (hυ0 : 0 ≤ υ)
    (hυ : υ ≤ q₂ ^ (-κ)) (h : 1 ≤ M * (ξ ^ (t - k) + υ) * (q₁ ^ r * q₂ ^ s)) :
    0 ≤ (r + 1) * a₅ + Real.log 2 - κ * Real.log q₁ * (t - k) + r * Real.log q₁ +
      s * Real.log q₂ := by
  set L := Real.log q₁ with hLdef
  set L₂ := Real.log q₂ with hL₂def
  have hq₁0 : 0 < q₁ := by linarith
  have hL0 : 0 ≤ L := Real.log_nonneg hq₁
  have e1 : q₁ ^ (-κ) = Real.exp (-(κ * L)) := by
    rw [Real.rpow_def_of_pos hq₁0]; congr 1; ring
  have e2 : q₂ ^ (-κ) = Real.exp (-(κ * L₂)) := by
    rw [Real.rpow_def_of_pos hq₂]; congr 1; ring
  have e3 : q₁ ^ r = Real.exp (r * L) := by rw [Real.exp_nat_mul, Real.exp_log hq₁0]
  have e4 : q₂ ^ s = Real.exp (s * L₂) := by rw [Real.exp_nat_mul, Real.exp_log hq₂]
  have hsub : ((t - k : ℕ) : ℝ) = (t : ℝ) - k := Nat.cast_sub hkt
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h1 : ξ ^ (t - k) ≤ Real.exp (-(κ * L * (t - k))) := by
    calc ξ ^ (t - k) ≤ (Real.exp (-(κ * L))) ^ (t - k) :=
          pow_le_pow_left₀ hξ0 (hξ.trans (le_of_eq e1)) _
      _ = Real.exp (-(κ * L * (t - k))) := by
          rw [← Real.exp_nat_mul, hsub]; congr 1; ring
  have h2 : υ ≤ Real.exp (-(κ * L * (t - k))) := by
    refine (hυ.trans (le_of_eq e2)).trans (Real.exp_le_exp.mpr ?_)
    have h3 : L * ((t : ℝ) - k) ≤ L₂ := by nlinarith
    have h4 : κ * (L * ((t : ℝ) - k)) ≤ κ * L₂ := mul_le_mul_of_nonneg_left h3 hκ
    linarith
  have h3 : ξ ^ (t - k) + υ ≤ 2 * Real.exp (-(κ * L * (t - k))) := by linarith
  have h4 : 1 ≤ Real.exp ((r + 1) * a₅) * (2 * Real.exp (-(κ * L * (t - k)))) *
      (Real.exp (r * L) * Real.exp (s * L₂)) := by
    rw [← e3, ← e4]
    refine h.trans ?_
    have hD : 0 ≤ q₁ ^ r * q₂ ^ s := by positivity
    have hsum0 : 0 ≤ ξ ^ (t - k) + υ := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul hM h3 hsum0 (Real.exp_pos _).le) hD
  have h5 : Real.exp ((r + 1) * a₅) * (2 * Real.exp (-(κ * L * (t - k)))) *
      (Real.exp (r * L) * Real.exp (s * L₂)) =
      Real.exp ((r + 1) * a₅ + Real.log 2 - κ * L * (t - k) + r * L + s * L₂) := by
    have e : (r + 1) * a₅ + Real.log 2 - κ * L * (t - k) + r * L + s * L₂ =
        (r + 1) * a₅ + (Real.log 2 + -(κ * L * (t - k))) + (r * L + s * L₂) := by ring
    rw [e, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_log two_pos]
  rw [h5] at h4
  exact Real.one_le_exp_iff.mp h4

/-- The final contradiction between the linear inequalities. -/
lemma ts_final_contra (κ η ρ L L₂ a₄ a₅ c : ℝ) (s t r k : ℕ)
    (hη : 0 < η) (hρ : 0 ≤ ρ) (hκ : κ = η + ρ + s)
    (hL : 0 < L) (hL₂ : L₂ ≤ (t + 1) * L)
    (hr : (r : ℝ) ≤ ρ * t) (hr1 : (r : ℝ) + 1 ≤ c * t) (ht : 1 ≤ t)
    (ha₄ : 0 ≤ a₄) (ha₅ : 0 ≤ a₅)
    (hk : k * L ≤ s * L + (r + 1) * a₄)
    (hmain : k ≤ t → 0 ≤ (r + 1) * a₅ + Real.log 2 - κ * L * (t - k) + r * L + s * L₂)
    (hL4 : 4 * κ * (c * a₄) ≤ η * L)
    (hL5 : 4 * (c * a₅ + Real.log 2) ≤ η * L)
    (ht1 : 2 * s < t) (ht2 : 2 * (κ + 1) * s < η * t) : False := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hκ0 : 0 < κ := by rw [hκ]; linarith
  have hT : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hT0 : (0 : ℝ) ≤ t := by linarith
  have h3a : (r + 1) * a₄ ≤ c * t * a₄ := mul_le_mul_of_nonneg_right hr1 ha₄
  have h3 : 4 * κ * (k - s) ≤ η * t := by
    have h' : (k - s) * L ≤ c * t * a₄ := by linarith
    have h'' : 4 * κ * ((k - s) * L) ≤ 4 * κ * (c * t * a₄) :=
      mul_le_mul_of_nonneg_left h' (by positivity)
    have h''' : 4 * κ * (c * a₄) * t ≤ η * L * t := mul_le_mul_of_nonneg_right hL4 hT0
    have : 4 * κ * (k - s) * L ≤ η * t * L := by linarith
    exact le_of_mul_le_mul_right this hL
  have hηκ : η ≤ κ := by rw [hκ]; linarith
  have h4 : (k : ℝ) < t := by
    have h' : η * t ≤ κ * t := mul_le_mul_of_nonneg_right hηκ hT0
    have h'' : κ * (4 * ((k : ℝ) - s)) ≤ κ * t := by linarith
    have h''' : 4 * ((k : ℝ) - s) ≤ t := le_of_mul_le_mul_left h'' hκ0
    have : (2 * (s : ℝ)) < t := by exact_mod_cast ht1
    linarith
  have hkt : k ≤ t := by exact_mod_cast h4.le
  have hm := hmain hkt
  have h5a : (r + 1) * a₅ ≤ c * t * a₅ := mul_le_mul_of_nonneg_right hr1 ha₅
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h5b : Real.log 2 ≤ t * Real.log 2 := le_mul_of_one_le_left hlog2 hT
  have h5c : 4 * (c * a₅ + Real.log 2) * t ≤ η * L * t := mul_le_mul_of_nonneg_right hL5 hT0
  have h5d : s * L₂ ≤ s * ((t + 1) * L) := mul_le_mul_of_nonneg_left hL₂ hs0
  have h5 : (κ * (t - k)) * L ≤ (η * t / 4 + r + s * (t + 1)) * L := by linarith
  have h5' : κ * (t - k) ≤ η * t / 4 + r + s * (t + 1) := le_of_mul_le_mul_right h5 hL
  have h6 : κ * t = η * t + ρ * t + s * t := by rw [hκ]; ring
  linarith

/-- Rationals with bounded denominator in a bounded set are finite in number. -/
lemma ts_finite_rat_bdd (N : ℕ) (C : ℝ) : {z : ℚ | z.den < N ∧ |(z : ℝ)| ≤ C}.Finite := by
  set M : ℤ := ⌈C * N⌉ with hM
  have hsub : {z : ℚ | z.den < N ∧ |(z : ℝ)| ≤ C} ⊆
      (fun p : ℤ × ℕ => (p.1 : ℚ) / p.2) '' (Set.Icc (-M) M ×ˢ Set.Iio N) := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨(z.num, z.den), ⟨?_, hz1⟩, Rat.num_div_den z⟩
    have hden : (0 : ℝ) < z.den := by exact_mod_cast z.den_pos
    have hnum : ((z.num : ℤ) : ℝ) = (z : ℝ) * z.den := by
      have := congrArg (Rat.cast : ℚ → ℝ) (Rat.mul_den_eq_num z)
      push_cast at this
      exact this.symm
    have habs : |((z.num : ℤ) : ℝ)| ≤ C * N := by
      rw [hnum, abs_mul, abs_of_pos hden]
      have hC : 0 ≤ C := (abs_nonneg _).trans hz2
      have : (z.den : ℝ) ≤ N := by exact_mod_cast hz1.le
      exact mul_le_mul hz2 this hden.le hC
    have h1 : |((z.num : ℤ) : ℝ)| ≤ (M : ℝ) := habs.trans (Int.le_ceil _)
    have h2 : |z.num| ≤ M := by exact_mod_cast h1
    exact Set.mem_Icc.mpr (abs_le.mp h2)
  exact Set.Finite.subset (((Set.finite_Icc _ _).prod (Set.finite_Iio N)).image _) hsub

/-- An infinite set of approximations contains approximations with large denominator. -/
lemma ts_exists_large_den (β κ : ℝ) (hκ : 0 < κ)
    (hinf : {z : ℚ | |(z : ℝ) - β| < ((z.den : ℝ)) ^ (-κ)}.Infinite) (N : ℕ) :
    ∃ z : ℚ, |(z : ℝ) - β| < ((z.den : ℝ)) ^ (-κ) ∧ N ≤ z.den := by
  by_contra h
  simp only [not_exists, not_and, not_le] at h
  apply hinf
  refine (ts_finite_rat_bdd N (|β| + 1)).subset ?_
  intro z hz
  refine ⟨h z hz, ?_⟩
  have h1 : ((z.den : ℝ)) ^ (-κ) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast z.den_pos) (by linarith)
  have h2 : |(z : ℝ)| ≤ |(z : ℝ) - β| + |β| := by
    have := abs_add_le ((z : ℝ) - β) β
    rwa [sub_add_cancel] at this
  have hz' : |(z : ℝ) - β| < ((z.den : ℝ)) ^ (-κ) := hz
  linarith

/-- The contradiction obtained from two approximations with suitably large denominators. -/
lemma ts_two_approx_contra (G : ℤ[X]) (hG : G.Monic) (β : ℝ) (hβ : aeval β G = 0)
    (hd : 0 < G.natDegree) (HG : ℕ) (hHG : ∀ j, |G.coeff j| ≤ (HG : ℤ))
    (s : ℕ) (κ η : ℝ) (hη : 0 < η) (hκ : κ = η + 2 * (G.natDegree : ℝ) / (s + 1) + s)
    (x y : ℚ) (hx : |(x : ℝ) - β| < ((x.den : ℝ)) ^ (-κ))
    (hy : |(y : ℝ) - β| < ((y.den : ℝ)) ^ (-κ)) (t : ℕ)
    (hx2 : 2 ≤ x.den) (ht1 : 2 * s < t) (ht2 : 2 * (κ + 1) * s < η * t)
    (hty : x.den ^ t ≤ y.den) (hyt : y.den < x.den ^ (t + 1))
    (hLa : (2 * (G.natDegree : ℝ) + 1) *
      Real.log ((2 * (s + 1) * 2 * (1 + HG) ^ (s + 1) : ℕ) : ℝ) < Real.log x.den)
    (hL4 : 4 * κ * ((2 * (G.natDegree : ℝ) + 1) *
      Real.log (((((2 ^ (s + 1)) ^ 2 * 2 * (2 * (s + 1) * 2 * (1 + HG) ^ (s + 1))) ^ (2 ^ s) : ℕ) : ℝ)))
        ≤ η * Real.log x.den)
    (hL5 : 4 * ((2 * (G.natDegree : ℝ) + 1) *
      Real.log (4 * 4 * ((s : ℝ) + 1) ^ 2 * (|β| + 1) ^ (s + 1) *
        ((2 * (s + 1) * 2 * (1 + HG) ^ (s + 1) : ℕ) : ℝ)) + Real.log 2) ≤ η * Real.log x.den) :
    False := by
  set d := G.natDegree with hddef
  set A : ℕ := 2 * (s + 1) * 2 * (1 + HG) ^ (s + 1) with hA
  set A₄ : ℕ := ((2 ^ (s + 1)) ^ 2 * 2 * A) ^ (2 ^ s) with hA₄
  set B : ℝ := |β| + 1 with hB
  set A₅ : ℝ := 4 * 4 * ((s : ℝ) + 1) ^ 2 * B ^ (s + 1) * (A : ℝ) with hA₅
  set L : ℝ := Real.log x.den with hLdef
  have hA1 : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hA₄1 : 1 ≤ A₄ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hB1 : 1 ≤ B := by have := abs_nonneg β; linarith
  have hA1' : (1 : ℝ) ≤ A := by exact_mod_cast hA1
  have hA₅1 : 1 ≤ A₅ := by
    have h1 : (1 : ℝ) ≤ ((s : ℝ) + 1) ^ 2 := one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) s; linarith)
    have h2 : (1 : ℝ) ≤ B ^ (s + 1) := one_le_pow₀ hB1
    have h3 : (1 : ℝ) ≤ 4 * 4 * ((s : ℝ) + 1) ^ 2 := by linarith
    have h4 : (1 : ℝ) ≤ 4 * 4 * ((s : ℝ) + 1) ^ 2 * B ^ (s + 1) := one_le_mul_of_one_le_of_one_le h3 h2
    exact one_le_mul_of_one_le_of_one_le h4 hA1'
  have ha0 : 0 ≤ Real.log (A : ℝ) := Real.log_nonneg hA1'
  have ha₄0 : 0 ≤ Real.log (A₄ : ℝ) := Real.log_nonneg (by exact_mod_cast hA₄1)
  have ha₅0 : 0 ≤ Real.log A₅ := Real.log_nonneg hA₅1
  have hq₁pos : 0 < x.den := x.den_pos
  have hq₂pos : 0 < y.den := y.den_pos
  have hq₁r : (2 : ℝ) ≤ x.den := by exact_mod_cast hx2
  have hq₂r : (0 : ℝ) < y.den := by exact_mod_cast hq₂pos
  have hLpos : 0 < L := Real.log_pos (by linarith)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have ht0 : 0 < t := by omega
  have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hκ0 : 0 < κ := by
    have : 0 ≤ 2 * (d : ℝ) / (s + 1) := by positivity
    rw [hκ]; linarith
  -- the parameters `r`
  set r : ℕ := 2 * d * t / (s + 1) with hr
  have hr_le : r * (s + 1) ≤ 2 * d * t := Nat.div_mul_le_self _ _
  have hdim : 2 * d * t ≤ (r + 1) * (s + 1) := by
    have h1 := Nat.div_add_mod (2 * d * t) (s + 1)
    have h2 := Nat.mod_lt (2 * d * t) (Nat.succ_pos s)
    rw [← hr] at h1
    nlinarith
  have hrρ : (r : ℝ) ≤ 2 * (d : ℝ) / (s + 1) * t := by
    have h1 : (r : ℝ) * ((s : ℝ) + 1) ≤ 2 * d * t := by exact_mod_cast hr_le
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    exact h1
  have hr1 : (r : ℝ) + 1 ≤ (2 * (d : ℝ) + 1) * t := by
    have h1 : r ≤ 2 * d * t := (Nat.le_mul_of_pos_right r (Nat.succ_pos s)).trans hr_le
    have h2 : (r : ℝ) ≤ 2 * d * t := by exact_mod_cast h1
    linarith
  -- logarithms of the denominators
  have htL : t * L ≤ Real.log y.den := by
    have h1 : ((x.den : ℝ)) ^ t ≤ y.den := by exact_mod_cast hty
    have h2 := Real.log_le_log (by positivity) h1
    rwa [Real.log_pow] at h2
  have hL₂ : Real.log y.den ≤ (t + 1) * L := by
    have h1 : ((y.den : ℝ)) ≤ (x.den : ℝ) ^ (t + 1) := by exact_mod_cast hyt.le
    have h2 := Real.log_le_log hq₂r h1
    rw [Real.log_pow] at h2
    push_cast at h2
    exact h2
  -- the two approximations are within `1` of `β`
  have hx1 : |(x : ℝ) - β| ≤ 1 := hx.le.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith))
  have hy1 : |(y : ℝ) - β| ≤ 1 := hy.le.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hq₂pos) (by linarith))
  -- the height of the auxiliary polynomial is smaller than the second denominator
  have hHA := ts_aux_height_le r s HG
  rw [← hA] at hHA
  have hden : (r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) < y.den := by
    refine lt_of_le_of_lt hHA ?_
    have h1 : Real.log ((A : ℝ) ^ (r + 1)) < Real.log y.den := by
      rw [Real.log_pow]
      push_cast
      have h2 : ((r : ℝ) + 1) * Real.log A ≤ (2 * (d : ℝ) + 1) * t * Real.log A :=
        mul_le_mul_of_nonneg_right hr1 ha0
      have h3 : (2 * (d : ℝ) + 1) * Real.log A * t < L * t :=
        mul_lt_mul_of_pos_right hLa (by linarith)
      linarith
    have h4 : (A : ℝ) ^ (r + 1) < y.den := (Real.log_lt_log_iff (by positivity) hq₂r).mp h1
    exact_mod_cast h4
  obtain ⟨k, hk1, hk2⟩ := ts_core G hG β hβ hd HG hHG r s t ht0 hdim x y hx1 hy1 hden
  -- the order of vanishing is small
  have hk : k * L ≤ s * L + (r + 1) * Real.log (A₄ : ℝ) := by
    have h1 : x.den ^ k ≤ x.den ^ s * A₄ ^ (r + 1) :=
      hk1.trans (Nat.mul_le_mul_left _ (ts_nvBound_le_pow s r _ A hHA))
    have h2 := ts_log_ineq_of_pow_le x.den A₄ k s (r + 1) hq₁pos hA₄1 h1
    push_cast at h2
    exact h2
  -- the main inequality
  have hmain : k ≤ t → 0 ≤ (r + 1) * Real.log A₅ + Real.log 2 - κ * L * (t - k) + r * L +
      s * Real.log y.den := by
    intro hkt
    have hM : (((r + 1) ^ 2 * 4 ^ r * (s + 1) ^ 2 : ℕ) : ℝ) * (B ^ (r + s) *
        (((r + 1) * (s + 1) * 2 ^ r * (1 + HG) ^ (r + s) : ℕ) : ℝ)) ≤
        Real.exp ((r + 1) * Real.log A₅) := by
      refine (ts_upper_const_le_pow r s B hB1 _ A hHA).trans (le_of_eq ?_)
      have h1 : ((r : ℝ) + 1) = ((r + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [h1, Real.exp_nat_mul, Real.exp_log (by linarith)]
    exact ts_endgame_exp κ (Real.log A₅) x.den y.den _ _ _ r s t k hκ0.le (by linarith) hq₂r hkt htL
      hM (abs_nonneg _) hx.le (abs_nonneg _) hy.le hk2
  exact ts_final_contra κ η (2 * (d : ℝ) / (s + 1)) L (Real.log y.den) (Real.log (A₄ : ℝ))
    (Real.log A₅) (2 * (d : ℝ) + 1) s t r k hη (by positivity) hκ hLpos hL₂ hrρ hr1 ht0
    ha₄0 ha₅0 hk hmain hL4 hL5 ht1 ht2

theorem thue_siegel (G : ℤ[X]) (hG : G.Monic) (β : ℝ) (hβ : Polynomial.aeval β G = 0)
    (s : ℕ) (hs : 1 ≤ s) (κ : ℝ) (hκ : (2 * G.natDegree : ℝ) / (s + 1) + s < κ) :
    {z : ℚ | |(z : ℝ) - β| < ((z.den : ℝ)) ^ (-κ)}.Finite := by
  rcases Nat.eq_zero_or_pos G.natDegree with hd0 | hd
  · exfalso
    have h1 : G = 1 := eq_one_of_monic_natDegree_zero hG hd0
    rw [h1, map_one] at hβ
    exact one_ne_zero hβ
  by_contra hinf
  have hinf' : {z : ℚ | |(z : ℝ) - β| < ((z.den : ℝ)) ^ (-κ)}.Infinite := hinf
  -- a bound for the coefficients of `G`
  set HG : ℕ := ∑ j ∈ G.support, (G.coeff j).natAbs with hHGdef
  have hHG : ∀ j, |G.coeff j| ≤ (HG : ℤ) := by
    intro j
    by_cases hj : j ∈ G.support
    · have h1 : (G.coeff j).natAbs ≤ HG :=
        Finset.single_le_sum (f := fun j => (G.coeff j).natAbs) (fun _ _ => Nat.zero_le _) hj
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h1
    · rw [notMem_support_iff.mp hj, abs_zero]
      positivity
  set η : ℝ := κ - 2 * (G.natDegree : ℝ) / (s + 1) - s with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  have hκeq : κ = η + 2 * (G.natDegree : ℝ) / (s + 1) + s := by rw [hη]; ring
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hκ0 : 0 < κ := by
    have : 0 ≤ 2 * (G.natDegree : ℝ) / (s + 1) := by positivity
    linarith
  -- the three logarithmic constants
  set c : ℝ := 2 * (G.natDegree : ℝ) + 1 with hc
  set a : ℝ := Real.log ((2 * (s + 1) * 2 * (1 + HG) ^ (s + 1) : ℕ) : ℝ) with ha
  set a₄ : ℝ := Real.log (((((2 ^ (s + 1)) ^ 2 * 2 * (2 * (s + 1) * 2 * (1 + HG) ^ (s + 1))) ^ (2 ^ s) : ℕ) : ℝ))
    with ha₄
  set a₅ : ℝ := Real.log (4 * 4 * ((s : ℝ) + 1) ^ 2 * (|β| + 1) ^ (s + 1) *
        ((2 * (s + 1) * 2 * (1 + HG) ^ (s + 1) : ℕ) : ℝ)) with ha₅
  -- thresholds
  set L₀ : ℝ := |4 * κ * (c * a₄) / η| + |4 * (c * a₅ + Real.log 2) / η| + |c * a| + 1 with hL₀
  set Λ : ℕ := 2 * s + 1 + ⌈2 * (κ + 1) * s / η⌉₊ with hΛ
  obtain ⟨x, hx, hxden⟩ := ts_exists_large_den β κ hκ0 hinf' (⌈Real.exp L₀⌉₊ + 2)
  obtain ⟨y, hy, hyden⟩ := ts_exists_large_den β κ hκ0 hinf' (x.den ^ Λ)
  have hx2 : 2 ≤ x.den := by omega
  have hxr : (0 : ℝ) < x.den := by exact_mod_cast x.den_pos
  have hL : L₀ ≤ Real.log x.den := by
    rw [Real.le_log_iff_exp_le hxr]
    have h1 : Real.exp L₀ ≤ (⌈Real.exp L₀⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp L₀⌉₊ : ℕ) : ℝ) ≤ x.den := by exact_mod_cast (by omega : ⌈Real.exp L₀⌉₊ ≤ x.den)
    exact h1.trans h2
  set t : ℕ := Nat.log x.den y.den with ht
  have htΛ : Λ ≤ t := Nat.le_log_of_pow_le (by omega) hyden
  have hty : x.den ^ t ≤ y.den := Nat.pow_log_le_self _ y.den_pos.ne'
  have hyt : y.den < x.den ^ (t + 1) := Nat.lt_pow_succ_log_self (by omega) _
  have ht1 : 2 * s < t := by omega
  have ht2 : 2 * (κ + 1) * s < η * t := by
    have h1 : 2 * (κ + 1) * s / η ≤ (⌈2 * (κ + 1) * s / η⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈2 * (κ + 1) * s / η⌉₊ : ℕ) : ℝ) + 1 ≤ t := by
      have : ⌈2 * (κ + 1) * s / η⌉₊ + 1 ≤ t := by omega
      exact_mod_cast this
    have h3 : 2 * (κ + 1) * s / η < t := by linarith
    rw [div_lt_iff₀ hηpos] at h3
    linarith
  have habs1 := le_abs_self (4 * κ * (c * a₄) / η)
  have habs2 := le_abs_self (4 * (c * a₅ + Real.log 2) / η)
  have habs3 := le_abs_self (c * a)
  have hn1 := abs_nonneg (4 * κ * (c * a₄) / η)
  have hn2 := abs_nonneg (4 * (c * a₅ + Real.log 2) / η)
  have hn3 := abs_nonneg (c * a)
  have hLa : c * a < Real.log x.den := by linarith
  have hL4 : 4 * κ * (c * a₄) ≤ η * Real.log x.den := by
    have h1 : 4 * κ * (c * a₄) / η ≤ Real.log x.den := by linarith
    rw [div_le_iff₀ hηpos] at h1
    linarith
  have hL5 : 4 * (c * a₅ + Real.log 2) ≤ η * Real.log x.den := by
    have h1 : 4 * (c * a₅ + Real.log 2) / η ≤ Real.log x.den := by linarith
    rw [div_le_iff₀ hηpos] at h1
    linarith
  exact ts_two_approx_contra G hG β hβ hd HG hHG s κ η hηpos hκeq x y hx hy t hx2 ht1 ht2 hty hyt
    hLa hL4 hL5



/- ### Group-law formulas for x-coordinates, over any field

`gN`, `gM`, `gF0`, `gF1` are `dblN`, `dblM`, `asF0`, `asF1` over a general commutative ring
(`gF0 E s t`, `gF1 E s t` and `t ^ 2 - 4 * s` are the coordinates of Mathlib's
`WeierstrassCurve.addSubMap` at `![s, t, 1]`). -/

section GroupLaw

open WeierstrassCurve WeierstrassCurve.Affine

/-- Numerator of the duplication map on x-coordinates (any commutative ring). -/
def gN {R : Type*} [CommRing R] (E : WeierstrassCurve R) (x : R) : R :=
  x ^ 4 - E.b₄ * x ^ 2 - 2 * E.b₆ * x - E.b₈
/-- Denominator of the duplication map on x-coordinates (any commutative ring). -/
def gM {R : Type*} [CommRing R] (E : WeierstrassCurve R) (x : R) : R :=
  4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆
/-- First coordinate of the add-sub map, at `(s, t, 1)` (any commutative ring). -/
def gF0 {R : Type*} [CommRing R] (E : WeierstrassCurve R) (s t : R) : R :=
  s ^ 2 - E.b₄ * s - E.b₆ * t - E.b₈
/-- Second coordinate of the add-sub map, at `(s, t, 1)` (any commutative ring). -/
def gF1 {R : Type*} [CommRing R] (E : WeierstrassCurve R) (s t : R) : R :=
  2 * t * s + E.b₂ * s + E.b₄ * t + E.b₆

theorem dblN_eq_gN (E : WeierstrassCurve ℚ) (x : ℚ) : dblN E x = gN E x := rfl
theorem dblM_eq_gM (E : WeierstrassCurve ℚ) (x : ℚ) : dblM E x = gM E x := rfl
theorem asF0_eq_gF0 (E : WeierstrassCurve ℚ) (s t : ℚ) : asF0 E s t = gF0 E s t := rfl
theorem asF1_eq_gF1 (E : WeierstrassCurve ℚ) (s t : ℚ) : asF1 E s t = gF1 E s t := rfl

/-- Sum of the numerators of `x(P₁ + P₂)` and `x(P₁ - P₂)` (chord formula cleared of
denominators), on the curve. -/
theorem addsub_sum_poly {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂) :
    ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) +
      ((y₁ - E.toAffine.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.toAffine.negY x₂ y₂) * (x₁ - x₂) -
        (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) = gF1 E (x₁ * x₂) (x₁ + x₂) := by
  rw [Affine.equation_iff] at h₁ h₂
  simp only [gF1, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
  linear_combination 2 * h₁ + 2 * h₂

/-- Product of the numerators of `x(P₁ + P₂)` and `x(P₁ - P₂)`, on the curve. -/
theorem addsub_prod_poly {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x₁ y₁ x₂ y₂ : R}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂) :
    ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) *
      ((y₁ - E.toAffine.negY x₂ y₂) ^ 2 + E.a₁ * (y₁ - E.toAffine.negY x₂ y₂) * (x₁ - x₂) -
        (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) = (x₁ - x₂) ^ 2 * gF0 E (x₁ * x₂) (x₁ + x₂) := by
  rw [Affine.equation_iff] at h₁ h₂
  simp only [gF0, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, negY]
  linear_combination
    (E.a₁^2*x₁*x₂ - E.a₁^2*x₂^2 + E.a₁*E.a₃*x₁ - E.a₁*E.a₃*x₂ + E.a₁*x₁*y₁ - 2*E.a₁*x₂*y₂
      - E.a₂*x₁^2 + 4*E.a₂*x₁*x₂ - 2*E.a₂*x₂^2 + E.a₃*y₁ - 2*E.a₃*y₂ + E.a₄*x₁ + E.a₆ - x₁^3
      + 2*x₁^2*x₂ + 2*x₁*x₂^2 - 2*x₂^3 + y₁^2 - 2*y₂^2) * h₁ +
    (-E.a₁^2*x₁^2 + E.a₁^2*x₁*x₂ - E.a₁*E.a₃*x₁ + E.a₁*E.a₃*x₂ + E.a₁*x₂*y₂ - 4*E.a₂*x₁^2
      + 4*E.a₂*x₁*x₂ - E.a₂*x₂^2 + E.a₃*y₂ - 2*E.a₄*x₁ + E.a₄*x₂ - E.a₆ - 4*x₁^3 + 2*x₁^2*x₂
      + 2*x₁*x₂^2 - x₂^3 + y₂^2) * h₂

/-- On the curve, `gM E x` is the square of `2y + a₁x + a₃`. -/
theorem gM_eq_sq {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x y : R}
    (h : E.toAffine.Equation x y) : gM E x = (y - E.toAffine.negY x y) ^ 2 := by
  rw [Affine.equation_iff] at h
  simp only [gM, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
  linear_combination (-4 : R) * h

/-- Numerator of `x(2P)` (tangent formula cleared of denominators), on the curve. -/
theorem dbl_poly {R : Type*} [CommRing R] (E : WeierstrassCurve R) {x y : R}
    (h : E.toAffine.Equation x y) :
    (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) ^ 2 +
      E.a₁ * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) * (y - E.toAffine.negY x y) -
        (E.a₂ + x + x) * (y - E.toAffine.negY x y) ^ 2 = gN E x := by
  rw [Affine.equation_iff] at h
  simp only [gN, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, negY]
  linear_combination (-E.a₁ ^ 2 - 4 * E.a₂ - 8 * x) * h

variable {F : Type*} [Field F]

/-- The x-coordinates `x₃`, `x₄` of `P₁ + P₂` and `P₁ - P₂` (`x₁ ≠ x₂`) satisfy
`(x₁ - x₂)² x₃ x₄ = F₀(x₁x₂, x₁ + x₂)` and `(x₁ - x₂)² (x₃ + x₄) = F₁(x₁x₂, x₁ + x₂)`. -/
theorem addX_add_sub [DecidableEq F] (E : WeierstrassCurve F) {x₁ y₁ x₂ y₂ : F}
    (h₁ : E.toAffine.Equation x₁ y₁) (h₂ : E.toAffine.Equation x₂ y₂) (hx : x₁ ≠ x₂) :
    (x₁ - x₂) ^ 2 * (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) *
        E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))) =
      gF0 E (x₁ * x₂) (x₁ + x₂) ∧
    (x₁ - x₂) ^ 2 * (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂) +
        E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))) =
      gF1 E (x₁ * x₂) (x₁ + x₂) := by
  have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
  have hs := addsub_sum_poly E h₁ h₂
  have hp := addsub_prod_poly E h₁ h₂
  rw [slope_of_X_ne hx, slope_of_X_ne hx]
  generalize E.toAffine.negY x₂ y₂ = z at hs hp ⊢
  have hℓ : (y₁ - y₂) / (x₁ - x₂) * (x₁ - x₂) = y₁ - y₂ := div_mul_cancel₀ _ hd
  have hm : (y₁ - z) / (x₁ - x₂) * (x₁ - x₂) = y₁ - z := div_mul_cancel₀ _ hd
  generalize (y₁ - y₂) / (x₁ - x₂) = ℓ at hℓ ⊢
  generalize (y₁ - z) / (x₁ - x₂) = m at hm ⊢
  simp only [addX]
  have e3 : (x₁ - x₂) ^ 2 * (ℓ ^ 2 + E.a₁ * ℓ - E.a₂ - x₁ - x₂) =
      (y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    linear_combination (ℓ * (x₁ - x₂) + (y₁ - y₂) + E.a₁ * (x₁ - x₂)) * hℓ
  have e4 : (x₁ - x₂) ^ 2 * (m ^ 2 + E.a₁ * m - E.a₂ - x₁ - x₂) =
      (y₁ - z) ^ 2 + E.a₁ * (y₁ - z) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2 := by
    linear_combination (m * (x₁ - x₂) + (y₁ - z) + E.a₁ * (x₁ - x₂)) * hm
  constructor
  · apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    linear_combination ((x₁ - x₂) ^ 2 * (m ^ 2 + E.a₁ * m - E.a₂ - x₁ - x₂)) * e3 +
      ((y₁ - y₂) ^ 2 + E.a₁ * (y₁ - y₂) * (x₁ - x₂) - (E.a₂ + x₁ + x₂) * (x₁ - x₂) ^ 2) * e4 + hp
  · linear_combination e3 + e4 + hs

/-- Duplication on x-coordinates: if `P = (x, y)` is not 2-torsion then
`x(2P) * gM x = gN x` (and `gM x = (2y + a₁x + a₃)²`). -/
theorem addX_self [DecidableEq F] (E : WeierstrassCurve F) {x y : F}
    (h : E.toAffine.Equation x y) (hy : y ≠ E.toAffine.negY x y) :
    E.toAffine.addX x x (E.toAffine.slope x x y y) * gM E x = gN E x := by
  have hD : y - E.toAffine.negY x y ≠ 0 := sub_ne_zero.mpr hy
  have hM := gM_eq_sq E h
  have hN := dbl_poly E h
  rw [slope_of_Y_ne rfl hy, hM]
  generalize E.toAffine.negY x y = z at hD hN ⊢
  have hℓ : (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (y - z) * (y - z) =
      3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y := div_mul_cancel₀ _ hD
  generalize (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (y - z) = ℓ at hℓ ⊢
  simp only [addX]
  linear_combination (ℓ * (y - z) + (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) +
    E.a₁ * (y - z)) * hℓ + hN

/-- `HasX E P v`: the point `P` is affine with x-coordinate `v`. -/
def HasX (E : WeierstrassCurve F) (P : E.toAffine.Point) (v : F) : Prop :=
  ∃ (y : F) (h : E.toAffine.Nonsingular v y), P = Point.some v y h

theorem HasX.unique {E : WeierstrassCurve F} {P : E.toAffine.Point} {v v' : F}
    (h : HasX E P v) (h' : HasX E P v') : v = v' := by
  obtain ⟨y, hy, rfl⟩ := h
  obtain ⟨y', hy', e⟩ := h'
  exact (Point.some.inj e).1

theorem HasX.ne_zero {E : WeierstrassCurve F} {P : E.toAffine.Point} {v : F}
    (h : HasX E P v) : P ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := h
  exact Point.some_ne_zero hy

theorem hasX_some (E : WeierstrassCurve F) {x y : F} (h : E.toAffine.Nonsingular x y) :
    HasX E (Point.some x y h) x := ⟨y, h, rfl⟩

/-- Addition and subtraction of affine points with distinct x-coordinates, on x-coordinates. -/
theorem HasX.add_sub [DecidableEq F] {E : WeierstrassCurve F} {P Q : E.toAffine.Point} {x₁ x₂ : F}
    (hP : HasX E P x₁) (hQ : HasX E Q x₂) (hx : x₁ ≠ x₂) :
    ∃ x₃ x₄ : F, HasX E (P + Q) x₃ ∧ HasX E (P - Q) x₄ ∧
      (x₁ - x₂) ^ 2 * (x₃ * x₄) = gF0 E (x₁ * x₂) (x₁ + x₂) ∧
      (x₁ - x₂) ^ 2 * (x₃ + x₄) = gF1 E (x₁ * x₂) (x₁ + x₂) := by
  obtain ⟨y₁, h₁, rfl⟩ := hP
  obtain ⟨y₂, h₂, rfl⟩ := hQ
  have key := addX_add_sub E h₁.1 h₂.1 hx
  have hadd : HasX E (Point.some x₁ y₁ h₁ + Point.some x₂ y₂ h₂)
      (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ y₂)) := by
    rw [Point.add_of_X_ne hx]
    exact hasX_some E _
  have hsub : HasX E (Point.some x₁ y₁ h₁ - Point.some x₂ y₂ h₂)
      (E.toAffine.addX x₁ x₂ (E.toAffine.slope x₁ x₂ y₁ (E.toAffine.negY x₂ y₂))) := by
    rw [sub_eq_add_neg, Point.neg_some, Point.add_of_X_ne hx]
    exact hasX_some E _
  exact ⟨_, _, hadd, hsub, key.1, key.2⟩

/-- Duplication of an affine point whose double is affine, on x-coordinates. -/
theorem HasX.two [DecidableEq F] {E : WeierstrassCurve F} {P : E.toAffine.Point} {x₁ x₂ : F}
    (hP : HasX E P x₁) (h2 : HasX E (P + P) x₂) :
    gM E x₁ ≠ 0 ∧ x₂ * gM E x₁ = gN E x₁ := by
  obtain ⟨y₁, h₁, rfl⟩ := hP
  by_cases hy : y₁ = E.toAffine.negY x₁ y₁
  · rw [Point.add_self_of_Y_eq hy] at h2
    exact absurd rfl h2.ne_zero
  · rw [Point.add_self_of_Y_ne hy] at h2
    have hx := (hasX_some E _).unique h2
    constructor
    · rw [gM_eq_sq E h₁.1]
      exact pow_ne_zero 2 (sub_ne_zero.mpr hy)
    · rw [← hx]
      exact addX_self E h₁.1 hy

/-- An affine point that is not 2-torsion has an affine double. -/
theorem hasX_two_of_ne [DecidableEq F] {E : WeierstrassCurve F} {x y : F} (h : E.toAffine.Nonsingular x y)
    (hy : y ≠ E.toAffine.negY x y) :
    HasX E (Point.some x y h + Point.some x y h)
      (E.toAffine.addX x x (E.toAffine.slope x x y y)) := by
  rw [Point.add_self_of_Y_ne hy]
  exact hasX_some E _

end GroupLaw

/- ### The elliptic divisibility sequence side -/

section EDS

open WeierstrassCurve WeierstrassCurve.Affine

private lemma bridge_rel3 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (a b c : ℤ) :
    W (a + b) * W (a - b) * W c ^ 2 =
      W (a + c) * W (a - c) * W b ^ 2 - W (b + c) * W (b - c) * W a ^ 2 := by
  have h := hw.1 a b c
  simp only [IsEllipticNet.rel, add_zero] at h
  linear_combination h

private lemma bridge_rel1 {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have h := bridge_rel3 hw a b 1
  rw [h1, one_pow, mul_one] at h
  exact h

/-- Ward's sum identity for all `n ≥ 2`. -/
private lemma bridge_sum_identity {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W)
    (h0 : W 0 = 0) (h1 : W 1 = 1) (hnz : ∀ i : ℤ, i ≠ 0 → W i ≠ 0) :
    ∀ n : ℕ, 2 ≤ n →
      W 2 * W 3 * (W ((n : ℤ) + 2) * W ((n : ℤ) - 1) ^ 2 +
        W ((n : ℤ) - 2) * W ((n : ℤ) + 1) ^ 2 + W 2 ^ 2 * W (n : ℤ) ^ 3) =
      (W 4 + W 2 ^ 5) * W ((n : ℤ) - 1) * W (n : ℤ) * W ((n : ℤ) + 1) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [h0, h1]
    ring
  | succ n hn ih =>
    have hrel_hi : W ((n : ℤ) + 3) * W ((n : ℤ) - 1) =
        W ((n : ℤ) + 2) * W (n : ℤ) * W 2 ^ 2 - W 3 * W ((n : ℤ) + 1) ^ 2 := by
      have h := bridge_rel1 hw h1 ((n : ℤ) + 1) 2
      have h_a1 : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
      have h_a2 : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
      have h_a3 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
      have h_a4 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
      rw [h_a1, h_a2, h_a3, h_a4] at h
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hrel_lo : W ((n : ℤ) + 2) * W ((n : ℤ) - 2) =
        W ((n : ℤ) + 1) * W ((n : ℤ) - 1) * W 2 ^ 2 - W 3 * W (n : ℤ) ^ 2 := by
      have h := bridge_rel1 hw h1 (n : ℤ) 2
      simpa [show (2 : ℤ) + 1 = 3 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num, h1] using h
    have hwn1 : W ((n : ℤ) - 1) ≠ 0 := hnz ((n : ℤ) - 1) (by omega)
    have hcast : ((↑(n + 1) : ℤ)) = (n : ℤ) + 1 := by push_cast; ring
    rw [hcast]
    have h1' : (n : ℤ) + 1 + 2 = (n : ℤ) + 3 := by ring
    have h2' : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
    have h3' : (n : ℤ) + 1 - 2 = (n : ℤ) - 1 := by ring
    have h4' : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
    rw [h1', h2', h3', h4']
    apply mul_left_cancel₀ hwn1
    linear_combination W ((n : ℤ) + 2) * ih +
      W 2 * W 3 * W (n : ℤ) ^ 2 * hrel_hi - W 2 * W 3 * W ((n : ℤ) + 1) ^ 2 * hrel_lo

/-- `u m = W (m + 1) * W (m - 1) / W m ^ 2`, so that `x(mP) = x - u m`. -/
private def bridgeU (W : ℤ → ℤ) (m : ℤ) : ℚ := (W (m + 1) : ℚ) * (W (m - 1) : ℚ) / (W m : ℚ) ^ 2

/-- The values of `W 0`, `W 2`, `W 3`, `W 4` in terms of the curve. -/
private lemma bridge_consts {W : ℤ → ℤ} (E : WeierstrassCurve ℚ) (x y : ℚ)
    (hxy : E.toAffine.Equation x y) (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) :
    W 0 = 0 ∧ (W 2 : ℚ) = y - E.toAffine.negY x y ∧ (W 2 : ℚ) ^ 2 = dblM E x ∧
      (W 3 : ℚ) = x * dblM E x - dblN E x ∧
      (W 4 : ℚ) + (W 2 : ℚ) ^ 5 = (W 2 : ℚ) * (W 3 : ℚ) * (6 * x ^ 2 + E.b₂ * x + E.b₄) := by
  have h0 : (W 0 : ℚ) = 0 := by rw [hψ 0, ψ_zero, evalEval_zero]
  have h2 : (W 2 : ℚ) = y - E.toAffine.negY x y := by
    rw [hψ 2, ψ_two, ψ₂, evalEval_polynomialY]
    simp only [negY]
    ring
  have h22 : (W 2 : ℚ) ^ 2 = dblM E x := by
    rw [h2]
    exact (gM_eq_sq E hxy).symm
  have h3 : (W 3 : ℚ) = x * dblM E x - dblN E x := by
    rw [hψ 3, ψ_three, evalEval_C]
    simp only [Ψ₃, dblM, dblN, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
    ring
  have h4 : (W 4 : ℚ) = (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
      10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) *
        (W 2 : ℚ) := by
    rw [hψ 4, ψ_four, evalEval_mul, evalEval_C, ← ψ_two, ← hψ 2]
    simp only [preΨ₄, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_ofNat]
  refine ⟨by exact_mod_cast h0, h2, h22, h3, ?_⟩
  simp only [dblM, dblN] at h22 h3
  linear_combination h4 +
    (W 2 : ℚ) * ((W 2 : ℚ) ^ 2 + (4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆)) * h22 -
    (W 2 : ℚ) * (6 * x ^ 2 + E.b₂ * x + E.b₄) * h3 + (W 2 : ℚ) * x ^ 2 * E.b_relation

/-- Ward's sum identity in terms of `u`: for `m ≥ 2`,
`u m ^ 2 * (u (m + 1) + u (m - 1)) = (6x² + b₂x + b₄) * u m - dblM x`. -/
private lemma bridge_u_step {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hxy : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) :
    bridgeU W ((n : ℤ) + 2) ^ 2 * (bridgeU W ((n : ℤ) + 3) + bridgeU W ((n : ℤ) + 1)) =
      (6 * x ^ 2 + E.b₂ * x + E.b₄) * bridgeU W ((n : ℤ) + 2) - dblM E x := by
  obtain ⟨h0, -, h22, -, hK⟩ := bridge_consts E x y hxy hψ
  have hS := bridge_sum_identity hw h0 h1 hnz (n + 2) (by omega)
  have e1 : ((n + 2 : ℕ) : ℤ) + 2 = (n : ℤ) + 4 := by push_cast; ring
  have e2 : ((n + 2 : ℕ) : ℤ) - 1 = (n : ℤ) + 1 := by push_cast; ring
  have e3 : ((n + 2 : ℕ) : ℤ) - 2 = (n : ℤ) := by push_cast; ring
  have e4 : ((n + 2 : ℕ) : ℤ) + 1 = (n : ℤ) + 3 := by push_cast; ring
  have e5 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  rw [e1, e2, e3, e4, e5] at hS
  have hS' : (W 2 : ℚ) * (W 3 : ℚ) * ((W ((n : ℤ) + 4) : ℚ) * (W ((n : ℤ) + 1) : ℚ) ^ 2 +
      (W (n : ℤ) : ℚ) * (W ((n : ℤ) + 3) : ℚ) ^ 2 +
      (W 2 : ℚ) ^ 2 * (W ((n : ℤ) + 2) : ℚ) ^ 3) =
      ((W 4 : ℚ) + (W 2 : ℚ) ^ 5) * (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) + 2) : ℚ) *
        (W ((n : ℤ) + 3) : ℚ) := by exact_mod_cast hS
  have h23 : (W 2 : ℚ) * (W 3 : ℚ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr (hnz 2 (by norm_num)))
      (Int.cast_ne_zero.mpr (hnz 3 (by norm_num)))
  have hA : (W ((n : ℤ) + 3) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hB : (W ((n : ℤ) + 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hC : (W ((n : ℤ) + 2) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have i1 : (n : ℤ) + 2 + 1 = (n : ℤ) + 3 := by ring
  have i2 : (n : ℤ) + 2 - 1 = (n : ℤ) + 1 := by ring
  have i3 : (n : ℤ) + 3 + 1 = (n : ℤ) + 4 := by ring
  have i4 : (n : ℤ) + 3 - 1 = (n : ℤ) + 2 := by ring
  have i5 : (n : ℤ) + 1 + 1 = (n : ℤ) + 2 := by ring
  have i6 : (n : ℤ) + 1 - 1 = (n : ℤ) := by ring
  simp only [bridgeU, i1, i2, i3, i4, i5, i6]
  rw [← h22]
  generalize (W ((n : ℤ) + 3) : ℚ) = A at hS' hA ⊢
  generalize (W ((n : ℤ) + 1) : ℚ) = B at hS' hB ⊢
  generalize (W ((n : ℤ) + 2) : ℚ) = C at hS' hC ⊢
  generalize (W ((n : ℤ) + 4) : ℚ) = P at hS' ⊢
  generalize (W (n : ℤ) : ℚ) = Q at hS' ⊢
  rw [hK] at hS'
  have hS'' : P * B ^ 2 + Q * A ^ 2 + (W 2 : ℚ) ^ 2 * C ^ 3 =
      (6 * x ^ 2 + E.b₂ * x + E.b₄) * B * C * A := by
    apply mul_left_cancel₀ h23
    linear_combination hS'
  have l1 : (A * B / C ^ 2) ^ 2 * (P * C / A ^ 2 + C * Q / B ^ 2) =
      (P * B ^ 2 + Q * A ^ 2) / C ^ 3 := by
    field_simp
  have l2 : (6 * x ^ 2 + E.b₂ * x + E.b₄) * (A * B / C ^ 2) - (W 2 : ℚ) ^ 2 =
      ((6 * x ^ 2 + E.b₂ * x + E.b₄) * B * C * A - (W 2 : ℚ) ^ 2 * C ^ 3) / C ^ 3 := by
    field_simp
  rw [l1, l2]
  congr 1
  linear_combination hS''

/-- `X n = x - u n`, the x-coordinate of `n • P`. -/
private def bridgeX (W : ℤ → ℤ) (x : ℚ) (n : ℕ) : ℚ := x - bridgeU W (n : ℤ)

private lemma bridge_bU_ne_zero {W : ℤ → ℤ} (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) (m : ℤ)
    (hm : 2 ≤ m) : bridgeU W m ≠ 0 := by
  have hA : (W (m + 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hB : (W (m - 1) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hC : (W m : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero 2 hC)

private lemma bridge_bU_inj {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) (a b : ℤ) (hb : 0 < b) (hab : b < a) :
    bridgeU W a ≠ bridgeU W b := by
  have ha' : (W a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hb' : (W b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hp : (W (a + b) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hq : (W (a - b) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz _ (by omega))
  have hrel : (W (a + b) : ℚ) * (W (a - b) : ℚ) =
      (W (a + 1) : ℚ) * (W (a - 1) : ℚ) * (W b : ℚ) ^ 2 -
        (W (b + 1) : ℚ) * (W (b - 1) : ℚ) * (W a : ℚ) ^ 2 := by
    exact_mod_cast bridge_rel1 hw h1 a b
  intro h
  unfold bridgeU at h
  rw [div_eq_div_iff (pow_ne_zero 2 ha') (pow_ne_zero 2 hb')] at h
  exact mul_ne_zero hp hq (by linear_combination hrel + h)

/-- The step relation: `X (n + 3) + X (n + 1)` is given by the add-sub map at `X (n + 2)`, `x`. -/
private lemma bridge_X_step {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hxy : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) :
    (bridgeX W x (n + 2) - x) ^ 2 * (bridgeX W x (n + 3) + bridgeX W x (n + 1)) =
      gF1 E (bridgeX W x (n + 2) * x) (bridgeX W x (n + 2) + x) := by
  have hstep := bridge_u_step hw h1 E x y hxy hψ hnz n
  have e1 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  have e2 : ((n + 3 : ℕ) : ℤ) = (n : ℤ) + 3 := by push_cast; ring
  have e3 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  simp only [bridgeX, e1, e2, e3, gF1]
  simp only [dblM] at hstep
  linear_combination (-1 : ℚ) * hstep

/-- `n • P` is affine with x-coordinate `X n`, for all `n ≥ 1`. -/
private lemma bridge_hasX {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hns : E.toAffine.Nonsingular x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) :
    HasX E ((n + 1) • Point.some x y hns) (bridgeX W x (n + 1)) ∧
      HasX E ((n + 2) • Point.some x y hns) (bridgeX W x (n + 2)) := by
  have hxy : E.toAffine.Equation x y := hns.1
  obtain ⟨h0, h2, h22, h3, -⟩ := bridge_consts E x y hxy hψ
  have hP : HasX E (Point.some x y hns) x := hasX_some E hns
  induction n with
  | zero =>
    constructor
    · have hx1 : bridgeX W x (0 + 1) = x := by
        simp [bridgeX, bridgeU, h0]
      rw [hx1, zero_add, one_smul]
      exact hP
    · have hw2 : (W 2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (hnz 2 (by norm_num))
      have hy : y ≠ E.toAffine.negY x y := by
        intro hy
        rw [h2] at hw2
        exact hw2 (sub_eq_zero.mpr hy)
      have hd := hasX_two_of_ne hns hy
      have hf : E.toAffine.addX x x (E.toAffine.slope x x y y) * dblM E x = dblN E x :=
        addX_self E hxy hy
      have hx2 : bridgeX W x (0 + 2) = E.toAffine.addX x x (E.toAffine.slope x x y y) := by
        have hf' : E.toAffine.addX x x (E.toAffine.slope x x y y) * (W 2 : ℚ) ^ 2 =
            x * (W 2 : ℚ) ^ 2 - (W 3 : ℚ) := by
          rw [h3, h22]
          linear_combination hf
        have e1 : ((0 + 2 : ℕ) : ℤ) + 1 = 3 := by norm_num
        have e2 : ((0 + 2 : ℕ) : ℤ) - 1 = 1 := by norm_num
        have e3 : ((0 + 2 : ℕ) : ℤ) = 2 := by norm_num
        simp only [bridgeX, bridgeU]
        rw [e1, e2, e3, h1, Int.cast_one, mul_one, eq_comm, eq_sub_iff_add_eq,
          ← eq_sub_iff_add_eq', div_eq_iff (pow_ne_zero 2 hw2)]
        linear_combination hf'
      rw [hx2, zero_add, two_nsmul]
      exact hd
  | succ n ih =>
    obtain ⟨hprev, hcur⟩ := ih
    refine ⟨hcur, ?_⟩
    have hu : bridgeU W ((n : ℤ) + 2) ≠ 0 := bridge_bU_ne_zero hnz _ (by omega)
    have e2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
    have hne : bridgeX W x (n + 2) ≠ x := by
      intro h
      apply hu
      simp only [bridgeX, e2] at h
      linear_combination -h
    obtain ⟨x₃, x₄, h3', h4', -, hsum⟩ := hcur.add_sub hP hne
    have hadd : (n + 2) • Point.some x y hns + Point.some x y hns =
        (n + 1 + 2) • Point.some x y hns := (succ_nsmul _ _).symm
    have hsub : (n + 2) • Point.some x y hns - Point.some x y hns =
        (n + 1) • Point.some x y hns := by
      rw [show n + 2 = (n + 1) + 1 from rfl, succ_nsmul, add_sub_cancel_right]
    rw [hadd] at h3'
    rw [hsub] at h4'
    have hx4 : x₄ = bridgeX W x (n + 1) := h4'.unique hprev
    have hstep := bridge_X_step hw h1 E x y hxy hψ hnz n
    have hx3 : x₃ = bridgeX W x (n + 1 + 2) := by
      have hd : (bridgeX W x (n + 2) - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
      apply mul_left_cancel₀ hd
      rw [hx4] at hsum
      linear_combination hsum - hstep
    rw [← hx3]
    exact h3'

private lemma bridge_hasX' {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hns : E.toAffine.Nonsingular x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0)
    (n : ℕ) (hn : 0 < n) : HasX E (n • Point.some x y hns) (bridgeX W x n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact (bridge_hasX hw h1 E x y hns hψ hnz k).1

theorem bridge {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hΔ : E.Δ ≠ 0) (hxy : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) (hnz : ∀ n : ℤ, n ≠ 0 → W n ≠ 0) :
    IsMultSeq E (fun n : ℕ => x - (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ) / (W (n : ℤ) : ℚ) ^ 2) := by
  have hns : E.toAffine.Nonsingular x y :=
    (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hxy
  have H := bridge_hasX' hw h1 E x y hns hψ hnz
  show IsMultSeq E (bridgeX W x)
  constructor
  · intro a b hb hab
    have hne : bridgeX W x a ≠ bridgeX W x b := by
      intro h
      apply bridge_bU_inj hw h1 hnz (a : ℤ) (b : ℤ) (by exact_mod_cast hb) (by exact_mod_cast hab)
      simp only [bridgeX] at h
      linear_combination -h
    obtain ⟨x₃, x₄, h3, h4, hprod, hsum⟩ := (H a (by omega)).add_sub (H b hb) hne
    rw [← add_nsmul] at h3
    rw [sub_eq_add_neg, ← sub_nsmul _ hab.le] at h4
    have hx3 : x₃ = bridgeX W x (a + b) := h3.unique (H (a + b) (by omega))
    have hx4 : x₄ = bridgeX W x (a - b) := h4.unique (H (a - b) (by omega))
    rw [hx3, hx4] at hprod hsum
    exact ⟨hne, hprod, hsum⟩
  · intro a ha
    have h2 : HasX E (a • Point.some x y hns + a • Point.some x y hns) (bridgeX W x (2 * a)) := by
      rw [← add_nsmul, ← two_mul]
      exact H (2 * a) (by omega)
    exact (H a ha).two h2

end EDS



/- ### Heights of symmetric squares and of the add-sub map -/

/-- The height of `(u v : u + v : 1)` is `h(u) + h(v)` up to a constant. -/
private lemma hq_sym2 : ∃ C : ℝ, ∀ u v : ℚ,
    |Height.logHeight ![u * v, u + v, 1] - (Height.logHeight₁ u + Height.logHeight₁ v)| ≤ C := by
  obtain ⟨C, hC⟩ := Height.abs_logHeight_sym2_sub_le ℚ
  refine ⟨C, fun u v => ?_⟩
  have hu : ![u, (1 : ℚ)] ≠ 0 := fun h => by simpa using congrFun h 1
  have hv : ![v, (1 : ℚ)] ≠ 0 := fun h => by simpa using congrFun h 1
  have h := hC hu hv
  simpa [Height.logHeight₁_eq_logHeight] using h

/-- The add-sub map at `(s, t, 1)`. -/
private lemma hq_addSubMap_eval (E : WeierstrassCurve ℚ) (s t : ℚ) :
    (fun i => MvPolynomial.eval ![s, t, 1] (E.addSubMap i)) =
      ![asF0 E s t, asF1 E s t, t ^ 2 - 4 * s] := by
  funext i
  fin_cases i <;> simp [WeierstrassCurve.addSubMap, asF0, asF1]

/-- Mathlib's height bound for the add-sub map, at `(s, t, 1)`. -/
private lemma hq_addSub_bound (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ C : ℝ, ∀ s t : ℚ,
    |Height.logHeight ![asF0 E s t, asF1 E s t, t ^ 2 - 4 * s] -
      2 * Height.logHeight ![s, t, 1]| ≤ C := by
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  obtain ⟨C, hC⟩ := WeierstrassCurve.abs_logHeight_addSubMap_sub_two_mul_logHeight_le E
  refine ⟨C, fun s t => ?_⟩
  have h := hC ![s, t, 1]
  rwa [hq_addSubMap_eval] at h

/-- Quasi-parallelogram law for the heights of a multiple sequence. -/
private lemma hq_par (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ C : ℝ, ∀ X : ℕ → ℚ,
    IsMultSeq E X → ∀ a b : ℕ, 0 < b → b < a →
      |Height.logHeight₁ (X (a + b)) + Height.logHeight₁ (X (a - b)) -
        2 * Height.logHeight₁ (X a) - 2 * Height.logHeight₁ (X b)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hq_addSub_bound E hΔ
  obtain ⟨C₁, hC₁⟩ := hq_sym2
  refine ⟨C₀ + 3 * C₁, fun X hX a b hb hab => ?_⟩
  obtain ⟨hne, h0, h1⟩ := hX.1 a b hb hab
  have hc : (X a - X b) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne)
  have himg : ![asF0 E (X a * X b) (X a + X b), asF1 E (X a * X b) (X a + X b),
      (X a + X b) ^ 2 - 4 * (X a * X b)] =
      (X a - X b) ^ 2 • ![X (a + b) * X (a - b), X (a + b) + X (a - b), 1] := by
    rw [← h0, ← h1]
    funext i
    fin_cases i <;> simp
    ring
  have hA := hC₀ (X a * X b) (X a + X b)
  rw [himg, Height.logHeight_smul_eq_logHeight _ hc] at hA
  have hB := hC₁ (X (a + b)) (X (a - b))
  have hD := hC₁ (X a) (X b)
  rw [abs_le] at hA hB hD ⊢
  constructor <;> linarith [hA.1, hA.2, hB.1, hB.2, hD.1, hD.2]

/-- Duplication law for the heights of a multiple sequence. -/
private lemma hq_dbl (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) : ∃ C : ℝ, ∀ X : ℕ → ℚ,
    IsMultSeq E X → ∀ a : ℕ, 0 < a →
      |Height.logHeight₁ (X (2 * a)) - 4 * Height.logHeight₁ (X a)| ≤ C := by
  obtain ⟨C₀, hC₀⟩ := hq_addSub_bound E hΔ
  obtain ⟨C₁, hC₁⟩ := hq_sym2
  refine ⟨C₀ + 2 * C₁, fun X hX a ha => ?_⟩
  obtain ⟨hM, hN⟩ := hX.2 a ha
  have himg : ![asF0 E (X a * X a) (X a + X a), asF1 E (X a * X a) (X a + X a),
      (X a + X a) ^ 2 - 4 * (X a * X a)] =
      dblM E (X a) • ![X (2 * a), 1, 0] := by
    funext i
    fin_cases i
    · simp only [asF0, Fin.zero_eta, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul]
      rw [mul_comm (dblM E (X a)), hN, dblN]; ring
    · simp [asF1, dblM]; ring
    · simp; ring
  have hA := hC₀ (X a * X a) (X a + X a)
  rw [himg, Height.logHeight_smul_eq_logHeight _ hM, Height.logHeight_cons_cons_cons_zero,
    ← Height.logHeight₁_eq_logHeight] at hA
  have hD := hC₁ (X a) (X a)
  rw [abs_le] at hA hD ⊢
  constructor <;> linarith [hA.1, hA.2, hD.1, hD.2]

/- ### Tate's limit -/

/-- The limit `lim h(2^j n) / 4^j` exists and is within `C / 3` of `h n`. -/
private lemma hq_limit_exists (h : ℕ → ℝ) (C : ℝ)
    (hdbl : ∀ a : ℕ, 0 < a → |h (2 * a) - 4 * h a| ≤ C) (n : ℕ) (hn : 0 < n) :
    ∃ L : ℝ, Tendsto (fun j : ℕ => h (2 ^ j * n) / 4 ^ j) atTop (nhds L) ∧ |h n - L| ≤ C / 3 := by
  have hu : ∀ j : ℕ, dist (h (2 ^ j * n) / 4 ^ j) (h (2 ^ (j + 1) * n) / 4 ^ (j + 1)) ≤
      C / 4 * (1 / 4 : ℝ) ^ j := by
    intro j
    have h1 := hdbl (2 ^ j * n) (by positivity)
    have h2 : 2 * (2 ^ j * n) = 2 ^ (j + 1) * n := by ring
    rw [h2] at h1
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    have h3 : h (2 ^ j * n) / 4 ^ j - h (2 ^ (j + 1) * n) / 4 ^ (j + 1) =
        -(h (2 ^ (j + 1) * n) - 4 * h (2 ^ j * n)) / (4 * 4 ^ j) := by
      field_simp
      ring
    rw [Real.dist_eq, h3, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 4 * 4 ^ j),
      one_div, inv_pow, div_le_iff₀ (by positivity)]
    calc |h (2 ^ (j + 1) * n) - 4 * h (2 ^ j * n)| ≤ C := h1
      _ = C / 4 * (4 ^ j)⁻¹ * (4 * 4 ^ j) := by field_simp
  have hcs : CauchySeq (fun j : ℕ => h (2 ^ j * n) / 4 ^ j) :=
    cauchySeq_of_le_geometric (1 / 4) (C / 4) (by norm_num) hu
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨L, hL, ?_⟩
  have hd := dist_le_of_le_geometric_of_tendsto₀ (1 / 4) (C / 4) (by norm_num) hu hL
  simp only [pow_zero, one_mul, div_one, Real.dist_eq] at hd
  calc |h n - L| ≤ C / 4 / (1 - 1 / 4) := hd
    _ = C / 3 := by ring

/-- A function on positive integers satisfying a quasi-parallelogram law and a quasi-duplication
law is `c n ^ 2` up to a bounded error. -/
private lemma hq_tate (h : ℕ → ℝ) (C₁ C₂ : ℝ)
    (hpar : ∀ a b : ℕ, 0 < b → b < a → |h (a + b) + h (a - b) - 2 * h a - 2 * h b| ≤ C₁)
    (hdbl : ∀ a : ℕ, 0 < a → |h (2 * a) - 4 * h a| ≤ C₂) :
    ∃ c : ℝ, ∀ n : ℕ, 0 < n → |h n - c * (n : ℝ) ^ 2| ≤ C₂ / 3 := by
  choose! g hg using hq_limit_exists h C₂ hdbl
  -- exact duplication for the limit
  have gdbl : ∀ n : ℕ, 0 < n → g (2 * n) = 4 * g n := by
    intro n hn
    have h1 := (hg (2 * n) (by positivity)).1
    have h2 : Tendsto (fun j : ℕ => 4 * (h (2 ^ (j + 1) * n) / 4 ^ (j + 1))) atTop
        (nhds (4 * g n)) :=
      (((hg n hn).1).comp (tendsto_add_atTop_nat 1)).const_mul 4
    have h3 : (fun j : ℕ => h (2 ^ j * (2 * n)) / 4 ^ j) =
        fun j : ℕ => 4 * (h (2 ^ (j + 1) * n) / 4 ^ (j + 1)) := by
      funext j
      have : 2 ^ j * (2 * n) = 2 ^ (j + 1) * n := by ring
      rw [this]
      field_simp
      ring
    rw [h3] at h1
    exact tendsto_nhds_unique h1 h2
  -- exact parallelogram law for the limit
  have gpar : ∀ a b : ℕ, 0 < b → b < a → g (a + b) + g (a - b) - 2 * g a - 2 * g b = 0 := by
    intro a b hb hab
    have ha : 0 < a := by omega
    have h1 : Tendsto (fun j : ℕ => h (2 ^ j * (a + b)) / 4 ^ j + h (2 ^ j * (a - b)) / 4 ^ j -
        2 * (h (2 ^ j * a) / 4 ^ j) - 2 * (h (2 ^ j * b) / 4 ^ j)) atTop
        (nhds (g (a + b) + g (a - b) - 2 * g a - 2 * g b)) :=
      ((((hg (a + b) (by omega)).1.add (hg (a - b) (by omega)).1).sub
        ((hg a ha).1.const_mul 2)).sub ((hg b hb).1.const_mul 2))
    have h2 : Tendsto (fun j : ℕ => C₁ / (4 : ℝ) ^ j) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    refine tendsto_nhds_unique h1 (squeeze_zero_norm (fun j => ?_) h2)
    have hj : 0 < 2 ^ j := by positivity
    have h3 := hpar (2 ^ j * a) (2 ^ j * b) (by positivity) (by nlinarith)
    rw [← Nat.mul_add, ← Nat.mul_sub] at h3
    have h4 : (0 : ℝ) < 4 ^ j := by positivity
    have h5 : h (2 ^ j * (a + b)) / 4 ^ j + h (2 ^ j * (a - b)) / 4 ^ j -
        2 * (h (2 ^ j * a) / 4 ^ j) - 2 * (h (2 ^ j * b) / 4 ^ j) =
        (h (2 ^ j * (a + b)) + h (2 ^ j * (a - b)) - 2 * h (2 ^ j * a) - 2 * h (2 ^ j * b)) /
          4 ^ j := by ring
    rw [h5, Real.norm_eq_abs, abs_div, abs_of_pos h4]
    exact div_le_div_of_nonneg_right h3 h4.le
  -- hence the limit is a quadratic form
  have gsq : ∀ n : ℕ, g (n + 1) = ((n : ℝ) + 1) ^ 2 * g 1 ∧
      g (n + 2) = ((n : ℝ) + 2) ^ 2 * g 1 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by simp, ?_⟩
      have := gdbl 1 one_pos
      rw [mul_one] at this
      simp only [Nat.cast_zero, zero_add]
      rw [this]; norm_num
    | succ n ih =>
      refine ⟨by rw [show n + 1 + 1 = n + 2 from rfl, ih.2]; push_cast; ring, ?_⟩
      have := gpar (n + 2) 1 one_pos (by omega)
      rw [show n + 2 + 1 = n + 1 + 2 from rfl, show n + 2 - 1 = n + 1 from rfl, ih.1, ih.2] at this
      push_cast
      linarith
  refine ⟨g 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have := (hg (m + 1) hn).2
  rw [(gsq m).1] at this
  push_cast
  rw [mul_comm]
  exact this

/- ### The main statement -/

theorem height_quadratic (E : WeierstrassCurve ℚ) (hΔ : E.Δ ≠ 0) (X : ℕ → ℚ) (hX : IsMultSeq E X) :
    ∃ c C : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → |Height.logHeight₁ (X n) - c * (n : ℝ) ^ 2| ≤ C := by
  obtain ⟨C₁, hC₁⟩ := hq_par E hΔ
  obtain ⟨C₂, hC₂⟩ := hq_dbl E hΔ
  obtain ⟨c, hc⟩ := hq_tate (fun n => Height.logHeight₁ (X n)) C₁ C₂ (hC₁ X hX) (hC₂ X hX)
  refine ⟨c, C₂ / 3, ?_, hc⟩
  by_contra hc0
  have hc0' : c ≤ 0 := not_lt.mp hc0
  have hfin : {x : ℚ | Height.logHeight₁ x ≤ C₂ / 3}.Finite :=
    NumberField.finite_setOfPred_logHeight₁_le ℚ (C₂ / 3)
  have hinj : Function.Injective (fun n : ℕ => X (n + 1)) := by
    intro m n hmn
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hX.1 (n + 1) (m + 1) (by omega) (by omega)).1 hmn.symm
    · exact (hX.1 (m + 1) (n + 1) (by omega) (by omega)).1 hmn
  refine (Set.infinite_of_injective_forall_mem hinj fun n => ?_) hfin
  have h1 := (abs_le.mp (hc (n + 1) (by omega))).2
  have h2 : c * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0' (by positivity)
  show Height.logHeight₁ (X (n + 1)) ≤ C₂ / 3
  linarith


section Generic

variable {K : Type*} [Field K] [CharZero K] (b₂ b₄ b₆ b₈ : K)

/-- Numerator of the duplication map. -/
def tgN (x : K) : K := x ^ 4 - b₄ * x ^ 2 - 2 * b₆ * x - b₈
/-- Denominator of the duplication map. -/
def tgM (x : K) : K := 4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆
/-- Derivative of `tgN`. -/
def tgN' (x : K) : K := 4 * x ^ 3 - 2 * b₄ * x - 2 * b₆
/-- Derivative of `tgM`. -/
def tgM' (x : K) : K := 12 * x ^ 2 + 2 * b₂ * x + 2 * b₄
/-- Homogeneous form of `tgN`. -/
def thN (n m : K) : K := n ^ 4 - b₄ * n ^ 2 * m ^ 2 - 2 * b₆ * n * m ^ 3 - b₈ * m ^ 4
/-- Homogeneous form of `tgM`. -/
def thM (n m : K) : K := 4 * n ^ 3 * m + b₂ * n ^ 2 * m ^ 2 + 2 * b₄ * n * m ^ 3 + b₆ * m ^ 4

/-- The discriminant in terms of the `b`-invariants. -/
def tgΔ : K := -b₂ ^ 2 * b₈ - 8 * b₄ ^ 3 - 27 * b₆ ^ 2 + 9 * b₂ * b₄ * b₆

variable {b₂ b₄ b₆ b₈}

lemma gNM_bezout (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (x : K) :
    (-48 * x ^ 2 - 8 * b₂ * x + b₂ ^ 2 - 32 * b₄) * tgN b₄ b₆ b₈ x +
      (12 * x ^ 3 - b₂ * x ^ 2 - 10 * b₄ * x + b₂ * b₄ - 27 * b₆) * tgM b₂ b₄ b₆ x =
      tgΔ b₂ b₄ b₆ b₈ := by
  unfold tgN tgM tgΔ
  linear_combination (2 * b₂ * x + 8 * b₄ + 12 * x ^ 2) * hb

lemma gNM_no_common_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (x : K)
    (hN0 : tgN b₄ b₆ b₈ x = 0) (hM0 : tgM b₂ b₄ b₆ x = 0) : False := by
  apply hΔ
  rw [← gNM_bezout hb x, hN0, hM0]
  ring

lemma hN_eq (n m : K) (hm : m ≠ 0) : thN b₄ b₆ b₈ n m = m ^ 4 * tgN b₄ b₆ b₈ (n / m) := by
  unfold thN tgN
  field_simp

lemma hM_eq (n m : K) (hm : m ≠ 0) : thM b₂ b₄ b₆ n m = m ^ 4 * tgM b₂ b₄ b₆ (n / m) := by
  unfold thM tgM
  field_simp

lemma hNM_no_common_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (n m : K)
    (hN0 : thN b₄ b₆ b₈ n m = 0) (hM0 : thM b₂ b₄ b₆ n m = 0) : n = 0 ∧ m = 0 := by
  by_cases hm : m = 0
  · subst hm
    have : n ^ 4 = 0 := by simpa [thN] using hN0
    exact ⟨pow_eq_zero_iff (by norm_num) |>.mp this, rfl⟩
  · exfalso
    rw [hN_eq n m hm] at hN0
    rw [hM_eq n m hm] at hM0
    have h4 : m ^ 4 ≠ 0 := pow_ne_zero 4 hm
    exact gNM_no_common_zero hb hΔ (n / m) ((mul_eq_zero.mp hN0).resolve_left h4)
      ((mul_eq_zero.mp hM0).resolve_left h4)

lemma hM_wronskian (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (x : K) :
    4 * thM b₂ b₄ b₆ (tgN b₄ b₆ b₈ x) (tgM b₂ b₄ b₆ x) =
      tgM b₂ b₄ b₆ x * (tgN' b₄ b₆ x * tgM b₂ b₄ b₆ x - tgN b₄ b₆ b₈ x * tgM' b₂ b₄ x) ^ 2 := by
  unfold thM tgN tgM tgN' tgM'
  linear_combination
    ((4 * x ^ 3 + b₂ * x ^ 2 + 2 * b₄ * x + b₆) *
      (-4 * (b₂ ^ 2 * x ^ 6 + 6 * b₂ * b₄ * x ^ 5 + 7 * b₂ * b₆ * x ^ 4 + 4 * b₂ * b₈ * x ^ 3 +
          8 * b₂ * x ^ 7 + 8 * b₄ ^ 2 * x ^ 4 + 16 * b₄ * b₆ * x ^ 3 + 8 * b₄ * b₈ * x ^ 2 +
          28 * b₄ * x ^ 6 + 7 * b₆ ^ 2 * x ^ 2 + 6 * b₆ * b₈ * x + 38 * b₆ * x ^ 5 + b₈ ^ 2 +
          22 * b₈ * x ^ 4 + 13 * x ^ 8) +
        8 * x ^ 2 * (2 * x ^ 6 + b₂ * x ^ 5 + 5 * b₄ * x ^ 4 + 10 * b₆ * x ^ 3 + 10 * b₈ * x ^ 2 +
          (b₂ * b₈ - b₄ * b₆) * x + (b₄ * b₈ - b₆ ^ 2)) -
        4 * x ^ 4 * (4 * b₈ - b₂ * b₆ + b₄ ^ 2))) * hb

/-- A critical point of `tgN - c * tgM` over a non-critical value `c` cannot be a root. -/
lemma no_critical_root (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (c γ : K)
    (hc : tgM b₂ b₄ b₆ c ≠ 0) (h0 : tgN b₄ b₆ b₈ γ = c * tgM b₂ b₄ b₆ γ)
    (h1 : tgN' b₄ b₆ γ = c * tgM' b₂ b₄ γ) : False := by
  have hW : tgN' b₄ b₆ γ * tgM b₂ b₄ b₆ γ - tgN b₄ b₆ b₈ γ * tgM' b₂ b₄ γ = 0 := by
    rw [h0, h1]; ring
  have h2 := hM_wronskian hb γ
  rw [hW] at h2
  have h3 : thM b₂ b₄ b₆ (c * tgM b₂ b₄ b₆ γ) (tgM b₂ b₄ b₆ γ) = 0 := by
    rw [← h0]
    have h4 : (4 : K) ≠ 0 := by norm_num
    have h5 : 4 * thM b₂ b₄ b₆ (tgN b₄ b₆ b₈ γ) (tgM b₂ b₄ b₆ γ) = 0 := by rw [h2]; ring
    exact (mul_eq_zero.mp h5).resolve_left h4
  have h6 : thM b₂ b₄ b₆ (c * tgM b₂ b₄ b₆ γ) (tgM b₂ b₄ b₆ γ) =
      tgM b₂ b₄ b₆ γ ^ 4 * tgM b₂ b₄ b₆ c := by
    simp only [thM]
    rw [show tgM b₂ b₄ b₆ c = 4 * c ^ 3 + b₂ * c ^ 2 + 2 * b₄ * c + b₆ from rfl]
    ring
  rw [h6] at h3
  have hm : tgM b₂ b₄ b₆ γ = 0 := by
    rcases mul_eq_zero.mp h3 with h | h
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
    · exact absurd h hc
  exact gNM_no_common_zero hb hΔ γ (by rw [h0, hm, mul_zero]) hm

variable (b₂ b₄ b₆ b₈)

/-- Numerator and denominator of the `k`-fold duplication map, as polynomials. -/
noncomputable def tNM : ℕ → K[X] × K[X]
  | 0 => (X, 1)
  | k + 1 =>
    ((tNM k).1 ^ 4 - C b₄ * (tNM k).1 ^ 2 * (tNM k).2 ^ 2 - C (2 * b₆) * (tNM k).1 * (tNM k).2 ^ 3
        - C b₈ * (tNM k).2 ^ 4,
      C 4 * (tNM k).1 ^ 3 * (tNM k).2 + C b₂ * (tNM k).1 ^ 2 * (tNM k).2 ^ 2
        + C (2 * b₄) * (tNM k).1 * (tNM k).2 ^ 3 + C b₆ * (tNM k).2 ^ 4)

/-- The polynomial whose roots are the `x` with `[2^k] x = c`. -/
noncomputable def tG (k : ℕ) (c : K) : K[X] := (tNM b₂ b₄ b₆ b₈ k).1 - C c * (tNM b₂ b₄ b₆ b₈ k).2

variable {b₂ b₄ b₆ b₈}

lemma tNM_eval_succ (k : ℕ) (α : K) :
    ((tNM b₂ b₄ b₆ b₈ (k + 1)).1.eval α = thN b₄ b₆ b₈ ((tNM b₂ b₄ b₆ b₈ k).1.eval α)
        ((tNM b₂ b₄ b₆ b₈ k).2.eval α)) ∧
      ((tNM b₂ b₄ b₆ b₈ (k + 1)).2.eval α = thM b₂ b₄ b₆ ((tNM b₂ b₄ b₆ b₈ k).1.eval α)
        ((tNM b₂ b₄ b₆ b₈ k).2.eval α)) := by
  constructor
  · simp only [tNM, thN, eval_sub, eval_mul, eval_pow, eval_C]
  · simp only [tNM, thM, eval_add, eval_mul, eval_pow, eval_C]

lemma tNM_no_common_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (k : ℕ)
    (α : K) : ¬ ((tNM b₂ b₄ b₆ b₈ k).1.eval α = 0 ∧ (tNM b₂ b₄ b₆ b₈ k).2.eval α = 0) := by
  induction k with
  | zero => simp [tNM]
  | succ k ih =>
    rintro ⟨h1, h2⟩
    rw [(tNM_eval_succ k α).1] at h1
    rw [(tNM_eval_succ k α).2] at h2
    exact ih (hNM_no_common_zero hb hΔ _ _ h1 h2)

lemma tG_eval (k : ℕ) (c α : K) :
    (tG b₂ b₄ b₆ b₈ k c).eval α =
      (tNM b₂ b₄ b₆ b₈ k).1.eval α - c * (tNM b₂ b₄ b₆ b₈ k).2.eval α := by
  simp [tG]

lemma tG_derivative_eval (k : ℕ) (c α : K) :
    (derivative (tG b₂ b₄ b₆ b₈ k c)).eval α =
      (derivative (tNM b₂ b₄ b₆ b₈ k).1).eval α - c * (derivative (tNM b₂ b₄ b₆ b₈ k).2).eval α := by
  simp [tG]

lemma tG_succ_derivative_eval (k : ℕ) (c α : K) :
    (derivative (tG b₂ b₄ b₆ b₈ (k + 1) c)).eval α =
      (4 * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 3
          - 2 * b₄ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
          - 2 * b₆ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3
          - c * (12 * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 2 * (tNM b₂ b₄ b₆ b₈ k).2.eval α
            + 2 * b₂ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
            + 2 * b₄ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3))
        * (derivative (tNM b₂ b₄ b₆ b₈ k).1).eval α
      + (-2 * b₄ * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 2 * (tNM b₂ b₄ b₆ b₈ k).2.eval α
          - 6 * b₆ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
          - 4 * b₈ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3
          - c * (4 * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 3
            + 2 * b₂ * (tNM b₂ b₄ b₆ b₈ k).1.eval α ^ 2 * (tNM b₂ b₄ b₆ b₈ k).2.eval α
            + 6 * b₄ * (tNM b₂ b₄ b₆ b₈ k).1.eval α * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 2
            + 4 * b₆ * (tNM b₂ b₄ b₆ b₈ k).2.eval α ^ 3))
        * (derivative (tNM b₂ b₄ b₆ b₈ k).2).eval α := by
  simp only [tG, tNM, derivative_sub, derivative_add, derivative_mul, derivative_pow, derivative_C,
    eval_sub, eval_add, eval_mul, eval_pow, eval_C, zero_mul, zero_add]
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one]
  ring

/-- Every root of `tG k c` is simple, as soon as `c` is not a critical value of duplication. -/
theorem tG_root_simple (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (k : ℕ) :
    ∀ c α : K, tgM b₂ b₄ b₆ c ≠ 0 → (tG b₂ b₄ b₆ b₈ k c).eval α = 0 →
      (derivative (tG b₂ b₄ b₆ b₈ k c)).eval α ≠ 0 := by
  induction k with
  | zero =>
    intro c α _ _
    simp [tG, tNM]
  | succ k ih =>
    intro c α hc hroot
    set n := (tNM b₂ b₄ b₆ b₈ k).1.eval α with hn
    set m := (tNM b₂ b₄ b₆ b₈ k).2.eval α with hm
    set n' := (derivative (tNM b₂ b₄ b₆ b₈ k).1).eval α with hn'
    set m' := (derivative (tNM b₂ b₄ b₆ b₈ k).2).eval α with hm'
    rw [tG_eval, (tNM_eval_succ k α).1, (tNM_eval_succ k α).2, ← hn, ← hm] at hroot
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0] at hroot
      have hn4 : n ^ 4 = 0 := by simpa [thN, thM] using hroot
      exact tNM_no_common_zero hb hΔ k α ⟨pow_eq_zero_iff (by norm_num) |>.mp hn4, h0⟩
    set γ := n / m with hγ
    have hnγ : n = γ * m := by rw [hγ, div_mul_cancel₀ _ hm0]
    have h4 : m ^ 4 ≠ 0 := pow_ne_zero 4 hm0
    have hγroot : tgN b₄ b₆ b₈ γ = c * tgM b₂ b₄ b₆ γ := by
      rw [hN_eq n m hm0, hM_eq n m hm0, ← hγ] at hroot
      have : m ^ 4 * (tgN b₄ b₆ b₈ γ - c * tgM b₂ b₄ b₆ γ) = 0 := by linear_combination hroot
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h4)
    have hγM : tgM b₂ b₄ b₆ γ ≠ 0 := by
      intro h0
      exact gNM_no_common_zero hb hΔ γ (by rw [hγroot, h0, mul_zero]) h0
    have hk : (tG b₂ b₄ b₆ b₈ k γ).eval α = 0 := by
      rw [tG_eval, ← hn, ← hm, hnγ]; ring
    have hih := ih γ α hγM hk
    rw [tG_derivative_eval, ← hn', ← hm'] at hih
    have hcrit : tgN' b₄ b₆ γ - c * tgM' b₂ b₄ γ ≠ 0 := by
      intro h0
      exact no_critical_root hb hΔ c γ hc hγroot (sub_eq_zero.mp h0)
    rw [tG_succ_derivative_eval, ← hn, ← hm, ← hn', ← hm']
    have key : (4 * n ^ 3 - 2 * b₄ * n * m ^ 2 - 2 * b₆ * m ^ 3
          - c * (12 * n ^ 2 * m + 2 * b₂ * n * m ^ 2 + 2 * b₄ * m ^ 3)) * n'
        + (-2 * b₄ * n ^ 2 * m - 6 * b₆ * n * m ^ 2 - 4 * b₈ * m ^ 3
          - c * (4 * n ^ 3 + 2 * b₂ * n ^ 2 * m + 6 * b₄ * n * m ^ 2 + 4 * b₆ * m ^ 3)) * m'
        = m ^ 3 * (tgN' b₄ b₆ γ - c * tgM' b₂ b₄ γ) * (n' - γ * m') := by
      have e : tgN b₄ b₆ b₈ γ - c * tgM b₂ b₄ b₆ γ = 0 := sub_eq_zero.mpr hγroot
      rw [hnγ]
      unfold tgN tgM at e
      unfold tgN' tgM'
      linear_combination (4 * m ^ 3 * m') * e
    rw [key]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hm0) hcrit) hih

lemma tG_ne_zero (hb : 4 * b₈ = b₂ * b₆ - b₄ ^ 2) (hΔ : tgΔ b₂ b₄ b₆ b₈ ≠ 0) (k : ℕ) (c : K)
    (hc : tgM b₂ b₄ b₆ c ≠ 0) : tG b₂ b₄ b₆ b₈ k c ≠ 0 := by
  intro h
  have := tG_root_simple hb hΔ k c 0 hc (by rw [h, eval_zero])
  rw [h, derivative_zero, eval_zero] at this
  exact this rfl

end Generic


section Arch

/-- Thue–Siegel for a real root of a nonzero rational polynomial, with a multiplicative constant. -/
theorem thue_siegel_rat (g : ℚ[X]) (hg : g ≠ 0) (β : ℝ) (hβ : aeval β g = 0) (s : ℕ) (hs : 1 ≤ s)
    (κ : ℝ) (hκ : (2 * g.natDegree : ℝ) / (s + 1) + s < κ) :
    ∃ L : ℝ, 0 < L ∧ {z : ℚ | |(z : ℝ) - β| < L * ((z.den : ℝ)) ^ (-κ)}.Finite := by
  set p : ℤ[X] := IsLocalization.integerNormalization (nonZeroDivisors ℤ) g with hp
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, IsFractionRing.integerNormalization_eq_zero_iff]
    exact hg
  have hproot : aeval β p = 0 := IsLocalization.integerNormalization_aeval_eq_zero _ g hβ
  have hpdeg : p.natDegree ≤ g.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N thN
    have h1 : N ∉ g.support := by
      rw [notMem_support_iff]
      exact coeff_eq_zero_of_natDegree_lt thN
    exact notMem_support_iff.mp (fun h => h1 (IsLocalization.integerNormalization_support _ g h))
  set a : ℤ := p.leadingCoeff with ha
  have ha0 : a ≠ 0 := leadingCoeff_ne_zero.mpr hp0
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
  set G : ℤ[X] := p.integralNormalization with hG
  have hGm : G.Monic := monic_integralNormalization hp0
  have hGdeg : G.natDegree = p.natDegree := natDegree_integralNormalization
  have hGroot : aeval ((a : ℝ) * β) G = 0 := by
    have := integralNormalization_aeval_eq_zero (f := p) (z := β) hproot
      (fun x hx => by simpa using hx)
    simpa [ha, hG] using this
  have hκ' : (2 * G.natDegree : ℝ) / (s + 1) + s < κ := by
    refine lt_of_le_of_lt ?_ hκ
    have h1 : (G.natDegree : ℝ) ≤ g.natDegree := by
      rw [hGdeg]; exact_mod_cast hpdeg
    have h2 : (0 : ℝ) < (s : ℝ) + 1 := by positivity
    gcongr
  have hfin := thue_siegel G hGm ((a : ℝ) * β) hGroot s hs κ hκ'
  have hκpos : 0 < κ := by
    have h1 : (0 : ℝ) ≤ (2 * g.natDegree : ℝ) / (s + 1) := by positivity
    have h2 : (1 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  refine ⟨1 / |(a : ℝ)|, by positivity, ?_⟩
  have hinj : Set.InjOn (fun z : ℚ => (a : ℚ) * z)
      ((fun z : ℚ => (a : ℚ) * z) ⁻¹' {z : ℚ | |(z : ℝ) - (a : ℝ) * β| < ((z.den : ℝ)) ^ (-κ)}) := by
    intro z _ w _ h
    have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha0
    exact mul_left_cancel₀ haQ h
  refine (hfin.preimage hinj).subset ?_
  intro z hz
  simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hz ⊢
  have hden : ((a : ℚ) * z).den ≤ z.den := by
    have h1 := Rat.mul_den_dvd (a : ℚ) z
    have h2 : ((a : ℚ)).den = 1 := Rat.den_intCast a
    rw [h2, one_mul] at h1
    exact Nat.le_of_dvd z.den_pos h1
  have hden' : ((z.den : ℝ)) ^ (-κ) ≤ ((((a : ℚ) * z).den : ℝ)) ^ (-κ) := by
    apply Real.rpow_le_rpow_of_nonpos
    · exact_mod_cast ((a : ℚ) * z).den_pos
    · exact_mod_cast hden
    · linarith
  have habs : |(((a : ℚ) * z : ℚ) : ℝ) - (a : ℝ) * β| = |(a : ℝ)| * |(z : ℝ) - β| := by
    push_cast
    rw [← mul_sub, abs_mul]
  rw [habs]
  have hapos : 0 < |(a : ℝ)| := abs_pos.mpr haR
  calc |(a : ℝ)| * |(z : ℝ) - β| < |(a : ℝ)| * (1 / |(a : ℝ)| * ((z.den : ℝ)) ^ (-κ)) :=
        mul_lt_mul_of_pos_left hz hapos
    _ = ((z.den : ℝ)) ^ (-κ) := by field_simp
    _ ≤ _ := hden'

/-- Near a simple real root, a small value of the polynomial forces closeness to the root. -/
lemma near_simple_root (g : ℝ[X]) (β : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ξ : ℝ, |ξ - β| < δ → g.eval β = 0 →
      |(derivative g).eval β| / 2 * |ξ - β| ≤ |g.eval ξ| := by
  by_cases hroot : g.eval β = 0
  · set h : ℝ[X] := g /ₘ (X - C β) with hh
    have hfac : (X - C β) * h = g := mul_divByMonic_eq_iff_isRoot.mpr hroot
    have hder : (derivative g).eval β = h.eval β := by
      rw [← hfac, derivative_mul]
      simp
    have hcont : ContinuousAt (fun ξ => h.eval ξ) β := h.continuous.continuousAt
    by_cases hd : h.eval β = 0
    · refine ⟨1, one_pos, fun ξ _ _ => ?_⟩
      rw [hder, hd]
      simp
    · have hpos : 0 < |h.eval β| / 2 := by positivity
      obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousAt_iff.mp hcont (|h.eval β| / 2) hpos
      refine ⟨δ, hδ, fun ξ hξ _ => ?_⟩
      have h1 := hδ' (by rwa [Real.dist_eq])
      rw [Real.dist_eq] at h1
      have h2 : |h.eval β| / 2 ≤ |h.eval ξ| := by
        have := abs_sub_abs_le_abs_sub (h.eval β) (h.eval ξ)
        rw [abs_sub_comm] at this
        linarith
      have h3 : g.eval ξ = (ξ - β) * h.eval ξ := by
        rw [← hfac]; simp
      rw [h3, abs_mul, hder, mul_comm]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  · exact ⟨1, one_pos, fun ξ _ h => absurd h hroot⟩

/-- A polynomial with only simple real roots: on a bounded set, a small value forces closeness
to a real root, linearly. -/
theorem near_root (g : ℝ[X]) (hg : g ≠ 0)
    (hs : ∀ β : ℝ, g.eval β = 0 → (derivative g).eval β ≠ 0) (B : ℝ) :
    ∃ c₀ K : ℝ, 0 < c₀ ∧ 0 ≤ K ∧ ∀ ξ : ℝ, |ξ| ≤ B → |g.eval ξ| < c₀ →
      ∃ β : ℝ, g.eval β = 0 ∧ |ξ - β| ≤ K * |g.eval ξ| := by
  classical
  choose δ hδpos hδ using near_simple_root g
  set R : Finset ℝ := g.roots.toFinset with hR
  have hRmem : ∀ β : ℝ, β ∈ R ↔ g.eval β = 0 := by
    intro β
    rw [hR, Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
  set S : Set ℝ := {ξ | |ξ| ≤ B ∧ ∀ β ∈ R, δ β ≤ |ξ - β|} with hS
  have hSclosed : IsClosed S := by
    have h1 : IsClosed {ξ : ℝ | |ξ| ≤ B} := isClosed_le continuous_abs continuous_const
    have h2 : IsClosed {ξ : ℝ | ∀ β ∈ R, δ β ≤ |ξ - β|} := by
      have : {ξ : ℝ | ∀ β ∈ R, δ β ≤ |ξ - β|} = ⋂ β ∈ R, {ξ : ℝ | δ β ≤ |ξ - β|} := by
        ext ξ; simp
      rw [this]
      exact isClosed_biInter (fun β _ =>
        isClosed_le continuous_const (continuous_abs.comp (continuous_id.sub continuous_const)))
    exact h1.inter h2
  have hScompact : IsCompact S := by
    apply (isCompact_closedBall (0 : ℝ) B).of_isClosed_subset hSclosed
    intro ξ hξ
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
    exact hξ.1
  have hSpos : ∀ ξ ∈ S, 0 < |g.eval ξ| := by
    intro ξ hξ
    rw [abs_pos]
    intro h0
    have := hξ.2 ξ ((hRmem ξ).mpr h0)
    rw [sub_self, abs_zero] at this
    exact absurd (hδpos ξ) (not_lt.mpr this)
  obtain ⟨c₀, hc₀, hc₀'⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ξ ∈ S, c₀ ≤ |g.eval ξ| := by
    rcases S.eq_empty_or_nonempty with hempty | hne
    · exact ⟨1, one_pos, fun ξ hξ => by rw [hempty] at hξ; exact absurd hξ (Set.notMem_empty ξ)⟩
    · obtain ⟨ξ₀, hξ₀, hmin⟩ := hScompact.exists_isMinOn hne
        (continuous_abs.comp g.continuous).continuousOn
      exact ⟨|g.eval ξ₀|, hSpos ξ₀ hξ₀, fun ξ hξ => hmin hξ⟩
  set K : ℝ := ∑ β ∈ R, 2 / |(derivative g).eval β| with hK
  have hKnn : 0 ≤ K := Finset.sum_nonneg (fun β _ => by positivity)
  refine ⟨c₀, K, hc₀, hKnn, fun ξ hξB hξ => ?_⟩
  have hnotS : ξ ∉ S := fun h => absurd (hc₀' ξ h) (not_le.mpr hξ)
  have : ∃ β ∈ R, |ξ - β| < δ β := by
    by_contra hcon
    simp only [not_exists, not_and, not_lt] at hcon
    exact hnotS ⟨hξB, hcon⟩
  obtain ⟨β, hβR, hβ⟩ := this
  have hroot := (hRmem β).mp hβR
  refine ⟨β, hroot, ?_⟩
  have h1 := hδ β ξ hβ hroot
  have hd : 0 < |(derivative g).eval β| := abs_pos.mpr (hs β hroot)
  have h2 : |ξ - β| ≤ 2 / |(derivative g).eval β| * |g.eval ξ| := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have h3 : 2 / |(derivative g).eval β| ≤ K :=
    Finset.single_le_sum (f := fun β => 2 / |(derivative g).eval β|)
      (fun β _ => by positivity) hβR
  exact h2.trans (mul_le_mul_of_nonneg_right h3 (abs_nonneg _))

/-- First coordinate of the add-sub map at `(s, t, 1)`, over any field. -/
def tgF0 {K : Type*} [Field K] (b₄ b₆ b₈ : K) (s t : K) : K := s ^ 2 - b₄ * s - b₆ * t - b₈
/-- Second coordinate of the add-sub map at `(s, t, 1)`, over any field. -/
def tgF1 {K : Type*} [Field K] (b₂ b₄ b₆ : K) (s t : K) : K := 2 * t * s + b₂ * s + b₄ * t + b₆

lemma gF1_bound (b₂ b₄ b₆ c ξ : ℝ) :
    |tgF1 b₂ b₄ b₆ (ξ * c) (ξ + c)| ≤
      (2 * (1 + |c|) * |c| + |b₂| * |c| + |b₄| * (1 + |c|) + |b₆|) * (1 + |ξ|) ^ 2 := by
  set a := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  set T := 1 + u with hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hT21 : 1 ≤ T ^ 2 := hT1.trans hTT
  have huT : u ≤ T := by linarith
  have hua : u + a ≤ (1 + a) * T := by nlinarith [mul_nonneg ha0 hu0]
  unfold tgF1
  have e1 : |ξ + c| ≤ u + a := abs_add_le ξ c
  have e2 : |ξ * c| = u * a := abs_mul ξ c
  have e3 : |2 * (ξ + c) * (ξ * c) + b₂ * (ξ * c) + b₄ * (ξ + c) + b₆| ≤
      2 * (u + a) * (u * a) + |b₂| * (u * a) + |b₄| * (u + a) + |b₆| := by
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_mul, e2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
      · rw [abs_mul, e2]
    · rw [abs_mul]
      gcongr
  refine e3.trans ?_
  have hb2 := abs_nonneg b₂
  have hb4 := abs_nonneg b₄
  have hb6 := abs_nonneg b₆
  have t1 : 2 * (u + a) * (u * a) ≤ 2 * (1 + a) * a * T ^ 2 := by
    calc 2 * (u + a) * (u * a) ≤ 2 * ((1 + a) * T) * (T * a) := by gcongr
      _ = 2 * (1 + a) * a * T ^ 2 := by ring
  have t2 : |b₂| * (u * a) ≤ |b₂| * a * T ^ 2 := by
    calc |b₂| * (u * a) ≤ |b₂| * (T ^ 2 * a) := by gcongr; exact huT.trans hTT
      _ = |b₂| * a * T ^ 2 := by ring
  have t3 : |b₄| * (u + a) ≤ |b₄| * (1 + a) * T ^ 2 := by
    calc |b₄| * (u + a) ≤ |b₄| * ((1 + a) * T ^ 2) := by
          gcongr
          exact hua.trans (mul_le_mul_of_nonneg_left hTT (by positivity))
      _ = |b₄| * (1 + a) * T ^ 2 := by ring
  have t4 : |b₆| ≤ |b₆| * T ^ 2 := le_mul_of_one_le_right hb6 hT21
  linarith

lemma gF0_bound (b₄ b₆ b₈ c ξ : ℝ) :
    |tgF0 b₄ b₆ b₈ (ξ * c) (ξ + c)| ≤
      (|c| ^ 2 + |b₄| * |c| + |b₆| * (1 + |c|) + |b₈|) * (1 + |ξ|) ^ 2 := by
  set a := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  set T := 1 + u with hT
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTT : T ≤ T ^ 2 := by nlinarith
  have hT21 : 1 ≤ T ^ 2 := hT1.trans hTT
  have huT : u ≤ T := by linarith
  have hua : u + a ≤ (1 + a) * T := by nlinarith [mul_nonneg ha0 hu0]
  unfold tgF0
  have e1 : |ξ + c| ≤ u + a := abs_add_le ξ c
  have e2 : |ξ * c| = u * a := abs_mul ξ c
  have e3 : |(ξ * c) ^ 2 - b₄ * (ξ * c) - b₆ * (ξ + c) - b₈| ≤
      (u * a) ^ 2 + |b₄| * (u * a) + |b₆| * (u + a) + |b₈| := by
    refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow, e2]
      · rw [abs_mul, e2]
    · rw [abs_mul]
      gcongr
  refine e3.trans ?_
  have hb4 := abs_nonneg b₄
  have hb6 := abs_nonneg b₆
  have hb8 := abs_nonneg b₈
  have t1 : (u * a) ^ 2 ≤ a ^ 2 * T ^ 2 := by
    calc (u * a) ^ 2 ≤ (T * a) ^ 2 := by gcongr
      _ = a ^ 2 * T ^ 2 := by ring
  have t2 : |b₄| * (u * a) ≤ |b₄| * a * T ^ 2 := by
    calc |b₄| * (u * a) ≤ |b₄| * (T ^ 2 * a) := by gcongr; exact huT.trans hTT
      _ = |b₄| * a * T ^ 2 := by ring
  have t3 : |b₆| * (u + a) ≤ |b₆| * (1 + a) * T ^ 2 := by
    calc |b₆| * (u + a) ≤ |b₆| * ((1 + a) * T ^ 2) := by
          gcongr
          exact hua.trans (mul_le_mul_of_nonneg_left hTT (by positivity))
      _ = |b₆| * (1 + a) * T ^ 2 := by ring
  have t4 : |b₈| ≤ |b₈| * T ^ 2 := le_mul_of_one_le_right hb8 hT21
  linarith

/-- Core inequality behind `close_of_large`. -/
lemma close_core (K₀ K₁ c ξ z F0 F1 : ℝ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hF0 : |F0| ≤ K₀ * (1 + |ξ|) ^ 2) (hF1 : |F1| ≤ K₁ * (1 + |ξ|) ^ 2)
    (hquad : (ξ - c) ^ 2 * z ^ 2 = z * F1 - F0) (hz : 8 * (K₀ + K₁ + 1) + 1 ≤ |z|) :
    |ξ| ≤ 2 * |c| + 1 ∧ (ξ - c) ^ 2 ≤ 2 * (K₀ + K₁ + 1) * (2 * |c| + 2) ^ 2 / |z| := by
  set K := K₀ + K₁ + 1 with hK
  have hKpos : 0 < K := by positivity
  set a := |c| with ha
  have ha0 : 0 ≤ a := abs_nonneg c
  set u := |ξ| with hu
  have hu0 : 0 ≤ u := abs_nonneg ξ
  set T := 1 + u with hT
  have hT1 : 1 ≤ T := by linarith
  have hzpos : 0 < |z| := by linarith
  have hz1 : 1 ≤ |z| := by linarith
  have hT2 : 0 < T ^ 2 := by positivity
  set P := T ^ 2 * |z| with hP
  have hP0 : 0 ≤ P := by positivity
  have hmain : (ξ - c) ^ 2 * |z| ≤ 2 * K * T ^ 2 := by
    have h2 : (ξ - c) ^ 2 * |z| ^ 2 ≤ |z| * (K₁ * T ^ 2) + K₀ * T ^ 2 := by
      rw [sq_abs, hquad]
      refine (le_abs_self _).trans ((abs_sub _ _).trans (add_le_add ?_ hF0))
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hF1 (abs_nonneg z)
    have h3 : |z| * (K₁ * T ^ 2) + K₀ * T ^ 2 ≤ (2 * K * T ^ 2) * |z| := by
      have q2 : 0 ≤ K₀ * T ^ 2 := by positivity
      have q3 : K₀ * T ^ 2 ≤ K₀ * T ^ 2 * |z| := le_mul_of_one_le_right q2 hz1
      have q5 : 0 ≤ K₀ * P := mul_nonneg hK₀ hP0
      have q6 : 0 ≤ K₁ * P := mul_nonneg hK₁ hP0
      have e1 : |z| * (K₁ * T ^ 2) = K₁ * P := by rw [hP]; ring
      have e2 : K₀ * T ^ 2 * |z| = K₀ * P := by rw [hP]; ring
      have e3 : (2 * K * T ^ 2) * |z| = 2 * K₀ * P + 2 * K₁ * P + 2 * P := by rw [hP, hK]; ring
      rw [e1, e3]
      linarith
    have h4 : (ξ - c) ^ 2 * |z| * |z| ≤ (2 * K * T ^ 2) * |z| := by
      calc (ξ - c) ^ 2 * |z| * |z| = (ξ - c) ^ 2 * |z| ^ 2 := by ring
        _ ≤ _ := h2.trans h3
    exact le_of_mul_le_mul_right h4 hzpos
  have hub : u ≤ 2 * a + 1 := by
    by_contra hcon
    have hcon' : 2 * a + 1 < u := not_le.mp hcon
    have h5 : T / 2 ≤ |ξ - c| := by
      have := abs_sub_abs_le_abs_sub ξ c
      rw [hT]
      linarith
    have h6 : T ^ 2 / 4 ≤ (ξ - c) ^ 2 := by
      rw [← sq_abs (ξ - c)]
      have h61 : (T / 2) ^ 2 ≤ |ξ - c| ^ 2 := pow_le_pow_left₀ (by positivity) h5 2
      have h62 : (T / 2) ^ 2 = T ^ 2 / 4 := by ring
      rw [← h62]
      exact h61
    have h7 : T ^ 2 / 4 * |z| ≤ 2 * K * T ^ 2 :=
      (mul_le_mul_of_nonneg_right h6 hzpos.le).trans hmain
    have h8 : |z| ≤ 8 * K := by
      have h81 : T ^ 2 * |z| ≤ T ^ 2 * (8 * K) := by linarith
      exact le_of_mul_le_mul_left h81 hT2
    linarith
  refine ⟨hub, ?_⟩
  rw [le_div_iff₀ hzpos]
  refine hmain.trans ?_
  have hT' : T ≤ 2 * a + 2 := by rw [hT]; linarith
  have h9 : T ^ 2 ≤ (2 * a + 2) ^ 2 := pow_le_pow_left₀ (by positivity) hT' 2
  have h10 : 0 ≤ 2 * K := by positivity
  calc 2 * K * T ^ 2 ≤ 2 * K * (2 * a + 2) ^ 2 := mul_le_mul_of_nonneg_left h9 h10

/-- If `z = x(A + R)` is large then `ξ = x(A)` is bounded and close to `c = x(R)`. -/
lemma close_of_large (b₂ b₄ b₆ b₈ c : ℝ) :
    ∃ Z₀ C₁ : ℝ, 1 ≤ Z₀ ∧ 0 ≤ C₁ ∧ ∀ ξ z w : ℝ,
      (ξ - c) ^ 2 * (z * w) = tgF0 b₄ b₆ b₈ (ξ * c) (ξ + c) →
      (ξ - c) ^ 2 * (z + w) = tgF1 b₂ b₄ b₆ (ξ * c) (ξ + c) →
      Z₀ ≤ |z| → |ξ| ≤ 2 * |c| + 1 ∧ (ξ - c) ^ 2 ≤ C₁ / |z| := by
  set K₁ := 2 * (1 + |c|) * |c| + |b₂| * |c| + |b₄| * (1 + |c|) + |b₆| with hK₁
  set K₀ := |c| ^ 2 + |b₄| * |c| + |b₆| * (1 + |c|) + |b₈| with hK₀
  have hK₁0 : 0 ≤ K₁ := by positivity
  have hK₀0 : 0 ≤ K₀ := by positivity
  refine ⟨8 * (K₀ + K₁ + 1) + 1, 2 * (K₀ + K₁ + 1) * (2 * |c| + 2) ^ 2, by linarith, by positivity, ?_⟩
  intro ξ z w h0 h1 hz
  have hquad : (ξ - c) ^ 2 * z ^ 2 =
      z * tgF1 b₂ b₄ b₆ (ξ * c) (ξ + c) - tgF0 b₄ b₆ b₈ (ξ * c) (ξ + c) := by
    linear_combination z * h1 - h0
  exact close_core K₀ K₁ c ξ z _ _ hK₀0 hK₁0 (gF0_bound b₄ b₆ b₈ c ξ) (gF1_bound b₂ b₄ b₆ c ξ) hquad hz

/-- For large `ξ`, the duplication map does not shrink `ξ` by more than a factor 16. -/
lemma dbl_growth (b₂ b₄ b₆ b₈ : ℝ) :
    ∃ Ξ₀ : ℝ, 1 ≤ Ξ₀ ∧ ∀ ξ : ℝ, Ξ₀ ≤ |ξ| → |ξ| * |tgM b₂ b₄ b₆ ξ| ≤ 16 * |tgN b₄ b₆ b₈ ξ| := by
  set s := |b₂| + 2 * |b₄| + 2 * |b₆| + |b₈| with hs
  have hb2 := abs_nonneg b₂
  have hb4 := abs_nonneg b₄
  have hb6 := abs_nonneg b₆
  have hb8 := abs_nonneg b₈
  have hs0 : 0 ≤ s := by positivity
  refine ⟨2 * s + 1, by linarith, fun ξ hξ => ?_⟩
  set u := |ξ| with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 ≤ u := by linarith
  have hus : 2 * s ≤ u := by linarith
  have thM : |tgM b₂ b₄ b₆ ξ| ≤ 4 * u ^ 3 + |b₂| * u ^ 2 + 2 * |b₄| * u + |b₆| := by
    unfold tgM
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      · rw [abs_mul, abs_pow]
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have thN : u ^ 4 - (|b₄| * u ^ 2 + 2 * |b₆| * u + |b₈|) ≤ |tgN b₄ b₆ b₈ ξ| := by
    unfold tgN
    have e : ξ ^ 4 - b₄ * ξ ^ 2 - 2 * b₆ * ξ - b₈ = ξ ^ 4 - (b₄ * ξ ^ 2 + 2 * b₆ * ξ + b₈) := by ring
    rw [e]
    have h1 := abs_sub_abs_le_abs_sub (ξ ^ 4) (b₄ * ξ ^ 2 + 2 * b₆ * ξ + b₈)
    have h2 : |b₄ * ξ ^ 2 + 2 * b₆ * ξ + b₈| ≤ |b₄| * u ^ 2 + 2 * |b₆| * u + |b₈| := by
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_pow]
      · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_pow] at h1
    linarith
  have hu2 : u ≤ u ^ 2 := by nlinarith
  have hu3 : 1 ≤ u ^ 2 := by nlinarith
  have hu22 : 0 ≤ u ^ 2 := by positivity
  have hlow : u ^ 4 / 2 ≤ |tgN b₄ b₆ b₈ ξ| := by
    have h3 : |b₄| * u ^ 2 + 2 * |b₆| * u + |b₈| ≤ s * u ^ 2 := by
      rw [hs]; nlinarith
    have h4 : s * u ^ 2 ≤ u ^ 4 / 2 := by
      have : 2 * s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right hus hu22
      have h5 : u * u ^ 2 ≤ u ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right hu2 hu22
      nlinarith
    linarith
  have hupp : |tgM b₂ b₄ b₆ ξ| ≤ 5 * u ^ 3 := by
    have h3 : |b₂| * u ^ 2 + 2 * |b₄| * u + |b₆| ≤ s * u ^ 2 := by
      rw [hs]; nlinarith
    have h4 : s * u ^ 2 ≤ u * u ^ 2 := mul_le_mul_of_nonneg_right (by linarith) hu22
    nlinarith
  calc u * |tgM b₂ b₄ b₆ ξ| ≤ u * (5 * u ^ 3) := mul_le_mul_of_nonneg_left hupp hu0
    _ = 10 * (u ^ 4 / 2) := by ring
    _ ≤ 16 * (u ^ 4 / 2) := by nlinarith [pow_nonneg hu0 4]
    _ ≤ 16 * |tgN b₄ b₆ b₈ ξ| := by linarith

/-- A real polynomial is bounded on a bounded set. -/
lemma poly_bounded (p : ℝ[X]) (B : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : ℝ, |ξ| ≤ B → |p.eval ξ| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℝ) B).exists_bound_of_continuousOn
    (f := fun ξ => p.eval ξ) p.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun ξ hξ => ?_⟩
  have h1 := hC ξ (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hξ)
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (le_max_left _ _)

lemma tNM_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L)
    (b₂ b₄ b₆ b₈ : K) (k : ℕ) :
    (tNM b₂ b₄ b₆ b₈ k).1.map f = (tNM (f b₂) (f b₄) (f b₆) (f b₈) k).1 ∧
      (tNM b₂ b₄ b₆ b₈ k).2.map f = (tNM (f b₂) (f b₄) (f b₆) (f b₈) k).2 := by
  induction k with
  | zero => simp [tNM]
  | succ k ih =>
    constructor
    · simp only [tNM, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, map_C, ih.1, ih.2,
        map_mul, map_ofNat, Polynomial.map_ofNat]
    · simp only [tNM, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, ih.1, ih.2,
        map_mul, map_ofNat, Polynomial.map_ofNat]

lemma tG_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L)
    (b₂ b₄ b₆ b₈ : K) (k : ℕ) (c : K) :
    (tG b₂ b₄ b₆ b₈ k c).map f = tG (f b₂) (f b₄) (f b₆) (f b₈) k (f c) := by
  simp only [tG, Polynomial.map_sub, Polynomial.map_mul, map_C, (tNM_map f b₂ b₄ b₆ b₈ k).1,
    (tNM_map f b₂ b₄ b₆ b₈ k).2]

lemma tNM_natDegree {K : Type*} [Field K] [CharZero K] (b₂ b₄ b₆ b₈ : K) (k : ℕ) :
    (tNM b₂ b₄ b₆ b₈ k).1.natDegree ≤ 4 ^ k ∧ (tNM b₂ b₄ b₆ b₈ k).2.natDegree ≤ 4 ^ k := by
  induction k with
  | zero =>
    constructor
    · simp [tNM]
    · simp [tNM]
  | succ k ih =>
    obtain ⟨hn, hm⟩ := ih
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := pow_succ' 4 k
    have pw : ∀ (p : K[X]) (e : ℕ), p.natDegree ≤ 4 ^ k → (p ^ e).natDegree ≤ e * 4 ^ k :=
      fun p e hp => natDegree_pow_le.trans (Nat.mul_le_mul_left e hp)
    have ml : ∀ (p q : K[X]) (a b : ℕ), p.natDegree ≤ a → q.natDegree ≤ b →
        (p * q).natDegree ≤ a + b := fun p q a b hp hq => natDegree_mul_le.trans (add_le_add hp hq)
    have cc : ∀ c : K, (C c).natDegree ≤ 0 := fun c => by simp
    set N := (tNM b₂ b₄ b₆ b₈ k).1 with thN
    set M := (tNM b₂ b₄ b₆ b₈ k).2 with thM
    have d1 : (N ^ 4).natDegree ≤ 4 ^ (k + 1) := by rw [h4]; exact pw N 4 hn
    have d2 : (C b₄ * N ^ 2 * M ^ 2).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc b₄) (pw N 2 hn)) (pw M 2 hm)
      omega
    have d3 : (C (2 * b₆) * N * M ^ 3).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc (2 * b₆)) hn) (pw M 3 hm)
      omega
    have d4 : (C b₈ * M ^ 4).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (cc b₈) (pw M 4 hm)
      omega
    have d5 : (C 4 * N ^ 3 * M).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc (4 : K)) (pw N 3 hn)) hm
      omega
    have d6 : (C b₂ * N ^ 2 * M ^ 2).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc b₂) (pw N 2 hn)) (pw M 2 hm)
      omega
    have d7 : (C (2 * b₄) * N * M ^ 3).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (ml _ _ _ _ (cc (2 * b₄)) hn) (pw M 3 hm)
      omega
    have d8 : (C b₆ * M ^ 4).natDegree ≤ 4 ^ (k + 1) := by
      have := ml _ _ _ _ (cc b₆) (pw M 4 hm)
      omega
    constructor
    · show (N ^ 4 - C b₄ * N ^ 2 * M ^ 2 - C (2 * b₆) * N * M ^ 3 - C b₈ * M ^ 4).natDegree ≤ _
      exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
        (max_le ((natDegree_sub_le _ _).trans (max_le d1 d2)) d3)) d4)
    · show (C 4 * N ^ 3 * M + C b₂ * N ^ 2 * M ^ 2 + C (2 * b₄) * N * M ^ 3 + C b₆ * M ^ 4).natDegree ≤ _
      exact (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
        (max_le ((natDegree_add_le _ _).trans (max_le d5 d6)) d7)) d8)

lemma tG_natDegree {K : Type*} [Field K] [CharZero K] (b₂ b₄ b₆ b₈ : K) (k : ℕ) (c : K) :
    (tG b₂ b₄ b₆ b₈ k c).natDegree ≤ 4 ^ k := by
  unfold tG
  refine (natDegree_sub_le _ _).trans (max_le (tNM_natDegree b₂ b₄ b₆ b₈ k).1 ?_)
  exact (natDegree_C_mul_le _ _).trans (tNM_natDegree b₂ b₄ b₆ b₈ k).2

variable (E : WeierstrassCurve ℚ)

lemma real_b_relation : 4 * (E.b₈ : ℝ) = (E.b₂ : ℝ) * (E.b₆ : ℝ) - (E.b₄ : ℝ) ^ 2 := by
  exact_mod_cast E.b_relation

lemma real_gΔ (hΔ : E.Δ ≠ 0) : tgΔ (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) ≠ 0 := by
  have h : tgΔ (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) = ((E.Δ : ℚ) : ℝ) := by
    unfold tgΔ
    rw [WeierstrassCurve.Δ]
    push_cast
    ring
  rw [h]
  exact_mod_cast hΔ

variable {E} {X : ℕ → ℚ}

lemma real_addsub (hX : IsMultSeq E X) (a b : ℕ) (hb : 0 < b) (hab : b < a) :
    ((X a : ℝ) - (X b : ℝ)) ^ 2 * ((X (a + b) : ℝ) * (X (a - b) : ℝ)) =
        tgF0 (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) ((X a : ℝ) * (X b : ℝ)) ((X a : ℝ) + (X b : ℝ)) ∧
      ((X a : ℝ) - (X b : ℝ)) ^ 2 * ((X (a + b) : ℝ) + (X (a - b) : ℝ)) =
        tgF1 (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) ((X a : ℝ) * (X b : ℝ)) ((X a : ℝ) + (X b : ℝ)) := by
  obtain ⟨_, h0, h1⟩ := hX.1 a b hb hab
  unfold asF0 at h0
  unfold asF1 at h1
  unfold tgF0 tgF1
  constructor
  · exact_mod_cast h0
  · exact_mod_cast h1

lemma real_dbl (hX : IsMultSeq E X) (a : ℕ) (ha : 0 < a) :
    tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X a : ℝ) ≠ 0 ∧
      (X (2 * a) : ℝ) * tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X a : ℝ) =
        tgN (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) (X a : ℝ) := by
  obtain ⟨h0, h1⟩ := hX.2 a ha
  unfold dblM at h0 h1
  unfold dblN at h1
  unfold tgM tgN
  constructor
  · exact_mod_cast h0
  · exact_mod_cast h1

lemma seq_injective (hX : IsMultSeq E X) : Function.Injective (fun q : ℕ => X (q + 1)) := by
  intro a b hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hX.1 (b + 1) (a + 1) (Nat.succ_pos a) (by omega)).1 hab.symm
  · exact (hX.1 (a + 1) (b + 1) (Nat.succ_pos b) (by omega)).1 hab

/-- The `2^k`-th multiple through the tower polynomials. -/
lemma real_tower (hX : IsMultSeq E X) (k q : ℕ) (hq : 0 < q) :
    (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) ≠ 0 ∧
      (X (2 ^ k * q) : ℝ) * (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) =
        (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).1.eval (X q : ℝ) := by
  induction k with
  | zero => simp [tNM]
  | succ k ih =>
    obtain ⟨hm, hn⟩ := ih
    set n := (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).1.eval (X q : ℝ) with hn'
    set m := (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) with hm'
    have hpos : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
    obtain ⟨hd0, hd1⟩ := real_dbl hX (2 ^ k * q) hpos
    have hξ : n / m = (X (2 ^ k * q) : ℝ) := by rw [← hn, mul_div_cancel_right₀ _ hm]
    have hidx : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by ring
    rw [(tNM_eval_succ k _).1, (tNM_eval_succ k _).2, ← hn', ← hm', hN_eq n m hm, hM_eq n m hm, hξ,
      hidx]
    refine ⟨mul_ne_zero (pow_ne_zero 4 hm) hd0, ?_⟩
    rw [← hd1]
    ring

/-- Going down the tower, the size of `x(q)` is controlled by the size of `x(2^k q)`. -/
lemma tower_size (hX : IsMultSeq E X) (Ξ₀ : ℝ) (hΞ : 1 ≤ Ξ₀)
    (hgrow : ∀ ξ : ℝ, Ξ₀ ≤ |ξ| → |ξ| * |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) ξ| ≤
      16 * |tgN (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) ξ|) (k : ℕ) :
    ∀ q : ℕ, 0 < q → |(X q : ℝ)| ≤ 16 ^ k * max Ξ₀ |(X (2 ^ k * q) : ℝ)| := by
  induction k with
  | zero =>
    intro q _
    simp
  | succ k ih =>
    intro q hq
    have hpos : 0 < 2 ^ k * q := Nat.mul_pos (Nat.two_pow_pos k) hq
    obtain ⟨hd0, hd1⟩ := real_dbl hX (2 ^ k * q) hpos
    have hidx : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by ring
    have hstep : max Ξ₀ |(X (2 ^ k * q) : ℝ)| ≤ 16 * max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)| := by
      have hmax : Ξ₀ ≤ max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)| := le_max_left _ _
      apply max_le
      · linarith
      · by_cases hbig : Ξ₀ ≤ |(X (2 ^ k * q) : ℝ)|
        · have h1 := hgrow _ hbig
          rw [← hd1, abs_mul] at h1
          have hMpos : 0 < |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X (2 ^ k * q) : ℝ)| :=
            abs_pos.mpr hd0
          have h2 : |(X (2 ^ k * q) : ℝ)| ≤ 16 * |(X (2 * (2 ^ k * q)) : ℝ)| := by
            have h3 : |(X (2 ^ k * q) : ℝ)| * |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X (2 ^ k * q) : ℝ)| ≤
                (16 * |(X (2 * (2 ^ k * q)) : ℝ)|) *
                  |tgM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (X (2 ^ k * q) : ℝ)| := by linarith
            exact le_of_mul_le_mul_right h3 hMpos
          rw [hidx]
          exact h2.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))
        · have : |(X (2 ^ k * q) : ℝ)| ≤ Ξ₀ := (not_le.mp hbig).le
          linarith
    calc |(X q : ℝ)| ≤ 16 ^ k * max Ξ₀ |(X (2 ^ k * q) : ℝ)| := ih q hq
      _ ≤ 16 ^ k * (16 * max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)|) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 16 ^ (k + 1) * max Ξ₀ |(X (2 ^ (k + 1) * q) : ℝ)| := by ring

/-- All real roots of a nonzero rational polynomial are badly approximable off a finite set,
with a uniform constant. -/
lemma roots_ts (g : ℚ[X]) (hg : g ≠ 0) (s : ℕ) (hs : 1 ≤ s) (κ : ℝ)
    (hκ : (2 * g.natDegree : ℝ) / (s + 1) + s < κ) :
    ∃ (Λ : ℝ) (S : Set ℚ), 0 ≤ Λ ∧ S.Finite ∧ ∀ z : ℚ, z ∉ S → ∀ β : ℝ, aeval β g = 0 →
      ((z.den : ℝ)) ^ (-κ) ≤ Λ * |(z : ℝ) - β| := by
  classical
  have h : ∀ β : ℝ, ∃ L : ℝ, 0 < L ∧
      (aeval β g = 0 → {z : ℚ | |(z : ℝ) - β| < L * ((z.den : ℝ)) ^ (-κ)}.Finite) := by
    intro β
    by_cases hβ : aeval β g = 0
    · obtain ⟨L, hL, hfin⟩ := thue_siegel_rat g hg β hβ s hs κ hκ
      exact ⟨L, hL, fun _ => hfin⟩
    · exact ⟨1, one_pos, fun h => absurd h hβ⟩
  choose L hL hfin using h
  have hmap0 : g.map (algebraMap ℚ ℝ) ≠ 0 := by
    rw [Ne, Polynomial.map_eq_zero_iff (algebraMap ℚ ℝ).injective]
    exact hg
  set R : Finset ℝ := (g.map (algebraMap ℚ ℝ)).roots.toFinset with hR
  have hRmem : ∀ β : ℝ, β ∈ R ↔ aeval β g = 0 := by
    intro β
    rw [hR, Multiset.mem_toFinset, mem_roots hmap0, IsRoot.def, eval_map_algebraMap]
  refine ⟨∑ β ∈ R, 1 / L β, ⋃ β ∈ R, {z : ℚ | |(z : ℝ) - β| < L β * ((z.den : ℝ)) ^ (-κ)},
    Finset.sum_nonneg (fun β _ => by have := hL β; positivity), ?_, ?_⟩
  · exact Set.Finite.biUnion R.finite_toSet (fun β hβ => hfin β ((hRmem β).mp hβ))
  · intro z hz β hβ
    have hβR : β ∈ R := (hRmem β).mpr hβ
    have h1 : ¬ |(z : ℝ) - β| < L β * ((z.den : ℝ)) ^ (-κ) := by
      intro hlt
      apply hz
      simp only [Set.mem_iUnion]
      exact ⟨β, hβR, hlt⟩
    have h2 : L β * ((z.den : ℝ)) ^ (-κ) ≤ |(z : ℝ) - β| := not_lt.mp h1
    have h3 : ((z.den : ℝ)) ^ (-κ) ≤ 1 / L β * |(z : ℝ) - β| := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ (hL β)]
      linarith
    have h4 : 1 / L β ≤ ∑ β ∈ R, 1 / L β :=
      Finset.single_le_sum (f := fun β => 1 / L β) (fun β _ => by have := hL β; positivity) hβR
    exact h3.trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg _))

/-- The archimedean estimate along one residue class `n = 2^k q + r`. -/
lemma arch_kr (hΔ : E.Δ ≠ 0) (hX : IsMultSeq E X) (k r : ℕ) (hk : 1 ≤ k) (hr : 0 < r) :
    ∃ C : ℝ, ∀ q : ℕ, r < 2 ^ k * q →
      Real.log (max 1 |(X (2 ^ k * q + r) : ℝ)|) ≤
        C + 2 * (2 : ℝ) ^ (k + 2) * Real.log ((X q).den : ℝ) := by
  classical
  have hb := real_b_relation E
  have hΔ' := real_gΔ E hΔ
  set c : ℝ := (X r : ℝ) with hc
  have hcM := (real_dbl hX r hr).1
  set gR : ℝ[X] := tG (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k c with hgR
  have hgs : ∀ β : ℝ, gR.eval β = 0 → (derivative gR).eval β ≠ 0 :=
    fun β hβ => tG_root_simple hb hΔ' k c β hcM hβ
  have hgR0 : gR ≠ 0 := tG_ne_zero hb hΔ' k c hcM
  set gQ : ℚ[X] := tG E.b₂ E.b₄ E.b₆ E.b₈ k (X r) with hgQ
  have hmap : gQ.map (algebraMap ℚ ℝ) = gR := by
    rw [hgQ, tG_map]
    simp [hgR, hc]
  have hgQ0 : gQ ≠ 0 := by
    intro h
    apply hgR0
    rw [← hmap, h, Polynomial.map_zero]
  have hroot_iff : ∀ β : ℝ, aeval β gQ = gR.eval β := by
    intro β
    rw [← hmap, eval_map_algebraMap]
  set κ : ℝ := (2 : ℝ) ^ (k + 2) with hκdef
  set s : ℕ := 2 ^ k - 1 with hs
  have h2k : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hs1 : 1 ≤ s := by omega
  have hs' : (s : ℝ) + 1 = (2 : ℝ) ^ k := by
    have h1 : s + 1 = 2 ^ k := by omega
    exact_mod_cast h1
  have hκ : (2 * gQ.natDegree : ℝ) / (s + 1) + s < κ := by
    have hd : (gQ.natDegree : ℝ) ≤ (4 : ℝ) ^ k := by
      exact_mod_cast tG_natDegree E.b₂ E.b₄ E.b₆ E.b₈ k (X r)
    have h4 : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by
      rw [← mul_pow]; norm_num
    have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    rw [hs']
    have h1 : (2 * gQ.natDegree : ℝ) / (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ k := by
      rw [div_le_iff₀ hpos]
      nlinarith
    have h2 : (s : ℝ) = (2 : ℝ) ^ k - 1 := by linarith
    have h3 : κ = 4 * (2 : ℝ) ^ k := by
      rw [hκdef, pow_add]; norm_num; ring
    rw [h3, h2]
    linarith
  obtain ⟨Λ, S, hΛ, hSfin, hS⟩ := roots_ts gQ hgQ0 s hs1 κ hκ
  have hκpos : 0 < κ := by positivity
  obtain ⟨Z₀, C₁, hZ₀, hC₁, hclose⟩ :=
    close_of_large (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) c
  obtain ⟨Ξ₀, hΞ, hgrow⟩ := dbl_growth (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ)
  set Bk : ℝ := 16 ^ k * max Ξ₀ (2 * |c| + 1) with hBk
  obtain ⟨C₂, hC₂, hMbd⟩ :=
    poly_bounded (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2 Bk
  obtain ⟨c₀, K', hc₀, hK', hnear⟩ := near_root gR hgR0 hgs Bk
  have hTfin : {j : ℕ | X (j + 1) ∈ S}.Finite := hSfin.preimage (seq_injective hX).injOn
  have hlognn : ∀ t : ℝ, 0 ≤ Real.log (max 1 t) := fun t => Real.log_nonneg (le_max_left _ _)
  set C₅ : ℝ := ∑ j ∈ hTfin.toFinset, Real.log (max 1 |(X (2 ^ k * (j + 1) + r) : ℝ)|) with hC₅
  have hC₅0 : 0 ≤ C₅ := Finset.sum_nonneg (fun j _ => hlognn _)
  set Zbig : ℝ := max Z₀ (C₂ ^ 2 * C₁ / c₀ ^ 2 + 1) with hZbig
  set C₆ : ℝ := Λ ^ 2 * K' ^ 2 * C₂ ^ 2 * C₁ with hC₆
  refine ⟨Real.log (max 1 Zbig) + C₅ + Real.log (max 1 C₆), fun q hq => ?_⟩
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · rw [h, mul_zero] at hq
      exact absurd hq (Nat.not_lt_zero r)
    · exact h
  set z : ℝ := (X (2 ^ k * q + r) : ℝ) with hz
  have hden1 : (1 : ℝ) ≤ ((X q).den : ℝ) := by exact_mod_cast (X q).den_pos
  have hlogden : 0 ≤ Real.log ((X q).den : ℝ) := Real.log_nonneg hden1
  have hterm : 0 ≤ 2 * κ * Real.log ((X q).den : ℝ) := by positivity
  by_cases hzbig : |z| < Zbig
  · have h1 : Real.log (max 1 |z|) ≤ Real.log (max 1 Zbig) :=
      Real.log_le_log (by positivity) (max_le_max le_rfl hzbig.le)
    linarith [hlognn C₆]
  · have hzZ : Zbig ≤ |z| := not_lt.mp hzbig
    have hzZ₀ : Z₀ ≤ |z| := (le_max_left _ _).trans hzZ
    have hz2 : C₂ ^ 2 * C₁ / c₀ ^ 2 + 1 ≤ |z| := (le_max_right _ _).trans hzZ
    have hz1 : 1 ≤ |z| := hZ₀.trans hzZ₀
    have hzpos : 0 < |z| := by linarith
    obtain ⟨h0, h1⟩ := real_addsub hX (2 ^ k * q) r hr hq
    obtain ⟨hξb, hξc⟩ := hclose (X (2 ^ k * q) : ℝ) z (X (2 ^ k * q - r) : ℝ) h0 h1 hzZ₀
    have hxq : |(X q : ℝ)| ≤ Bk := by
      refine (tower_size hX Ξ₀ hΞ hgrow k q hqpos).trans ?_
      rw [hBk]
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl hξb) (by positivity)
    obtain ⟨hm0, hmn⟩ := real_tower hX k q hqpos
    have hgval : gR.eval (X q : ℝ) =
        (tNM (E.b₂ : ℝ) (E.b₄ : ℝ) (E.b₆ : ℝ) (E.b₈ : ℝ) k).2.eval (X q : ℝ) *
          ((X (2 ^ k * q) : ℝ) - c) := by
      rw [hgR, tG_eval, ← hmn]
      ring
    have hgsq : (gR.eval (X q : ℝ)) ^ 2 ≤ C₂ ^ 2 * (C₁ / |z|) := by
      rw [hgval, mul_pow]
      refine mul_le_mul ?_ hξc (sq_nonneg _) (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hMbd _ hxq) 2
    have hglt : |gR.eval (X q : ℝ)| < c₀ := by
      have h3 : C₂ ^ 2 * (C₁ / |z|) < c₀ ^ 2 := by
        rw [← mul_div_assoc, div_lt_iff₀ hzpos]
        have h31 : C₂ ^ 2 * C₁ / c₀ ^ 2 < |z| := by linarith
        rw [div_lt_iff₀ (by positivity)] at h31
        linarith
      have h4 : |gR.eval (X q : ℝ)| ^ 2 < c₀ ^ 2 := by
        rw [sq_abs]
        linarith
      exact lt_of_pow_lt_pow_left₀ 2 hc₀.le h4
    obtain ⟨β, hβroot, hβ⟩ := hnear (X q : ℝ) hxq hglt
    by_cases hbad : X q ∈ S
    · have hmem : (q - 1) ∈ hTfin.toFinset := by
        rw [Set.Finite.mem_toFinset]
        show X (q - 1 + 1) ∈ S
        rwa [Nat.sub_add_cancel hqpos]
      have h5 := Finset.single_le_sum
        (f := fun j => Real.log (max 1 |(X (2 ^ k * (j + 1) + r) : ℝ)|)) (fun j _ => hlognn _) hmem
      have h6 : Real.log (max 1 |(X (2 ^ k * (q - 1 + 1) + r) : ℝ)|) = Real.log (max 1 |z|) := by
        rw [Nat.sub_add_cancel hqpos]
      have h7 : Real.log (max 1 |z|) ≤ C₅ := by
        rw [← h6]
        exact h5
      linarith [hlognn Zbig, hlognn C₆]
    · have h5 := hS (X q) hbad β (by rw [hroot_iff]; exact hβroot)
      set D : ℝ := ((X q).den : ℝ) ^ κ with hD
      have hden0 : (0 : ℝ) < ((X q).den : ℝ) := by linarith
      have hDpos : 0 < D := Real.rpow_pos_of_pos hden0 κ
      have hDinv : ((X q).den : ℝ) ^ (-κ) = D⁻¹ := Real.rpow_neg hden0.le κ
      rw [hDinv] at h5
      have h6 : D⁻¹ ≤ Λ * K' * |gR.eval (X q : ℝ)| := by
        calc D⁻¹ ≤ Λ * |(X q : ℝ) - β| := h5
          _ ≤ Λ * (K' * |gR.eval (X q : ℝ)|) := mul_le_mul_of_nonneg_left hβ hΛ
          _ = Λ * K' * |gR.eval (X q : ℝ)| := by ring
      have h7 : (D⁻¹) ^ 2 ≤ (Λ * K') ^ 2 * (C₂ ^ 2 * (C₁ / |z|)) := by
        calc (D⁻¹) ^ 2 ≤ (Λ * K' * |gR.eval (X q : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) h6 2
          _ = (Λ * K') ^ 2 * (gR.eval (X q : ℝ)) ^ 2 := by rw [mul_pow, sq_abs]
          _ ≤ (Λ * K') ^ 2 * (C₂ ^ 2 * (C₁ / |z|)) :=
              mul_le_mul_of_nonneg_left hgsq (by positivity)
      have h8 : |z| ≤ C₆ * D ^ 2 := by
        have h81 : (D⁻¹) ^ 2 * (|z| * D ^ 2) ≤
            (Λ * K') ^ 2 * (C₂ ^ 2 * (C₁ / |z|)) * (|z| * D ^ 2) :=
          mul_le_mul_of_nonneg_right h7 (by positivity)
        have e1 : (D⁻¹) ^ 2 * (|z| * D ^ 2) = |z| := by field_simp
        have e2 : (Λ * K') ^ 2 * (C₂ ^ 2 * (C₁ / |z|)) * (|z| * D ^ 2) = C₆ * D ^ 2 := by
          rw [hC₆]; field_simp
        rw [e1, e2] at h81
        exact h81
      have h9 : |z| ≤ max 1 C₆ * D ^ 2 :=
        h8.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      have h10 : Real.log (max 1 |z|) ≤
          Real.log (max 1 C₆) + 2 * κ * Real.log ((X q).den : ℝ) := by
        rw [max_eq_right hz1]
        calc Real.log |z| ≤ Real.log (max 1 C₆ * D ^ 2) := Real.log_le_log hzpos h9
          _ = Real.log (max 1 C₆) + Real.log (D ^ 2) :=
              Real.log_mul (by positivity) (by positivity)
          _ = Real.log (max 1 C₆) + 2 * κ * Real.log ((X q).den : ℝ) := by
              rw [Real.log_pow, hD, Real.log_rpow hden0]
              push_cast
              ring
      linarith [hlognn Zbig]

end Arch

section ArchFinal

variable {E : WeierstrassCurve ℚ} {X : ℕ → ℚ}

lemma log_den_le_logHeight (q : ℚ) : Real.log (q.den : ℝ) ≤ Height.logHeight₁ q := by
  rw [Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log
  · exact_mod_cast q.den_pos
  · exact_mod_cast le_max_right q.num.natAbs q.den

/-- The archimedean size of `x(nP)` is negligible against `n²`. -/
theorem arch_small (hΔ : E.Δ ≠ 0) (hX : IsMultSeq E X) :
    Tendsto (fun n : ℕ => Real.log (max 1 |(X n : ℝ)|) / (n : ℝ) ^ 2) atTop (nhds 0) := by
  obtain ⟨ch, Ch, hch, hH⟩ := height_quadratic E hΔ X hX
  have hCh : 0 ≤ Ch := (abs_nonneg _).trans (hH 1 one_pos)
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `k`
  obtain ⟨k₀, hk₀⟩ := pow_unbounded_of_one_lt (16 * ch / ε) (one_lt_two (α := ℝ))
  set k := k₀ + 1 with hk
  have hk1 : 1 ≤ k := by omega
  have h2k : (16 * ch / ε) < (2 : ℝ) ^ k := by
    refine hk₀.trans_le ?_
    exact pow_le_pow_right₀ (by norm_num) (Nat.le_succ k₀)
  have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hsmall : 8 * ch / (2 : ℝ) ^ k < ε / 2 := by
    rw [div_lt_iff₀ h2kpos]
    rw [div_lt_iff₀ hε] at h2k
    linarith
  set κ : ℝ := (2 : ℝ) ^ (k + 2) with hκ
  have hκpos : 0 < κ := by positivity
  have hex : ∀ r : ℕ, ∃ C : ℝ, ∀ q : ℕ, 0 < r → r < 2 ^ k * q →
      Real.log (max 1 |(X (2 ^ k * q + r) : ℝ)|) ≤ C + 2 * κ * Real.log ((X q).den : ℝ) := by
    intro r
    by_cases hr : 0 < r
    · obtain ⟨C, hC⟩ := arch_kr hΔ hX k r hk1 hr
      exact ⟨C, fun q _ => hC q⟩
    · exact ⟨0, fun q h => absurd h hr⟩
  choose Cr hCr using hex
  set Ctot : ℝ := ∑ r ∈ Finset.Icc 1 (2 ^ k), |Cr r| with hCtot
  have hCtot0 : 0 ≤ Ctot := Finset.sum_nonneg (fun r _ => abs_nonneg _)
  set A : ℝ := Ctot + 2 * κ * Ch with hA
  have hA0 : 0 ≤ A := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * A / ε)
  refine ⟨max (3 * 2 ^ k) (N₁ + 1), fun n hn => ?_⟩
  have hn1 : 3 * 2 ^ k ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₁ + 1 ≤ n := (le_max_right _ _).trans hn
  have hpk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hnpos : 0 < n := by omega
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hnpos
  have hn2pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  -- decompose `n = 2^k q + r`
  set q := (n - 1) / 2 ^ k with hq
  set r := (n - 1) % 2 ^ k + 1 with hr
  have hdecomp : 2 ^ k * q + r = n := by
    have h0 : 2 ^ k * q + (n - 1) % 2 ^ k = n - 1 := Nat.div_add_mod (n - 1) (2 ^ k)
    omega
  have hrpos : 0 < r := by omega
  have hrle : r ≤ 2 ^ k := by
    have := Nat.mod_lt (n - 1) (show 0 < 2 ^ k by omega)
    omega
  have hq2 : 2 ≤ q := by
    rw [hq, Nat.le_div_iff_mul_le (by omega)]
    omega
  have hrq : r < 2 ^ k * q := by
    calc r ≤ 2 ^ k := hrle
      _ < 2 ^ k * 2 := by omega
      _ ≤ 2 ^ k * q := Nat.mul_le_mul_left _ hq2
  have hqpos : 0 < q := by omega
  have hmain := hCr r q hrpos hrq
  rw [hdecomp] at hmain
  have hCr_le : Cr r ≤ Ctot :=
    (le_abs_self _).trans (Finset.single_le_sum (f := fun r => |Cr r|) (fun r _ => abs_nonneg _)
      (Finset.mem_Icc.mpr ⟨hrpos, hrle⟩))
  have hden : Real.log ((X q).den : ℝ) ≤ ch * (q : ℝ) ^ 2 + Ch := by
    have h1 := log_den_le_logHeight (X q)
    have h2 := (abs_le.mp (hH q hqpos)).2
    linarith
  have hqn : (q : ℝ) * (2 : ℝ) ^ k ≤ (n : ℝ) := by
    have h1 : q * 2 ^ k ≤ n := by
      have h0 : q * 2 ^ k ≤ n - 1 := Nat.div_mul_le_self (n - 1) (2 ^ k)
      omega
    exact_mod_cast h1
  have hq2n : (q : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hqn 2
  have hbound : Real.log (max 1 |(X n : ℝ)|) ≤ A + 8 * ch / (2 : ℝ) ^ k * (n : ℝ) ^ 2 := by
    have h3 : 2 * κ * Real.log ((X q).den : ℝ) ≤ 2 * κ * (ch * (q : ℝ) ^ 2 + Ch) :=
      mul_le_mul_of_nonneg_left hden (by positivity)
    have h4 : 2 * κ * (ch * (q : ℝ) ^ 2) ≤ 8 * ch / (2 : ℝ) ^ k * (n : ℝ) ^ 2 := by
      have e : κ = 4 * (2 : ℝ) ^ k := by rw [hκ, pow_add]; norm_num; ring
      rw [e, div_mul_eq_mul_div, le_div_iff₀ h2kpos]
      have h5 : 8 * ch * ((q : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) ≤ 8 * ch * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hq2n (by positivity)
      calc 2 * (4 * (2 : ℝ) ^ k) * (ch * (q : ℝ) ^ 2) * (2 : ℝ) ^ k
          = 8 * ch * ((q : ℝ) ^ 2 * ((2 : ℝ) ^ k) ^ 2) := by ring
        _ ≤ 8 * ch * (n : ℝ) ^ 2 := h5
    rw [hA]
    linarith
  have hnn : 0 ≤ Real.log (max 1 |(X n : ℝ)|) := Real.log_nonneg (le_max_left _ _)
  have hAn : A / (n : ℝ) ^ 2 < ε / 2 := by
    rw [div_lt_iff₀ hn2pos]
    have h6 : 2 * A / ε < (n : ℝ) := by
      have : (N₁ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn2
      linarith
    rw [div_lt_iff₀ hε] at h6
    have h7 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnpos
      nlinarith
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hnn hn2pos.le), div_lt_iff₀ hn2pos]
  have h8 : A < ε / 2 * (n : ℝ) ^ 2 := by rwa [div_lt_iff₀ hn2pos] at hAn
  have h9 : 8 * ch / (2 : ℝ) ^ k * (n : ℝ) ^ 2 < ε / 2 * (n : ℝ) ^ 2 :=
    mul_lt_mul_of_pos_right hsmall hn2pos
  linarith

/-- The logarithm of the denominator is the height minus the archimedean part. -/
lemma log_den_eq (q : ℚ) :
    Real.log (q.den : ℝ) = Height.logHeight₁ q - Real.log (max 1 |(q : ℝ)|) := by
  rw [Rat.logHeight₁_eq_log_max]
  have hd : (0 : ℝ) < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    have h1 : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [h1, abs_div, abs_of_pos hd, Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = (q.den : ℝ) * max 1 |(q : ℝ)| := by
    rw [habs, Nat.cast_max, mul_max_of_nonneg _ _ hd.le, mul_one, mul_div_cancel₀ _ hd.ne', max_comm]
  rw [hmax, Real.log_mul hd.ne' (by positivity)]
  ring

/-- Quadratic growth of the denominators of `x - x(nP)`. -/
theorem den_limit (hΔ : E.Δ ≠ 0) (hX : IsMultSeq E X) (x : ℚ) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => Real.log ((x - X n).den : ℝ) / (n : ℝ) ^ 2) atTop (nhds c) := by
  obtain ⟨c, C, hc, hH⟩ := height_quadratic E hΔ X hX
  have harch := arch_small hΔ hX
  refine ⟨c, hc, ?_⟩
  set w : ℝ := (Height.totalWeight ℚ : ℝ) * Real.log 2 + Height.logHeight₁ x with hw
  set C' : ℝ := C + |w| + Real.log (1 + |(x : ℝ)|) with hC'
  have hlog1 : 0 ≤ Real.log (1 + |(x : ℝ)|) := Real.log_nonneg (by linarith [abs_nonneg (x : ℝ)])
  have hkey : ∀ n : ℕ, 0 < n →
      |Real.log ((x - X n).den : ℝ) - c * (n : ℝ) ^ 2| ≤ C' + Real.log (max 1 |(X n : ℝ)|) := by
    intro n hn
    have h1 := hH n hn
    have h2 : Height.logHeight₁ (x - X n) ≤ w + Height.logHeight₁ (X n) := by
      have := Height.logHeight₁_sub_le x (X n)
      rw [hw]; linarith
    have h3 : Height.logHeight₁ (X n) ≤ w + Height.logHeight₁ (x - X n) := by
      have := Height.logHeight₁_sub_le x (x - X n)
      rw [sub_sub_cancel] at this
      rw [hw]; linarith
    have h4 : 0 ≤ Real.log (max 1 |((x - X n : ℚ) : ℝ)|) := Real.log_nonneg (le_max_left _ _)
    have h5 : Real.log (max 1 |((x - X n : ℚ) : ℝ)|) ≤
        Real.log (1 + |(x : ℝ)|) + Real.log (max 1 |(X n : ℝ)|) := by
      rw [← Real.log_mul (by linarith [abs_nonneg (x : ℝ)]) (by positivity)]
      apply Real.log_le_log (by positivity)
      have hm1 : (1 : ℝ) ≤ max 1 |(X n : ℝ)| := le_max_left _ _
      have hm2 : |(X n : ℝ)| ≤ max 1 |(X n : ℝ)| := le_max_right _ _
      have hx0 := abs_nonneg (x : ℝ)
      apply max_le
      · nlinarith
      · push_cast
        calc |(x : ℝ) - (X n : ℝ)| ≤ |(x : ℝ)| + |(X n : ℝ)| := abs_sub _ _
          _ ≤ (1 + |(x : ℝ)|) * max 1 |(X n : ℝ)| := by nlinarith
    rw [log_den_eq (x - X n)]
    have hwabs := le_abs_self w
    have hwabs' := neg_abs_le w
    rw [abs_le] at h1 ⊢
    constructor
    · rw [hC']; linarith [h1.1]
    · rw [hC']; linarith [h1.2]
  have hC'lim : Tendsto (fun n : ℕ => C' / (n : ℝ) ^ 2) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
  have herr := hC'lim.add harch
  rw [add_zero] at herr
  have hlo := (tendsto_const_nhds (x := c)).sub herr
  have hhi := (tendsto_const_nhds (x := c)).add herr
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have h := (abs_le.mp (hkey n hn)).1
    rw [← add_div, sub_le_iff_le_add, ← add_div, le_div_iff₀ hn2]
    have e : c * (n : ℝ) ^ 2 = c * (n : ℝ) ^ 2 := rfl
    nlinarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      positivity
    have h := (abs_le.mp (hkey n hn)).2
    rw [← add_div, div_le_iff₀ hn2, add_mul, div_mul_cancel₀ _ hn2.ne']
    linarith

end ArchFinal

end OMA.SilvermanEDS

open EllipticDivisibilitySequence Filter in
theorem solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1.H1 := by
  intro W hW hnz
  obtain ⟨hw, h1, E, x, y, hΔ, hxy, hψ⟩ := hW
  have hX := OMA.SilvermanEDS.bridge hw h1 E x y hΔ hxy hψ hnz
  obtain ⟨c, hc, hlim⟩ := OMA.SilvermanEDS.den_limit hΔ hX x
  intro d
  refine ⟨c, hc, hlim.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  congr 2
  have hn' : (n : ℤ) ≠ 0 := by omega
  have minus : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have hWn : (W (n : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hnz _ hn'
  have eqn : x - (x - (W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ) / (W (n : ℤ) : ℚ) ^ 2) =
      Rat.divInt (W ((n : ℤ) + 1) * W ((n : ℤ) - 1)) (W (n : ℤ) ^ 2) := by
    rw [Rat.divInt_eq_div]
    push_cast
    ring
  rw [eqn, Rat.den_divInt, if_neg (pow_ne_zero _ (hnz _ hn'))]
  simp [d, Int.gcd, Int.natAbs_pow, Int.natAbs_mul, minus, Nat.gcd_comm]

end ChildH1

namespace ChildH2
/-
# Proof of `EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2`

For any non-periodic normalized nonsingular elliptic divisibility sequence `W` attached to a
rational point `P = (x, y)` on a nonsingular Weierstrass curve `E / ℚ`, we show that for every
`p : ℕ`, `((d n).factorization p : ℝ) / n^2 → 0` as `n → ∞`, where `d n` is the reduced
denominator of `W(n+1) * W(n-1) / W(n)^2`.

The proof works uniformly for every prime `p` (including `p = 2, 3` and bad-reduction primes):
1. By induction using Ward's elliptic recurrence, for every `n ≥ 1`, `n • P = .some x_n y_n`
   with `x_n - x = -W(n+1) W(n-1) / W(n)^2`, so `d n = (x_n - x).den`.
2. Scaling `E` by `u = p^M` yields an isomorphic curve `E'` whose Weierstrass coefficients all
   have `p`-adic valuation `≥ 1` (whenever nonzero).
3. On `E'`, the filtration `E'_r = {0} ∪ {(x', y') : v_p(x') ≤ -2r}` (`r ≥ 1`) with formal-group
   parameter `t = -x'/y'` satisfies `v_p(t(Q₁ + Q₂) - t(Q₁) - t(Q₂)) ≥ 2r + 1`.
4. Hence `H = {n : ℤ | n • P' ∈ E'_1}` is a subgroup of `ℤ` on which `v_p(t(k • R)) = v_p(t(R)) + v_p(k)`,
   giving `(d n).factorization p ≤ C + 2 * n` for all `n ≥ 2` and therefore `((d n).factorization p : ℝ) / n^2 → 0`.
-/

-- Step EllipticDivisibilitySequence.silverman_eds_primitive_prime_divisors.R1.H2.R1.H2
-- Credit: @KevinBigham

namespace SilvermanEDSR1H2R1H2

open EllipticDivisibilitySequence Filter Real

/- ### Part 1: Coordinates of `n • P` in terms of `W` -/

private lemma W_zero_and_neg {W : ℤ → ℤ} (hw : IsNonsingularEDS W) :
    W 0 = 0 ∧ ∀ m : ℤ, W (-m) = -W m := by
  obtain ⟨_, _, E, x, y, _, _, hψ⟩ := hw
  constructor
  · have h0 : (W 0 : ℚ) = 0 := by
      rw [hψ 0, WeierstrassCurve.ψ_zero]
      simp [Polynomial.evalEval]
    exact_mod_cast h0
  · intro m
    have hm : (W (-m) : ℚ) = -(W m : ℚ) := by
      rw [hψ (-m), hψ m, WeierstrassCurve.ψ_neg]
      simp [Polynomial.evalEval]
    exact_mod_cast hm

private lemma ward_rel {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1) (a b : ℤ) :
    W (a + b) * W (a - b) =
      W (a + 1) * W (a - 1) * W b ^ 2 - W (b + 1) * W (b - 1) * W a ^ 2 := by
  have rel := hw.1 a b 1
  simp only [IsEllipticNet.rel, add_zero, h1, mul_one] at rel
  linear_combination rel

private lemma evalEval_ψ_two (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 2).evalEval x y = 2 * y + E.a₁ * x + E.a₃ := by
  rw [WeierstrassCurve.ψ_two, WeierstrassCurve.ψ₂]
  simp [Polynomial.evalEval, WeierstrassCurve.Affine.polynomialY]
  ring

private lemma evalEval_ψ_three (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 3).evalEval x y =
      3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
  rw [WeierstrassCurve.ψ_three, Polynomial.evalEval_C, WeierstrassCurve.Ψ₃]
  simp [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_ofNat]

private lemma evalEval_ψ_four (E : WeierstrassCurve ℚ) (x y : ℚ) :
    (E.ψ 4).evalEval x y =
      (2 * y + E.a₁ * x + E.a₃) *
        (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
          10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) := by
  rw [WeierstrassCurve.ψ_four, Polynomial.evalEval_mul, Polynomial.evalEval_C,
    WeierstrassCurve.preΨ₄, WeierstrassCurve.ψ₂]
  simp [Polynomial.evalEval, WeierstrassCurve.Affine.polynomialY,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_ofNat]
  ring

private lemma nsmul_coords {W : ℤ → ℤ} (hw : IsEllipticDvdSequence W) (h1 : W 1 = 1)
    (h0 : W 0 = 0) (hneg : ∀ m : ℤ, W (-m) = -W m)
    (hW : ∀ i : ℤ, i ≠ 0 → W i ≠ 0)
    (E : WeierstrassCurve ℚ) (x y : ℚ) (hΔ : E.Δ ≠ 0) (hEq : E.toAffine.Equation x y)
    (hψ : ∀ n : ℤ, (W n : ℚ) = (E.ψ n).evalEval x y) :
    let hns : E.toAffine.Nonsingular x y :=
      (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    let P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y hns
    ∀ n : ℕ, 1 ≤ n →
      ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
        n • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
        xn = x - ((W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ)) / (W (n : ℤ) : ℚ) ^ 2 ∧
        2 * yn + E.a₁ * xn + E.a₃ =
          ((W ((n : ℤ) + 2) : ℚ) * (W ((n : ℤ) - 1) : ℚ) ^ 2 -
            (W ((n : ℤ) - 2) : ℚ) * (W ((n : ℤ) + 1) : ℚ) ^ 2) /
          ((W 2 : ℚ) * (W (n : ℤ) : ℚ) ^ 3) := by
  intro hns P
  have hWq : ∀ i : ℤ, i ≠ 0 → (W i : ℚ) ≠ 0 := fun i hi => Int.cast_ne_zero.mpr (hW i hi)
  have hW2 : (W 2 : ℚ) = 2 * y + E.a₁ * x + E.a₃ := by
    rw [hψ 2, evalEval_ψ_two]
  have hW3 : (W 3 : ℚ) = 3 * x ^ 4 + E.b₂ * x ^ 3 + 3 * E.b₄ * x ^ 2 + 3 * E.b₆ * x + E.b₈ := by
    rw [hψ 3, evalEval_ψ_three]
  have hW4 : (W 4 : ℚ) = (2 * y + E.a₁ * x + E.a₃) *
      (2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
        10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2)) := by
    rw [hψ 4, evalEval_ψ_four]
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  have hW2_ne : (W 2 : ℚ) ≠ 0 := hWq 2 (by decide)
  have hy_ne_neg : y ≠ E.toAffine.negY x y := by
    intro h
    rw [WeierstrassCurve.Affine.negY] at h
    apply hW2_ne
    rw [hW2]
    linarith
  have hbase1 : ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
      (1 : ℕ) • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
      xn = x - ((W ((1 : ℤ) + 1) : ℚ) * (W ((1 : ℤ) - 1) : ℚ)) / (W (1 : ℤ) : ℚ) ^ 2 ∧
      2 * yn + E.a₁ * xn + E.a₃ =
        ((W ((1 : ℤ) + 2) : ℚ) * (W ((1 : ℤ) - 1) : ℚ) ^ 2 -
          (W ((1 : ℤ) - 2) : ℚ) * (W ((1 : ℤ) + 1) : ℚ) ^ 2) /
        ((W 2 : ℚ) * (W (1 : ℤ) : ℚ) ^ 3) := by
    refine ⟨x, y, hns, one_smul ℕ P, ?_, ?_⟩
    · norm_num [h0, h1]
    · have hm1 : W (-1) = -1 := by rw [hneg 1, h1]
      norm_num [h0, h1, hm1]
      field_simp [hW2_ne]
      linarith [hW2]
  have hbase2 : ∃ (xn yn : ℚ) (hnsn : E.toAffine.Nonsingular xn yn),
      (2 : ℕ) • P = WeierstrassCurve.Affine.Point.some xn yn hnsn ∧
      xn = x - ((W ((2 : ℤ) + 1) : ℚ) * (W ((2 : ℤ) - 1) : ℚ)) / (W (2 : ℤ) : ℚ) ^ 2 ∧
      2 * yn + E.a₁ * xn + E.a₃ =
        ((W ((2 : ℤ) + 2) : ℚ) * (W ((2 : ℤ) - 1) : ℚ) ^ 2 -
          (W ((2 : ℤ) - 2) : ℚ) * (W ((2 : ℤ) + 1) : ℚ) ^ 2) /
        ((W 2 : ℚ) * (W (2 : ℤ) : ℚ) ^ 3) := by
    have h2P : (2 : ℕ) • P = P + P := two_nsmul P
    rw [h2P, WeierstrassCurve.Affine.Point.add_self_of_Y_ne hy_ne_neg]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · have hL : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (W 2 : ℚ) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hW2]
        congr 1; ring
      simp only [WeierstrassCurve.Affine.addX, hL]
      norm_num [h1]
      field_simp [hW2_ne]
      rw [hW3, hW2]
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination
        -(E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * hEq'
    · have hL : E.toAffine.slope x x y y =
          (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) / (W 2 : ℚ) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy_ne_neg, WeierstrassCurve.Affine.negY, hW2]
        congr 1; ring
      have hx2 : E.toAffine.addX x x (E.toAffine.slope x x y y) - x = -(W 3 : ℚ) / (W 2 : ℚ) ^ 2 := by
        simp only [WeierstrassCurve.Affine.addX, hL]
        field_simp [hW2_ne]
        rw [hW3, hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination -(E.a₁ ^ 2 + 4 * E.a₂ + 12 * x) * hEq'
      have hline2 :
          2 * E.toAffine.addY x x y (E.toAffine.slope x x y y) +
            E.a₁ * E.toAffine.addX x x (E.toAffine.slope x x y y) + E.a₃ =
          -(2 * E.toAffine.slope x x y y + E.a₁) *
            (E.toAffine.addX x x (E.toAffine.slope x x y y) - x) - (W 2 : ℚ) := by
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hW2]
        ring
      rw [hline2, hx2, hL]
      norm_num [h0, h1]
      field_simp [hW2_ne]
      have h2A : 2 * (3 * x ^ 2 + 2 * E.a₂ * x + E.a₄ - E.a₁ * y) + E.a₁ * (W 2 : ℚ) =
          6 * x ^ 2 + E.b₂ * x + E.b₄ := by
        rw [hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄]
        ring
      have hW2sq : (W 2 : ℚ) ^ 2 = 4 * x ^ 3 + E.b₂ * x ^ 2 + 2 * E.b₄ * x + E.b₆ := by
        rw [hW2]
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆]
        linear_combination 4 * hEq'
      have hb_rel : E.b₂ * E.b₆ - E.b₄ ^ 2 = 4 * E.b₈ := by
        simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        ring
      have hpre4 : (6 * x ^ 2 + E.b₂ * x + E.b₄) * (W 3 : ℚ) - (W 2 : ℚ) ^ 4 =
          2 * x ^ 6 + E.b₂ * x ^ 5 + 5 * E.b₄ * x ^ 4 + 10 * E.b₆ * x ^ 3 +
            10 * E.b₈ * x ^ 2 + (E.b₂ * E.b₈ - E.b₄ * E.b₆) * x + (E.b₄ * E.b₈ - E.b₆ ^ 2) := by
        rw [hW3, show (W 2 : ℚ) ^ 4 = ((W 2 : ℚ) ^ 2) ^ 2 by ring, hW2sq]
        linear_combination x ^ 2 * hb_rel
      rw [hW4, ← hW2, ← hpre4]
      linear_combination (W 2 : ℚ) * (W 3 : ℚ) * h2A
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · exact hbase1
    rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
    · exact hbase2
    -- Now n ≥ 3, write n = k + 1 with k ≥ 2
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hk2 : 2 ≤ k := by omega
    obtain ⟨xk, yk, hnsk, hPk, hxk, hyk⟩ := ih k (by omega) (by omega)
    obtain ⟨xkm1, ykm1, hnskm1, hPkm1, hxkm1, _⟩ := ih (k - 1) (by omega) (by omega)
    have hWk_ne : (W (k : ℤ) : ℚ) ≠ 0 := hWq k (by omega)
    have hWkp1_ne : (W ((k : ℤ) + 1) : ℚ) ≠ 0 := hWq ((k : ℤ) + 1) (by omega)
    have hWkm1_ne : (W ((k : ℤ) - 1) : ℚ) ≠ 0 := hWq ((k : ℤ) - 1) (by omega)
    have hxk_ne : xk ≠ x := by
      rw [hxk]
      intro h
      have hzero : ((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 = 0 := by
        linarith
      have := div_eq_zero_iff.mp hzero
      rcases this with hnum | hden
      · rcases mul_eq_zero.mp hnum with h1' | h2'
        · exact hWkp1_ne h1'
        · exact hWkm1_ne h2'
      · exact pow_ne_zero 2 hWk_ne hden
    have hPkp1 : (k + 1) • P = k • P + P := add_nsmul P k 1
    rw [hPkp1, hPk, WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne]
    refine ⟨_, _, _, rfl, ?_, ?_⟩
    · -- Compute x_{k+1} via x(Q + P) - x(Q - P) = -W(2)*(2y_k + a1 x_k + a3)/(x_k - x)^2
      clear hbase1 hbase2 ih
      have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
        have hksub : (k - 1) + 1 = k := by omega
        calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
          _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
          _ = (k - 1) • P := by abel
      rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
      have hxkm1_add : E.toAffine.addX xk x (E.toAffine.slope xk x yk (E.toAffine.negY x y)) = xkm1 := by
        exact (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
      let Lp := E.toAffine.slope xk x yk y
      let Lm := E.toAffine.slope xk x yk (E.toAffine.negY x y)
      have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hLm : Lm = (yk - E.toAffine.negY x y) / (xk - x) :=
        WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hdiff : E.toAffine.addX xk x Lp - xkm1 =
          -(W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
        rw [← hxkm1_add]
        change E.toAffine.addX xk x Lp - E.toAffine.addX xk x Lm = _
        simp only [WeierstrassCurve.Affine.addX, hLp, hLm, WeierstrassCurve.Affine.negY, hW2]
        have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
        field_simp [hsub_ne]
        ring
      have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hxkm1' : xkm1 = x - ((W (k : ℤ) : ℚ) * (W ((k : ℤ) - 2) : ℚ)) / (W ((k : ℤ) - 1) : ℚ) ^ 2 := by
        rw [hxkm1, hcast_km1]
        have h1' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have h2' : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        rw [h1', h2']
      have hcast_kp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast_kp1]
      have h1' : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      have h2' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      rw [h1', h2']
      have hsub_eq : xk - x = -((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 := by
        rw [hxk]; ring
      have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
      have hgoal : E.toAffine.addX xk x Lp = xkm1 - (W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
        rw [neg_mul, neg_div] at hdiff
        linarith [hdiff]
      change E.toAffine.addX xk x Lp = _
      rw [hgoal, hxkm1', hyk, hsub_eq]
      field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
      ring
    · -- Compute 2 y_{k+1} + a1 x_{k+1} + a3 using the chord line and two Ward relations
      clear hbase1 hbase2 ih
      let Lp := E.toAffine.slope xk x yk y
      let xkp1 := E.toAffine.addX xk x Lp
      have hLp : Lp = (yk - y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hPkm1_eq : k • P + (-P) = (k - 1) • P := by
        have hksub : (k - 1) + 1 = k := by omega
        calc k • P + (-P) = ((k - 1) + 1) • P + (-P) := by rw [hksub]
          _ = (k - 1) • P + P + (-P) := by rw [add_nsmul, one_smul]
          _ = (k - 1) • P := by abel
      rw [hPk, WeierstrassCurve.Affine.Point.neg_some,
        WeierstrassCurve.Affine.Point.add_of_X_ne hxk_ne, hPkm1] at hPkm1_eq
      have hxkm1_add : E.toAffine.addX xk x (E.toAffine.slope xk x yk (E.toAffine.negY x y)) = xkm1 :=
        (WeierstrassCurve.Affine.Point.some.inj hPkm1_eq).1
      have hLm : E.toAffine.slope xk x yk (E.toAffine.negY x y) =
          (yk - E.toAffine.negY x y) / (xk - x) := WeierstrassCurve.Affine.slope_of_X_ne hxk_ne
      have hsub_ne : xk - x ≠ 0 := sub_ne_zero.mpr hxk_ne
      have hcast_km1 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      have hxkm1' : xkm1 = x - ((W (k : ℤ) : ℚ) * (W ((k : ℤ) - 2) : ℚ)) / (W ((k : ℤ) - 1) : ℚ) ^ 2 := by
        rw [hxkm1, hcast_km1]
        have h1' : (k : ℤ) - 1 + 1 = (k : ℤ) := by ring
        have h2' : (k : ℤ) - 1 - 1 = (k : ℤ) - 2 := by ring
        rw [h1', h2']
      have hxkp1 : xkp1 = x - ((W ((k : ℤ) + 2) : ℚ) * (W (k : ℤ) : ℚ)) / (W ((k : ℤ) + 1) : ℚ) ^ 2 := by
        have hdiff : xkp1 - xkm1 = -(W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
          dsimp only [xkp1]
          rw [← hxkm1_add, hLm, hLp]
          simp only [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.negY, hW2]
          field_simp [hsub_ne]
          ring
        have hsub_eq : xk - x = -((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 := by
          rw [hxk]; ring
        have hgoal : xkp1 = xkm1 - (W 2 : ℚ) * (2 * yk + E.a₁ * xk + E.a₃) / (xk - x) ^ 2 := by
          rw [neg_mul, neg_div] at hdiff
          linarith [hdiff]
        rw [hgoal, hxkm1', hyk, hsub_eq]
        field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
        ring
      have hcast_kp1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by omega
      rw [hcast_kp1]
      have h3' : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
      have h4' : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
      have h5' : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
      have h6' : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
      rw [h3', h4', h5', h6']
      have hline : 2 * E.toAffine.addY xk x yk Lp + E.a₁ * xkp1 + E.a₃ =
          -((2 * yk + E.a₁ * xk + E.a₃ - (W 2 : ℚ)) / (xk - x) * (xkp1 - x) + (W 2 : ℚ)) := by
        dsimp only [xkp1]
        simp only [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, hLp, hW2]
        field_simp [hsub_ne]
        ring
      rw [hline, hyk]
      have hsubk : xk - x = -((W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ)) / (W (k : ℤ) : ℚ) ^ 2 := by
        rw [hxk]; ring
      have hsubkp1 : xkp1 - x = -((W ((k : ℤ) + 2) : ℚ) * (W (k : ℤ) : ℚ)) / (W ((k : ℤ) + 1) : ℚ) ^ 2 := by
        rw [hxkp1]; ring
      rw [hsubk, hsubkp1]
      have hR1 : (W ((k : ℤ) + 2) : ℚ) * (W ((k : ℤ) - 2) : ℚ) =
          (W ((k : ℤ) + 1) : ℚ) * (W ((k : ℤ) - 1) : ℚ) * (W 2 : ℚ) ^ 2 -
            (W 3 : ℚ) * (W (k : ℤ) : ℚ) ^ 2 := by
        have r := ward_rel hw h1 (k : ℤ) 2
        norm_num [h1] at r
        exact_mod_cast r
      have hR2 : (W ((k : ℤ) + 3) : ℚ) * (W ((k : ℤ) - 1) : ℚ) =
          (W ((k : ℤ) + 2) : ℚ) * (W (k : ℤ) : ℚ) * (W 2 : ℚ) ^ 2 -
            (W 3 : ℚ) * (W ((k : ℤ) + 1) : ℚ) ^ 2 := by
        have r := ward_rel hw h1 ((k : ℤ) + 1) 2
        have ha1 : (k : ℤ) + 1 + 2 = (k : ℤ) + 3 := by ring
        have ha2 : (k : ℤ) + 1 - 2 = (k : ℤ) - 1 := by ring
        have ha3 : (k : ℤ) + 1 + 1 = (k : ℤ) + 2 := by ring
        have ha4 : (k : ℤ) + 1 - 1 = (k : ℤ) := by ring
        rw [ha1, ha2, ha3, ha4] at r
        norm_num [h1] at r
        exact_mod_cast r
      field_simp [hWk_ne, hWkp1_ne, hWkm1_ne, hW2_ne]
      linear_combination
        (W ((k : ℤ) + 1) : ℚ) ^ 2 * hR1 - (W (k : ℤ) : ℚ) ^ 2 * hR2

/- ### Part 2: `p`-adic valuation helper predicate `ValGe` -/

private def ValGe (p : ℕ) (k : ℤ) (q : ℚ) : Prop :=
  q = 0 ∨ k ≤ padicValRat p q

private lemma valGe_zero (p : ℕ) (k : ℤ) : ValGe p k 0 := Or.inl rfl

private lemma valGe_mono {p : ℕ} {k₁ k₂ : ℤ} {q : ℚ} (h : k₁ ≤ k₂) (hq : ValGe p k₂ q) :
    ValGe p k₁ q :=
  hq.imp_right (le_trans h)

private lemma valGe_neg {p : ℕ} {k : ℤ} {q : ℚ} (hq : ValGe p k q) : ValGe p k (-q) := by
  rcases hq with rfl | hq
  · exact Or.inl neg_zero
  · right; rwa [padicValRat.neg]

private lemma valGe_add {p : ℕ} [Fact p.Prime] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr : ValGe p k r) : ValGe p k (q + r) := by
  by_cases hqr : q + r = 0
  · exact Or.inl hqr
  rcases hq with rfl | hq
  · simpa using hr
  rcases hr with rfl | hr
  · rw [add_zero]; exact Or.inr hq
  right
  exact (le_min hq hr).trans (padicValRat.min_le_padicValRat_add hqr)

private lemma valGe_sub {p : ℕ} [Fact p.Prime] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr : ValGe p k r) : ValGe p k (q - r) := by
  rw [sub_eq_add_neg]
  exact valGe_add hq (valGe_neg hr)

private lemma valGe_mul {p : ℕ} [Fact p.Prime] {k₁ k₂ : ℤ} {q r : ℚ}
    (hq : ValGe p k₁ q) (hr : ValGe p k₂ r) : ValGe p (k₁ + k₂) (q * r) := by
  rcases hq with rfl | hq
  · simp [ValGe]
  rcases hr with rfl | hr
  · simp [ValGe]
  by_cases hq0 : q = 0
  · simp [ValGe, hq0]
  by_cases hr0 : r = 0
  · simp [ValGe, hr0]
  right
  rw [padicValRat.mul hq0 hr0]
  omega

private lemma valGe_pow {p : ℕ} [Fact p.Prime] {k : ℤ} {q : ℚ} (m : ℕ) (hq : ValGe p k q) :
    ValGe p ((m : ℤ) * k) (q ^ m) := by
  induction m with
  | zero =>
    right; simp [padicValRat.one]
  | succ m ih =>
    rw [pow_succ]
    have hm : ((m + 1 : ℕ) : ℤ) * k = (m : ℤ) * k + k := by push_cast; ring
    rw [hm]
    exact valGe_mul ih hq

private lemma valGe_of_nat (p : ℕ) [Fact p.Prime] (n : ℕ) : ValGe p 0 (n : ℚ) := by
  right; rw [padicValRat.of_nat]; exact Nat.cast_nonneg _

private lemma val_add_eq_of_valGe_gt {p : ℕ} [Fact p.Prime] {q r : ℚ}
    (hq : q ≠ 0) (hr : ValGe p (padicValRat p q + 1) r) :
    q + r ≠ 0 ∧ padicValRat p (q + r) = padicValRat p q := by
  rcases hr with rfl | hr
  · simp [hq]
  by_cases hr0 : r = 0
  · simp [hr0, hq]
  have hqr : q + r ≠ 0 := by
    intro h
    have hqeq : q = -r := eq_neg_of_add_eq_zero_left h
    have hv : padicValRat p q = padicValRat p r := by rw [hqeq, padicValRat.neg]
    omega
  refine ⟨hqr, le_antisymm ?_ ?_⟩
  · have hq_eq : q = (q + r) + (-r) := by ring
    have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := q + r) (r := -r)
      (by rwa [← hq_eq])
    rw [← hq_eq, padicValRat.neg] at hmin
    omega
  · have hmin := padicValRat.min_le_padicValRat_add (p := p) hqr
    omega

private lemma val_one_sub_of_valGe_pos {p : ℕ} [Fact p.Prime] {r : ℚ} (hr : ValGe p 1 r) :
    1 - r ≠ 0 ∧ padicValRat p (1 - r) = 0 := by
  rw [sub_eq_add_neg]
  have h := val_add_eq_of_valGe_gt (p := p) (q := (1 : ℚ)) (r := -r) one_ne_zero
    (by rw [padicValRat.one]; simpa using valGe_neg hr)
  simpa [padicValRat.one] using h

private lemma val_one_add_of_valGe_pos {p : ℕ} [Fact p.Prime] {r : ℚ} (hr : ValGe p 1 r) :
    1 + r ≠ 0 ∧ padicValRat p (1 + r) = 0 := by
  have h := val_add_eq_of_valGe_gt (p := p) (q := (1 : ℚ)) (r := r) one_ne_zero
    (by rw [padicValRat.one]; simpa using hr)
  simpa [padicValRat.one] using h

private lemma valGe_div_of_val_zero {p : ℕ} [Fact p.Prime] {k : ℤ} {q r : ℚ}
    (hq : ValGe p k q) (hr0 : r ≠ 0) (hr : padicValRat p r = 0) :
    ValGe p k (q / r) := by
  rcases hq with rfl | hq
  · simp [ValGe]
  by_cases hq0 : q = 0
  · simp [ValGe, hq0]
  right
  rw [padicValRat.div hq0 hr0, hr, sub_zero]
  exact hq

/- ### Part 3: Scaling `E` to a `p`-integral model `E'` with `v_p(a'_i) ≥ 1` -/

private def scaleCurve (E : WeierstrassCurve ℚ) (u : ℚ) : WeierstrassCurve ℚ :=
  ⟨u * E.a₁, u ^ 2 * E.a₂, u ^ 3 * E.a₃, u ^ 4 * E.a₄, u ^ 6 * E.a₆⟩

private lemma scaleCurve_equation (E : WeierstrassCurve ℚ) (u : ℚ) (hu : u ≠ 0) (x y : ℚ) :
    (scaleCurve E u).toAffine.Equation (u ^ 2 * x) (u ^ 3 * y) ↔ E.toAffine.Equation x y := by
  simp only [WeierstrassCurve.Affine.equation_iff, scaleCurve]
  constructor
  · intro h
    have h6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    apply mul_left_cancel₀ h6
    linear_combination h
  · intro h
    linear_combination u ^ 6 * h

private lemma scaleCurve_Δ (E : WeierstrassCurve ℚ) (u : ℚ) :
    (scaleCurve E u).Δ = u ^ 12 * E.Δ := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈, scaleCurve]
  ring

private noncomputable def scalePointHom (E : WeierstrassCurve ℚ) (u : ℚ) (hu : u ≠ 0)
    (hΔ : E.Δ ≠ 0) : E.toAffine.Point →+ (scaleCurve E u).toAffine.Point := by
  have hΔ' : (scaleCurve E u).Δ ≠ 0 := by
    rw [scaleCurve_Δ]; exact mul_ne_zero (pow_ne_zero 12 hu) hΔ
  have hns_map : ∀ {x y : ℚ}, E.toAffine.Nonsingular x y →
      (scaleCurve E u).toAffine.Nonsingular (u ^ 2 * x) (u ^ 3 * y) := by
    intro x y h
    exact ((scaleCurve E u).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
      ((scaleCurve_equation E u hu x y).mpr h.1)
  refine
    { toFun := fun P => match P with
        | 0 => 0
        | WeierstrassCurve.Affine.Point.some x y h =>
            WeierstrassCurve.Affine.Point.some (u ^ 2 * x) (u ^ 3 * y) (hns_map h)
      map_zero' := rfl
      map_add' := ?_ }
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
  · rfl
  · rfl
  · rfl
  · have hnegY : (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) =
        u ^ 3 * E.toAffine.negY x₂ y₂ := by
      simp only [WeierstrassCurve.Affine.negY, scaleCurve]; ring
    by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
    · have h1' : u ^ 2 * x₁ = u ^ 2 * x₂ := by rw [hxy.1]
      have h2' : u ^ 3 * y₁ = (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
        rw [hnegY, hxy.2]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
        WeierstrassCurve.Affine.Point.add_of_Y_eq h1' h2']
    · have hxy' : ¬(u ^ 2 * x₁ = u ^ 2 * x₂ ∧
          u ^ 3 * y₁ = (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂)) := by
        rintro ⟨hx', hy'⟩
        rw [hnegY] at hy'
        exact hxy ⟨mul_left_cancel₀ (pow_ne_zero 2 hu) hx',
          mul_left_cancel₀ (pow_ne_zero 3 hu) hy'⟩
      rw [WeierstrassCurve.Affine.Point.add_some hxy, WeierstrassCurve.Affine.Point.add_some hxy']
      have hslope : (scaleCurve E u).toAffine.slope (u ^ 2 * x₁) (u ^ 2 * x₂)
          (u ^ 3 * y₁) (u ^ 3 * y₂) = u * E.toAffine.slope x₁ x₂ y₁ y₂ := by
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
          have hx' : u ^ 2 * x₁ = u ^ 2 * x₂ := by rw [hx]
          have hy' : u ^ 3 * y₁ ≠ (scaleCurve E u).toAffine.negY (u ^ 2 * x₂) (u ^ 3 * y₂) := by
            rw [hnegY]; exact fun h => hy (mul_left_cancel₀ (pow_ne_zero 3 hu) h)
          rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy,
            WeierstrassCurve.Affine.slope_of_Y_ne hx' hy']
          simp only [WeierstrassCurve.Affine.negY, scaleCurve]
          field_simp [hu]
        · have hx' : u ^ 2 * x₁ ≠ u ^ 2 * x₂ :=
            fun h => hx (mul_left_cancel₀ (pow_ne_zero 2 hu) h)
          rw [WeierstrassCurve.Affine.slope_of_X_ne hx, WeierstrassCurve.Affine.slope_of_X_ne hx']
          field_simp [hu]
      dsimp only
      congr 1
      · rw [WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hslope]
        simp only [scaleCurve]; ring
      · rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.addY,
          WeierstrassCurve.Affine.negY, WeierstrassCurve.Affine.negY,
          WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negAddY,
          WeierstrassCurve.Affine.addX, WeierstrassCurve.Affine.addX, hslope]
        simp only [scaleCurve]; ring

/- ### Part 4: Formal-group filtration on a `p`-integral curve with `v_p(a_i) ≥ 1` -/

private structure PIntegralCurve (E : WeierstrassCurve ℚ) (p : ℕ) : Prop where
  a1 : ValGe p 1 E.a₁
  a2 : ValGe p 1 E.a₂
  a3 : ValGe p 1 E.a₃
  a4 : ValGe p 1 E.a₄
  a6 : ValGe p 1 E.a₆

private lemma val_x_y_of_neg {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {x y : ℚ} (hEq : E.toAffine.Equation x y)
    (hx0 : x ≠ 0) (hxneg : padicValRat p x < 0) :
    y ≠ 0 ∧ ∃ r : ℕ, 1 ≤ r ∧
      padicValRat p x = -2 * (r : ℤ) ∧ padicValRat p y = -3 * (r : ℤ) := by
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  set u := padicValRat p x
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx0
  have hvx3 : padicValRat p (x ^ 3) = 3 * u := by rw [padicValRat.pow x]; ring
  have hrhs_tail : ValGe p (3 * u + 1) (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) := by
    have h1 : ValGe p (3 * u + 1) (E.a₂ * x ^ 2) := by
      have := valGe_mul hE.a2 (valGe_pow 2 (Or.inr (le_refl u) : ValGe p u x))
      exact valGe_mono (by omega) this
    have h2 : ValGe p (3 * u + 1) (E.a₄ * x) := by
      have := valGe_mul hE.a4 (Or.inr (le_refl u) : ValGe p u x)
      exact valGe_mono (by omega) this
    have h3 : ValGe p (3 * u + 1) E.a₆ := valGe_mono (by omega) hE.a6
    exact valGe_add (valGe_add h1 h2) h3
  have hrhs_val : x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) ≠ 0 ∧
      padicValRat p (x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆)) = 3 * u := by
    have := val_add_eq_of_valGe_gt hx3 (by rwa [hvx3])
    rwa [hvx3] at this
  have hlhs_eq : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) := by
    linarith [hEq']
  have hy0 : y ≠ 0 := by
    intro hy
    rw [hy] at hlhs_eq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hlhs_eq
    exact hrhs_val.1 hlhs_eq.symm
  set v := padicValRat p y
  have h2v_eq : 2 * v = 3 * u := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- 2v < 3u implies v < u < 0, so LHS has valuation 2v ≠ 3u
      have hvy2 : padicValRat p (y ^ 2) = 2 * v := by rw [padicValRat.pow y]; ring
      have htail : ValGe p (2 * v + 1) (E.a₁ * x * y + E.a₃ * y) := by
        have h1 : ValGe p (2 * v + 1) (E.a₁ * x * y) := by
          have := valGe_mul (valGe_mul hE.a1 (Or.inr (le_refl u) : ValGe p u x))
            (Or.inr (le_refl v) : ValGe p v y)
          exact valGe_mono (by omega) this
        have h2 : ValGe p (2 * v + 1) (E.a₃ * y) := by
          have := valGe_mul hE.a3 (Or.inr (le_refl v) : ValGe p v y)
          exact valGe_mono (by omega) this
        exact valGe_add h1 h2
      have hlhs_val := val_add_eq_of_valGe_gt (pow_ne_zero 2 hy0) (by rwa [hvy2])
      have heq_add : y ^ 2 + (E.a₁ * x * y + E.a₃ * y) = x ^ 3 + (E.a₂ * x ^ 2 + E.a₄ * x + E.a₆) := by
        linarith [hlhs_eq]
      rw [heq_add, hrhs_val.2, hvy2] at hlhs_val
      omega
    · -- 2v > 3u implies every term of LHS has valuation ≥ 3u + 1
      have h1 : ValGe p (3 * u + 1) (y ^ 2) := by
        right; rw [padicValRat.pow y]; omega
      have h2 : ValGe p (3 * u + 1) (E.a₁ * x * y) := by
        have := valGe_mul (valGe_mul hE.a1 (Or.inr (le_refl u) : ValGe p u x))
          (Or.inr (le_refl v) : ValGe p v y)
        exact valGe_mono (by omega) this
      have h3 : ValGe p (3 * u + 1) (E.a₃ * y) := by
        have := valGe_mul hE.a3 (Or.inr (le_refl v) : ValGe p v y)
        exact valGe_mono (by omega) this
      have hlhs_ge := valGe_add (valGe_add h1 h2) h3
      rw [hlhs_eq] at hlhs_ge
      rcases hlhs_ge with hzero | hge
      · exact hrhs_val.1 hzero
      · rw [hrhs_val.2] at hge; omega
  have hr_pos : 0 < (-u) / 2 := by omega
  refine ⟨hy0, ((-u) / 2).toNat, by omega, by omega, by omega⟩

private def InFilt (E : WeierstrassCurve ℚ) (p r : ℕ) (Q : E.toAffine.Point) : Prop :=
  Q = 0 ∨ ∃ x y h, Q = WeierstrassCurve.Affine.Point.some x y h ∧
    x ≠ 0 ∧ padicValRat p x ≤ -2 * (r : ℤ)

private def param {E : WeierstrassCurve ℚ} : E.toAffine.Point → ℚ
  | 0 => 0
  | WeierstrassCurve.Affine.Point.some x y _ => -x / y

private lemma inFilt_mono {E : WeierstrassCurve ℚ} {p r₁ r₂ : ℕ} (h : r₁ ≤ r₂)
    {Q : E.toAffine.Point} (hQ : InFilt E p r₂ Q) : InFilt E p r₁ Q := by
  rcases hQ with rfl | ⟨x, y, hns, rfl, hx0, hval⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, y, hns, rfl, hx0, by omega⟩

private lemma param_val_of_inFilt {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r)
    {x y : ℚ} (hns : E.toAffine.Nonsingular x y)
    (hx0 : x ≠ 0) (hxval : padicValRat p x ≤ -2 * (r : ℤ)) :
    y ≠ 0 ∧ (-x / y) ≠ 0 ∧ (-1 / y) ≠ 0 ∧
      (r : ℤ) ≤ padicValRat p (-x / y) ∧
      padicValRat p x = -2 * padicValRat p (-x / y) ∧
      padicValRat p y = -3 * padicValRat p (-x / y) ∧
      padicValRat p (-1 / y) = 3 * padicValRat p (-x / y) := by
  obtain ⟨hy0, s, hs1, hxs, hys⟩ := val_x_y_of_neg hE hns.1 hx0 (by omega)
  have ht0 : -x / y ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx0) hy0
  have hw0 : -1 / y ≠ 0 := div_ne_zero (by norm_num) hy0
  have hvt : padicValRat p (-x / y) = (s : ℤ) := by
    rw [padicValRat.div (neg_ne_zero.mpr hx0) hy0, padicValRat.neg, hxs, hys]; ring
  have hvw : padicValRat p (-1 / y) = 3 * (s : ℤ) := by
    rw [padicValRat.div (by norm_num) hy0, padicValRat.neg, padicValRat.one, hys]; ring
  refine ⟨hy0, ht0, hw0, by omega, by omega, by omega, by omega⟩

private lemma tw_curve_eq {E : WeierstrassCurve ℚ} {x y : ℚ}
    (hEq : E.toAffine.Equation x y) (hy0 : y ≠ 0) :
    let t := -x / y
    let w := -1 / y
    w = t ^ 3 + E.a₁ * t * w + E.a₂ * t ^ 2 * w + E.a₃ * w ^ 2 +
      E.a₄ * t * w ^ 2 + E.a₆ * w ^ 3 := by
  have hEq' : y ^ 2 + E.a₁ * x * y + E.a₃ * y = x ^ 3 + E.a₂ * x ^ 2 + E.a₄ * x + E.a₆ := by
    simpa [WeierstrassCurve.Affine.equation_iff] using hEq
  dsimp only
  field_simp [hy0]
  linear_combination -hEq'

private lemma neg_inFilt_and_param {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r) {Q : E.toAffine.Point}
    (hQ : InFilt E p r Q) :
    InFilt E p r (-Q) ∧ ValGe p (2 * (r : ℤ) + 1) (param (-Q) + param Q) := by
  rcases hQ with rfl | ⟨x, y, hns, rfl, hx0, hxval⟩
  · exact ⟨Or.inl WeierstrassCurve.Affine.Point.neg_zero, by simp [param, ValGe]⟩
  obtain ⟨hy0, ht0, hw0, hvt_ge, _, _, hvw⟩ := param_val_of_inFilt hE hr hns hx0 hxval
  set t := -x / y
  set w := -1 / y
  have hvt : ValGe p (r : ℤ) t := Or.inr hvt_ge
  have hvw' : ValGe p (3 * (r : ℤ)) w := Or.inr (by omega)
  set U := 1 - E.a₁ * t - E.a₃ * w
  have hU_tail : ValGe p (1 + (r : ℤ)) (E.a₁ * t + E.a₃ * w) :=
    valGe_add (valGe_mul hE.a1 hvt) (valGe_mono (by omega) (valGe_mul hE.a3 hvw'))
  have hU_val : U ≠ 0 ∧ padicValRat p U = 0 := by
    have hUeq : U = 1 - (E.a₁ * t + E.a₃ * w) := by dsimp only [U]; ring
    rw [hUeq]
    exact val_one_sub_of_valGe_pos (valGe_mono (by omega) hU_tail)
  have hnegY : E.toAffine.negY x y = U / w := by
    dsimp only [U, t, w]
    rw [WeierstrassCurve.Affine.negY]
    field_simp [hy0]
    ring
  have hsum : param (-WeierstrassCurve.Affine.Point.some x y hns) +
      param (WeierstrassCurve.Affine.Point.some x y hns) =
      t * (-(E.a₁ * t + E.a₃ * w)) / U := by
    rw [WeierstrassCurve.Affine.Point.neg_some]
    change -x / E.toAffine.negY x y + (-x / y) = _
    have hx_eq : x = t / w := by dsimp only [t, w]; field_simp [hy0]
    have hsecond : -x / y = t := rfl
    rw [hsecond, hnegY, hx_eq]
    field_simp [hw0, hU_val.1]
    dsimp only [U]
    ring
  refine ⟨Or.inr ⟨x, E.toAffine.negY x y, _, WeierstrassCurve.Affine.Point.neg_some hns, hx0, hxval⟩, ?_⟩
  rw [hsum]
  exact valGe_div_of_val_zero
    (valGe_mono (by omega) (valGe_mul hvt (valGe_neg hU_tail))) hU_val.1 hU_val.2

private lemma cubic_vieta_identities {a₁ a₂ a₃ a₄ a₆ t₁ t₂ w₁ w₂ lam nu : ℚ}
    (h1 : w₁ = t₁ ^ 3 + a₁ * t₁ * w₁ + a₂ * t₁ ^ 2 * w₁ + a₃ * w₁ ^ 2 + a₄ * t₁ * w₁ ^ 2 + a₆ * w₁ ^ 3)
    (h2 : w₂ = t₂ ^ 3 + a₁ * t₂ * w₂ + a₂ * t₂ ^ 2 * w₂ + a₃ * w₂ ^ 2 + a₄ * t₂ * w₂ ^ 2 + a₆ * w₂ ^ 3)
    (hl1 : w₁ = lam * t₁ + nu) (hl2 : w₂ = lam * t₂ + nu)
    (htan : t₁ = t₂ →
      lam * (1 - a₁ * t₁ - a₂ * t₁ ^ 2 - 2 * a₃ * w₁ - 2 * a₄ * t₁ * w₁ - 3 * a₆ * w₁ ^ 2) =
        3 * t₁ ^ 2 + a₁ * w₁ + 2 * a₂ * t₁ * w₁ + a₄ * w₁ ^ 2)
    (hc3 : 1 + a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3 ≠ 0) :
    let c3 := 1 + a₂ * lam + a₄ * lam ^ 2 + a₆ * lam ^ 3
    let c2 := a₁ * lam + a₂ * nu + a₃ * lam ^ 2 + 2 * a₄ * lam * nu + 3 * a₆ * lam ^ 2 * nu
    let c1 := a₁ * nu + 2 * a₃ * lam * nu + a₄ * nu ^ 2 + 3 * a₆ * lam * nu ^ 2 - lam
    let c0 := a₃ * nu ^ 2 + a₆ * nu ^ 3 - nu
    let t₃ := -t₁ - t₂ - c2 / c3
    let w₃ := lam * t₃ + nu
    c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) ∧
    c0 = -c3 * (t₁ * t₂ * t₃) ∧
    w₃ = t₃ ^ 3 + a₁ * t₃ * w₃ + a₂ * t₃ ^ 2 * w₃ + a₃ * w₃ ^ 2 + a₄ * t₃ * w₃ ^ 2 + a₆ * w₃ ^ 3 ∧
    nu ^ 3 = c3 * w₁ * w₂ * w₃ ∧
    -(nu * lam ^ 2 + a₁ * nu ^ 2 * lam - a₂ * nu ^ 3) =
      -c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃) := by
  intro c3 c2 c1 c0 t₃ w₃
  have hc3' : c3 ≠ 0 := hc3
  have hc2 : c2 = -c3 * (t₁ + t₂ + t₃) := by
    dsimp only [t₃]; field_simp [hc3']; ring
  -- Evaluate the cubic P(t) = c3 t^3 + c2 t^2 + c1 t + c0 at t₁ and t₂
  have hP1 : c3 * t₁ ^ 3 + c2 * t₁ ^ 2 + c1 * t₁ + c0 = 0 := by
    dsimp only [c3, c2, c1, c0]
    have hnu1 : nu = w₁ - lam * t₁ := by linarith [hl1]
    rw [hnu1]
    linear_combination -h1
  have hP2 : c3 * t₂ ^ 3 + c2 * t₂ ^ 2 + c1 * t₂ + c0 = 0 := by
    dsimp only [c3, c2, c1, c0]
    have hnu2 : nu = w₂ - lam * t₂ := by linarith [hl2]
    rw [hnu2]
    linear_combination -h2
  have hc1_c0 : c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) ∧ c0 = -c3 * (t₁ * t₂ * t₃) := by
    by_cases hteq : t₁ = t₂
    · have htan' := htan hteq
      have hP'1 : 3 * c3 * t₁ ^ 2 + 2 * c2 * t₁ + c1 = 0 := by
        dsimp only [c3, c2, c1]
        have hnu1 : nu = w₁ - lam * t₁ := by linarith [hl1]
        rw [hnu1]
        linear_combination -htan'
      have hc1 : c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) := by
        subst hteq
        linear_combination hP'1 - 2 * t₁ * hc2
      have hc0 : c0 = -c3 * (t₁ * t₂ * t₃) := by
        subst hteq
        linear_combination hP1 - t₁ ^ 2 * hc2 - t₁ * hc1
      exact ⟨hc1, hc0⟩
    · have hsub : (t₁ - t₂) * (c1 - c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁)) = 0 := by
        linear_combination (hP1 - hP2) - (t₁ ^ 2 - t₂ ^ 2) * hc2
      have hc1 : c1 = c3 * (t₁ * t₂ + t₂ * t₃ + t₃ * t₁) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hteq))
      have hc0 : c0 = -c3 * (t₁ * t₂ * t₃) := by
        linear_combination hP1 - t₁ ^ 2 * hc2 - t₁ * hc1
      exact ⟨hc1, hc0⟩
  rcases hc1_c0 with ⟨hc1, hc0⟩
  refine ⟨hc1, hc0, ?_, ?_, ?_⟩
  · have hP3 : c3 * t₃ ^ 3 + c2 * t₃ ^ 2 + c1 * t₃ + c0 = 0 := by
      linear_combination t₃ ^ 2 * hc2 + t₃ * hc1 + hc0
    dsimp only [c3, c2, c1, c0, w₃] at hP3 ⊢
    linear_combination -hP3
  · have hlhs : c3 * nu ^ 3 - c2 * nu ^ 2 * lam + c1 * nu * lam ^ 2 - c0 * lam ^ 3 = nu ^ 3 := by
      dsimp only [c3, c2, c1, c0]; ring
    have hrhs : c3 * nu ^ 3 - c2 * nu ^ 2 * lam + c1 * nu * lam ^ 2 - c0 * lam ^ 3 =
        c3 * w₁ * w₂ * w₃ := by
      rw [hl1, hl2]
      dsimp only [w₃]
      linear_combination -nu ^ 2 * lam * hc2 + nu * lam ^ 2 * hc1 - lam ^ 3 * hc0
    exact hlhs.symm.trans hrhs
  · have hlhs : c2 * nu ^ 2 - 2 * c1 * nu * lam + 3 * c0 * lam ^ 2 =
        -(nu * lam ^ 2 + a₁ * nu ^ 2 * lam - a₂ * nu ^ 3) := by
      dsimp only [c2, c1, c0]; ring
    have hrhs : c2 * nu ^ 2 - 2 * c1 * nu * lam + 3 * c0 * lam ^ 2 =
        -c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃) := by
      rw [hl1, hl2]
      dsimp only [w₃]
      linear_combination nu ^ 2 * hc2 - 2 * nu * lam * hc1 + 3 * lam ^ 2 * hc0
    exact hlhs.symm.trans hrhs

private lemma add_inFilt_finish {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r)
    {x₁ y₁ x₂ y₂ t₁ w₁ t₂ w₂ lam nu c3 c2 t₃ w₃ : ℚ}
    (hns₁ : E.toAffine.Nonsingular x₁ y₁) (hns₂ : E.toAffine.Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂))
    (ht₁_def : t₁ = -x₁ / y₁) (hw₁_def : w₁ = -1 / y₁)
    (ht₂_def : t₂ = -x₂ / y₂) (hw₂_def : w₂ = -1 / y₂)
    (hy₁0 : y₁ ≠ 0) (hy₂0 : y₂ ≠ 0) (hw₁0 : w₁ ≠ 0) (hw₂0 : w₂ ≠ 0)
    (hvt₁ : ValGe p (r : ℤ) t₁) (hvt₂ : ValGe p (r : ℤ) t₂)
    (hlam_ge : ValGe p (2 * (r : ℤ)) lam) (hnu_ge : ValGe p (3 * (r : ℤ)) nu)
    (hnu_ne : nu ≠ 0) (hslope : E.toAffine.slope x₁ x₂ y₁ y₂ = lam / nu)
    (hc3_val : c3 ≠ 0 ∧ padicValRat p c3 = 0)
    (hc2_ge : ValGe p (2 * (r : ℤ) + 1) c2)
    (ht₃_def : t₃ = -t₁ - t₂ - c2 / c3) (hw₃_def : w₃ = lam * t₃ + nu)
    (hl1 : w₁ = lam * t₁ + nu)
    (heq3 : w₃ = t₃ ^ 3 + E.a₁ * t₃ * w₃ + E.a₂ * t₃ ^ 2 * w₃ +
      E.a₃ * w₃ ^ 2 + E.a₄ * t₃ * w₃ ^ 2 + E.a₆ * w₃ ^ 3)
    (hnu3 : nu ^ 3 = c3 * w₁ * w₂ * w₃)
    (hsumx : -(nu * lam ^ 2 + E.a₁ * nu ^ 2 * lam - E.a₂ * nu ^ 3) =
      -c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃)) :
    InFilt E p r (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ +
        WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) ∧
      ValGe p (2 * (r : ℤ) + 1)
        (param (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ +
            WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂) -
          (param (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) +
            param (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂))) := by
  have hw₃_ne : w₃ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hnu3
    exact pow_ne_zero 3 hnu_ne hnu3
  have hvt₃_ge : ValGe p (r : ℤ) t₃ := by
    rw [ht₃_def]
    have hdiv : ValGe p (2 * (r : ℤ) + 1) (c2 / c3) :=
      valGe_div_of_val_zero hc2_ge hc3_val.1 hc3_val.2
    exact valGe_sub (valGe_sub (valGe_neg hvt₁) hvt₂) (valGe_mono (by omega) hdiv)
  have hvw₃_ge : ValGe p (3 * (r : ℤ)) w₃ := by
    rw [hw₃_def]
    exact valGe_add (valGe_mono (by omega) (valGe_mul hlam_ge hvt₃_ge)) hnu_ge
  let D3 := 1 - E.a₁ * t₃ - E.a₂ * t₃ ^ 2 - E.a₃ * w₃ - E.a₄ * t₃ * w₃ - E.a₆ * w₃ ^ 2
  have hD3_val : D3 ≠ 0 ∧ padicValRat p D3 = 0 := by
    have hD3_eq : D3 = 1 - (E.a₁ * t₃ + E.a₂ * t₃ ^ 2 + E.a₃ * w₃ + E.a₄ * t₃ * w₃ + E.a₆ * w₃ ^ 2) := by
      dsimp only [D3]; ring
    rw [hD3_eq]
    apply val_one_sub_of_valGe_pos
    have g1 : ValGe p 1 (E.a₁ * t₃) := valGe_mono (by omega) (valGe_mul hE.a1 hvt₃_ge)
    have g2 : ValGe p 1 (E.a₂ * t₃ ^ 2) := valGe_mono (by omega) (valGe_mul hE.a2 (valGe_pow 2 hvt₃_ge))
    have g3 : ValGe p 1 (E.a₃ * w₃) := valGe_mono (by omega) (valGe_mul hE.a3 hvw₃_ge)
    have g4 : ValGe p 1 (E.a₄ * t₃ * w₃) :=
      valGe_mono (by omega) (valGe_mul (valGe_mul hE.a4 hvt₃_ge) hvw₃_ge)
    have g5 : ValGe p 1 (E.a₆ * w₃ ^ 2) :=
      valGe_mono (by omega) (valGe_mul hE.a6 (valGe_pow 2 hvw₃_ge))
    exact valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5
  have hw₃D3 : w₃ * D3 = t₃ ^ 3 := by dsimp only [D3]; linear_combination heq3
  have ht₃_ne : t₃ ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hw₃D3
    exact mul_ne_zero hw₃_ne hD3_val.1 hw₃D3
  have hvw₃_eq : padicValRat p w₃ = 3 * padicValRat p t₃ := by
    have h1 := congrArg (padicValRat p) hw₃D3
    rw [padicValRat.mul hw₃_ne hD3_val.1, hD3_val.2, add_zero, padicValRat.pow t₃] at h1
    norm_num at h1
    exact h1
  have hvt₃_int : (r : ℤ) ≤ padicValRat p t₃ := hvt₃_ge.resolve_left ht₃_ne
  let L := E.toAffine.slope x₁ x₂ y₁ y₂
  have hx1 : x₁ = t₁ / w₁ := by rw [ht₁_def, hw₁_def]; field_simp [hy₁0]
  have hx2 : x₂ = t₂ / w₂ := by rw [ht₂_def, hw₂_def]; field_simp [hy₂0]
  have hy1 : y₁ = -1 / w₁ := by rw [hw₁_def]; field_simp [hy₁0]
  have haddX : E.toAffine.addX x₁ x₂ L = t₃ / w₃ := by
    simp only [WeierstrassCurve.Affine.addX, L, hslope]
    rw [hx1, hx2]
    have hc3w_ne : c3 * w₁ * w₂ * w₃ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero hc3_val.1 hw₁0) hw₂0) hw₃_ne
    have h1 : (lam / nu) ^ 2 + E.a₁ * (lam / nu) - E.a₂ = t₁ / w₁ + t₂ / w₂ + t₃ / w₃ := by
      have h2 : nu ^ 3 * ((lam / nu) ^ 2 + E.a₁ * (lam / nu) - E.a₂) =
          c3 * w₁ * w₂ * w₃ * (t₁ / w₁ + t₂ / w₂ + t₃ / w₃) := by
        have hl : nu ^ 3 * ((lam / nu) ^ 2 + E.a₁ * (lam / nu) - E.a₂) =
            nu * lam ^ 2 + E.a₁ * nu ^ 2 * lam - E.a₂ * nu ^ 3 := by
          field_simp [hnu_ne]
        have hr' : c3 * w₁ * w₂ * w₃ * (t₁ / w₁ + t₂ / w₂ + t₃ / w₃) =
            c3 * (t₁ * w₂ * w₃ + w₁ * t₂ * w₃ + w₁ * w₂ * t₃) := by
          field_simp [hw₁0, hw₂0, hw₃_ne]
        rw [hl, hr']
        linear_combination -hsumx
      rw [hnu3] at h2
      exact mul_left_cancel₀ hc3w_ne h2
    linarith
  have hnegAddY : E.toAffine.negAddY x₁ x₂ y₁ L = -1 / w₃ := by
    rw [WeierstrassCurve.Affine.negAddY, haddX, hx1, hy1]
    dsimp only [L]
    rw [hslope]
    field_simp [hnu_ne, hw₁0, hw₃_ne]
    rw [hl1, hw₃_def]
    ring
  let U3 := 1 - E.a₁ * t₃ - E.a₃ * w₃
  have hU3_tail : ValGe p (1 + (r : ℤ)) (E.a₁ * t₃ + E.a₃ * w₃) :=
    valGe_add (valGe_mul hE.a1 hvt₃_ge) (valGe_mono (by omega) (valGe_mul hE.a3 hvw₃_ge))
  have hU3_val : U3 ≠ 0 ∧ padicValRat p U3 = 0 := by
    have hU3_eq : U3 = 1 - (E.a₁ * t₃ + E.a₃ * w₃) := by dsimp only [U3]; ring
    rw [hU3_eq]
    exact val_one_sub_of_valGe_pos (valGe_mono (by omega) hU3_tail)
  have haddY : E.toAffine.addY x₁ x₂ y₁ L = U3 / w₃ := by
    rw [WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negY, haddX, hnegAddY]
    dsimp only [U3]
    field_simp [hw₃_ne]
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  have hx3_ne : E.toAffine.addX x₁ x₂ L ≠ 0 := by
    rw [haddX]; exact div_ne_zero ht₃_ne hw₃_ne
  have hx3_val : padicValRat p (E.toAffine.addX x₁ x₂ L) ≤ -2 * (r : ℤ) := by
    rw [haddX, padicValRat.div ht₃_ne hw₃_ne, hvw₃_eq]; omega
  refine ⟨Or.inr ⟨_, _, _, rfl, hx3_ne, hx3_val⟩, ?_⟩
  have hparam_diff : param (WeierstrassCurve.Affine.Point.some _ _
      (WeierstrassCurve.Affine.nonsingular_add hns₁ hns₂ hxy)) -
      (param (WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁) +
        param (WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂)) =
      (c2 / c3 + (t₁ + t₂) * (E.a₁ * t₃ + E.a₃ * w₃)) / U3 := by
    change -(E.toAffine.addX x₁ x₂ L) / (E.toAffine.addY x₁ x₂ y₁ L) - (-x₁ / y₁ + -x₂ / y₂) = _
    rw [← ht₁_def, ← ht₂_def, haddX, haddY]
    field_simp [hw₃_ne, hU3_val.1]
    dsimp only [U3]
    have ht3' : t₃ + t₁ + t₂ = -(c2 / c3) := by linarith [ht₃_def]
    field_simp [hc3_val.1] at ht3' ⊢
    linear_combination -ht3'
  rw [hparam_diff]
  exact valGe_div_of_val_zero
    (valGe_add (valGe_div_of_val_zero hc2_ge hc3_val.1 hc3_val.2)
      (valGe_mono (by omega) (valGe_mul (valGe_add hvt₁ hvt₂) hU3_tail)))
    hU3_val.1 hU3_val.2

private lemma add_inFilt_and_param {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r) {Q₁ Q₂ : E.toAffine.Point}
    (hQ₁ : InFilt E p r Q₁) (hQ₂ : InFilt E p r Q₂) :
    InFilt E p r (Q₁ + Q₂) ∧
      ValGe p (2 * (r : ℤ) + 1) (param (Q₁ + Q₂) - (param Q₁ + param Q₂)) := by
  rcases hQ₁ with rfl | ⟨x₁, y₁, hns₁, rfl, hx₁0, hx₁val⟩
  · refine ⟨by simpa using hQ₂, ?_⟩
    simp [param, ValGe]
  rcases hQ₂ with rfl | ⟨x₂, y₂, hns₂, rfl, hx₂0, hx₂val⟩
  · refine ⟨by rw [add_zero]; exact Or.inr ⟨x₁, y₁, hns₁, rfl, hx₁0, hx₁val⟩, ?_⟩
    simp [param, ValGe]
  by_cases hxy : x₁ = x₂ ∧ y₁ = E.toAffine.negY x₂ y₂
  · rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2]
    refine ⟨Or.inl rfl, ?_⟩
    have hP1 : WeierstrassCurve.Affine.Point.some x₁ y₁ hns₁ =
        -WeierstrassCurve.Affine.Point.some x₂ y₂ hns₂ := by
      rw [WeierstrassCurve.Affine.Point.neg_some]
      congr 1
      exact hxy.1
      exact hxy.2
    rw [hP1]
    have hneg := (neg_inFilt_and_param hE hr (Or.inr ⟨x₂, y₂, hns₂, rfl, hx₂0, hx₂val⟩)).2
    have h0 : param (0 : E.toAffine.Point) = 0 := rfl
    rw [h0, zero_sub]
    exact valGe_neg hneg
  · -- Non-cancelling addition of two points in E'_r
    obtain ⟨hy₁0, ht₁0, hw₁0, hvt₁_ge, _, _, hvw₁⟩ := param_val_of_inFilt hE hr hns₁ hx₁0 hx₁val
    obtain ⟨hy₂0, ht₂0, hw₂0, hvt₂_ge, _, _, hvw₂⟩ := param_val_of_inFilt hE hr hns₂ hx₂0 hx₂val
    set t₁ := -x₁ / y₁
    set w₁ := -1 / y₁
    set t₂ := -x₂ / y₂
    set w₂ := -1 / y₂
    have hvt₁ : ValGe p (r : ℤ) t₁ := Or.inr hvt₁_ge
    have hvt₂ : ValGe p (r : ℤ) t₂ := Or.inr hvt₂_ge
    have hvw₁' : ValGe p (3 * (r : ℤ)) w₁ := Or.inr (by omega)
    have hvw₂' : ValGe p (3 * (r : ℤ)) w₂ := Or.inr (by omega)
    have heq1 : w₁ = t₁ ^ 3 + E.a₁ * t₁ * w₁ + E.a₂ * t₁ ^ 2 * w₁ + E.a₃ * w₁ ^ 2 +
        E.a₄ * t₁ * w₁ ^ 2 + E.a₆ * w₁ ^ 3 := tw_curve_eq hns₁.1 hy₁0
    have heq2 : w₂ = t₂ ^ 3 + E.a₁ * t₂ * w₂ + E.a₂ * t₂ ^ 2 * w₂ + E.a₃ * w₂ ^ 2 +
        E.a₄ * t₂ * w₂ ^ 2 + E.a₆ * w₂ ^ 3 := tw_curve_eq hns₂.1 hy₂0
    set A := 1 - E.a₁ * t₂ - E.a₂ * t₂ ^ 2 - E.a₃ * (w₁ + w₂) -
      E.a₄ * t₂ * (w₁ + w₂) - E.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)
    set B := t₁ ^ 2 + t₁ * t₂ + t₂ ^ 2 + E.a₁ * w₁ + E.a₂ * (t₁ + t₂) * w₁ + E.a₄ * w₁ ^ 2
    have hAB : (w₂ - w₁) * A = (t₂ - t₁) * B := by
      dsimp only [A, B]
      linear_combination heq2 - heq1
    have hA_val : A ≠ 0 ∧ padicValRat p A = 0 := by
      have hA_eq : A = 1 - (E.a₁ * t₂ + E.a₂ * t₂ ^ 2 + E.a₃ * (w₁ + w₂) +
          E.a₄ * t₂ * (w₁ + w₂) + E.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
        dsimp only [A]; ring
      rw [hA_eq]
      apply val_one_sub_of_valGe_pos
      have g1 : ValGe p 1 (E.a₁ * t₂) := valGe_mono (by omega) (valGe_mul hE.a1 hvt₂)
      have g2 : ValGe p 1 (E.a₂ * t₂ ^ 2) := valGe_mono (by omega) (valGe_mul hE.a2 (valGe_pow 2 hvt₂))
      have hw12 : ValGe p (3 * (r : ℤ)) (w₁ + w₂) := valGe_add hvw₁' hvw₂'
      have g3 : ValGe p 1 (E.a₃ * (w₁ + w₂)) := valGe_mono (by omega) (valGe_mul hE.a3 hw12)
      have g4 : ValGe p 1 (E.a₄ * t₂ * (w₁ + w₂)) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul hE.a4 hvt₂) hw12)
      have hwsq : ValGe p (6 * (r : ℤ)) (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) :=
        valGe_add (valGe_add (valGe_mono (by omega) (valGe_pow 2 hvw₁'))
          (valGe_mono (by omega) (valGe_mul hvw₁' hvw₂')))
          (valGe_mono (by omega) (valGe_pow 2 hvw₂'))
      have g5 : ValGe p 1 (E.a₆ * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) :=
        valGe_mono (by omega) (valGe_mul hE.a6 hwsq)
      exact valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5
    have hB_ge : ValGe p (2 * (r : ℤ)) B := by
      have g1 : ValGe p (2 * (r : ℤ)) (t₁ ^ 2) := valGe_mono (by omega) (valGe_pow 2 hvt₁)
      have g2 : ValGe p (2 * (r : ℤ)) (t₁ * t₂) := valGe_mono (by omega) (valGe_mul hvt₁ hvt₂)
      have g3 : ValGe p (2 * (r : ℤ)) (t₂ ^ 2) := valGe_mono (by omega) (valGe_pow 2 hvt₂)
      have g4 : ValGe p (2 * (r : ℤ)) (E.a₁ * w₁) := valGe_mono (by omega) (valGe_mul hE.a1 hvw₁')
      have g5 : ValGe p (2 * (r : ℤ)) (E.a₂ * (t₁ + t₂) * w₁) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul hE.a2 (valGe_add hvt₁ hvt₂)) hvw₁')
      have g6 : ValGe p (2 * (r : ℤ)) (E.a₄ * w₁ ^ 2) :=
        valGe_mono (by omega) (valGe_mul hE.a4 (valGe_pow 2 hvw₁'))
      exact valGe_add (valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5) g6
    set lam := B / A
    set nu := w₁ - lam * t₁
    have hlam_ge : ValGe p (2 * (r : ℤ)) lam := valGe_div_of_val_zero hB_ge hA_val.1 hA_val.2
    have hnu_ge : ValGe p (3 * (r : ℤ)) nu :=
      valGe_sub hvw₁' (valGe_mono (by omega) (valGe_mul hlam_ge hvt₁))
    have hl1 : w₁ = lam * t₁ + nu := by dsimp only [nu]; ring
    have hl2 : w₂ = lam * t₂ + nu := by
      have hdiff : w₂ - w₁ = lam * (t₂ - t₁) := by
        dsimp only [lam]; field_simp [hA_val.1]; linear_combination hAB
      linarith [hl1, hdiff]
    have htan : t₁ = t₂ →
        lam * (1 - E.a₁ * t₁ - E.a₂ * t₁ ^ 2 - 2 * E.a₃ * w₁ - 2 * E.a₄ * t₁ * w₁ - 3 * E.a₆ * w₁ ^ 2) =
          3 * t₁ ^ 2 + E.a₁ * w₁ + 2 * E.a₂ * t₁ * w₁ + E.a₄ * w₁ ^ 2 := by
      intro hteq
      have hweq : w₁ = w₂ := by
        have h0 : (w₂ - w₁) * A = 0 := by rw [hAB, hteq, sub_self, zero_mul]
        linarith [(mul_eq_zero.mp h0).resolve_right hA_val.1]
      dsimp only [lam]
      have hA_eq : A = 1 - E.a₁ * t₁ - E.a₂ * t₁ ^ 2 - 2 * E.a₃ * w₁ -
          2 * E.a₄ * t₁ * w₁ - 3 * E.a₆ * w₁ ^ 2 := by
        dsimp only [A]; rw [← hteq, ← hweq]; ring
      have hB_eq : B = 3 * t₁ ^ 2 + E.a₁ * w₁ + 2 * E.a₂ * t₁ * w₁ + E.a₄ * w₁ ^ 2 := by
        dsimp only [B]; rw [← hteq]; ring
      rw [← hA_eq, ← hB_eq, div_mul_cancel₀ _ hA_val.1]
    -- Show nu ≠ 0 and slope = lam / nu
    have hnu_ne_and_slope : nu ≠ 0 ∧ E.toAffine.slope x₁ x₂ y₁ y₂ = lam / nu := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ E.toAffine.negY x₂ y₂ := fun h => hxy ⟨hx, h⟩
        have hy12 : y₁ = y₂ := WeierstrassCurve.Affine.Y_eq_of_Y_ne hns₁.1 hns₂.1 hx hy
        have hteq : t₁ = t₂ := by dsimp only [t₁, t₂]; rw [hx, hy12]
        have hweq : w₁ = w₂ := by dsimp only [w₁, w₂]; rw [hy12]
        have hA_eq : A = 1 - E.a₁ * t₁ - E.a₂ * t₁ ^ 2 - 2 * E.a₃ * w₁ -
            2 * E.a₄ * t₁ * w₁ - 3 * E.a₆ * w₁ ^ 2 := by
          dsimp only [A]; rw [← hteq, ← hweq]; ring
        have hB_eq : B = 3 * t₁ ^ 2 + E.a₁ * w₁ + 2 * E.a₂ * t₁ * w₁ + E.a₄ * w₁ ^ 2 := by
          dsimp only [B]; rw [← hteq]; ring
        have hnu_id : nu * A = w₁ ^ 2 * (y₁ - E.toAffine.negY x₁ y₁) := by
          have hnuA : nu * A = w₁ * A - t₁ * B := by
            dsimp only [nu, lam]; field_simp [hA_val.1]
          rw [hnuA, hA_eq, hB_eq, WeierstrassCurve.Affine.negY]
          dsimp only [t₁, w₁]
          have hEq1' : y₁ ^ 2 + E.a₁ * x₁ * y₁ + E.a₃ * y₁ =
              x₁ ^ 3 + E.a₂ * x₁ ^ 2 + E.a₄ * x₁ + E.a₆ := by
            simpa [WeierstrassCurve.Affine.equation_iff] using hns₁.1
          field_simp [hy₁0]
          linear_combination -3 * hEq1'
        have hyneneg1 : y₁ - E.toAffine.negY x₁ y₁ ≠ 0 := by
          rw [← hx, ← hy12] at hy
          exact sub_ne_zero.mpr hy
        have hnu_ne : nu ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hnu_id
          exact mul_ne_zero (pow_ne_zero 2 hw₁0) hyneneg1 hnu_id.symm
        refine ⟨hnu_ne, ?_⟩
        rw [WeierstrassCurve.Affine.slope_of_Y_ne hx hy]
        have hB_xy : B = w₁ ^ 2 * (3 * x₁ ^ 2 + 2 * E.a₂ * x₁ + E.a₄ - E.a₁ * y₁) := by
          rw [hB_eq]; dsimp only [t₁, w₁]; field_simp [hy₁0]; ring
        dsimp only [lam]
        have : B / A / nu = B / (nu * A) := by ring
        rw [this, hnu_id, hB_xy]
        field_simp [hw₁0, hyneneg1]
      · have hx1 : x₁ = t₁ / w₁ := by dsimp only [t₁, w₁]; field_simp [hy₁0]
        have hx2 : x₂ = t₂ / w₂ := by dsimp only [t₂, w₂]; field_simp [hy₂0]
        have hy1 : y₁ = -1 / w₁ := by dsimp only [w₁]; field_simp [hy₁0]
        have hy2 : y₂ = -1 / w₂ := by dsimp only [w₂]; field_simp [hy₂0]
        have hdx : x₁ - x₂ = nu * (t₁ - t₂) / (w₁ * w₂) := by
          rw [hx1, hx2]
          field_simp [hw₁0, hw₂0]
          rw [hl1, hl2]
          ring
        have hdy : y₁ - y₂ = lam * (t₁ - t₂) / (w₁ * w₂) := by
          rw [hy1, hy2]
          field_simp [hw₁0, hw₂0]
          rw [hl1, hl2]
          ring
        have hnu_ne : nu ≠ 0 := by
          intro h0
          rw [h0, zero_mul, zero_div] at hdx
          exact sub_ne_zero.mpr hx hdx
        have ht_ne : t₁ - t₂ ≠ 0 := by
          intro h0
          rw [h0, mul_zero, zero_div] at hdx
          exact sub_ne_zero.mpr hx hdx
        refine ⟨hnu_ne, ?_⟩
        rw [WeierstrassCurve.Affine.slope_of_X_ne hx, hdx, hdy]
        field_simp [hw₁0, hw₂0, hnu_ne, ht_ne]
    rcases hnu_ne_and_slope with ⟨hnu_ne, hslope⟩
    set c3 := 1 + E.a₂ * lam + E.a₄ * lam ^ 2 + E.a₆ * lam ^ 3
    set c2 := E.a₁ * lam + E.a₂ * nu + E.a₃ * lam ^ 2 + 2 * E.a₄ * lam * nu + 3 * E.a₆ * lam ^ 2 * nu
    have hc3_val : c3 ≠ 0 ∧ padicValRat p c3 = 0 := by
      have hc3_eq : c3 = 1 + (E.a₂ * lam + E.a₄ * lam ^ 2 + E.a₆ * lam ^ 3) := by
        dsimp only [c3]; ring
      rw [hc3_eq]
      apply val_one_add_of_valGe_pos
      have g1 : ValGe p 1 (E.a₂ * lam) := valGe_mono (by omega) (valGe_mul hE.a2 hlam_ge)
      have g2 : ValGe p 1 (E.a₄ * lam ^ 2) := valGe_mono (by omega) (valGe_mul hE.a4 (valGe_pow 2 hlam_ge))
      have g3 : ValGe p 1 (E.a₆ * lam ^ 3) := valGe_mono (by omega) (valGe_mul hE.a6 (valGe_pow 3 hlam_ge))
      exact valGe_add (valGe_add g1 g2) g3
    have hc2_ge : ValGe p (2 * (r : ℤ) + 1) c2 := by
      have g1 : ValGe p (2 * (r : ℤ) + 1) (E.a₁ * lam) :=
        valGe_mono (by omega) (valGe_mul hE.a1 hlam_ge)
      have g2 : ValGe p (2 * (r : ℤ) + 1) (E.a₂ * nu) :=
        valGe_mono (by omega) (valGe_mul hE.a2 hnu_ge)
      have g3 : ValGe p (2 * (r : ℤ) + 1) (E.a₃ * lam ^ 2) :=
        valGe_mono (by omega) (valGe_mul hE.a3 (valGe_pow 2 hlam_ge))
      have g4 : ValGe p (2 * (r : ℤ) + 1) (2 * E.a₄ * lam * nu) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul (valGe_mul (valGe_of_nat p 2) hE.a4) hlam_ge) hnu_ge)
      have g5 : ValGe p (2 * (r : ℤ) + 1) (3 * E.a₆ * lam ^ 2 * nu) :=
        valGe_mono (by omega) (valGe_mul (valGe_mul (valGe_mul (valGe_of_nat p 3) hE.a6) (valGe_pow 2 hlam_ge)) hnu_ge)
      exact valGe_add (valGe_add (valGe_add (valGe_add g1 g2) g3) g4) g5
    set t₃ := -t₁ - t₂ - c2 / c3
    set w₃ := lam * t₃ + nu
    obtain ⟨_, _, heq3, hnu3, hsumx⟩ :=
      cubic_vieta_identities heq1 heq2 hl1 hl2 htan hc3_val.1
    exact add_inFilt_finish hE hr hns₁ hns₂ hxy rfl rfl rfl rfl hy₁0 hy₂0 hw₁0 hw₂0
      hvt₁ hvt₂ hlam_ge hnu_ge hnu_ne hslope hc3_val hc2_ge rfl rfl hl1 heq3 hnu3 hsumx

private lemma nsmul_inFilt_and_param {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {r : ℕ} (hr : 1 ≤ r) {Q : E.toAffine.Point}
    (hQ : InFilt E p r Q) (a : ℕ) :
    InFilt E p r (a • Q) ∧ ValGe p (2 * (r : ℤ) + 1) (param (a • Q) - (a : ℚ) * param Q) := by
  induction a with
  | zero =>
    refine ⟨Or.inl rfl, ?_⟩
    simp [param, ValGe]
  | succ a ih =>
    rw [add_nsmul, one_smul]
    obtain ⟨h1, h2⟩ := add_inFilt_and_param hE hr ih.1 hQ
    refine ⟨h1, ?_⟩
    have hsplit : param (a • Q + Q) - ((a + 1 : ℕ) : ℚ) * param Q =
        (param (a • Q + Q) - (param (a • Q) + param Q)) +
        (param (a • Q) - (a : ℚ) * param Q) := by push_cast; ring
    rw [hsplit]
    exact valGe_add h2 ih.2

private lemma param_val_nsmul {E : WeierstrassCurve ℚ} {p : ℕ} [Fact p.Prime]
    (hE : PIntegralCurve E p) {Q : E.toAffine.Point}
    (hQ : InFilt E p 1 Q) (hQ0 : Q ≠ 0) :
    ∀ k : ℕ, 0 < k →
      InFilt E p 1 (k • Q) ∧
      (k • Q ≠ 0 → padicValRat p (param (k • Q)) =
        padicValRat p (param Q) + (k.factorization p : ℤ)) := by
  have hbase : ∀ (R : E.toAffine.Point), InFilt E p 1 R → R ≠ 0 →
      ∀ (a : ℕ), 0 < a → Nat.Coprime p a →
        InFilt E p 1 (a • R) ∧
        (a • R ≠ 0 → padicValRat p (param (a • R)) = padicValRat p (param R)) := by
    intro R hR hR0 a ha hcop
    rcases hR with rfl | ⟨x, y, hns, rfl, hx0, hxval⟩
    · exact (hR0 rfl).elim
    obtain ⟨_, ht0, _, hvt1, hx_eq, _, _⟩ := param_val_of_inFilt hE le_rfl hns hx0 hxval
    have hp_eq : param (WeierstrassCurve.Affine.Point.some x y hns) = -x / y := rfl
    set r := (padicValRat p (-x / y)).toNat
    have hr1 : 1 ≤ r := by omega
    have hvr : padicValRat p (-x / y) = (r : ℤ) := by omega
    have hRr : InFilt E p r (WeierstrassCurve.Affine.Point.some x y hns) :=
      Or.inr ⟨x, y, hns, rfl, hx0, by omega⟩
    obtain ⟨hinf, herr⟩ := nsmul_inFilt_and_param hE hr1 hRr a
    refine ⟨inFilt_mono hr1 hinf, fun _ => ?_⟩
    have ha0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
    have hva : padicValRat p (a : ℚ) = 0 := by
      rw [padicValRat.of_nat]
      have hndvd : ¬ p ∣ a := (Fact.out : p.Prime).coprime_iff_not_dvd.mp hcop
      simp [padicValNat.eq_zero_of_not_dvd hndvd]
    rw [hp_eq] at herr ⊢
    have hq0 : (a : ℚ) * (-x / y) ≠ 0 := mul_ne_zero ha0 ht0
    have hvq : padicValRat p ((a : ℚ) * (-x / y)) = (r : ℤ) := by
      rw [padicValRat.mul ha0 ht0, hva, zero_add, hvr]
    have hsplit : param (a • WeierstrassCurve.Affine.Point.some x y hns) =
        (a : ℚ) * (-x / y) +
        (param (a • WeierstrassCurve.Affine.Point.some x y hns) - (a : ℚ) * (-x / y)) := by ring
    rw [hsplit]
    have hres := val_add_eq_of_valGe_gt hq0 (valGe_mono (by omega) herr)
    rw [hres.2, hvq, hvr]
  have hstep_p : ∀ (R : E.toAffine.Point), InFilt E p 1 R → R ≠ 0 →
      InFilt E p 1 (p • R) ∧ p • R ≠ 0 ∧
      padicValRat p (param (p • R)) = padicValRat p (param R) + 1 := by
    intro R hR hR0
    rcases hR with rfl | ⟨x, y, hns, rfl, hx0, hxval⟩
    · exact (hR0 rfl).elim
    obtain ⟨_, ht0, _, hvt1, hx_eq, _, _⟩ := param_val_of_inFilt hE le_rfl hns hx0 hxval
    have hp_eq : param (WeierstrassCurve.Affine.Point.some x y hns) = -x / y := rfl
    set r := (padicValRat p (-x / y)).toNat
    have hr1 : 1 ≤ r := by omega
    have hvr : padicValRat p (-x / y) = (r : ℤ) := by omega
    have hRr : InFilt E p r (WeierstrassCurve.Affine.Point.some x y hns) :=
      Or.inr ⟨x, y, hns, rfl, hx0, by omega⟩
    obtain ⟨hinf, herr⟩ := nsmul_inFilt_and_param hE hr1 hRr p
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hvp : padicValRat p (p : ℚ) = 1 := padicValRat.self (Fact.out : p.Prime).one_lt
    rw [hp_eq] at herr ⊢
    have hq0 : (p : ℚ) * (-x / y) ≠ 0 := mul_ne_zero hp0 ht0
    have hvq : padicValRat p ((p : ℚ) * (-x / y)) = (r : ℤ) + 1 := by
      rw [padicValRat.mul hp0 ht0, hvp, hvr]; ring
    have hsplit : param (p • WeierstrassCurve.Affine.Point.some x y hns) =
        (p : ℚ) * (-x / y) +
        (param (p • WeierstrassCurve.Affine.Point.some x y hns) - (p : ℚ) * (-x / y)) := by ring
    have hres := val_add_eq_of_valGe_gt hq0 (valGe_mono (by omega) herr)
    rw [← hsplit] at hres
    refine ⟨inFilt_mono hr1 hinf, ?_, ?_⟩
    · intro hzero
      rw [hzero] at hres
      exact hres.1 rfl
    · rw [hres.2, hvq, hvr]
  have hpow : ∀ e : ℕ, InFilt E p 1 ((p ^ e) • Q) ∧ (p ^ e) • Q ≠ 0 ∧
      padicValRat p (param ((p ^ e) • Q)) = padicValRat p (param Q) + (e : ℤ) := by
    intro e
    induction e with
    | zero =>
      simp [hQ, hQ0]
    | succ e ih =>
      rw [pow_succ', mul_smul]
      obtain ⟨h1, h2, h3⟩ := hstep_p _ ih.1 ih.2.1
      refine ⟨h1, h2, ?_⟩
      rw [h3, ih.2.2]
      push_cast; ring
  intro k hk
  set e := k.factorization p
  set c := ordCompl[p] k
  have hdecomp : p ^ e * c = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hc_pos : 0 < c := Nat.ordCompl_pos p hk.ne'
  have hcop : Nat.Coprime p c := Nat.coprime_ordCompl (Fact.out : p.Prime) hk.ne'
  obtain ⟨h1, h2, h3⟩ := hpow e
  obtain ⟨h4, h5⟩ := hbase ((p ^ e) • Q) h1 h2 c hc_pos hcop
  have hsmul : k • Q = c • ((p ^ e) • Q) := by
    rw [← mul_smul, mul_comm, hdecomp]
  rw [hsmul]
  refine ⟨h4, fun hne => ?_⟩
  rw [h5 hne, h3]

/- ### Part 5: Denominator valuation bound and final limit -/

private lemma rat_den_factorization_le {p : ℕ} [Fact p.Prime] {q : ℚ} (hq : q ≠ 0) :
    (q.den.factorization p : ℤ) ≤ max 0 (-padicValRat p q) := by
  have hdef : padicValRat p q = (padicValInt p q.num : ℤ) - (padicValNat p q.den : ℤ) := by
    rw [padicValRat_def]
  have hden_pos : q.den ≠ 0 := q.den_nz
  have hnum_ne : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
  have hfac_den : q.den.factorization p = padicValNat p q.den :=
    Nat.factorization_def q.den Fact.out
  have hfac_num : q.num.natAbs.factorization p = padicValNat p q.num.natAbs :=
    Nat.factorization_def q.num.natAbs Fact.out
  have hpadic_int : padicValInt p q.num = padicValNat p q.num.natAbs := rfl
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  by_cases hdvd : p ∣ q.den
  · have hndvd : ¬ p ∣ q.num.natAbs := by
      intro h
      exact (Fact.out : p.Prime).not_dvd_one (hcop ▸ Nat.dvd_gcd h hdvd)
    have hz : padicValNat p q.num.natAbs = 0 := padicValNat.eq_zero_of_not_dvd hndvd
    rw [hfac_den]
    have hval : padicValRat p q = -(padicValNat p q.den : ℤ) := by
      rw [hdef, hpadic_int, hz]; simp
    rw [hval]
    omega
  · rw [hfac_den, padicValNat.eq_zero_of_not_dvd hdvd]
    simp

theorem main_proof :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1.H2 := by
  classical
  intro W hw hW d p
  dsimp only [d]
  by_cases hp : p.Prime
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨h0, hneg⟩ := W_zero_and_neg hw
    obtain ⟨hdvd, h1, E, x, y, hΔ, hEq, hψ⟩ := hw
    have hns : E.toAffine.Nonsingular x y :=
      (E.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp hEq
    set P : E.toAffine.Point := WeierstrassCurve.Affine.Point.some x y hns
    -- Choose scaling exponent M so E' = scaleCurve E (p^M) has v_p(a'_i) ≥ 1
    set m0 : ℤ := min (min (min (min (padicValRat p E.a₁) (padicValRat p E.a₂))
      (padicValRat p E.a₃)) (padicValRat p E.a₄)) (padicValRat p E.a₆)
    set M : ℕ := (1 - min 0 m0).toNat
    have hM1 : 1 ≤ (M : ℤ) + padicValRat p E.a₁ := by omega
    have hM2 : 1 ≤ (M : ℤ) + padicValRat p E.a₂ := by omega
    have hM3 : 1 ≤ (M : ℤ) + padicValRat p E.a₃ := by omega
    have hM4 : 1 ≤ (M : ℤ) + padicValRat p E.a₄ := by omega
    have hM6 : 1 ≤ (M : ℤ) + padicValRat p E.a₆ := by omega
    set u : ℚ := (p : ℚ) ^ M
    have hu_ne : u ≠ 0 := pow_ne_zero M (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hvu : padicValRat p u = (M : ℤ) := by
      dsimp only [u]
      rw [padicValRat.pow (p : ℚ), padicValRat.self hp.one_lt, mul_one]
    set E' := scaleCurve E u
    have hE' : PIntegralCurve E' p := by
      have mk_ge : ∀ (k : ℕ) (hk : 1 ≤ k) (c : ℚ), 1 ≤ (M : ℤ) + padicValRat p c →
          ValGe p 1 (u ^ k * c) := by
        intro k hk c hc
        by_cases hc0 : c = 0
        · simp [ValGe, hc0]
        right
        rw [padicValRat.mul (pow_ne_zero k hu_ne) hc0, padicValRat.pow u, hvu]
        have hM_nonneg : (0 : ℤ) ≤ M := Nat.cast_nonneg M
        nlinarith
      exact ⟨by simpa only [E', scaleCurve, pow_one] using mk_ge 1 (by decide) E.a₁ hM1,
        mk_ge 2 (by decide) E.a₂ hM2,
        mk_ge 3 (by decide) E.a₃ hM3, mk_ge 4 (by decide) E.a₄ hM4,
        mk_ge 6 (by decide) E.a₆ hM6⟩
    set φ := scalePointHom E u hu_ne hΔ
    set P' : E'.toAffine.Point := φ P
    -- Every n ≥ 1 has n • P' = some (u^2 * x_n) (u^3 * y_n) with x_n - x = -W(n+1)W(n-1)/W(n)^2
    have hcoords := nsmul_coords hdvd h1 h0 hneg hW E x y hΔ hEq hψ
    -- Bound -v_p(x'_n) ≤ C₁ + 2*n for all n ≥ 1
    have hbound_x' : ∃ C₁ : ℕ, ∀ n : ℕ, 1 ≤ n →
        ∀ (xn yn : ℚ) (hnsn : E'.toAffine.Nonsingular xn yn),
          n • P' = WeierstrassCurve.Affine.Point.some xn yn hnsn →
          xn ≠ 0 → -padicValRat p xn ≤ (C₁ : ℤ) + 2 * (n : ℤ) := by
      -- Subgroup H = {n : ℤ | InFilt E' p 1 (n • P')}
      have hH_add : ∀ a b : ℤ, InFilt E' p 1 (a • P') → InFilt E' p 1 (b • P') →
          InFilt E' p 1 ((a + b) • P') := by
        intro a b ha hb
        rw [add_zsmul]
        exact (add_inFilt_and_param hE' le_rfl ha hb).1
      have hH_neg : ∀ a : ℤ, InFilt E' p 1 (a • P') → InFilt E' p 1 ((-a) • P') := by
        intro a ha
        rw [neg_zsmul]
        exact (neg_inFilt_and_param hE' le_rfl ha).1
      by_cases hex : ∃ m : ℕ, 0 < m ∧ InFilt E' p 1 (m • P')
      · set m := Nat.find hex
        have hm_spec : 0 < m ∧ InFilt E' p 1 (m • P') := Nat.find_spec hex
        have hm_min : ∀ j : ℕ, j < m → ¬ (0 < j ∧ InFilt E' p 1 (j • P')) :=
          fun j hj => Nat.find_min hex hj
        -- m • P' ≠ 0 because m • P = some ...
        have hmP'_ne : m • P' ≠ 0 := by
          obtain ⟨xm, ym, hnsm, hPm, _, _⟩ := hcoords m hm_spec.1
          have h1' : m • P' = φ (m • P) := (map_nsmul φ m P).symm
          rw [h1', hPm]
          exact WeierstrassCurve.Affine.Point.some_ne_zero _
        -- Extract base valuation r₀
        have hr0_def : 0 ≤ padicValRat p (param (m • P')) := by
          rcases hm_spec.2 with hzero | ⟨xm, ym, hnsm, hEqm, hxm0, hxmval⟩
          · exact (hmP'_ne hzero).elim
          rw [hEqm]
          obtain ⟨_, _, _, hvt1, _, _, _⟩ := param_val_of_inFilt hE' le_rfl hnsm hxm0 hxmval
          change 0 ≤ padicValRat p (-xm / ym)
          omega
        set r₀ : ℕ := (padicValRat p (param (m • P'))).toNat
        have hr0_eq : padicValRat p (param (m • P')) = (r₀ : ℤ) := by omega
        refine ⟨2 * r₀, fun n hn xn yn hnsn hPn hxn0 => ?_⟩
        by_cases hneg_val : padicValRat p xn < 0
        · -- Then n • P' ∈ E'_1, so m ∣ n!
          have hn_in : InFilt E' p 1 (n • P') := by
            obtain ⟨_, s, hs1, hxs, _⟩ := val_x_y_of_neg hE' hnsn.1 hxn0 hneg_val
            exact Or.inr ⟨xn, yn, hnsn, hPn, hxn0, by omega⟩
          have hm_dvd : m ∣ n := by
            by_contra hndvd
            set q := n / m
            set rem := n % m
            have hrem_pos : 0 < rem := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
            have hrem_lt : rem < m := Nat.mod_lt n hm_spec.1
            have hrem_eq : (rem : ℤ) = (n : ℤ) + (-(q : ℤ) * (m : ℤ)) := by
              have hdm : (m : ℤ) * (q : ℤ) + (rem : ℤ) = (n : ℤ) := by
                exact_mod_cast Nat.div_add_mod n m
              linarith
            have hqm_in : InFilt E' p 1 (((q : ℤ) * (m : ℤ)) • P') := by
              have h1' : ((q : ℤ) * (m : ℤ)) • P' = q • (m • P') := by
                rw [mul_zsmul, natCast_zsmul, natCast_zsmul]
              rw [h1']
              exact (nsmul_inFilt_and_param hE' le_rfl hm_spec.2 q).1
            have hrem_in : InFilt E' p 1 (rem • P') := by
              have hrem_cast : rem • P' = (rem : ℤ) • P' := (natCast_zsmul P' rem).symm
              rw [hrem_cast, hrem_eq]
              have : -(q : ℤ) * (m : ℤ) = -((q : ℤ) * (m : ℤ)) := by ring
              rw [this]
              exact hH_add (n : ℤ) (-((q : ℤ) * (m : ℤ)))
                (by rwa [natCast_zsmul]) (hH_neg _ hqm_in)
            exact hm_min rem hrem_lt ⟨hrem_pos, hrem_in⟩
          obtain ⟨k, rfl⟩ := hm_dvd
          have hk_pos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with rfl | hk
            · simp at hn
            · exact hk
          have hk_smul : (m * k) • P' = k • (m • P') := by rw [mul_comm, mul_smul]
          have hP'_ne : k • (m • P') ≠ 0 := by
            rw [← hk_smul, hPn]; exact WeierstrassCurve.Affine.Point.some_ne_zero _
          have hval_param := (param_val_nsmul hE' hm_spec.2 hmP'_ne k hk_pos).2 hP'_ne
          rw [← hk_smul, hPn] at hval_param
          have hpeq : param (WeierstrassCurve.Affine.Point.some xn yn hnsn) = -xn / yn := rfl
          rw [hpeq] at hval_param
          obtain ⟨_, _, _, _, hxeq, _, _⟩ :=
            param_val_of_inFilt hE' le_rfl hnsn hxn0 (by
              obtain ⟨_, s, hs1, hxs, _⟩ := val_x_y_of_neg hE' hnsn.1 hxn0 hneg_val
              omega)
          have hfac_le : k.factorization p ≤ m * k := by
            have h1' : p ^ k.factorization p ∣ k := Nat.ordProj_dvd k p
            have h2' : p ^ k.factorization p ≤ k := Nat.le_of_dvd hk_pos h1'
            have h3' : k.factorization p < 2 ^ k.factorization p := Nat.lt_two_pow_self
            have h4' : 2 ^ k.factorization p ≤ p ^ k.factorization p :=
              Nat.pow_le_pow_left hp.two_le _
            have h5' : k ≤ m * k := Nat.le_mul_of_pos_left k hm_spec.1
            omega
          omega
        · omega
      · refine ⟨0, fun n hn xn yn hnsn hPn hxn0 => ?_⟩
        by_contra hlt
        have hneg_val : padicValRat p xn < 0 := by omega
        obtain ⟨_, s, hs1, hxs, _⟩ := val_x_y_of_neg hE' hnsn.1 hxn0 hneg_val
        exact hex ⟨n, by omega, Or.inr ⟨xn, yn, hnsn, hPn, hxn0, by omega⟩⟩
    obtain ⟨C₁, hC₁⟩ := hbound_x'
    -- Translate bound on -v_p(x'_n) to bound on (d n).factorization p
    set C₂ : ℕ := (max 0 (-padicValRat p x)).toNat
    set C : ℕ := max C₂ (2 * M + C₁)
    have hbound_d : ∀ n : ℕ, 2 ≤ n →
        ((W (n : ℤ)).natAbs ^ 2 /
          Nat.gcd ((W (↑(n + 1) : ℤ)).natAbs * (W (↑(n - 1) : ℤ)).natAbs)
            ((W (n : ℤ)).natAbs ^ 2)).factorization p ≤ C + 2 * n := by
      intro n hn2
      obtain ⟨xn, yn, hnsn, hPn, hxn, _⟩ := hcoords n (by omega)
      set q : ℚ := xn - x
      have hq_eq : q = -((W ((n : ℤ) + 1) : ℚ) * (W ((n : ℤ) - 1) : ℚ)) / (W (n : ℤ) : ℚ) ^ 2 := by
        dsimp only [q]; rw [hxn]; ring
      have hWn_ne : W (n : ℤ) ≠ 0 := hW n (by omega)
      have hWnp1_ne : W ((n : ℤ) + 1) ≠ 0 := hW ((n : ℤ) + 1) (by omega)
      have hWnm1_ne : W ((n : ℤ) - 1) ≠ 0 := hW ((n : ℤ) - 1) (by omega)
      have hq_ne : q ≠ 0 := by
        rw [hq_eq]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (Int.cast_ne_zero.mpr hWnp1_ne)
          (Int.cast_ne_zero.mpr hWnm1_ne))) (pow_ne_zero 2 (Int.cast_ne_zero.mpr hWn_ne))
      -- Identify q.den with d n
      have hcast_np1 : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by omega
      have hcast_nm1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
      have hden_eq : q.den =
          (W (n : ℤ)).natAbs ^ 2 /
            Nat.gcd ((W (↑(n + 1) : ℤ)).natAbs * (W (↑(n - 1) : ℤ)).natAbs)
              ((W (n : ℤ)).natAbs ^ 2) := by
        set a : ℤ := -(W ((n : ℤ) + 1) * W ((n : ℤ) - 1))
        set b : ℕ := (W (n : ℤ)).natAbs ^ 2
        have hb_pos : 0 < b := pow_pos (Int.natAbs_pos.mpr hWn_ne) 2
        have hq_div : q = (a : ℚ) / (b : ℚ) := by
          rw [hq_eq]
          dsimp only [a, b]
          push_cast
          have hsq : ((W (n : ℤ)).natAbs : ℚ) ^ 2 = (W (n : ℤ) : ℚ) ^ 2 := by
            have h1' : (((W (n : ℤ)).natAbs : ℤ) ^ 2 : ℤ) = W (n : ℤ) ^ 2 := Int.natAbs_sq _
            have h2' := congrArg (Int.cast : ℤ → ℚ) h1'
            simp only [Int.cast_pow, Int.cast_natCast] at h2'
            exact h2'
          rw [hsq]
        have hnum_den : q.num * (b : ℤ) = a * (q.den : ℤ) := by
          have h1 : (q.num : ℚ) / (q.den : ℚ) = (a : ℚ) / (b : ℚ) := by
            rw [Rat.num_div_den]; exact hq_div
          have h2 : (q.num : ℚ) * (b : ℚ) = (a : ℚ) * (q.den : ℚ) := by
            have hd0 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
            have hb0 : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb_pos.ne'
            field_simp [hd0, hb0] at h1
            linarith
          exact_mod_cast h2
        have habs : q.num.natAbs * b = a.natAbs * q.den := by
          have := congrArg Int.natAbs hnum_den
          simpa [Int.natAbs_mul] using this
        have hdvd_b : q.den ∣ b := by
          have h1 : q.den ∣ q.num.natAbs * b := ⟨a.natAbs, by linarith⟩
          exact q.reduced.symm.dvd_of_dvd_mul_left h1
        obtain ⟨k, hk_eq⟩ := hdvd_b
        have hk_pos : 0 < k := by
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp at hk_eq; omega
          · exact hk
        have ha_eq : a.natAbs = q.num.natAbs * k := by
          have h1 : q.num.natAbs * (q.den * k) = a.natAbs * q.den := by rwa [← hk_eq]
          have h2 : (q.num.natAbs * k) * q.den = a.natAbs * q.den := by linarith
          exact (Nat.mul_right_cancel (Nat.pos_of_ne_zero q.den_nz) h2).symm
        have ha_natAbs : a.natAbs = (W (↑(n + 1) : ℤ)).natAbs * (W (↑(n - 1) : ℤ)).natAbs := by
          dsimp only [a]
          rw [Int.natAbs_neg, Int.natAbs_mul, hcast_np1, hcast_nm1]
        have hgcd : Nat.gcd a.natAbs b = k := by
          rw [ha_eq, hk_eq, Nat.mul_comm q.num.natAbs k, Nat.mul_comm q.den k,
            Nat.gcd_mul_left, q.reduced, mul_one]
        rw [← ha_natAbs]
        change q.den = b / Nat.gcd a.natAbs b
        rw [hgcd, hk_eq, Nat.mul_div_cancel _ hk_pos]
      rw [← hden_eq]
      have hfac_le := rat_den_factorization_le (p := p) hq_ne
      -- Bound -padicValRat p (xn - x)
      have hval_xn : xn ≠ 0 → -padicValRat p xn ≤ 2 * (M : ℤ) + (C₁ : ℤ) + 2 * (n : ℤ) := by
        intro hxn0
        have hPn' : n • P' = φ (n • P) := (map_nsmul φ n P).symm
        rw [hPn] at hPn'
        have hxn'_ne : u ^ 2 * xn ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu_ne) hxn0
        have hbound' := hC₁ n (by omega) (u ^ 2 * xn) (u ^ 3 * yn) _ hPn' hxn'_ne
        rw [padicValRat.mul (pow_ne_zero 2 hu_ne) hxn0, padicValRat.pow u, hvu] at hbound'
        omega
      have hval_q : -padicValRat p q ≤ (C : ℤ) + 2 * (n : ℤ) := by
        dsimp only [q]
        by_cases hxn0 : xn = 0
        · rw [hxn0, zero_sub, padicValRat.neg]; omega
        by_cases hx0 : x = 0
        · rw [hx0, sub_zero]; have := hval_xn hxn0; omega
        have hq_ne' : xn + -x ≠ 0 := by
          dsimp only [q] at hq_ne
          rwa [← sub_eq_add_neg]
        have hmin := padicValRat.min_le_padicValRat_add (p := p) (q := xn) (r := -x) hq_ne'
        rw [← sub_eq_add_neg, padicValRat.neg] at hmin
        have := hval_xn hxn0
        omega
      omega
    -- Conclude Tendsto ... atTop (nhds 0) via squeeze theorem
    have hupper : Tendsto (fun n : ℕ => ((C : ℝ) + 2 * (n : ℝ)) / (n : ℝ) ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (C : ℝ) / (n : ℝ) ^ 2) atTop (nhds 0) := by
        have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ 2) atTop atTop :=
          (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
        exact tendsto_const_nhds.div_atTop hpow
      have h2 : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hsum := h1.add h2
      rw [add_zero] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hnR]
    refine squeeze_zero' ?_ ?_ hupper
    · filter_upwards with n
      positivity
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have hle : (((W (n : ℤ)).natAbs ^ 2 /
          Nat.gcd ((W (↑(n + 1) : ℤ)).natAbs * (W (↑(n - 1) : ℤ)).natAbs)
            ((W (n : ℤ)).natAbs ^ 2)).factorization p : ℝ) ≤ (C : ℝ) + 2 * (n : ℝ) := by
        exact_mod_cast hbound_d n hn
      exact div_le_div_of_nonneg_right hle (by positivity)
  · -- Non-prime p: factorization p is identically 0
    have hzero : (fun n : ℕ =>
        (((W (n : ℤ)).natAbs ^ 2 /
          Nat.gcd ((W (↑(n + 1) : ℤ)).natAbs * (W (↑(n - 1) : ℤ)).natAbs)
            ((W (n : ℤ)).natAbs ^ 2)).factorization p : ℝ) / (n : ℝ) ^ 2) = fun _ => 0 := by
      funext n
      rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      simp
    rw [hzero]
    exact tendsto_const_nhds

end SilvermanEDSR1H2R1H2

theorem solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1.H2 :=
  SilvermanEDSR1H2R1H2.main_proof
end ChildH2

theorem solution : OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1.H2 :=
  OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R1_H2_R1.main ChildH1.solution ChildH2.solution
end Sol_1

-- Step proof (proverF2r for @YevhenDiachenko0): the copied height limit (R1.H2) gives the quadratic band.
namespace F2rEDS

open Filter

/-- A positive limit of `L n / n^2` gives the two-sided quadratic band of the step. -/
theorem band_of_limit (L : ℕ → ℝ) (hL0 : ∀ n, 0 ≤ L n) {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun n : ℕ => L n / (n:ℝ)^2) atTop (nhds c)) :
    ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧ (∀ m : ℕ, 0 < m → L m ≤ C*(m:ℝ)^2 + D) ∧
      ∀ᶠ n : ℕ in atTop, C/2*(n:ℝ)^2 ≤ L n := by
  have hev : ∀ᶠ n : ℕ in atTop, L n / (n:ℝ)^2 ∈ Set.Ioo (3*c/4) (5*c/4) :=
    h (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev.and (eventually_gt_atTop 0))
  have hD : 0 ≤ ∑ m ∈ Finset.range N, L m := Finset.sum_nonneg (fun m _ => hL0 m)
  refine ⟨3*c/2, ∑ m ∈ Finset.range N, L m, by linarith, hD, ?_, ?_⟩
  · intro m hm
    by_cases hmN : m < N
    · have h1 : L m ≤ ∑ m ∈ Finset.range N, L m :=
        Finset.single_le_sum (fun i _ => hL0 i) (Finset.mem_range.mpr hmN)
      have h2 : 0 ≤ 3*c/2*(m:ℝ)^2 := by positivity
      linarith
    · obtain ⟨⟨_, h2⟩, _⟩ := hN m (by omega)
      have hm2 : (0:ℝ) < (m:ℝ)^2 := by positivity
      rw [div_lt_iff₀ hm2] at h2
      nlinarith
  · filter_upwards [hev, eventually_gt_atTop 0] with n hn hnpos
    have hn2 : (0:ℝ) < (n:ℝ)^2 := by positivity
    have h1 := hn.1
    rw [lt_div_iff₀ hn2] at h1
    linarith

end F2rEDS

theorem OMA.solution :
    OMA.R_EllipticDivisibilitySequence_silverman_eds_primitive_prime_divisors_R2.H2 := by
  intro W hW hne
  obtain ⟨S₀, hS₀⟩ := Sol_1.solution W hW hne
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨c, hc, hlim⟩ := hS₀ S hS
  exact F2rEDS.band_of_limit _
    (fun n => Finset.sum_nonneg (fun p _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)))
    hc hlim
