import OMAReductions.R_oeis_a090531_R1

-- Reduction oeis-a090531.R1.H2.R1 of step oeis-a090531.R1.H2
-- Credit: @Ethant35

/-!
Two explicit centers discharge every d at most 500 and every dp dividing
500 factorial. The primality certificates use only kernel computation.
For larger moduli, a center c at modulus d reduces the lifting step to a single progression
D*k with D = 4*c^2. Let z = D*t and N = z^2*t. The largest candidate for a
prime is z^3+1. We sieve the first N positions by all primes up to z.
A surviving composite has exactly two prime factors, both above z.

The Chinese remainder calculation below gives the exact main term and
controls every inclusion-exclusion error with modulus at most t. The only
sieve input left is a one-sided estimate on the signed sum at larger moduli.
The other input counts pairs of large primes for which the product has a
rough shift by two in the prescribed progression. A union bound suffices.
-/
namespace OMA.R_oeis_a090531_R1_H2_R1

open Finset


private lemma blocks (f : ℕ → ℝ) (M n : ℕ) :
    ∑ i ∈ range (n*M), f i = ∑ j ∈ range n, ∑ i ∈ range M, f (j*M+i) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma shift (D M j i p : ℕ) (hd : p ∣ M) :
    D*(j*M+i+1) % p = D*(i+1) % p := by
  have h : j*M ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr (hd.mul_left _)
  have h' := ((h.add_right i).add_right 1).mul_left D
  simpa [Nat.ModEq] using h'

/-- The two prohibited residues are distinct and each occurs once when
we move along an arithmetic progression of invertible step modulo p. -/
private lemma two_residues (D M i p : ℕ) (hp : 2 < p) (hc : p.Coprime (D*M)) :
    (∑ j ∈ range p, if D*(j*M+i+1) % p ∈ ({1,p-1} : Finset ℕ) then (1:ℝ) else 0) = 2 := by
  let f (j : ℕ) := D*(j*M+i+1) % p
  have hm : Set.MapsTo f (range p : Set ℕ) (range p : Set ℕ) :=
    fun j _ => mem_range.mpr (Nat.mod_lt _ (by omega))
  have hi : Set.InjOn f (range p : Set ℕ) := by
    intro x hx y hy he
    have hh : D*(x*M+i+1) ≡ D*(y*M+i+1) [MOD p] := he
    rw [show D*(x*M+i+1) = D*M*x + D*(i+1) by ring,
        show D*(y*M+i+1) = D*M*y + D*(i+1) by ring] at hh
    have hxy := Nat.ModEq.cancel_left_of_coprime hc
      (Nat.ModEq.add_right_cancel' _ hh)
    exact hxy.eq_of_lt_of_lt (mem_range.mp hx) (mem_range.mp hy)
  have hfull : (range p).image f = range p :=
    eq_of_subset_of_card_le (image_subset_iff.mpr hm) (by rw [card_image_of_injOn hi])
  have hsub : ({1,p-1} : Finset ℕ) ⊆ range p := by
    intro k hk
    simp only [mem_insert,mem_singleton] at hk
    exact mem_range.mpr (by omega)
  calc
    _ = ∑ k ∈ (range p).image f, if k ∈ ({1,p-1} : Finset ℕ) then (1:ℝ) else 0 := by
      rw [sum_image hi]
    _ = 2 := by
      rw [hfull, sum_boole, show (range p).filter (fun k => k ∈ ({1,p-1} : Finset ℕ)) =
        ({1,p-1} : Finset ℕ) by ext k; simp only [mem_filter,and_iff_right_of_imp (fun h => hsub h)]]
      simp [show 1 ≠ p-1 by omega]

/-- For each prime in S, force one of the two bad residues. The exact
number of simultaneous solutions modulo the product is two to the size
of S. The proof counts lifts of each solution, including at S empty. -/
private lemma crt_count (D : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D) :
    (∑ k ∈ range (∏ p ∈ S, p), if ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)
      then (1 : ℝ) else 0) = 2^S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hn ih =>
    have hs (q : ℕ) (hq : q ∈ S) := hp q (mem_insert_of_mem hq)
    obtain ⟨hprime,hbig,hnd⟩ := hp p (mem_insert_self _ _)
    let M := ∏ q ∈ S, q
    have hc : p.Coprime (D*M) := by
      apply Nat.Coprime.mul_right (hprime.coprime_iff_not_dvd.mpr hnd)
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      exact (Nat.coprime_primes hprime (hs q hq).1).mpr (by rintro rfl; contradiction)
    rw [prod_insert hn,blocks, sum_comm,card_insert_of_notMem hn,pow_succ,← ih hs,sum_mul]
    apply sum_congr rfl
    intro i _
    have he (j : ℕ) :
        (∀ q ∈ insert p S, D*(j*M+i+1) % q ∈ ({1,q-1} : Finset ℕ)) ↔
          D*(j*M+i+1) % p ∈ ({1,p-1} : Finset ℕ) ∧
            (∀ q ∈ S, D*(i+1) % q ∈ ({1,q-1} : Finset ℕ)) := by
      rw [forall_mem_insert]
      apply and_congr_right
      intro _
      apply forall_congr'
      intro q
      apply forall_congr'
      intro hq
      rw [shift D M _ _ _ (Finset.dvd_prod_of_mem (fun j : ℕ => j) hq)]
    by_cases ht : ∀ q ∈ S, D*(i+1) % q ∈ ({1,q-1} : Finset ℕ)
    · rw [if_pos ht,one_mul,← two_residues D M i p hbig hc]
      apply sum_congr rfl
      intro j _
      apply if_congr _ rfl rfl
      exact (he j).trans ⟨And.left,fun h => ⟨h,ht⟩⟩
    · rw [if_neg ht,zero_mul]
      apply sum_eq_zero
      intro j _
      exact if_neg (fun h => ht ((he j).mp h).2)

/-- Only one incomplete period is lost. -/
private lemma periodic_error (f : ℕ → ℝ) (M : ℕ) (hM : 0 < M)
    (hf : ∀ k, 0 ≤ f k ∧ f k ≤ 1) (hper : ∀ j i, f (j*M+i)=f i) (N : ℕ) :
    |(∑ k ∈ range N, f k) - (N:ℝ)*((∑ k ∈ range M, f k)/M)| ≤ M := by
  let q := N/M
  let r := N%M
  have hN : N = q*M+r := by unfold q r; rw [mul_comm,Nat.div_add_mod]
  have hr : r ≤ M := (Nat.mod_lt _ hM).le
  let F := fun n : ℕ => ∑ k ∈ range n, f k
  have hsum : F N = (q:ℝ)*F M+F r := by
    unfold F
    conv_lhs => rw [hN,sum_range_add,blocks]
    simp only [hper,sum_const,card_range,nsmul_eq_mul]
  have hle (n : ℕ) : 0 ≤ F n ∧ F n ≤ (n:ℝ) := by
    exact ⟨sum_nonneg (fun k _ => (hf k).1), by
      calc
        F n ≤ ∑ _k ∈ range n, (1:ℝ) := sum_le_sum fun k _ => (hf k).2
        _ = _ := by simp⟩
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hr' : (r:ℝ) ≤ M := by exact_mod_cast hr
  have hs : (r:ℝ) * (F M / M) ≤ M := calc
    _ ≤ (r:ℝ)*1 := mul_le_mul_of_nonneg_left ((div_le_one hM').mpr (hle _).2) (by positivity)
    _ ≤ _ := by simpa using hr'
  have hs' : 0 ≤ (r:ℝ) * (F M / M) := by
    exact mul_nonneg (by positivity) (div_nonneg (hle _).1 hM'.le)
  have he : F N - (N:ℝ)*(F M / M) = F r - r*(F M / M) := by
    rw [hsum,show (N:ℝ) = (q:ℝ)*M+r by exact_mod_cast hN]
    field_simp
    ring
  change |F N - (N:ℝ)*(F M / M)| ≤ M
  rw [he,abs_le]
  constructor <;> linarith [(hle r).1,(hle r).2]

private lemma point_error (D N : ℕ) (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime ∧ 2 < p ∧ ¬ p ∣ D) :
    |((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ)
      - N*(∏ p ∈ S, (2:ℝ)/p)| ≤ ((∏ p ∈ S, p : ℕ) : ℝ) := by
  let M := ∏ p ∈ S, p
  have hM : 0 < M := Finset.prod_pos fun p h => (hp p h).1.pos
  let f := fun k : ℕ => if ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ) then (1:ℝ) else 0
  have hf (k : ℕ) : 0 ≤ f k ∧ f k ≤ 1 := by unfold f; split <;> simp
  have hper (j i : ℕ) : f (j*M+i) = f i := by
    apply if_congr _ rfl rfl
    apply forall_congr'
    intro p
    apply forall_congr'
    intro h
    rw [shift D M _ _ _ (dvd_prod_of_mem (fun p : ℕ => p) h)]
  have hit := periodic_error f M hM hf hper N
  have hfull : (∑ k ∈ range M, f k) = 2^S.card := crt_count D S hp
  rw [hfull] at hit
  have hpart : (∑ k ∈ range N, f k) =
      ((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ) := by
    unfold f
    exact sum_boole _ _
  rw [hpart] at hit
  rw [prod_div_distrib,prod_const,← Nat.cast_prod]
  exact hit

/-- Expand the indicator of simultaneous avoidance over the powerset. -/
private lemma exclusion (D N : ℕ) (P : Finset ℕ) :
    ((#((range N).filter (fun k => ∀ p ∈ P, D*(k+1)%p ∉ ({1,p-1} : Finset ℕ)))) : ℝ)
      = ∑ S ∈ P.powerset, (-1:ℝ)^S.card *
        ((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ) := by
  let f (k p : ℕ) : ℝ := if D*(k+1) % p ∈ ({1,p-1} : Finset ℕ) then 1 else 0
  have hid (k : ℕ) :
      (if ∀ p ∈ P, D*(k+1)%p ∉ ({1,p-1} : Finset ℕ) then (1:ℝ) else 0) =
        ∑ S ∈ P.powerset, (-1:ℝ)^S.card *
          (if ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ) then 1 else 0) := by
    calc
      _ = ∏ p ∈ P, (1+(-1:ℝ)*f k p) := by
        rw [← prod_boole]
        refine prod_congr rfl (fun p _ => ?_)
        unfold f
        split <;> rename_i h <;> simp_all only [not_not, if_true,
          mul_zero, mul_one, add_neg_cancel, add_zero]
      _ = _ := by
        rw [prod_one_add]
        apply sum_congr rfl
        intro S _
        rw [prod_mul_distrib,prod_const]
        unfold f
        rw [prod_boole]
  rw [← sum_boole]
  simp_rw [hid]
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  rw [← mul_sum, sum_boole]

private lemma main_term (N : ℕ) (P : Finset ℕ) :
    (N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ))) =
      ∑ S ∈ P.powerset, (-1:ℝ)^S.card * (N*(∏ p ∈ S, (2:ℝ)/p)) := by
  simp_rw [sub_eq_add_neg]
  rw [prod_one_add,mul_sum]
  apply sum_congr rfl
  intro S _
  rw [prod_neg]
  ring

/-- Each squarefree modulus occurs once. The total absolute error up to
t is at most t squared, regardless of how many primes are being sieved. -/
private lemma low_error (D N t : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ ¬ p ∣ D) :
    |∑ S ∈ P.powerset with (∏ p ∈ S, p) ≤ t, (-1:ℝ)^S.card *
      (((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ)
        - N*(∏ p ∈ S, (2:ℝ)/p))| ≤ (t:ℝ)^2 := by
  let L := P.powerset.filter fun S => (∏ p ∈ S, p) ≤ t
  have hs (S : Finset ℕ) (hS : S ∈ L) (p : ℕ) (h : p ∈ S) :=
    hp p ((mem_powerset.mp (mem_filter.mp hS).1) h)
  have hcard : L.card ≤ t := by
    have h := card_le_card_of_injOn (s:=L) (t:=Icc 1 t)
      (fun S => ∏ p ∈ S, p) (by
        intro S hS
        exact mem_Icc.mpr ⟨Finset.prod_pos fun p h => (hs S hS p h).1.pos,
          (mem_filter.mp hS).2⟩) (by
        intro S hS T hT he
        have ha := Nat.primeFactors_prod (s:=S) (fun p h => (hs S hS p h).1)
        have hb := Nat.primeFactors_prod (s:=T) (fun p h => (hs T hT p h).1)
        exact ha.symm.trans ((congrArg Nat.primeFactors he).trans hb))
    simpa using h
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _S ∈ L, (t:ℝ) := by
      apply sum_le_sum
      intro S hS
      rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      refine (point_error D N S (hs S hS)).trans ?_
      exact_mod_cast (mem_filter.mp hS).2
    _ = (L.card:ℝ)*t := by simp
    _ ≤ (t:ℝ)^2 := by rw [pow_two]; gcongr

/-- Comparing with all odd integers gives a telescoping lower bound.
No prime number theorem is needed to absorb the low-modulus error. -/
private lemma density (P : Finset ℕ) (z : ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ z) :
    1 ≤ (∏ p ∈ P, (1-2/(p:ℝ))) * (2*(z:ℝ)+1) := by
  let f := fun i : ℕ => 2*i+3
  let T := (range z).image f
  have hsub : P ⊆ T := by
    intro p h
    obtain ⟨hp,hl,hu⟩ := hp p h
    have ho := hp.eq_two_or_odd.resolve_left (by omega)
    exact mem_image.mpr ⟨p/2-1,mem_range.mpr (by omega),by unfold f; omega⟩
  have he (n : ℕ) : (∏ i ∈ range n, (1-2/(f i:ℝ))) * (2*(n:ℝ)+1) = 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [prod_range_succ,mul_assoc]
      have h : (1-2/(f n:ℝ)) * (2*((n+1:ℕ):ℝ)+1) = 2*(n:ℝ)+1 := by
        unfold f
        push_cast
        field_simp
        ring
      rw [h,ih]
  have hprod : (∏ p ∈ T, (1-2/(p:ℝ))) ≤ (∏ p ∈ P, (1-2/(p:ℝ))) := by
    refine prod_le_prod_of_subset_of_le_one hsub ?_ ?_
    · intro p h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      have hi : (2:ℝ) ≤ f i := by exact_mod_cast (by unfold f; omega : 2 ≤ f i)
      exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (f i:ℝ))).mpr hi)
    · intro p _ _
      exact sub_le_self _ (by positivity)
  unfold T at hprod
  rw [prod_image (by intro x _ y _ h; unfold f at h; omega : Set.InjOn f ↑(range z))] at hprod
  exact (he z).symm.trans_le (mul_le_mul_of_nonneg_right hprod (by positivity))

private lemma volume (D t : ℕ) (hD : 64 ≤ D) (ht : 0 < t)
    (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ p ≤ D*t) :
    (16:ℝ)*t^2 ≤ (((D*t)^2*t:ℕ):ℝ)*(∏ p ∈ P, (1-2/(p:ℝ))) := by
  have h := density P (D*t) hp
  let V : ℝ := ∏ p ∈ P, (1-2/(p:ℝ))
  have hd : (64:ℝ) ≤ D := by exact_mod_cast hD
  have hu : (1:ℝ) ≤ t := by exact_mod_cast ht
  have hdt : (1:ℝ) ≤ D*t := one_le_mul_of_one_le_of_one_le (by linarith) hu
  have hv : 0 ≤ V := by
    refine Finset.prod_nonneg ?_
    intro p h
    have h2 : (2:ℝ) < p := by exact_mod_cast (hp p h).2.1
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ))).mpr h2.le)
  change (16:ℝ)*t^2 ≤ _*V
  push_cast at h ⊢
  calc
    _ ≤ 16*(t:ℝ)^2*(V*(2*(D*t)+1)) := le_mul_of_one_le_right (by positivity) h
    _ = (2*(D:ℝ)*t+1)*16*t^2*V := by ring
    _ ≤ ((D:ℝ)*t*D)*t^2*V := by
      apply mul_le_mul_of_nonneg_right _ hv
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hd (show 0 ≤ (D:ℝ)*t by positivity)]
    _ = _ := by ring

/-- The large-modulus signed tail controls the count of survivors.
The small error consumes at most one sixteenth of the main term. -/
private lemma survivors (D N t : ℕ) (P : Finset ℕ)
    (hp : ∀ p ∈ P, p.Prime ∧ 2 < p ∧ ¬ p ∣ D)
    (hvol : (16:ℝ)*t^2 ≤ (N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ))))
    (htail : -((N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ)))) < 16*(∑ S ∈ P.powerset with t < (∏ p ∈ S, p), (-1:ℝ)^S.card *
        (((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ)
          - N*(∏ p ∈ S, (2:ℝ)/p)))) :
    14*((N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ)))) <
      16*((#((range N).filter (fun k => ∀ p ∈ P, D*(k+1)%p ∉ ({1,p-1} : Finset ℕ)))) : ℝ) := by
  let f (S : Finset ℕ) := (-1:ℝ)^S.card *
    (((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ)
      - N*(∏ p ∈ S, (2:ℝ)/p))
  let L := P.powerset.filter (fun S => (∏ p ∈ S, p) ≤ t)
  let H := P.powerset.filter (fun S => t < (∏ p ∈ S, p))
  let A := ((#((range N).filter (fun k => ∀ p ∈ P, D*(k+1)%p ∉ ({1,p-1} : Finset ℕ)))) : ℝ)
  let V := (N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ)))
  have hsum : (∑ S ∈ L, f S) + (∑ S ∈ H, f S) = A - V := by
    have he := sum_filter_add_sum_filter_not P.powerset (fun S => (∏ p ∈ S, p) ≤ t) f
    simp only [not_le] at he
    refine he.trans ?_
    unfold A V f
    rw [exclusion,main_term,← sum_sub_distrib]
    apply sum_congr rfl
    intro S _
    rw [mul_sub]
  have hl : -(t:ℝ)^2 ≤ ∑ S ∈ L, f S := (abs_le.mp (low_error D N t P hp)).1
  change -V < 16*∑ S ∈ H, f S at htail
  change (16:ℝ)*t^2 ≤ V at hvol
  change 14*V < 16*A
  linarith

/-- At the cubic cutoff a rough composite is a product of two primes
above z. The smaller one is bounded by the square root of the endpoint. -/
private lemma semiprime (z n : ℕ) (hn : 1 < n) (hb : n ≤ z^3+1)
    (h : z < n.minFac) (hnp : ¬ n.Prime) :
    ∃ p ∈ Ioc z (Nat.sqrt (z^3+1)), p.Prime ∧
      ∃ q ∈ Icc p ((z^3+1)/p), q.Prime ∧ p*q=n := by
  let p := n.minFac
  let q := n/p
  have hp : p.Prime := Nat.minFac_prime hn.ne'
  have he : p*q=n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hpq : p ≤ q := Nat.minFac_le_div (by omega) hnp
  have hq : 1 < q := hp.one_lt.trans_le hpq
  have hq' : q.Prime := by
    by_contra hbad
    have hlow : p ≤ q.minFac := Nat.minFac_le_of_dvd (Nat.minFac_prime hq.ne').two_le
      (by rw [← he]; exact (Nat.minFac_dvd _).mul_left _)
    have hlim : p^2 ≤ q :=
      (Nat.pow_le_pow_left hlow _).trans (Nat.minFac_sq_le_self (by omega) hbad)
    have hcube : (z+1)^3 ≤ n :=
      calc
        (z+1)^3 ≤ p^3 := Nat.pow_le_pow_left h _
        _ = p*p^2 := by ring
        _ ≤ p*q := Nat.mul_le_mul_left _ hlim
        _ = n := he
    have hz : 0 < z := by
      by_contra! hf
      have : z=0 := by omega
      simp [this] at hb
      omega
    nlinarith [Nat.zero_le (z^2)]
  have hs : p ≤ Nat.sqrt (z^3+1) :=
    Nat.le_sqrt.mpr (by rw [← pow_two]; exact (Nat.minFac_sq_le_self (by omega) hnp).trans hb)
  exact ⟨p,mem_Ioc.mpr ⟨h,hs⟩,hp,q,mem_Icc.mpr ⟨hpq,Nat.div_le_div_right hb⟩,hq',he⟩

/-- The two modular exclusions certify that the minimum prime factors
of both neighbors lie above z. -/
private lemma rough (D z k : ℕ) (hD : 64 ≤ D)
    (ha : ∀ p ∈ (range (z+1)).filter (fun p => p.Prime ∧ ¬p ∣ D),
      D*(k+1)%p ∉ ({1,p-1} : Finset ℕ)) :
    z < (D*(k+1)-1).minFac ∧ z < (D*(k+1)+1).minFac := by
  let n := D*(k+1)
  have hn : 64 ≤ n := hD.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hd (p : ℕ) (hp : p ∣ D) : p ∣ n := hp.mul_right _
  constructor
  · change z < (n-1).minFac
    let p := (n-1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdiv : p ∣ n-1 := Nat.minFac_dvd _
    have hres : n%p=1 := by
      have h : 1 ≡ n [MOD p] := (Nat.modEq_iff_dvd' (by omega)).mpr hdiv
      exact Eq.trans h.symm (Nat.mod_eq_of_lt hp.one_lt)
    have hnd : ¬ p ∣ D := fun h => by
      have hz := Nat.mod_eq_zero_of_dvd (hd p h)
      omega
    by_contra! hlt
    exact ha p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),hp,hnd⟩)
      (mem_insert.mpr (Or.inl hres))
  · change z < (n+1).minFac
    let p := (n+1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hdiv : p ∣ n+1 := Nat.minFac_dvd _
    have hnd : ¬ p ∣ D := fun h => hp.not_dvd_one ((Nat.dvd_add_iff_right (hd p h)).mpr hdiv)
    have hres : n%p=p-1 := by
      have h₀ : n+1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv
      have h₁ : p-1+1 ≡ 0 [MOD p] := by
        rw [Nat.sub_add_cancel (show 1 ≤ p from hp.pos)]
        exact Nat.modEq_zero_iff_dvd.mpr dvd_rfl
      have hh := Nat.ModEq.add_right_cancel' _ (h₀.trans h₁.symm)
      exact Eq.trans hh (Nat.mod_eq_of_lt (by have := hp.two_le; omega : p-1 < p))
    by_contra! hlt
    exact ha p (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hlt),hp,hnd⟩)
      (mem_insert.mpr (Or.inr (mem_singleton.mpr hres)))

/-- Charge the bad positions on either side to a pair of primes. The
natural index i is zero for the lower endpoint and one for the upper. -/
private lemma charge (D z N i : ℕ) (hD : 64 ≤ D) (hN : D*N = z^3) (hi : i ≤ 1)
    (S : Finset ℕ) (hs : ∀ k ∈ S, k < N ∧ z < (D*(k+1)-1).minFac ∧
        z < (D*(k+1)+1).minFac) :
    #((S.filter (fun k => ¬ (D*(k+1)+2*i-1).Prime))) ≤ (∑ p ∈ Ioc z (Nat.sqrt (z^3+1)) with p.Prime,
        #((Icc p ((z^3+1)/p)).filter (fun q => q.Prime ∧
          D ∣ p*q+1-2*i ∧ z < (p*q+2-4*i).minFac))) := by
  let F := (Ioc z (Nat.sqrt (z^3+1))).filter Nat.Prime
  let G := fun p : ℕ => (Icc p ((z^3+1)/p)).filter (fun q => q.Prime ∧
    D ∣ p*q+1-2*i ∧ z < (p*q+2-4*i).minFac)
  let f := fun p q : ℕ => (p*q+1-2*i)/D-1
  have hsub : S.filter (fun k => ¬ (D*(k+1)+2*i-1).Prime) ⊆
      F.biUnion (fun p => (G p).image (f p)) := by
    intro k hk
    obtain ⟨hk,hbad⟩ := mem_filter.mp hk
    obtain ⟨hkN,hl,hu⟩ := hs k hk
    let m := D*(k+1)
    have hm : 64 ≤ m := hD.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hmm : m ≤ z^3 := (Nat.mul_le_mul_left D hkN).trans_eq hN
    have hlow : z < (m+2*i-1).minFac := by
      interval_cases i
      · exact hl
      · rw [show m+2*1-1 = m+1 by omega]
        exact hu
    obtain ⟨p,hp,hpp,q,hq,hqp,hprod⟩ := semiprime z (m+2*i-1)
      (by omega) (by omega) hlow hbad
    have he : p*q+1-2*i=m := by omega
    have hd : D ∣ p*q+1-2*i := he.symm ▸ (dvd_mul_right D (k+1))
    have hoth : z < (p*q+2-4*i).minFac := by
      interval_cases i
      · rw [show p*q+2-4*0=m+1 by omega]; exact hu
      · rw [show p*q+2-4*1=m-1 by omega]; exact hl
    refine mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hp,hpp⟩,mem_image.mpr
      ⟨q,mem_filter.mpr ⟨hq,hqp,hd,hoth⟩,?_⟩⟩
    unfold f
    rw [he,Nat.mul_div_cancel_left _ (by omega : 0 < D),Nat.add_sub_cancel]
  exact (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun p _ => card_image_le))

/-- Left-to-right binary modular powering expressed by a list fold, so
all numerical checks can be reduced by the Lean kernel. -/
private lemma binary_pow (n g k e : ℕ) (he : e < 2^k) :
    ((List.range k).foldr (fun i r : ℕ => r^2 * g^((e / 2^i) % 2) % n) (1%n)) = g^e % n := by
  induction k generalizing e with
  | zero =>
    have h : e = 0 := by simpa using he
    simp [h]
  | succ k ih =>
    have hhalf : e/2 < 2^k := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rw [← pow_succ]; exact he)
    rw [List.range_succ_eq_map, List.foldr_cons,List.foldr_map]
    simp only [pow_succ' 2,← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    rw [ih _ hhalf,Nat.mul_mod,← Nat.pow_mod,← Nat.mul_mod,← pow_mul,← pow_add,
      mul_comm (e/2) 2,Nat.div_add_mod]

private lemma binary_test (n g k e : ℕ) (hn : 1 < n) (he : e < 2^k) :
    ((g : ZMod n)^e = 1) ↔ ((List.range k).foldr (fun i r : ℕ => r^2 * g^((e / 2^i) % 2) % n) (1%n)) = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [binary_pow n g k e he, ← Nat.cast_pow, ← Nat.cast_one (R := ZMod n),
    ZMod.natCast_eq_natCast_iff]
  change g^e % n = 1%n ↔ g^e % n = 1
  rw [Nat.mod_eq_of_lt hn]


/-- A support list for a number M allows all order tests to be performed
at exponents dividing its much smaller squarefree radical. -/
private lemma list_support (M r : ℕ) (L : List ℕ) (hd : M ∣ L.prod^r)
    (hp : ∀ p ∈ L, Nat.Prime p) (q : ℕ) (hq : q.Prime) (hdiv : q ∣ M) : q ∈ L := by
  have hprod := hq.dvd_of_dvd_pow (hdiv.trans hd)
  clear hd
  induction L with
  | nil => exact (hq.not_dvd_one hprod).elim
  | cons p L ih =>
    rw [List.prod_cons] at hprod
    rcases hq.dvd_mul.mp hprod with h | h
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hp p (by simp))).mp h))
    · exact List.mem_cons_of_mem _ (ih (fun j hj => hp j (List.mem_cons_of_mem _ hj)) h)

private lemma split_exponent {M m : ℕ} {L : List ℕ} (he : M=m*L.prod)
    {p : ℕ} (hp : p ∈ L) : M/p = m*(L.prod/p) := by
  rw [he,Nat.mul_div_assoc m (List.dvd_prod hp)]

/-- Lucas test at one large exponent and a set of shorter exponents.
The support-list approach is related to the Lucas tables of
@mushfique-dgist in oeis-a002110.R1.H1.R1. -/
private lemma certify (n g k r m b j : ℕ) (L : List ℕ) (hn : 1 < n)
    (hsize : m < 2^k ∧ L.prod < 2^j)
    (hd : n-1 ∣ L.prod^r ∧ n-1=m*L.prod) (hp : ∀ p ∈ L, Nat.Prime p)
    (init : ((List.range k).foldr (fun i r : ℕ => r^2 * g^((m / 2^i) % 2) % n) (1%n)) = b)
    (test : let f := fun e : ℕ => ((List.range j).foldr (fun i r : ℕ => r^2 * b^((e / 2^i) % 2) % n) (1%n))
            f L.prod = 1 ∧ ∀ p ∈ L, f (L.prod/p) ≠ 1) : Nat.Prime n := by
  have hcast : (g:ZMod n)^m = b := by
    rw [← init,binary_pow n g k m hsize.1,← Nat.cast_pow]
    exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod _ _).symm
  apply lucas_primality n (g : ZMod n)
  · rw [hd.2,pow_mul,hcast]
    exact (binary_test n b j _ hn hsize.2).mpr test.1
  intro q hq hdiv
  have hqL := list_support _ _ _ hd.1 hp q hq hdiv
  rw [split_exponent hd.2 hqL,pow_mul,hcast]
  exact mt (binary_test n b j _ hn ((Nat.div_le_self _ _).trans_lt hsize.2)).mp (test.2 q hqL)

/-- A second order certificate for n using the factors of n+1. For any
prime q dividing n, reduce a root of X^2-gX+1 to the quadratic algebra
over ZMod q. Its order is exactly n+1 and that algebra has q^2 elements.
A composite n would allow q^2 ≤ n. This works even if the polynomial
splits at a divisor of n. -/
private lemma plus_certificate (n g k r m u v j : ℕ) (L : List ℕ) (hn : 1 < n)
    (hsize : m < 2^k ∧ L.prod < 2^j)
    (hd : n+1 ∣ L.prod^r ∧ n+1=m*L.prod) (hp : ∀ p ∈ L, Nat.Prime p) :
  let step := fun (base : ℕ × ℕ) (e i : ℕ) (w : ℕ × ℕ) =>
    let A := w.1^2 + (n-1)*w.2^2
    let B := 2*w.1*w.2 + g*w.2^2
    if (e / 2^i) % 2 = 0 then (A%n,B%n)
    else ((A*base.1+(n-1)*B*base.2)%n,(A*base.2+B*base.1+g*B*base.2)%n)
  let run := fun (h : ℕ) (base : ℕ × ℕ) (e : ℕ) => (List.range h).foldr (step base e) (1,0)
  run k (0,1) m = (u,v) →
  run j (u,v) L.prod = (1,0) ∧
    (∀ p ∈ L, Nat.gcd ((run j (u,v) (L.prod/p)).1+(n-1)) n = 1) → n.Prime := by
  intro step run init test
  by_contra hcomp
  let q := n.minFac
  have hq : q.Prime := Nat.minFac_prime hn.ne'
  have hqn : q ∣ n := Nat.minFac_dvd _
  have hq2 : q^2 ≤ n := Nat.minFac_sq_le_self (by omega) hcomp
  have : NeZero q := ⟨hq.ne_zero⟩
  let R := QuadraticAlgebra (ZMod q) ((n-1:ℕ) : ZMod q) (g:ZMod q)
  let x : R := ⟨0,1⟩
  let read := fun a : ℕ × ℕ => (⟨(a.1 : ZMod q),(a.2 : ZMod q)⟩ : R)
  have hmod (a : ℕ) : ((a%n : ℕ) : ZMod q) = (a : ZMod q) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_mod_of_dvd _ hqn)
  have hm (base : ℕ × ℕ) (e i : ℕ) (w : ℕ × ℕ) :
      read (step base e i w) = (read w)^2 * (read base)^((e / 2^i)%2) := by
    dsimp only [step]
    split
    · rename_i h
      rw [h,pow_zero,mul_one,pow_two (read w)]
      apply QuadraticAlgebra.ext <;>
        simp only [read,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hmod,
          Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] <;> ring
    · rename_i h
      rw [show (e / 2^i)%2=1 by omega,pow_one,pow_two (read w)]
      apply QuadraticAlgebra.ext <;>
        simp only [read,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hmod,
          Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] <;> ring
  have hread : read (1,0) = 1 := by
    apply QuadraticAlgebra.ext
    · exact Nat.cast_one
    · exact Nat.cast_zero
  have binary (base : ℕ × ℕ) (j e : ℕ) (he : e < 2^j) :
      read ((List.range j).foldr (step base e) (1,0)) = (read base)^e := by
    induction j generalizing e with
    | zero =>
      have h : e = 0 := by simpa using he
      simpa [h] using hread
    | succ j ih =>
      have hhalf : e/2 < 2^j := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
        (by rw [← pow_succ]; exact he)
      have hs : (fun i => step base e (i+1)) = step base (e/2) := by
        funext i w
        dsimp only [step]
        rw [pow_succ' 2,← Nat.div_div_eq_div_mul]
      rw [List.range_succ_eq_map,List.foldr_cons,List.foldr_map]
      change read (step base e 0 ((List.range j).foldr (fun i => step base e (i+1)) _)) = _
      rw [hs,hm,ih _ hhalf,pow_zero,Nat.div_one,← pow_mul,← pow_add,
        mul_comm (e/2) 2,Nat.div_add_mod]
  have hpow : x^m = read (u,v) := by
    have hr : read (0,1) = x := by
      apply QuadraticAlgebra.ext
      · exact Nat.cast_zero
      · exact Nat.cast_one
    rw [← hr,← binary (0,1) k m hsize.1]
    exact congrArg read init
  have heq : x^(n+1)=1 := by
    rw [hd.2,pow_mul,hpow,← binary (u,v) j _ hsize.2]
    exact (congrArg read test.1).trans hread
  have hnon (p : ℕ) (hpr : p.Prime) (hpd : p ∣ n+1) : x^((n+1)/p) ≠ 1 := by
    have hmem := list_support _ _ _ hd.1 hp p hpr hpd
    rw [split_exponent hd.2 hmem,pow_mul,hpow]
    intro h
    have ht : read (run j (u,v) (L.prod/p)) = 1 :=
      (binary _ j _ ((Nat.div_le_self _ _).trans_lt hsize.2)).trans h
    have hr : ((run j (u,v) (L.prod/p)).1 : ZMod q) = 1 := congrArg QuadraticAlgebra.re ht
    have hdiv : q ∣ (run j (u,v) (L.prod/p)).1 + (n-1) := by
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,hr,Nat.cast_sub hn.le,Nat.cast_one,
        (ZMod.natCast_eq_zero_iff _ _).mpr hqn]
      ring
    exact hq.not_dvd_one (test.2 p hmem ▸ Nat.dvd_gcd hdiv hqn)
  have hord : orderOf x = n+1 := orderOf_eq_of_pow_and_pow_div_prime (by omega) heq hnon
  let eqv : R ≃ ZMod q × ZMod q := QuadraticAlgebra.equivProd _ _
  let _ : Fintype R := Fintype.ofEquiv _ eqv.symm
  have hcard : Fintype.card R = q^2 := by
    rw [Fintype.card_congr eqv,Fintype.card_prod,ZMod.card,pow_two]
  have hsmall : orderOf x ≤ Fintype.card R := orderOf_le_card_univ
  omega

/-- The list of distinct prime factors of the center. -/
private lemma factor_primes : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,1373] : List ℕ), Nat.Prime p := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private lemma below : Nat.Prime 135695076828949324070470869043253317809438763386171485558744892405155021484562678599700076416062533585831333329273083165205561837818480320997069565021384487825854534798088774437402296021561393239788993648121819034929266496979962084073177433352369921514166812854986031167768799124032539532648124042787948985304364301113200743388516212528939908147168087908041584263051771494652884972381522202605358072922035909165786518889635791152329561048420614617540561860606954400852532448261361587328923792243167195994032830498634092368372447316877734581056772045742516153930047494551521231100861894044057821612260793211105060945258271565155951863404754581600211104926553214937477091264335428906707573510485687881665498429043112764191396590509786194683965613310630589995495503262676346308098359082247346378568367248253042902020208674946050352300276427040954911135345178734094662576471192584524533931378793443684526416782230032119649880371166804400122484827407990936986579616703413897772319963166071128728801868354462444889120440319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 := by
  apply plus_certificate 135695076828949324070470869043253317809438763386171485558744892405155021484562678599700076416062533585831333329273083165205561837818480320997069565021384487825854534798088774437402296021561393239788993648121819034929266496979962084073177433352369921514166812854986031167768799124032539532648124042787948985304364301113200743388516212528939908147168087908041584263051771494652884972381522202605358072922035909165786518889635791152329561048420614617540561860606954400852532448261361587328923792243167195994032830498634092368372447316877734581056772045742516153930047494551521231100861894044057821612260793211105060945258271565155951863404754581600211104926553214937477091264335428906707573510485687881665498429043112764191396590509786194683965613310630589995495503262676346308098359082247346378568367248253042902020208674946050352300276427040954911135345178734094662576471192584524533931378793443684526416782230032119649880371166804400122484827407990936986579616703413897772319963166071128728801868354462444889120440319999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999
    617 3090 494 791620614265090981644726616737824521567919772117494945393399720414606422352871110390287941830823117373503965110691390725891793052186073668522351196020722370365748573016715027058622028043601045133280836153805879715074614721956861336189147118889912552573785132264207811631089023737195398783798474367071047390255676577604530151124784617663718367946337517789417092518428894839871813691503098152095368393782655090032698102253655373010990540456344137749431800449878346352993781695032373368601424353697677518925301630745708170853504681321721652382681573210905233748571436314421265203129792748711679705858937385408592938340240256383191363344936046908729192928224630895932532486138016209421992528550683730775125001156116043099673234941613378470044170914057398365695720086245291773416089378837474422626417190482477056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    110497372662960699794850113528999035229844314502916958557148388223632604699726884080680551667993896129630144067609657369112710459880505356833327548346377286680585653009913742235042963343319251036314003737344719106864469326050646206941917870761444545843824241635912994924117351820538875156587195318155968062857499723512093256008578879111391144470068331320942775756998051127939235636953100017174640441178943759111739771279677762964038243801417419247575240119799466693007761387831654009406457546347260810657053819323944693975779937553030753139666522932120893041382830651482767391432088300045104947789477355817656888631583321740446864676368158009715585521434638815485672304487827842191517267656310219652770266401350262866556840703682914107533421473893197922575170735332574435204855742521921954099644398323760223067124915620038615359007204628502063025361624240187392299449558536890068276853913165521492302949464338012515302415990779064986824845913480282065828688054720139126277898077769946458107212547851992910468144416013168243503186502391310262065854107003696678829045223902592613807853880137565434354398637133950336511246514787552594440535240
    84144815744792701319036530640613378675142014368867458140183560691187161016114205029667155680367594066487353986174042684155005892593944741726217524982648569258382261985320353810996973215037921107841351632684723481326141469902315184602435520361943003890672252547095725105068381156195246304630185780242786533456832526805949464086067349156268038027889610484361000907450785699259140232985372045760058618768042196798959426306547872469062186916390086300552558592899245753089343428999169076065124999756164729434352436016802838419114565724544567768559487543084885002161318429332498432951301873669902663422176184098978902197402824339262253187523870980988820340983352649898668843641555599837155795490359095482470350375213750691514803206932250009694566345958006568695393156992729984813389402863464983990910981769702790412232392701426865295608173207326156074674017685838931707678178244475673368770899365620604239975127708486477282514923855772621726864660727898997725954099556009080606152398325817475758306151620275674590339352184421591414976295672691101977592830319156790178831950505564576355758822606279795058533457115591734467454718007549071670513420
    696 _
    (by decide +kernel) _ _ factor_primes
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private lemma above : Nat.Prime 135695076828949324070470869043253317809438763386171485558744892405155021484562678599700076416062533585831333329273083165205561837818480320997069565021384487825854534798088774437402296021561393239788993648121819034929266496979962084073177433352369921514166812854986031167768799124032539532648124042787948985304364301113200743388516212528939908147168087908041584263051771494652884972381522202605358072922035909165786518889635791152329561048420614617540561860606954400852532448261361587328923792243167195994032830498634092368372447316877734581056772045742516153930047494551521231100861894044057821612260793211105060945258271565155951863404754581600211104926553214937477091264335428906707573510485687881665498429043112764191396590509786194683965613310630589995495503262676346308098359082247346378568367248253042902020208674946050352300276427040954911135345178734094662576471192584524533931378793443684526416782230032119649880371166804400122484827407990936986579616703413897772319963166071128728801868354462444889120440320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001 := by
  apply certify 135695076828949324070470869043253317809438763386171485558744892405155021484562678599700076416062533585831333329273083165205561837818480320997069565021384487825854534798088774437402296021561393239788993648121819034929266496979962084073177433352369921514166812854986031167768799124032539532648124042787948985304364301113200743388516212528939908147168087908041584263051771494652884972381522202605358072922035909165786518889635791152329561048420614617540561860606954400852532448261361587328923792243167195994032830498634092368372447316877734581056772045742516153930047494551521231100861894044057821612260793211105060945258271565155951863404754581600211104926553214937477091264335428906707573510485687881665498429043112764191396590509786194683965613310630589995495503262676346308098359082247346378568367248253042902020208674946050352300276427040954911135345178734094662576471192584524533931378793443684526416782230032119649880371166804400122484827407990936986579616703413897772319963166071128728801868354462444889120440320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
    599 3090 494 791620614265090981644726616737824521567919772117494945393399720414606422352871110390287941830823117373503965110691390725891793052186073668522351196020722370365748573016715027058622028043601045133280836153805879715074614721956861336189147118889912552573785132264207811631089023737195398783798474367071047390255676577604530151124784617663718367946337517789417092518428894839871813691503098152095368393782655090032698102253655373010990540456344137749431800449878346352993781695032373368601424353697677518925301630745708170853504681321721652382681573210905233748571436314421265203129792748711679705858937385408592938340240256383191363344936046908729192928224630895932532486138016209421992528550683730775125001156116043099673234941613378470044170914057398365695720086245291773416089378837474422626417190482477056000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
    47266266706552062313141788160406067337382968225894106877109020641058222801208560736859022375074393499644511210621024681950579587323822970697029745888497786172089319736764577298883814231278590026668540687764897286170789437673921469458162636312859772568810814562277421609237303873528384629056808721295424679270924478298622351465438341210332875685177308515304594745623384143094464982534892217693405202102378746458702397872910497479170243881596704223979853362478177990857354134504166135935253677821432094068784842387394710680207043963026908930301852151546057307886332110135018113388775089483240543734294619082990926793782187970125644206595878636406695605971997049808558276600203666152860882087501201783066853047393122446680304418470353964923147414177879027079398829372386196680354021055530814444119877746967062292214836325713958610305699879753775638950755336083223263350683359826512344544421726337516036000748535418613962503752936543222649773599864187930189492229360400270075211208771656435004376900519739386256527197142588674652427230264604097481875611668734924750316679621940097621819335743603760155532589150582957448003212845616516039625796
    696 _
    (by decide +kernel) _ _ factor_primes
  all_goals decide +kernel

/-- One witness for every divisor of 500 factorial. The multiplier is 111213. -/
private lemma base (d : ℕ) (hd : d ∣ (500:ℕ).factorial) :
    ∃ m : ℕ, 0 < m ∧ d ∣ m ∧ (m-1).Prime ∧ (m+1).Prime := by
  exact ⟨135695076828949324070470869043253317809438763386171485558744892405155021484562678599700076416062533585831333329273083165205561837818480320997069565021384487825854534798088774437402296021561393239788993648121819034929266496979962084073177433352369921514166812854986031167768799124032539532648124042787948985304364301113200743388516212528939908147168087908041584263051771494652884972381522202605358072922035909165786518889635791152329561048420614617540561860606954400852532448261361587328923792243167195994032830498634092368372447316877734581056772045742516153930047494551521231100861894044057821612260793211105060945258271565155951863404754581600211104926553214937477091264335428906707573510485687881665498429043112764191396590509786194683965613310630589995495503262676346308098359082247346378568367248253042902020208674946050352300276427040954911135345178734094662576471192584524533931378793443684526416782230032119649880371166804400122484827407990936986579616703413897772319963166071128728801868354462444889120440320000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000,by decide,hd.trans (by decide +kernel),below,above⟩
/-- The list of distinct prime factors of the center. -/
private lemma aux_primes : ∀ p ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499] : List ℕ), Nat.Prime p := by
  decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private lemma aux_below : Nat.Prime 101032696639368391802947133944000087194331035677436766288859830936329380356303625190967908627756166384886399960893380135004282067587523826999011289267645280407008301541285143377044351604779959491011512397150045559968320471802016972308564865167948857106919798505042063048019664214701330856630353091515101573337727635080607520314648428356864641648912092866243977347748478579434289746314981286529215534808502349908792199 := by
  apply plus_certificate 101032696639368391802947133944000087194331035677436766288859830936329380356303625190967908627756166384886399960893380135004282067587523826999011289267645280407008301541285143377044351604779959491011512397150045559968320471802016972308564865167948857106919798505042063048019664214701330856630353091515101573337727635080607520314648428356864641648912092866243977347748478579434289746314981286529215534808502349908792199
    605 698 3 809255175835401077273808204139546774513648536857280598717007369279472828509069746271906265117409546321202321759915859793210659027271308868163013171404009956141124942708228910857745627891060603150610457330248980
    82491329041353141439133964893706659769097929187497902965599611346887857680782040316609490259346109240289914711352431518205224123871913236953257316498763958858638098160325429185253286420549113424129051047642141239219333786231530109699954259298174325286175564168643382419820498536591815894549811259436919389078565555773798313924379779253069939298942623448996160041479790394433192151588223174565836801497476712990826389
    99216846360670071536866537845929086843648562805481592334481052542532044758031003980436866262572443435276363815346205403115503327452138503969327074089570850238709345378138410395116478338375333417189397478317315291792039333164684644481983520500449956389910750328243771614356128107436048441914264908535201059752041911630946525335517798921485819078130566370090076706548046106922032607802330615653727412896598137401059819
    685 _
    (by decide +kernel) _ _ aux_primes
  all_goals decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16384 in
private lemma aux_above : Nat.Prime 101032696639368391802947133944000087194331035677436766288859830936329380356303625190967908627756166384886399960893380135004282067587523826999011289267645280407008301541285143377044351604779959491011512397150045559968320471802016972308564865167948857106919798505042063048019664214701330856630353091515101573337727635080607520314648428356864641648912092866243977347748478579434289746314981286529215534808502349908792201 := by
  apply certify 101032696639368391802947133944000087194331035677436766288859830936329380356303625190967908627756166384886399960893380135004282067587523826999011289267645280407008301541285143377044351604779959491011512397150045559968320471802016972308564865167948857106919798505042063048019664214701330856630353091515101573337727635080607520314648428356864641648912092866243977347748478579434289746314981286529215534808502349908792201
    557 698 3 809255175835401077273808204139546774513648536857280598717007369279472828509069746271906265117409546321202321759915859793210659027271308868163013171404009956141124942708228910857745627891060603150610457330248980
    68603724216569729995612765041027837998922022994537232831609656104673249614439348682741019983288426195781215877247095506201593595554070303084065147899950744492589216708451839442059970528272679854014326108334954904738167675868368725159260079316711628445477281230829936104808785134459184603943965900084164906169735299911925981728990280236700234185391271214087423008413154901158325832944347725172833032012477832723797601
    685 _
    (by decide +kernel) _ _ aux_primes
  all_goals decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- A second center handles all prime squares, including those above 250^2.
It is 6482 times the square of the product of the primes through 500. -/
private lemma all_squares (p : ℕ) (hp : p.Prime) (hle : p ≤ 500) :
    ∃ m : ℕ, 0 < m ∧ p*p ∣ m ∧ (m-1).Prime ∧ (m+1).Prime := by
  have ht : ∀ j : Fin 501, (j:ℕ).Prime → j.val*j.val ∣ 101032696639368391802947133944000087194331035677436766288859830936329380356303625190967908627756166384886399960893380135004282067587523826999011289267645280407008301541285143377044351604779959491011512397150045559968320471802016972308564865167948857106919798505042063048019664214701330856630353091515101573337727635080607520314648428356864641648912092866243977347748478579434289746314981286529215534808502349908792200 := by
    decide +kernel
  exact ⟨101032696639368391802947133944000087194331035677436766288859830936329380356303625190967908627756166384886399960893380135004282067587523826999011289267645280407008301541285143377044351604779959491011512397150045559968320471802016972308564865167948857106919798505042063048019664214701330856630353091515101573337727635080607520314648428356864641648912092866243977347748478579434289746314981286529215534808502349908792200,by decide,ht ⟨p,by omega⟩ hp,aux_below,aux_above⟩

/-- For a proper divisor p of d, the two distinct factors both occur in 500!. -/
private lemma small_lift (d p : ℕ) (hp : p.Prime) (hpd : p ∣ d)
    (hd : 0 < d) (hle : d ≤ 500) :
    ∃ m : ℕ, 0 < m ∧ d*p ∣ m ∧ (m-1).Prime ∧ (m+1).Prime := by
  have hle' := Nat.le_of_dvd hd hpd
  rcases hle'.eq_or_lt with he | hlt
  · subst d
    exact all_squares p hp hle
  · apply base
    rw [← Finset.prod_Ico_id_eq_factorial]
    have hs : ({d,p} : Finset ℕ) ⊆ Ico 1 (500+1) := by
      intro i hi
      simp only [mem_insert,mem_singleton] at hi
      apply mem_Ico.mpr
      have := hp.pos
      omega
    have h := Finset.prod_dvd_prod_of_subset _ _ (fun i : ℕ => i) hs
    rw [Finset.prod_insert (by simpa using hlt.ne.symm),Finset.prod_singleton] at h
    exact h
/-- At arbitrarily large cutoffs it suffices to control only the signed
tail of the inclusion-exclusion discrepancy. -/
def H1 : Prop :=
  ∀ c : ℕ, 500 < c → (c-1).Prime → (c+1).Prime → ¬ c^2 ∣ (500:ℕ).factorial →
    ∀ T : ℕ, ∃ t > T,
      let D := 4*c^2
      let z := D*t
      let N := z^2*t
      let P := (range (z+1)).filter (fun p => p.Prime ∧ ¬ p ∣ D);
      -((N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ)))) < 16*(∑ S ∈ P.powerset with t < (∏ p ∈ S, p), (-1:ℝ)^S.card *
        (((#((range N).filter (fun k => ∀ p ∈ S, D*(k+1) % p ∈ ({1,p-1} : Finset ℕ)))) : ℝ)
          - N*(∏ p ∈ S, (2:ℝ)/p)))

/-- For each sign, bound prime products with the prescribed congruence
and a rough shift. Only an upper bound is required. -/
def H2 : Prop :=
  ∀ c : ℕ, 500 < c → (c-1).Prime → (c+1).Prime → ¬ c^2 ∣ (500:ℕ).factorial →
    ∃ T : ℕ, ∀ t > T, ∀ i : ℕ, i ≤ 1 →
      let D := 4*c^2
      let z := D*t
      let N := z^2*t
      let P := (range (z+1)).filter (fun p => p.Prime ∧ ¬ p ∣ D)
      16*((∑ p ∈ Ioc z (Nat.sqrt (z^3+1)) with p.Prime,
        #((Icc p ((z^3+1)/p)).filter (fun q => q.Prime ∧
          D ∣ p*q+1-2*i ∧ z < (p*q+2-4*i).minFac))) : ℝ) ≤
        7*((N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ))))

section
set_option maxHeartbeats 800000 in
private lemma lift_square (h₁ : H1) (h₂ : H2) (c : ℕ) (hc : 500 < c)
    (hl : (c-1).Prime) (hr : (c+1).Prime) (hlarge : ¬ c^2 ∣ (500:ℕ).factorial) :
    ∃ m : ℕ, 0 < m ∧ c^2 ∣ m ∧ (m-1).Prime ∧ (m+1).Prime := by
  obtain ⟨T,hT⟩ := h₂ c hc hl hr hlarge
  obtain ⟨t,ht,htail⟩ := h₁ c hc hl hr hlarge T
  let D := 4*c^2
  let z := D*t
  let N := z^2*t
  let P := (range (z+1)).filter (fun p => p.Prime ∧ ¬p ∣ D)
  let V : ℝ := (N:ℝ)*(∏ p ∈ P, (1-2/(p:ℝ)))
  let S := (range N).filter (fun k => ∀ p ∈ P, D*(k+1)%p ∉ ({1,p-1} : Finset ℕ))
  have hD : 64 ≤ D := by unfold D; nlinarith
  have hN : D*N=z^3 := by unfold N z; ring
  have hP (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p ∧ ¬p ∣ D ∧ p ≤ z := by
    obtain ⟨hb,hp,hnd⟩ := mem_filter.mp h
    have hne : p ≠ 2 := by
      rintro rfl
      exact hnd ((show 2 ∣ 4 by decide).mul_right _)
    exact ⟨hp,lt_of_le_of_ne hp.two_le (Ne.symm hne),hnd,Nat.le_of_lt_succ (mem_range.mp hb)⟩
  have hvol := volume D t (by omega) (by omega) P (fun p h =>
    ⟨(hP p h).1,(hP p h).2.1,(hP p h).2.2.2⟩)
  have hsurv : 14*V < 16*(S.card:ℝ) := survivors D N t P
    (fun p h => ⟨(hP p h).1,(hP p h).2.1,(hP p h).2.2.1⟩) hvol htail
  have hs (k : ℕ) (hk : k ∈ S) :
      k < N ∧ z < (D*(k+1)-1).minFac ∧ z < (D*(k+1)+1).minFac := by
    obtain ⟨hk,hh⟩ := mem_filter.mp hk
    exact ⟨mem_range.mp hk,rough D z k hD hh⟩
  let bad := fun i : ℕ => S.filter (fun k => ¬ (D*(k+1)+2*i-1).Prime)
  have hb (i : ℕ) (hi : i ≤ 1) : 16*((bad i).card:ℝ) ≤ 7*V := by
    have he := charge D z N i hD hN hi S hs
    have hcap := hT t ht i hi
    refine le_trans ?_ hcap
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast he) (by norm_num)
  have hcard : (bad 0 ∪ bad 1).card < S.card := by
    apply lt_of_le_of_lt (card_union_le _ _)
    have hlt : ((bad 0).card:ℝ) + ((bad 1).card:ℝ) < S.card := by
      linarith [hb 0 (by decide),hb 1 (by decide)]
    exact_mod_cast hlt
  obtain ⟨k,hk,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  refine ⟨D*(k+1),Nat.mul_pos (by omega) (Nat.succ_pos _),
    (dvd_mul_left (c^2) 4).mul_right _,?_,?_⟩
  · by_contra h
    exact hgood (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hk,by simpa using h⟩)))
  · by_contra h
    exact hgood (mem_union.mpr (Or.inr (mem_filter.mpr
      ⟨hk,by rw [show D*(k+1)+2*1-1 = D*(k+1)+1 by omega]; exact h⟩)))
end

theorem main : H1 → H2 → OMA.R_oeis_a090531_R1.H2 := by
  intro h₁ h₂ d p hpr hp _ hw
  by_cases hbase : d*p ∣ (500:ℕ).factorial
  · exact base _ hbase
  obtain ⟨c,hc,hd,hl,hr⟩ := hw
  have hdpos := Nat.pos_of_dvd_of_pos hd hc
  by_cases hsmall : d ≤ 500
  · exact small_lift d p hpr hp hdpos hsmall
  have h4 : 500 < c := (lt_of_not_ge hsmall).trans_le (Nat.le_of_dvd hc hd)
  have hdp : d*p ∣ c^2 := by rw [pow_two]; exact Nat.mul_dvd_mul hd (hp.trans hd)
  obtain ⟨m,hm,hc2,hl',hr'⟩ := lift_square h₁ h₂ c h4 hl hr (fun h => hbase (hdp.trans h))
  exact ⟨m,hm,hdp.trans hc2,hl',hr'⟩

end OMA.R_oeis_a090531_R1_H2_R1
