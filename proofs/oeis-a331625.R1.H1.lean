import OMAReductions.R_oeis_a331625_R1

-- Step oeis-a331625.R1.H1 (proverK1q).
-- Everything below up to the final theorem is the merged parent proof proofs/oeis-a331625.lean
-- copied verbatim (credit to its authors), with its final theorem renamed from OMA.solution to
-- OMA.rootSolution_oeis_a331625. Reduction R1: reductions/oeis-a331625.R1.lean on main.

/-! Merge two equal divisor-count factors by concentrating them on one prime
base. The strict inequality uses only the two affected bases. -/

namespace KoaOkano.ExceptionalPair

open OMA.S_oeis_a331625

private def factors (n : ℕ) : List ℕ := n.primeFactorsList.reverse

private noncomputable def base (i : ℕ) := Nat.nth Nat.Prime i

private def Spaced (n : ℕ) : Prop :=
  ∃ i j : Fin (factors n).length, i ≠ j ∧
    (factors n).get i = (factors n).get j ∧
    base i ^ (factors n).get i < base j

private theorem base_prime (a : ℕ) : (base a).Prime := Nat.prime_nth_prime a

private theorem disjoint {k : ℕ} {a b : Fin k} (h : a ≠ b) : (base a).Coprime (base b) := by
  apply (base_prime _).coprime_iff_not_dvd.mpr
  intro dvd
  have eq := (Nat.prime_dvd_prime_iff_eq (base_prime _) (base_prime _)).mp dvd
  exact h (Fin.ext ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective eq))

private theorem factor_count {k : ℕ} (f : Fin k → ℕ) (s : Finset (Fin k)) :
    (∏ i ∈ s, base i ^ f i).divisors.card = ∏ i ∈ s, (f i + 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have cop : (base i ^ f i).Coprime (∏ j ∈ s, base j ^ f j) := by
      apply Nat.Coprime.prod_right
      intro j hj
      exact ((disjoint (fun e : i=j => hi (e ▸ hj))).pow_left _).pow_right _
    rw [Finset.prod_insert hi, Finset.prod_insert hi, cop.card_divisors_mul, ih,
      Nat.divisors_prime_pow (base_prime i)]
    simp

private theorem split_pair {k : ℕ} {i j : Fin k} (ne : i ≠ j) (f : Fin k → ℕ) :
    (∏ a, f a) = f i * (f j * ∏ a ∈ (Finset.univ.erase i).erase j, f a) := by
  classical
  rw [Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨ne.symm,Finset.mem_univ _⟩),
      Finset.mul_prod_erase _ _ (Finset.mem_univ _)]

theorem merge_equal {n : ℕ} (hn : 0 < n) (sp : Spaced n) : Exceptional n := by
  classical
  obtain ⟨i,j,ne,eq,wide⟩ := sp
  let w := (factors n).get
  let q := w i
  let R := (Finset.univ.erase i).erase j
  let f (k : Fin (factors n).length) := w k - 1
  have wi (k : Fin (factors n).length) : (w k).Prime := by
    apply Nat.prime_of_mem_primeFactorsList
    exact List.mem_reverse.mp (List.get_mem (factors n) k)
  have wj : w j=q := eq.symm
  have hq : 2 ≤ q := (wi i).two_le
  have wprod : (∏ k, w k) = n := by
    change (∏ k : Fin (factors n).length, (factors n)[k.val]) = n
    rw [Fin.prod_univ_getElem, factors, List.prod_reverse, Nat.prod_primeFactorsList hn.ne']
  have counts : (∏ k ∈ R, base k ^ f k).divisors.card = ∏ k ∈ R, w k := by
    rw [factor_count]
    apply Finset.prod_congr rfl
    intro k _
    have := (wi k).pos
    dsimp [f]; omega
  let Z := ∏ k ∈ R, base k ^ f k
  have zp : 0 < Z := Finset.prod_pos (fun k _ => pow_pos (base_prime _).pos _)
  have cp : (base i ^ (q*q-1)).Coprime Z := by
    apply Nat.Coprime.prod_right
    intro k hk
    have ni : k≠i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    exact ((disjoint ni.symm).pow_left _).pow_right _
  refine ⟨base i ^ (q*q-1) * Z, Nat.mul_pos (pow_pos (base_prime _).pos _) zp, ?_, ?_⟩
  · rw [cp.card_divisors_mul]
    have cc : (base i ^ (q*q-1)).divisors.card = q*q := by
      rw [Nat.divisors_prime_pow (base_prime i)]
      simp only [Finset.card_map,Finset.card_range]
      have : 1 ≤ q*q := Nat.mul_pos (wi i).pos (wi i).pos
      omega
    rw [cc,show Z.divisors.card = ∏ k ∈ R, w k from counts]
    apply Eq.trans _ wprod
    rw [split_pair ne w,wj]
    change q*q*_ = q*(q*_)
    ring
  · change base i ^ (q*q-1) * Z < ∏ k : Fin (factors n).length, base k ^ f k
    rw [split_pair ne (fun k : Fin (factors n).length => base k ^ f k)]
    change base i ^ (q*q-1) * Z < base i ^ (q-1) * (base j ^ (w j-1) * Z)
    rw [wj,← Nat.mul_assoc]
    apply Nat.mul_lt_mul_of_pos_right _ zp
    have ex : q*q-1 = (q-1) + q*(q-1) := by
      obtain ⟨b,e⟩ : ∃ b, q=b+1 := ⟨q-1,by omega⟩
      rw [e]; simp [Nat.add_mul,Nat.mul_add]; omega
    rw [ex,pow_add,pow_mul]
    apply Nat.mul_lt_mul_of_pos_left _ (pow_pos (base_prime _).pos _)
    exact Nat.pow_lt_pow_left wide (by omega)

end KoaOkano.ExceptionalPair

/-! Locate the repeated prime factor and bound the index of its first base. -/

namespace KoaOkano.ExceptionalBlock

def high (w : List ℕ) (q : ℕ) : ℕ := (w.filter (fun v => q < v)).length

private theorem block_position (w : List ℕ) (q y : ℕ)
    (sort : w.Pairwise (· ≥ ·)) (hy : y < w.count q) :
    ∃ i : Fin w.length, i.val = high w q + y ∧ w.get i=q := by
  induction w generalizing y with
  | nil => simp at hy
  | cons a w ih =>
    obtain ⟨below,tail⟩ := List.pairwise_cons.mp sort
    rcases lt_trichotomy a q with small | eq | large
    · have miss : q ∉ a::w := by
        simp only [List.mem_cons]; rintro (e|mem)
        · omega
        · have := below q mem; omega
      have := List.count_eq_zero.mpr miss
      omega
    · subst a
      have none : w.filter (fun v => decide (q<v)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro z hz
        simpa using below z hz
      have high0 : high w q=0 := by simp [high,none]
      have high1 : high (q::w) q=0 := by simp [high,none]
      cases y with
      | zero => exact ⟨⟨0,by simp⟩,by simp [high1],rfl⟩
      | succ y =>
        have hlt : y < w.count q := by simpa using hy
        obtain ⟨i,ix,atq⟩ := ih y tail hlt
        exact ⟨i.succ,by simp [high0,high1] at *; omega,atq⟩
    · have ne : a≠q := by omega
      have hlt : y < w.count q := by simpa [List.count_cons,ne,Ne.symm ne] using hy
      obtain ⟨i,ix,atq⟩ := ih y tail hlt
      have h1 : high (a::w) q = high w q+1 := by simp [high,large]
      exact ⟨i.succ,by simp [h1,Fin.val_succ,ix]; omega,atq⟩

theorem find_pair {n q M : ℕ} (hn : 0 < n) (pq : Nat.Prime q) (hm : 2 ≤ M)
    (div : q^M ∣ n)
    (gap : Nat.nth Nat.Prime (high n.primeFactorsList.reverse q) ^ q < M) :
    let w := n.primeFactorsList.reverse
    ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j ∧
      Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j := by
  let w := n.primeFactorsList.reverse
  have count : M ≤ w.count q := by
    rw [show w.count q=n.factorization q by simp [w,Nat.primeFactorsList_count_eq]]
    exact (pq.pow_dvd_iff_le_factorization hn.ne').mp div
  have sorted : w.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr (Nat.primeFactorsList_sorted n).pairwise
  obtain ⟨i,ix,atq⟩ := block_position w q 0 sorted (by omega)
  obtain ⟨j,jx,jq⟩ := block_position w q (M-1) sorted (by omega)
  have low := Nat.add_two_le_nth_prime j.val
  have ne : i ≠ j := by rintro rfl; omega
  refine ⟨i,j,ne,atq.trans jq.symm,?_⟩
  rw [atq,ix,Nat.add_zero]
  change Nat.nth Nat.Prime (high w q) ^ q < M at gap
  omega

end KoaOkano.ExceptionalBlock

/-! A finite prime harmonic moment. Unique factorization bounds every fiber
of the ordered product map by r!, so no prime asymptotics are needed here. -/

namespace KoaOkano.ExceptionalMoment

open Finset

def primes (Q : ℕ) : Finset ℕ := (range (Q+1)).filter Nat.Prime

def value {Q r : ℕ} (u : Fin r → ↑(primes Q)) : ℕ := ∏ j, (u j).val

private theorem good {Q : ℕ} (p : ↑(primes Q)) : p.val.Prime ∧ p.val ≤ Q := by
  obtain ⟨h,pr⟩ := Finset.mem_filter.mp p.property
  exact ⟨pr,by simpa using h⟩

private theorem product_perm {Q r : ℕ} (u : Fin r → ↑(primes Q)) (m : ℕ)
    (eq : value u=m) : (List.ofFn (fun i => (u i).val)).Perm m.primeFactorsList := by
  refine Nat.primeFactorsList_unique (by rwa [List.prod_ofFn]) ?_
  intro p mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact (good _).1

private theorem fiber_bound (Q r m : ℕ) :
    ((univ : Finset (Fin r → ↑(primes Q))).filter (fun u => value u=m)).card ≤ r.factorial := by
  classical
  let U := (univ : Finset (Fin r → ↑(primes Q))).filter (fun u => value u=m)
  change U.card ≤ _
  by_cases nonempty : U.Nonempty
  · obtain ⟨u,hu⟩ := nonempty
    have L : m.primeFactorsList.length = r := by
      have e := (product_perm u m (mem_filter.mp hu).2).length_eq
      simpa using e.symm
    calc
      U.card ≤ m.primeFactorsList.permutations.toFinset.card := by
        apply Finset.card_le_card_of_injOn (fun v : Fin r → ↑(primes Q) => List.ofFn (fun i => (v i).val))
        · intro v hv
          exact List.mem_toFinset.mpr (List.mem_permutations.mpr (product_perm v m (mem_filter.mp hv).2))
        · intro v hv w hw same
          have h := List.ofFn_injective same
          exact funext fun i => Subtype.ext (congrFun h i)
      _ ≤ m.primeFactorsList.permutations.length := List.toFinset_card_le _
      _ = r.factorial := by rw [List.length_permutations,L]
  · simp [Finset.not_nonempty_iff_eq_empty.mp nonempty]

theorem moment (Q r : ℕ) :
    (∑ p ∈ primes Q, (p : ℝ)⁻¹)^r ≤ (r.factorial : ℝ) * (1 + r * Real.log Q) := by
  classical
  let P := ↑(primes Q)
  let U := (univ : Finset (Fin r → P))
  let V := Icc 1 (Q^r)
  have vs (u : Fin r → P) : value u ∈ V := by
    apply mem_Icc.mpr
    constructor
    · exact Finset.prod_pos (fun i _ => (good (u i)).1.pos)
    · calc
        value u ≤ ∏ _i : Fin r, Q := Finset.prod_le_prod' (fun i _ => (good (u i)).2)
        _ = Q^r := by simp
  have sumForm : (∑ p ∈ primes Q, (p : ℝ)⁻¹)^r = ∑ u ∈ U, (value u : ℝ)⁻¹ := by
    calc
      _ = ∏ _i : Fin r, ∑ p : P, (p.val : ℝ)⁻¹ := by
        rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
        exact congrArg (fun z : ℝ => z^r) (Finset.sum_coe_sort (primes Q) (fun p : ℕ => (p:ℝ)⁻¹)).symm
      _ = ∑ u : Fin r → P, ∏ i, ((u i).val : ℝ)⁻¹ := Fintype.prod_sum _
      _ = _ := by simp [U,value,Nat.cast_prod]
  have split : (∑ u ∈ U, (value u : ℝ)⁻¹) =
      ∑ m ∈ V, ∑ u ∈ U.filter (fun u => value u=m), (m : ℝ)⁻¹ := by
    calc
      _ = ∑ m ∈ V, ∑ u ∈ U.filter (fun u => value u=m), (value u : ℝ)⁻¹ :=
        (Finset.sum_fiberwise_of_maps_to (fun u _ => vs u) _).symm
      _ = _ := Finset.sum_congr rfl (fun m _ => Finset.sum_congr rfl fun u hu => by rw [(mem_filter.mp hu).2])
  rw [sumForm,split]
  calc
    _ ≤ ∑ m ∈ V, (r.factorial : ℝ) * (m : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro m hm
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber_bound Q r m) (by positivity)
    _ = (r.factorial : ℝ) * harmonic (Q^r) := by
      rw [← Finset.mul_sum]
      simp [V,harmonic_eq_sum_Icc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [Nat.cast_pow,Real.log_pow] using harmonic_le_one_add_log (Q^r)

end KoaOkano.ExceptionalMoment

/-! Counting divisibility in a complete sample of an arithmetic progression. -/

namespace KoaOkano.ExceptionalAverage

open Finset

def hits (Q a d : ℕ) := (range Q).filter (fun t => d ∣ a+Q*t)

theorem hits_bound (Q a d : ℕ) (cop : d.Coprime Q) : (hits Q a d).card ≤ Q/d+1 := by
  classical
  calc
    _ ≤ (range (Q/d+1)).card := by
      apply Finset.card_le_card_of_injOn (fun t => t/d)
      · intro t ht
        have b := mem_range.mp (mem_filter.mp ht).1
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right b.le))
      · intro t ht u hu eq
        have both : a+Q*t ≡ a+Q*u [MOD d] :=
          (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp ht).2).trans
            (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hu).2).symm
        have rem := Nat.ModEq.cancel_left_of_coprime cop (Nat.ModEq.add_left_cancel' a both)
        change t%d=u%d at rem
        change t/d=u/d at eq
        have m := Nat.div_add_mod t d
        rw [eq,rem,Nat.div_add_mod] at m
        exact m.symm
    _ = _ := card_range _

/-- A single-trial prime valuation is controlled by the divisibility events
for powers no bigger than the sample length. -/
theorem truncate {n Q p : ℕ} (pr : p.Prime) (hp : p ≤ Q) (hn : 0 < n)
    (bound : n ≤ 2*Q^2) : n.factorization p ≤ 4 * min (n.factorization p) (Nat.log p Q) := by
  let b := Nat.log p Q
  have bpos : 1 ≤ b := by
    by_contra! h
    have eq : Nat.log p Q=0 := by omega
    have up := Nat.lt_pow_succ_log_self pr.one_lt Q
    rw [eq] at up; simp at up; omega
  have z := Nat.lt_pow_succ_log_self pr.one_lt Q
  change Q < p^(b+1) at z
  have sq : Q^2 < (p^(b+1))^2 := Nat.pow_lt_pow_left z (by decide)
  have bigger : 2*Q^2 < p^(2*b+3) := by
    rw [show 2*b+3=(b+1)*2+1 by omega,pow_succ p ((b+1)*2),pow_mul p (b+1) 2]
    nlinarith [Nat.mul_le_mul_left ((p^(b+1))^2) pr.two_le]
  have powle := Nat.le_of_dvd hn ((pr.pow_dvd_iff_le_factorization hn.ne').mpr (le_refl (n.factorization p)))
  have exp : n.factorization p < 2*b+3 := by
    by_contra! h
    have := Nat.pow_le_pow_right pr.pos h; omega
  change _ ≤ 4*min _ b
  omega

theorem truncation_sum {p n : ℕ} (pr : p.Prime) (hn : 0 < n) (b : ℕ) :
    min (n.factorization p) b = ∑ j ∈ range b, if p^(j+1) ∣ n then 1 else 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [sum_range_succ,← ih]
    by_cases h : b+1 ≤ n.factorization p
    · rw [if_pos ((pr.pow_dvd_iff_le_factorization hn.ne').mpr h)]; omega
    · rw [if_neg (fun d => h ((pr.pow_dvd_iff_le_factorization hn.ne').mp d))]; omega

private theorem geometric (p : ℕ) (hp : 2 ≤ p) (b : ℕ) :
    (∑ j ∈ range b, (p : ℝ)⁻¹^(j+1)) ≤ 2*(p : ℝ)⁻¹ := by
  have h0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  have h1 : (p : ℝ)⁻¹ ≤ 1/2 := by
    rw [inv_le_comm₀ (by exact_mod_cast (by omega : 0 < p)) (by norm_num)]
    norm_num
    exact_mod_cast hp
  have hsum (b : ℕ) : (∑ j ∈ range b, (p : ℝ)⁻¹^j) ≤ 2 := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [geom_sum_succ]
      nlinarith [mul_le_mul_of_nonneg_left ih h0]
  simp_rw [pow_succ]
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hsum b) h0

theorem prime_mean {Q p a : ℕ} (pr : p.Prime) (hp : p ≤ Q) (cop : p.Coprime Q)
    (pos : ∀ t < Q, 0 < a+Q*t) (bound : ∀ t < Q, a+Q*t ≤ 2*Q^2) :
    (∑ t ∈ range Q, ((a+Q*t).factorization p : ℝ)) ≤
      4 * (2 * Q * (p : ℝ)⁻¹ + Nat.log p Q) := by
  classical
  let b := Nat.log p Q
  calc
    _ ≤ ∑ t ∈ range Q, 4 * (∑ j ∈ range b, if p^(j+1) ∣ a+Q*t then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro t ht
      have bnd := truncate pr hp (pos _ (mem_range.mp ht)) (bound _ (mem_range.mp ht))
      rw [truncation_sum pr (pos _ (mem_range.mp ht))] at bnd
      exact_mod_cast bnd
    _ = 4 * ∑ j ∈ range b, ((hits Q a (p^(j+1))).card : ℝ) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp [hits,Finset.sum_boole]
    _ ≤ 4 * ∑ j ∈ range b, ((Q:ℝ)*(p:ℝ)⁻¹^(j+1)+1) := by
      gcongr with j hj
      have hh := hits_bound Q a (p^(j+1)) (cop.pow_left _)
      calc
        _ ≤ ((Q / (p^(j+1)) : ℕ) : ℝ) + 1 := by exact_mod_cast hh
        _ ≤ _ := by simpa [div_eq_mul_inv, inv_pow] using
          add_le_add_right (Nat.cast_div_le (α:=ℝ) (m:=Q) (n:=p^(j+1))) 1
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
      nlinarith [mul_le_mul_of_nonneg_left (geometric p pr.two_le b) (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

end KoaOkano.ExceptionalAverage

/-! Prescribe a separate high prime power at each offset while excluding
the other prescribed primes there. -/

namespace KoaOkano.ExceptionalCRT

open Finset

noncomputable def q (h : ℕ) (i : Fin h) : ℕ := Nat.nth Nat.Prime (h+i.val)
noncomputable def B (h : ℕ) : ℕ := ∏ i : Fin h, q h i

theorem prime (h : ℕ) (i : Fin h) : (q h i).Prime := Nat.prime_nth_prime _

theorem big (h : ℕ) (i : Fin h) : h < q h i := by
  have := Nat.add_two_le_nth_prime (h+i.val)
  unfold q; omega

theorem distinct (h : ℕ) : Function.Injective (q h) := by
  intro i j e
  have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective e
  exact Fin.ext (by omega)

theorem factor_dvd (h : ℕ) (i : Fin h) : q h i ∣ B h :=
  Finset.dvd_prod_of_mem _ (Finset.mem_univ i)

theorem base_pos (h : ℕ) : 0 < B h := Finset.prod_pos (fun i _ => (prime h i).pos)

theorem size (h : ℕ) (hh : 0 < h) : h < B h := by
  let i : Fin h := ⟨0,hh⟩
  exact (big h i).trans_le (Nat.le_of_dvd (base_pos h) (factor_dvd h i))

theorem sample (h M : ℕ) (_hh : 0 < h) (hm : 0 < M) :
    let Q := (B h)^M
    ∃ a : ℕ, Q ≤ a ∧ a < 2*Q ∧
      (∀ (i : Fin h) (t : ℕ), (q h i)^M ∣ a+Q*t+i.val) ∧
      ∀ (i : Fin h) (t p : ℕ), p.Prime → q h i < p → p ∣ a+Q*t+i.val → p.Coprime Q := by
  classical
  let Q := (B h)^M
  let s (i : Fin h) := (q h i)^M
  let c (i : Fin h) := s i - i.val
  have nz : ∀ i ∈ (univ : Finset (Fin h)), s i ≠ 0 := fun i _ => pow_ne_zero _ (prime h i).ne_zero
  have cop : Set.Pairwise (↑(univ : Finset (Fin h))) (fun i j => (s i).Coprime (s j)) := by
    intro i hi j hj ne
    have rel := (prime h i).coprime_iff_not_dvd.mpr (fun d =>
      ne (distinct h ((Nat.prime_dvd_prime_iff_eq (prime h i) (prime h j)).mp d)))
    exact (rel.pow_left _).pow_right _
  let A := Nat.chineseRemainderOfFinset c s univ nz cop
  have prod : (∏ i, s i)=Q := by simp [Q,B,s,Finset.prod_pow]
  have small : A.val < Q := prod ▸ Nat.chineseRemainderOfFinset_lt_prod c s nz cop
  have dQ (i : Fin h) : s i ∣ Q := by
    rw [← prod]; exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  have all (i : Fin h) (t : ℕ) : s i ∣ A.val+Q+Q*t+i.val := by
    have hi : i.val ≤ s i := i.isLt.le.trans ((big h i).le.trans (Nat.le_self_pow hm.ne' _))
    have cong := (A.property i (Finset.mem_univ i)).add_right i.val
    have di : s i ∣ A.val+i.val := by
      apply Nat.modEq_zero_iff_dvd.mp
      change A.val+i.val ≡ (s i-i.val)+i.val [MOD s i] at cong
      rw [Nat.sub_add_cancel hi] at cong
      exact cong.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have dmult : s i ∣ Q*t := dvd_mul_of_dvd_left (dQ i) _
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      dvd_add (dvd_add di (dQ i)) dmult
  refine ⟨A.val+Q,by omega,by omega,all,?_⟩
  intro i t p pp lo div
  apply pp.coprime_iff_not_dvd.mpr
  intro dq
  have dB := pp.dvd_of_dvd_pow (show p ∣ (B h)^M from dq)
  obtain ⟨j,_,dj⟩ := (pp.prime.dvd_finsetProd_iff (q h)).mp dB
  have e := (Nat.prime_dvd_prime_iff_eq pp (prime h j)).mp dj
  have atj : p ∣ A.val+Q+Q*t+j.val := by
    rw [e]; exact (dvd_pow_self (q h j) hm.ne').trans (all j t)
  have rem := Nat.ModEq.add_left_cancel' (A.val+Q+Q*t)
    ((Nat.modEq_zero_iff_dvd.mpr div).trans (Nat.modEq_zero_iff_dvd.mpr atj).symm)
  have hi : i.val < p := i.isLt.trans (big h j) |> fun h => e ▸ h
  have hj : j.val < p := j.isLt.trans (big h j) |> fun h => e ▸ h
  change i.val%p = j.val%p at rem
  rw [Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at rem
  have same : i=j := Fin.ext rem
  subst j; omega

end KoaOkano.ExceptionalCRT

namespace KoaOkano.ExceptionalAggregate

open Finset ExceptionalAverage ExceptionalMoment ExceptionalBlock

private theorem large_product (w : List ℕ) (Q : ℕ) (pos : ∀ x ∈ w, 0 < x) :
    (Q+1) ^ high w Q ≤ w.prod := by
  induction w with
  | nil => simp [high]
  | cons x w ih =>
    have p := pos x (by simp)
    have tail := ih (fun v hv => pos v (by simp [hv]))
    by_cases big : Q < x
    · have eq : high (x::w) Q = high w Q+1 := by simp [high,big]
      rw [eq,pow_succ,List.prod_cons,mul_comm x]
      exact Nat.mul_le_mul tail big
    · have eq : high (x::w) Q = high w Q := by simp [high,big]
      rw [eq,List.prod_cons]
      exact tail.trans (by simpa using Nat.mul_le_mul_right w.prod p)

private theorem partition (w : List ℕ) (q Q : ℕ) (S : Finset ℕ)
    (cover : ∀ p ∈ w, q < p → p ≤ Q → p ∈ S) :
    high w q ≤ high w Q + ∑ p ∈ S, w.count p := by
  induction w with
  | nil => simp [high]
  | cons a w ih =>
    have h := ih (fun p hp => cover p (by simp [hp]))
    have cs : (∑ p ∈ S, (a::w).count p) = (∑ p ∈ S, w.count p) + (if a∈S then 1 else 0) := by
      simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq]
    rw [cs]
    by_cases aq : q < a <;> by_cases aQ : Q < a <;> by_cases mem : a∈S <;>
      simp [high,aq,aQ,mem] at * <;> omega

theorem log_sum (Q : ℕ) : (∑ p ∈ primes Q, Nat.log p Q) ≤ Q := by
  classical
  let S := (primes Q).sigma (fun p => range (Nat.log p Q))
  have primeOf {p : ℕ} (h : p∈primes Q) : p.Prime := (mem_filter.mp h).2
  calc
    _ = S.card := by simp [S,Finset.card_sigma]
    _ ≤ (Icc 1 Q).card := by
      apply card_le_card_of_injOn (fun v : (Σ _ : ℕ, ℕ) => v.1 ^ (v.2+1))
      · rintro ⟨p,a⟩ hv
        obtain ⟨hp,ha⟩ := mem_sigma.mp hv
        have ppr := primeOf hp
        have qpos : 0 < Q := ppr.pos.trans_le (by simpa using (mem_filter.mp hp).1)
        refine mem_Icc.mpr ⟨pow_pos ppr.pos _,?_⟩
        exact (Nat.pow_le_pow_right ppr.pos (mem_range.mp ha)).trans (Nat.pow_log_le_self _ qpos.ne')
      · rintro ⟨p,a⟩ hu ⟨s,b⟩ hv eq
        have pp := primeOf (mem_sigma.mp hu).1
        have ps := primeOf (mem_sigma.mp hv).1
        change p^(a+1)=s^(b+1) at eq
        have div : p ∣ s^(b+1) := eq ▸ dvd_pow_self p (by omega : a+1≠0)
        have e : p=s := (Nat.prime_dvd_prime_iff_eq pp ps).mp (pp.dvd_of_dvd_pow div)
        subst s
        have := Nat.pow_right_injective pp.two_le eq
        congr 1; omega
    _ = Q := by simp

theorem sum_high (Q a q : ℕ) (hQ : 2 ≤ Q)
    (positive : ∀ t < Q, 0 < a+Q*t) (bound : ∀ t < Q, a+Q*t ≤ 2*Q^2)
    (clean : ∀ t < Q, ∀ p : ℕ, p.Prime → q < p → p ∣ a+Q*t → p.Coprime Q) :
    (∑ t ∈ range Q, (high (a+Q*t).primeFactorsList.reverse q : ℝ)) ≤
      Q*(6+8*∑ p ∈ primes Q, (p:ℝ)⁻¹) := by
  classical
  let S := (primes Q).filter fun p => q < p ∧ p.Coprime Q
  have sub : S ⊆ primes Q := filter_subset _ _
  have one (t : ℕ) (ht : t < Q) :
      high (a+Q*t).primeFactorsList.reverse q ≤ 2 + ∑ p ∈ S, (a+Q*t).factorization p := by
    let n := a+Q*t
    let w := n.primeFactorsList.reverse
    have props {p : ℕ} (h : p∈w) : p.Prime ∧ p∣n :=
      (Nat.mem_primeFactorsList (positive t ht).ne').mp (List.mem_reverse.mp h)
    have hbig := large_product w Q (fun p hp => (props hp).1.pos)
    have eq : w.prod=n := by
      rw [show w=n.primeFactorsList.reverse from rfl,List.prod_reverse]
      exact Nat.prod_primeFactorsList (positive t ht).ne'
    have big : high w Q ≤ 2 := by
      by_contra! b
      have hi := Nat.pow_le_pow_right (by omega : 0 < Q+1) (by omega : 3 ≤ high w Q)
      have upper := bound t ht
      rw [eq] at hbig
      change n ≤ _ at upper
      nlinarith [Nat.zero_le (Q^3)]
    have cov (p : ℕ) (hp : p∈w) (pq : q < p) (b : p ≤ Q) : p ∈ S := by
      have ⟨pr,dv⟩ := props hp
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),pr⟩,pq,clean t ht p pr pq dv⟩
    have part := partition w q Q S cov
    have cnt (p : ℕ) : w.count p=n.factorization p := by simp [w,Nat.primeFactorsList_count_eq]
    simp_rw [cnt] at part
    change high w q ≤ 2+∑ p ∈ S,n.factorization p
    omega
  have sumSmall : (∑ p ∈ S, (p:ℝ)⁻¹) ≤ ∑ p ∈ primes Q, (p:ℝ)⁻¹ :=
    sum_le_sum_of_subset_of_nonneg sub (by intros; positivity)
  have sumLog : (∑ p ∈ S, (Nat.log p Q : ℝ)) ≤ Q := by
    exact_mod_cast (Nat.le_trans (sum_le_sum_of_subset sub) (log_sum Q))
  calc
    _ ≤ ∑ t ∈ range Q, ((2:ℝ)+∑ p ∈ S, ((a+Q*t).factorization p:ℝ)) := by
      apply sum_le_sum; intro t ht; exact_mod_cast one t (mem_range.mp ht)
    _ = 2*Q + ∑ p ∈ S, ∑ t ∈ range Q, ((a+Q*t).factorization p:ℝ) := by
      rw [sum_add_distrib,sum_comm (s:=range Q)]
      simp [mul_comm]
    _ ≤ 2*Q + ∑ p ∈ S, 4*(2*Q*(p:ℝ)⁻¹ + (Nat.log p Q : ℝ)) := by
      gcongr with p hp
      have pQ := mem_filter.mp (sub hp)
      exact prime_mean pQ.2 (by simpa using pQ.1) (mem_filter.mp hp).2.2 positive bound
    _ ≤ _ := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
      nlinarith [mul_le_mul_of_nonneg_left sumSmall (Nat.cast_nonneg Q : 0 ≤ (Q:ℝ))]

end KoaOkano.ExceptionalAggregate

namespace KoaOkano.ExceptionalGrowth

/-- A coarse explicit prime-count bound sufficient for the block argument. -/
theorem prime_count (T : ℕ) (ht : 16 ≤ T) : T^2 < Nat.primeCounting (T^4) := by
  have t16 : (16:ℝ) ≤ T := by exact_mod_cast ht
  have tp : (0:ℝ) < T := by linarith
  have t1 : (1:ℝ) < T := by linarith
  have xp : (1:ℝ) < (T:ℝ)^4 := one_lt_pow₀ t1 (by decide)
  have lg := Real.log_le_sub_one_of_pos tp
  have lp : 0 < Real.log ((T:ℝ)^4) := Real.log_pos xp
  have l4 : Real.log ((T:ℝ)^4) ≤ 4*T := by rw [Real.log_pow]; norm_num; linarith
  have add : Real.log ((T:ℝ)^4+1) ≤ 1+4*T := by
    calc
      _ ≤ Real.log (2*(T:ℝ)^4) := Real.log_le_log (by positivity) (by linarith)
      _ = Real.log 2 + Real.log ((T:ℝ)^4) := Real.log_mul (by norm_num) (by positivity)
      _ ≤ _ := by linarith [Real.log_two_lt_d9]
  by_contra! bad
  have pi : (Nat.primeCounting (T^4):ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast bad
  have ch := Chebyshev.pi_ge (T^4)
  push_cast at ch
  have key := (div_le_iff₀ lp).mp (ch.trans pi)
  have log2 : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have lb := mul_le_mul_of_nonneg_left log2 (show 0 ≤ (T:ℝ)^4 by positivity)
  have ub := mul_le_mul_of_nonneg_left l4 (sq_nonneg (T:ℝ))
  have t3 : (T:ℝ)^3 ≥ (T:ℝ) := by nlinarith [mul_nonneg (show 0 ≤ (T:ℝ)^2-1 by nlinarith) tp.le]
  nlinarith [mul_nonneg (show (0:ℝ) ≤ T-16 by linarith) (show 0 ≤ (T:ℝ)^3 by positivity)]

theorem nth_le {j x : ℕ} (h : j < Nat.primeCounting x) : Nat.nth Nat.Prime j ≤ x := by
  by_contra! bad
  have := Nat.monotone_primeCounting' (show x+1 ≤ Nat.nth Nat.Prime j by omega)
  rw [Nat.primeCounting'_nth_eq,← Nat.primeCounting_eq_primeCounting'_succ] at this
  omega

end KoaOkano.ExceptionalGrowth

namespace KoaOkano.ExceptionalFinish

open Finset ExceptionalCRT ExceptionalAggregate ExceptionalMoment ExceptionalBlock ExceptionalGrowth

private theorem moment_scale (D r T : ℕ) (hd : 0<D) (hr : 0<r) (ht : 1≤T) :
    let M := T^r
    let Q := D^M
    let C := r.factorial*(1+r*D)
    (∑ p ∈ primes Q, (p:ℝ)⁻¹) ≤ (C:ℝ)*T := by
  classical
  dsimp only
  let S : ℝ := ∑ p ∈ primes (D^(T^r)),(p:ℝ)⁻¹
  let C := r.factorial*(1+r*D)
  let M := T^r
  change S ≤ (C:ℝ)*T
  have cp : 0<C := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have mp : 1≤M := Nat.one_le_pow _ _ (by omega)
  have mr : (1:ℝ)≤M := by exact_mod_cast mp
  have ld : Real.log D ≤ D := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ)<D by exact_mod_cast hd)
    linarith
  have lm := moment (D^M) r
  rw [Nat.cast_pow,Real.log_pow] at lm
  change S^r ≤ _ at lm
  have est : S^r ≤ (C:ℝ)*M := by
    apply lm.trans
    dsimp [C]; push_cast
    calc
      _ ≤ (r.factorial:ℝ)*(1+r*((M:ℝ)*D)) := by gcongr
      _ ≤ (r.factorial:ℝ)*(1+r*D)*M := by
        rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (by positivity); nlinarith
  have pc : C ≤ C^r := Nat.le_self_pow hr.ne' _
  have comp : (C:ℝ)*M ≤ ((C:ℝ)*T)^r := by
    rw [mul_pow]; change (C:ℝ)*(T^r:ℕ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast pc) (by positivity)
  by_contra! bad
  exact (not_lt_of_ge (est.trans comp)) (pow_lt_pow_left₀ bad (by positivity) hr.ne')

private theorem some_offset (Q h N : ℕ) (f : Fin h → ℕ → ℕ)
    (total : (∑ i, ∑ t ∈ range Q, (f i t:ℝ)) < (Q:ℝ)*N) :
    ∃ t<Q, ∀ i, f i t < N := by
  classical
  by_contra! none
  have lower (t : ℕ) (ht : t∈range Q) : N ≤ ∑ i, f i t := by
    obtain ⟨i,hi⟩ := none t (mem_range.mp ht)
    exact hi.trans (Finset.single_le_sum (f:=fun j : Fin h => f j t) (by intros; omega) (mem_univ i))
  have hs : (∑ _t ∈ range Q, (N:ℝ)) ≤ ∑ t ∈ range Q, ∑ i, (f i t:ℝ) := by
    apply sum_le_sum; intro t ht; exact_mod_cast lower t ht
  rw [sum_comm] at total
  simp at hs
  linarith

theorem blocks (h L : ℕ) (hh : 0<h) : ∃ k : ℕ, L<k ∧ ∀ t<h,
    let w := (k+t).primeFactorsList.reverse
    ∃ i j : Fin w.length, i ≠ j ∧ w.get i = w.get j ∧
      Nat.nth Nat.Prime i ^ w.get i < Nat.nth Nat.Prime j := by
  classical
  let D := B h
  have hd : 0<D := base_pos h
  have hhD : h<D := size h hh
  have hD2 : 2≤D := by omega
  let r := 8*D
  have hr : 0<r := by dsimp [r]; omega
  let C := r.factorial*(1+r*D)
  let T := 20+L+(h+1)*(7+8*C)
  let M := T^r
  let Q := D^M
  have ht : 16≤T := by dsimp [T]; omega
  have ltT : L<T := by dsimp [T]; omega
  have t1 : 1<T := by omega
  have tm : T≤M := Nat.le_self_pow hr.ne' _
  have hm : 2≤M := by omega
  have dQ : D≤Q := Nat.le_self_pow (by omega : M≠0) _
  have mQ : M<Q := (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left hD2 M)
  have Q2 : 2≤Q := by omega
  obtain ⟨a,qa,aq,div,clean⟩ := sample h M hh (by omega)
  change Q≤a at qa
  change a<2*Q at aq
  let f (i : Fin h) (t : ℕ) := high (a+Q*t+i.val).primeFactorsList.reverse (q h i)
  let S : ℝ := ∑ p ∈ primes Q, (p:ℝ)⁻¹
  have sc : S ≤ (C:ℝ)*T := moment_scale D r T hd hr (by omega)
  have sum_i (i : Fin h) : (∑ t ∈ range Q, (f i t:ℝ)) ≤ (Q:ℝ)*(6+8*S) := by
    have shift (t : ℕ) : (a+i.val)+Q*t=a+Q*t+i.val := by omega
    have pos (t : ℕ) (_ht : t<Q) : 0<(a+i.val)+Q*t := by omega
    have bound (t : ℕ) (ht : t<Q) : (a+i.val)+Q*t≤2*Q^2 := by
      have xi := i.isLt
      have e := Nat.mul_le_mul_left Q (show t+1≤Q by omega)
      have sq : 2*Q≤Q^2 := by nlinarith [Nat.mul_le_mul_left Q Q2]
      nlinarith
    have cop (t : ℕ) (_ht : t<Q) (p : ℕ) (pp : p.Prime) (gt : q h i < p)
        (d : p∣(a+i.val)+Q*t) : p.Coprime Q := clean i t p pp gt (by rwa [← shift])
    simpa only [f,shift] using sum_high Q (a+i.val) (q h i) Q2 pos bound cop
  have small : h*(6+8*C)<T := by dsimp [T]; nlinarith
  have hcoef : (h:ℝ)*(6+8*(C:ℝ)) < T := by exact_mod_cast small
  have tr : (1:ℝ)≤T := by exact_mod_cast (show 1≤T by omega)
  have coat : (h:ℝ)*(6+8*S) < (T:ℝ)^2 := by
    calc
      _ ≤ (h:ℝ)*((6+8*C)*T) := by gcongr; nlinarith
      _ = ((h:ℝ)*(6+8*C))*T := by ring
      _ < (T:ℝ)^2 := by rw [pow_two]; exact mul_lt_mul_of_pos_right hcoef (by linarith)
  have total : (∑ i, ∑ t ∈ range Q, (f i t:ℝ)) < (Q:ℝ)*(T^2:ℕ) := by
    calc
      _ ≤ ∑ _i : Fin h, (Q:ℝ)*(6+8*S) := Finset.sum_le_sum (fun i _ => sum_i i)
      _ = (Q:ℝ)*(h*(6+8*S)) := by simp; ring
      _ < _ := by push_cast; exact mul_lt_mul_of_pos_left coat (by exact_mod_cast (show 0<Q by omega))
  obtain ⟨t,ht,all⟩ := some_offset Q h (T^2) f total
  refine ⟨a+Q*t,by omega,?_⟩
  intro u hu
  let i : Fin h := ⟨u,hu⟩
  have pp := prime h i
  have qD : q h i ≤ D := Nat.le_of_dvd hd (factor_dvd h i)
  have step := nth_le ((all i).trans (prime_count T (by omega)))
  apply find_pair (by omega : 0<a+Q*t+u) pp hm (div i t)
  calc
    _ ≤ (T^4)^(q h i) := Nat.pow_le_pow_left step _
    _ = T^(4*(q h i)) := (pow_mul T 4 (q h i)).symm
    _ < M := Nat.pow_lt_pow_right t1 (by dsimp [r]; omega : 4*q h i<r)

end KoaOkano.ExceptionalFinish

theorem OMA.rootSolution_oeis_a331625 : type_of% @OMA.S_oeis_a331625.main := by
  intro h hh
  apply Set.infinite_of_forall_exists_gt
  intro L
  obtain ⟨k,hk,run⟩ := KoaOkano.ExceptionalFinish.blocks h L hh
  exact ⟨k,fun i hi => KoaOkano.ExceptionalPair.merge_equal (by omega) (run i hi),hk⟩

-- Step R1.H1 is the parent proof's lemma `KoaOkano.ExceptionalPair.merge_equal`
-- (its private `Spaced n` unfolds to the step's hypothesis).
theorem OMA.solution : OMA.R_oeis_a331625_R1.H1 := by
  intro n hn sp
  exact KoaOkano.ExceptionalPair.merge_equal hn sp
