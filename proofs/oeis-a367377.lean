import OMAStatements.S_oeis_a367377
import Mathlib

/-!
# OEIS A367377

The signed-event representation gives a factorization of every repeated unimodal
width pattern into widely separated translates of one divisor block. This gives
the exact prime-column formula and the prime rectangle record bound. The same
growth bounds give a uniform decrease between the seventh and eighth rows.
To obtain a decrease in each row, the proof inserts sufficiently large primes to
double a sparse divisor list. Its prime-interval input is the previously checked
PrimeNumberTheoremAnd port credited below.
-/

namespace OMA.R_oeis_a367377_R1
open OMA.S_oeis_a367377

/-- An arithmetic characterization of precisely the source's width patterns. -/
def H1 : Prop :=
  ∀ n k m : ℕ, 0 < n → 0 < k → 0 < m → (pattern m = target n k ↔
    ∃ a A B : ℕ, Odd A ∧ Odd B ∧ A.Coprime B ∧
      m = 2^a*A*B ∧ A < 2^(a+1) ∧ A.divisors.card = n ∧ B.divisors.card = k ∧
      ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
        (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → 2^(a+1)*A*d < e)

/-- Sparse divisors with an upper bound below the prime-column value.
The proof uses the existence of primes in every sufficiently large fixed-ratio interval. -/
def H2 : Prop :=
  ∀ D R : ℕ, 1 < D → D < R → R.Prime →
    ∃ p k B : ℕ, p.Prime ∧ p < k ∧ Odd B ∧ B.divisors.card = k ∧ B < R^(p-1) ∧
      (∀ d, d ∣ B → 1 < d → D < d) ∧
      ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
        (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → D*d < e

section

private theorem card_divisors_power {r e : ℕ} (h : r.Prime) :
    (r^e).divisors.card = e+1 := by
  rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow h]

private theorem prime_card_divisors {B k : ℕ} (hB : 0 < B) (hk : k.Prime)
    (hcard : B.divisors.card = k) : ∃ r : ℕ, r.Prime ∧ B = r^(k-1) := by
  rw [Nat.card_divisors hB.ne'] at hcard
  let f := fun p : ℕ => B.factorization p + 1
  change ∏ p ∈ B.primeFactors, f p = k at hcard
  have hprod : k ∣ ∏ p ∈ B.primeFactors, f p := hcard ▸ dvd_refl k
  obtain ⟨r, hr, hrd⟩ := ((Nat.prime_iff.mp hk).dvd_finsetProd_iff f).mp hprod
  have hright := Finset.prod_erase_mul B.primeFactors f hr
  rw [hcard] at hright
  have hfr_dvd : f r ∣ k := ⟨∏ p ∈ B.primeFactors.erase r, f p, by rw [Nat.mul_comm, hright]⟩
  have hfr : f r = k := by
    rcases (Nat.dvd_prime hk).mp hfr_dvd with h | h
    · have hnz : B.factorization r ≠ 0 := by
        simpa [Nat.support_factorization] using (Finsupp.mem_support_iff.mp
          (show r ∈ B.factorization.support from by simpa [Nat.support_factorization] using hr))
      dsimp [f] at h
      omega
    · exact h
  rw [hfr] at hright
  have hrest : ∏ p ∈ B.primeFactors.erase r, f p = 1 := by
    apply Nat.eq_of_mul_eq_mul_right hk.pos
    simpa using hright
  have hsupp : B.primeFactors = {r} := by
    ext p
    simp only [Finset.mem_singleton]
    constructor
    · intro hp
      by_contra hne
      have hf : f p = 1 := Finset.prod_eq_one_iff.mp hrest _ (Finset.mem_erase.mpr ⟨hne,hp⟩)
      have hnz : B.factorization p ≠ 0 :=
        Finsupp.mem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
      dsimp [f] at hf
      omega
    · rintro rfl
      exact hr
  have hb := Nat.prod_factorization_pow_eq_self hB.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors, hsupp, Finset.prod_singleton] at hb
  refine ⟨r, Nat.prime_of_mem_primeFactors hr, hb.symm.trans ?_⟩
  have he : B.factorization r = k-1 := by dsimp [f] at hfr; omega
  rw [he]

private theorem power_divisor_gap {r e D d d' : ℕ} (hr : r.Prime) (hD : D < r)
    (hd : d ∣ r^e) (hd' : d' ∣ r^e) (hlt : d < d') : D*d < d' := by
  have hn : r^e ≠ 0 := pow_ne_zero _ hr.ne_zero
  obtain ⟨i,hi,hi'⟩ := Nat.mem_divisors_prime_pow hr e |>.mp (Nat.mem_divisors.mpr ⟨hd,hn⟩)
  obtain ⟨j,hj,hj'⟩ := Nat.mem_divisors_prime_pow hr e |>.mp (Nat.mem_divisors.mpr ⟨hd',hn⟩)
  subst d
  subst d'
  have hij : i < j := by
    by_contra h
    exact (not_le_of_gt hlt) (Nat.pow_le_pow_right hr.pos (by omega))
  calc
    D*r^i < r*r^i := Nat.mul_lt_mul_of_pos_right hD (pow_pos hr.pos i)
    _ = r^(i+1) := by rw [pow_succ']
    _ ≤ r^j := Nat.pow_le_pow_right hr.pos hij

private theorem T_le_witness (h : H1) {n k a A B : ℕ} (hn : 0 < n) (hk : 0 < k)
    (hA : Odd A) (hB : Odd B) (hco : A.Coprime B) (hAC : A < 2^(a+1))
    (hAn : A.divisors.card = n) (hBk : B.divisors.card = k)
    (hb : ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
        (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → 2^(a+1)*A*d < e) :
    T n k ≤ 2^a*A*B := by
  have hA0 : 0 < A := by have := Nat.odd_iff.mp hA; omega
  have hB0 : 0 < B := by have := Nat.odd_iff.mp hB; omega
  have hm : 0 < 2^a*A*B := by positivity
  exact Nat.sInf_le ⟨hm, (h n k _ hn hk hm).mpr ⟨a,A,B,hA,hB,hco,rfl,hAC,hAn,hBk,hb⟩⟩

private theorem T_one_le_witness (h : H1) {n a A : ℕ} (hn : 0 < n)
    (hA : Odd A) (hAC : A < 2^(a+1)) (hAn : A.divisors.card = n) :
    T n 1 ≤ 2^a*A := by
  have hh := T_le_witness h hn (by omega : 0 < 1) hA (by decide : Odd (1:ℕ))
    (Nat.coprime_one_right A) hAC hAn (by simp : (1:ℕ).divisors.card = 1)
  rw [Nat.mul_one] at hh
  apply hh
  intro d e hd he hlt
  simp_all

private theorem base_eq (h : H1) {n : ℕ} (hn : 0 < n) :
    ∃ a A : ℕ, Odd A ∧ A < 2^(a+1) ∧ A.divisors.card = n ∧ T n 1 = 2^a*A := by
  have hex : {m : ℕ | 1 ≤ m ∧ pattern m = target n 1}.Nonempty := by
    let A := 3^(n-1)
    let a := Nat.log 2 A
    have hA : Odd A := (by decide : Odd (3:ℕ)).pow
    have hAn : A.divisors.card = n := by
      dsimp [A]
      rw [card_divisors_power (by decide : Nat.Prime 3)]
      omega
    have hA0 : 0 < A := by dsimp [A]; positivity
    have hAC : A < 2^(a+1) := Nat.lt_pow_succ_log_self (by decide) _
    have hm : 0 < 2^a*A := by positivity
    refine ⟨2^a*A, hm, (h n 1 _ hn (by decide) hm).mpr ?_⟩
    refine ⟨a,A,1,hA,by decide,Nat.coprime_one_right A,by simp,hAC,hAn,by simp,?_⟩
    intro d e hd he hlt
    simp_all
  have hm : 1 ≤ T n 1 ∧ pattern (T n 1) = target n 1 := Nat.sInf_mem hex
  obtain ⟨a,A,B,hA,hB,hco,hmf,hAC,hAn,hBk,hg⟩ := (h n 1 _ hn (by decide) hm.1).mp hm.2
  have hB0 : 0 < B := by have := Nat.odd_iff.mp hB; omega
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hBk
  have hb1 : 1 = b := by
    have hmem : 1 ∈ B.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hB0.ne'⟩
    simpa [hb] using hmem
  have hbB : B = b := by
    have hmem : B ∈ B.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,hB0.ne'⟩
    simpa [hb] using hmem
  exact ⟨a,A,hA,hAC,hAn,by simpa [hbB.trans hb1.symm] using hmf⟩

private theorem nextPrime_spec (m : ℕ) : (nextPrime m).Prime ∧ m < nextPrime m := by
  have hex : {p : ℕ | p.Prime ∧ m < p}.Nonempty := by
    obtain ⟨p,hp,hpt⟩ := Nat.exists_infinite_primes (m+1)
    exact ⟨p,hpt,hp⟩
  exact Nat.sInf_mem hex

private theorem nextPrime_mono : Monotone nextPrime := by
  intro m n hmn
  have hn := nextPrime_spec n
  exact Nat.sInf_le ⟨hn.1, hmn.trans_lt hn.2⟩

private theorem works_power (h : H1) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    1 ≤ T n 1 * (nextPrime (2*T n 1))^(k-1) ∧
      pattern (T n 1 * (nextPrime (2*T n 1))^(k-1)) = target n k := by
  obtain ⟨a,A,hA,hAC,hAn,hm⟩ := base_eq h hn
  let R := nextPrime (2*T n 1)
  have hR : R.Prime := (nextPrime_spec _).1
  have hRbound : 2^(a+1)*A < R := by
    have hv : 2*T n 1 < R := (nextPrime_spec _).2
    rw [hm] at hv
    convert hv using 1
    ring
  have hA0 : 0 < A := by have := Nat.odd_iff.mp hA; omega
  have hAR : A < R := lt_of_le_of_lt (Nat.le_mul_of_pos_left A (by positivity)) hRbound
  have hRodd : Odd R := hR.odd_of_ne_two (by
    have hD : 2 ≤ 2^(a+1)*A := by
      rw [pow_succ']
      have : 0 < 2^a*A := by positivity
      rw [Nat.mul_assoc]
      omega
    omega)
  have hco : A.Coprime R := (hR.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hA0 hAR)).symm
  have hpos : 0 < T n 1 * R^(k-1) := by rw [hm]; exact Nat.mul_pos (by positivity) (pow_pos hR.pos _)
  refine ⟨hpos, (h n k _ hn hk hpos).mpr ?_⟩
  refine ⟨a,A,R^(k-1),hA,hRodd.pow,hco.pow_right _,by rw [← hm],hAC,hAn,?_,?_⟩
  · rw [card_divisors_power hR]; omega
  · intro d e hd he hlt _
    exact power_divisor_gap hR hRbound hd he hlt

private theorem T_upper (h : H1) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    T n k ≤ T n 1 * (nextPrime (2*T n 1))^(k-1) :=
  Nat.sInf_le (works_power h hn hk)

private theorem T_prime (h : H1) {n k : ℕ} (hn : 0 < n) (hk : k.Prime) :
    T n k = T n 1 * (nextPrime (2*T n 1))^(k-1) := by
  apply le_antisymm (T_upper h hn hk.pos)
  have hex : {m : ℕ | 1 ≤ m ∧ pattern m = target n k}.Nonempty :=
    ⟨_, works_power h hn hk.pos⟩
  have hm : 1 ≤ T n k ∧ pattern (T n k) = target n k := Nat.sInf_mem hex
  obtain ⟨a,A,B,hA,hB,hco,hmf,hAC,hAn,hBk,hg⟩ := (h n k _ hn hk.pos hm.1).mp hm.2
  have hB0 : 0 < B := by have := Nat.odd_iff.mp hB; omega
  obtain ⟨r,hr,rfl⟩ := prime_card_divisors hB0 hk hBk
  have hR : 2^(a+1)*A < r := by
    have hrD : r ∣ r^(k-1) := dvd_pow_self _ (by have := hk.two_le; omega)
    have hgap := hg 1 r (one_dvd _) hrD hr.one_lt (by
      intro c hc hc'
      obtain ⟨i, hi, rfl⟩ := (Nat.mem_divisors_prime_pow hr (k-1)).mp
        (Nat.mem_divisors.mpr ⟨hc, pow_ne_zero _ hr.ne_zero⟩)
      have hi0 : 0 < i := by by_contra hz; simp [show i=0 by omega] at hc'
      exact (Nat.not_lt_of_ge (Nat.le_pow hi0)) hc'.2)
    simpa using hgap
  have hbase := T_one_le_witness h hn hA hAC hAn
  have hnext : nextPrime (2*T n 1) ≤ r := by
    apply Nat.sInf_le
    refine ⟨hr, ?_⟩
    have hh := Nat.mul_le_mul_left 2 hbase
    rw [pow_succ', Nat.mul_assoc] at hR
    exact hh.trans_lt hR
  rw [hmf]
  exact Nat.mul_le_mul hbase (Nat.pow_le_pow_left hnext _)

private theorem base_mono_at_prime (h : H1) {i p : ℕ} (hi : 0 < i) (hip : i ≤ p)
    (hp : p.Prime) : T i 1 ≤ T p 1 := by
  obtain ⟨a,A,hA,hAC,hAp,hm⟩ := base_eq h hp.pos
  have hA0 : 0 < A := by have := Nat.odd_iff.mp hA; omega
  obtain ⟨r,hr,hrA⟩ := prime_card_divisors hA0 hp hAp
  have hr3 : 3 ≤ r := by
    have hh := hr.two_le
    by_contra hn
    have hr2 : r = 2 := by omega
    have hdvd : 2 ∣ A := by
      rw [hrA, hr2]; exact dvd_pow_self _ (by have := hp.two_le; omega)
    exact hA.not_two_dvd_nat hdvd
  have hb : 3^(i-1) ≤ A := by
    rw [hrA]
    exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right hip 1)).trans
      (Nat.pow_le_pow_left hr3 _)
  have hT := T_one_le_witness h hi ((by decide : Odd (3:ℕ)).pow (n := i-1))
    (hb.trans_lt hAC) (by rw [card_divisors_power (by decide : Nat.Prime 3)]; omega)
  rw [hm]
  exact hT.trans (Nat.mul_le_mul_left _ hb)

private theorem T_record (h : H1) {p q i j : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hi : 0 < i) (hip : i ≤ p) (hj : 0 < j) (hjq : j ≤ q) : T i j ≤ T p q := by
  have hb := base_mono_at_prime h hi hip hp
  have hf := nextPrime_mono (Nat.mul_le_mul_left 2 hb)
  have hbf := (nextPrime_spec (2*T p 1)).1.pos
  rw [T_prime h hp.pos hq]
  refine (T_upper h hi hj).trans (Nat.mul_le_mul hb ?_)
  exact (Nat.pow_le_pow_left hf _).trans
    (Nat.pow_le_pow_right hbf (Nat.sub_le_sub_right hjq 1))

private theorem gaps_force_power {B k D : ℕ} (hB : 0 < B) (hk : 0 < k)
    (hc : B.divisors.card = k)
    (hg : ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
      (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → D*d < e) :
    D^(k-1) ≤ B := by
  let emb := B.divisors.orderIsoOfFin hc
  let v : Fin k → ℕ := fun i => (emb i).val
  have hv (i : Fin k) : v i ∣ B := Nat.dvd_of_mem_divisors (emb i).property
  have vmono : StrictMono v := fun _ _ h => emb.strictMono h
  have hstep : ∀ i : ℕ, ∀ hi : i+1 < k, D*v ⟨i, by omega⟩ < v ⟨i+1,hi⟩ := by
    intro i hi
    let v₁ : Fin k := ⟨i,by omega⟩
    let v₂ : Fin k := ⟨i+1,hi⟩
    apply hg (v v₁) (v v₂) (hv _) (hv _) (vmono (by exact Nat.lt_succ_self _))
    intro c hcd hcc
    let idx := emb.symm ⟨c, Nat.mem_divisors.mpr ⟨hcd,hB.ne'⟩⟩
    have hval : v idx = c := by simp [v, idx]
    have hlow : v₁ < idx := vmono.lt_iff_lt.mp (by simpa [hval] using hcc.1)
    have hhigh : idx < v₂ := vmono.lt_iff_lt.mp (by simpa [hval] using hcc.2)
    exact (not_lt_of_ge (Nat.succ_le_of_lt hlow)) hhigh
  have hpow : ∀ i : ℕ, ∀ hi : i < k, D^i ≤ v ⟨i,hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [pow_zero]
      exact Nat.pos_of_dvd_of_pos (hv _) hB
    | succ i ih =>
      intro hi
      rw [pow_succ']
      exact (Nat.mul_le_mul_left D (ih (by omega))).trans (hstep i hi).le
  exact (hpow (k-1) (by omega)).trans (Nat.le_of_dvd hB (hv _))

private theorem T_lower (h : H1) {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    T n 1 * (2 * T n 1)^(k-1) ≤ T n k := by
  have hex : {m : ℕ | 1 ≤ m ∧ pattern m = target n k}.Nonempty :=
    ⟨_, works_power h hn hk⟩
  have hm : 1 ≤ T n k ∧ pattern (T n k) = target n k := Nat.sInf_mem hex
  obtain ⟨a,A,B,hA,hB,hco,hmf,hAC,hAn,hBk,hg⟩ := (h n k _ hn hk hm.1).mp hm.2
  have hB0 : 0 < B := by have := Nat.odd_iff.mp hB; omega
  have hm₀ := T_one_le_witness h hn hA hAC hAn
  have hD : 2 * T n 1 ≤ 2^(a+1)*A := by
    rw [pow_succ', Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hm₀
  rw [hmf]
  exact Nat.mul_le_mul hm₀ ((Nat.pow_le_pow_left hD _).trans (gaps_force_power hB0 hk hBk hg))

private theorem column_dip (h : H1) {k : ℕ} (hk : 0 < k) : T 8 k < T 7 k := by
  have hbase8 : T 8 1 ≤ 6720 := by
    exact T_one_le_witness h (by decide : 0 < 8) (a := 6) (A := 105)
      (by decide) (by decide) (by decide)
  have hpos8 : 0 < T 8 1 := by
    obtain ⟨a,A,hA,_,_,hm⟩ := base_eq h (by decide : 0 < 8)
    rw [hm]
    have hA0 : 0 < A := by have := Nat.odd_iff.mp hA; omega
    positivity
  have hnext8 : nextPrime (2*T 8 1) ≤ 26880 := by
    obtain ⟨r,hrp,hrt,hrb⟩ := Nat.exists_prime_lt_and_le_two_mul (2*T 8 1)
      (by positivity)
    exact (Nat.sInf_le ⟨hrp,hrt⟩ : nextPrime (2*T 8 1) ≤ r).trans (by omega)
  have hupper : T 8 k ≤ 26880^k := by
    have hk' : k = k-1+1 := by omega
    calc
      T 8 k ≤ T 8 1 * (nextPrime (2*T 8 1))^(k-1) := T_upper h (by decide) hk
      _ ≤ 26880 * 26880^(k-1) :=
        Nat.mul_le_mul (hbase8.trans (by decide)) (Nat.pow_le_pow_left hnext8 _)
      _ = 26880^k := by conv_rhs => rw [hk',pow_succ']
  have hbase7 : 531441 ≤ 2*T 7 1 := by
    obtain ⟨a,A,hA,hAC,hAn,hm⟩ := base_eq h (by decide : 0 < 7)
    have hA0 : 0 < A := by have := Nat.odd_iff.mp hA; omega
    obtain ⟨r,hr,hrA⟩ := prime_card_divisors hA0 (by decide : Nat.Prime 7) hAn
    have hr3 : 3 ≤ r := by
      have hh := hr.two_le
      by_contra hn
      have hr2 : r = 2 := by omega
      have hdvd : 2 ∣ A := by rw [hrA,hr2]; exact dvd_pow_self _ (by decide)
      exact hA.not_two_dvd_nat hdvd
    have hb : 729 ≤ A := by
      rw [hrA]
      exact Nat.pow_le_pow_left hr3 (7-1)
    calc
      531441 = 729*729 := by decide
      _ ≤ 2^(a+1)*A := Nat.mul_le_mul (hb.trans hAC.le) hb
      _ = 2*T 7 1 := by rw [hm,pow_succ',Nat.mul_assoc]
  have hlower : 531441^k ≤ 2*T 7 k := by
    have hk' : k = k-1+1 := by omega
    calc
      531441^k ≤ (2*T 7 1)^k := Nat.pow_le_pow_left hbase7 _
      _ = 2*(T 7 1 * (2*T 7 1)^(k-1)) := by
        conv_lhs => rw [hk',pow_succ']
        ring
      _ ≤ 2*T 7 k := Nat.mul_le_mul_left _ (T_lower h (by decide) hk)
  have hb : 2 * 26880^k ≤ 53760^k := by
    calc
      2 * 26880^k ≤ 2^k * 26880^k := Nat.mul_le_mul_right _ (Nat.le_pow hk)
      _ = 53760^k := by rw [← mul_pow]; rfl
  have hstrict : 53760^k < 531441^k := Nat.pow_lt_pow_left (by decide) (by omega)
  omega

private theorem all_columns_dip (h : H1) (k : ℕ) (hk : 1 ≤ k) :
    ¬ StrictMono (fun n : ℕ => T (n+1) k) := by
  intro hmono
  exact (not_lt_of_ge (column_dip h hk).le) (hmono (show (6:ℕ) < 7 from by decide))

private theorem all_rows_dip (h : H1) (hs : H2) (n : ℕ) (hn : 1 ≤ n) :
    ¬ StrictMono (fun k : ℕ => T n (k+1)) := by
  obtain ⟨a,A,hA,hAC,hAn,hm⟩ := base_eq h hn
  have hA0 : 0 < A := by have := Nat.odd_iff.mp hA; omega
  have hM0 : 0 < T n 1 := by rw [hm]; positivity
  let R := nextPrime (2*T n 1)
  have hR : R.Prime ∧ 2*T n 1 < R := nextPrime_spec _
  obtain ⟨p,k,B,hp,hpk,hB,hBk,hBlt,hsupp,hgap⟩ :=
    hs (2*T n 1) R (by omega) hR.2 hR.1
  have hD : 2*T n 1 = 2^(a+1)*A := by rw [hm,pow_succ',Nat.mul_assoc]
  have hA_lt : A ≤ 2*T n 1 := by
    rw [hD]
    exact Nat.le_mul_of_pos_left A (by positivity)
  have hco : A.Coprime B := by
    refine Nat.coprime_of_dvd (fun q hq hqA hqB => ?_)
    exact (Nat.not_lt_of_ge ((Nat.le_of_dvd hA0 hqA).trans hA_lt))
      (hsupp q hqB hq.one_lt)
  have ht : T n k ≤ T n 1*B := by
    rw [hm]
    refine T_le_witness h hn (hp.pos.trans hpk) hA hB hco hAC hAn hBk ?_
    rw [← hD]
    exact hgap
  have hlt : T n k < T n p := by
    rw [T_prime h hn hp]
    exact ht.trans_lt (Nat.mul_lt_mul_of_pos_left hBlt hM0)
  intro hmono
  have hi : p-1 < k-1 := by have := hp.pos; omega
  have hh := hmono hi
  have hkpos : 1 ≤ k := hp.pos.trans hpk
  have hh' : T n p < T n k := by
    simpa only [Nat.sub_add_cancel hp.pos, Nat.sub_add_cancel hkpos] using hh
  exact (not_lt_of_ge hlt.le) hh'

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a367377.main := by
  intro h hs
  exact ⟨all_rows_dip h hs, all_columns_dip h,
    fun n p hn hp => T_prime h hn hp,
    fun p q hp hq i j hi hip hj hjq => T_record h hp hq hi hip hj hjq⟩

end

end OMA.R_oeis_a367377_R1

namespace OMA.R_oeis_a367377_R1_H1_R1

open OMA.S_oeis_a367377

/-- Necessity of the product decomposition for the arithmetic signed word. -/
def H1 : Prop := by
  classical
  exact
    ∀ a q n k : ℕ, Odd q → 0 < n → 0 < k →
    let events := q.divisors ∪ q.divisors.image (fun d => 2^(a+1)*d)
    let codes := events.sort.map (fun j => if j ∣ q then (1:ℤ) else -1)
    let signature := (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten
    codes = signature →
    (∃ A B : ℕ, Odd A ∧ Odd B ∧ A.Coprime B ∧
       q = A*B ∧ A < 2^(a+1) ∧ A.divisors.card = n ∧ B.divisors.card = k ∧
       ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
         (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → 2^(a+1)*A*d < e)

/-- Sufficiency of the product decomposition for the arithmetic signed word. -/
def H2 : Prop := by
  classical
  exact
    ∀ a q n k : ℕ, Odd q → 0 < n → 0 < k →
    let events := q.divisors ∪ q.divisors.image (fun d => 2^(a+1)*d)
    let codes := events.sort.map (fun j => if j ∣ q then (1:ℤ) else -1)
    let signature := (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten
    (∃ A B : ℕ, Odd A ∧ Odd B ∧ A.Coprime B ∧
       q = A*B ∧ A < 2^(a+1) ∧ A.divisors.card = n ∧ B.divisors.card = k ∧
       ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
         (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → 2^(a+1)*A*d < e) →
    codes = signature

section

private theorem odd_event (a q j : ℕ) (hj : Odd j) :
    A237048 (2^a * q) j = (if j ∣ q then 1 else 0) := by
  have hmod : j % 2 = 1 := Nat.odd_iff.mp hj
  have hdvd : j ∣ 2^a * q ↔ j ∣ q := by
    constructor
    · exact (hj.coprime_two_right.pow_right a).dvd_of_dvd_mul_left
    · exact fun h => dvd_mul_of_dvd_right h _
  simp [A237048, hmod, hdvd]

private theorem even_event (a q t : ℕ) (hq : Odd q) (ht : t ≤ 2^a * q) :
    (A237048 (2^a * q) (2*t) = 1) ↔ ∃ d, d ∣ q ∧ t = 2^a * d := by
  have hm : (2*t) % 2 = 0 := by omega
  have hf : 2*t / 2 = t := by omega
  have hv : 2*t ∣ 2^a*q-t ↔ ∃ d, d ∣ q ∧ t = 2^a*d := by
    constructor
    · rintro ⟨b, hb⟩
      have hprod : 2^a*q = t*(2*b+1) := by
        calc
          2^a*q = 2*t*b + t := by omega
          _ = t*(2*b+1) := by ring
      have ho : Odd (2*b+1) := ⟨b, rfl⟩
      have hpow : 2^a ∣ t := (ho.coprime_two_left.pow_left a).dvd_of_dvd_mul_right
        (hprod ▸ dvd_mul_right (2^a) q)
      obtain ⟨d, rfl⟩ := hpow
      refine ⟨d, ⟨2*b+1, ?_⟩, rfl⟩
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^a)
        (by simpa [Nat.mul_assoc] using hprod)
    · rintro ⟨d, ⟨b, rfl⟩, rfl⟩
      have ho : Odd b := by
        rw [Nat.odd_iff] at hq ⊢
        rw [Nat.mul_mod] at hq
        by_contra h
        have : b % 2 = 0 := by omega
        simp [this] at hq
      obtain ⟨c, rfl⟩ := ho
      refine ⟨c, ?_⟩
      have hr : 2^a * (d*(2*c+1)) = 2*(2^a*d)*c + 2^a*d := by ring
      rw [hr, Nat.add_sub_cancel]
  simp [A237048, hm, hf, hv]

private theorem row_cutoff (m j : ℕ) :
    j ≤ rowLen m ↔ j*(j+1) ≤ 2*m := by
  unfold rowLen
  have hz : 1 ≤ Nat.sqrt (8*m+1) := Nat.le_sqrt.mpr (by omega)
  have haux : j ≤ (Nat.sqrt (8*m+1)-1)/2 ↔ 2*j+1 ≤ Nat.sqrt (8*m+1) := by omega
  rw [haux, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

private theorem reflected_cutoff (m j k : ℕ) (hj : 0 < j) (hk : j*k = 2*m) :
    j ≤ rowLen m ↔ j < k := by
  rw [row_cutoff, ← hk]
  constructor
  · intro h
    exact (Nat.le_of_mul_le_mul_left h hj)
  · intro h
    exact Nat.mul_le_mul_left _ h

private theorem sorted_reflection {E : Finset ℕ} {cut : ℕ} {f : ℕ → ℕ}
    (hmem : ∀ x ∈ E, f x ∈ E)
    (hinvol : ∀ x ∈ E, f (f x) = x)
    (hcut : ∀ x ∈ E, x ≤ cut ↔ cut < f x)
    (hanti : ∀ x ∈ E, ∀ y ∈ E, x < y → f y < f x) :
    let lo := (E.filter (· ≤ cut)).sort
    E.sort = lo ++ lo.reverse.map f := by
  let lo := (E.filter (· ≤ cut)).sort
  change E.sort = lo ++ lo.reverse.map f
  have hlo : ∀ {x}, x ∈ lo ↔ x ∈ E ∧ x ≤ cut := by intro x; simp [lo]
  have hpls : lo.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hpre : (lo.reverse.map f).Pairwise (· < ·) := by
    rw [List.pairwise_map,List.pairwise_reverse]
    exact hpls.imp_of_mem (fun {x y} hx hy h =>
      hanti x (hlo.mp hx).1 y (hlo.mp hy).1 h)
  have hpfull : (lo ++ lo.reverse.map f).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hpls,hpre,?_⟩
    intro x hx y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    have hz' := hlo.mp (List.mem_reverse.mp hz)
    exact (hlo.mp hx).2.trans_lt ((hcut z hz'.1).mp hz'.2)
  have hmembership : ∀ x, x ∈ E.sort ↔ x ∈ lo ++ lo.reverse.map f := by
    intro x
    rw [Finset.mem_sort,List.mem_append]
    constructor
    · intro hx
      by_cases hc : x ≤ cut
      · exact Or.inl (hlo.mpr ⟨hx,hc⟩)
      · have hfx : f x ∈ E := hmem x hx
        have hf : f x ≤ cut := (hcut (f x) hfx).mpr (by rw [hinvol x hx]; omega)
        exact Or.inr (List.mem_map.mpr ⟨f x,List.mem_reverse.mpr (hlo.mpr ⟨hfx,hf⟩),hinvol x hx⟩)
    · rintro (hx | hx)
      · exact (hlo.mp hx).1
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
        exact hmem z (hlo.mp (List.mem_reverse.mp hz)).1
  have hp : List.Perm E.sort (lo ++ lo.reverse.map f) :=
    (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) (hpfull.imp Nat.ne_of_lt)).mpr hmembership
  exact hp.eq_of_pairwise' (Finset.pairwise_sort _ _) (hpfull.imp Nat.le_of_lt)

private theorem divisor_event_pair {a q i : ℕ} (hq : Odd q)
    (hi : i ∣ q ∨ ∃ d, d ∣ q ∧ i = 2^(a+1)*d) :
    let m := 2^a*q
    let j := 2*m/i
    0 < i ∧ 0 < j ∧ i*j = 2*m ∧
      (j ∣ q ∨ ∃ d, d ∣ q ∧ j = 2^(a+1)*d) ∧
      (i ∣ q ↔ ¬ j ∣ q) := by
  let m := 2^a*q
  let C := 2^(a+1)
  have hq0 : 0 < q := by have := Nat.odd_iff.mp hq; omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hmC : 2*m = C*q := by dsimp [m,C]; rw [pow_succ',Nat.mul_assoc]
  have hC2 : 2 ∣ C := by dsimp [C]; rw [pow_succ']; exact dvd_mul_right _ _
  have hs (d : ℕ) (hd : d ∣ q) :
      0 < d ∧ 0 < q/d ∧ q/d ∣ q ∧ q/d*d = q := by
    have hd0 := Nat.pos_of_dvd_of_pos hd hq0
    have hqdiv := Nat.div_mul_cancel hd
    exact ⟨hd0,Nat.div_pos (Nat.le_of_dvd hq0 hd) hd0,⟨d,hqdiv.symm⟩,hqdiv⟩
  have hnot (d : ℕ) : ¬ C*d ∣ q := fun hd =>
    hq.not_two_dvd_nat (dvd_trans (dvd_mul_of_dvd_left hC2 d) hd)
  change 0 < i ∧ 0 < 2*m/i ∧ i*(2*m/i) = 2*m ∧
    ((2*m/i) ∣ q ∨ ∃ d, d ∣ q ∧ 2*m/i = C*d) ∧
    (i ∣ q ↔ ¬ (2*m/i) ∣ q)
  rcases hi with hi | ⟨d,hd,rfl⟩
  · obtain ⟨hi0,hr0,hr,hri⟩ := hs i hi
    have hh : 2*m = (C*(q/i))*i := by rw [hmC,Nat.mul_assoc,hri]
    rw [Nat.div_eq_of_eq_mul_left hi0 hh]
    refine ⟨hi0,Nat.mul_pos hC hr0,?_,Or.inr ⟨q/i,hr,rfl⟩,?_⟩
    · rw [hh,Nat.mul_comm i]
    · constructor
      · intro _; exact hnot _
      · intro _; exact hi
  · obtain ⟨hd0,hr0,hr,hrd⟩ := hs d hd
    have hi0 : 0 < C*d := Nat.mul_pos hC hd0
    have hh : 2*m = (q/d)*(C*d) := calc
      2*m = C*q := hmC
      _ = C*((q/d)*d) := congrArg (C*·) hrd.symm
      _ = (q/d)*(C*d) := by ring
    rw [Nat.div_eq_of_eq_mul_left hi0 hh]
    refine ⟨hi0,hr0,?_,Or.inl hr,?_⟩
    · rw [hh,Nat.mul_comm (C*d)]
    · constructor
      · intro hh; exact False.elim (hnot _ hh)
      · intro hh; exact False.elim (hh hr)

open Classical in
private theorem full_sort_arithmetic {a q : ℕ} (hq : Odd q) :
    let m := 2^a*q
    let codes := ((List.range (rowLen m)).map (fun j =>
      if j+1 ∣ q then 1 else if ∃ d, d ∣ q ∧ j+1 = 2^(a+1)*d then -1 else (0:ℤ))).filter (· ≠ 0)
    ((q.divisors ∪ q.divisors.image (fun d => 2^(a+1)*d)).sort).map
      (fun j => if j ∣ q then (1:ℤ) else -1) =
      codes ++ codes.reverse.map (- ·) := by
  let m := 2^a*q
  let cut := rowLen m
  let E := q.divisors ∪ q.divisors.image (fun d => 2^(a+1)*d)
  let f := fun i : ℕ => 2*m/i
  let S := fun j : ℕ => if j ∣ q then (1:ℤ) else -1
  let I := fun j : ℕ => if j ∣ q then (1:ℤ)
    else if ∃ d, d ∣ q ∧ j = 2^(a+1)*d then -1 else 0
  let codes := ((List.range cut).map (fun j => I (j+1))).filter (· ≠ 0)
  change E.sort.map S = codes ++ codes.reverse.map (- ·)
  have hq0 : 0 < q := by have := Nat.odd_iff.mp hq; omega
  have hE (j : ℕ) : j ∈ E ↔ j ∣ q ∨ ∃ d, d ∣ q ∧ j = 2^(a+1)*d := by
    simp only [E,Finset.mem_union,Finset.mem_image,Nat.mem_divisors]
    constructor
    · rintro (⟨hj,_⟩ | ⟨d,⟨hd,_⟩,hj⟩)
      · exact Or.inl hj
      · exact Or.inr ⟨d,hd,hj.symm⟩
    · rintro (hj | ⟨d,hd,hj⟩)
      · exact Or.inl ⟨hj,hq0.ne'⟩
      · exact Or.inr ⟨d,⟨hd,hq0.ne'⟩,hj.symm⟩
  have hev (i : ℕ) (hi : i ∈ E) := divisor_event_pair hq ((hE i).mp hi)
  have hfe (i : ℕ) (hi : i ∈ E) : f i ∈ E := (hE _).mpr (hev i hi).2.2.2.1
  have hfi (i : ℕ) (hi : i ∈ E) : f (f i) = i := by
    have hi' := hev i hi
    dsimp only [f]
    exact Nat.div_eq_of_eq_mul_left hi'.2.1 hi'.2.2.1.symm
  have hcut (i : ℕ) (hi : i ∈ E) : i ≤ cut ↔ cut < f i := by
    have hi' := hev i hi
    have hb := reflected_cutoff m i (f i) hi'.1 hi'.2.2.1
    have hfb := reflected_cutoff m (f i) i hi'.2.1 (by rw [Nat.mul_comm]; exact hi'.2.2.1)
    have hne : i ≠ f i := by
      intro h
      have h' := hi'.2.2.2.2
      change i ∣ q ↔ ¬ f i ∣ q at h'
      rw [← h] at h'
      by_cases hd : i ∣ q
      · exact h'.mp hd hd
      · exact hd (h'.mpr hd)
    constructor
    · intro h
      have hh := hb.mp h
      exact lt_of_not_ge (fun h' => (not_lt_of_ge hh.le) (hfb.mp h'))
    · intro h
      have hn : ¬ f i ≤ rowLen m := by omega
      exact hb.mpr (lt_of_le_of_ne (le_of_not_gt (fun hh => hn (hfb.mpr hh))) hne)
  have hanti (i : ℕ) (hi : i ∈ E) (j : ℕ) (hj : j ∈ E) (hij : i < j) : f j < f i := by
    by_contra h
    have h₁ := hev i hi
    have h₂ := hev j hj
    have hle : f i ≤ f j := by omega
    have hlt : i*f i < j*f j :=
      (Nat.mul_lt_mul_of_pos_right hij h₁.2.1).trans_le (Nat.mul_le_mul_left _ hle)
    exact (Nat.not_lt_of_ge (h₂.2.2.1.trans h₁.2.2.1.symm).le) hlt
  have hneg (i : ℕ) (hi : i ∈ E) : S (f i) = -S i := by
    have he := (hev i hi).2.2.2.2
    change (i ∣ q ↔ ¬ f i ∣ q) at he
    by_cases hd : i ∣ q
    · simp [S,hd,he.mp hd]
    · have hf : f i ∣ q := by
        by_contra hh
        exact hd (he.mpr hh)
      simp [S,hd,hf]
  let lo := (E.filter (· ≤ cut)).sort
  have hmembership : ∀ i : ℕ, i ∈ lo ↔ i ∈ E ∧ i ≤ cut := by intro i; simp [lo]
  let raw := (List.range cut).map Nat.succ
  let low := raw.filter (fun i => decide (i ∈ E))
  have hloEq : low = lo := by
    have hls : low.Pairwise (· < ·) := by
      unfold low raw
      have hraw := List.pairwise_lt_range (n := cut)
      exact (List.pairwise_map.mpr (hraw.imp (fun h => Nat.succ_lt_succ h))).filter _
    have hperm : List.Perm low lo := by
      apply (List.perm_ext_iff_of_nodup (hls.imp Nat.ne_of_lt) (Finset.sort_nodup _ _)).mpr
      intro i
      rw [hmembership]
      simp only [low,raw,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
      constructor
      · rintro ⟨⟨j,hj,rfl⟩,hi⟩
        exact ⟨hi,hj⟩
      · rintro ⟨hi,hu⟩
        have hi0 := (hev i hi).1
        exact ⟨⟨i-1,by omega,by omega⟩,hi⟩
    exact hperm.eq_of_pairwise' (hls.imp Nat.le_of_lt) (Finset.pairwise_sort _ _)
  have hI : ∀ i : ℕ, I i ≠ 0 ↔ i ∈ E := by
    intro i
    rw [hE]
    dsimp only [I]
    by_cases h : i ∣ q <;> by_cases h' : ∃ d, d ∣ q ∧ i = 2^(a+1)*d <;> simp [h,h']
  have hcode : codes = lo.map S := by
    have hmap : (List.range cut).map (fun j => I (j+1)) = raw.map I := by
      rw [List.map_map]
      rfl
    dsimp only [codes]
    rw [hmap,List.filter_map,← hloEq]
    unfold low
    have hc : ((fun x : ℤ => decide (x ≠ 0)) ∘ I) =
        fun i => decide (i ∈ E) := by
      funext i
      apply Bool.eq_iff_iff.mpr
      simpa only [Function.comp_apply,decide_eq_true_eq] using hI i
    rw [hc]
    apply List.map_congr_left
    intro i hi
    have hie : i ∈ E := of_decide_eq_true (List.mem_filter.mp hi).2
    rcases (hE i).mp hie with h | h
    · simp [I,S,h]
    · by_cases hd : i ∣ q <;> simp [I,S,hd,h]
  rw [sorted_reflection hfe hfi hcut hanti,List.map_append,hcode,← List.map_reverse]
  congr 1
  simp only [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact hneg x ((hmembership x).mp (List.mem_reverse.mp hx)).1

private theorem target_pad {n k : ℕ} (hk : 0 < k) :
    target n k ++ [0] = (List.replicate k (unimodal n ++ [0])).flatten := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  clear hk
  induction k with
  | zero => simp [target,List.intercalate]
  | succ k ih =>
    unfold target at ih ⊢
    conv_lhs => rw [List.replicate_succ, List.replicate_succ, List.intercalate_cons_cons]
    rw [List.append_assoc, ← List.replicate_succ, List.append_assoc, ih]
    conv_rhs => rw [List.replicate_succ,List.flatten_cons,List.append_assoc]

private theorem zip_append_zero (x y : List ℤ) :
    let block := x ++ [0]
    List.zipWith (· - ·) (block ++ y) (0 :: (block ++ y)) =
      List.zipWith (· - ·) block (0 :: block) ++ List.zipWith (· - ·) y (0 :: y) := by
  dsimp only
  have hp : (0 : ℤ) :: ((x ++ [0]) ++ y) = (0 :: x) ++ (0 :: y) := by simp
  rw [hp,List.zipWith_append (by simp : (x ++ [(0:ℤ)]).length = (0::x).length)]
  congr 1
  have he : 0 :: (x ++ [0]) = (0 :: x) ++ [0] := by rfl
  have hh := List.zipWith_append (f := (· - ·))
    (l₁ := x ++ [(0:ℤ)]) (l₁' := ([]:List ℤ)) (l₂ := 0 :: x) (l₂' := [0])
    (by simp)
  simpa only [List.append_nil,List.zipWith_nil_left,← he] using hh.symm

private theorem signed_copies (x : List ℤ) (k : ℕ) :
    let word := (List.replicate k (x ++ [0])).flatten
    List.zipWith (· - ·) word (0 :: word) =
      (List.replicate k (List.zipWith (· - ·) (x ++ [0]) (0 :: (x ++ [0])))).flatten := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ,List.flatten_cons]
    rw [zip_append_zero,ih]

private theorem one_block_value {n : ℕ} (hn : 0 < n) :
    ∀ i : ℕ, ∀ hi : i < (unimodal n ++ [0]).length,
      (unimodal n ++ [0])[i] = if i < n then (i:ℤ)+1 else (2*n:ℤ)-1-i := by
  intro i hi
  have hlen : (unimodal n).length = n+(n-1) := by simp [unimodal]
  have hil : i < 2*n := by simpa [hlen,show n+(n-1)+1=2*n by omega] using hi
  let left := (List.range n).map (fun j : ℕ => (j:ℤ)+1)
  let right := (List.range (n-1)).reverse.map (fun j : ℕ => (j:ℤ)+1)
  have hshape : unimodal n = left++right := by
    unfold unimodal left right
    simp only [List.bind_eq_flatMap]
    have hc (s : List ℕ) : s.flatMap (fun a : ℕ => (pure (a:ℤ) : List ℤ)) =
        s.map (fun a : ℕ => (a:ℤ)) := List.flatMap_pure_eq_map (fun a : ℕ => (a:ℤ)) s
    simp only [hc,List.map_map,Function.comp_def]
  generalize heq : unimodal n = wl at hi ⊢
  have heq' : wl = left ++ right := heq.symm.trans hshape
  subst wl
  simp only [hshape] at hi ⊢
  have hl : left.length = n := by simp [left]
  have hr : right.length = n-1 := by simp [right]
  have hs : (left++right).length = n+(n-1) := by simp [hl,hr]
  by_cases hin : i < n
  · rw [if_pos hin, List.getElem_append_left (by omega : i < (left++right).length),
      List.getElem_append_left (by omega : i < left.length)]
    simp only [left,List.getElem_map,List.getElem_range]
  · rw [if_neg hin]
    by_cases hinner : i < (left++right).length
    · rw [List.getElem_append_left hinner,List.getElem_append_right (by omega : left.length ≤ i)]
      simp only [hl,right,List.getElem_map,List.getElem_reverse,List.getElem_range,List.length_range]
      omega
    · rw [List.getElem_append_right (by omega : (left++right).length ≤ i)]
      have hzero : i - (left++right).length = 0 := by omega
      simp only [hzero,List.getElem_cons_zero]
      omega

private theorem one_block_signature {n : ℕ} (hn : 0 < n) :
    let word := unimodal n ++ [0]
    List.zipWith (· - ·) word (0 :: word) =
      List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ) := by
  dsimp only
  let w := unimodal n ++ [0]
  have hw : w.length = 2*n := by dsimp [w,unimodal]; simp; omega
  change List.zipWith (· - ·) w (0 :: w) = _
  apply List.ext_getElem
  · simp [List.length_zipWith, hw, two_mul]
  · intro i hi₁ hi₂
    have hi : i < w.length := List.lt_length_left_of_zipWith hi₁
    rw [List.getElem_zipWith]
    have he := one_block_value hn i hi
    change w[i] = _ at he
    simp only [List.getElem_append,List.length_replicate,List.getElem_replicate]
    cases i with
    | zero => simp [he,hn]
    | succ i =>
      have hi' : i < w.length := by omega
      have hval := one_block_value hn i hi'
      change w[i] = _ at hval
      simp only [List.getElem_cons_succ,he,hval]
      split <;> split <;> omega

private theorem target_signature {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    let word := target n k ++ [0]
    List.zipWith (· - ·) word (0 :: word) =
      (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten := by
  dsimp only
  rw [target_pad hk, signed_copies]
  rw [one_block_signature hn]

private theorem delta_destutter (l : List ℤ) (a : ℤ) :
    let word := l.destutter' (· ≠ ·) a
    List.zipWith (· - ·) word.tail word =
      (List.zipWith (· - ·) l (a :: l)).filter (· ≠ 0) := by
  have headForm : ∀ (ll : List ℤ) (b : ℤ), ∃ rest, ll.destutter' (· ≠ ·) b = b :: rest := by
    intro ll
    induction ll with
    | nil => intro b; exact ⟨[],rfl⟩
    | cons c cs ih =>
      intro b
      by_cases h : b = c
      · subst c
        simpa [List.destutter'_cons] using ih b
      · exact ⟨_, List.destutter'_cons_pos _ h⟩
  induction l generalizing a with
  | nil => simp
  | cons b tail ih =>
    dsimp only
    by_cases h : a = b
    · subst b
      simpa [List.destutter'_cons] using ih a
    · have hd : b-a ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      have hs := ih b
      obtain ⟨rest,hrest⟩ := headForm tail b
      rw [List.destutter'_cons_pos _ h, hrest]
      rw [hrest] at hs
      simp [List.zipWith_cons_cons, hd]
      simpa using hs

private theorem step_width (m j : ℕ) :
    W m (j+1) = W m j + (-1:ℤ)^(j+2)*A237048 m (j+1) := by
  unfold W
  rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ j + 1)]

private theorem signed_event_odd (a q j : ℕ) (hj : Odd (j+1)) :
    W (2^a*q) (j+1) - W (2^a*q) j = if j+1 ∣ q then 1 else 0 := by
  have hsign : (-1:ℤ)^(j+2) = 1 := by
    obtain ⟨b,hb⟩ := hj
    rw [show j+2 = 2*(b+1) by omega, pow_mul]
    simp
  rw [step_width, hsign, one_mul, add_sub_cancel_left, odd_event _ _ _ hj]

private theorem signed_event_even (a q t : ℕ) (hq : Odd q) (ht : 0 < t) (htq : t ≤ 2^a*q) :
    (W (2^a*q) (2*t) - W (2^a*q) (2*t-1) = -1) ↔ ∃ d, d ∣ q ∧ t = 2^a*d := by
  have hsucc : 2*t-1+1 = 2*t := by omega
  have hsign : (-1:ℤ)^(2*t-1+2) = -1 := by
    rw [show 2*t-1+2 = 2*t+1 by omega, pow_succ, pow_mul]
    simp
  have hw := step_width (2^a*q) (2*t-1)
  rw [hsign, hsucc] at hw
  rw [hw, add_sub_cancel_left, neg_one_mul, neg_eq_iff_eq_neg, neg_neg]
  exact even_event a q t hq htq

private theorem first_half_codes (m : ℕ) :
    let l := (widths m).destutter' (· ≠ ·) 0
    List.zipWith (· - ·) l.tail l =
      ((List.range (rowLen m)).map (fun j => W m (j+1) - W m j)).filter (· ≠ 0) := by
  dsimp only
  rw [delta_destutter]
  congr 1
  unfold widths
  have hmap : ∀ n : ℕ,
      List.zipWith (· - ·) ((List.range n).map (fun j => W m (j+1)))
        (W m 0 :: (List.range n).map (fun j => W m (j+1))) =
      (List.range n).map (fun j => W m (j+1)-W m j) := by
    intro n
    have hzip : ∀ (n s : ℕ),
        List.zipWith (· - ·) ((List.range n).map (fun j => W m (s+j+1)))
          (W m s :: (List.range n).map (fun j => W m (s+j+1))) =
        (List.range n).map (fun j => W m (s+j+1)-W m (s+j)) := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        simp only [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero,
          List.zipWith_cons_cons,List.cons.injEq,true_and]
        have hfun : ((fun j => W m (s+j+1)) ∘ Nat.succ) =
            (fun j => W m (s+1+j+1)) := by
          ext j
          change W m (s+j.succ+1) = W m (s+1+j+1)
          congr 1
          omega
        have hdiff : ((fun j => W m (s+j+1)-W m (s+j)) ∘ Nat.succ) =
            (fun j => W m (s+1+j+1)-W m (s+1+j)) := by
          ext j
          change W m (s+j.succ+1)-W m (s+j.succ) =
            W m (s+1+j+1)-W m (s+1+j)
          congr 2 <;> omega
        rw [hfun,hdiff]
        exact ih (s+1)
    simpa using hzip n 0
  have hz : W m 0 = 0 := by simp [W]
  rw [hz] at hmap
  exact hmap _

private theorem power_two_odd {m : ℕ} (hm : 0 < m) :
    ∃ a q : ℕ, Odd q ∧ m = 2^a*q := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hodd : Odd m
    · exact ⟨0,m,hodd,by simp⟩
    · have hmod : m%2=0 := by rw [Nat.odd_iff] at hodd; omega
      have hfac : m = 2*(m/2) := by omega
      obtain ⟨a,q,hq,hr⟩ := ih (m/2) (by omega) (by omega)
      refine ⟨a+1,q,hq,?_⟩
      rw [pow_succ',Nat.mul_assoc,← hr,← hfac]

private theorem delta_reverse (l : List ℤ) :
    List.zipWith (· - ·) l.reverse.tail l.reverse =
      (List.zipWith (· - ·) l.tail l).reverse.map (- ·) := by
  apply List.ext_getElem
  · simp [List.length_zipWith, min_eq_left (Nat.sub_le _ _)]
  · intro i hi₁ hi₂
    have hib : i < l.length-1 := by
      simpa [List.length_zipWith, min_eq_left (Nat.sub_le _ _)] using hi₁
    simp only [List.getElem_zipWith,List.getElem_tail,List.getElem_map,List.getElem_reverse,
      List.length_zipWith,List.length_tail,min_eq_left (Nat.sub_le _ _)]
    have ha : l.length - 1 - (i+1) = l.length - 1 - 1 - i := by omega
    have hb : l.length - 1 - i = l.length - 1 - 1 - i + 1 := by omega
    simp only [ha,hb]
    ring

private theorem delta_reflect (l : List ℤ) (hne : l ≠ []) :
    let word := l ++ l.reverse.tail
    List.zipWith (· - ·) word.tail word =
      List.zipWith (· - ·) l.tail l ++
        ((List.zipWith (· - ·) l.tail l).reverse.map (- ·)) := by
  dsimp only
  have hdrop := List.dropLast_append_getLast hne
  have hlrev : l.getLast hne :: l.reverse.tail = l.reverse := by
    simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append,List.tail_reverse]
      using congrArg List.reverse hdrop
  have ht : (l ++ l.reverse.tail).tail = l.tail ++ l.reverse.tail := by
    cases l with
    | nil => contradiction
    | cons a rest => rfl
  have hlen : l.tail.length = l.dropLast.length := by simp
  have hcut : List.zipWith (· - ·) l.tail l.dropLast = List.zipWith (· - ·) l.tail l := by
    have hz := List.zipWith_append
      (f := (· - ·)) (l₁ := l.tail) (l₁' := ([] : List ℤ))
      (l₂ := l.dropLast) (l₂' := [l.getLast hne]) hlen
    simpa [hdrop] using hz.symm
  have hr : l ++ l.reverse.tail = l.dropLast ++ l.reverse := by
    have hh := congrArg (fun x => x ++ l.reverse.tail) hdrop
    simpa only [List.append_assoc,List.singleton_append,hlrev] using hh.symm
  rw [ht,hr,List.zipWith_append hlen,hcut,delta_reverse]


private theorem delta_inj_init (a : ℤ) (l r : List ℤ)
    (h : List.zipWith (· - ·) l (a :: l) = List.zipWith (· - ·) r (a :: r)) :
    l = r := by
  induction l generalizing a r with
  | nil => cases r <;> simp_all
  | cons b l ih =>
    cases r with
    | nil => simp at h
    | cons c r =>
      simp only [List.zipWith_cons_cons,List.cons.injEq] at h
      have he : b = c := by linarith [h.1]
      subst c
      exact congrArg (List.cons b) (ih b r h.2)

private theorem padded_pattern {m : ℕ} (hm : 0 < m) :
    let l := (widths m).destutter' (· ≠ ·) 0
    0 :: (pattern m ++ [0]) = l ++ l.reverse.tail := by
  dsimp only
  have hlen : 0 < rowLen m := (row_cutoff m 1).mpr (by omega)
  have h₁ : W m 1 = 1 := by simp [W,A237048]
  have hhead : (widths m)[0]? = some 1 := by simp [widths,hlen,h₁]
  obtain ⟨rest,hr⟩ : ∃ rest, widths m = 1 :: rest := by
    cases hw : widths m with
    | nil => simp [hw] at hhead
    | cons h xs =>
      simp only [hw,List.getElem?_cons_zero,Option.some.injEq] at hhead
      exact ⟨xs,by simp [hhead]⟩
  let c := (widths m).destutter (· ≠ ·)
  have hcn : c ≠ [] := by
    unfold c
    rw [hr,List.destutter_cons']
    exact List.destutter'_ne_nil _ _
  have hex : (widths m).destutter' (· ≠ ·) 0 = 0 :: c := by
    unfold c
    rw [hr,List.destutter'_cons_pos _ (by decide : (0:ℤ) ≠ 1),← List.destutter_cons']
  rw [hex]
  change 0 :: ((c ++ c.reverse.tail) ++ [0]) =
    (0 :: c) ++ (0 :: c).reverse.tail
  have hcr : c.reverse ≠ [] := by simpa
  rw [List.reverse_cons,List.tail_append_singleton_of_ne_nil hcr]
  simp [List.append_assoc]

private theorem padded_pattern_codes {m : ℕ} (hm : 0 < m) :
    let codes := ((List.range (rowLen m)).map
      (fun j => W m (j+1)-W m j)).filter (· ≠ 0)
    List.zipWith (· - ·) (pattern m ++ [0]) (0 :: (pattern m ++ [0])) =
      codes ++ codes.reverse.map (- ·) := by
  dsimp only
  let l := (widths m).destutter' (· ≠ ·) 0
  have hp : 0 :: (pattern m ++ [0]) = l ++ l.reverse.tail := padded_pattern hm
  have hne : l ≠ [] := by exact List.destutter'_ne_nil _ _
  have hfull := delta_reflect l hne
  dsimp only at hfull
  rw [← hp] at hfull
  have hhalf := first_half_codes m
  change List.zipWith (· - ·) l.tail l = _ at hhalf
  rw [hhalf] at hfull
  exact hfull

open Classical in
private theorem signed_event_eval {a q j : ℕ} (hq : Odd q)
    (hj : j+1 ≤ rowLen (2^a*q)) :
    W (2^a*q) (j+1)-W (2^a*q) j =
      if j+1 ∣ q then 1 else if ∃ d, d ∣ q ∧ j+1 = 2^(a+1)*d then -1 else 0 := by
  by_cases ho : Odd (j+1)
  · have hf : ¬ ∃ d, d ∣ q ∧ j+1 = 2^(a+1)*d := by
      rintro ⟨d,hd,hf⟩
      apply ho.not_two_dvd_nat
      rw [hf,pow_succ',Nat.mul_assoc]
      exact dvd_mul_right _ _
    simpa [if_neg hf] using signed_event_odd a q j ho
  · have he : ∃ t : ℕ, j+1 = 2*t := by
      refine ⟨(j+1)/2,?_⟩
      rw [Nat.odd_iff] at ho
      omega
    obtain ⟨h,hj2⟩ := he
    have hh : 0 < h := by omega
    have hqbound : h ≤ 2^a*q := by
      have hprod := (row_cutoff _ _).mp hj
      have hle : j+1 ≤ (j+1)*(j+1+1) := Nat.le_mul_of_pos_right _ (by omega)
      have hlow := hle.trans hprod
      omega
    have hf : ¬ j+1 ∣ q := by
      intro hd
      apply hq.not_two_dvd_nat
      exact dvd_trans ⟨h,hj2⟩ hd
    have hevent : (∃ d, d ∣ q ∧ j+1 = 2^(a+1)*d) ↔
        ∃ d, d ∣ q ∧ h = 2^a*d := by
      simp only [hj2,pow_succ',Nat.mul_assoc]
      constructor
      · rintro ⟨d,hd,hd'⟩
        exact ⟨d,hd,Nat.eq_of_mul_eq_mul_left (by decide) hd'⟩
      · rintro ⟨d,hd,rfl⟩
        exact ⟨d,hd,rfl⟩
    rw [if_neg hf,hevent]
    have hstep := signed_event_even a q h hq hh hqbound
    rw [← hj2, Nat.add_sub_cancel] at hstep
    by_cases hv : ∃ d, d ∣ q ∧ h = 2^a*d
    · rw [if_pos hv]; exact hstep.mpr hv
    · rw [if_neg hv]
      have hsign : (-1:ℤ)^(j+2) = -1 := by rw [show j+2 = 2*h+1 by omega,pow_succ,pow_mul]; simp
      rw [step_width,hsign,add_sub_cancel_left,neg_one_mul]
      unfold A237048
      have hm : (j+1) % 2 ≠ 1 := by omega
      rw [if_neg hm]
      split
      · exfalso
        apply hv
        apply hstep.mp
        rw [step_width,hsign,add_sub_cancel_left,neg_one_mul,A237048,if_neg hm]
        simp_all
      · simp

open Classical in
private theorem coded_arithmetic {a q : ℕ} (hq : Odd q) :
    let m := 2^a*q
    let codes := ((List.range (rowLen m)).map (fun j =>
      if j+1 ∣ q then 1 else if ∃ d, d ∣ q ∧ j+1 = 2^(a+1)*d then -1 else (0:ℤ))).filter (· ≠ 0)
    List.zipWith (· - ·) (pattern m ++ [0]) (0 :: (pattern m ++ [0])) =
      codes ++ codes.reverse.map (- ·) := by
  let m := 2^a*q
  have hq0 : 0 < q := by have := Nat.odd_iff.mp hq; omega
  have hm : 0 < m := by dsimp only [m]; positivity
  have hc : ((List.range (rowLen m)).map (fun j => W m (j+1)-W m j)) =
      (List.range (rowLen m)).map (fun j =>
        if j+1 ∣ q then 1 else if ∃ d, d ∣ q ∧ j+1 = 2^(a+1)*d then -1 else (0:ℤ)) := by
    apply List.map_congr_left
    intro j hj
    have hj' := List.mem_range.mp hj
    exact signed_event_eval hq hj'
  have hh := padded_pattern_codes hm
  dsimp only at hh ⊢
  rw [hc] at hh
  exact hh


theorem main : H1 → H2 → OMA.R_oeis_a367377_R1.H1 := by
  classical
  intro necessity sufficiency n k m hn hk hm
  constructor
  · intro hpattern
    obtain ⟨a,q,hq,rfl⟩ := power_two_odd hm
    have hcodes := (coded_arithmetic (a := a) hq).trans (full_sort_arithmetic (a := a) hq).symm
    rw [hpattern, target_signature hn hk] at hcodes
    obtain ⟨A,B,hA,hB,hco,hqAB,hAC,hAn,hBk,hgap⟩ :=
      necessity a q n k hq hn hk hcodes.symm
    refine ⟨a,A,B,hA,hB,hco,?_,hAC,hAn,hBk,hgap⟩
    rw [hqAB,Nat.mul_assoc]
  · rintro ⟨a,A,B,hA,hB,hco,rfl,hAC,hAn,hBk,hgap⟩
    have hq : Odd (A*B) := hA.mul hB
    have hcodes := (coded_arithmetic (a := a) hq).trans (full_sort_arithmetic (a := a) hq).symm
    have hword := sufficiency a (A*B) n k hq hn hk
      ⟨A,B,hA,hB,hco,rfl,hAC,hAn,hBk,hgap⟩
    rw [Nat.mul_assoc]
    exact List.append_cancel_right (delta_inj_init 0 _ _ (hcodes.trans (hword.trans (target_signature hn hk).symm)))

end

end OMA.R_oeis_a367377_R1_H1_R1

namespace A367377

theorem all_gaps_of_consecutive {B D : ℕ}
    (hgap : ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
      (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → D*d < e) :
    ∀ d e : ℕ, d ∣ B → e ∣ B → d < e → D*d < e := by
  intro d e hd he hlt
  have hex : ∃ f : ℕ, f ∣ B ∧ d < f := ⟨e,he,hlt⟩
  have hmin := Nat.find_spec hex
  have hlow : Nat.find hex ≤ e := Nat.find_min' hex ⟨he,hlt⟩
  refine (hgap d (Nat.find hex) hd hmin.1 hmin.2 ?_).trans_le hlow
  intro c hc hbetween
  exact (not_lt_of_ge (Nat.find_min' hex ⟨hc,hbetween.1⟩)) hbetween.2


theorem sort_blocks_sufficient {a A B n k : ℕ}
    (hA : Odd A) (hB : Odd B) (hAC : A < 2^(a+1))
    (hAn : A.divisors.card = n) (hBk : B.divisors.card = k)
    (hgap : ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
      (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → 2^(a+1)*A*d < e) :
    let q := A*B
    let events := q.divisors ∪ q.divisors.image (fun d => 2^(a+1)*d)
    events.sort.map (fun j => if j ∣ q then (1:ℤ) else -1) =
      (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten := by
  let q := A*B
  let C := 2^(a+1)
  let f := fun (j : ℕ) => if j ∣ q then (1:ℤ) else -1
  let E := q.divisors ∪ q.divisors.image (fun d => C*d)
  let au := A.divisors.sort
  let bu := B.divisors.sort
  let up := fun b : ℕ => au.map (fun d => d*b)
  let down := fun b : ℕ => au.map (fun d => C*(d*b))
  let block := fun b : ℕ => up b ++ down b
  let word := bu.flatMap block
  have ha : 0 < A := by have := Nat.odd_iff.mp hA; omega
  have hb : 0 < B := by have := Nat.odd_iff.mp hB; omega
  have hC : 0 < C := ha.trans hAC
  have hq0 : 0 < q := Nat.mul_pos ha hb
  have hq : Odd q := hA.mul hB
  have hs : ∀ d, d ∈ au ↔ d ∣ A := by
    intro d
    simp only [au,Finset.mem_sort,Nat.mem_divisors]
    exact ⟨And.left,fun h => ⟨h,ha.ne'⟩⟩
  have ht : ∀ d, d ∈ bu ↔ d ∣ B := by
    intro d
    simp only [bu,Finset.mem_sort,Nat.mem_divisors]
    exact ⟨And.left,fun h => ⟨h,hb.ne'⟩⟩
  have hE (j : ℕ) : j ∈ E ↔ j ∣ q ∨ ∃ d, d ∣ q ∧ j = C*d := by
    simp only [E,Finset.mem_union,Finset.mem_image,Nat.mem_divisors]
    constructor
    · rintro (⟨hj,_⟩ | ⟨d,⟨hd,_⟩,hj⟩)
      · exact Or.inl hj
      · exact Or.inr ⟨d,hd,hj.symm⟩
    · rintro (hj | ⟨d,hd,hj⟩)
      · exact Or.inl ⟨hj,hq0.ne'⟩
      · exact Or.inr ⟨d,⟨hd,hq0.ne'⟩,hj.symm⟩
  have hblock (b : ℕ) (hd : b ∈ bu) :
      ∀ i, i ∈ block b → b ≤ i ∧ i ≤ C*A*b := by
    have hb0 := Nat.pos_of_dvd_of_pos ((ht b).mp hd) hb
    intro i hi
    simp only [block,up,down,List.mem_append,List.mem_map] at hi
    rcases hi with ⟨d,hd',rfl⟩ | ⟨d,hd',rfl⟩
    · have hda := (hs d).mp hd'
      exact ⟨Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos hda ha),
        Nat.mul_le_mul_right _ ((Nat.le_of_dvd ha hda).trans (Nat.le_mul_of_pos_left _ hC))⟩
    · have hda := (hs d).mp hd'
      refine ⟨(Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos hda ha)).trans
        (Nat.le_mul_of_pos_left _ hC),?_⟩
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd ha hda))
  have hpair (b : ℕ) (hbm : b ∈ bu) : (block b).Pairwise (· < ·) := by
    have hb0 := Nat.pos_of_dvd_of_pos ((ht b).mp hbm) hb
    have hP : au.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    unfold block up down
    rw [List.pairwise_append,List.pairwise_map,List.pairwise_map]
    refine ⟨hP.imp (fun h => Nat.mul_lt_mul_of_pos_right h hb0),
      hP.imp (fun h => Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right h hb0) hC),?_⟩
    intro x hx y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    have hda := Nat.pos_of_dvd_of_pos ((hs d).mp hd) ha
    have hule := Nat.le_of_dvd ha ((hs u).mp hu)
    exact (Nat.mul_lt_mul_of_pos_right (hule.trans_lt hAC) hb0).trans_le
      (Nat.mul_le_mul_left C (Nat.le_mul_of_pos_left b hda))
  have hsort : word.Pairwise (· < ·) := by
    unfold word
    rw [List.pairwise_flatMap]
    refine ⟨hpair,?_⟩
    have hp : bu.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    refine hp.imp_of_mem (fun {b c} hb' hc' hbc i hi j hj => ?_)
    have hg := all_gaps_of_consecutive hgap b c ((ht b).mp hb') ((ht c).mp hc') hbc
    exact ((hblock b hb' i hi).2.trans_lt hg).trans_le (hblock c hc' j hj).1
  have hmem (i : ℕ) : i ∈ word ↔ i ∈ E := by
    simp only [word,List.mem_flatMap,block,up,down,List.mem_append,List.mem_map,ht,hs,hE]
    constructor
    · rintro ⟨b,hb,⟨d,hd,rfl⟩ | ⟨d,hd,rfl⟩⟩
      · exact Or.inl (Nat.mul_dvd_mul hd hb)
      · exact Or.inr ⟨d*b,Nat.mul_dvd_mul hd hb,rfl⟩
    · rintro (hi | ⟨e,he,rfl⟩)
      · obtain ⟨d,b,hd,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hi
        exact ⟨b,hb,Or.inl ⟨d,hd,rfl⟩⟩
      · obtain ⟨d,b,hd,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul he
        exact ⟨b,hb,Or.inr ⟨d,hd,rfl⟩⟩
  have hw : word = E.sort := by
    have hp : List.Perm word E.sort :=
      (List.perm_ext_iff_of_nodup (hsort.imp Nat.ne_of_lt) (Finset.sort_nodup _ _)).mpr
        (fun i => (hmem i).trans (Finset.mem_sort _).symm)
    exact hp.eq_of_pairwise' (hsort.imp Nat.le_of_lt) (Finset.pairwise_sort _ _)
  have hsigned (b : ℕ) (hb : b ∈ bu) :
      (block b).map f = List.replicate n 1 ++ List.replicate n (-1) := by
    unfold block up down
    rw [List.map_append,List.map_map,List.map_map]
    have hplus : au.map (f ∘ fun d => d*b) = au.map (fun _ => 1) := by
      apply List.map_congr_left
      intro d hd
      have hdvd : d*b ∣ q := Nat.mul_dvd_mul ((hs d).mp hd) ((ht b).mp hb)
      simp only [Function.comp_apply,f,if_pos hdvd]
    have hminus : au.map (f ∘ fun d => C*(d*b)) = au.map (fun _ => -1) := by
      apply List.map_congr_left
      intro d hd
      have hc : 2 ∣ C := by dsimp [C]; rw [pow_succ']; exact dvd_mul_right _ _
      have hnot : ¬ C*(d*b) ∣ q := by
        intro hf
        exact hq.not_two_dvd_nat (dvd_trans (dvd_mul_of_dvd_left hc _) hf)
      simp only [Function.comp_apply,f,if_neg hnot]
    rw [hplus,hminus,List.map_const',List.map_const']
    simp [au,hAn]
  change E.sort.map f = _
  rw [← hw]
  unfold word
  rw [List.map_flatMap]
  simp only [List.flatMap_def]
  congr 1
  calc
    bu.map (fun b => List.map f (block b)) =
      bu.map (fun _ => List.replicate n 1 ++ List.replicate n (-1)) :=
        List.map_congr_left hsigned
    _ = _ := by rw [List.map_const']; simp [bu,hBk]

end A367377

namespace A367377

theorem signed_block_split {α : Type*} (sign : α → ℤ) (stretch : α → α) (n : ℕ) :
    ∀ (k : ℕ) (events : List α),
    events.map sign = (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten →
    events.filter (fun x => decide (sign x = -1)) =
      (events.filter (fun x => decide (sign x = 1))).map stretch →
    ∃ blocks : List (List α), blocks.length = k ∧
      (∀ u ∈ blocks, u.length = n ∧ ∀ v ∈ u, sign v = 1) ∧
      events = blocks.flatMap (fun u => u ++ u.map stretch) := by
  intro k
  induction k with
  | zero =>
    intro events hs hm
    refine ⟨[],rfl,by simp,?_⟩
    simpa using hs
  | succ k ih =>
    intro events hs hm
    let code := (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten
    have hs' : events.map sign = List.replicate n (1:ℤ) ++ (List.replicate n (-1:ℤ) ++ code) := by
      simpa only [List.replicate_succ,List.flatten_cons,List.append_assoc] using hs
    obtain ⟨u,s,rfl,hu,ht⟩ := List.map_eq_append_iff.mp hs'
    obtain ⟨v,r,rfl,hv,hr⟩ := List.map_eq_append_iff.mp ht
    have huLen : u.length = n := by simpa using congrArg List.length hu
    have hvLen : v.length = n := by simpa using congrArg List.length hv
    have hplus (x : α) (hx : x ∈ u) : sign x = 1 := by
      have h := List.mem_map_of_mem (f := sign) hx
      rw [hu] at h
      exact List.eq_of_mem_replicate h
    have hminus (x : α) (hx : x ∈ v) : sign x = -1 := by
      have h := List.mem_map_of_mem (f := sign) hx
      rw [hv] at h
      exact List.eq_of_mem_replicate h
    have huplus : u.filter (fun x => decide (sign x = 1)) = u :=
      List.filter_eq_self.mpr (fun x hx => by simp [hplus x hx])
    have huminus : u.filter (fun x => decide (sign x = -1)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [hplus x hx])
    have hvplus : v.filter (fun x => decide (sign x = 1)) = [] :=
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [hminus x hx])
    have hvminus : v.filter (fun x => decide (sign x = -1)) = v :=
      List.filter_eq_self.mpr (fun x hx => by simp [hminus x hx])
    simp only [List.filter_append,huplus,huminus,hvplus,hvminus,
      List.nil_append,List.map_append] at hm
    have hlength : v.length = (u.map stretch).length := by simp [huLen,hvLen]
    obtain ⟨hv',hm'⟩ := List.append_inj hm hlength
    obtain ⟨blocks,hk,hbl,hflat⟩ := ih r hr hm'
    refine ⟨u::blocks,by simp [hk],?_,?_⟩
    · simp only [List.mem_cons]
      rintro x (rfl | hx)
      · exact ⟨huLen,hplus⟩
      · exact hbl x hx
    · simp [hv',hflat,List.append_assoc]

theorem ordered_same_length {l r : List ℕ} (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (hlen : l.length = r.length) (hsub : ∀ x ∈ l, x ∈ r) : l = r := by
  have hln := hl.imp Nat.ne_of_lt
  have hrn := hr.imp Nat.ne_of_lt
  have hf : l.toFinset = r.toFinset := by
    apply Finset.eq_of_subset_of_card_le (fun x hx => List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx)))
    rw [List.toFinset_card_of_nodup hln,List.toFinset_card_of_nodup hrn,hlen]
  have hp : List.Perm l r := (List.perm_ext_iff_of_nodup hln hrn).mpr (fun x => by
    rw [← List.mem_toFinset, hf,List.mem_toFinset])
  exact hp.eq_of_pairwise' (hl.imp Nat.le_of_lt) (hr.imp Nat.le_of_lt)

theorem block_factor_alignment {A C n : ℕ} (ha : 0 < A) (hAC : A < C)
    (hn : 0 < n) (hAn : A.divisors.card = n) :
    ∀ (rows : List (List ℕ)) (S : Finset ℕ),
      (∀ b ∈ S, 0 < b ∧ A.Coprime b) →
      (∀ u ∈ rows, u.length = n) →
      (rows.flatMap fun u => u ++ u.map (C*·)).Pairwise (· < ·) →
      (∀ x : ℕ, x ∈ rows.flatten ↔ ∃ d b : ℕ, d ∣ A ∧ b ∈ S ∧ x = d*b) →
      rows = S.sort.map (fun b => A.divisors.sort.map (·*b)) := by
  have hLift {rr : List (List ℕ)} {x : ℕ} (h : x ∈ rr.flatten) :
      x ∈ rr.flatMap (fun u => u ++ u.map (C*·)) := by
    obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_append.mpr (Or.inl hx)⟩
  have hUnique {d e b c : ℕ} (hd : d ∣ A) (he : e ∣ A)
      (hb : A.Coprime b) (hc : A.Coprime c) (hx : d*b = e*c) : b=c := by
    have hde : d ∣ e := (hc.of_dvd_left hd).dvd_of_dvd_mul_right (hx ▸ dvd_mul_right d b)
    have hed : e ∣ d := (hb.of_dvd_left he).dvd_of_dvd_mul_right (hx.symm ▸ dvd_mul_right e c)
    have hh := Nat.dvd_antisymm hde hed
    subst e
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_dvd_of_pos hd ha) hx
  intro rows
  induction rows with
  | nil =>
    intro S hS hlen hord hmem
    have hEmpty : S = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact List.not_mem_nil ((hmem b).mpr ⟨1,b,one_dvd _,hb,by simp⟩)
    simp [hEmpty]
  | cons u rr ih =>
    intro S hS hlen hord hmem
    have huLen : u.length = n := hlen u List.mem_cons_self
    have hu0 : u ≠ [] := by intro h; simp [h] at huLen; omega
    obtain ⟨b,t,rfl⟩ := List.exists_cons_of_ne_nil hu0
    let u := b::t
    change u.length = n at huLen
    change (u :: rr) = _
    change ∀ x, x ∈ u ++ rr.flatten ↔ _ at hmem
    change ((u ++ u.map (C*·)) ++ rr.flatMap (fun u => u ++ u.map (C*·))).Pairwise (· < ·) at hord
    obtain ⟨huC,hordRest,hcross⟩ := List.pairwise_append.mp hord
    have hup := (List.pairwise_append.mp huC).1
    have hmin (x : ℕ) (hx : x ∈ u ++ rr.flatten) : b ≤ x := by
      rcases List.mem_append.mp hx with hu | hr
      · change x ∈ b::t at hu
        rcases List.mem_cons.mp hu with rfl | hm
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hup).1 x hm).le
      · exact (hcross b (List.mem_append_left _ List.mem_cons_self) x (hLift hr)).le
    have hbu : b ∈ u := List.mem_cons_self
    obtain ⟨d,c,hd,hc,hbc⟩ := (hmem b).mp (List.mem_append_left _ hbu)
    have hbEq : b=c := by
      apply le_antisymm
      · exact hmin c ((hmem c).mpr ⟨1,c,one_dvd _,hc,by simp⟩)
      · rw [hbc]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_dvd_of_pos hd ha)
    have hb : b ∈ S := hbEq ▸ hc
    have hb0 : 0 < b := (hS b hb).1
    have hprev (d : ℕ) (hd : d ∣ A) : d*b ∈ u := by
      rcases List.mem_append.mp ((hmem _).mpr ⟨d,b,hd,hb,rfl⟩) with hm | hm
      · exact hm
      · have hCb : C*b ∈ u ++ u.map (C*·) :=
          List.mem_append_right _ (List.mem_map.mpr ⟨b,hbu,rfl⟩)
        have hl := hcross (C*b) hCb (d*b) (hLift hm)
        have hu : d*b < C*b := Nat.mul_lt_mul_of_pos_right ((Nat.le_of_dvd ha hd).trans_lt hAC) hb0
        exact False.elim ((not_lt_of_ge hu.le) hl)
    let lu := A.divisors.sort.map (·*b)
    have hsort : lu.Pairwise (· < ·) := by
      apply List.pairwise_map.mpr
      exact (Finset.sortedLT_sort _).pairwise.imp (fun h => Nat.mul_lt_mul_of_pos_right h hb0)
    have hul : u = lu := by
      symm
      apply ordered_same_length hsort hup
      · simp [lu,hAn,huLen]
      · intro x hx
        obtain ⟨d,hm,rfl⟩ := List.mem_map.mp hx
        exact hprev d (Nat.dvd_of_mem_divisors ((Finset.mem_sort _).mp hm))
    have hmRest : ∀ x : ℕ, x ∈ rr.flatten ↔ ∃ d c : ℕ, d ∣ A ∧ c ∈ S.erase b ∧ x = d*c := by
      intro x
      constructor
      · intro hx
        obtain ⟨d,c,hd,hc,he⟩ := (hmem x).mp (List.mem_append_right _ hx)
        refine ⟨d,c,hd,Finset.mem_erase.mpr ⟨?_,hc⟩,he⟩
        rintro rfl
        have hxu : x ∈ u := he ▸ hprev d hd
        exact (Nat.lt_irrefl x) (hcross x (List.mem_append_left _ hxu) x (hLift hx))
      · rintro ⟨d,c,hd,hc,rfl⟩
        obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hc
        rcases List.mem_append.mp ((hmem _).mpr ⟨d,c,hd,hm,rfl⟩) with hxu | hxr
        · rw [hul] at hxu
          obtain ⟨e,he,eq⟩ := List.mem_map.mp hxu
          have hed := Nat.dvd_of_mem_divisors ((Finset.mem_sort _).mp he)
          have hcE : c = b := hUnique hd hed (hS c hm).2 (hS b hb).2 eq.symm
          exact False.elim (hne hcE)
        · exact hxr
    have hr := ih (S.erase b) (fun c hc => hS c (Finset.mem_of_mem_erase hc))
      (fun v hv => hlen v (List.mem_cons_of_mem _ hv)) hordRest hmRest
    have hbmin : ∀ c ∈ S.erase b, b ≤ c := by
      intro c hc
      exact hmin c ((hmem c).mpr ⟨1,c,one_dvd _,Finset.mem_of_mem_erase hc,by simp⟩)
    have hSsort : S.sort = b :: (S.erase b).sort := by
      conv_lhs => rw [← Finset.insert_erase hb,Finset.sort_insert (fun x y : ℕ => x ≤ y) hbmin (Finset.notMem_erase _ _)]
    rw [hSsort,List.map_cons,hul,hr]

theorem gap_core {A B C : ℕ} (hA : 0 < A) (hB : 0 < B) (hAC : A < C)
    (hgap : ∀ d : ℕ, d ∣ A*B → A < d → C*A < d) :
    A.Coprime B ∧ ∀ d : ℕ, d ≤ A → (d ∣ A*B ↔ d ∣ A) := by
  have hlarge : ∀ p : ℕ, 1 < p → p ∣ B → C < p := by
    intro p hp hpB
    have hd : A*p ∣ A*B := Nat.mul_dvd_mul_left A hpB
    have hAp : A < A*p := by
      simpa using Nat.mul_lt_mul_of_pos_left hp hA
    have hc := hgap (A*p) hd hAp
    rw [Nat.mul_comm C A] at hc
    exact Nat.lt_of_mul_lt_mul_left hc
  have hco : A.Coprime B := by
    refine Nat.coprime_of_dvd (fun p hp hpA hpB => ?_)
    exact (not_lt_of_ge ((Nat.le_of_dvd hA hpA).trans hAC.le))
      (hlarge p hp.one_lt hpB)
  refine ⟨hco, ?_⟩
  intro d hd
  constructor
  · intro hdAB
    have hdB : d.Coprime B := by
      refine Nat.coprime_of_dvd (fun p hp hpd hpB => ?_)
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdAB (Nat.mul_pos hA hB)
      exact (not_lt_of_ge ((Nat.le_of_dvd hd0 hpd).trans (hd.trans hAC.le)))
        (hlarge p hp.one_lt hpB)
    exact hdB.dvd_of_dvd_mul_right hdAB
  · exact fun h => dvd_mul_of_dvd_left h _


theorem sorted_unique {l r : List ℕ} (hl : l.Pairwise (· < ·)) (hr : r.Pairwise (· < ·))
    (h : ∀ x, x ∈ l ↔ x ∈ r) : l = r := by
  have hp : List.Perm l r := (List.perm_ext_iff_of_nodup
    (hl.imp Nat.ne_of_lt) (hr.imp Nat.ne_of_lt)).mpr h
  exact hp.eq_of_pairwise' (hl.imp Nat.le_of_lt) (hr.imp Nat.le_of_lt)

theorem sort_blocks_necessary {a q n k : ℕ} (hq : Odd q) (hn : 0 < n) (hk : 0 < k)
    (hword : ((q.divisors ∪ q.divisors.image (fun d => 2^(a+1)*d)).sort).map
        (fun j => if j ∣ q then (1:ℤ) else -1) =
      (List.replicate k (List.replicate n (1:ℤ) ++ List.replicate n (-1:ℤ))).flatten) :
    ∃ A B : ℕ, Odd A ∧ Odd B ∧ A.Coprime B ∧ q = A*B ∧ A < 2^(a+1) ∧
      A.divisors.card = n ∧ B.divisors.card = k ∧
        ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
          (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → 2^(a+1)*A*d < e := by
  let C := 2^(a+1)
  let f := fun x : ℕ => if x ∣ q then (1:ℤ) else -1
  let E := q.divisors ∪ q.divisors.image (C*·)
  let es := E.sort
  let qs := q.divisors.sort
  have hq0 : 0 < q := by have := Nat.odd_iff.mp hq; omega
  have hC : 0 < C := by dsimp [C]; positivity
  have hC2 : 2 ∣ C := by dsimp [C]; rw [pow_succ']; exact dvd_mul_right _ _
  have hfals (d : ℕ) : ¬ C*d ∣ q := fun h => hq.not_two_dvd_nat (dvd_trans (dvd_mul_of_dvd_left hC2 _) h)
  have hm (x : ℕ) : x ∈ es ↔ x ∣ q ∨ ∃ d, d ∣ q ∧ x = C*d := by
    simp only [es,Finset.mem_sort,E,Finset.mem_union,Finset.mem_image,Nat.mem_divisors]
    constructor
    · rintro (⟨hx,_⟩ | ⟨d,⟨hd,_⟩,hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨d,hd,hx.symm⟩
    · rintro (hx | ⟨d,hd,hx⟩)
      · exact Or.inl ⟨hx,hq0.ne'⟩
      · exact Or.inr ⟨d,⟨hd,hq0.ne'⟩,hx.symm⟩
  have hes : es.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hqs : qs.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
  have hdvd (x : ℕ) : x ∈ qs ↔ x ∣ q := by
    simp only [qs,Finset.mem_sort,Nat.mem_divisors]
    exact ⟨And.left,fun h => ⟨h,hq0.ne'⟩⟩
  have hplus : es.filter (fun x => decide (f x = 1)) = qs := by
    apply sorted_unique (hes.filter _) hqs
    intro x
    rw [hdvd]
    simp only [List.mem_filter,decide_eq_true_eq,hm]
    by_cases h : x ∣ q <;> simp [f,h]
  have hminus : es.filter (fun x => decide (f x = -1)) = qs.map (C*·) := by
    apply sorted_unique (hes.filter _)
      (List.pairwise_map.mpr (hqs.imp (fun h => Nat.mul_lt_mul_of_pos_left h hC)))
    intro x
    simp only [List.mem_filter,decide_eq_true_eq,hm,List.mem_map,hdvd]
    constructor
    · rintro ⟨hx,hsgn⟩
      have hnd : ¬ x ∣ q := by intro h; simp [f,h] at hsgn
      obtain ⟨d,hd,rfl⟩ := hx.resolve_left hnd
      exact ⟨d,hd,rfl⟩
    · rintro ⟨d,hd,rfl⟩
      exact ⟨Or.inr ⟨d,hd,rfl⟩,by simp [f,hfals]⟩
  obtain ⟨rows,hklen,hrows,hevents⟩ := signed_block_split f (C*·) n k es hword
    (by rw [hminus,hplus])
  have hrowDiv (u : List ℕ) (hu : u ∈ rows) (x : ℕ) (hx : x ∈ u) : x ∣ q := by
    have hsgn := (hrows u hu).2 x hx
    by_contra h
    simp [f,h] at hsgn
  have hrise (x : ℕ) : x ∈ rows.flatten ↔ x ∣ q := by
    constructor
    · intro h
      obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
      exact hrowDiv u hu x hx
    · intro h
      have hmem : x ∈ es := (hm x).mpr (Or.inl h)
      rw [hevents,List.mem_flatMap] at hmem
      obtain ⟨u,hu,hx⟩ := hmem
      rcases List.mem_append.mp hx with hs | hs
      · exact List.mem_flatten.mpr ⟨u,hu,hs⟩
      · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hs
        exact False.elim (hfals d h)
  have hLift {rr : List (List ℕ)} {x : ℕ} (h : x ∈ rr.flatten) :
      x ∈ rr.flatMap (fun u => u ++ u.map (C*·)) := by
    obtain ⟨u,hu,hx⟩ := List.mem_flatten.mp h
    exact List.mem_flatMap.mpr ⟨u,hu,List.mem_append_left _ hx⟩
  have hne : rows ≠ [] := by intro h; simp [h] at hklen; omega
  obtain ⟨u,rr,rfl⟩ := List.exists_cons_of_ne_nil hne
  change ∀ x, x ∈ u ++ rr.flatten ↔ _ at hrise
  rw [hevents,List.flatMap_cons] at hes
  obtain ⟨huC,hrC,hcross⟩ := List.pairwise_append.mp hes
  obtain ⟨hus,_,huc⟩ := List.pairwise_append.mp huC
  have huLen : u.length = n := (hrows u List.mem_cons_self).1
  have hu0 : u ≠ [] := by intro h; simp [h] at huLen; omega
  let A := u.getLast hu0
  have hAu : A ∈ u := List.getLast_mem hu0
  have hAq : A ∣ q := (hrise A).mp (List.mem_append_left _ hAu)
  have hA0 := Nat.pos_of_dvd_of_pos hAq hq0
  have h1u : 1 ∈ u := by
    have h1 : 1 ∈ u ++ rr.flatten := (hrise 1).mpr (one_dvd _)
    rcases List.mem_append.mp h1 with h1 | h1
    · exact h1
    · have hlt := hcross A (List.mem_append_left _ hAu) 1 (hLift h1)
      omega
  have hAC : A < C := by
    have hc1 : C ∈ u.map (C*·) :=
      List.mem_map.mpr ⟨1,h1u,by simp⟩
    exact huc A hAu C hc1
  have hMax (d : ℕ) (hd : d ∈ u) : d ≤ A :=
    (hus.imp Nat.le_of_lt).rel_getLast hd
  have hsmall (d : ℕ) (hd : d ∣ q) (hA : d ≤ A) : d ∈ u := by
    rcases List.mem_append.mp ((hrise d).mpr hd) with hd' | hd'
    · exact hd'
    · exact False.elim ((not_lt_of_ge hA) (hcross A (List.mem_append_left _ hAu) d (hLift hd')))
  have hgap (d : ℕ) (hd : d ∣ q) (hAd : A < d) : C*A < d := by
    rcases List.mem_append.mp ((hrise d).mpr hd) with hd' | hd'
    · exact False.elim ((not_lt_of_ge (hMax d hd')) hAd)
    · exact hcross (C*A) (List.mem_append_right _ (List.mem_map.mpr ⟨A,hAu,rfl⟩))
        d (hLift hd')
  let B := q/A
  have hAB : q = A*B := (Nat.mul_div_cancel_left' hAq).symm
  have hB0 : 0 < B := Nat.div_pos (Nat.le_of_dvd hq0 hAq) hA0
  have hOddA : Odd A := by
    apply Nat.coprime_two_right.mp
    exact hq.coprime_two_right.of_dvd_left hAq
  have hOddB : Odd B := by
    apply Nat.coprime_two_right.mp
    exact hq.coprime_two_right.of_dvd_left (show B ∣ q from hAB ▸ dvd_mul_left _ _)
  have hcore : A.Coprime B ∧ ∀ d : ℕ, d ≤ A → (d ∣ A*B ↔ d ∣ A) :=
    gap_core hA0 hB0 hAC (fun d hd hAd => hgap d (hAB ▸ hd) hAd)
  have hcardA : A.divisors.card = n := by
    have hset : A.divisors = u.toFinset := by
      ext d
      simp only [Nat.mem_divisors,List.mem_toFinset]
      constructor
      · rintro ⟨hd,_⟩
        exact hsmall d (dvd_trans hd hAq) (Nat.le_of_dvd hA0 hd)
      · intro hd
        apply And.intro _ hA0.ne'
        apply (hcore.2 d (hMax d hd)).mp
        exact hAB ▸ (hrise d).mp (List.mem_append_left _ hd)
    rw [hset,List.toFinset_card_of_nodup (hus.imp Nat.ne_of_lt),huLen]
  have halign : u :: rr = B.divisors.sort.map (fun b => A.divisors.sort.map (·*b)) := by
    apply block_factor_alignment hA0 hAC hn hcardA
    · intro d hd
      have h := Nat.dvd_of_mem_divisors hd
      exact ⟨Nat.pos_of_dvd_of_pos h hB0,hcore.1.of_dvd_right h⟩
    · exact fun _ h => (hrows _ h).1
    · rw [← hevents]
      exact (Finset.sortedLT_sort _).pairwise
    · intro x
      change x ∈ u++rr.flatten ↔ _
      rw [hrise,hAB]
      constructor
      · intro h
        obtain ⟨d,b,hd,hb,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
        exact ⟨d,b,hd,Nat.mem_divisors.mpr ⟨hb,hB0.ne'⟩,rfl⟩
      · rintro ⟨d,b,hd,hb,rfl⟩
        exact Nat.mul_dvd_mul hd (Nat.dvd_of_mem_divisors hb)
  have hcB : B.divisors.card = k := by
    rw [halign,List.length_map,Finset.length_sort] at hklen
    exact hklen
  have hsGap : ∀ d e : ℕ, d ∣ B → e ∣ B → d < e → C*A*d < e := by
    let l := B.divisors.sort
    let v := fun b => A.divisors.sort.map (·*b)
    have hOrd : ((l.map v).flatMap (fun w => w ++ w.map (C*·))).Pairwise (· < ·) := by
      rw [← halign,← hevents]
      exact (Finset.sortedLT_sort _).pairwise
    have hCross := (List.pairwise_flatMap.mp hOrd).2
    rw [List.pairwise_map] at hCross
    intro d e hd he hde
    have hdl : d ∈ l := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨hd,hB0.ne'⟩)
    have hel : e ∈ l := (Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨he,hB0.ne'⟩)
    obtain ⟨i,hi,hi'⟩ := List.getElem_of_mem hdl
    obtain ⟨j,hj,hj'⟩ := List.getElem_of_mem hel
    have hs : l.Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise
    have hij : i < j := by
      rcases lt_trichotomy i j with h | rfl | h
      · exact h
      · have : d = e := hi'.symm.trans hj'
        omega
      · have hh := (List.pairwise_iff_getElem.mp hs) j i hj hi h
        simp only [hi',hj'] at hh
        omega
    have hrel := (List.pairwise_iff_getElem.mp hCross) i j hi hj hij
    simp only [hi',hj'] at hrel
    have hAu' : A*d ∈ v d := List.mem_map.mpr
      ⟨A,(Finset.mem_sort _).mpr (Nat.mem_divisors.mpr ⟨dvd_refl _,hA0.ne'⟩),rfl⟩
    have huv : C*(A*d) ∈ v d ++ (v d).map (C*·) :=
      List.mem_append_right _ (List.mem_map.mpr ⟨A*d,hAu',rfl⟩)
    have heV : e ∈ v e ++ (v e).map (C*·) :=
      List.mem_append_left _ (List.mem_map.mpr ⟨1,(Finset.mem_sort _).mpr
        (Nat.mem_divisors.mpr ⟨one_dvd _,hA0.ne'⟩),by simp⟩)
    rw [Nat.mul_assoc]
    exact hrel _ huv _ heV
  exact ⟨A,B,hOddA,hOddB,hcore.1,hAB,hAC,hcardA,hcB,fun d e hd he hde _ =>
    hsGap d e hd he hde⟩

end A367377

-- Prime-interval input, reused from the exact checked Erdős 30 proof by @marcusbuffett.
-- Upstream source: proofs/Erdos30.erdos_30.variants.isEquivalent_sqrt.R1.H1.lean
-- Pinned repository commit: b205b036fdfe9eb204cba1e2cab53034c73fd261
-- This port includes its original PrimeNumberTheoremAnd attribution below.
-- ATTRIBUTION. The proof of θ(x) ~ x (sections PNTX_Base … PNTX_Conseq below, the weak prime number
-- theorem via the Wiener–Ikehara tauberian theorem) is ported from the PrimeNumberTheoremAnd project,
--   https://github.com/AlexKontorovich/PrimeNumberTheoremAnd , commit 55270df807,
-- by Alex Kontorovich, Terence Tao and the project's contributors, used under the Apache License 2.0.
-- Files used: Mathlib/Algebra/Notation/Support.lean, Mathlib/Analysis/Asymptotics/Asymptotics.lean,
-- Mathlib/Analysis/SpecialFunctions/Log/Basic.lean, Sobolev.lean, Fourier.lean, SmoothExistence.lean,
-- Wiener.lean (up to WeakPNT) and parts of Consequences.lean. Modifications: blueprint annotations,
-- attributes and option settings removed and the call sites adjusted; the proofs of second_fourier and
-- limiting_cor_aux rewritten; four unproved and unused lemmas of Wiener.lean deleted.

section PNTX_Base

namespace Function

variable {α : Type*} [Zero α]

end Function


open Filter Topology

namespace Asymptotics

variable {α : Type*} {β : Type*} {E : Type*} {F : Type*} {G : Type*} {E' : Type*}
  {F' : Type*} {G' : Type*} {E'' : Type*} {F'' : Type*} {G'' : Type*} {R : Type*}
  {R' : Type*} {𝕜 : Type*} {𝕜' : Type*}

variable [Norm E] [Norm F] [Norm G]

variable [SeminormedAddCommGroup E'] [SeminormedAddCommGroup F'] [SeminormedAddCommGroup G']
  [NormedAddCommGroup E''] [NormedAddCommGroup F''] [NormedAddCommGroup G''] [SeminormedRing R]
  [SeminormedRing R']


theorem _root_.Filter.Eventually.natCast {f : ℝ → Prop} (hf : ∀ᶠ x in atTop, f x) :
    ∀ᶠ n : ℕ in atTop, f n :=
  tendsto_natCast_atTop_atTop.eventually hf

theorem IsBigO.natCast {f g : ℝ → E} (h : f =O[atTop] g) :
    (fun n : ℕ => f n) =O[atTop] fun n : ℕ => g n :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

end Asymptotics


open Filter Real

/-- log^b x / x^a goes to zero at infinity if a is positive. -/
theorem Real.tendsto_pow_log_div_pow_atTop (a : ℝ) (b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun x ↦ log x ^ b / x^a) Filter.atTop (nhds 0) := by
  apply Asymptotics.isLittleO_iff_tendsto' _|>.mp <| isLittleO_log_rpow_rpow_atTop _ ha
  filter_upwards [eventually_gt_atTop 0] with x hx
  intro h
  rw [rpow_eq_zero hx.le ha.ne.symm] at h
  exfalso
  linarith

end PNTX_Base

-- Ported from PrimeNumberTheoremAnd: Sobolev.lean
section PNTX_Sobolev

open Real Complex MeasureTheory Filter Topology BoundedContinuousFunction SchwartzMap  BigOperators
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

structure CS (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  h1 : ContDiff ℝ n toFun
  h2 : HasCompactSupport toFun

theorem CS.ext {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : CS n E}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

structure trunc extends (CS 2 ℝ) where
  h3 : (Set.Icc (-1) (1)).indicator 1 ≤ toFun
  h4 : toFun ≤ Set.indicator (Set.Ioo (-2) (2)) 1

structure W1 (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  toFun : ℝ → E
  smooth : ContDiff ℝ n toFun
  integrable : ∀ ⦃k⦄, k ≤ n → Integrable (iteratedDeriv k toFun)

abbrev W21 := W1 2 ℂ

section lemmas

noncomputable def funscale {E : Type*} (g : ℝ → E) (R x : ℝ) : E := g (R⁻¹ • x)

lemma contDiff_ofReal : ContDiff ℝ ∞ ofReal := by
  have key x : HasDerivAt ofReal 1 x := hasDerivAt_id x |>.ofReal_comp
  have key' : deriv ofReal = fun _ => 1 := by ext x ; exact (key x).deriv
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (key x).differentiableAt, ?_⟩
  simpa [key'] using contDiff_const

omit [NormedSpace ℝ E] in
lemma tendsto_funscale {f : ℝ → E} (hf : ContinuousAt f 0) (x : ℝ) :
    Tendsto (fun R => funscale f R x) atTop (𝓝 (f 0)) :=
  hf.tendsto.comp (by simpa using tendsto_inv_atTop_zero.mul_const x)

end lemmas

namespace CS

variable {f : CS n E} {R x v : ℝ}

instance : CoeFun (CS n E) (fun _ => ℝ → E) where coe := CS.toFun

instance : Coe (CS n ℝ) (CS n ℂ) where coe f := ⟨fun x => f x,
  contDiff_ofReal.of_le (mod_cast le_top) |>.comp f.h1, f.h2.comp_left (g := ofReal) rfl⟩

def neg (f : CS n E) : CS n E where
  toFun := -f
  h1 := f.h1.neg
  h2 := by simpa [HasCompactSupport, tsupport] using f.h2

instance : Neg (CS n E) where neg := neg

@[simp] lemma neg_apply {x : ℝ} : (-f) x = - (f x) := rfl

def smul (R : ℝ) (f : CS n E) : CS n E := ⟨R • f, f.h1.const_smul R, f.h2.smul_left⟩

instance : HSMul ℝ (CS n E) (CS n E) where hSMul := smul

@[simp] lemma smul_apply : (R • f) x = R • f x := rfl

lemma continuous (f : CS n E) : Continuous f := f.h1.continuous

noncomputable def deriv (f : CS (n + 1) E) : CS n E where
  toFun := _root_.deriv f
  h1 := (contDiff_succ_iff_deriv.mp f.h1).2.2
  h2 := f.h2.deriv

lemma hasDerivAt (f : CS (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  (f.h1.differentiable (by simp)).differentiableAt.hasDerivAt

lemma deriv_smul {f : CS (n + 1) E} : (R • f).deriv = R • f.deriv := by
  refine CS.ext (funext fun x => ?_) ; exact (f.hasDerivAt x |>.const_smul R).deriv

noncomputable def scale (g : CS n E) (R : ℝ) : CS n E := by
  by_cases h : R = 0
  · exact ⟨0, contDiff_const, by simp [HasCompactSupport, tsupport]⟩
  · refine ⟨fun x => funscale g R x, ?_, ?_⟩
    · exact g.h1.comp (contDiff_const_smul R⁻¹)
    · exact g.h2.comp_smul (inv_ne_zero h)

lemma deriv_scale {f : CS (n + 1) E} : (f.scale R).deriv = R⁻¹ • f.deriv.scale R := by
  refine CS.ext (funext fun v => ?_) ; by_cases hR : R = 0
  · simp [hR, scale, deriv]
  · simp only [scale, hR, ↓reduceDIte, smul_apply]
    exact ((f.hasDerivAt (R⁻¹ • v)).scomp v
      (by simpa using! (hasDerivAt_id v).const_smul R⁻¹)).deriv

lemma deriv_scale' {f : CS (n + 1) E} :
    (f.scale R).deriv v = R⁻¹ • f.deriv (R⁻¹ • v) := by
  rw [deriv_scale, smul_apply]
  by_cases hR : R = 0 <;> simp [hR, scale, funscale]

lemma hasDerivAt_scale (f : CS (n + 1) E) (R x : ℝ) :
    HasDerivAt (f.scale R) (R⁻¹ • _root_.deriv f (R⁻¹ • x)) x := by
  convert hasDerivAt (f.scale R) x ; rw [deriv_scale'] ; rfl

lemma tendsto_scale (f : CS n E) (x : ℝ) : Tendsto (fun R => f.scale R x) atTop (𝓝 (f 0)) := by
  apply (tendsto_funscale f.continuous.continuousAt x).congr'
  filter_upwards [eventually_ne_atTop 0] with R hR ; simp [scale, hR]

lemma bounded : ∃ C, ∀ v, ‖f v‖ ≤ C := by
  obtain ⟨x, hx⟩ :=
    (continuous_norm.comp f.continuous).exists_forall_ge_of_hasCompactSupport f.h2.norm
  exact ⟨_, hx⟩

end CS

namespace trunc

instance : CoeFun trunc (fun _ => ℝ → ℝ) where coe f := f.toFun

instance : Coe trunc (CS 2 ℝ) where coe := trunc.toCS

lemma nonneg (g : trunc) (x : ℝ) : 0 ≤ g x := (Set.indicator_nonneg (by simp) x).trans (g.h3 x)

lemma le_one (g : trunc) (x : ℝ) : g x ≤ 1 :=
  (g.h4 x).trans <| Set.indicator_le_self' (by simp) x

lemma zero (g : trunc) : g =ᶠ[𝓝 0] 1 := by
  have : Set.Icc (-1) 1 ∈ 𝓝 (0 : ℝ) := by apply Icc_mem_nhds <;> linarith
  exact eventually_of_mem this (fun x hx => le_antisymm (g.le_one x) (by simpa [hx] using g.h3 x))

@[simp] lemma zero_at {g : trunc} : g 0 = 1 := g.zero.eq_of_nhds

end trunc

namespace W1

instance : CoeFun (W1 n E) (fun _ => ℝ → E) where coe := W1.toFun

lemma continuous (f : W1 n E) : Continuous f := f.smooth.continuous

lemma differentiable (f : W1 (n + 1) E) : Differentiable ℝ f :=
  f.smooth.differentiable (by simp)

lemma iteratedDeriv_sub {f g : ℝ → E} (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) :
    iteratedDeriv n (f - g) = iteratedDeriv n f - iteratedDeriv n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    have hf' : ContDiff ℝ n (deriv f) := hf.iterate_deriv' n 1
    have hg' : ContDiff ℝ n (deriv g) := hg.iterate_deriv' n 1
    have hfg : deriv (f - g) = deriv f - deriv g := by
      ext x ; apply deriv_sub
      · exact (hf.differentiable (by simp)).differentiableAt
      · exact (hg.differentiable (by simp)).differentiableAt
    simp_rw [iteratedDeriv_succ', ← ih hf' hg', hfg]

noncomputable def deriv (f : W1 (n + 1) E) : W1 n E where
  toFun := _root_.deriv f
  smooth := contDiff_succ_iff_deriv.mp f.smooth |>.2.2
  integrable k hk := by
    simpa [iteratedDeriv_succ'] using f.integrable (Nat.succ_le_succ hk)

lemma hasDerivAt (f : W1 (n + 1) E) (x : ℝ) : HasDerivAt f (f.deriv x) x :=
  f.differentiable.differentiableAt.hasDerivAt

def sub (f g : W1 n E) : W1 n E where
  toFun := f - g
  smooth := f.smooth.sub g.smooth
  integrable k hk := by
    have hf : ContDiff ℝ k f := f.smooth.of_le (by simp [hk])
    have hg : ContDiff ℝ k g := g.smooth.of_le (by simp [hk])
    simpa [iteratedDeriv_sub hf hg] using (f.integrable hk).sub (g.integrable hk)

instance : Sub (W1 n E) where sub := sub

lemma integrable_iteratedDeriv_Schwarz {f : 𝓢(ℝ, ℂ)} : Integrable (iteratedDeriv n f) := by
  induction n generalizing f with
  | zero => exact f.integrable
  | succ n ih => simpa [iteratedDeriv_succ'] using! ih (f := SchwartzMap.derivCLM ℝ ℂ f)

noncomputable def of_Schwartz (f : 𝓢(ℝ, ℂ)) : W1 n ℂ where
  toFun := f
  smooth := f.smooth n
  integrable _ _ := integrable_iteratedDeriv_Schwarz

end W1

namespace W21

variable {f : W21}

noncomputable def norm (f : ℝ → ℂ) : ℝ :=
    (∫ v, ‖f v‖) + (4 * π ^ 2)⁻¹ * (∫ v, ‖deriv (deriv f) v‖)

lemma norm_nonneg {f : ℝ → ℂ} : 0 ≤ norm f :=
  add_nonneg (integral_nonneg (fun t => by simp))
    (mul_nonneg (by positivity) (integral_nonneg (fun t => by simp)))

noncomputable instance : Norm W21 where norm := norm ∘ W1.toFun

noncomputable instance : Coe 𝓢(ℝ, ℂ) W21 where coe := W1.of_Schwartz

def ofCS2 (f : CS 2 ℂ) : W21 := by
  refine ⟨f, f.h1, fun k hk => ?_⟩ ; match k with
  | 0 => exact f.h1.continuous.integrable_of_hasCompactSupport f.h2
  | 1 => simpa using (f.h1.continuous_deriv one_le_two).integrable_of_hasCompactSupport f.h2.deriv
  | 2 => simpa [iteratedDeriv_succ] using
    (f.h1.iterate_deriv' 0 2).continuous.integrable_of_hasCompactSupport f.h2.deriv.deriv

instance : Coe (CS 2 ℂ) W21 where coe := ofCS2

instance : HMul (CS 2 ℂ) W21 (CS 2 ℂ) where
  hMul g f := ⟨g * f, g.h1.mul f.smooth, g.h2.mul_right⟩

instance : HMul (CS 2 ℝ) W21 (CS 2 ℂ) where hMul g f := (g : CS 2 ℂ) * f

lemma hf (f : W21) : Integrable f := f.integrable zero_le_two

lemma hf' (f : W21) : Integrable (deriv f) := by
  simpa [iteratedDeriv_succ] using f.integrable one_le_two

lemma hf'' (f : W21) : Integrable (deriv (deriv f))  := by
  simpa [iteratedDeriv_succ] using f.integrable le_rfl

end W21

theorem W21_approximation (f : W21) (g : trunc) :
    Tendsto (fun R => ‖f - (g.scale R * f : W21)‖) atTop (𝓝 0) := by

  -- Definitions
  let f' := f.deriv
  let f'' := f'.deriv
  let g' := (g : CS 2 ℝ).deriv
  let g'' := g'.deriv
  let h R v := 1 - g.scale R v
  let h' R := - (g.scale R).deriv
  let h'' R := - (g.scale R).deriv.deriv

  -- Properties of h
  have ch {R} : Continuous (fun v => (h R v : ℂ)) :=
    continuous_ofReal.comp <| continuous_const.sub (CS.continuous _)
  have ch' {R} : Continuous (fun v => (h' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have ch'' {R} : Continuous (fun v => (h'' R v : ℂ)) := continuous_ofReal.comp (CS.continuous _)
  have dh R v : HasDerivAt (h R) (h' R v) v := by
    convert! CS.hasDerivAt_scale (g : CS 2 ℝ) R v |>.const_sub 1 using 1
    simp [h', CS.deriv_scale', show g.deriv.toFun = deriv g.toFun from rfl]
  have dh' R v : HasDerivAt (h' R) (h'' R v) v := ((g.scale R).deriv.hasDerivAt v).neg
  have hh1 R v : |h R v| ≤ 1 := by
    by_cases hR : R = 0 <;>
      simp only [CS.scale, funscale, smul_eq_mul, hR, ↓reduceDIte, Pi.zero_apply, sub_zero,
        abs_one, le_refl, h]
    rw [abs_le] ; constructor <;>
    linarith [g.le_one (R⁻¹ * v), g.nonneg (R⁻¹ * v)]
  have vR v : Tendsto (fun R : ℝ => v * R⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul v

  -- Proof
  convert_to Tendsto (fun R => W21.norm (fun v => h R v * f v)) atTop (𝓝 0)
  · ext R ; change W21.norm _ = _ ; congr ; ext v ; simp [h, sub_mul] ; rfl
  rw [show (0 : ℝ) = 0 + ((4 * π ^ 2)⁻¹ : ℝ) * 0 by simp]
  refine Tendsto.add ?_ (Tendsto.const_mul _ ?_)

  · let F R v := ‖h R v * f v‖
    have eh v : ∀ᶠ R in atTop, h R v = 0 := by
      filter_upwards [(vR v).eventually g.zero, eventually_ne_atTop 0] with R hR hR'
      simp [h, hR, CS.scale, hR', funscale, mul_comm R⁻¹]
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R
      exact (ch.mul f.continuous).norm.aestronglyMeasurable
    have e2 : ∀ᶠ (n : ℝ) in atTop, ∀ᵐ (a : ℝ), ‖F n a‖ ≤ ‖f a‖ := by
      apply Eventually.of_forall ; intro R
      apply Eventually.of_forall ; intro v
      simpa [F] using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      apply tendsto_nhds_of_eventually_eq ; filter_upwards [eh v] with R hR ; simp [F, hR]
    simpa [F] using tendsto_integral_filter_of_dominated_convergence _ e1 e2 f.hf.norm e4

  · let F R v := ‖h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v‖
    convert_to Tendsto (fun R ↦ ∫ (v : ℝ), F R v) atTop (𝓝 0)
    · have this R v :
        deriv (deriv (fun v => h R v * f v)) v =
          h'' R v * f v + 2 * h' R v * f' v + h R v * f'' v := by
        have df v : HasDerivAt f (f' v) v := f.hasDerivAt v
        have df' v : HasDerivAt f' (f'' v) v := f'.hasDerivAt v
        have l3 v : HasDerivAt (fun v => h R v * f v) (h' R v * f v + h R v * f' v) v :=
          (dh R v).ofReal_comp.mul (df v)
        have l5 : HasDerivAt (fun v => h' R v * f v) (h'' R v * f v + h' R v * f' v) v :=
          (dh' R v).ofReal_comp.mul (df v)
        have l7 : HasDerivAt (fun v => h R v * f' v) (h' R v * f' v + h R v * f'' v) v :=
          (dh R v).ofReal_comp.mul (df' v)
        have d1 : deriv (fun v => h R v * f v) = fun v => h' R v * f v + h R v * f' v :=
          funext (fun v => (l3 v).deriv)
        rw [d1] ; convert! (l5.add l7).deriv using 1 ; ring
      simp_rw [this, F]

    obtain ⟨c1, mg'⟩ := g'.bounded
    obtain ⟨c2, mg''⟩ := g''.bounded
    let bound v := c2 * ‖f v‖ + 2 * c1 * ‖f' v‖ + ‖f'' v‖
    have e1 : ∀ᶠ (n : ℝ) in atTop, AEStronglyMeasurable (F n) volume := by
      apply Eventually.of_forall ; intro R ; apply (Continuous.norm ?_).aestronglyMeasurable
      exact ((ch''.mul f.continuous).add ((continuous_const.mul ch').mul f.deriv.continuous)).add
        (ch.mul f.deriv.deriv.continuous)
    have e2 : ∀ᶠ R in atTop, ∀ᵐ (a : ℝ), ‖F R a‖ ≤ bound a := by
      have hc1 : ∀ᶠ R in atTop, ∀ v, |h' R v| ≤ c1 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have hR' : R ≠ 0 := by linarith
        have : 0 ≤ R := by linarith
        simp only [CS.deriv_scale, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg, abs_mul,
          abs_inv, abs_eq_self.mpr this, ge_iff_le, h']
        simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul]
        convert_to _ ≤ c1 * 1
        · simp
        · rw [mul_comm]
          apply mul_le_mul (mg' _)
            (inv_le_of_inv_le₀ (by linarith) (by simpa using hR)) (by positivity)
          exact (abs_nonneg _).trans (mg' 0)
      have hc2 : ∀ᶠ R in atTop, ∀ v, |h'' R v| ≤ c2 := by
        filter_upwards [eventually_ge_atTop 1] with R hR v
        have e1 : 0 ≤ R := by linarith
        have e2 : R⁻¹ ≤ 1 := inv_le_of_inv_le₀ (by linarith) (by simpa using hR)
        have e3 : R ≠ 0 := by linarith
        simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul, abs_neg,
          abs_mul, abs_inv, abs_eq_self.mpr e1, ge_iff_le, h'']
        convert_to _ ≤ 1 * (1 * c2)
        · simp
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        apply mul_le_mul e2 ?_ (by positivity) zero_le_one
        simp only [CS.scale, e3, ↓reduceDIte, funscale, smul_eq_mul] ; apply mg''
      filter_upwards [hc1, hc2] with R hc1 hc2
      apply Eventually.of_forall ; intro v ; specialize hc1 v ; specialize hc2 v
      simp only [F, bound, norm_norm]
      refine (norm_add_le _ _).trans ?_ ; apply add_le_add
      · refine (norm_add_le _ _).trans ?_ ; apply add_le_add <;> simp only [Complex.norm_mul,
        Complex.norm_ofNat, norm_real, norm_eq_abs] <;> gcongr
      · simpa using mul_le_mul (hh1 R v) le_rfl (by simp) zero_le_one
    have e3 : Integrable bound volume :=
      (((f.hf.norm).const_mul _).add ((f.hf'.norm).const_mul _)).add f.hf''.norm
    have e4 : ∀ᵐ (a : ℝ), Tendsto (fun n ↦ F n a) atTop (𝓝 0) := by
      apply Eventually.of_forall ; intro v
      have evg' : g' =ᶠ[𝓝 0] 0 := by convert! ← g.zero.deriv ; exact deriv_const' _
      have evg'' : g'' =ᶠ[𝓝 0] 0 := by convert! ← evg'.deriv ; exact deriv_const' _
      refine tendsto_norm_zero.comp <| (ZeroAtFilter.add ?_ ?_).add ?_
      · have eh'' v : ∀ᶠ R in atTop, h'' R v = 0 := by
          filter_upwards [(vR v).eventually evg'', eventually_ne_atTop 0] with R hR hR'
          simp only [CS.deriv_scale, CS.deriv_smul, CS.neg_apply, CS.smul_apply, smul_eq_mul,
            neg_eq_zero, mul_eq_zero, inv_eq_zero, hR', false_or, h'']
          simp only [CS.scale, hR', ↓reduceDIte, funscale, smul_eq_mul, mul_comm R⁻¹]
          exact hR
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh'' v] with R hR ; simp [hR]
      · have eh' v : ∀ᶠ R in atTop, h' R v = 0 := by
          filter_upwards [(vR v).eventually evg'] with R hR
          simp [g'] at hR
          simp [h', CS.deriv_scale', mul_comm R⁻¹, hR]
        apply tendsto_nhds_of_eventually_eq
        filter_upwards [eh' v] with R hR ; simp [hR]
      · simpa [h] using! ((g.tendsto_scale v).const_sub 1).ofReal.mul tendsto_const_nhds
    simpa [F] using tendsto_integral_filter_of_dominated_convergence bound e1 e2 e3 e4

end PNTX_Sobolev

-- Ported from PrimeNumberTheoremAnd: Fourier.lean
section PNTX_Fourier

open FourierTransform Real Complex MeasureTheory Filter Topology BoundedContinuousFunction
  SchwartzMap VectorFourier BigOperators

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

section lemmas

@[simp]
theorem nnnorm_eq_of_mem_circle (z : Circle) : ‖z.val‖₊ = 1 :=
  NNReal.coe_eq_one.mp (by simp [Circle.norm_coe])

@[simp]
theorem nnnorm_circle_smul (z : Circle) (s : ℂ) : ‖z • s‖₊ = ‖s‖₊ := by
  simp [show z • s = z.val * s from rfl]

noncomputable def e (u : ℝ) : ℝ →ᵇ ℂ where
  toFun v := 𝐞 (-v * u)
  map_bounded' :=
    ⟨2, fun x y => (dist_le_norm_add_norm _ _).trans (by simp [Circle.norm_coe, one_add_one_eq_two])⟩

@[simp] lemma e_apply (u : ℝ) (v : ℝ) : e u v = 𝐞 (-v * u) := rfl

@[simp] lemma F_neg {f : ℝ → ℂ} {u : ℝ} : 𝓕 (fun x => -f x) u = - 𝓕 f u := by
  simp [fourier_eq, integral_neg]

@[simp] lemma F_add {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x + g x) x = 𝓕 f x + 𝓕 g x := by
  have : Continuous fun p : ℝ × ℝ ↦ ((innerₗ ℝ) p.1) p.2 := continuous_inner
  have := fourierIntegral_add continuous_fourierChar this hf hg
  exact congr_fun this x

@[simp] lemma F_sub {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) (x : ℝ) :
    𝓕 (fun x => f x - g x) x = 𝓕 f x - 𝓕 g x := by
  simpa [sub_eq_add_neg, Pi.neg_def] using F_add hf hg.neg x

@[simp] lemma F_mul {f : ℝ → ℂ} {c : ℂ} {u : ℝ} :
    𝓕 (fun x => c * f x) u = c * 𝓕 f u := by
  exact congr_fun (VectorFourier.fourierIntegral_const_smul 𝐞 _ _ f c) u

end lemmas

theorem fourierIntegral_self_add_deriv_deriv (f : W21) (u : ℝ) :
    (1 + u ^ 2) * 𝓕 (f : ℝ → ℂ) u =
      𝓕 (fun u : ℝ => (f u - (1 / (4 * π ^ 2)) * deriv^[2] f u : ℂ)) u := by
  have l1 : Integrable (fun x => (((π : ℂ) ^ 2)⁻¹ * 4⁻¹) * deriv (deriv f) x) := by
    apply Integrable.const_mul ; simpa [iteratedDeriv_succ] using f.integrable le_rfl
  have l4 : Differentiable ℝ f := f.differentiable
  have l5 : Differentiable ℝ (deriv f) := f.deriv.differentiable
  simp [f.hf, l1, add_mul, Real.fourier_deriv f.hf' l5 f.hf'', Real.fourier_deriv f.hf l4 f.hf']
  field_simp [pi_ne_zero] ; ring_nf ; simp

@[simp] lemma deriv_ofReal : deriv ofReal = fun _ => 1 := by
  ext x ; exact ((hasDerivAt_id x).ofReal_comp).deriv

end PNTX_Fourier

-- Ported from PrimeNumberTheoremAnd: SmoothExistence.lean
section PNTX_Smooth

open MeasureTheory Set Real
open scoped ContDiff

lemma smooth_urysohn_support_Ioo {a b c d : ℝ} (h1 : a < b) (h3 : c < d) :
    ∃ Ψ : ℝ → ℝ, (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
    Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 ∧
    (Function.support Ψ = Set.Ioo a d) := by
  have := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := ⊤)
    (modelWithCornersSelf ℝ ℝ) (s := Set.Iic a ∪ Set.Ici d) (t := Set.Icc b c)
    (IsClosed.union isClosed_Iic isClosed_Ici) isClosed_Icc
    (by
      simp_rw [Set.disjoint_union_left, Set.disjoint_iff, Set.subset_def,
        Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
        and_imp, imp_false, not_le, Set.mem_Ici]
      constructor <;> intros <;> linarith)
  obtain ⟨Ψ, hΨSmooth, hΨrange, hΨ0, hΨ1⟩ := this
  simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ici, Set.mem_Icc] at *
  use Ψ
  simp only [range_subset_iff, mem_Icc] at hΨrange
  refine ⟨ContMDiff.contDiff hΨSmooth, ?_, ?_, ?_, ?_⟩
  · apply HasCompactSupport.of_support_subset_isCompact (K := Set.Icc a d) isCompact_Icc
    simp only [Function.support_subset_iff, ne_eq, mem_Icc, ← hΨ0, not_or]
    bound
  · apply Set.indicator_le'
    · intro x hx
      rw [hΨ1 x |>.mp, Pi.one_apply]
      simpa using hx
    · exact fun x _ ↦ (hΨrange x).1
  · intro x
    apply Set.le_indicator_apply
    · exact fun _ ↦ (hΨrange x).2
    · intro hx
      rw [← hΨ0 x |>.mp]
      simpa [-not_and, mem_Ioo, not_and_or, not_lt] using hx
  · ext x
    simp only [Function.mem_support, ne_eq, mem_Ioo, ← hΨ0, not_or, not_le]



end PNTX_Smooth

-- Ported from PrimeNumberTheoremAnd: Wiener.lean (up to and including theorem WeakPNT)
section PNTX_Wiener

-- note: the opening of ArithmeticFunction introduces a notation σ that seems
-- impossible to hide, and hence parameters that are traditionally called σ will
-- have to be called σ' instead in this file.

open Real BigOperators ArithmeticFunction MeasureTheory Filter Set FourierTransform LSeries
  Asymptotics SchwartzMap
open Complex hiding log
open scoped Topology
open scoped ContDiff
open scoped ComplexConjugate

variable {n : ℕ} {A a b c d u x y t σ' : ℝ} {ψ Ψ : ℝ → ℂ} {F G : ℂ → ℂ} {f : ℕ → ℂ} {𝕜 : Type}
  [RCLike 𝕜]



noncomputable
def nterm (f : ℕ → ℂ) (σ' : ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else ‖f n‖ / n ^ σ'

lemma nterm_eq_norm_term {f : ℕ → ℂ} : nterm f σ' n = ‖term f σ' n‖ := by
  by_cases h : n = 0 <;> simp [nterm, term, h]

theorem norm_term_eq_nterm_re (s : ℂ) :
    ‖term f s n‖ = nterm f (s.re) n := by
  simp only [nterm, term, apply_ite (‖·‖), norm_zero, norm_div]
  apply ite_congr rfl (fun _ ↦ rfl)
  intro h
  congr
  refine norm_natCast_cpow_of_pos (by omega) s

lemma hf_coe1 (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hσ : 1 < σ') :
    ∑' i, (‖term f σ' i‖₊ : ENNReal) ≠ ⊤ := by
  simp_rw [ENNReal.tsum_coe_ne_top_iff_summable_coe, ← norm_toNNReal]
  norm_cast
  apply Summable.toNNReal
  convert hf σ' hσ with i
  simp [nterm_eq_norm_term]

instance instMeasurableSpace : MeasurableSpace Circle :=
  inferInstanceAs <| MeasurableSpace <| Subtype _
instance instBorelSpace : BorelSpace Circle :=
  inferInstanceAs <| BorelSpace <| Subtype (· ∈ Metric.sphere (0 : ℂ) 1)


lemma first_fourier_aux1 (hψ : AEMeasurable ψ) {x : ℝ} (n : ℕ) : AEMeasurable fun (u : ℝ) ↦
    (‖fourierChar (-(u * ((1 : ℝ) / ((2 : ℝ) * π) * (n / x).log))) • ψ u‖ₑ : ENNReal) := by
  fun_prop

lemma first_fourier_aux2a :
    (2 : ℂ) * π * -(y * (1 / (2 * π) * Real.log ((n) / x))) = -(y * ((n) / x).log) := by
  calc
    _ = -(y * (((2 : ℂ) * π) / (2 * π) * Real.log ((n) / x))) := by ring
    _ = _ := by rw [div_self (by norm_num), one_mul]

lemma first_fourier_aux2 (hx : 0 < x) (n : ℕ) :
    term f σ' n * 𝐞 (-(y * (1 / (2 * π) * Real.log (n / x)))) • ψ y =
    term f (σ' + y * I) n • (ψ y * x ^ (y * I)) := by
  by_cases hn : n = 0
  · simp [term, hn]
  simp only [term, hn, ↓reduceIte]
  calc
    _ = (f n * (cexp ((2 * π * -(y * (1 / (2 * π) * Real.log (n / x)))) * I) /
        ↑((n : ℝ) ^ σ'))) • ψ y := by
      rw [Circle.smul_def, fourierChar_apply, ofReal_cpow (by norm_num)]
      simp only [one_div, mul_inv_rev, mul_neg, ofReal_neg, ofReal_mul, ofReal_ofNat, ofReal_inv,
        neg_mul, smul_eq_mul, ofReal_natCast]
      ring
    _ = (f n * (x ^ (y * I) / n ^ (σ' + y * I))) • ψ y := by
      congr 2
      have l1 : 0 < (n : ℝ) := by simpa using Nat.pos_iff_ne_zero.mpr hn
      have l2 : (x : ℂ) ≠ 0 := by simp [hx.ne.symm]
      have l3 : (n : ℂ) ≠ 0 := by simp [hn]
      rw [Real.rpow_def_of_pos l1, Complex.cpow_def_of_ne_zero l2, Complex.cpow_def_of_ne_zero l3]
      push_cast
      simp_rw [← Complex.exp_sub]
      congr 1
      rw [first_fourier_aux2a, Real.log_div l1.ne.symm hx.ne.symm]
      push_cast
      rw [Complex.ofReal_log hx.le]
      ring
    _ = _ := by simp ; group

lemma first_fourier (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hsupp : Integrable ψ) (hx : 0 < x) (hσ : 1 < σ') :
    ∑' n : ℕ, term f σ' n * (𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))) =
    ∫ t : ℝ, LSeries f (σ' + t * I) * ψ t * x ^ (t * I) := by

  calc
    _ = ∑' n, term f σ' n * ∫ (v : ℝ), 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp only [Real.fourier_eq]
      simp only [one_div, mul_inv_rev, RCLike.inner_apply', conj_trivial]
    _ = ∑' n, ∫ (v : ℝ), term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      simp [integral_const_mul]
    _ = ∫ (v : ℝ), ∑' n, term f σ' n * 𝐞 (-(v * ((1 : ℝ) /
        ((2 : ℝ) * π) * Real.log (n / x)))) • ψ v := by
      refine (integral_tsum ?_ ?_).symm
      · refine fun _ ↦ AEMeasurable.aestronglyMeasurable ?_
        have := hsupp.aemeasurable
        fun_prop
      · simp only [enorm_mul]
        simp_rw [lintegral_const_mul'' _ (first_fourier_aux1 hsupp.aemeasurable _)]
        calc
          _ = (∑' (i : ℕ), ‖term f σ' i‖ₑ) * ∫⁻ (a : ℝ), ‖ψ a‖ₑ ∂volume := by
            simp [ENNReal.tsum_mul_right, enorm_eq_nnnorm]
          _ ≠ ⊤ := ENNReal.mul_ne_top (hf_coe1 hf hσ)
            (ne_top_of_lt hsupp.2)
    _ = _ := by
      congr 1; ext y
      simp_rw [mul_assoc (LSeries _ _), ← smul_eq_mul (a := (LSeries _ _)), LSeries]
      rw [← Summable.tsum_smul_const]
      · simp_rw [first_fourier_aux2 hx]
      · apply Summable.of_norm
        convert hf σ' hσ with n
        rw [norm_term_eq_nterm_re]
        simp



lemma second_fourier_integrable_aux1a (hσ : 1 < σ') :
    IntegrableOn (fun (x : ℝ) ↦ cexp (-((x : ℂ) * ((σ' : ℂ) - 1)))) (Ici (-Real.log x)) := by
  norm_cast
  suffices IntegrableOn (fun (x : ℝ) ↦ (rexp (-(x * (σ' - 1))))) (Ici (-x.log)) _ from this.ofReal
  simp_rw [fun (a x : ℝ) ↦ (by ring : -(x * a) = -a * x)]
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_integrable_aux1 (hcont : Measurable ψ) (hsupp : Integrable ψ) (hσ : 1 < σ') :
    let ν : Measure (ℝ × ℝ) := (volume.restrict (Ici (-Real.log x))).prod volume
    Integrable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
    (𝐞 (Multiplicative.ofAdd (-(a * (u / (2 * π))))) : ℂ) • ψ a) ν := by
  intro ν
  constructor
  · apply Measurable.aestronglyMeasurable
    -- `Multiplicative.ofAdd x` is definitionally `x`; unfold it by `change` since `fun_prop`
    -- does not see through it.
    change Measurable (Function.uncurry fun (u : ℝ) (a : ℝ) ↦ ((rexp (-u * (σ' - 1))) : ℂ) •
      (𝐞 (-(a * (u / (2 * π)))) : ℂ) • ψ a)
    simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, smul_eq_mul]
    fun_prop
  · let f1 : ℝ → ENNReal := fun a1 ↦ ‖cexp (-(↑a1 * (↑σ' - 1)))‖ₑ
    let f2 : ℝ → ENNReal := fun a2 ↦ ‖ψ a2‖ₑ
    suffices ∫⁻ (a : ℝ × ℝ), f1 a.1 * f2 a.2 ∂ν < ⊤ by
      simpa [hasFiniteIntegral_iff_enorm, enorm_eq_nnnorm, Function.uncurry]
    refine (lintegral_prod_mul ?_ ?_).trans_lt ?_ <;> try fun_prop
    exact ENNReal.mul_lt_top (second_fourier_integrable_aux1a hσ).2 hsupp.2

lemma second_fourier_integrable_aux2 (hσ : 1 < σ') :
    IntegrableOn (fun (u : ℝ) ↦ cexp ((1 - ↑σ' - ↑t * I) * ↑u)) (Ioi (-Real.log x)) := by
  refine (integrable_norm_iff (Measurable.aestronglyMeasurable <| by fun_prop)).mp ?_
  suffices IntegrableOn (fun a ↦ rexp (-(σ' - 1) * a)) (Ioi (-x.log)) _ by simpa [Complex.norm_exp]
  apply exp_neg_integrableOn_Ioi
  linarith

lemma second_fourier_aux (hx : 0 < x) :
    -(cexp (-((1 - ↑σ' - ↑t * I) * ↑(Real.log x))) / (1 - ↑σ' - ↑t * I)) =
    ↑(x ^ (σ' - 1)) * (↑σ' + ↑t * I - 1)⁻¹ * ↑x ^ (↑t * I) := by
  calc
    _ = cexp (↑(Real.log x) * ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [← div_neg]; ring_nf
    _ = (x ^ ((↑σ' - 1) + ↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hx)), Complex.ofReal_log hx.le]
    _ = (x ^ ((σ' : ℂ) - 1)) * (x ^ (↑t * I)) * (↑σ' + ↑t * I - 1)⁻¹ := by
      rw [Complex.cpow_add _ _ (ofReal_ne_zero.mpr (ne_of_gt hx))]
    _ = _ := by rw [ofReal_cpow hx.le]; push_cast; ring

lemma second_fourier (hcont : Measurable ψ) (hsupp : Integrable ψ)
    {x σ' : ℝ} (hx : 0 < x) (hσ : 1 < σ') :
    ∫ u in Ici (-log x), Real.exp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
    (x^(σ' - 1) : ℝ) * ∫ t, (1 / (σ' + t * I - 1)) * ψ t * x^(t * I) ∂ volume := by

  conv in ↑(rexp _) * _ => { rw [Real.fourier_real_eq, ← smul_eq_mul, ← integral_smul] }
  rw [MeasureTheory.integral_integral_swap]
  swap
  · exact second_fourier_integrable_aux1 hcont hsupp hσ
  rw [← integral_const_mul]
  congr 1; ext t
  simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  rw [fun (a b d : ℂ) ↦ show a * (b * (ψ t) * d) = (a * b * d) * ψ t by ring]
  simp_rw [← mul_assoc]
  rw [integral_mul_const]
  congr 1
  push_cast
  simp_rw [← Complex.exp_add]
  have (u : ℝ) :
      -↑u * (↑σ' - 1) + 2 * ↑π * -(↑t * (↑u / (2 * ↑π))) * I = (1 - σ' - t * I) * u := calc
    _ = -↑u * (↑σ' - 1) + (2 * ↑π) / (2 * ↑π) * -(↑t * ↑u) * I := by ring
    _ = -↑u * (↑σ' - 1) + 1 * -(↑t * ↑u) * I := by rw [div_self (by norm_num)]
    _ = _ := by ring
  simp_rw [this]
  let c : ℂ := (1 - ↑σ' - ↑t * I)
  have : c ≠ 0 := by simp [Complex.ext_iff, c, sub_ne_zero.mpr hσ.ne]
  let f' (u : ℝ) := cexp (c * u)
  let f := fun (u : ℝ) ↦ (f' u) / c
  have hderiv : ∀ u ∈ Ici (-Real.log x), HasDerivAt f (f' u) u := by
    intro u _
    rw [show f' u = cexp (c * u) * (c * 1) / c by simp only [f']; field_simp]
    exact (hasDerivAt_id' u).ofReal_comp.const_mul c |>.cexp.div_const c
  have hf : Tendsto f atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    suffices Tendsto (fun (x : ℝ) ↦ ‖cexp (c * ↑x)‖ / ‖c‖) atTop (𝓝 (0 / ‖c‖)) by
      simpa [f, f'] using this
    apply Filter.Tendsto.div_const
    suffices Tendsto (· * (1 - σ')) atTop atBot by simpa [Complex.norm_exp, mul_comm (1 - σ'), c]
    exact Tendsto.atTop_mul_const_of_neg (by linarith) fun ⦃s⦄ h ↦ h
  rw [integral_Ici_eq_integral_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (second_fourier_integrable_aux2 hσ) hf]
  simpa [f, f'] using second_fourier_aux hx



lemma one_add_sq_pos (u : ℝ) : 0 < 1 + u ^ 2 := zero_lt_one.trans_le (by simpa using sq_nonneg u)

lemma decay_bounds_key (f : W21) (u : ℝ) : ‖𝓕 (f : ℝ → ℂ) u‖ ≤ ‖f‖ * (1 + u ^ 2)⁻¹ := by
  have l1 : 0 < 1 + u ^ 2 := one_add_sq_pos _
  have l2 : 1 + u ^ 2 = ‖(1 : ℂ) + u ^ 2‖ := by
    norm_cast ; simp only [Real.norm_eq_abs, abs_eq_self.2 l1.le]
  have l3 : ‖1 / ((4 : ℂ) * ↑π ^ 2)‖ ≤ (4 * π ^ 2)⁻¹ := by simp
  have key := fourierIntegral_self_add_deriv_deriv f u
  simp only [Function.iterate_succ _ 1, Function.iterate_one, Function.comp_apply] at key
  rw [F_sub f.hf (f.hf''.const_mul (1 / (4 * ↑π ^ 2)))] at key
  rw [← div_eq_mul_inv, le_div_iff₀ l1, mul_comm, l2, ← norm_mul, key, sub_eq_add_neg]
  apply norm_add_le _ _ |>.trans
  change _ ≤ W21.norm _
  rw [norm_neg, F_mul, norm_mul, W21.norm]
  gcongr <;> apply VectorFourier.norm_fourierIntegral_le_integral_norm

lemma decay_bounds_cor (ψ : W21) :
    ∃ C : ℝ, ∀ u, ‖𝓕 (ψ : ℝ → ℂ) u‖ ≤ C / (1 + u ^ 2) := by
  simpa only [div_eq_mul_inv] using ⟨_, decay_bounds_key ψ⟩

lemma continuous_FourierIntegral (ψ : W21) : Continuous (𝓕 (ψ : ℝ → ℂ)) :=
  VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (by simp only [innerₗ_apply_apply, RCLike.inner_apply', conj_trivial, continuous_mul])
    ψ.hf

lemma W21.integrable_fourier (ψ : W21) (hc : c ≠ 0) :
    Integrable fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c) := by
  have l1 (C) : Integrable (fun u ↦ C / (1 + (u / c) ^ 2)) volume := by
    simpa using! (integrable_inv_one_add_sq.comp_div hc).const_mul C
  have l2 : AEStronglyMeasurable (fun u ↦ 𝓕 (ψ : ℝ → ℂ) (u / c)) volume := by
    apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
  obtain ⟨C, h⟩ := decay_bounds_cor ψ
  apply @Integrable.mono' ℝ ℂ _ volume _ _ (fun u => C / (1 + (u / c) ^ 2)) (l1 C) l2 ?_
  apply Eventually.of_forall (fun x => h _)





lemma continuous_LSeries_aux (hf : Summable (nterm f σ')) :
    Continuous fun x : ℝ => LSeries f (σ' + x * I) := by

  have l1 i : Continuous fun x : ℝ ↦ term f (σ' + x * I) i := by
    by_cases h : i = 0
    · simpa [h] using continuous_const
    · simpa [h] using! continuous_const.div (continuous_const.cpow (by fun_prop) (by simp [h]))
        (fun x => by simp [h])
  have l2 n (x : ℝ) : ‖term f (σ' + x * I) n‖ = nterm f σ' n := by
    by_cases h : n = 0
    · simp [h, nterm]
    · simp [h, nterm, cpow_add _ _ (Nat.cast_ne_zero.mpr h),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h)]
  exact continuous_tsum l1 hf (fun n x => le_of_eq (l2 n x))

-- Here compact support is used but perhaps it is not necessary
lemma limiting_fourier_aux (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) (σ' : ℝ)
    (hσ' : 1 < σ') :
    ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
    A * (x ^ (1 - σ') : ℝ) * ∫ u in Ici (- log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ)
      (u / (2 * π)) = ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I) := by
  have hint : Integrable ψ := ψ.h1.continuous.integrable_of_hasCompactSupport ψ.h2
  have l3 : 0 < x := zero_lt_one.trans_le hx
  have l1 (σ') (hσ' : 1 < σ') := first_fourier hf hint l3 hσ'
  have l2 (σ') (hσ' : 1 < σ') := second_fourier ψ.h1.continuous.measurable hint l3 hσ'
  have l8 : Continuous fun t : ℝ ↦ (x : ℂ) ^ (t * I) :=
    continuous_const.cpow (continuous_ofReal.mul continuous_const) (by simp [l3])
  have l6 : Continuous fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    apply ((continuous_LSeries_aux (hf _ hσ')).mul ψ.h1.continuous).mul l8
  have l4 : Integrable fun t : ℝ ↦ LSeries f (↑σ' + ↑t * I) * ψ t * ↑x ^ (↑t * I) := by
    exact l6.integrable_of_hasCompactSupport ψ.h2.mul_left.mul_right
  have e2 (u : ℝ) : σ' + u * I - 1 ≠ 0 := by
    intro h ; have := congr_arg Complex.re h ; simp at this ; linarith
  have l7 : Continuous fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    simp only [one_div, ← mul_assoc]
    refine ((continuous_const.mul <| Continuous.inv₀ ?_ e2).mul ψ.h1.continuous).mul l8
    fun_prop
  have l5 : Integrable fun a ↦ A * ↑(x ^ (1 - σ')) * (↑(x ^ (σ' - 1)) *
      (1 / (σ' + a * I - 1) * ψ a * x ^ (a * I))) := by
    apply l7.integrable_of_hasCompactSupport
    exact ψ.h2.mul_left.mul_right.mul_left.mul_left

  simp_rw [l1 σ' hσ', l2 σ' hσ', ← integral_const_mul, ← integral_sub l4 l5]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro u
  have e1 : 1 < ((σ' : ℂ) + (u : ℂ) * I).re := by simp [hσ']
  simp_rw [hG' e1, sub_mul, ← mul_assoc]
  simp only [one_div, sub_right_inj, mul_eq_mul_right_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq,
    mul_eq_zero, I_ne_zero, or_false]
  left ; left
  field_simp [e2]
  norm_cast
  simp [mul_assoc, ← rpow_add l3]

section nabla

variable {α E : Type*} [OfNat α 1] [Add α] [Sub α] {u : α → ℂ}

def cumsum [AddCommMonoid E] (u : ℕ → E) (n : ℕ) : E := ∑ i ∈ Finset.range n, u i

def nabla [Sub E] (u : α → E) (n : α) : E := u (n + 1) - u n

/- `nnabla` is the backward difference `u n - u (n+1)`; kept alongside `nabla`
   for summation-by-parts identities that prefer that orientation. -/
def nnabla [Sub E] (u : α → E) (n : α) : E := u n - u (n + 1)

def shift (u : α → E) (n : α) : E := u (n + 1)

@[simp] lemma cumsum_zero [AddCommMonoid E] {u : ℕ → E} : cumsum u 0 = 0 := by simp [cumsum]

lemma cumsum_succ [AddCommMonoid E] {u : ℕ → E} (n : ℕ) :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.sum_range_succ]

@[simp] lemma nabla_cumsum [AddCommGroup E] {u : ℕ → E} : nabla (cumsum u) = u := by
  ext n ; simp [nabla, cumsum, Finset.range_add_one]

lemma neg_cumsum [AddCommGroup E] {u : ℕ → E} : -(cumsum u) = cumsum (-u) :=
  funext (fun n => by simp [cumsum])

lemma cumsum_nonneg {u : ℕ → ℝ} (hu : 0 ≤ u) : 0 ≤ cumsum u :=
  fun _ => Finset.sum_nonneg (fun i _ => hu i)

omit [Sub α] in
lemma neg_nabla [Ring E] {u : α → E} : -(nabla u) = nnabla u := by ext n ; simp [nabla, nnabla]

omit [Sub α] in
@[simp] lemma nabla_mul [Ring E] {u : α → E} {c : E} : nabla (fun n => c * u n) = c • nabla u := by
  ext n ; simp [nabla, mul_sub]

omit [Sub α] in
@[simp] lemma nnabla_mul [Ring E] {u : α → E} {c : E} :
    nnabla (fun n => c * u n) = c • nnabla u := by
  ext n ; simp [nnabla, mul_sub]

end nabla

lemma Finset.sum_shift_front {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = u 0 + cumsum (shift u) n := by
  simp_rw [add_comm n, cumsum, sum_range_add, sum_range_one, add_comm 1] ; rfl

lemma Finset.sum_shift_back {E : Type*} [Ring E] {u : ℕ → E} {n : ℕ} :
    cumsum u (n + 1) = cumsum u n + u n := by
  simp [cumsum, Finset.range_add_one, add_comm]

lemma summation_by_parts {E : Type*} [Ring E] {a A b : ℕ → E} (ha : a = nabla A) {n : ℕ} :
    cumsum (a * b) (n + 1) = A (n + 1) * b n - A 0 * b 0 -
    cumsum (shift A * fun i => (b (i + 1) - b i)) n := by
  have l1 : ∑ x ∈ Finset.range (n + 1), A (x + 1) * b x = ∑ x ∈ Finset.range n,
      A (x + 1) * b x + A (n + 1) * b n :=
    Finset.sum_shift_back
  have l2 : ∑ x ∈ Finset.range (n + 1), A x * b x = A 0 * b 0 + ∑ x ∈ Finset.range n,
      A (x + 1) * b (x + 1) :=
    Finset.sum_shift_front
  simp only [cumsum, ha, Pi.mul_apply, nabla, sub_mul, Finset.sum_sub_distrib, l1, l2, shift,
    mul_sub]
  abel

lemma summation_by_parts' {E : Type*} [Ring E] {a b : ℕ → E} {n : ℕ} :
    cumsum (a * b) (n + 1) = cumsum a (n + 1) * b n - cumsum (shift (cumsum a) * nabla b) n := by
  simpa using! summation_by_parts (a := a) (b := b) (A := cumsum a) (by simp)

lemma summation_by_parts'' {E : Type*} [Ring E] {a b : ℕ → E} :
    shift (cumsum (a * b)) = shift (cumsum a) * b - cumsum (shift (cumsum a) * nabla b) := by
  ext n ; apply summation_by_parts'

lemma summable_iff_bounded {u : ℕ → ℝ} (hu : 0 ≤ u) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  have l1 : (cumsum u =O[atTop] 1) ↔ _ := isBigO_one_nat_atTop_iff
  have l2 n : ‖cumsum u n‖ = cumsum u n := by simpa using cumsum_nonneg hu n
  simp only [BoundedAtFilter, l1, l2]
  constructor <;> intro ⟨C, h1⟩
  · exact ⟨C, fun n => sum_le_hasSum _ (fun i _ => hu i) h1⟩
  · exact summable_of_sum_range_le hu h1

lemma Filter.EventuallyEq.summable {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) (hu : Summable v) :
    Summable u :=
  summable_of_isBigO_nat hu h.isBigO

lemma summable_congr_ae {u v : ℕ → ℝ} (huv : u =ᶠ[atTop] v) : Summable u ↔ Summable v := by
  constructor <;> intro h <;> simp [huv.summable, huv.symm.summable, h]

lemma BoundedAtFilter.add_const {u : ℕ → ℝ} {c : ℝ} :
    BoundedAtFilter atTop (fun n => u n + c) ↔ BoundedAtFilter atTop u := by
  have : u = fun n => (u n + c) + (-c) := by ext n ; ring
  simp only [BoundedAtFilter]
  constructor <;> intro h
  on_goal 1 => rw [this]
  all_goals { exact h.add (const_boundedAtFilter _ _) }

lemma BoundedAtFilter.comp_add {u : ℕ → ℝ} {N : ℕ} :
    BoundedAtFilter atTop (fun n => u (n + N)) ↔ BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, norm_eq_abs, Pi.one_apply,
    eventually_atTop]
  constructor <;> intro ⟨C, n₀, h⟩ <;> use C
  · refine ⟨n₀ + N, fun n hn => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (m := N) (n := n) (by grind)
    exact h _ <| Nat.add_le_add_iff_right.mp hn
  · exact ⟨n₀, fun n hn => h _ (by grind)⟩

lemma summable_iff_bounded' {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n) :
    Summable u ↔ BoundedAtFilter atTop (cumsum u) := by
  obtain ⟨N, hu⟩ := eventually_atTop.mp hu
  have e2 : cumsum (fun i ↦ u (i + N)) = fun n => cumsum u (n + N) - cumsum u N := by
    ext n ; simp_rw [cumsum, add_comm _ N, Finset.sum_range_add] ; ring
  rw [← summable_nat_add_iff N, summable_iff_bounded (fun n => hu _ <| Nat.le_add_left N n), e2]
  simp_rw [sub_eq_add_neg, BoundedAtFilter.add_const, BoundedAtFilter.comp_add]

lemma bounded_of_shift {u : ℕ → ℝ} (h : BoundedAtFilter atTop (shift u)) :
    BoundedAtFilter atTop u := by
  simp only [BoundedAtFilter, isBigO_iff, eventually_atTop] at h ⊢
  obtain ⟨C, N, hC⟩ := h
  refine ⟨C, N + 1, fun n hn => ?_⟩
  simp only [shift] at hC
  have r1 : n - 1 ≥ N := Nat.le_sub_one_of_lt hn
  have r2 : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  simpa [r2] using hC (n - 1) r1

lemma dirichlet_test' {a b : ℕ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hAb : BoundedAtFilter atTop (shift (cumsum a) * b)) (hbb : ∀ᶠ n in atTop, b (n + 1) ≤ b n)
    (h : Summable (shift (cumsum a) * nnabla b)) : Summable (a * b) := by
  have l1 : ∀ᶠ n in atTop, 0 ≤ (shift (cumsum a) * nnabla b) n := by
    filter_upwards [hbb] with n hb
    exact mul_nonneg (by simpa [shift] using! Finset.sum_nonneg' ha) (sub_nonneg.mpr hb)
  rw [summable_iff_bounded (mul_nonneg ha hb)]
  rw [summable_iff_bounded' l1] at h
  apply bounded_of_shift
  simpa only [summation_by_parts'', sub_eq_add_neg, neg_cumsum, ← mul_neg, neg_nabla]
    using hAb.add h

lemma exists_antitone_of_eventually {u : ℕ → ℝ} (hu : ∀ᶠ n in atTop, u (n + 1) ≤ u n) :
    ∃ v : ℕ → ℝ, range v ⊆ range u ∧ Antitone v ∧ v =ᶠ[atTop] u := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hu
  let v (n : ℕ) := u (if n < N then N else n)
  refine ⟨v, ?_, ?_, ?_⟩
  · exact fun x ⟨n, hn⟩ => ⟨if n < N then N else n, hn⟩
  · refine antitone_nat_of_succ_le (fun n => ?_)
    by_cases h : n < N
    · by_cases h' : n + 1 < N <;> simp [v, h, h']
      have : n + 1 = N := by linarith
      simp [this]
    · have : ¬(n + 1 < N) := by linarith
      simp only [this, ↓reduceIte, h, ge_iff_le, v] ; apply hN ; linarith
  · have : ∀ᶠ n in atTop, ¬(n < N) := by simpa using ⟨N, fun b hb => by linarith⟩
    filter_upwards [this] with n hn ; simp [v, hn]

lemma summable_inv_mul_log_sq : Summable (fun n : ℕ => (n * (Real.log n) ^ 2)⁻¹) := by
  let u (n : ℕ) := (n * (Real.log n) ^ 2)⁻¹
  have l7 : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    tendsto_atTop.mp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) 1
  have l8 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  have l9 : ∀ᶠ n in atTop, u (n + 1) ≤ u n := by
    filter_upwards [l7, l8] with n l2 l8; dsimp [u]; gcongr <;> simp
  obtain ⟨v, l1, l2, l3⟩ := exists_antitone_of_eventually l9
  rw [summable_congr_ae l3.symm]
  have l4 (n : ℕ) : 0 ≤ v n := by obtain ⟨k, hk⟩ := l1 ⟨n, rfl⟩ ; rw [← hk] ; positivity
  apply (summable_condensed_iff_of_nonneg l4 (fun _ _ _ a ↦ l2 a)).mp
  suffices this : ∀ᶠ k : ℕ in atTop, 2 ^ k * v (2 ^ k) = ((k : ℝ) ^ 2)⁻¹ * ((Real.log 2) ^ 2)⁻¹ by
    exact (summable_congr_ae this).mpr <| (Real.summable_nat_pow_inv.mpr one_lt_two).mul_right _
  have l5 : ∀ᶠ k in atTop, v (2 ^ k) = u (2 ^ k) :=
    l3.comp_tendsto <| tendsto_pow_atTop_atTop_of_one_lt Nat.le.refl
  filter_upwards [l5, l8] with k l5 l8
  simp only [l5, mul_inv_rev, Nat.cast_pow, Nat.cast_ofNat, log_pow, u]
  field_simp

lemma tendsto_mul_add_atTop {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun x => a * x + b) atTop atTop :=
  tendsto_atTop_add_const_right _ b (tendsto_id.const_mul_atTop ha)

lemma isLittleO_const_of_tendsto_atTop {α : Type*} [Preorder α] (a : ℝ) {f : α → ℝ}
    (hf : Tendsto f atTop atTop) : (fun _ => a) =o[atTop] f := by
  simp [tendsto_norm_atTop_atTop.comp hf]

lemma isLittleO_mul_add_sq (a b : ℝ) : (fun x => a * x + b) =o[atTop] (fun x => x ^ 2) := by
  apply IsLittleO.add
  · apply IsLittleO.const_mul_left ; simpa using isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) one_lt_two
  · apply isLittleO_const_of_tendsto_atTop _ <| tendsto_pow_atTop (by linarith)

lemma log_mul_add_isBigO_log {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (fun x => Real.log (a * x + b)) =O[atTop] Real.log := by
  apply IsBigO.of_bound (2 : ℕ)
  have l2 : ∀ᶠ x : ℝ in atTop, 0 ≤ log x := tendsto_atTop.mp tendsto_log_atTop 0
  have l3 : ∀ᶠ x : ℝ in atTop, 0 ≤ log (a * x + b) :=
    tendsto_atTop.mp (tendsto_log_atTop.comp (tendsto_mul_add_atTop ha b)) 0
  have l5 : ∀ᶠ x : ℝ in atTop, 1 ≤ a * x + b := tendsto_atTop.mp (tendsto_mul_add_atTop ha b) 1
  have l1 : ∀ᶠ x : ℝ in atTop, a * x + b ≤ x ^ 2 := by
    filter_upwards [(isLittleO_mul_add_sq a b).eventuallyLE, l5] with x r2 l5
    simpa [abs_eq_self.mpr (zero_le_one.trans l5)] using r2
  filter_upwards [l1, l2, l3, l5] with x l1 l2 l3 l5
  simpa [abs_eq_self.mpr l2, abs_eq_self.mpr l3, Real.log_pow] using
    Real.log_le_log (by linarith) l1

lemma isBigO_log_mul_add {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Real.log =O[atTop] (fun x => Real.log (a * x + b)) := by
  convert! (log_mul_add_isBigO_log (b := -b / a) (inv_pos.mpr ha)).comp_tendsto
    (tendsto_mul_add_atTop (b := b) ha) using 1
  ext x
  simp only [Function.comp_apply]
  congr
  field_simp
  simp

lemma log_isbigo_log_div {d : ℝ} (hb : 0 < d) :
    (fun n ↦ Real.log n) =O[atTop] (fun n ↦ Real.log (n / d)) := by
  convert isBigO_log_mul_add (inv_pos.mpr hb) 0 using 1; simp only [add_zero]; field_simp

lemma Asymptotics.IsBigO.add_isLittleO_right {f g : ℝ → ℝ} (h : g =o[atTop] f) :
    f =O[atTop] (f + g) := by
  rw [isLittleO_iff] at h ; specialize h (c := 2⁻¹) (by norm_num)
  rw [isBigO_iff'']
  refine ⟨2⁻¹, by norm_num, ?_⟩
  filter_upwards [h] with x h
  simp only [norm_eq_abs, Pi.add_apply] at h ⊢
  calc _ = |f x| - 2⁻¹ * |f x| := by ring
       _ ≤ |f x| - |g x| := by linarith
       _ ≤ |(|f x| - |g x|)| := le_abs_self _
       _ ≤ _ := by rw [← sub_neg_eq_add, ← abs_neg (g x)] ; exact abs_abs_sub_abs_le (f x) (-g x)

lemma Asymptotics.IsBigO.sq {α : Type*} [Preorder α] {f g : α → ℝ} (h : f =O[atTop] g) :
    (fun n ↦ f n ^ 2) =O[atTop] (fun n => g n ^ 2) := by
  simpa [pow_two] using h.mul h

lemma log_sq_isbigo_mul {a b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log x ^ 2) =O[atTop] (fun x ↦ a + Real.log (x / b) ^ 2) := by
  apply (log_isbigo_log_div hb).sq.trans ; simp_rw [add_comm a]
  refine IsBigO.add_isLittleO_right <| isLittleO_const_of_tendsto_atTop _ ?_
  exact (tendsto_pow_atTop two_ne_zero).comp <|
    tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

theorem log_add_div_isBigO_log (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x ↦ Real.log ((x + a) / b)) =O[atTop] fun x ↦ Real.log x := by
  convert log_mul_add_isBigO_log (inv_pos.mpr hb) (a / b) using 3 ; ring

lemma log_add_one_sub_log_le {x : ℝ} (hx : 0 < x) : nabla Real.log x ≤ x⁻¹ := by
  have l1 : ContinuousOn Real.log (Icc x (x + 1)) := by
    apply continuousOn_log.mono ; intro t ⟨h1, _⟩ ; simp ; linarith
  have l2 t (ht : t ∈ Ioo x (x + 1)) : HasDerivAt Real.log t⁻¹ t :=
    Real.hasDerivAt_log (by linarith [ht.1])
  obtain ⟨t, ⟨ht1, _⟩, htx⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) (by linarith) l1 l2
  simp only [add_sub_cancel_left, div_one] at htx
  rw [nabla, ← htx, inv_le_inv₀ (by linarith) hx]
  exact ht1.le

lemma nabla_log_main : nabla Real.log =O[atTop] fun x ↦ 1 / x := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_gt_atTop 0] with x l1
  have l2 : log x ≤ log (x + 1) := log_le_log l1 (by linarith)
  simpa [nabla, abs_eq_self.mpr l1.le, abs_eq_self.mpr (sub_nonneg.mpr l2)] using
    log_add_one_sub_log_le l1

lemma nabla_log {b : ℝ} (hb : 0 < b) :
    nabla (fun x => Real.log (x / b)) =O[atTop] (fun x => 1 / x) := by
  refine EventuallyEq.trans_isBigO ?_ nabla_log_main
  filter_upwards [eventually_gt_atTop 0] with x l2
  rw [nabla, log_div (by linarith) (by linarith), log_div l2.ne.symm (by linarith), nabla] ; ring

lemma nnabla_mul_log_sq (a : ℝ) {b : ℝ} (hb : 0 < b) :
    nabla (fun x => x * (a + Real.log (x / b) ^ 2)) =O[atTop] (fun x => Real.log x ^ 2) := by

  have l1 : nabla (fun n => n * (a + Real.log (n / b) ^ 2)) = fun n =>
      a + Real.log ((n + 1) / b) ^ 2 +
        (n * (Real.log ((n + 1) / b) ^ 2 - Real.log (n / b) ^ 2)) := by
    ext n ; simp [nabla] ; ring
  have l2 := (isLittleO_const_of_tendsto_atTop a
    ((tendsto_pow_atTop two_ne_zero).comp tendsto_log_atTop)).isBigO
  have l3 := (log_add_div_isBigO_log 1 hb).sq
  have l4 : (fun x => Real.log ((x + 1) / b) + Real.log (x / b)) =O[atTop] Real.log := by
    simpa using (log_add_div_isBigO_log _ hb).add (log_add_div_isBigO_log 0 hb)
  have e2 : (fun x : ℝ => x * (Real.log x * (1 / x))) =ᶠ[atTop] Real.log := by
    filter_upwards [eventually_ge_atTop 1] with x hx using by field_simp
  have l5 : (fun n ↦ n * (Real.log n * (1 / n))) =O[atTop] (fun n ↦ (Real.log n) ^ 2) :=
    e2.trans_isBigO
      (by simpa using! (isLittleO_mul_add_sq 1 0).isBigO.comp_tendsto Real.tendsto_log_atTop)

  simp_rw [l1, _root_.sq_sub_sq]
  exact ((l2.add l3).add (isBigO_refl (·) atTop |>.mul (l4.mul (nabla_log hb)) |>.trans l5))

lemma nnabla_bound_aux1 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x => x * (a + Real.log (x / b) ^ 2)) atTop atTop :=
  tendsto_id.atTop_mul_atTop₀ <| tendsto_atTop_add_const_left _ _ <|
    (tendsto_pow_atTop two_ne_zero).comp <| tendsto_log_atTop.comp <| tendsto_id.atTop_div_const hb

lemma nnabla_bound_aux2 (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x in atTop, 0 < x * (a + Real.log (x / b) ^ 2) :=
  (nnabla_bound_aux1 a hb).eventually (eventually_gt_atTop 0)

lemma Real.log_eventually_gt_atTop (a : ℝ) :
    ∀ᶠ x in atTop, a < Real.log x :=
  Real.tendsto_log_atTop.eventually (eventually_gt_atTop a)

/-- Should this be a gcongr lemma? -/
theorem norm_lt_norm_of_nonneg (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖x‖ ≤ ‖y‖ := by
  simp_rw [Real.norm_eq_abs]
  apply abs_le_abs hxy
  linarith

lemma nnabla_bound_aux {x : ℝ} (hx : 0 < x) :
    nnabla (fun n ↦ 1 / (n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2))) =O[atTop]
    (fun n ↦ 1 / (Real.log n ^ 2 * n ^ 2)) := by

  let d n : ℝ := n * ((2 * π) ^ 2 + Real.log (n / x) ^ 2)
  change (fun x_1 ↦ nnabla (fun n ↦ 1 / d n) x_1) =O[atTop] _

  have l2 : ∀ᶠ n in atTop, 0 < d n := (nnabla_bound_aux2 ((2 * π) ^ 2) hx)
  have l3 : ∀ᶠ n in atTop, 0 < d (n + 1) :=
    (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id).eventually l2
  have l1 : ∀ᶠ n : ℝ in atTop,
      nnabla (fun n ↦ 1 / d n) n = (d (n + 1) - d n) * (d n)⁻¹ * (d (n + 1))⁻¹ := by
    filter_upwards [l2, l3] with n l2 l3
    rw [nnabla, one_div, one_div, inv_sub_inv l2.ne.symm l3.ne.symm, div_eq_mul_inv, mul_inv,
      mul_assoc]

  have l4 : (fun n => (d n)⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    apply IsBigO.inv_rev
    · refine (isBigO_refl _ _).mul <| (log_sq_isbigo_mul hx)
    · filter_upwards [Real.log_eventually_gt_atTop 0, eventually_gt_atTop 0] with x hx hx'
      rw [← not_imp_not]
      intro _
      positivity
  have l5 : (fun n => (d (n + 1))⁻¹) =O[atTop] (fun n => (n * (Real.log n) ^ 2)⁻¹) := by
    refine IsBigO.trans ?_ l4
    rw [isBigO_iff]; use 1
    have e3 : ∀ᶠ n in atTop, d n ≤ d (n + 1) := by
      filter_upwards [eventually_ge_atTop x] with n hn
      have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
      have : 0 ≤ n := hx.le.trans hn
      simp only [d]
      gcongr <;> simp [Real.log_nonneg, *]
    filter_upwards [l2, l3, e3] with n e1 e2 e3
    simp_rw [one_mul]
    exact norm_lt_norm_of_nonneg _ _ (inv_nonneg.mpr e2.le) (inv_anti₀ e1 e3)

  have l6 : (fun n => d (n + 1) - d n) =O[atTop] (fun n => (Real.log n) ^ 2) := by
    simpa [d, nabla] using! (nnabla_mul_log_sq ((2 * π) ^ 2) hx)

  apply EventuallyEq.trans_isBigO l1

  apply ((l6.mul l4).mul l5).trans_eventuallyEq
  filter_upwards [eventually_ge_atTop 2, Real.log_eventually_gt_atTop 0] with n hn hn'
  field_simp

lemma nnabla_bound (C : ℝ) {x : ℝ} (hx : 0 < x) :
    nnabla (fun n => C / (1 + (Real.log (n / x) / (2 * π)) ^ 2) / n) =O[atTop]
    (fun n => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
  field_simp
  simp only [div_eq_mul_inv, mul_inv, nnabla_mul, one_mul]
  apply IsBigO.const_mul_left
  simpa [div_eq_mul_inv, mul_pow, mul_comm] using nnabla_bound_aux hx

def chebyWith (C : ℝ) (f : ℕ → ℂ) : Prop := ∀ n, cumsum (‖f ·‖) n ≤ C * n

def cheby (f : ℕ → ℂ) : Prop := ∃ C, chebyWith C f

lemma cheby.bigO (h : cheby f) : cumsum (‖f ·‖) =O[atTop] ((↑) : ℕ → ℝ) := by
  have l1 : 0 ≤ cumsum (‖f ·‖) := cumsum_nonneg (fun _ => norm_nonneg _)
  obtain ⟨C, hC⟩ := h
  apply isBigO_of_le' (c := C) atTop
  intro n
  rw [Real.norm_eq_abs, abs_eq_self.mpr (l1 n)]
  simpa using hC n

lemma limiting_fourier_lim1_aux (hcheby : cheby f) (hx : 0 < x) (C : ℝ) (hC : 0 ≤ C) :
    Summable fun n ↦ ‖f n‖ / ↑n * (C / (1 + (1 / (2 * π) * Real.log (↑n / x)) ^ 2)) := by

  let a (n : ℕ) := (C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2) / ↑n)
  replace hcheby := hcheby.bigO

  have l1 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n : ℕ => (↑(n + 1) : ℝ)) :=
    hcheby.comp_tendsto <| tendsto_add_atTop_nat 1
  have l2 : shift (cumsum (‖f ·‖)) =O[atTop] (fun n => (n : ℝ)) :=
    l1.trans
      (by simpa using (isBigO_refl _ _).add <| isBigO_iff.mpr ⟨1, by simpa using ⟨1, by tauto⟩⟩)
  have l5 : BoundedAtFilter atTop (fun n : ℕ => C / (1 + (Real.log (↑n / x) / (2 * π)) ^ 2)) := by
    simp only [BoundedAtFilter]
    field_simp
    apply isBigO_of_le' (c := C) ; intro n
    have : 0 ≤ 2 ^ 2 * π ^ 2 + Real.log (n / x) ^ 2 := by positivity
    simp only [norm_div, norm_mul, norm_eq_abs, abs_eq_self.mpr hC, norm_pow,
      abs_eq_self.mpr pi_nonneg, abs_eq_self.mpr this, Pi.one_apply, one_mem,
      CStarRing.norm_of_mem_unitary, mul_one, ge_iff_le, Nat.abs_ofNat]
    apply div_le_of_le_mul₀ this hC
    rw [mul_add, ← mul_assoc]
    apply le_add_of_le_of_nonneg le_rfl
    positivity
  have l3 : a =O[atTop] (fun n => 1 / (n : ℝ)) := by
    simpa [a] using! IsBigO.mul l5 (isBigO_refl (fun n : ℕ => 1 / (n : ℝ)) _)
  have l4 : nnabla a =O[atTop] (fun n : ℕ => (n ^ 2 * (Real.log n) ^ 2)⁻¹) := by
    convert (nnabla_bound C hx).natCast ; simp [nnabla, a]

  simp_rw [div_mul_eq_mul_div, mul_div_assoc, one_mul]
  apply dirichlet_test'
  · intro n ; exact norm_nonneg _
  · intro n ; positivity
  · apply (l2.mul l3).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 1)
    intro x (hx : 1 ≤ x)
    have : x ≠ 0 := Nat.one_le_iff_ne_zero.mp hx
    simp [this]
  · have : ∀ᶠ n : ℕ in atTop, x ≤ n := by simpa using eventually_ge_atTop ⌈x⌉₊
    filter_upwards [this] with n hn
    have e1 : 0 < (n : ℝ) := by linarith
    have e2 : 1 ≤ n / x := (one_le_div hx).mpr hn
    have e3 := Nat.le_succ n
    gcongr
    refine div_nonneg (Real.log_nonneg e2) (by norm_num [pi_nonneg])
  · apply summable_of_isBigO_nat summable_inv_mul_log_sq
    apply (l2.mul l4).trans_eventuallyEq
    apply eventually_of_mem (Ici_mem_atTop 2)
    intro x (hx : 2 ≤ x)
    have : (x : ℝ) ≠ 0 := by simp ; linarith
    have : Real.log x ≠ 0 := by
      have ll : 2 ≤ (x : ℝ) := by simp [hx]
      simp
      grind
    field_simp

theorem limiting_fourier_lim1 (hcheby : cheby f) (ψ : W21) (hx : 0 < x) :
    Tendsto (fun σ' : ℝ ↦
        ∑' n, term f σ' n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x))) (𝓝[>] 1)
      (𝓝 (∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (n / x)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  have : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 0)
  refine tendsto_tsum_of_dominated_convergence
    (limiting_fourier_lim1_aux hcheby hx C this) (fun n => ?_) ?_
  · apply Tendsto.mul_const
    by_cases h : n = 0 <;> simp only [term, h, ↓reduceIte, CharP.cast_eq_zero, div_zero,
      tendsto_const_nhds_iff]
    refine tendsto_const_nhds.div ?_ (by simp [h])
    simpa using ((continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds).const_cpow
  · rw [eventually_nhdsWithin_iff]
    apply Eventually.of_forall
    intro σ' (hσ' : 1 < σ') n
    rw [norm_mul, ← nterm_eq_norm_term]
    refine mul_le_mul ?_ (hC _) (norm_nonneg _) (div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
    by_cases h : n = 0 <;> simp only [nterm, h, ↓reduceIte, CharP.cast_eq_zero, div_zero, le_refl]
    have : 1 ≤ (n : ℝ) := by simpa using! Nat.pos_iff_ne_zero.mpr h
    refine div_le_div₀ (norm_nonneg _) le_rfl (by simpa [Nat.pos_iff_ne_zero]) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le this hσ'.le

theorem limiting_fourier_lim2_aux (x : ℝ) (C : ℝ) :
    Integrable (fun t ↦ max |x| 1 * (C / (1 + (t / (2 * π)) ^ 2)))
      (Measure.restrict volume (Ici (-Real.log x))) := by
  simp_rw [div_eq_mul_inv C]
  exact (((integrable_inv_one_add_sq.comp_div
    (by simp [pi_ne_zero])).const_mul _).const_mul _).restrict

theorem limiting_fourier_lim2 (A : ℝ) (ψ : W21) (hx : 1 ≤ x) :
    Tendsto (fun σ' ↦ A * ↑(x ^ (1 - σ')) *
        ∫ u in Ici (-Real.log x), rexp (-u * (σ' - 1)) * 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))
      (𝓝[>] 1) (𝓝 (A * ∫ u in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)))) := by

  obtain ⟨C, hC⟩ := decay_bounds_cor ψ
  apply Tendsto.mul
  · suffices h : Tendsto (fun σ' : ℝ ↦ ofReal (x ^ (1 - σ'))) (𝓝[>] 1) (𝓝 1) by
      simpa using h.const_mul ↑A
    suffices h : Tendsto (fun σ' : ℝ ↦ x ^ (1 - σ')) (𝓝[>] 1) (𝓝 1) from
      (continuous_ofReal.tendsto 1).comp h
    have : Tendsto (fun σ' : ℝ ↦ σ') (𝓝 1) (𝓝 1) := fun _ a ↦ a
    have : Tendsto (fun σ' : ℝ ↦ 1 - σ') (𝓝[>] 1) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using this.const_sub 1)
    simpa using tendsto_const_nhds.rpow this (Or.inl (zero_lt_one.trans_le hx).ne.symm)
  · refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (limiting_fourier_lim2_aux x C) ?_
    · apply Eventually.of_forall ; intro σ'
      apply Continuous.aestronglyMeasurable
      have := continuous_FourierIntegral ψ
      continuity
    · apply eventually_of_mem (U := Ioo 1 2)
      · apply Ioo_mem_nhdsGT_of_mem ; simp
      · intro σ' ⟨h1, h2⟩
        rw [ae_restrict_iff' measurableSet_Ici]
        apply Eventually.of_forall
        intro t (ht : - Real.log x ≤ t)
        rw [norm_mul]
        have hdom_nonneg : 0 ≤ max |x| 1 := by
          exact (abs_nonneg x).trans (le_max_left _ _)
        refine mul_le_mul ?_ (hC _) (norm_nonneg _) hdom_nonneg
        simp only [neg_mul, ofReal_exp, ofReal_neg, ofReal_mul, ofReal_sub, ofReal_one, norm_exp,
          neg_re, mul_re, ofReal_re, sub_re, one_re, ofReal_im, sub_im, one_im, sub_self, mul_zero,
          sub_zero]
        have : -Real.log x * (σ' - 1) ≤ t * (σ' - 1) := mul_le_mul_of_nonneg_right ht (by linarith)
        have : -(t * (σ' - 1)) ≤ Real.log x * (σ' - 1) := by simpa using neg_le_neg this
        have := Real.exp_monotone this
        apply this.trans
        have l1 : σ' - 1 ≤ 1 := by linarith
        have : 0 ≤ Real.log x := Real.log_nonneg hx
        have := mul_le_mul_of_nonneg_left l1 this
        refine (Real.exp_monotone this).trans ?_
        have hxabs : |x| = x := abs_of_nonneg (zero_le_one.trans hx)
        calc
          Real.exp (Real.log x * 1) = |x| := by
            simpa [mul_one, hxabs] using (Real.exp_log (zero_lt_one.trans_le hx))
          _ ≤ max |x| 1 := le_max_left _ _
    · apply Eventually.of_forall
      intro x
      suffices h : Tendsto (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) (𝓝[>] 1) (𝓝 1) by
        simpa using h.mul_const _
      apply Tendsto.mono_left ?_ nhdsWithin_le_nhds
      suffices h : Continuous (fun n ↦ ((rexp (-x * (n - 1))) : ℂ)) by simpa using h.tendsto 1
      continuity

theorem limiting_fourier_lim3 (hG : ContinuousOn G {s | 1 ≤ s.re}) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    Tendsto (fun σ' : ℝ ↦ ∫ t : ℝ, G (σ' + t * I) * ψ t * x ^ (t * I)) (𝓝[>] 1)
      (𝓝 (∫ t : ℝ, G (1 + t * I) * ψ t * x ^ (t * I))) := by

  by_cases hh : tsupport ψ = ∅
  · simp [tsupport_eq_empty_iff.mp hh]
  obtain ⟨a₀, ha₀⟩ := Set.nonempty_iff_ne_empty.mpr hh

  let S : Set ℂ := reProdIm (Icc 1 2) (tsupport ψ)
  have l1 : IsCompact S := by
    refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, ?_⟩
    · exact isClosed_Icc.reProdIm (isClosed_tsupport ψ)
    · exact (Metric.isBounded_Icc 1 2).reProdIm ψ.h2.isBounded
  have l2 : S ⊆ {s : ℂ | 1 ≤ s.re} := fun z hz => (mem_reProdIm.mp hz).1.1
  have l3 : ContinuousOn (‖G ·‖) S := (hG.mono l2).norm
  have l4 : S.Nonempty := ⟨1 + a₀ * I, by simp [S, mem_reProdIm, ha₀]⟩
  obtain ⟨z, -, hmax⟩ := l1.exists_isMaxOn l4 l3
  let MG := ‖G z‖
  let bound (a : ℝ) : ℝ := MG * ‖ψ a‖

  apply tendsto_integral_filter_of_dominated_convergence (bound := bound)
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp)) ; intro u hu
    apply Continuous.aestronglyMeasurable
    apply Continuous.mul
    · exact (hG.comp_continuous (by fun_prop) (by simp [hu.1])).mul ψ.h1.continuous
    · apply Continuous.const_cpow (by fun_prop) ; simp ; linarith
  · apply eventually_of_mem (U := Icc 1 2) (Icc_mem_nhdsGT_of_mem (by simp))
    intro u hu
    apply Eventually.of_forall ; intro v
    by_cases h : v ∈ tsupport ψ
    · have r1 : u + v * I ∈ S := by simp [S, mem_reProdIm, hu.1, hu.2, h]
      have r2 := isMaxOn_iff.mp hmax _ r1
      have r4 : (x : ℂ) ≠ 0 := by simp ; linarith
      have r5 : arg x = 0 := by simp [arg_eq_zero_iff] ; linarith
      have r3 : ‖(x : ℂ) ^ (v * I)‖ = 1 := by simp [norm_cpow_of_ne_zero r4, r5]
      simp_rw [norm_mul, r3, mul_one]
      exact mul_le_mul_of_nonneg_right r2 (norm_nonneg _)
    · have : v ∉ Function.support ψ := fun a ↦ h (subset_tsupport ψ a)
      simp at this ; simp [this, bound]

  · suffices h : Continuous bound by exact h.integrable_of_hasCompactSupport ψ.h2.norm.mul_left
    have := ψ.h1.continuous ; fun_prop
  · apply Eventually.of_forall ; intro t
    apply Tendsto.mul_const
    apply Tendsto.mul_const
    refine (hG (1 + t * I) (by simp)).tendsto.comp <| tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_ofReal.tendsto _).add tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_of_forall (fun x (hx : 1 < x) => by simp [hx.le])

lemma limiting_fourier (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (ψ : CS 2 ℂ) (hx : 1 ≤ x) :
    ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π)) =
      ∫ (t : ℝ), (G (1 + t * I)) * (ψ t) * x ^ (t * I) := by

  have l1 := limiting_fourier_lim1 hcheby ψ (by linarith)
  have l2 := limiting_fourier_lim2 A ψ hx
  have l3 := limiting_fourier_lim3 hG ψ hx
  apply tendsto_nhds_unique_of_eventuallyEq (l1.sub l2) l3
  simpa [eventuallyEq_nhdsWithin_iff] using! Eventually.of_forall (limiting_fourier_aux hG' hf ψ hx)




lemma limiting_cor_aux {f : ℝ → ℂ} : Tendsto (fun x : ℝ ↦ ∫ t, f t * x ^ (t * I)) atTop (𝓝 0) := by

  have l1 : ∀ᶠ x : ℝ in atTop, ∀ t : ℝ, x ^ (t * I) = exp (log x * t * I) := by
    filter_upwards [eventually_ne_atTop 0, eventually_ge_atTop 0] with x hx hx' t
    rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx), ofReal_log hx'] ; ring_nf

  have l2 : ∀ᶠ x : ℝ in atTop, ∫ t, f t * x ^ (t * I) = ∫ t, f t * exp (log x * t * I) := by
    filter_upwards [l1] with x hx
    refine integral_congr_ae (Eventually.of_forall (fun x => by simp [hx]))

  simp_rw [tendsto_congr' l2]
  convert_to Tendsto (fun x => 𝓕 f (-Real.log x / (2 * π))) atTop (𝓝 0)
  · ext x
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1; ext t
    rw [smul_eq_mul, mul_comm (f t)]
    congr 2
    push_cast
    field_simp
  refine (Real.zero_at_infty_fourier f).comp <| Tendsto.mono_right ?_ _root_.atBot_le_cocompact
  exact (tendsto_neg_atBot_iff.mpr tendsto_log_atTop).atBot_mul_const (inv_pos.mpr two_pi_pos)

lemma limiting_cor (ψ : CS 2 ℂ) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  apply limiting_cor_aux.congr'
  filter_upwards [eventually_ge_atTop 1] with x hx using
    limiting_fourier hcheby hG hG' hf ψ hx |>.symm





lemma smooth_urysohn (a b c d : ℝ) (h1 : a < b) (h3 : c < d) : ∃ Ψ : ℝ → ℝ,
    (ContDiff ℝ ∞ Ψ) ∧ (HasCompactSupport Ψ) ∧
      Set.indicator (Set.Icc b c) 1 ≤ Ψ ∧ Ψ ≤ Set.indicator (Set.Ioo a d) 1 := by

  obtain ⟨ψ, l1, l2, l3, l4, -⟩ := smooth_urysohn_support_Ioo h1 h3
  refine ⟨ψ, l1, l2, l3, l4⟩



noncomputable def exists_trunc : trunc := by
  choose ψ h1 h2 h3 h4 using smooth_urysohn (-2) (-1) (1) (2) (by linarith) (by linarith)
  exact ⟨⟨ψ, h1.of_le (by norm_cast), h2⟩, h3, h4⟩

noncomputable def pp (a x : ℝ) : ℝ := a ^ 2 * (x + 1) ^ 2 + (1 - a) * (1 + a)

lemma pp_pos {a : ℝ} (ha : a ∈ Ioo (-1) 1) (x : ℝ) : 0 < pp a x := by
  simp only [pp]
  have : 0 < 1 - a := by linarith [ha.2]
  have : 0 < 1 + a := by linarith [ha.1]
  positivity

noncomputable def hh (a t : ℝ) : ℝ := (t * (1 + (a * log t) ^ 2))⁻¹

noncomputable def hh' (a t : ℝ) : ℝ := - pp a (log t) * hh a t ^ 2

lemma hh_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ hh a t := by dsimp only [hh] ; positivity

lemma hh_deriv (a : ℝ) {t : ℝ} (ht : t ≠ 0) : HasDerivAt (hh a) (hh' a t) t := by
  have e1 : t * (1 + (a * log t) ^ 2) ≠ 0 := mul_ne_zero ht (_root_.ne_of_lt (by positivity)).symm
  have l5 : HasDerivAt (fun t : ℝ => log t) t⁻¹ t := Real.hasDerivAt_log ht
  have l4 : HasDerivAt (fun t : ℝ => a * log t) (a * t⁻¹) t := l5.const_mul _
  have l3 : HasDerivAt (fun t : ℝ => (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t := by
    convert! l4.pow 2 using 1 ; ring
  have l2 : HasDerivAt (fun t : ℝ => 1 + (a * log t) ^ 2) (2 * a ^ 2 * t⁻¹ * log t) t :=
    l3.const_add _
  have l1 : HasDerivAt (fun t : ℝ => t * (1 + (a * log t) ^ 2))
      (1 + 2 * a ^ 2 * log t + a ^ 2 * log t ^ 2) t := by
    convert! (hasDerivAt_id' t).mul l2 using 1; field_simp; ring
  convert! l1.inv e1 using 1; simp only [hh', pp, hh]; field_simp; ring

lemma hh_continuous (a : ℝ) : ContinuousOn (hh a) (Ioi 0) :=
  fun t (ht : 0 < t) => (hh_deriv a ht.ne.symm).continuousAt.continuousWithinAt

lemma hh'_nonpos {a x : ℝ} (ha : a ∈ Ioo (-1) 1) : hh' a x ≤ 0 := by
  have := pp_pos ha (log x)
  simp only [hh', neg_mul, Left.neg_nonpos_iff, ge_iff_le]
  positivity

lemma hh_antitone {a : ℝ} (ha : a ∈ Ioo (-1) 1) : AntitoneOn (hh a) (Ioi 0) := by
  have l1 x (hx : x ∈ interior (Ioi 0)) :
      HasDerivWithinAt (hh a) (hh' a x) (interior (Ioi 0)) x := by
    have : x ≠ 0 := by contrapose! hx ; simp [hx]
    exact (hh_deriv a this).hasDerivWithinAt
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _) (hh_continuous _) l1
    (fun x _ => hh'_nonpos ha)

noncomputable def gg (x i : ℝ) : ℝ := 1 / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹

lemma gg_of_hh {x : ℝ} (hx : x ≠ 0) (i : ℝ) : gg x i = x⁻¹ * hh (1 / (2 * π)) (i / x) := by
  simp only [gg, hh]
  field_simp

lemma gg_le_one (i : ℕ) : gg x i ≤ 1 := by
  by_cases hi : i = 0 <;> simp only [gg, hi, CharP.cast_eq_zero, div_zero, one_div, mul_inv_rev,
    zero_div, Real.log_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, inv_one, mul_one, zero_le_one]
  have l1 : 1 ≤ (i : ℝ) := by simp ; omega
  have l2 : 1 ≤ 1 + (π⁻¹ * 2⁻¹ * Real.log (↑i / x)) ^ 2 := by
    simp only [le_add_iff_nonneg_right] ; positivity
  rw [← mul_inv] ; apply inv_le_one_of_one_le₀ ; simpa using mul_le_mul l1 l2 zero_le_one (by simp)

lemma one_div_two_pi_mem_Ioo : 1 / (2 * π) ∈ Ioo (-1) 1 := by
  constructor
  · trans 0
    · linarith
    · positivity
  · rw [div_lt_iff₀ (by positivity)]
    convert_to! 1 * 1 < 2 * π
    · simp
    · simp
    apply mul_lt_mul one_lt_two ?_ zero_lt_one zero_le_two
    trans 2
    · exact one_le_two
    · exact two_le_pi

lemma cancel_aux {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤ g (n - 1) * (C * n) + (C * (↑(n - 1 - 1) + 1) * g 0
      - C * (↑(n - 1 - 1) + 1) * g (n - 1) -
    ((n - 1 - 1) • (C * g 0) - ∑ x ∈ Finset.range (n - 1 - 1), C * g (x + 1))) := by

  have l1 (n : ℕ) :
      (g n - g (n + 1)) * ∑ i ∈ Finset.range (n + 1), f i ≤ (g n - g (n + 1)) * (C * (n + 1)) := by
    apply mul_le_mul le_rfl (by simpa using! hf' (n + 1)) (Finset.sum_nonneg' hf) ?_
    simp only [sub_nonneg] ; apply hg' ; simp
  have l2 (x : ℕ) : C * (↑(x + 1) + 1) - C * (↑x + 1) = C := by simp ; ring
  have l3 (n : ℕ) : 0 ≤ cumsum f n := Finset.sum_nonneg' hf

  convert_to ∑ i ∈ Finset.range n, (g i) • (f i) ≤ _
  · simp [mul_comm]
  rw [Finset.sum_range_by_parts, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp_rw [← neg_smul, neg_sub, smul_eq_mul]
  apply _root_.add_le_add
  · exact mul_le_mul le_rfl (hf' n) (l3 n) (hg _)
  · apply Finset.sum_le_sum (fun n _ => l1 n) |>.trans
    convert_to! ∑ i ∈ Finset.range (n - 1), (C * (↑i + 1)) • (g i - g (i + 1)) ≤ _
    · congr ; ext i ; simp ; ring
    rw [Finset.sum_range_by_parts]
    simp_rw [Finset.sum_range_sub', l2, smul_sub, smul_eq_mul, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range]
    apply le_of_eq ; ring_nf

lemma sum_range_succ (a : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, a (i + 1) = (∑ i ∈ Finset.range (n + 1), a i) - a 0 := by
  have := Finset.sum_range_sub a n
  rw [Finset.sum_sub_distrib, sub_eq_iff_eq_add] at this
  rw [Finset.sum_range_succ, this] ; ring

lemma cancel_aux' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i * g i ≤
        C * n * g (n - 1)
      + C * cumsum g (n - 1 - 1 + 1)
      - C * (↑(n - 1 - 1) + 1) * g (n - 1)
      := by
  have := cancel_aux hf hg hf' hg' n
  simp only [nsmul_eq_mul, ← Finset.mul_sum, sum_range_succ] at this
  convert this using 1 ; unfold cumsum ; ring

lemma cancel_main' {C : ℝ} {f g : ℕ → ℝ} (hf : 0 ≤ f) (hf0 : f 0 = 0) (hg : 0 ≤ g)
    (hf' : ∀ n, cumsum f n ≤ C * n) (hg' : Antitone g) (n : ℕ) :
    cumsum (f * g) n ≤ C * cumsum g n := by
  match n with
  | 0 => simp [cumsum]
  | 1 => specialize hg 0 ; specialize hf' 1 ; simp only [cumsum, Finset.range_one,
    Finset.sum_singleton, hf0, Nat.cast_one, mul_one, Pi.zero_apply, Pi.mul_apply, zero_mul,
    ge_iff_le] at hf' hg ⊢ ; positivity
  | n + 2 => convert! cancel_aux' hf hg hf' hg' (n + 2) using 1 ; simp [cumsum_succ] ; ring

theorem sum_le_integral {x₀ : ℝ} {f : ℝ → ℝ} {n : ℕ} (hf : AntitoneOn f (Ioc x₀ (x₀ + n)))
    (hfi : IntegrableOn f (Icc x₀ (x₀ + n))) :
    (∑ i ∈ Finset.range n, f (x₀ + ↑(i + 1))) ≤ ∫ x in x₀..x₀ + n, f x := by

  cases n with simp only [Nat.cast_add, Nat.cast_one, CharP.cast_eq_zero, add_zero,
      lt_self_iff_false, not_false_eq_true,
    Ioc_eq_empty, Finset.range_zero, Nat.cast_add, Nat.cast_one, Finset.sum_empty,
    intervalIntegral.integral_same, le_refl] at hf ⊢
  | succ n =>
  have : Finset.range (n + 1) = {0} ∪ Finset.Ico 1 (n + 1) := by
    ext i ; by_cases hi : i = 0 <;> simp [hi] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, and_true, not_false_eq_true,
    Finset.sum_insert, CharP.cast_eq_zero, zero_add, ge_iff_le]

  have l4 : IntervalIntegrable f volume x₀ (x₀ + 1) := by
    apply IntegrableOn.intervalIntegrable
    simp only [le_add_iff_nonneg_right, zero_le_one, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc le_rfl
    simp
  have l5 x (hx : x ∈ Ioc x₀ (x₀ + 1)) : (fun x ↦ f (x₀ + 1)) x ≤ f x := by
    rcases hx with ⟨hx1, hx2⟩
    refine hf ⟨hx1, by linarith⟩ ⟨by linarith, by linarith⟩ hx2
  have l6 : ∫ x in x₀..x₀ + 1, f (x₀ + 1) = f (x₀ + 1) := by simp

  have l1 : f (x₀ + 1) ≤ ∫ x in x₀..x₀ + 1, f x := by
    rw [← l6] ; apply intervalIntegral.integral_mono_ae_restrict (by linarith) (by simp) l4
    apply eventually_of_mem _ l5
    have : (Ioc x₀ (x₀ + 1))ᶜ ∩ Icc x₀ (x₀ + 1) = {x₀} := by simp [← sdiff_eq_compl_inter]
    rw [mem_ae_iff, Measure.restrict_apply measurableSet_Ioc.compl, this]
    simp

  have l2 : AntitoneOn (fun x ↦ f (x₀ + x)) (Icc 1 ↑(n + 1)) := by
    intro u ⟨hu1, _⟩ v ⟨_, hv2⟩ huv ; push_cast at hv2
    refine hf ⟨?_, ?_⟩ ⟨?_, ?_⟩ ?_ <;> linarith

  have l3 := @AntitoneOn.sum_le_integral_Ico 1 (n + 1) (fun x => f (x₀ + x)) (by simp)
    (by simpa using l2)

  simp only [Nat.cast_add, Nat.cast_one, intervalIntegral.integral_comp_add_left] at l3
  convert! _root_.add_le_add l1 l3

  have := @intervalIntegral.integral_comp_mul_add ℝ _ _ 1 (n + 1) 1 f one_ne_zero x₀
  rw [intervalIntegral.integral_add_adjacent_intervals]
  · exact l4
  · apply IntegrableOn.intervalIntegrable
    simp only [add_le_add_iff_left, le_add_iff_nonneg_left, Nat.cast_nonneg, uIcc_of_le]
    apply hfi.mono_set
    apply Icc_subset_Icc
    · linarith
    · simp

lemma hh_integrable_aux (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0)) ∧
    (∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π) := by

  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  simp only [hh]

  let g (x : ℝ) := (a * c / b) * Real.arctan (b * log (x / c))
  let g₀ (x : ℝ) := if x = 0 then ((a * c / b) * (- (π / 2))) else g x
  let g' (x : ℝ) := a * (x / c * (1 + (b * Real.log (x / c)) ^ 2))⁻¹

  have l3 (x) (hx : 0 < x) : HasDerivAt Real.log x⁻¹ x := by apply Real.hasDerivAt_log (by linarith)
  have l4 (x) : HasDerivAt (fun t => t / c) (1 / c) x := (hasDerivAt_id x).div_const c
  have l2 (x) (hx : 0 < x) : HasDerivAt (fun t => log (t / c)) x⁻¹ x := by
    have := @HasDerivAt.comp _ _ _ _ _ _ (fun t => t / c) _ _ _  (l3 (x / c) (by positivity)) (l4 x)
    convert! this using 1 ; field_simp
  have l5 (x) (hx : 0 < x) := (l2 x hx).const_mul b
  have l1 (x) (hx : 0 < x) := (l5 x hx).arctan
  have l6 (x) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    convert! (l1 x hx).const_mul (a * c / b) using 1
    simp only [g']
    field_simp
  have key (x) (hx : 0 < x) : HasDerivAt g₀ (g' x) x := by
    apply (l6 x hx).congr_of_eventuallyEq
    apply eventually_of_mem <| Ioi_mem_nhds hx
    intro y (hy : 0 < y)
    simp [g₀, hy.ne.symm]

  have k1 : Tendsto g₀ atTop (𝓝 ((a * c / b) * (π / 2))) := by
    have : g =ᶠ[atTop] g₀ := by
      apply eventually_of_mem (Ioi_mem_atTop 0)
      intro y (hy : 0 < y)
      simp [g₀, hy.ne.symm]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atTop hb
    apply tendsto_log_atTop.comp
    apply Tendsto.atTop_div_const hc
    apply tendsto_id

  have k2 : Tendsto g₀ (𝓝[>] 0) (𝓝 (g₀ 0)) := by
    have : g =ᶠ[𝓝[>] 0] g₀ := by
      apply eventually_of_mem self_mem_nhdsWithin
      intro x (hx : 0 < x) ; simp [g₀, hx.ne.symm]
    simp only [g₀]
    apply Tendsto.congr' this
    apply Tendsto.const_mul
    apply (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
    apply Tendsto.const_mul_atBot hb
    apply tendsto_log_nhdsGT_zero.comp
    rw [Metric.tendsto_nhdsWithin_nhdsWithin]
    intro ε hε
    refine ⟨c * ε, by positivity, fun x hx1 hx2 => ⟨?_, ?_⟩⟩
    · simp only [mem_Ioi] at hx1 ⊢ ; positivity
    · simp only [dist_zero_right, norm_eq_abs, norm_div, abs_eq_self.mpr hc.le] at hx2 ⊢
      rwa [div_lt_iff₀ hc, mul_comm]

  have k3 : ContinuousWithinAt g₀ (Ici 0) 0 := by
    rw [Metric.continuousWithinAt_iff]
    rw [Metric.tendsto_nhdsWithin_nhds] at k2
    peel k2 with ε hε δ hδ x h
    intro (hx : 0 ≤ x)
    have := le_iff_lt_or_eq.mp hx
    cases this with
    | inl hx => exact h hx
    | inr hx => simp [g₀, hx.symm, hε]

  have k4 : ∀ x ∈ Ioi 0, 0 ≤ g' x := by
    intro x (hx : 0 < x) ; simp only [mul_inv_rev, inv_div, g'] ; positivity

  constructor
  · convert_to IntegrableOn g' _
    exact integrableOn_Ioi_deriv_of_nonneg k3 key k4 k1
  · have := integral_Ioi_of_hasDerivAt_of_nonneg k3 key k4 k1
    simp only [mul_inv_rev, inv_div, mul_neg, ↓reduceIte, sub_neg_eq_add, g', g₀] at this ⊢
    convert this using 1 ; field_simp ; ring

lemma hh_integrable (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    IntegrableOn (fun t ↦ a * hh b (t / c)) (Ici 0) :=
  hh_integrable_aux ha hb hc |>.1

lemma hh_integral (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∫ (t : ℝ) in Ioi 0, a * hh b (t / c) = a * c / b * π :=
  hh_integrable_aux ha hb hc |>.2

lemma hh_integral' : ∫ t in Ioi 0, hh (1 / (2 * π)) t = 2 * π ^ 2 := by
  have := hh_integral (a := 1) (b := 1 / (2 * π)) (c := 1)
    (by positivity) (by positivity) (by positivity)
  convert this using 1 <;> simp ; ring

lemma bound_sum_log {C : ℝ} (hf0 : f 0 = 0) (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let ggg (i : ℕ) : ℝ := if i = 0 then 1 else gg x i

  have l0 : x ≠ 0 := by linarith
  have l1 i : 0 ≤ ggg i := by by_cases hi : i = 0 <;> simp only [gg, one_div, mul_inv_rev, hi,
    ↓reduceIte, zero_le_one, ggg] ; positivity
  have l2 : Antitone ggg := by
    intro i j hij ; by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hj, ↓reduceIte, hi,
      le_refl, ggg]
    · exact gg_le_one _
    · omega
    · simp only [gg_of_hh l0]
      gcongr
      apply hh_antitone one_div_two_pi_mem_Ioo
      · simp only [mem_Ioi] ; positivity
      · simp only [mem_Ioi] ; positivity
      · gcongr
  have l3 : 0 ≤ C := by simpa [cumsum, hf0] using hf 1

  have l4 : 0 ≤ ∫ (t : ℝ) in Ioi 0, hh (π⁻¹ * 2⁻¹) t :=
    setIntegral_nonneg measurableSet_Ioi (fun x hx => hh_nonneg _ (LT.lt.le hx))

  have l5 {n : ℕ} : AntitoneOn (fun t ↦ x⁻¹ * hh (1 / (2 * π)) (t / x)) (Ioc 0 n) := by
    intro u ⟨hu1, _⟩ v ⟨hv1, _⟩ huv
    simp only
    apply mul_le_mul le_rfl ?_ (hh_nonneg _ (by positivity)) (by positivity)
    apply hh_antitone one_div_two_pi_mem_Ioo (by simp only [mem_Ioi] ; positivity)
      (by simp only [mem_Ioi] ; positivity)
    apply (div_le_div_iff_of_pos_right (by positivity)).mpr huv

  have l6 {n : ℕ} : IntegrableOn (fun t ↦ x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (Icc 0 n) volume := by
    apply IntegrableOn.mono_set
      (hh_integrable (by positivity) (by positivity) (by positivity)) Icc_subset_Ici_self

  apply Real.tsum_le_of_sum_range_le (fun n => by positivity) ; intro n
  convert_to! ∑ i ∈ Finset.range n, ‖f i‖ * ggg i ≤ _
  · congr ; ext i
    by_cases hi : i = 0
    · simp [hi, hf0]
    · simp only [gg, hi, ↓reduceIte, ggg]
      field_simp

  apply cancel_main' (fun _ => norm_nonneg _) (by simp [hf0]) l1 hf l2 n |>.trans
  gcongr ; simp only [cumsum, gg_of_hh l0, one_div, mul_inv_rev, ggg]

  by_cases hn : n = 0
  · simp only [hn, Finset.range_zero, Finset.sum_empty] ; positivity
  replace hn : 0 < n := by omega
  have : Finset.range n = {0} ∪ Finset.Ico 1 n := by
    ext i ; simp ; by_cases hi : i = 0 <;> simp [hi, hn] ; omega
  simp only [this, Finset.singleton_union, Finset.mem_Ico, nonpos_iff_eq_zero, one_ne_zero,
    false_and, not_false_eq_true, Finset.sum_insert, ↓reduceIte, add_le_add_iff_left, ge_iff_le]
  convert_to! ∑ x_1 ∈ Finset.Ico 1 n, x⁻¹ * hh (π⁻¹ * 2⁻¹) (↑x_1 / x) ≤ _
  · apply Finset.sum_congr rfl (fun i hi => ?_)
    simp at hi
    have : i ≠ 0 := by omega
    simp [this]
  simp_rw [Finset.sum_Ico_eq_sum_range, add_comm 1]
  have := @sum_le_integral 0 (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t / x)) (n - 1)
    (by simpa using l5) (by simpa using l6)
  simp only [zero_add] at this
  apply this.trans
  rw [@intervalIntegral.integral_comp_div ℝ _ _ 0 ↑(n - 1) x (fun t => x⁻¹ * hh (π⁻¹ * 2⁻¹) (t)) l0]
  simp only [zero_div, intervalIntegral.integral_const_mul, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ l0, one_mul]
  have : (0 : ℝ) ≤ ↑(n - 1) / x := by positivity
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc]
  simp only [this, ↓reduceIte, uIoc_of_le, smul_eq_mul, one_mul, ge_iff_le]
  apply integral_mono_measure
  · apply Measure.restrict_mono Ioc_subset_Ioi_self le_rfl
  · apply eventually_of_mem (self_mem_ae_restrict measurableSet_Ioi)
    intro x (hx : 0 < x)
    apply hh_nonneg _ hx.le
  · have := (@hh_integrable 1 (1 / (2 * π)) 1 (by positivity) (by positivity) (by positivity))
    simpa using! this.mono_set Ioi_subset_Ici_self

lemma bound_sum_log0 {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤
      C * (1 + ∫ t in Ioi 0, hh (1 / (2 * π)) t) := by

  let f0 i := if i = 0 then 0 else f i
  have l1 : chebyWith C f0 := by
    intro n ; refine Finset.sum_le_sum (fun i _ => ?_) |>.trans (hf n)
    by_cases hi : i = 0 <;> simp [hi, f0]
  have l2 i : ‖f i‖ / i = ‖f0 i‖ / i := by by_cases hi : i = 0 <;> simp [hi, f0]
  simp_rw [l2] ; apply bound_sum_log rfl l1 hx

lemma bound_sum_log' {C : ℝ} (hf : chebyWith C f) {x : ℝ} (hx : 1 ≤ x) :
    ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ ≤ C * (1 + 2 * π ^ 2) := by
  simpa only [hh_integral'] using bound_sum_log0 hf hx

variable (f x) in
lemma summable_fourier_aux (ψ : W21) (i : ℕ) :
    ‖f i / i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (i / x))‖ ≤
      W21.norm ψ * (‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹) := by
  convert! mul_le_mul_of_nonneg_left (decay_bounds_key ψ (1 / (2 * π) * log (i / x)))
    (norm_nonneg (f i / i)) using 1
  · simp
  · change _ = _ * (W21.norm ψ * _)
    simp only [W21.norm, mul_inv_rev, one_div, Complex.norm_div, RCLike.norm_natCast]
    ring

lemma summable_fourier (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _) l6
    (by simpa using l5.const_smul (W21.norm ψ))

lemma bound_I1 (x : ℝ) (hx : 0 < x) (ψ : W21) (hcheby : cheby f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
    W21.norm ψ • ∑' i, ‖f i‖ / i * (1 + (1 / (2 * π) * log (i / x)) ^ 2)⁻¹ := by

  have l5 : Summable fun i ↦ ‖f i‖ / ↑i * ((1 + (1 / (2 * ↑π) * ↑(Real.log (↑i / x))) ^ 2)⁻¹) := by
    simpa using limiting_fourier_lim1_aux hcheby hx 1 (zero_le_one' ℝ)
  have l6 := summable_fourier_aux x f ψ
  have l1 : Summable fun i ↦ ‖f i / ↑i * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑i / x))‖ := by
    exact summable_fourier x hx ψ hcheby
  apply (norm_tsum_le_tsum_norm l1).trans
  simpa only [← Summable.tsum_const_smul _ l5] using!
    Summable.tsum_mono l1 (by simpa using l5.const_smul (W21.norm ψ)) l6

lemma bound_I1' {C : ℝ} (x : ℝ) (hx : 1 ≤ x) (ψ : W21) (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x))‖ ≤
      W21.norm ψ * C * (1 + 2 * π ^ 2) := by

  apply bound_I1 x (by linarith) ψ ⟨_, hcheby⟩ |>.trans
  rw [smul_eq_mul, mul_assoc]
  apply mul_le_mul le_rfl (bound_sum_log' hcheby hx) ?_ W21.norm_nonneg
  apply tsum_nonneg (fun i => by positivity)

lemma bound_I2 (x : ℝ) (ψ : W21) :
    ‖∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤ W21.norm ψ * (2 * π ^ 2) := by

  have key a : ‖𝓕 (ψ : ℝ → ℂ) (a / (2 * π))‖ ≤ W21.norm ψ * (1 + (a / (2 * π)) ^ 2)⁻¹ :=
    decay_bounds_key ψ _
  have twopi : 0 ≤ 2 * π := by simp [pi_nonneg]
  have l3 : Integrable (fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹) :=
    integrable_inv_one_add_sq.comp_div (by norm_num [pi_ne_zero])
  have l2 : IntegrableOn (fun i ↦ W21.norm ψ * (1 + (i / (2 * π)) ^ 2)⁻¹) (Ici (-Real.log x)) := by
    exact (l3.const_mul _).integrableOn
  have l1 : IntegrableOn (fun i ↦ ‖𝓕 (ψ : ℝ → ℂ) (i / (2 * π))‖) (Ici (-Real.log x)) := by
    refine ((l3.const_mul (W21.norm ψ)).mono' ?_ ?_).integrableOn
    · apply Continuous.aestronglyMeasurable ; have := continuous_FourierIntegral ψ ; fun_prop
    · simp only [norm_norm, key] ; simp
  have l5 : 0 ≤ᵐ[volume] fun a ↦ (1 + (a / (2 * π)) ^ 2)⁻¹ := by
    apply Eventually.of_forall ; intro x ; positivity
  refine (norm_integral_le_integral_norm _).trans <| (setIntegral_mono l1 l2 key).trans ?_
  rw [integral_const_mul] ; gcongr
  · apply W21.norm_nonneg
  refine (setIntegral_le_integral l3 l5).trans ?_
  rw [Measure.integral_comp_div (fun x => (1 + x ^ 2)⁻¹) (2 * π)]
  simp [abs_eq_self.mpr twopi] ; ring_nf ; rfl

lemma bound_main {C : ℝ} (A : ℂ) (x : ℝ) (hx : 1 ≤ x) (ψ : W21)
    (hcheby : chebyWith C f) :
    ‖∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))‖ ≤
      W21.norm ψ * (C * (1 + 2 * π ^ 2) + ‖A‖ * (2 * π ^ 2)) := by

  have l1 := bound_I1' x hx ψ hcheby
  have l2 := mul_le_mul (le_refl ‖A‖) (bound_I2 x ψ) (by positivity) (by positivity)
  apply norm_sub_le _ _ |>.trans ; rw [norm_mul]
  convert _root_.add_le_add l1 l2 using 1 ; ring


lemma limiting_cor_W21 (ψ : W21) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) := by

  -- Shorter notation for clarity
  let S1 x (ψ : ℝ → ℂ) := ∑' (n : ℕ), f n / ↑n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * Real.log (↑n / x))
  let S2 x (ψ : ℝ → ℂ) := ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))
  let S x ψ := S1 x ψ - S2 x ψ ; change Tendsto (fun x ↦ S x ψ) atTop (𝓝 0)

  -- Build the truncation
  obtain g := exists_trunc
  let Ψ R := g.scale R * ψ
  have key R : Tendsto (fun x ↦ S x (Ψ R)) atTop (𝓝 0) := limiting_cor (Ψ R) hf hcheby hG hG'

  -- Choose the truncation radius
  obtain ⟨C, hcheby⟩ := hcheby
  have hC : 0 ≤ C := by
    have : ‖f 0‖ ≤ C := by simpa [cumsum] using hcheby 1
    have : 0 ≤ ‖f 0‖ := by positivity
    linarith
  have key2 : Tendsto (fun R ↦ W21.norm (ψ - Ψ R)) atTop (𝓝 0) := W21_approximation ψ g
  simp_rw [Metric.tendsto_nhds] at key key2 ⊢ ; intro ε hε
  let M := C * (1 + 2 * π ^ 2) + ‖(A : ℂ)‖ * (2 * π ^ 2)
  obtain ⟨R, hRψ⟩ := (key2 ((ε / 2) / (1 + M)) (by positivity)).exists
  simp only [dist_zero_right, Real.norm_eq_abs, abs_eq_self.mpr W21.norm_nonneg] at hRψ key

  -- Apply the compact support case
  filter_upwards [eventually_ge_atTop 1, key R (ε / 2) (by positivity)] with x hx key

  -- Control the tail term
  have key3 : ‖S x (ψ - Ψ R)‖ < ε / 2 := by
    have : ‖S x _‖ ≤ _ * M := @bound_main f C A x hx (ψ - Ψ R) hcheby
    apply this.trans_lt
    apply (mul_le_mul (d := 1 + M) le_rfl (by simp) (by positivity) W21.norm_nonneg).trans_lt
    have : 0 < 1 + M := by positivity
    convert! (mul_lt_mul_iff_left₀ this).mpr hRψ using 1 ; field_simp

  -- Conclude the proof
  have S1_sub_1 x : 𝓕 (⇑ψ - ⇑(Ψ R)) x = 𝓕 (ψ : ℝ → ℂ) x - 𝓕 ⇑(Ψ R) x := by
    have l1 : AEStronglyMeasurable (fun x_1 : ℝ ↦ cexp (-(2 * ↑π * (↑x_1 * ↑x) * I))) volume := by
      refine (Continuous.mul ?_ continuous_const).neg.cexp.aestronglyMeasurable
      apply continuous_const.mul <| contDiff_ofReal.continuous.mul continuous_const
    simp only [Real.fourier_eq', neg_mul, RCLike.inner_apply', conj_trivial, ofReal_neg,
      ofReal_mul, ofReal_ofNat, Pi.sub_apply, smul_eq_mul, mul_sub]
    apply integral_sub
    · apply ψ.hf.bdd_mul (c := 1) l1 ; simp [Complex.norm_exp]
    · apply (Ψ R : W21) |>.hf |>.bdd_mul (c := 1) l1
      simp [Complex.norm_exp]

  have S1_sub : S1 x (ψ - Ψ R) = S1 x ψ - S1 x (Ψ R) := by
    simp only [one_div, mul_inv_rev, S1_sub_1, mul_sub, S1] ; apply Summable.tsum_sub
    · have := summable_fourier x (by positivity) ψ ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using this
    · have := summable_fourier x (by positivity) (Ψ R) ⟨_, hcheby⟩
      rw [summable_norm_iff] at this
      simpa using! this

  have S2_sub : S2 x (ψ - Ψ R) = S2 x ψ - S2 x (Ψ R) := by
    simp only [S1_sub_1, S2] ; rw [integral_sub]
    · ring
    · exact ψ.integrable_fourier (by positivity) |>.restrict
    · exact (Ψ R : W21).integrable_fourier (by positivity) |>.restrict

  have S_sub : S x (ψ - Ψ R) = S x ψ - S x (Ψ R) := by simp [S, S1_sub, S2_sub] ; ring
  simpa [S_sub, Ψ] using norm_add_le _ _ |>.trans_lt (_root_.add_lt_add key3 key)

lemma limiting_cor_schwartz (ψ : 𝓢(ℝ, ℂ)) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun x : ℝ ↦ ∑' n, f n / n * 𝓕 (ψ : ℝ → ℂ) (1 / (2 * π) * log (n / x)) -
      A * ∫ u in Set.Ici (-log x), 𝓕 (ψ : ℝ → ℂ) (u / (2 * π))) atTop (𝓝 0) :=
  limiting_cor_W21 ψ hf hcheby hG hG'





-- just the surjectivity is stated here, as this is all that is needed for the current
-- application, but perhaps one should state and prove bijectivity instead

lemma fourier_surjection_on_schwartz (f : 𝓢(ℝ, ℂ)) : ∃ g : 𝓢(ℝ, ℂ), 𝓕 g = f := by
  refine ⟨𝓕⁻ f, ?_⟩
  exact FourierTransform.fourier_fourierInv_eq f




noncomputable def toSchwartz (f : ℝ → ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : HasCompactSupport f) : 𝓢(ℝ, ℂ) where
  toFun := f
  smooth' := h1
  decay' k n := by
    have l1 : Continuous (fun x => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) := by
      have : ContDiff ℝ ∞ (iteratedFDeriv ℝ n f) := h1.iteratedFDeriv_right (mod_cast le_top)
      exact Continuous.mul (by continuity) this.continuous.norm
    have l2 : HasCompactSupport (fun x ↦ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f x‖) :=
      (h2.iteratedFDeriv _).norm.mul_left
    simpa using l1.bounded_above_of_compact_support l2

@[simp] lemma toSchwartz_apply (f : ℝ → ℂ) {h1 h2 x} : SchwartzMap.mk f h1 h2 x = f x := rfl

lemma comp_exp_support0 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in 𝓝 0, Ψ x = 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => lt_irrefl 0 <| mem_Ioi.mp (hplus h))

lemma comp_exp_support1 {Ψ : ℝ → ℂ} (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    ∀ᶠ x in atBot, Ψ (exp x) = 0 :=
  Real.tendsto_exp_atBot <| comp_exp_support0 hplus

lemma comp_exp_support2 {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ) :
    ∀ᶠ (x : ℝ) in atTop, (Ψ ∘ rexp) x = 0 := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop] at hsupp
  exact Real.tendsto_exp_atTop hsupp.2

theorem comp_exp_support {Ψ : ℝ → ℂ} (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) : HasCompactSupport (Ψ ∘ rexp) := by
  simp only [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact,
    cocompact_eq_atBot_atTop]
  exact ⟨comp_exp_support1 hplus, comp_exp_support2 hsupp⟩

lemma wiener_ikehara_smooth_aux (l0 : Continuous Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) (x : ℝ) (hx : 0 < x) :
    ∫ (u : ℝ) in Ioi (-Real.log x), ↑(rexp u) * Ψ (rexp u) = ∫ (y : ℝ) in Ioi (1 / x), Ψ y := by

  have l1 : ContinuousOn rexp (Ici (-Real.log x)) := by fun_prop
  have l2 : Tendsto rexp atTop atTop := Real.tendsto_exp_atTop
  have l3 t (_ : t ∈ Ioi (-log x)) : HasDerivWithinAt rexp (rexp t) (Ioi t) t :=
    (Real.hasDerivAt_exp t).hasDerivWithinAt
  have l4 : ContinuousOn Ψ (rexp '' Ioi (-Real.log x)) := by fun_prop
  have l5 : IntegrableOn Ψ (rexp '' Ici (-Real.log x)) volume :=
    (l0.integrable_of_hasCompactSupport hsupp).integrableOn
  have l6 : IntegrableOn (fun x ↦ rexp x • (Ψ ∘ rexp) x) (Ici (-Real.log x)) volume := by
    refine (Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_).integrableOn
    change HasCompactSupport (rexp • (Ψ ∘ rexp))
    exact (comp_exp_support hsupp hplus).smul_left
  have := MeasureTheory.integral_deriv_smul_comp_Ioi l1 l2 l3 l4 l5 l6
  simpa [Real.exp_neg, Real.exp_log hx] using this

theorem wiener_ikehara_smooth_sub (h1 : Integrable Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Ioi 0) :
    Tendsto (fun x ↦ (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  obtain ⟨ε, hε, hh⟩ := Metric.eventually_nhds_iff.mp <| comp_exp_support0 hplus
  apply tendsto_nhds_of_eventually_eq ; filter_upwards [eventually_gt_atTop ε⁻¹] with x hxε

  have l1 : Integrable (indicator (Ioi x⁻¹) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi
  have l2 : Integrable (indicator (Ioi 0) (fun x : ℝ => Ψ x)) := h1.indicator measurableSet_Ioi

  simp_rw [← MeasureTheory.integral_indicator measurableSet_Ioi, ← mul_sub, ← integral_sub l1 l2]
  simp only [mul_eq_zero, ofReal_eq_zero]
  right
  apply MeasureTheory.integral_eq_zero_of_ae
  apply Eventually.of_forall
  intro t
  simp only [Pi.zero_apply]

  have hε' : 0 < ε⁻¹ := by positivity
  have hx : 0 < x := by linarith
  have hx' : 0 < x⁻¹ := by positivity
  have hεx : x⁻¹ < ε := (inv_lt_comm₀ hε hx).mp hxε

  have l3 : Ioi 0 = Ioc 0 x⁻¹ ∪ Ioi x⁻¹ := by
    ext t ; simp only [mem_Ioi, mem_union, mem_Ioc] ; constructor <;> intro h
    · simp [h, le_or_gt]
    · cases h with
      | inl h => exact h.1
      | inr h => exact hx'.trans h
  have l4 : Disjoint (Ioc 0 x⁻¹) (Ioi x⁻¹) := by simp
  have l5 := Set.indicator_union_of_disjoint l4 Ψ
  rw [l3, l5]
  simp only
  rw [add_comm, sub_add_cancel_left]
  by_cases ht : t ∈ Ioc 0 x⁻¹
  · simp only [ht, indicator_of_mem, neg_eq_zero]
    apply hh ; simp only [mem_Ioc, dist_zero_right, norm_eq_abs] at ht ⊢
    apply hεx.trans_le'
    rw [abs_le] ; constructor <;> linarith
  simp [ht]



lemma wiener_ikehara_smooth (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x - A * ∫ y in Set.Ioi 0, Ψ y)
      atTop (𝓝 0) := by

  let h (x : ℝ) : ℂ := rexp (2 * π * x) * Ψ (exp (2 * π * x))
  have h1 : ContDiff ℝ ∞ h := by
    have : ContDiff ℝ ∞ (fun x : ℝ => (rexp (2 * π * x))) := (contDiff_const.mul contDiff_id).exp
    exact (contDiff_ofReal.comp this).mul (hsmooth.comp this)
  have h2 : HasCompactSupport h := by
    have : 2 * π ≠ 0 := by simp [pi_ne_zero]
    simpa using! (comp_exp_support hsupp hplus).comp_smul this |>.mul_left
  obtain ⟨g, hg⟩ := fourier_surjection_on_schwartz (toSchwartz h h1 h2)

  have l1 {y} (hy : 0 < y) : y * Ψ y = 𝓕 g (1 / (2 * π) * Real.log y) := by
    simp only [one_div, mul_inv_rev, hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat,
      toSchwartz_apply, ofReal_inv, h]
    field_simp
    norm_cast
    rw [Real.exp_log hy]

  have key := limiting_cor_schwartz g hf hcheby hG hG'

  have l2 : ∀ᶠ x in atTop, ∑' (n : ℕ), f n / ↑n * 𝓕 g (1 / (2 * π) * Real.log (↑n / x)) =
      ∑' (n : ℕ), f n * Ψ (↑n / x) / x := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr ; ext n
    by_cases hn : n = 0
    · simp [hn, (comp_exp_support0 hplus).self_of_nhds]
    rw [← l1 (by positivity)]
    have : (n : ℂ) ≠ 0 := by simpa using hn
    have : (x : ℂ) ≠ 0 := by simpa using hx.ne.symm
    simp only [ofReal_div, ofReal_natCast]
    field_simp

  have l3 : ∀ᶠ x in atTop, ↑A * ∫ (u : ℝ) in Ici (-Real.log x), 𝓕 g (u / (2 * π)) =
      ↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y := by
    filter_upwards [eventually_gt_atTop 0] with x hx
    congr 1
    simp only [hg, toSchwartz, ofReal_exp, ofReal_mul, ofReal_ofNat, toSchwartz_apply,
      ofReal_div, h]
    norm_cast ; field_simp; norm_cast
    rw [MeasureTheory.integral_Ici_eq_integral_Ioi]
    exact wiener_ikehara_smooth_aux hsmooth.continuous hsupp hplus x hx

  have l4 : Tendsto (fun x => (↑A * ∫ (y : ℝ) in Ioi x⁻¹, Ψ y) - ↑A * ∫ (y : ℝ) in Ioi 0, Ψ y)
      atTop (𝓝 0) := by
    exact wiener_ikehara_smooth_sub (hsmooth.continuous.integrable_of_hasCompactSupport hsupp) hplus

  simpa [tsum_div_const] using (key.congr' <| EventuallyEq.sub l2 l3) |>.add l4



lemma wiener_ikehara_smooth' (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ')) (hcheby : cheby f)
    (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) :=
  tendsto_sub_nhds_zero_iff.mp <| wiener_ikehara_smooth hf hcheby hG hG' hsmooth hsupp hplus

local instance {E : Type*} : Coe (E → ℝ) (E → ℂ) := ⟨fun f n => f n⟩

lemma wiener_ikehara_smooth_real {f : ℕ → ℝ} {Ψ : ℝ → ℝ}
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re})
    (hsmooth : ContDiff ℝ ∞ Ψ) (hsupp : HasCompactSupport Ψ)
    (hplus : closure (Function.support Ψ) ⊆ Set.Ioi 0) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * Ψ (n / x)) / x) atTop (nhds (A * ∫ y in Set.Ioi 0, Ψ y)) := by

  let Ψ' := ofReal ∘ Ψ
  have l1 : ContDiff ℝ ∞ Ψ' := contDiff_ofReal.comp hsmooth
  have l2 : HasCompactSupport Ψ' := hsupp.comp_left rfl
  have l3 : closure (Function.support Ψ') ⊆ Ioi 0 := by rwa [Function.support_comp_eq] ; simp
  have key := (continuous_re.tendsto _).comp
    (@wiener_ikehara_smooth' A Ψ G f hf hcheby hG hG' l1 l2 l3)
  simp at key ; norm_cast at key

lemma interval_approx_inf (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        ψ ≤ indicator (Ico a b) 1 ∧ b - a - ε ≤ ∫ y in Ioi 0, ψ y := by

  have l1 : Iio ((b - a) / 3) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds <| by
    rw [← sub_pos] at hab
    positivity
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < (b - a) / 3)
  have l2 : a < a + ε / 2 := by simp [hε]
  have l3 : b - ε / 2 < b := by simp [hε]
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · simp [h5, hab.ne, Icc_subset_Ioi_iff hab.le, ha]
  · exact h4.trans <| indicator_le_indicator_of_subset Ioo_subset_Ico_self (by simp)
  · have l4 : 0 ≤ b - a - ε := by linarith
    have l5 : Icc (a + ε / 2) (b - ε / 2) ⊆ Ioi 0 := by
      intro t ht
      simp only [mem_Icc, mem_Ioi] at ht ⊢
      exact ha.trans <| l2.trans_le <| ht.1
    have l6 : Icc (a + ε / 2) (b - ε / 2) ∩ Ioi 0 = Icc (a + ε / 2) (b - ε / 2) :=
      inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Icc (a + ε / 2) (b - ε / 2)) 1 y = b - a - ε := by
      simp only [measurableSet_Icc, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Icc]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7] ; apply setIntegral_mono ?_ l8 h3
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Icc]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma interval_approx_sup (ha : 0 < a) (hab : a < b) :
    ∀ᶠ ε in 𝓝[>] 0, ∃ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧
      closure (Function.support ψ) ⊆ Set.Ioi 0 ∧
        indicator (Ico a b) 1 ≤ ψ ∧ ∫ y in Ioi 0, ψ y ≤ b - a + ε := by

  have l1 : Iio (a / 2) ∈ 𝓝[>] 0 := nhdsWithin_le_nhds <| Iio_mem_nhds (by linarith)
  filter_upwards [self_mem_nhdsWithin, l1] with ε (hε : 0 < ε) (hε' : ε < a / 2)
  have l2 : a - ε / 2 < a := by linarith
  have l3 : b < b + ε / 2 := by linarith
  obtain ⟨ψ, h1, h2, h3, h4, h5⟩ := smooth_urysohn_support_Ioo l2 l3
  refine ⟨ψ, h1, h2, ?_, ?_, ?_⟩
  · have l4 : a - ε / 2 < b + ε / 2 := by linarith
    have l5 : ε / 2 < a := by linarith
    simp [h5, l4.ne, Icc_subset_Ioi_iff l4.le, l5]
  · apply le_trans ?_ h3
    apply indicator_le_indicator_of_subset Ico_subset_Icc_self (by simp)
  · have l4 : 0 ≤ b - a + ε := by linarith
    have l5 : Ioo (a - ε / 2) (b + ε / 2) ⊆ Ioi 0 := by intro t ht ; simp at ht ⊢ ; linarith
    have l6 : Ioo (a - ε / 2) (b + ε / 2) ∩ Ioi 0 = Ioo (a - ε / 2) (b + ε / 2) := inter_eq_left.mpr l5
    have l7 : ∫ y in Ioi 0, indicator (Ioo (a - ε / 2) (b + ε / 2)) 1 y = b - a + ε := by
      simp only [measurableSet_Ioo, integral_indicator_one, measureReal_restrict_apply, l6,
        volume_real_Ioo]
      convert max_eq_left l4 using 1 ; ring_nf
    have l8 : IntegrableOn ψ (Ioi 0) volume := (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    rw [← l7]
    refine setIntegral_mono l8 ?_ h4
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioo]
    apply IntegrableOn.mono ?_ subset_rfl Measure.restrict_le_self
    apply integrableOn_const <;>
    simp

lemma WI_summable {f : ℕ → ℝ} {g : ℝ → ℝ} (hg : HasCompactSupport g) (hx : 0 < x) :
    Summable (fun n => f n * g (n / x)) := by
  obtain ⟨M, hM⟩ := hg.bddAbove.mono subset_closure
  apply summable_of_hasFiniteSupport
  unfold Function.HasFiniteSupport
  simp only [Function.support_mul] ; apply Finite.inter_of_right ; rw [finite_iff_bddAbove]
  exact ⟨Nat.ceil (M * x), fun i hi => by simpa using Nat.ceil_mono ((div_le_iff₀ hx).mp (hM hi))⟩

lemma WI_sum_le {f : ℕ → ℝ} {g₁ g₂ : ℝ → ℝ} (hf : 0 ≤ f) (hg : g₁ ≤ g₂) (hx : 0 < x)
    (hg₁ : HasCompactSupport g₁) (hg₂ : HasCompactSupport g₂) :
    (∑' n, f n * g₁ (n / x)) / x ≤ (∑' n, f n * g₂ (n / x)) / x := by
  apply div_le_div_of_nonneg_right ?_ hx.le
  exact Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (hg _) (hf _))
    (WI_summable hg₁ hx) (WI_summable hg₂ hx)

lemma WI_sum_Iab_le {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) (hxb : 2 / b < x) :
    (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  have hb' : 0 < 2 / b := by positivity
  have hx : 0 < x := by linarith
  have hxb' : 2 < x * b := (div_lt_iff₀ hb).mp hxb
  have l1 (i : ℕ) (hi : i ∉ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) = 0 := by
    simp_all [le_div_iff₀ hx]
  have l2 (i : ℕ) (_ : i ∈ Finset.range ⌈b * x⌉₊) : f i * indicator (Ico a b) 1 (i / x) ≤ |f i| := by
    rw [abs_eq_self.mpr (hpos _)]
    convert_to _ ≤ f i * 1
    · ring
    apply mul_le_mul_of_nonneg_left ?_ (hpos _)
    by_cases hi : (i / x) ∈ (Ico a b) <;> simp [hi]
  rw [tsum_eq_sum l1, div_le_iff₀ hx, mul_assoc, mul_assoc]
  apply Finset.sum_le_sum l2 |>.trans
  have := hcheby ⌈b * x⌉₊ ; simp only [norm_real, norm_eq_abs] at this ; apply this.trans
  have : 0 ≤ C := by have := hcheby 1 ; simp only [cumsum, Finset.range_one, norm_real,
    Finset.sum_singleton, Nat.cast_one, mul_one] at this ; exact (abs_nonneg _).trans this
  refine mul_le_mul_of_nonneg_left ?_ this
  apply (Nat.ceil_lt_add_one (by positivity)).le.trans
  linarith

lemma WI_sum_Iab_le' {f : ℕ → ℝ} (hpos : 0 ≤ f) {C : ℝ} (hcheby : chebyWith C f) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, (∑' n, f n * indicator (Ico a b) 1 (n / x)) / x ≤ C * 2 * b := by
  filter_upwards [eventually_gt_atTop (2 / b)] with x hx using WI_sum_Iab_le hpos hcheby hb hx

lemma le_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[>] b, a ≤ c) : a ≤ b := by
  apply le_of_forall_gt ; intro d hd
  have key : ∀ᶠ c in 𝓝[>] b, c < d := by
    apply eventually_of_mem (U := Iio d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Iio d, isOpen_Iio, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma ge_of_eventually_nhdsWithin {a b : ℝ} (h : ∀ᶠ c in 𝓝[<] b, c ≤ a) : b ≤ a := by
  apply le_of_forall_lt ; intro d hd
  have key : ∀ᶠ c in 𝓝[<] b, c > d := by
    apply eventually_of_mem (U := Ioi d) ?_ (fun x hx => hx)
    rw [mem_nhdsWithin]
    refine ⟨Ioi d, isOpen_Ioi, hd, inter_subset_left⟩
  obtain ⟨x, h1, h2⟩ := (h.and key).exists
  linarith

lemma WI_tendsto_aux (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => c / A - (b - a)) (𝓝[>] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [lt_div_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, Real.norm_eq_abs] at hx2 ⊢
    have : |x / A - (b - a)| = |x - A * (b - a)| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA]

lemma WI_tendsto_aux' (a b : ℝ) {A : ℝ} (hA : 0 < A) :
    Tendsto (fun c => (b - a) - c / A) (𝓝[<] (A * (b - a))) (𝓝[>] 0) := by
  rw [Metric.tendsto_nhdsWithin_nhdsWithin]
  intro ε hε
  refine ⟨A * ε, by positivity, ?_⟩
  intro x hx1 hx2
  constructor
  · simpa [div_lt_iff₀' hA]
  · simp only [Real.dist_eq, dist_zero_right, norm_eq_abs] at hx2 ⊢
    have : |(b - a) - x / A| = |A * (b - a) - x| / A := by
      rw [← abs_eq_self.mpr hA.le, ← abs_div, abs_eq_self.mpr hA.le] ; congr ; field_simp
    rwa [this, div_lt_iff₀' hA, ← neg_sub, abs_neg]

theorem residue_nonneg {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm (fun n ↦ ↑(f n)) σ')) (hcheby : cheby fun n ↦ ↑(f n))
    (hG : ContinuousOn G {s | 1 ≤ s.re}) (hG' : EqOn G (fun s ↦ LSeries (fun n ↦ ↑(f n)) s - ↑A / (s - 1)) {s | 1 < s.re}) : 0 ≤ A := by
  let S (g : ℝ → ℝ) (x : ℝ) := (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    exact div_nonneg (tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))) hx
  obtain ⟨ε, ψ, h1, h2, h3, h4, -⟩ := (interval_approx_sup zero_lt_one one_lt_two).exists
  have key := @wiener_ikehara_smooth_real A G f ψ hf hcheby hG hG' h1 h2 h3
  have l2 : 0 ≤ ψ := by apply le_trans _ h4 ; apply indicator_nonneg ; simp
  have l1 : ∀ᶠ x in atTop, 0 ≤ S ψ x := hSnonneg l2
  have l3 : 0 ≤ A * ∫ (y : ℝ) in Ioi 0, ψ y := ge_of_tendsto key l1
  have l4 : 0 < ∫ (y : ℝ) in Ioi 0, ψ y := by
    have r1 : 0 ≤ᵐ[Measure.restrict volume (Ioi 0)] ψ := Eventually.of_forall l2
    have r2 : IntegrableOn (fun y ↦ ψ y) (Ioi 0) volume :=
      (h1.continuous.integrable_of_hasCompactSupport h2).integrableOn
    have r3 : Ico 1 2 ⊆ Function.support ψ := by intro x hx ; have := h4 x ; simp [hx] at this ⊢ ; linarith
    have r4 : Ico 1 2 ⊆ Function.support ψ ∩ Ioi 0 := by
      simp only [subset_inter_iff, r3, true_and] ; apply Ico_subset_Icc_self.trans ; rw [Icc_subset_Ioi_iff] <;> linarith
    have r5 : 1 ≤ volume ((Function.support fun y ↦ ψ y) ∩ Ioi 0) := by convert! volume.mono r4 ; norm_num
    simpa [setIntegral_pos_iff_support_of_nonneg_ae r1 r2] using! zero_lt_one.trans_le r5
  have := div_nonneg l3 l4.le ; field_simp at this ; exact this



lemma WienerIkeharaInterval {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑' n, f n * (indicator (Ico a b) 1 (n / x))) / x) atTop (nhds (A * (b - a))) := by

  -- Take care of the trivial case `a = b`
  by_cases hab : a = b
  · simp [hab]
  replace hb : a < b := lt_of_le_of_ne hb hab ; clear hab

  -- Notation to make the proof more readable
  let S (g : ℝ → ℝ) (x : ℝ) :=  (∑' n, f n * g (n / x)) / x
  have hSnonneg {g : ℝ → ℝ} (hg : 0 ≤ g) : ∀ᶠ x : ℝ in atTop, 0 ≤ S g x := by
    filter_upwards [eventually_ge_atTop 0] with x hx
    refine div_nonneg ?_ hx
    refine tsum_nonneg (fun i => mul_nonneg (hpos _) (hg _))
  have hA : 0 ≤ A := residue_nonneg hpos hf hcheby hG hG'

  -- A few facts about the indicator function of `Icc a b`
  let Iab : ℝ → ℝ := indicator (Ico a b) 1
  change Tendsto (S Iab) atTop (𝓝 (A * (b - a)))
  have hIab : HasCompactSupport Iab := by simpa [Iab, HasCompactSupport, tsupport, hb.ne] using isCompact_Icc
  have Iab_nonneg : ∀ᶠ x : ℝ in atTop, 0 ≤ S Iab x := hSnonneg (indicator_nonneg (by simp))
  have Iab2 : IsBoundedUnder (· ≤ ·) atTop (S Iab) := by
    obtain ⟨C, hC⟩ := hcheby ; exact ⟨C * 2 * b, WI_sum_Iab_le' hpos hC (by linarith)⟩
  have Iab3 : IsBoundedUnder (· ≥ ·) atTop (S Iab) := ⟨0, Iab_nonneg⟩
  have Iab0 : IsCoboundedUnder (· ≥ ·) atTop (S Iab) := Iab2.isCoboundedUnder_ge
  have Iab1 : IsCoboundedUnder (· ≤ ·) atTop (S Iab) := Iab3.isCoboundedUnder_le

  -- Bound from above by a smooth function
  have sup_le : limsup (S Iab) atTop ≤ A * (b - a) := by
    have l_sup : ∀ᶠ ε in 𝓝[>] 0, limsup (S Iab) atTop ≤ A * (b - a + ε) := by
      filter_upwards [interval_approx_sup ha hb] with ε ⟨ψ, h1, h2, h3, h4, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l6 : S Iab ≤ᶠ[atTop] S ψ := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h4 hx hIab h2
      have l5 : IsBoundedUnder (· ≤ ·) atTop (S ψ) := l1.isBoundedUnder_le
      have l3 : limsup (S Iab) atTop ≤ limsup (S ψ) atTop := limsup_le_limsup l6 Iab1 l5
      apply l3.trans ; rw [l1.limsup_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_sup
    apply le_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux a b key l_sup] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Bound from below by a smooth function
  have le_inf : A * (b - a) ≤ liminf (S Iab) atTop := by
    have l_inf : ∀ᶠ ε in 𝓝[>] 0, A * (b - a - ε) ≤ liminf (S Iab) atTop := by
      filter_upwards [interval_approx_inf ha hb] with ε ⟨ψ, h1, h2, h3, h5, h6⟩
      have l1 : Tendsto (S ψ) atTop _ := wiener_ikehara_smooth_real hf hcheby hG hG' h1 h2 h3
      have l2 : S ψ ≤ᶠ[atTop] S Iab := by
        filter_upwards [eventually_gt_atTop 0] with x hx using WI_sum_le hpos h5 hx h2 hIab
      have l4 : IsBoundedUnder (· ≥ ·) atTop (S ψ) := l1.isBoundedUnder_ge
      have l3 : liminf (S ψ) atTop ≤ liminf (S Iab) atTop := liminf_le_liminf l2 l4 Iab0
      apply le_trans ?_ l3 ; rw [l1.liminf_eq] ; gcongr
    obtain rfl | h := eq_or_ne A 0
    · simpa using l_inf
    apply ge_of_eventually_nhdsWithin
    have key : 0 < A := lt_of_le_of_ne hA h.symm
    filter_upwards [WI_tendsto_aux' a b key l_inf] with x hx
    simpa [mul_div_cancel₀ _ h] using hx

  -- Combine the two bounds
  have : liminf (S Iab) atTop ≤ limsup (S Iab) atTop := liminf_le_limsup Iab2 Iab3
  refine tendsto_of_liminf_eq_limsup ?_ ?_ Iab2 Iab3 <;> linarith



lemma lt_ceil_mul_iff (hx : 0 < x) : n < ⌈b * x⌉₊ ↔ n / x < b := by
  rw [div_lt_iff₀ hx, Nat.lt_ceil]

lemma ceil_mul_le_iff (hx : 0 < x) : ⌈a * x⌉₊ ≤ n ↔ a ≤ n / x := by
  rw [le_div_iff₀ hx, Nat.ceil_le]

lemma mem_Ico_iff_div (hx : 0 < x) : n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊ ↔ n / x ∈ Ico a b := by
  rw [Finset.mem_Ico, mem_Ico, ceil_mul_le_iff hx, lt_ceil_mul_iff hx]

lemma tsum_indicator {f : ℕ → ℝ} (hx : 0 < x) :
    ∑' n, f n * (indicator (Ico a b) 1 (n / x)) = ∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n := by
  have l1 : ∀ n ∉ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n * indicator (Ico a b) 1 (↑n / x) = 0 := by
    simp [mem_Ico_iff_div hx] ; tauto
  rw [tsum_eq_sum l1] ; apply Finset.sum_congr rfl ; simp only [mem_Ico_iff_div hx] ; intro n hn ; simp [hn]

lemma WienerIkeharaInterval_discrete {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun x : ℝ ↦ (∑ n ∈ Finset.Ico ⌈a * x⌉₊ ⌈b * x⌉₊, f n) / x) atTop (nhds (A * (b - a))) := by
  apply (WienerIkeharaInterval hpos hf hcheby hG hG' ha hb).congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [tsum_indicator hx]

lemma WienerIkeharaInterval_discrete' {f : ℕ → ℝ} (hpos : 0 ≤ f) (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) (ha : 0 < a) (hb : a ≤ b) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.Ico ⌈a * N⌉₊ ⌈b * N⌉₊, f n) / N) atTop (nhds (A * (b - a))) :=
  WienerIkeharaInterval_discrete hpos hf hcheby hG hG' ha hb |>.comp tendsto_natCast_atTop_atTop

-- TODO with `Ico`



/-- A version of the *Wiener-Ikehara Tauberian Theorem*: If `f` is a nonnegative arithmetic
function whose L-series has a simple pole at `s = 1` with residue `A` and otherwise extends
continuously to the closed half-plane `re s ≥ 1`, then `∑ n < N, f n` is asymptotic to `A*N`. -/

lemma tendsto_mul_ceil_div :
    Tendsto (fun (p : ℝ × ℕ) => ⌈p.1 * p.2⌉₊ / (p.2 : ℝ)) (𝓝[>] 0 ×ˢ atTop) (𝓝 0) := by
  rw [Metric.tendsto_nhds] ; intro δ hδ
  have l1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (δ / 2) := inter_mem_nhdsWithin _ (Iio_mem_nhds (by positivity))
  have l2 : ∀ᶠ N : ℕ in atTop, 1 ≤ δ / 2 * N := by
    apply Tendsto.eventually_ge_atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [l1.prod_mk l2] with (ε, N) ⟨⟨hε, h1⟩, h2⟩ ; dsimp only at *
  have l3 : 0 < (N : ℝ) := by
    simp only [Nat.cast_pos, Nat.pos_iff_ne_zero] ; rintro rfl ; simp [zero_lt_one.not_ge] at h2
  have l5 : 0 ≤ ε * ↑N := by positivity
  have l6 : ε * N ≤ δ / 2 * N := mul_le_mul h1.le le_rfl (by positivity) (by positivity)
  simp only [dist_zero_right, norm_div, RCLike.norm_natCast, div_lt_iff₀ l3, gt_iff_lt]
  convert (Nat.ceil_lt_add_one l5).trans_le (add_le_add l6 h2) using 1 ; ring

noncomputable def S (f : ℕ → 𝕜) (ε : ℝ) (N : ℕ) : 𝕜 := (∑ n ∈ Finset.Ico ⌈ε * N⌉₊ N, f n) / N

lemma S_sub_S {f : ℕ → 𝕜} {ε : ℝ} {N : ℕ} (hε : ε ≤ 1) : S f 0 N - S f ε N = cumsum f ⌈ε * N⌉₊ / N := by
  have hceilN : ⌈ε * N⌉₊ ≤ N := by
    simp only [Nat.ceil_le]
    exact mul_le_of_le_one_left N.cast_nonneg hε
  have r1 : Finset.range N = Finset.range ⌈ε * N⌉₊ ∪ Finset.Ico ⌈ε * N⌉₊ N := by
    ext n
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have r2 : Disjoint (Finset.range ⌈ε * N⌉₊) (Finset.Ico ⌈ε * N⌉₊ N) := by
    rw [Finset.range_eq_Ico] ; apply Finset.Ico_disjoint_Ico_consecutive
  simp [S, r1, Finset.sum_union r2, cumsum, add_div]

lemma tendsto_S_S_zero {f : ℕ → ℝ} (hpos : 0 ≤ f) (hcheby : cheby f) :
    TendstoUniformlyOnFilter (S f) (S f 0) (𝓝[>] 0) atTop := by
  rw [Metric.tendstoUniformlyOnFilter_iff] ; intro δ hδ
  obtain ⟨C, hC⟩ := hcheby
  have l1 : ∀ᶠ (p : ℝ × ℕ) in 𝓝[>] 0 ×ˢ atTop, C * ⌈p.1 * p.2⌉₊ / p.2 < δ := by
    have r1 := tendsto_mul_ceil_div.const_mul C
    simp only [mul_div_assoc', mul_zero] at r1 ; exact r1 (Iio_mem_nhds hδ)
  have : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
  filter_upwards [l1, Eventually.prod_inl this _] with (ε, N) h1 h2
  have l2 : ‖cumsum f ⌈ε * ↑N⌉₊ / ↑N‖ ≤ C * ⌈ε * N⌉₊ / N := by
    have r1 := hC ⌈ε * N⌉₊
    have r2 : 0 ≤ cumsum f ⌈ε * N⌉₊ := by apply cumsum_nonneg hpos
    simp only [norm_real, norm_of_nonneg (hpos _), norm_div,
      norm_of_nonneg r2, Real.norm_natCast] at r1 ⊢
    apply div_le_div_of_nonneg_right r1 (by positivity)
  simpa [← S_sub_S h2.2] using! l2.trans_lt h1

theorem WienerIkeharaTheorem' {f : ℕ → ℝ} (hpos : 0 ≤ f)
    (hf : ∀ (σ' : ℝ), 1 < σ' → Summable (nterm f σ'))
    (hcheby : cheby f) (hG : ContinuousOn G {s | 1 ≤ s.re})
    (hG' : Set.EqOn G (fun s ↦ LSeries f s - A / (s - 1)) {s | 1 < s.re}) :
    Tendsto (fun N => cumsum f N / N) atTop (𝓝 A) := by

  convert_to Tendsto (S f 0) atTop (𝓝 A) ; · ext N ; simp [S, cumsum]
  apply (tendsto_S_S_zero hpos hcheby).tendsto_of_eventually_tendsto
  · have L0 : Ioc 0 1 ∈ 𝓝[>] (0 : ℝ) := inter_mem_nhdsWithin _ (Iic_mem_nhds zero_lt_one)
    apply eventually_of_mem L0
    · intro ε hε
      simpa using! WienerIkeharaInterval_discrete' hpos hf hcheby hG hG' hε.1 hε.2
  · have : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (this.const_sub 1).const_mul A

theorem vonMangoldt_cheby : cheby Λ := by
  use Real.log 4 + 4
  intro N
  by_cases! h : N = 0
  · simp [h, cumsum]
  simp only [cumsum, norm_real, norm_eq_abs]
  rw [Nat.range_eq_Icc_zero_sub_one _ h, (by simp : N - 1 = ⌊(N : ℝ) - 1⌋₊)]
  simp_rw [abs_of_nonneg vonMangoldt_nonneg]
  rw [← Chebyshev.psi_eq_sum_Icc]
  grw [Chebyshev.psi_le_const_mul_self <| sub_nonneg_of_le <| Nat.one_le_cast_iff_ne_zero.mpr h]
  gcongr
  linarith



-- Proof extracted from the `EulerProducts` project so we can adapt it to the
-- version of the Wiener-Ikehara theorem proved above (with the `cheby`
-- hypothesis)

theorem WeakPNT : Tendsto (fun N ↦ cumsum Λ N / N) atTop (𝓝 1) := by
  let F := vonMangoldt.LFunctionResidueClassAux (q := 1) 1
  have hnv := riemannZeta_ne_zero_of_one_le_re
  have l1 (n : ℕ) : 0 ≤ Λ n := vonMangoldt_nonneg
  have l2 s (hs : 1 < s.re) : F s = LSeries Λ s - 1 / (s - 1) := by
    have := vonMangoldt.eqOn_LFunctionResidueClassAux (q := 1) isUnit_one hs
    simp only [F, this, vonMangoldt.residueClass, Nat.totient_one, Nat.cast_one, inv_one, one_div, sub_left_inj]
    apply LSeries_congr
    intro n _
    simp only [ofReal_inj, indicator_apply_eq_self, mem_setOf_eq]
    exact fun hn ↦ absurd (Subsingleton.eq_one _) hn
  have l3 : ContinuousOn F {s | 1 ≤ s.re} := vonMangoldt.continuousOn_LFunctionResidueClassAux 1
  have l4 : cheby Λ := vonMangoldt_cheby
  have l5 (σ' : ℝ) (hσ' : 1 < σ') : Summable (nterm Λ σ') := by
    simpa only [← nterm_eq_norm_term] using (@ArithmeticFunction.LSeriesSummable_vonMangoldt σ' hσ').norm
  apply WienerIkeharaTheorem' l1 l5 l4 l3 l2

end PNTX_Wiener

-- Ported from PrimeNumberTheoremAnd: Consequences.lean (selected lemmas up to chebyshev_asymptotic), followed by the new proof of H1
section PNTX_Conseq

section PNTConseq
open ArithmeticFunction hiding log
open Nat hiding log
open Finset
open BigOperators Filter Real Classical Asymptotics MeasureTheory intervalIntegral
open scoped ArithmeticFunction.Moebius ArithmeticFunction.Omega Chebyshev

/-- If u ~ v and u-w = o(v) then w ~ v. -/
theorem Asymptotics.IsEquivalent.add_isLittleO'' {α : Type*} {β : Type*} [NormedAddCommGroup β]
    {u : α → β} {v : α → β} {w : α → β} {l : Filter α}
    (huv : Asymptotics.IsEquivalent l u v) (hwu : (u - w) =o[l] v) :
    Asymptotics.IsEquivalent l w v := by
  rw [← sub_sub_self u w]
  exact sub_isLittleO huv hwu

theorem WeakPNT' : Tendsto (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) atTop (nhds 1) := by
  have : (fun N ↦ (∑ n ∈ Iic N, Λ n) / N) =
      (fun N ↦ (∑ n ∈ range N, Λ n)/N + Λ N / N) := by
    ext N
    have : N ∈ Iic N := mem_Iic.mpr (le_refl _)
    rw [← Finset.sum_erase_add _ _ this, ← Nat.Iio_eq_range, Iic_erase]
    exact add_div _ _ _

  rw [this, ← add_zero 1]
  apply Tendsto.add WeakPNT
  convert squeeze_zero (f := fun N ↦ Λ N / N) (g := fun N ↦ log N / N) (t₀ := atTop) ?_ ?_ ?_
  · intro N
    exact div_nonneg vonMangoldt_nonneg (cast_nonneg N)
  · intro N
    exact div_le_div_of_nonneg_right vonMangoldt_le_log (cast_nonneg N)
  have := Real.tendsto_pow_log_div_pow_atTop 1 1 Real.zero_lt_one
  simp only [rpow_one] at this
  exact Tendsto.comp this tendsto_natCast_atTop_atTop

/-- An alternate form of the Weak PNT. -/
theorem WeakPNT'' : ψ ~[atTop] (fun x ↦ x) := by
    rw [(by rfl : ψ = (fun x ↦ ψ x))]
    simp_rw [Chebyshev.psi_eq_sum_Icc]
    apply IsEquivalent.trans (v := fun x ↦ (⌊x⌋₊:ℝ))
    · rw [isEquivalent_iff_tendsto_one]
      · convert! Tendsto.comp WeakPNT' tendsto_nat_floor_atTop
        infer_instance
      rw [eventually_iff]
      simp only [ne_eq, cast_eq_zero, floor_eq_zero, not_lt, mem_atTop_sets,
        Set.mem_setOf_eq]
      use 1
      simp only [imp_self, implies_true]
    apply IsLittleO.isEquivalent
    rw [← isLittleO_neg_left]
    apply IsLittleO.of_bound
    intro ε hε
    simp only [Pi.sub_apply, neg_sub, norm_eq_abs, eventually_atTop]
    use ε⁻¹
    intro b hb
    have hb' : 0 ≤ b := le_of_lt (lt_of_lt_of_le (inv_pos_of_pos hε) hb)
    rw [abs_of_nonneg, abs_of_nonneg hb']
    · apply LE.le.trans _ ((inv_le_iff_one_le_mul₀' hε).mp hb)
      linarith [Nat.lt_floor_add_one b]
    rw [sub_nonneg]
    exact floor_le hb'

/-- `√x · log x = o(x)` as `x → ∞`. -/
lemma isLittleO_sqrt_mul_log : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] _root_.id := by
  have : (fun x : ℝ ↦ x.sqrt * x.log) =o[atTop] fun x ↦ x := by
    refine (isLittleO_mul_iff_isLittleO_div ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop 0] with x hx; exact (sqrt_ne_zero hx.le).mpr hx.ne'
    · convert! isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) using 2 with x
      rw [div_sqrt, sqrt_eq_rpow]
  exact this

theorem chebyshev_asymptotic : θ ~[atTop] id := by
  refine WeakPNT''.add_isLittleO'' (IsBigO.trans_isLittleO (g := fun x ↦ 2 * x.sqrt * x.log) ?_ ?_)
  · rw [isBigO_iff']; refine ⟨1, one_pos, ?_⟩
    simp only [one_mul, eventually_atTop]
    exact ⟨2, fun x hx ↦ by
      rw [Pi.sub_apply, norm_eq_abs, norm_eq_abs, abs_of_nonneg (by bound : 0 ≤ 2 * √x * log x)]
      exact (abs_of_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x))).symm ▸
        Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)⟩
  · simpa only [mul_assoc] using! isLittleO_sqrt_mul_log.const_mul_left 2

end PNTConseq

section OMAH1

theorem OMA.PNT.exists_prime_of_theta_lt (n : ℕ) (y : ℝ)
    (h : Chebyshev.theta (n : ℝ) < Chebyshev.theta y) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ y := by
  by_contra hne
  push Not at hne
  apply absurd h
  apply not_lt.mpr
  unfold Chebyshev.theta
  rw [Nat.floor_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
    refine ⟨⟨hp.1.1, ?_⟩, hp.2⟩
    have hpy : (p : ℝ) ≤ y := (Nat.le_floor_iff' (Nat.pos_iff_ne_zero.mp hp.1.1)).1 hp.1.2
    by_contra hpn
    push Not at hpn
    have := hne p hp.2 hpn
    linarith
  · intro p _ _
    exact Real.log_natCast_nonneg p

theorem OMA.PNT.h1 : ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∃ p : ℕ, p.Prime ∧ n < p ∧ (p : ℝ) ≤ (1 + δ) * (n : ℝ) := by
  intro δ hδ
  have hlo := chebyshev_asymptotic.isLittleO
  have hεpos : 0 < δ / (2 * (2 + δ)) := by positivity
  have hε2 : δ / (2 * (2 + δ)) * (2 + δ) = δ / 2 := by
    field_simp
  have hb := hlo.bound hεpos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hb
  refine ⟨⌈X⌉₊ + 1, fun n hn => ?_⟩
  apply OMA.PNT.exists_prime_of_theta_lt
  have hn' : ((⌈X⌉₊ : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hceil := Nat.le_ceil X
  have hnX : X ≤ (n : ℝ) := by linarith
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hnn : (n : ℝ) ≤ (1 + δ) * n := by nlinarith
  have hn2 : (0 : ℝ) ≤ (1 + δ) * n := by linarith
  have h1 := hX n hnX
  have h2 := hX ((1 + δ) * n) (le_trans hnX hnn)
  simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at h1 h2
  rw [abs_of_nonneg hn0] at h1
  rw [abs_of_nonneg hn2] at h2
  have h1' := (abs_le.1 h1).2
  have h2' := (abs_le.1 h2).1
  have key : δ / (2 * (2 + δ)) * ((1 + δ) * n) + δ / (2 * (2 + δ)) * n = δ / 2 * n := by
    have : δ / (2 * (2 + δ)) * ((1 + δ) * n) + δ / (2 * (2 + δ)) * n
        = (δ / (2 * (2 + δ)) * (2 + δ)) * n := by ring
    rw [this, hε2]
  have hpos : 0 < δ / 2 * n := by positivity
  linarith

end OMAH1

end PNTX_Conseq

namespace A367377Sparse

theorem intervals_from_pnt
    (hs : ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ p : ℕ, p.Prime ∧ n < p ∧ (p:ℝ) ≤ (1+δ)*n) :
    ∀ a b : ℝ, 0 < a → a < b → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : ℕ, p.Prime ∧ a*(m:ℝ) < p ∧ (p:ℝ) < b*m := by
  intro a b ha hab
  let δ := (b/a-1)/2
  have hδ : 0 < δ := by
    have hdiv : 1 < b/a := (lt_div_iff₀ ha).mpr (by simpa using hab)
    dsimp [δ]
    linarith
  have hslack : 0 < b-(1+δ)*a := by
    have he : (b/a)*a = b := div_mul_cancel₀ _ ha.ne'
    dsimp [δ]
    nlinarith
  obtain ⟨N,hN⟩ := hs δ hδ
  obtain ⟨M,hM⟩ := exists_nat_gt (max ((N:ℝ)/a) ((1+δ)/(b-(1+δ)*a)))
  refine ⟨M,?_⟩
  intro m hm
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  let n := ⌈a * (m:ℝ)⌉₊
  have hn₁ : a*(m:ℝ) ≤ n := Nat.le_ceil _
  have hn₂ : (n:ℝ) < a*(m:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
  have hn₀ : N ≤ n := by
    have hlow : (N:ℝ)/a < (m:ℝ) := (le_max_left _ _).trans_lt (hM.trans_le hm')
    have hNle := ((div_lt_iff₀ ha).mp hlow).le
    have hNn : (N:ℝ) ≤ (n:ℝ) := hNle.trans (by simpa [mul_comm] using hn₁)
    exact_mod_cast hNn
  obtain ⟨p,hp,hpl,hpu⟩ := hN n hn₀
  refine ⟨p,hp,hn₁.trans_lt (by exact_mod_cast hpl),?_⟩
  have hlarge : ((1+δ)/(b-(1+δ)*a)) < (m:ℝ) :=
    (le_max_right _ _).trans_lt (hM.trans_le hm')
  have hfin := (div_lt_iff₀ hslack).mp hlarge
  have ht : (1+δ)*(a*(m:ℝ)+1) < b*(m:ℝ) := by nlinarith only [hfin]
  exact hpu.trans_lt ((mul_lt_mul_of_pos_left hn₂ (by positivity)).trans ht)

end A367377Sparse

namespace A367377Sparse

theorem prime_mul_divisors {x s d : ℕ} (hs : s.Prime) :
    d ∣ x*s ↔ d ∣ x ∨ ∃ b : ℕ, b ∣ x ∧ d = s*b := by
  constructor
  · intro h
    by_cases hsd : s ∣ d
    · obtain ⟨b,rfl⟩ := hsd
      right
      refine ⟨b,?_,rfl⟩
      rw [Nat.mul_comm x s] at h
      exact (Nat.mul_dvd_mul_iff_left hs.pos).mp h
    · left
      exact (hs.coprime_iff_not_dvd.mpr hsd).symm.dvd_of_dvd_mul_right h
  · rintro (h | ⟨b,hb,rfl⟩)
    · exact dvd_mul_of_dvd_left h _
    · rw [Nat.mul_comm x s]
      exact Nat.mul_dvd_mul_left s hb

theorem stable_gap_extension {D x s : ℕ} (hD : 1 < D) (hx : 0 < x)
    (hs : s.Prime) (hlarge : D*x < s)
    (hsmall : ∀ d : ℕ, d ∣ x → 1 < d → D < d)
    (hgap : ∀ d e : ℕ, d ∣ x → e ∣ x → d < e →
      (∀ c, c ∣ x → ¬ (d < c ∧ c < e)) → D*d < e) :
    x < x*s ∧ (x*s).divisors.card = x.divisors.card*2 ∧
      (∀ d, d ∣ x*s → 1 < d → D < d) ∧
      ∀ d e : ℕ, d ∣ x*s → e ∣ x*s → d < e →
        (∀ c, c ∣ x*s → ¬ (d < c ∧ c < e)) → D*d < e := by
  have hxD : x ≤ D*x := Nat.le_mul_of_pos_left x (by omega)
  have hsx : x < s := hxD.trans_lt hlarge
  have hDs : D < s := (Nat.le_mul_of_pos_right D hx).trans_lt hlarge
  have hco : x.Coprime s :=
    (hs.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hx hsx)).symm
  have hsCard : s.divisors.card = 2 := by
    have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := 1) hs
    simpa only [pow_one, ArithmeticFunction.sigma_zero_apply] using h
  refine ⟨by simpa using Nat.mul_lt_mul_of_pos_left hs.one_lt hx,
    by rw [hco.card_divisors_mul,hsCard], ?_, ?_⟩
  · intro d hd hd1
    rcases (prime_mul_divisors hs).mp hd with h | ⟨b,hb,rfl⟩
    · exact hsmall d h hd1
    · exact hDs.trans_le (Nat.le_mul_of_pos_right s (Nat.pos_of_dvd_of_pos hb hx))
  · intro d e hd he hde hno
    rcases (prime_mul_divisors hs).mp hd with hdx | ⟨b,hb,rfl⟩ <;>
      rcases (prime_mul_divisors hs).mp he with hex | ⟨c,hc,rfl⟩
    · exact hgap d e hdx hex hde (fun a ha => hno a (dvd_mul_of_dvd_left ha _))
    · exact (Nat.mul_le_mul_left D (Nat.le_of_dvd hx hdx)).trans_lt
        (hlarge.trans_le (Nat.le_mul_of_pos_right s (Nat.pos_of_dvd_of_pos hc hx)))
    · have hle : e ≤ s*b := (Nat.le_of_dvd hx hex).trans
        (hsx.le.trans (Nat.le_mul_of_pos_right s (Nat.pos_of_dvd_of_pos hb hx)))
      omega
    · have hbc : b < c := Nat.lt_of_mul_lt_mul_left hde
      have hbcn : ∀ a, a ∣ x → ¬ (b < a ∧ a < c) := by
        intro a ha ha'
        exact hno (s*a) ((prime_mul_divisors hs).mpr (Or.inr ⟨a,ha,rfl⟩))
          ⟨Nat.mul_lt_mul_of_pos_left ha'.1 hs.pos, Nat.mul_lt_mul_of_pos_left ha'.2 hs.pos⟩
      rw [← Nat.mul_assoc, Nat.mul_comm D s, Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_left (hgap b c hb hc hbc hbcn) hs.pos

theorem power_divisor_gap {r e D d d' : ℕ} (hr : r.Prime) (hD : D < r)
    (hd : d ∣ r^e) (hd' : d' ∣ r^e) (hlt : d < d') : D*d < d' := by
  have hn : r^e ≠ 0 := pow_ne_zero _ hr.ne_zero
  obtain ⟨i,hi,hi'⟩ := Nat.mem_divisors_prime_pow hr e |>.mp (Nat.mem_divisors.mpr ⟨hd,hn⟩)
  obtain ⟨j,hj,hj'⟩ := Nat.mem_divisors_prime_pow hr e |>.mp (Nat.mem_divisors.mpr ⟨hd',hn⟩)
  subst d
  subst d'
  have hij : i < j := by
    by_contra h
    exact (not_le_of_gt hlt) (Nat.pow_le_pow_right hr.pos (by omega))
  calc
    D*r^i < r*r^i := Nat.mul_lt_mul_of_pos_right hD (pow_pos hr.pos i)
    _ = r^(i+1) := by rw [pow_succ']
    _ ≤ r^j := Nat.pow_le_pow_right hr.pos hij


theorem sparse_from_prime_intervals
    (primeInterval : ∀ a b : ℝ, 0 < a → a < b → ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      ∃ p : ℕ, p.Prime ∧ a*(m:ℝ) < p ∧ (p:ℝ) < b*m) :
    ∀ D R : ℕ, 1 < D → D < R → R.Prime →
      ∃ p k B : ℕ, p.Prime ∧ p < k ∧ Odd B ∧ B.divisors.card = k ∧ B < R^(p-1) ∧
        (∀ d, d ∣ B → 1 < d → D < d) ∧
        ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
          (∀ c, c ∣ B → ¬ (d < c ∧ c < e)) → D*d < e := by
  intro D R hD hDR hR
  have hR' : (1:ℝ) < R := by exact_mod_cast hR.one_lt
  have hD' : (1:ℝ) < D := by exact_mod_cast hD
  obtain ⟨c,hDc,hcR⟩ := exists_between (by exact_mod_cast hDR : (D:ℝ) < R)
  have hc : 1 < c := hD'.trans hDc
  obtain ⟨N,hN⟩ := primeInterval D c (by positivity) hDc
  obtain ⟨e,he⟩ := pow_unbounded_of_one_lt (N+1) hR.one_lt
  let B₀ := R^(e+1)
  let u := e+2
  let C₀ := c*(B₀:ℝ)
  have hB₀ : N+1 ≤ B₀ := he.le.trans (Nat.pow_le_pow_right hR.pos (Nat.le_succ _))
  have hC₀ : 1 < C₀ := by
    have hBreal : (1:ℝ) ≤ B₀ := by exact_mod_cast (show 1 ≤ B₀ by omega)
    dsimp [C₀]
    nlinarith
  have hC₀lt : C₀ < (R:ℝ)^u := by
    dsimp [C₀,B₀,u]
    push_cast
    calc
      c * (R:ℝ)^(e+1) < (R:ℝ)*((R:ℝ)^(e+1)) :=
        mul_lt_mul_of_pos_right hcR (by positivity)
      _ = (R:ℝ)^(e+2) := (pow_succ' (R:ℝ) (e+1)).symm
  have hRodd : Odd R := hR.odd_of_ne_two (by omega)
  have hiter : ∀ j : ℕ, ∃ B : ℕ, N+1 ≤ B ∧ Odd B ∧ B.divisors.card = u*2^j ∧
      c*(B:ℝ) ≤ C₀^(2^j) ∧
      (∀ d : ℕ, d ∣ B → 1 < d → D < d) ∧
      ∀ d e : ℕ, d ∣ B → e ∣ B → d < e →
        (∀ z, z ∣ B → ¬ (d < z ∧ z < e)) → D*d < e := by
    intro j
    induction j with
    | zero =>
      refine ⟨B₀,hB₀,hRodd.pow,?_,by simp [C₀],?_,?_⟩
      · have h := ArithmeticFunction.sigma_zero_apply_prime_pow (i := e+1) hR
        simpa [u,B₀,ArithmeticFunction.sigma_zero_apply] using h
      · intro d hd hd1
        have hh := power_divisor_gap hR hDR (one_dvd B₀) hd hd1
        simpa using hh
      · intro d z hd hz hlt _
        exact power_divisor_gap hR hDR hd hz hlt
    | succ j ih =>
      obtain ⟨B,hB,hodd,hcard,hbound,hsmall,hgap⟩ := ih
      have hBpos : 0 < B := by omega
      obtain ⟨s,hs,hslow,hshigh⟩ := hN B (by omega)
      have hlow : D*B < s := by exact_mod_cast hslow
      obtain ⟨hgrows,hnewcard,hnewsmall,hnewgap⟩ :=
        stable_gap_extension hD hBpos hs hlow hsmall hgap
      have hDs : D < s := (Nat.le_mul_of_pos_right D hBpos).trans_lt hlow
      refine ⟨B*s,hB.trans hgrows.le,hodd.mul (hs.odd_of_ne_two (by omega)),
        by rw [hnewcard,hcard,pow_succ,mul_assoc],?_,hnewsmall,hnewgap⟩
      push_cast
      rw [pow_succ, pow_mul]
      calc
        c*((B:ℝ)*(s:ℝ)) = (c*(B:ℝ))*(s:ℝ) := by ring
        _ ≤ (C₀^(2^j))^2 := by
          rw [sq]
          exact mul_le_mul hbound (hshigh.le.trans hbound) (by positivity) (by positivity)
  have hlogR : 0 < Real.log (R:ℝ) := Real.log_pos hR'
  have hu : 0 < (u:ℝ) := by dsimp [u]; positivity
  let β := (Real.log C₀ / ((u:ℝ)*Real.log (R:ℝ)) + 1) / 2
  have hβ0 : 0 < β := by dsimp [β]; positivity [Real.log_pos hC₀]
  have hlogC : Real.log C₀ < (u:ℝ) * Real.log (R:ℝ) := by
    rw [← Real.log_pow]
    exact Real.strictMonoOn_log (Set.mem_Ioi.mpr (by linarith))
      (Set.mem_Ioi.mpr (by positivity)) hC₀lt
  have hβ1 : β < 1 := by
    have h := (div_lt_one (by positivity : 0 < (u:ℝ)*Real.log (R:ℝ))).mpr hlogC
    dsimp [β]
    linarith
  have hCβ : C₀ < (R:ℝ)^(β*(u:ℝ)) := by
    rw [Real.rpow_def_of_pos (by positivity : 0 < (R:ℝ)), ← Real.exp_log (by linarith : 0 < C₀)]
    apply Real.exp_lt_exp.mpr
    have h := (div_lt_one (by positivity : 0 < (u:ℝ)*Real.log (R:ℝ))).mpr hlogC
    dsimp [β]
    field_simp
    nlinarith
  obtain ⟨γ,hβγ,hγ1⟩ := exists_between hβ1
  obtain ⟨N',hN'⟩ := primeInterval γ 1 (hβ0.trans hβγ) hγ1
  obtain ⟨M,hM⟩ := exists_nat_gt (max (N':ℝ) (1/(γ-β)))
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt M (by decide : (1:ℕ) < 2)
  obtain ⟨B,hB,hodd,hcard,hbound,hsmall,hgap⟩ := hiter j
  let k := u*2^j
  have hMk : (M:ℝ) < k := by
    exact_mod_cast hj.trans_le (Nat.le_mul_of_pos_left (2^j) (by dsimp [u]; omega))
  have hNk : N' ≤ k := by
    have hN'C : (N':ℝ) < k := ((le_max_left _ _).trans_lt hM).trans hMk
    exact le_of_lt (by exact_mod_cast hN'C)
  obtain ⟨p,hp,hpl,hpu⟩ := hN' k hNk
  have hpk : p < k := by rw [one_mul] at hpu; exact_mod_cast hpu
  have hp1 : 1 ≤ p := hp.pos
  have hmargin : (1:ℝ) ≤ (γ-β)*(k:ℝ) := by
    have hx : 1/(γ-β) < (k:ℝ) := ((le_max_right _ _).trans_lt hM).trans hMk
    have hh := (div_lt_iff₀ (sub_pos.mpr hβγ)).mp hx
    nlinarith
  have hgapreal : β*(k:ℝ) < ((p-1:ℕ):ℝ) := by
    rw [Nat.cast_sub hp1,Nat.cast_one]
    nlinarith
  refine ⟨p,k,B,hp,hpk,hodd,hcard,?_,hsmall,hgap⟩
  have hre : (B:ℝ) < (R:ℝ)^(p-1:ℕ) := by
    calc
      (B:ℝ) ≤ c*B := by nlinarith [show 0 ≤ (B:ℝ) by positivity]
      _ ≤ C₀^(2^j) := hbound
      _ < ((R:ℝ)^(β*(u:ℝ)))^(2^j) := pow_lt_pow_left₀ hCβ (by linarith) (by positivity)
      _ = (R:ℝ)^(β*(k:ℝ)) := by
        rw [← Real.rpow_mul_natCast (by positivity)]
        dsimp [k]
        push_cast
        congr 1
        ring
      _ < (R:ℝ)^(p-1:ℕ) := by
        rw [← Real.rpow_natCast]
        exact (Real.rpow_lt_rpow_left_iff hR').mpr hgapreal
  exact_mod_cast hre

end A367377Sparse

theorem OMA.solution : type_of% @OMA.S_oeis_a367377.main := by
  apply OMA.R_oeis_a367377_R1.main
  · apply OMA.R_oeis_a367377_R1_H1_R1.main
    · intro a q n k hq hn hk
      dsimp only
      intro h
      exact A367377.sort_blocks_necessary hq hn hk h
    · intro a q n k hq hn hk
      dsimp only
      rintro ⟨A,B,hA,hB,hco,rfl,hAC,hAn,hBk,hgap⟩
      exact A367377.sort_blocks_sufficient hA hB hAC hAn hBk hgap
  · exact A367377Sparse.sparse_from_prime_intervals
      (A367377Sparse.intervals_from_pnt OMA.PNT.h1)
