import OMAStatements.S_oeis_a367377
import Mathlib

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
