import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1

/-!
In the thin unitary-perfect branch with q=2z-1, the binary component
can supply q for at most two values of z. Each remaining value fixes a
residue of the binary exponent. In all other cases an odd component
must supply q. Since z is the inverse of 2 modulo q, its ability to
supply q can be checked by the same order computation.

The order and pair-budget lemmas used below are from proxical's
reviewed reduction #53691. Its finite test concerns divisors of the
binary component equal to z. The prime tested here is q=2z-1.
-/

namespace KoaOkano.ReciprocalSupplier

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1
  (binary_divisor congruence locked_residue forced_factor pair_budget)

/-- Multiplication by 2^e exchanges the tests at z and at 2. -/
theorem inverse_supplies {z q : ℕ} (link : q+1=2*z) (e : ℕ) :
    q ∣ z^e+1 ↔ q ∣ 2^e+1 := by
  have eq : (2 : ZMod q)*(z : ZMod q) = 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod q)) link
    push_cast at h
    simpa using h.symm
  have ep : (2 : ZMod q)^e*(z : ZMod q)^e = 1 := by rw [← mul_pow,eq,one_pow]
  rw [← ZMod.natCast_eq_zero_iff,← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor <;> intro h
  · calc
      (2 : ZMod q)^e+1 = 2^e*((z : ZMod q)^e+1) := by linear_combination -ep
      _ = 0 := by rw [h,mul_zero]
  · calc
      (z : ZMod q)^e+1 = (z : ZMod q)^e*(2^e+1) := by linear_combination -ep
      _ = 0 := by rw [h,mul_zero]

private theorem odd_return {q u : ℕ} (hq : 2 < q) (returning : 2^(2*u+1)%q=1)
    (e : ℕ) : ¬ q ∣ 2^e+1 := by
  intro divides
  have per : (2 : ZMod q)^(2*u+1) = 1 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.natCast_eq_natCast_iff' (2^(2*u+1)) 1 q).mpr
        (by simpa [Nat.mod_eq_of_lt (by omega : 1 < q)] using returning)
  have neg : (2 : ZMod q)^e = -1 := by
    apply eq_neg_of_add_eq_zero_left
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ _).mpr divides
  have same : ((2 : ZMod q)^e)^(2*u+1)=1 := by
    rw [← pow_mul,Nat.mul_comm e,pow_mul,per,one_pow]
  rw [neg,pow_succ,pow_mul] at same
  norm_num at same
  have zero : ((2 : ℕ) : ZMod q) = 0 := by push_cast; linear_combination -same
  exact (not_le.mpr hq) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff _ _).mp zero))

set_option maxRecDepth 5000 in
/-- For these 34 repeated primes an odd power of 2 is already one modulo 2z-1. -/
theorem excluded_odd_sources {z : ℕ} (member : z ∈ ([
        25189,26557,27109,27817,28429,28729,29077,29269,29641,30169,
        31237,31249,31657,31957,33529,35461,35677,36469,36709,37861,
        41077,44089,46021,48541,50077,50989,51241,52837,53149,57037,
        57601,59029,61561,62869] : List ℕ)) (e : ℕ) :
    ¬ (2*z-1) ∣ 2^e+1 := by
  let rows : List (ℕ × ℕ) := [
        (25189,3148),(26557,3319),(27109,3388),(27817,1738),(28429,3553),
        (28729,1795),(29077,3634),(29269,3658),(29641,1852),(30169,1885),
        (31237,3904),(31249,976),(31657,1978),(31957,3994),(33529,2095),
        (35461,4432),(35677,4459),(36469,4558),(36709,4588),(37861,4732),
        (41077,5134),(44089,2755),(46021,5752),(48541,6067),(50077,6259),
        (50989,6373),(51241,3202),(52837,6604),(53149,6643),(57037,7129),
        (57601,112),(59029,7378),(61561,3847),(62869,7858)]
  have keys : rows.map Prod.fst = ([
        25189,26557,27109,27817,28429,28729,29077,29269,29641,30169,
        31237,31249,31657,31957,33529,35461,35677,36469,36709,37861,
        41077,44089,46021,48541,50077,50989,51241,52837,53149,57037,
        57601,59029,61561,62869] : List ℕ) := rfl
  have checked : rows.all (fun row => decide
      (2 < 2*row.1-1 ∧ 2^(2*row.2+1)%(2*row.1-1)=1)) = true := by decide +kernel
  rw [← keys] at member
  obtain ⟨p,mem,rfl⟩ := List.mem_map.mp member
  have cert := of_decide_eq_true ((List.all_eq_true.mp checked) p mem)
  exact odd_return cert.1 cert.2 e

end KoaOkano.ReciprocalSupplier

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1

open Finset

/-- A finite sieve for the binary component. -/
def H1 : Prop :=
  ∀ z a : ℕ, ∀ S : Finset ℕ, z ∈ S → z.Prime → (2*z-1).Prime →
    25000 ≤ z → z < 63473 → z%3 = 1 → 16 ∣ a → a%64 ≠ 32 →
    (∏ t ∈ S, (1+5/(t : ℚ))) ≤ 5001/5000 →
    (∀ r ∈ ({193,449,769,3329,7937,11777,14081} : Finset ℕ), ¬ r ∣ 2^a+1) →
    (∀ r : ℕ, r.Prime → 19423 < r → r < 126943 → r ≠ 2*z-1 → r ∣ 2^a+1 → r ∈ S) →
    2*z-1 ∣ 2^a+1 →
      (z = 39937 ∧ a%39936 = 19968 ∧ ¬ 5 ∣ a) ∨
      (z = 45697 ∧ a%15232 = 7616 ∧
        ∀ k ∈ ({3,13,23,31,55,157,181} : Finset ℕ), ¬ k ∣ a)

/-- Bound the binary exponent in the two surviving binary-source cases. -/
def H2 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q+1 = 2*(z : ℕ) → (z : ℕ)%3 = 1 →
      (∃ k p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p + 1 = (6*k+8)*(z : ℕ)) →
      (q ∣ 2 ^ padicValNat 2 n + 1 ∧
        (((z : ℕ) = 39937 ∧ padicValNat 2 n % 39936 = 19968 ∧ ¬ 5 ∣ padicValNat 2 n) ∨
          ((z : ℕ) = 45697 ∧ padicValNat 2 n % 15232 = 7616 ∧
            ∀ k ∈ ({3,13,23,31,55,157,181} : Finset ℕ), ¬ k ∣ padicValNat 2 n))) → padicValNat 2 n ≤ A

/-- Bound the binary exponent when q is supplied by an odd component. -/
def H3 : Prop :=
  ∀ z : Fin 63473, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ padicValNat 2 n →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    let extra := fun q : ℕ => 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q ^ 2 ∣ n
    let window := fun q : ℕ => extra q ∧ q < 126943
    ∀ q, window q → 50000 < q → (∀ r, window r → r = q) →
      (z : ℕ) ∈ S → q+1 = 2*(z : ℕ) → (z : ℕ)%3 = 1 →
      (∃ k p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ p + 1 = (6*k+8)*(z : ℕ)) →
      (¬ q ∣ 2 ^ padicValNat 2 n + 1) →
      ((q ∣ 2 ^ n.factorization (z : ℕ) + 1 ∧ (z : ℕ) ∉ ([
        25189,26557,27109,27817,28429,28729,29077,29269,29641,30169,
        31237,31249,31657,31957,33529,35461,35677,36469,36709,37861,
        41077,44089,46021,48541,50077,50989,51241,52837,53149,57037,
        57601,59029,61561,62869] : List ℕ)) ∨
        ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ q ∧ t ≠ (z : ℕ) ∧ q ∣ 1 + t ^ n.factorization t) → padicValNat 2 n ≤ A

set_option maxHeartbeats 750000 in
set_option maxRecDepth 6000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1.H2 := by
  intro sieve binary odd z
  obtain ⟨A,hA⟩ := binary z
  obtain ⟨B,hB⟩ := odd z
  refine ⟨max A B,?_⟩
  intro n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
    thin ge h8191 h7933 h16381 h19423 small extra window q hq large unique hz link mod3 supplier
  have data : 19423 < q ∧ q.Prime ∧ q ∣ n ∧ ¬ q^2 ∣ n := hq.1
  obtain ⟨_,qp,qn,qs⟩ := data
  have zprime := ((hS z).mp hz).1
  have zlo := ge z hz
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 48).trans h48)
  have eq : q=2*(z : ℕ)-1 := Nat.eq_sub_of_add_eq link
  by_cases src : q ∣ 2^padicValNat 2 n+1
  · have excluded (r : ℕ) (hr : r ∈ ({193,449,769,3329,7937,11777,14081} : Finset ℕ)) :
        ¬ r ∣ 2^padicValNat 2 n+1 := by
      have info : r.Prime ∧ 2 < r ∧ r < 25000 ∧
          r ∉ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          norm_num [Finset.mem_insert,Finset.mem_singleton]
      obtain ⟨rp,rlo,rhi,other⟩ := info
      intro divides
      have rn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1.binary_divisor hn htwo rp (ne_of_gt rlo) divides
      have simple : ¬ r^2 ∣ n := fun sq =>
        (not_le.mpr rhi) (ge r ((hS r).mpr ⟨rp,ne_of_gt rlo,sq⟩))
      apply other
      simpa only [Finset.mem_insert,Finset.mem_singleton] using small r rp rn simple
        (rhi.trans (by decide : 25000 < 41348))
    have repeated (r : ℕ) (rp : r.Prime) (rlo : 19423 < r) (rhi : r < 126943)
        (ne : r ≠ 2*(z : ℕ)-1) (divides : r ∣ 2^padicValNat 2 n+1) : r ∈ S := by
      have r2 : r ≠ 2 := ne_of_gt ((by decide : 2 < 19423).trans rlo)
      have rn := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1.binary_divisor hn htwo rp r2 divides
      by_contra missing
      have simple : ¬ r^2 ∣ n := fun sq => missing ((hS r).mpr ⟨rp,r2,sq⟩)
      have wr : window r := ⟨⟨rlo,rp,rn,simple⟩,rhi⟩
      exact ne ((unique r wr).trans eq)
    have locked := sieve z (padicValNat 2 n) S hz zprime (eq ▸ qp) zlo z.isLt mod3
      h16 h64 thin excluded repeated (eq ▸ src)
    exact (hA n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
      thin ge h8191 h7933 h16381 h19423 small q hq large unique hz link mod3 supplier
      ⟨src,locked⟩).trans (Nat.le_max_left A B)
  · let f := fun t : ℕ => 1+t^n.factorization t
    have total : n.primeFactors.prod f = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hd : q ∣ n.primeFactors.prod f := by rw [total]; exact dvd_mul_of_dvd_right qn 2
    obtain ⟨t,mem,divides⟩ := (Prime.dvd_finsetProd_iff qp.prime f).mp hd
    have t2 : t ≠ 2 := by
      rintro rfl
      apply src
      simpa only [f,Nat.factorization_def n Nat.prime_two,Nat.add_comm] using divides
    have tq : t ≠ q := by
      intro equal
      subst t
      have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1.exponent_one hn.2.ne' qp qn qs
      have impossible : q ∣ 1+q := by simpa only [f,h,pow_one] using divides
      exact qp.not_dvd_one ((Nat.dvd_add_iff_left (dvd_refl q)).mpr impossible)
    have remaining : (q ∣ 2 ^ n.factorization (z : ℕ) + 1 ∧ (z : ℕ) ∉ ([
        25189,26557,27109,27817,28429,28729,29077,29269,29641,30169,
        31237,31249,31657,31957,33529,35461,35677,36469,36709,37861,
        41077,44089,46021,48541,50077,50989,51241,52837,53149,57037,
        57601,59029,61561,62869] : List ℕ)) ∨
        ∃ t ∈ n.primeFactors, t ≠ 2 ∧ t ≠ q ∧ t ≠ (z : ℕ) ∧ q ∣ 1 + t ^ n.factorization t := by
      by_cases tz : t = (z : ℕ)
      · subst t
        have att : q ∣ 2^n.factorization (z : ℕ)+1 := by
          apply (KoaOkano.ReciprocalSupplier.inverse_supplies link _).mp
          simpa only [f,Nat.add_comm] using divides
        exact Or.inl ⟨att,fun bad => KoaOkano.ReciprocalSupplier.excluded_odd_sources bad _
          (eq ▸ att)⟩
      · exact Or.inr ⟨t,mem,t2,tq,tz,divides⟩
    exact (hB n hn hns S hS hadm hprod h4 h3 h5 h7 h19 hN h16 h64 h31 h223 h607 h3967 h48
      thin ge h8191 h7933 h16381 h19423 small q hq large unique hz link mod3 supplier
      src remaining).trans (Nat.le_max_right A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R3_H2_R1_H1_R1_H2_R1
