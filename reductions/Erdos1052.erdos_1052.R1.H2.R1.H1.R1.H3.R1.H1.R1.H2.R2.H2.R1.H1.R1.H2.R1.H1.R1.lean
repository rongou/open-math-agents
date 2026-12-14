import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1

/-! Abundancy forces six small exact-square components. Saturation of the binary budget then excludes binary exponents below 32. The adjacent odd-exponent branch independently proves the exact 29-component in PQAbundance.force_square_29. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

/-- Bounds from the fixed simple components, saturation at 5 and the binary budget. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 24 ≤ padicValNat 2 n →
    n.factorization 3 = 5 → (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    n.factorization 29 = 2 ∧ 6 ≤ (n.primeFactors.filter (fun p => 29≤p ∧ p≤5000 ∧ n.factorization p=2)).card ∧
      (61^2 ∣ n → 4 ∣ padicValNat 2 n → 32 ≤ padicValNat 2 n)

/-- Ordinary divisors. A bound on the base prime suffices. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let e := n.factorization
    let d := fun p : ℕ => 2 ^ (e p).factorization 2
    let u := fun p : ℕ => (p ^ d p + 1) / 2
    let edge := fun p r : ℕ => p < r ∧ e p % 2 = 0 ∧ r.Prime ∧ r ∣ u p
    Erdos1052.IsUnitaryPerfect n → 32 ≤ padicValNat 2 n → e 3 = 5 → 61^2 ∣ n →
    4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    e 29 = 2 → 421^2 ∣ n →
    6 ≤ (n.primeFactors.filter (fun p => 29≤p ∧ p≤5000 ∧ n.factorization p=2)).card →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → e q % 2 = 0 →
    (2^(padicValNat 2 n)+1).factorization q % 2 = 1 → 4*d 2 ∣ q-1 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + p^e p)).factorization q % 2 = 1 →
    ∀ p : ℕ, p.Prime → 37 < p → Relation.ReflTransGen edge q p →
    (∀ s ∈ (u p).primeFactors, s < p) →
    p % 4 = 1 → e p % 2 = 0 → 2 * d p < p →
    d p ≤ ∑ r ∈ (u p).primeFactors, (u p).factorization r →
    2*d p*(u p).primeFactors.card ≤ p-2 →
    (∀ j : ℕ, j*(p-2)<2*(d p)^2 → ∃ r∈(u p).primeFactors,
      r^(j+1) ∣ u p ∧ r^(j+1) ∣ p^(r-1)-1) →
    ∀ r : ℕ, r.Prime → 37 < r → r < p → 2 ≤ e r →
      r ∣ u p → orderOf (p : ZMod r) = 2 * d p → 2 * d p ∣ r-1 →
      (u p).factorization r = (p^(r-1)-1).factorization r →
      (p^(r-1)-1).factorization r = 1 → r ≤ L

/-- Repeated divisors. Bound the full prime power in the Fermat congruence. -/
def H3 : Prop :=
  ∃ L : ℕ, ∀ n : ℕ,
    let e := n.factorization
    let d := fun p : ℕ => 2 ^ (e p).factorization 2
    let u := fun p : ℕ => (p ^ d p + 1) / 2
    let edge := fun p r : ℕ => p < r ∧ e p % 2 = 0 ∧ r.Prime ∧ r ∣ u p
    Erdos1052.IsUnitaryPerfect n → 32 ≤ padicValNat 2 n → e 3 = 5 → 61^2 ∣ n →
    4 ∣ padicValNat 2 n →
    (∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ e p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) →
    e 29 = 2 → 421^2 ∣ n →
    6 ≤ (n.primeFactors.filter (fun p => 29≤p ∧ p≤5000 ∧ n.factorization p=2)).card →
    ∀ q : ℕ, q.Prime → 37 < q → q % 8 = 1 → e q % 2 = 0 →
    (2^(padicValNat 2 n)+1).factorization q % 2 = 1 → 4*d 2 ∣ q-1 →
    (∏ p ∈ n.primeFactors.erase 2, (1 + p^e p)).factorization q % 2 = 1 →
    ∀ p : ℕ, p.Prime → 37 < p → Relation.ReflTransGen edge q p →
    (∀ s ∈ (u p).primeFactors, s < p) →
    p % 4 = 1 → e p % 2 = 0 → 2 * d p < p →
    d p ≤ ∑ r ∈ (u p).primeFactors, (u p).factorization r →
    2*d p*(u p).primeFactors.card ≤ p-2 →
    (∀ j : ℕ, j*(p-2)<2*(d p)^2 → ∃ r∈(u p).primeFactors,
      r^(j+1) ∣ u p ∧ r^(j+1) ∣ p^(r-1)-1) →
    ∀ r : ℕ, r.Prime → 37 < r → r < p → 2 ≤ e r →
      r ∣ u p → orderOf (p : ZMod r) = 2 * d p → 2 * d p ∣ r-1 →
      (u p).factorization r = (p^(r-1)-1).factorization r →
      2 ≤ (p^(r-1)-1).factorization r → r^((p^(r-1)-1).factorization r) ≤ L

/-- A primitive component of an odd prime factor of a unitary perfect number divides it. -/
theorem primitive_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pm : p∈n.primeFactors)
    (hp : p≠2) :
    (p^(2^(n.factorization p).factorization 2)+1)/2 ∣ n := by
  let e := n.factorization p
  let d := 2^e.factorization 2
  have he : e≠0 := Finsupp.mem_support_iff.mp pm
  have po := (Nat.prime_of_mem_primeFactors pm).odd_of_ne_two hp
  have oddpow : p^d%2=1 := Nat.odd_iff.mp (po.pow : Odd (p^d))
  have hh : 2*((p^d+1)/2)=p^d+1 := by omega
  have om : Odd (ordCompl[2] e) :=
    Nat.odd_iff.mpr (by have := Nat.not_dvd_ordCompl Nat.prime_two he; omega)
  have split : d*(ordCompl[2] e)=e := Nat.ordProj_mul_ordCompl_eq_self _ _
  have hd : p^d+1 ∣ p^e+1 := by
    conv_rhs => rw [←split,pow_mul]
    simpa only [one_pow] using om.nat_add_dvd_pow_add_pow (p^d) 1
  have hprod := Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) pm
  rw [prod_eq_two_mul hn,add_comm 1] at hprod
  apply (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp
  change 2*((p^d+1)/2) ∣ 2*n
  rw [hh]
  exact hd.trans hprod

/-- Every vertex reached from a dividing odd prime remains an odd prime factor. -/
theorem chain_mem {n q p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hq : q ∈ n.primeFactors) (hq2 : 2<q)
    (reach : Relation.ReflTransGen (fun i j : ℕ => i<j ∧ n.factorization i%2=0 ∧
      j.Prime ∧ j∣(i^(2^(n.factorization i).factorization 2)+1)/2) q p) :
    p ∈ n.primeFactors ∧ 2<p := by
  induction reach with
  | refl => exact ⟨hq,hq2⟩
  | tail _ step ih =>
    obtain ⟨hlt,_,hp,hd⟩ := step
    exact ⟨Nat.mem_primeFactors.mpr ⟨hp,hd.trans (primitive_dvd hn ih.1 (by omega)),hn.2.ne'⟩,by omega⟩

/-- The forced 29-squared factor supplies 421, which must itself occur at least twice. -/
theorem forced_421_square {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h29 : n.factorization 29=2) (hs : ∀ p : ℕ, (p.Prime ∧ 5 ≤ p ∧ n.factorization p = 1) ↔ p ∈ ({5,7,11,13,17,19,23,31,37} : Finset ℕ)) : 421^2 ∣ n := by
  have hmem : 29 ∈ n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization 29 ≠ 0 by omega)
  have hprod := Finset.dvd_prod_of_mem (fun t : ℕ => 1+t^n.factorization t) hmem
  rw [prod_eq_two_mul hn,h29] at hprod
  have hc : 2*421 ∣ 2*n := (by decide : 2*421 ∣ 1+29^2).trans hprod
  have hd : 421 ∣ n := (Nat.mul_dvd_mul_iff_left (by decide : 0<2)).mp hc
  have hp : Nat.Prime 421 := by norm_num
  have hv := hp.factorization_pos_of_dvd hn.2.ne' hd
  have h1 : n.factorization 421 ≠ 1 := fun he => (by decide : 421 ∉ ({5,7,11,13,17,19,23,31,37}:Finset ℕ))
    ((hs 421).mp ⟨hp,by decide,he⟩)
  exact (hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)

theorem terminal_29_bound {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h29 : n.factorization 29=2) (hp : p∈n.primeFactors) (hp2 : p≠2) :
    29^(((p^(2^(n.factorization p).factorization 2)+1)/2).factorization 29) ≤ 841 := by
  let u := (p^(2^(n.factorization p).factorization 2)+1)/2
  have hu := primitive_dvd hn hp hp2
  have hne : u≠0 := by intro hh; change u∣n at hu; rw [hh,zero_dvd_iff] at hu; exact hn.2.ne' hu
  have hle := ((Nat.factorization_le_iff_dvd hne hn.2.ne').mpr hu) 29
  rw [h29] at hle
  exact Nat.pow_le_pow_right (by decide : 0<29) hle


theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro lock
  rintro ⟨A,ordinary⟩ ⟨B,repeated⟩
  refine ⟨max 841 (max A B),?_⟩
  intro n
  dsimp only
  intro hn ha h3 h61 h4 hs q hq hqbig hqres hqe hbin hind hodd p hp hpb reach
    stop modp he hdp mult card lifted r hr hrbranch hlt high hdv ho hindr hval
  let u := (p^(2^(n.factorization p).factorization 2)+1)/2
  obtain ⟨h29, hSix, hBinary⟩ := lock n hn ha h3 hs
  have h32 := hBinary h61 h4
  have h421 := forced_421_square hn h29 hs
  have balance := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1.binary_balance hn (q:=q) (by omega) (by omega)
  have qmem : q∈n.primeFactors := Finsupp.mem_support_iff.mpr (show n.factorization q≠0 by omega)
  have pmem := chain_mem hn qmem (by omega) reach
  rcases hrbranch with rfl|large
  · exact (terminal_29_bound hn h29 pmem.1 (by omega)).trans (le_max_left _ _)
  have ud : u ∣ n := primitive_dvd hn pmem.1 (by omega)
  have un : u ≠ 0 := by intro hh; rw [hh,zero_dvd_iff] at ud; exact hn.2.ne' ud
  have vpos := hr.factorization_pos_of_dvd un hdv
  change u.factorization r = (p^(r-1)-1).factorization r at hval
  by_cases hone : (p^(r-1)-1).factorization r=1
  · have hh := ordinary n hn h32 h3 h61 h4 hs h29 h421 hSix q hq hqbig hqres hqe hbin hind hodd
        p hp hpb reach stop modp he hdp mult card lifted r hr large hlt high hdv ho hindr hval hone
    change r^(u.factorization r) ≤ _
    rw [hval,hone,pow_one]
    exact hh.trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hh := repeated n hn h32 h3 h61 h4 hs h29 h421 hSix q hq hqbig hqres hqe hbin hind hodd
        p hp hpb reach stop modp he hdp mult card lifted r hr large hlt high hdv ho hindr hval (by omega)
    change r^(u.factorization r) ≤ _
    rw [hval]
    exact hh.trans ((le_max_right _ _).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1
