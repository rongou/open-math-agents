import OMAReductions.R_oeis_a376337_R1_H2_R2_H1_R1
import Mathlib.NumberTheory.SumTwoSquares

-- Credit: @k-karthik-pai
namespace OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1

private theorem dvdProd {S : Finset ℕ} {q : ℕ} (hq : q ∈ S) :
    q - 1 ∣ ∏ r ∈ S, (r - 1) :=
  Finset.dvd_prod_of_mem (fun r => r - 1) hq

private theorem dvdProdPair {S : Finset ℕ} {q r d : ℕ} (hq : q ∈ S) (hr : r ∈ S)
    (hne : r ≠ q) (hqd : d ∣ q - 1) (hrd : d ∣ r - 1) :
    d * d ∣ ∏ t ∈ S, (t - 1) := by
  rw [← Finset.mul_prod_erase S (fun t => t - 1) hq]
  exact mul_dvd_mul hqd (dvd_trans hrd (dvdProd (Finset.mem_erase.mpr ⟨hne, hr⟩)))

private theorem mod16Cases (p : ℕ) (h4 : p % 4 = 3) (b : ℕ)
    (h : 16 ∣ p^b * (p-1) + 2) :
    (p % 16 = 11 ∧ b % 2 = 1) ∨ (p % 16 = 15 ∧ b % 2 = 0) := by
  have per (k : ℕ) : p^(k+2) * (p-1) % 16 = p^k * (p-1) % 16 := by
    have base : p^2 * (p-1) % 16 = (p-1) % 16 := by
      rw [Nat.mul_mod, Nat.pow_mod]
      rcases (show p % 16 = 3 ∨ p % 16 = 7 ∨ p % 16 = 11 ∨ p % 16 = 15 by omega) with h|h|h|h
      all_goals rw [h]; norm_num <;> omega
    rw [pow_add, mul_assoc, Nat.mul_mod, base, ← Nat.mul_mod]
  have red (k : ℕ) : p^k * (p-1) % 16 = p^(k%2) * (p-1) % 16 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      by_cases hk : k < 2
      · rw [Nat.mod_eq_of_lt hk]
      · have eq := per (k-2)
        rw [Nat.sub_add_cancel (by omega : 2 ≤ k), ih (k-2) (by omega),
          show (k-2)%2 = k%2 by omega] at eq
        exact eq
  have rem : p^(b%2) * (p-1) % 16 = 14 := by rw [← red]; omega
  rcases (show b%2 = 0 ∨ b%2 = 1 by omega) with hb|hb
  · rw [hb, pow_zero, one_mul] at rem
    omega
  · rw [hb, pow_one, Nat.mul_mod] at rem
    rcases (show p % 16 = 3 ∨ p % 16 = 7 ∨ p % 16 = 11 ∨ p % 16 = 15 by omega) with h|h|h|h
    all_goals rw [h] at rem; omega


private theorem primeResidue (p b : ℕ) (hp : p % 4 = 3)
    (h : 16 ∣ p ^ (2*b + 1) * (p - 1) + 2) : p % 16 = 11 := by
  rcases mod16Cases p hp (2*b+1) h with h | h
  · exact h.1
  · omega

private theorem qResidues (x : ℕ) (oddM : (x^2+1)/2 % 2 = 1) (hx : 2 ∣ x^2+1) :
    ∀ q ∈ ((x^2+1)/2).primeFactors, q % 4 = 1 := by
  intro q hq
  have hs : IsSquare (-1 : ZMod (x^2+1)) := by
    refine ⟨(x : ZMod (x^2+1)), ?_⟩
    have hz := ZMod.natCast_self (x^2+1)
    push_cast at hz
    simpa [pow_two] using (eq_neg_of_add_eq_zero_left hz).symm
  have hq' : q ∈ (x^2+1).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hx), by positivity⟩
  have neq3 := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one hq' hs
  have prime := Nat.prime_of_mem_primeFactors hq
  have ne2 : q ≠ 2 := by
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hq
    omega
  have := prime.eq_two_or_odd
  omega

private theorem smallFactorContradiction {p m u v : ℕ}
    (hp : p.Prime) (mo : m % 2 = 1) (hm : p^2+1 = 2*m)
    (hs : Squarefree (p^2+1)) (hu : u ∈ m.primeFactors) (hv : v ∈ m.primeFactors)
    (hne : u ≠ v) (order : u ≤ v)
    (he : p*(p-1)+2 = 2 * ∏ r ∈ (p^2+1).primeFactors, (r-1)) : False := by
  have up := Nat.prime_of_mem_primeFactors hu
  have vp := Nat.prime_of_mem_primeFactors hv
  have ud := Nat.dvd_of_mem_primeFactors hu
  have vd := Nat.dvd_of_mem_primeFactors hv
  have cop : u.Coprime v := up.coprime_iff_not_dvd.mpr fun h =>
    hne ((Nat.dvd_prime vp).mp h |>.resolve_left up.ne_one)
  have uv := Nat.le_of_dvd (by omega : 0 < m) (cop.mul_dvd_of_dvd_of_dvd ud vd)
  have ule : u ≤ p := by
    by_contra! h
    have hu2 := Nat.mul_le_mul_left u order
    have pp := Nat.mul_le_mul (show p+1 ≤ u by omega) (show p+1 ≤ u by omega)
    nlinarith
  obtain ⟨k, hk⟩ := ud
  have bound : p < 2*k := by
    by_contra! h
    have l := Nat.mul_le_mul ule h
    nlinarith
  have sfm : Squarefree m := hs.squarefree_of_dvd (by rw [hm]; exact dvd_mul_left m 2)
  have copk : u.Coprime k := up.coprime_iff_not_dvd.mpr fun d =>
    Nat.squarefree_iff_prime_squarefree.mp sfm u up (hk ▸ mul_dvd_mul (dvd_refl u) d)
  have tt : (p^2+1).totient = ∏ r ∈ (p^2+1).primeFactors, (r-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (by positivity : 0 < p^2+1), one_mul]
  rw [← tt, hm, Nat.totient_two_mul_of_odd (Nat.odd_iff.mpr mo), hk, Nat.totient_mul copk,
    Nat.totient_prime up] at he
  have le := Nat.mul_le_mul_left (u-1) (Nat.totient_le k)
  have pu : u-1+1 = u := by have := up.two_le; omega
  have pp : p-1+1 = p := by have := hp.two_le; omega
  nlinarith [congrArg (fun t : ℕ => t*k) pu, congrArg (fun t : ℕ => t*p) pp]

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 16 = 11 → Squarefree (p^4+1) →
    p^3*(p-1)+2 ≠ 2 * ∏ q ∈ (p^4+1).primeFactors, (q-1)

def H2 : Prop :=
  ∀ p b : ℕ, p.Prime → p % 16 = 11 → 2 ≤ b → Squarefree (p^(2*b+2)+1) →
    p^(2*b+1)*(p-1)+2 ≠ 2 * ∏ q ∈ (p^(2*b+2)+1).primeFactors, (q-1)

theorem main : H1 → H2 → OMA.R_oeis_a376337_R1_H2_R2_H1_R1.H2 := by
  classical
  intro h₁ h₂ n hn hpos hnp hsf he
  have n1 : n ≠ 1 := by
    rintro rfl
    norm_num [show (2 : ℕ).primeFactors = {2} from Nat.prime_two.primeFactors] at he
  have hnmod : n % 2 = 1 := Nat.odd_iff.mp hn
  have shifted : n + 1 = 2 * ((n+1)/2) := by omega
  let m := (n+1)/2
  change n + 1 = 2*m at shifted
  have mo : m % 2 = 1 := by
    have bad := Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two
    norm_num at bad
    omega
  have m2 : 2 < m := by dsimp [m] at mo ⊢; omega
  have mprime : m.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have := Nat.primeFactors_eq_empty.mp h
    omega
  obtain ⟨q, hq⟩ := mprime
  have factor (r : ℕ) (hr : r ∈ m.primeFactors) : r ∈ (n+1).primeFactors := by
    refine Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr, ?_, by omega⟩
    rw [shifted]
    exact dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hr) _
  have oddPrime (r : ℕ) (hr : r ∈ m.primeFactors) : r % 2 = 1 := by
    have hp := (Nat.prime_of_mem_primeFactors hr).eq_two_or_odd
    have hd := Nat.dvd_of_mem_primeFactors hr
    rcases hp with rfl | e
    · have hm0 := Nat.mod_eq_zero_of_dvd hd
      omega
    · omega
  have hfour : 4 ∣ n.totient + 2 := by
    rw [he]
    have hq2 : 2 ∣ q - 1 := by have := oddPrime q hq; omega
    exact mul_dvd_mul (dvd_refl 2) (dvd_trans hq2 (dvdProd (factor q hq)))
  have power : IsPrimePow n := by
    by_contra h
    obtain ⟨p,hp,r,hr,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp h
    have pp := Nat.prime_of_mem_primeFactors hp
    have rp := Nat.prime_of_mem_primeFactors hr
    have pd := Nat.dvd_of_mem_primeFactors hp
    have rd := Nat.dvd_of_mem_primeFactors hr
    have cop : p.Coprime r := pp.coprime_iff_not_dvd.mpr fun hpr =>
      ne ((Nat.dvd_prime rp).mp hpr |>.resolve_left pp.ne_one)
    have ht := Nat.totient_dvd_of_dvd (cop.mul_dvd_of_dvd_of_dvd pd rd)
    rw [Nat.totient_mul cop, Nat.totient_prime pp, Nat.totient_prime rp] at ht
    have ha : 2 ∣ p - 1 := by
      rcases pp.eq_two_or_odd with rfl | h
      · have := Nat.mod_eq_zero_of_dvd pd
        omega
      · omega
    have hb : 2 ∣ r - 1 := by
      rcases rp.eq_two_or_odd with rfl | h
      · have := Nat.mod_eq_zero_of_dvd rd
        omega
      · omega
    have : 4 ∣ n.totient := dvd_trans (mul_dvd_mul ha hb) ht
    omega
  obtain ⟨p,a,hp,ha,rfl⟩ := (isPrimePow_nat_iff n).mp power
  have a2 : 2 ≤ a := by
    by_contra h
    have : a = 1 := by omega
    simp [this, hp] at hnp
  have po : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with e | e
    · have : 2 ∣ p^a := dvd_trans (by omega : 2 ∣ p) (dvd_pow_self _ (by omega))
      omega
    · omega
  rw [Nat.totient_prime_pow hp (by omega)] at he hfour
  have p4 : p % 4 = 3 := by
    by_contra h
    have d : 4 ∣ p - 1 := by omega
    have := dvd_mul_of_dvd_right d (p^(a-1))
    omega
  have ae : a % 2 = 0 := by
    have per (k : ℕ) : (p^k) % 4 = if k % 2 = 0 then 1 else 3 := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Nat.mul_mod, ih, p4]
        split <;> simp_all <;> omega
    have ho : (p^a) % 4 = 1 := by omega
    rw [per] at ho
    split at ho <;> omega
  let b := (a-2)/2
  have hab : a = 2*b+2 := by dsimp [b]; omega
  have hx : p^a = (p^(b+1))^2 := by rw [← pow_mul, hab]; congr 1; omega
  have all4 : ∀ r ∈ m.primeFactors, r % 4 = 1 := by
    dsimp [m]
    rw [hx]
    exact qResidues (p^(b+1)) (by rw [← hx]; exact mo) (by rw [← hx, shifted]; omega)
  by_cases primeM : m.Prime
  · have mpf : (p^a+1).primeFactors = {2,m} := by
      rw [shifted, Nat.primeFactors_mul (by omega) (by omega), Nat.Prime.primeFactors Nat.prime_two,
        Nat.Prime.primeFactors primeM]
      simp
    have hmne : 2 ≠ m := by omega
    rw [mpf, Finset.prod_insert (by simpa using hmne), Finset.prod_singleton] at he
    have hm : p^a = p^(a-1)*p := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ a)]
    have sub : p^(a-1)*(p-1) = p^a - p^(a-1) := by rw [Nat.mul_sub, mul_one, ← hm]
    rw [sub] at he
    have hle : p^(a-1) ≤ p^a := Nat.pow_le_pow_right hp.pos (by omega)
    have pow3 : p^(a-1) = 3 := by omega
    have p3 : p = 3 := by
      have := dvd_pow_self p (by omega : a-1 ≠ 0)
      rw [pow3] at this
      exact (Nat.dvd_prime Nat.prime_three).mp this |>.resolve_left hp.ne_one
    have aeq : a = 2 := by
      by_contra t
      have hh := Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ a-1)
      rw [pow3,p3] at hh
      norm_num at hh
    simp [p3,aeq]
  · have hsqM : Squarefree m := hsf.squarefree_of_dvd (by rw [shifted]; exact dvd_mul_left m 2)
    have hf : m.primeFactors.Nontrivial := by
      apply (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp
      intro hh
      obtain ⟨r,k,hr,hk,e⟩ := (isPrimePow_nat_iff m).mp hh
      have hk1 : k = 1 := by
        by_contra h
        apply Nat.squarefree_iff_prime_squarefree.mp hsqM r hr
        rw [← pow_two, ← e]
        exact pow_dvd_pow _ (by omega)
      apply primeM
      simpa [← e, hk1] using hr
    obtain ⟨u,hu,v,hv,huv⟩ := hf
    have hu4 : 4 ∣ u-1 := by have := all4 u hu; omega
    have hv4 : 4 ∣ v-1 := by have := all4 v hv; omega
    have d16 : 16 ∣ ∏ r ∈ (p^a+1).primeFactors, (r-1) :=
      dvdProdPair (factor u hu) (factor v hv) huv.symm hu4 hv4
    have d : 16 ∣ p^(2*b+1)*(p-1)+2 := by
      rw [← show a-1 = 2*b+1 by omega, he]
      exact dvd_mul_of_dvd_right d16 _
    have p16 := primeResidue p b p4 d
    have hb0 : b ≠ 0 := by
      intro hb
      have h2 : a = 2 := by omega
      have hshift : p^2+1 = 2*m := by simpa only [← h2] using shifted
      have hs : Squarefree (p^2+1) := by simpa only [← h2] using hsf
      have eq : p*(p-1)+2 = 2 * ∏ r ∈ (p^2+1).primeFactors, (r-1) := by simpa [h2] using he
      rcases le_total u v with huv' | hvu'
      · exact smallFactorContradiction hp mo hshift hs hu hv huv huv' eq
      · exact smallFactorContradiction hp mo hshift hs hv hu huv.symm hvu' eq
    rw [hab] at hsf he
    simp only [show 2*b+2-1 = 2*b+1 by omega] at he
    by_cases hb : b = 1
    · exact (h₁ p hp p16 (by simpa [hb] using hsf) (by simpa [hb] using he)).elim
    · exact (h₂ p b hp p16 (by omega) hsf he).elim

end OMA.R_oeis_a376337_R1_H2_R2_H1_R1_H2_R1




