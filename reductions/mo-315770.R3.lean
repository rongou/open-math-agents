import OMAStatements.S_mo_315770
import Mathlib

/-!
# Sun's shifted divisor sum via prime extensions

Write n = p*m with p the largest prime divisor, allowing p to divide m.
For each r dividing m, test p*r+1 against an lcm built solely from m and r.
Its entries are s+1 for s dividing m and |r-s| for s dividing m other than r.
This eliminates p from the right hand side of every test. In particular
the test at r=m restricts n+1 to a finite divisor list computed from m.

H1 is the arithmetic identity behind this elimination. It holds for arbitrary
finite sets. H2 asks for one failed test for every extension. It is a
sufficient condition, and remains open. The proof of necessity below adapts
the denominator clearing in @lb7932's mo-315770.R1.H2.R1 and the unique
prime-power obstruction in ArneBewersdorff's desk work.
-/

namespace OMA.R_mo_315770_R3

/-- Eliminate a common multiplier from all competing denominators. -/
def H1 : Prop :=
  ∀ (T : Finset ℕ) (p r B : ℕ),
    (p*r+1 ∣ Nat.lcm B (T.lcm fun s => p*s+1)) ↔
    (p*r+1 ∣ Nat.lcm B (T.lcm fun s => Nat.dist r s))

/-- The extension sieve. A repeated largest prime is allowed. -/
def H2 : Prop :=
  ∀ m p : ℕ, 0 < m → p.Prime → (∀ q ∈ m.primeFactors, q ≤ p) →
    p*m+1 ∈ (Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase m).lcm fun s => Nat.dist m s)).divisors →
    ∃ r ∈ m.divisors.erase m, ¬ p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s)

/-- If the sum is integral, each denominator divides every common multiple
of the other denominators. -/
lemma clear_one (n x B : ℕ) (hx : x ∈ n.divisors)
    (hB : ∀ d ∈ n.divisors.erase x, d+1 ∣ B) (z : ℤ)
    (hz : ∑ d ∈ n.divisors, (1 : ℚ) / ((d : ℚ) + 1) = z) : x+1 ∣ B := by
  let T := n.divisors.erase x
  let A := ∑ d ∈ T, B / (d+1)
  have hA : (B : ℚ) * ∑ d ∈ T, (1 : ℚ) / ((d : ℚ) + 1) = A := by
    unfold A
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Nat.cast_div (hB d hd) (by positivity)]
    push_cast
    ring
  have he : (B : ℚ) = ((x : ℚ) + 1) * ((z : ℚ) * B - A) := by
    have e : (z : ℚ) * B = B / ((x : ℚ) + 1) + A := by
      rw [← hz, ← Finset.add_sum_erase _ _ hx, ← hA]
      unfold T
      ring
    rw [e]
    have hxq : (0 : ℚ) < (x : ℚ) + 1 := by positivity
    field_simp
    ring
  apply Int.natCast_dvd_natCast.mp
  exact ⟨z * B - A, by exact_mod_cast he⟩

/-- Every divisor of pm is either inherited from m or is p times one
of its divisors. No coprimality assumption is needed. -/
lemma split_dvd {m p d : ℕ} (hp : p.Prime) (hd : d ∣ p*m) :
    d ∣ m ∨ ∃ s, s ∣ m ∧ d = p*s := by
  obtain ⟨u, v, hu, hv, rfl⟩ := Nat.dvd_mul.mp hd
  rcases (Nat.dvd_prime hp).mp hu with rfl|rfl
  · exact .inl (by simpa using hv)
  · exact .inr ⟨v, hv, rfl⟩

theorem necessary (h : H1) (m p : ℕ) (hm : 0 < m) (hp : p.Prime)
    (z : ℤ) (hz : ∑ d ∈ (p*m).divisors, (1 : ℚ) / ((d : ℚ) + 1) = z) :
    ∀ r ∈ m.divisors, p*r+1 ∣ Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase r).lcm fun s => Nat.dist r s) := by
  intro r hr
  apply (h _ _ _ _).mp
  have hr' : p*r ∈ (p*m).divisors :=
    Nat.mem_divisors.mpr ⟨mul_dvd_mul_left p (Nat.dvd_of_mem_divisors hr),
      (Nat.mul_pos hp.pos hm).ne'⟩
  apply clear_one _ _ _ hr' _ z hz
  intro d hd
  obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hd
  rcases split_dvd hp (Nat.dvd_of_mem_divisors hmem) with ha|⟨s, hs, rfl⟩
  · have hd' := Nat.mem_divisors.mpr ⟨ha, hm.ne'⟩
    exact (Finset.dvd_lcm (f := fun s => s+1) hd').trans (Nat.dvd_lcm_left _ _)
  · have hs' : s ∈ m.divisors.erase r := Finset.mem_erase.mpr
      ⟨fun e => hne (by rw [e]), Nat.mem_divisors.mpr ⟨hs, hm.ne'⟩⟩
    exact (Finset.dvd_lcm (f := fun s => p*s+1) hs').trans (Nat.dvd_lcm_right _ _)

lemma modulus_ne_zero (m : ℕ) : Nat.lcm (m.divisors.lcm fun s => s+1)
      ((m.divisors.erase m).lcm fun s => Nat.dist m s) ≠ 0 := by
  apply Nat.lcm_ne_zero
  · exact Finset.lcm_ne_zero_iff.mpr (fun s _ => Nat.succ_ne_zero s)
  · apply Finset.lcm_ne_zero_iff.mpr
    intro s hs
    have hne := (Finset.mem_erase.mp hs).1
    unfold Nat.dist
    omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_315770.main := by
  intro h test n hn z hz
  by_cases ho : n = 1
  · subst n
    simp only [Nat.divisors_one, Finset.sum_singleton, Nat.cast_one] at hz
    have he : (2 : ℚ)*z = 1 := by linarith
    have he' : (2 : ℤ)*z = 1 := by exact_mod_cast he
    omega
  obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd ho
  have hs : n.primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hd, hn.ne'⟩⟩
  let p := n.primeFactors.max' hs
  have hmax : ∀ t ∈ n.primeFactors, t ≤ p := fun t ht => Finset.le_max' _ t ht
  have hp : p ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp', hpn, _⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨m, hm⟩ := hpn
  have hm' : 0 < m := Nat.pos_of_ne_zero (fun e => by rw [hm, e, mul_zero] at hn; omega)
  rw [hm] at hz
  have htests := necessary h m p hm' hp' z hz
  have hfirst := Nat.mem_divisors.mpr
    ⟨htests m (Nat.mem_divisors_self m hm'.ne'), modulus_ne_zero m⟩
  obtain ⟨r, hr, hfail⟩ := test m p hm' hp' (by
    intro t ht
    apply hmax
    obtain ⟨ht', htm, _⟩ := Nat.mem_primeFactors.mp ht
    exact Nat.mem_primeFactors.mpr ⟨ht', htm.trans ⟨p, by rw [hm, mul_comm]⟩, hn.ne'⟩) hfirst
  exact hfail (htests r (Finset.mem_erase.mp hr).2)

end OMA.R_mo_315770_R3
