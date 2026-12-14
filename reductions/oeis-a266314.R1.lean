import OMAStatements.S_oeis_a266314

/-!
The cubic case and two quintic progressions admit polynomial identities.
For every odd exponent the norm identity below handles every target which
is already a sum of two squares, including zero and squares. Weighted
descent removes (2p)-th powers. H3 is a sufficient remaining sieve problem:
find one nonsquare value with even valuations at the inert primes.
Uses notes #787400, #792886 and #798338 by @thejaytang.
-/

namespace OMA.R_oeis_a266314_R1

private lemma normCase {p : ℕ} (h : Odd p) {m : ℤ}
    (hm : ∃ a b : ℕ, m = (a:ℤ)^2 + (b:ℤ)^2) :
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^p = y^2 + z^2 := by
  obtain ⟨k,rfl⟩ := h
  by_cases zero : m = 0
  · refine ⟨2,2^k,2^k,by decide,by positivity,by positivity,?_⟩
    rw [zero,pow_succ,mul_comm 2 k,pow_mul]
    ring
  obtain ⟨a,b,ha,hb,e⟩ : ∃ a b : ℤ, 0 ≤ b ∧ b ≤ a ∧ m = a^2 + b^2 := by
    obtain ⟨a,b,rfl⟩ := hm
    rcases le_total (a:ℤ) b with le|le
    · exact ⟨b,a,by positivity,le,add_comm _ _⟩
    · exact ⟨a,b,by positivity,le,rfl⟩
  have pos : 0 < a := by
    by_contra! h
    have := show b = 0 by omega
    have := show a = 0 by omega
    simp_all
  let x := 4*m
  have hx : 0 < x := by dsimp [x]; rw [e]; positivity
  let c := 2*x^k
  have hc : 1 < c := by have : 0 < x^k := (by positivity); dsimp [c]; omega
  refine ⟨x,c*a-b,c*b+a,hx,sub_pos.mpr (hb.trans_lt (lt_mul_of_one_lt_left pos hc)),
    by have : 0 < c := (by omega); positivity,?_⟩
  rw [pow_succ,mul_comm 2 k,pow_mul]
  change m + (x^k)^2 * (4*m) = _
  dsimp only [c]
  generalize x^k = t
  rw [e]
  ring

def H1 : Prop := ∀ m : ℤ, ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    m + x^3 = y^2 + z^2

def H2 : Prop := ∀ m : ℤ, (64 ∣ m ∨ ∃ t : ℤ, m = 1944*t + 12636) →
    ∃ x y z : ℤ, 0 < x ∧ 0 < y ∧ 0 < z ∧ m + x^5 = y^2 + z^2

def H3 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m : ℤ,
    (∀ d : ℕ, 1 < d → ¬ (d:ℤ)^(2*p) ∣ m) →
    (¬ ∃ a b : ℕ, m = (a:ℤ)^2 + (b:ℤ)^2) →
    (p = 5 → ¬ (64 ∣ m ∨ ∃ t : ℤ, m = 1944*t + 12636)) →
    ∃ (x : ℤ) (n : ℕ), 0 < x ∧ m + x^p = n ∧ ¬ IsSquare n ∧
      ∀ q ∈ n.primeFactors, q % 4 = 3 → Even (padicValNat q n)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a266314.main := by
  intro h1 h2 h3 p hp odd m
  induction m using (measure Int.natAbs).wf.induction with
  | h m ih =>
    by_cases norm : ∃ a b : ℕ, m = (a:ℤ)^2 + (b:ℤ)^2
    · exact normCase odd norm
    by_cases free : ∀ d : ℕ, 1 < d → ¬ (d:ℤ)^(2*p) ∣ m
    · by_cases three : p = 3
      · subst p; exact h1 m
      have five : 5 ≤ p := by have := hp.two_le; obtain ⟨k,hk⟩ := odd; omega
      by_cases fam : p = 5 ∧ (64 ∣ m ∨ ∃ t : ℤ, m = 1944*t + 12636)
      · rw [fam.1]; exact h2 m fam.2
      obtain ⟨x,n,hx,e,ns,vals⟩ := h3 p hp five m free norm fun h a => fam ⟨h,a⟩
      obtain ⟨a,b,eq⟩ := Nat.eq_sq_add_sq_iff.mpr vals
      have ha : a ≠ 0 := by
        intro h
        exact ns ⟨b,by simpa [h,pow_two] using eq⟩
      have hb : b ≠ 0 := by
        intro h
        exact ns ⟨a,by simpa [h,pow_two] using eq⟩
      exact ⟨x,a,b,hx,by positivity,by positivity,by rw [e,eq]; push_cast; rfl⟩
    push Not at free
    obtain ⟨d,hd,q,eq⟩ := free
    have smaller : q.natAbs < m.natAbs := by
      have hq : q ≠ 0 := by
        intro h
        exact norm ⟨0,0,by simp [eq,h]⟩
      rw [eq,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
      exact lt_mul_of_one_lt_left (Int.natAbs_pos.mpr hq)
        (one_lt_pow₀ hd (by have := hp.pos; omega))
    obtain ⟨x,y,z,hx,hy,hz,e⟩ := ih q smaller
    refine ⟨d^2*x,(d:ℤ)^p*y,(d:ℤ)^p*z,by positivity,by positivity,by positivity,?_⟩
    rw [eq,mul_pow,← pow_mul,← mul_add,e,mul_pow,mul_pow,← pow_mul,mul_comm 2 p]
    ring

end OMA.R_oeis_a266314_R1
