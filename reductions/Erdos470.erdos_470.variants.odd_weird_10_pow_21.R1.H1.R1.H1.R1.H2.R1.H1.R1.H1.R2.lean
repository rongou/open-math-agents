import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

/-! Lift a covering of a lower part of b to all of b, one prime power at a time.
If some lower part y of b has every subset sum of its proper divisors from 30 up to its
total minus 30, and each later prime power is small next to the sums before it, then b has
the same covering, and the given certificate with L = 30 and g = 6 forces E below 30.
The excess E = sigma(n) - 2n is 6 mod 12 here, and E = 6 or 18 is a sum of divisors of b. -/

namespace OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2

open Finset ArithmeticFunction

/-- Seven and eleven divide b, the excess is at least thirty, and no lower part of b lifts. -/
def H1 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → b.factorization 5 ≤ 1 →
    7 ∣ b → 11 ∣ b →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E → 30 ≤ E → E % 12 = 6 →
    (¬ (1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E

/-- Not both seven and eleven divide b, the excess is at least thirty, and no lower part lifts. -/
def H2 : Prop :=
  ∀ b q : ℕ, b.factorization 3 ≤ 1 → 5 ∣ b → b.factorization 5 ≤ 1 →
    ¬ (7 ∣ b ∧ 11 ∣ b) →
    1 < b → q.Prime → 3 ≤ q → b.Coprime q →
    (∀ p ∈ b.primeFactors, p < q) →
    let n := b*q
    n < 10^21 → Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) → 3 ∣ n →
    (¬ (n.primeFactors.card ≤ 4 ∨
      (1000000 ≤ q ∧ ∃ u v w x : ℕ, 0 < u ∧ 0 < v ∧ 0 < w ∧ 0 < x ∧
        b = 3^u * 5^v * 17^w * 233^x))) →
    let E : ℤ := (sigma 1 n : ℤ) - 2*(n : ℤ)
    let P := ∑ d ∈ b.properDivisors, (d : ℤ)
    let R := fun x : ℤ => ∃ s ⊆ b.properDivisors, (∑ d ∈ s, (d : ℤ)) = x
    let G : ℤ := Nat.gcd (sigma 1 b) (2*b)
    (¬ ∃ s ⊆ b.divisors, (∑ d ∈ s, (d : ℤ)) = E) →
    G ∣ E → 0 < E → 30 ≤ E → E % 12 = 6 →
    (¬ (1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ))) →
    (∀ L g : ℤ, 1 ≤ L → 1 ≤ g → (2*g+1)*(2*L+8*g+8) ≤ P →
    2 ≤ (b : ℤ)-P →
      (∀ y : ℤ, L ≤ y → y ≤ P-L → R y) →
      (∀ k : ℤ, 0 ≤ k → k < P → ∃ i : ℤ, R i ∧ k-g < i ∧ i ≤ k) →
      E < L ∧ G < L) →
    ∃ s ⊆ n.properDivisors.filter (fun d : ℕ => (d : ℤ) ≤ E), (∑ d ∈ s, (d : ℤ)) = E


/-- Translating an interval by a set with small gaps. -/
theorem translate (A C : ℤ → Prop) (L U m g Q : ℤ) (hm : 0 < m) (_hg : 1 ≤ g)
    (hA : ∀ t, L ≤ t → t ≤ U → A t)
    (hC : ∀ k, 0 ≤ k → k < Q → ∃ i, C i ∧ k - g < i ∧ i ≤ k)
    (hCQ : C Q) (hgap : m * g ≤ U - L + 1) :
    ∀ t, L ≤ t → t ≤ U + m * Q → ∃ a c, A a ∧ C c ∧ t = a + m * c := by
  intro t hLt htU
  by_cases hbig : m * Q ≤ t - L
  · exact ⟨t - m * Q, Q, hA _ (by linarith) (by linarith), hCQ, by ring⟩
  · have hbig : t - L < m * Q := not_le.mp hbig
    set k := (t - L) / m with hk
    have hmod := Int.emod_add_mul_ediv (t - L) m
    have hlt := Int.emod_lt_of_pos (t - L) hm
    have hge := Int.emod_nonneg (t - L) (ne_of_gt hm)
    have hk0 : 0 ≤ k := Int.ediv_nonneg (by linarith) hm.le
    have hkQ : k < Q := by
      by_contra h
      have h : Q ≤ k := not_lt.mp h
      have : m * Q ≤ m * k := mul_le_mul_of_nonneg_left h hm.le
      linarith
    obtain ⟨i, hi, hi1, hi2⟩ := hC k hk0 hkQ
    refine ⟨t - m * i, i, hA _ ?_ ?_, hi, by ring⟩
    · have : m * i ≤ m * k := mul_le_mul_of_nonneg_left hi2 hm.le
      linarith
    · have h1 : k - g + 1 ≤ i := by linarith
      have : m * (k - g + 1) ≤ m * i := mul_le_mul_of_nonneg_left h1 hm.le
      nlinarith

/-- Complement symmetry of subset sums. -/
theorem symm_sum (S : Finset ℕ) (x : ℤ) (h : ∃ s ⊆ S, (∑ d ∈ s, (d : ℤ)) = x) :
    ∃ s ⊆ S, (∑ d ∈ s, (d : ℤ)) = (∑ d ∈ S, (d : ℤ)) - x := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨S \ s, sdiff_subset, ?_⟩
  rw [Finset.sum_sdiff_eq_sub hs]

/-- Divisor decomposition: proper divisors of x p^(k+1) contain the divisors of x p^k and
p^(k+1) times the proper divisors of x, disjointly. -/
theorem decomp (x p k : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) (hx0 : 0 < x)
    (s t : Finset ℕ) (hs : s ⊆ (x * p ^ k).divisors) (ht : t ⊆ x.properDivisors) :
    ∃ u ⊆ (x * p ^ (k + 1)).properDivisors,
      (∑ d ∈ u, (d : ℤ)) = (∑ d ∈ s, (d : ℤ)) + (p : ℤ) ^ (k + 1) * ∑ d ∈ t, (d : ℤ) := by
  have hp0 : 0 < p := hp.pos
  have hM : 0 < p ^ (k + 1) := pow_pos hp0 _
  have hyz : x * p ^ k < x * p ^ (k + 1) :=
    Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self k)) hx0
  refine ⟨s ∪ t.image (fun e => e * p ^ (k + 1)), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with hd | hd
    · have hdv := Nat.mem_divisors.mp (hs hd)
      refine Nat.mem_properDivisors.mpr ⟨dvd_trans hdv.1 ⟨p, by ring⟩, ?_⟩
      exact lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hdv.1) hyz
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
      have hev := Nat.mem_properDivisors.mp (ht he)
      exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right hev.1 _,
        Nat.mul_lt_mul_of_pos_right hev.2 hM⟩
  · have hdisj : Disjoint s (t.image (fun e => e * p ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro d hd hd'
      obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd'
      have h1 : p ^ (k + 1) ∣ x * p ^ k :=
        dvd_trans (Dvd.intro_left e rfl) (Nat.mem_divisors.mp (hs hd)).1
      have h2 : p ^ k * p ∣ p ^ k * x := by
        rw [← pow_succ, mul_comm (p ^ k)]; exact h1
      exact hx (Nat.dvd_of_mul_dvd_mul_left (pow_pos hp0 k) h2)
    rw [Finset.sum_union hdisj, Finset.sum_image]
    · push_cast
      rw [Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl (fun e _ => by ring)
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_right hM hab

theorem sum_prop (n : ℕ) : (∑ d ∈ n.properDivisors, (d : ℤ)) = (sigma 1 n : ℤ) - n := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  push_cast; ring

theorem sum_prop_step (x p k : ℕ) (hp : p.Prime) (hx : ¬ p ∣ x) :
    (∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) =
      (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) + ((x * p ^ k : ℕ) : ℤ) +
        (p : ℤ) ^ (k + 1) * ∑ d ∈ x.properDivisors, (d : ℤ) := by
  have hc : ∀ j, Nat.Coprime x (p ^ j) := fun j =>
    Nat.Coprime.pow_right _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hx).symm
  rw [sum_prop, sum_prop, sum_prop, isMultiplicative_sigma.map_mul_of_coprime (hc _),
    isMultiplicative_sigma.map_mul_of_coprime (hc _), sigma_one_apply_prime_pow hp,
    sigma_one_apply_prime_pow hp, Finset.sum_range_succ _ (k + 1)]
  push_cast; ring

theorem mono (y z : ℕ) (hyz : y ∣ z) (hz : 0 < z) (v : ℤ)
    (h : ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = v) :
    ∃ s ⊆ z.properDivisors, (∑ d ∈ s, (d : ℤ)) = v := by
  obtain ⟨s, hs, hv⟩ := h
  refine ⟨s, fun d hd => ?_, hv⟩
  have := Nat.mem_properDivisors.mp (hs hd)
  exact Nat.mem_properDivisors.mpr ⟨dvd_trans this.1 hyz,
    lt_of_lt_of_le this.2 (Nat.le_of_dvd hz hyz)⟩

/-- The lift lemma (S). -/
theorem lift (x p k : ℕ) (L g : ℤ) (hp : p.Prime) (hx : ¬ p ∣ x) (hx0 : 0 < x) (hg : 1 ≤ g)
    (hcov : ∀ t : ℤ, L ≤ t → t ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - L →
      ∃ s ⊆ (x * p ^ k).properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hgap : ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ x.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, (∃ s ⊆ x.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - g < i ∧ i ≤ j)
    (hS : (p : ℤ) ^ (k + 1) * g ≤ (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) - 2 * L + 1)
    (hM : ((x * p ^ k : ℕ) : ℤ) - (∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ)) + 2 * L - 1 ≤
      (p : ℤ) ^ (k + 1) * ∑ d ∈ x.properDivisors, (d : ℤ)) :
    ∀ t : ℤ, L ≤ t → t ≤ (∑ d ∈ (x * p ^ (k + 1)).properDivisors, (d : ℤ)) - L →
      ∃ s ⊆ (x * p ^ (k + 1)).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
  rw [sum_prop_step x p k hp hx]
  set Py := ∑ d ∈ (x * p ^ k).properDivisors, (d : ℤ) with hPy
  set Px := ∑ d ∈ x.properDivisors, (d : ℤ) with hPx
  set y : ℕ := x * p ^ k with hy
  have hm : (0 : ℤ) < (p : ℤ) ^ (k + 1) := by have := hp.pos; positivity
  have hCQ : ∃ s ⊆ x.properDivisors, (∑ d ∈ s, (d : ℤ)) = Px := ⟨_, subset_refl _, rfl⟩
  intro t hLt htU
  by_cases h1 : t ≤ Py - L + (p : ℤ) ^ (k + 1) * Px
  · obtain ⟨a, c, ⟨s, hs, hsa⟩, ⟨s', hs', hsc⟩, rfl⟩ :=
      translate (fun a => ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = a)
        (fun c => ∃ s ⊆ x.properDivisors, (∑ d ∈ s, (d : ℤ)) = c) L (Py - L) _ g Px hm hg
        hcov hgap hCQ (by linarith) t hLt h1
    obtain ⟨u, hu, hsum⟩ := decomp x p k hp hx hx0 s s'
      (subset_trans hs (Nat.properDivisors_subset_divisors)) hs'
    exact ⟨u, hu, by rw [hsum, hsa, hsc]⟩
  · have h2 : (y : ℤ) + L ≤ t := by linarith
    obtain ⟨a, c, ⟨s, hs, hsa⟩, ⟨s', hs', hsc⟩, rfl⟩ :=
      translate (fun a => ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = a - y)
        (fun c => ∃ s ⊆ x.properDivisors, (∑ d ∈ s, (d : ℤ)) = c) ((y : ℤ) + L)
        ((y : ℤ) + Py - L) _ g Px hm hg
        (fun a h1 h2 => hcov (a - y) (by linarith) (by linarith)) hgap hCQ (by linarith)
        t h2 (by linarith)
    have hyn : y ∉ s := fun h => by
      have := Nat.mem_properDivisors.mp (hs h); omega
    have hsub : insert y s ⊆ y.divisors := by
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, (Nat.mul_pos hx0 (pow_pos hp.pos k)).ne'⟩
      · exact Nat.properDivisors_subset_divisors (hs hd)
    obtain ⟨u, hu, hsum⟩ := decomp x p k hp hx hx0 (insert y s) s' hsub hs'
    refine ⟨u, hu, ?_⟩
    rw [hsum, Finset.sum_insert hyn, hsa, hsc]
    ring

/-- Gap condition from coverage plus the two low-end conditions. -/
theorem gap_of_cov (n : ℕ) (L g : ℤ) (hg : 1 ≤ g)
    (hcov : ∀ t : ℤ, L ≤ t → t ≤ (∑ d ∈ n.properDivisors, (d : ℤ)) - L →
      ∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hdown : ∀ j : ℤ, 0 ≤ j → j < L →
      ∃ i : ℤ, (∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - g < i ∧ i ≤ j)
    (hup : ∀ j : ℤ, 0 < j → j ≤ L →
      ∃ i : ℤ, (∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + g) :
    ∀ j : ℤ, 0 ≤ j → j < (∑ d ∈ n.properDivisors, (d : ℤ)) →
      ∃ i : ℤ, (∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - g < i ∧ i ≤ j := by
  set P := ∑ d ∈ n.properDivisors, (d : ℤ) with hP
  intro j hj0 hjP
  by_cases hjL : j < L
  · exact hdown j hj0 hjL
  by_cases hjm : j ≤ P - L
  · exact ⟨j, hcov j (by linarith) hjm, by linarith, le_refl _⟩
  · obtain ⟨i, hi, hi1, hi2⟩ := hup (P - j) (by linarith) (by linarith)
    exact ⟨P - i, symm_sum _ _ hi, by linarith, by linarith⟩

theorem psum_mono (y z : ℕ) (hyz : y ∣ z) (hz : 0 < z) :
    (∑ d ∈ y.properDivisors, (d : ℤ)) ≤ ∑ d ∈ z.properDivisors, (d : ℤ) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro d hd
    have := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans this.1 hyz,
      lt_of_lt_of_le this.2 (Nat.le_of_dvd hz hyz)⟩
  · intro d _ _; positivity

theorem p35 (X : ℕ) (h15 : 15 ∣ X) (hX : 0 < X) :
    3 * (X : ℤ) ≤ 5 * ∑ d ∈ X.properDivisors, (d : ℤ) := by
  obtain ⟨m, rfl⟩ := h15
  have hm : 0 < m := by omega
  have hsub : ({5 * m, 3 * m, m} : Finset ℕ) ⊆ (15 * m).properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨⟨3, by ring⟩, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨5, by ring⟩, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨⟨15, by ring⟩, by omega⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (d : ℤ)) hsub
    (fun d _ _ => by positivity)
  have h2 : (∑ d ∈ ({5 * m, 3 * m, m} : Finset ℕ), (d : ℤ)) = 9 * (m : ℤ) := by
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton]
    push_cast; ring
  push_cast
  linarith

theorem hM_lemma (X p k : ℕ) (hp : 2 ≤ p) (h15 : 15 ∣ X) (hX : 0 < X)
    (hPY : 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)) :
    ((X * p ^ k : ℕ) : ℤ) - (∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)) + 2 * 30 - 1 ≤
      (p : ℤ) ^ (k + 1) * ∑ d ∈ X.properDivisors, (d : ℤ) := by
  have h1 := p35 X h15 hX
  set PX := ∑ d ∈ X.properDivisors, (d : ℤ)
  have ha : (1 : ℤ) ≤ (p : ℤ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ p))
  have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp
  have hPX : 0 ≤ PX := by linarith [show (0 : ℤ) ≤ X from by positivity]
  have e1 : (p : ℤ) ^ (k + 1) * PX = (p : ℤ) * ((p : ℤ) ^ k * PX) := by ring
  have h2 : 3 * ((p : ℤ) ^ k * X) ≤ 5 * ((p : ℤ) ^ k * PX) := by nlinarith
  have h3 : 2 * ((p : ℤ) ^ k * PX) ≤ (p : ℤ) * ((p : ℤ) ^ k * PX) := by
    have : 0 ≤ (p : ℤ) ^ k * PX := by positivity
    nlinarith
  push_cast
  nlinarith

theorem lowend (n : ℕ) (h15 : 15 ∣ n) (hP : 60 ≤ ∑ d ∈ n.properDivisors, (d : ℤ))
    (hcov : ∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ n.properDivisors, (d : ℤ)) - 30 →
      ∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) :
    (∀ j : ℤ, 0 ≤ j → j < 30 →
      ∃ i : ℤ, (∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j - 6 < i ∧ i ≤ j) ∧
    (∀ j : ℤ, 0 < j → j ≤ 30 →
      ∃ i : ℤ, (∃ s ⊆ n.properDivisors, (∑ d ∈ s, (d : ℤ)) = i) ∧ j ≤ i ∧ i < j + 6) := by
  have hn0 : n ≠ 0 := by rintro rfl; simp at hP
  have hn15 : n ≠ 15 := by
    rintro rfl
    have : (∑ d ∈ Nat.properDivisors 15, (d : ℤ)) = 9 := by decide
    linarith
  have hn : 15 < n := by
    obtain ⟨m, rfl⟩ := h15
    rcases m with _ | _ | m
    · simp at hn0
    · simp at hn15
    · omega
  have hsub : ({1, 3, 5, 15} : Finset ℕ) ⊆ n.properDivisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨dvd_trans ⟨5, rfl⟩ h15, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨dvd_trans ⟨3, rfl⟩ h15, by omega⟩
    · exact Nat.mem_properDivisors.mpr ⟨h15, by omega⟩
  have key : ∀ s : Finset ℕ, s ⊆ ({1, 3, 5, 15} : Finset ℕ) → ∀ v : ℤ,
      (∑ d ∈ s, (d : ℤ)) = v → ∃ t ⊆ n.properDivisors, (∑ d ∈ t, (d : ℤ)) = v :=
    fun s hs v hv => ⟨s, hs.trans hsub, hv⟩
  have h30 : ∃ t ⊆ n.properDivisors, (∑ d ∈ t, (d : ℤ)) = 30 := hcov 30 (le_refl _) (by linarith)
  constructor
  · intro j hj0 hj
    interval_cases j
    · exact ⟨0, key ∅ (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨1, key {1} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨1, key {1} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨3, key {3} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨4, key {1, 3} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨5, key {5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨6, key {1, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨6, key {1, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨8, key {3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨16, key {1, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨16, key {1, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨18, key {3, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨19, key {1, 3, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨20, key {5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨21, key {1, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨21, key {1, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨23, key {3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
  · intro j hj0 hj
    interval_cases j
    · exact ⟨1, key {1} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨3, key {3} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨3, key {3} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨4, key {1, 3} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨5, key {5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨6, key {1, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨8, key {3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨8, key {3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨9, key {1, 3, 5} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨15, key {15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨16, key {1, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨18, key {3, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨18, key {3, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨19, key {1, 3, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨20, key {5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨21, key {1, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨23, key {3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨23, key {3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨24, key {1, 3, 5, 15} (by decide) _ (by simp), by norm_num, by norm_num⟩
    · exact ⟨30, h30, by norm_num, by norm_num⟩
    · exact ⟨30, h30, by norm_num, by norm_num⟩
    · exact ⟨30, h30, by norm_num, by norm_num⟩
    · exact ⟨30, h30, by norm_num, by norm_num⟩
    · exact ⟨30, h30, by norm_num, by norm_num⟩
    · exact ⟨30, h30, by norm_num, by norm_num⟩



theorem sigma15 : sigma 1 15 = 24 := by decide

theorem e_mod12 (b q : ℕ) (h3 : b.factorization 3 ≤ 1) (h5 : 5 ∣ b) (h5' : b.factorization 5 ≤ 1)
    (hb : 1 < b) (hq : q.Prime) (hcop : b.Coprime q) (hlt : ∀ p ∈ b.primeFactors, p < q)
    (hodd : Odd (b*q)) (h3n : 3 ∣ b*q) :
    ((sigma 1 (b*q) : ℤ) - 2*((b*q : ℕ) : ℤ)) % 12 = 6 := by
  have hb0 : b ≠ 0 := by omega
  have h5q : 5 < q := hlt 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, h5, hb0⟩)
  have h3b : 3 ∣ b := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3n with h | h
    · exact h
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
      omega
  have h15 : 15 ∣ b := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3b h5
  obtain ⟨m, rfl⟩ := h15
  have hm0 : m ≠ 0 := by rintro rfl; simp at hb
  have n9 : ¬ 3 ∣ m := by
    rintro ⟨k, rfl⟩
    have : 3^2 ∣ 15 * (3*k) := ⟨5*k, by ring⟩
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  have n25 : ¬ 5 ∣ m := by
    rintro ⟨k, rfl⟩
    have : 5^2 ∣ 15 * (5*k) := ⟨3*k, by ring⟩
    have := (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  have q3 : ¬ 3 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h; omega
  have q5 : ¬ 5 ∣ q := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp h; omega
  have k3 : ¬ 3 ∣ m*q := fun h => by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h with h | h <;> contradiction
  have k5 : ¬ 5 ∣ m*q := fun h => by
    rcases (Nat.Prime.dvd_mul Nat.prime_five).mp h with h | h <;> contradiction
  have hc : Nat.Coprime 15 (m*q) := by
    have e : (15:ℕ) = 3*5 := by norm_num
    rw [e]
    exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr k3)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr k5)
  have hk : 15 * m * q = 15 * (m*q) := by ring
  rw [hk, isMultiplicative_sigma.map_mul_of_coprime hc, sigma15]
  rw [hk] at hodd
  obtain ⟨j, hj⟩ := (Nat.odd_mul.mp hodd).2
  rw [hj]
  push_cast
  omega


theorem sigma_even (b : ℕ) (h3 : b.factorization 3 ≤ 1) (h15 : 15 ∣ b)
    (h5' : b.factorization 5 ≤ 1) (hb : 0 < b) : 2 ∣ sigma 1 b := by
  obtain ⟨m, rfl⟩ := h15
  have hm0 : m ≠ 0 := by rintro rfl; simp at hb
  have n9 : ¬ 3 ∣ m := by
    rintro ⟨k, rfl⟩
    have : 3^2 ∣ 15 * (3*k) := ⟨5*k, by ring⟩
    have := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  have n25 : ¬ 5 ∣ m := by
    rintro ⟨k, rfl⟩
    have : 5^2 ∣ 15 * (5*k) := ⟨3*k, by ring⟩
    have := (Nat.prime_five.pow_dvd_iff_le_factorization (by omega)).mp this
    omega
  have hc : Nat.Coprime 15 m := by
    have e : (15:ℕ) = 3*5 := by norm_num
    rw [e]
    exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr n9)
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr n25)
  rw [isMultiplicative_sigma.map_mul_of_coprime hc, sigma15]
  exact ⟨12 * sigma 1 m, by ring⟩

theorem two_le_gap (b q : ℕ) (h3 : b.factorization 3 ≤ 1) (h15 : 15 ∣ b)
    (h5' : b.factorization 5 ≤ 1) (hb : 0 < b) (hq3 : 3 ≤ q)
    (hdef : ∀ d ∈ (b*q).properDivisors, d.Deficient) :
    2 ≤ (b : ℤ) - ∑ d ∈ b.properDivisors, (d : ℤ) := by
  have hbmem : b ∈ (b*q).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_right b q, by nlinarith⟩
  have hd := hdef b hbmem
  unfold Nat.Deficient at hd
  have hd' : (∑ d ∈ b.properDivisors, (d : ℤ)) < b := by
    rw [← Nat.cast_sum]; exact_mod_cast hd
  obtain ⟨j, hj⟩ := sigma_even b h3 h15 h5' hb
  rw [sum_prop b, hj] at hd' ⊢
  push_cast at hd' ⊢
  omega

theorem chain (b y : ℕ) (hb : 0 < b) (h15 : 15 ∣ y)
    (hypre : ∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s)
    (hy60 : 60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ))
    (hycov : ∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t)
    (hstep : ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)) :
    ∀ z : ℕ, z ∣ b → y ∣ z → (∀ r ∈ z.primeFactors, ∀ s ∈ (b / z).primeFactors, r < s) →
      60 ≤ (∑ d ∈ z.properDivisors, (d : ℤ)) ∧
      ∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ z.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ z.properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
  intro z
  induction z using Nat.strong_induction_on with
  | _ z ih =>
  intro hzb hyz hzpre
  have hz0 : 0 < z := Nat.pos_of_dvd_of_pos hzb hb
  by_cases hzy : z = y
  · subst hzy; exact ⟨hy60, hycov⟩
  obtain ⟨c, hc⟩ := hzb
  obtain ⟨w, hw⟩ := hyz
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hw; omega)
  have hc0 : c ≠ 0 := by rintro rfl; rw [mul_zero] at hc; omega
  have hbzc : b / z = c := by rw [hc, Nat.mul_div_cancel_left _ hz0]
  have hw1 : w ≠ 1 := by rintro rfl; rw [mul_one] at hw; exact hzy hw
  obtain ⟨s0, hs0p, hs0w⟩ := Nat.exists_prime_and_dvd hw1
  have hs0z : s0 ∈ z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hs0p, hw ▸ Dvd.dvd.mul_left hs0w y, hz0.ne'⟩
  obtain ⟨p, hpz, hle⟩ : ∃ p ∈ z.primeFactors, ∀ r ∈ z.primeFactors, r ≤ p :=
    ⟨_, Finset.max'_mem _ ⟨s0, hs0z⟩, fun r hr => Finset.le_max' _ r hr⟩
  have hpp : p.Prime := (Nat.mem_primeFactors.mp hpz).1
  have hpdz : p ∣ z := (Nat.mem_primeFactors.mp hpz).2.1
  have hbyw : b = y * (w * c) := by rw [hc, hw, mul_assoc]
  have hby : b / y = w * c := by rw [hbyw, Nat.mul_div_cancel_left _ hy0]
  have hpy : ¬ p ∣ y := by
    intro h
    have h1 : p ∈ y.primeFactors := Nat.mem_primeFactors.mpr ⟨hpp, h, hy0.ne'⟩
    have hwc : w * c ≠ 0 := by intro h0; rw [h0, mul_zero] at hbyw; omega
    have h2 : s0 ∈ (b / y).primeFactors := by
      rw [hby]
      exact Nat.mem_primeFactors.mpr ⟨hs0p, Dvd.dvd.mul_right hs0w c, hwc⟩
    exact absurd (hypre p h1 s0 h2) (not_lt.mpr (hle s0 hs0z))
  obtain ⟨e, X, hXz, hpX, hX0, he⟩ : ∃ e X : ℕ, p ^ e * X = z ∧ ¬ p ∣ X ∧ 0 < X ∧ 0 < e := by
    refine ⟨z.factorization p, z / p ^ z.factorization p, Nat.ordProj_mul_ordCompl_eq_self z p,
      Nat.not_dvd_ordCompl hpp hz0.ne', Nat.ordCompl_pos p hz0.ne', ?_⟩
    rcases Nat.eq_zero_or_pos (z.factorization p) with h | h
    · exfalso
      apply Nat.not_dvd_ordCompl hpp hz0.ne'
      rw [h, pow_zero, Nat.div_one]
      exact hpdz
    · exact h
  have hXdz : X ∣ z := Dvd.intro_left _ hXz
  have hXb : X * p ^ e ∣ b := ⟨c, by rw [hc, ← hXz, mul_comm (p ^ e) X]⟩
  have hXlt : X < z := by
    have h2 : 2 ≤ p ^ e := le_trans hpp.two_le (Nat.le_self_pow he.ne' p)
    nlinarith [hXz]
  have hyX : y ∣ X := by
    have hcop : Nat.Coprime y (p ^ e) :=
      Nat.Coprime.pow_right e ((Nat.Prime.coprime_iff_not_dvd hpp).mpr hpy).symm
    have : y ∣ X * p ^ e := by rw [mul_comm, hXz]; exact ⟨w, hw⟩
    exact hcop.dvd_of_dvd_mul_right this
  have hbX : b / X = p ^ e * c := by
    rw [hc, ← hXz, show p ^ e * X * c = X * (p ^ e * c) by ring, Nat.mul_div_cancel_left _ hX0]
  have hXzpf : ∀ r ∈ X.primeFactors, r ∈ z.primeFactors := fun r hr =>
    Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hr).1,
      dvd_trans (Nat.mem_primeFactors.mp hr).2.1 hXdz, hz0.ne'⟩
  have hXpr : ∀ r ∈ X.primeFactors, r < p := by
    intro r hr
    have hrp : r ≠ p := by rintro rfl; exact hpX (Nat.mem_primeFactors.mp hr).2.1
    exact lt_of_le_of_ne (hle r (hXzpf r hr)) hrp
  have hbXpr : ∀ s ∈ (b / X).primeFactors, s = p ∨ s ∈ (b / z).primeFactors := by
    intro s hs
    have hs' := Nat.mem_primeFactors.mp hs
    rw [hbX] at hs'
    rcases (Nat.Prime.dvd_mul hs'.1).mp hs'.2.1 with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hs'.1 hpp).mp (hs'.1.dvd_of_dvd_pow h)
    · right; rw [hbzc]; exact Nat.mem_primeFactors.mpr ⟨hs'.1, h, hc0⟩
  have hbXge : ∀ s ∈ (b / X).primeFactors, p ≤ s := by
    intro s hs
    rcases hbXpr s hs with h | h
    · exact h ▸ le_refl p
    · exact le_of_lt (hzpre p hpz s h)
  have hXpre : ∀ r ∈ X.primeFactors, ∀ s ∈ (b / X).primeFactors, r < s := by
    intro r hr s hs
    rcases hbXpr s hs with h | h
    · exact h ▸ hXpr r hr
    · exact hzpre r (hXzpf r hr) s h
  have hXdb : X ∣ b := dvd_trans (Dvd.intro _ rfl) hXb
  obtain ⟨hX60, hXcov⟩ := ih X hXlt hXdb hyX hXpre
  have h15X : 15 ∣ X := dvd_trans h15 hyX
  have hlow := lowend X h15X hX60 hXcov
  have gapX := gap_of_cov X 30 6 (by norm_num) hXcov hlow.1 hlow.2
  have inner : ∀ k, k ≤ e → 60 ≤ (∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)) ∧
      ∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ (X * p ^ k).properDivisors, (∑ d ∈ s, (d : ℤ)) = t := by
    intro k
    induction k with
    | zero => intro _; simp only [pow_zero, mul_one]; exact ⟨hX60, hXcov⟩
    | succ k ihk =>
      intro hk
      obtain ⟨h60, hcov⟩ := ihk (by omega)
      have hdvd : X * p ^ (k + 1) ∣ b :=
        dvd_trans (mul_dvd_mul_left X (pow_dvd_pow p hk)) hXb
      have hst := hstep X p k hpp hyX hdvd hXpr hbXge
      have hS : (p : ℤ) ^ (k + 1) * 6 ≤
          (∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)) - 2 * 30 + 1 := by linarith
      have hM := hM_lemma X p k hpp.two_le h15X hX0 (by linarith)
      have hcov' := lift X p k 30 6 hpp hpX hX0 (by norm_num) hcov gapX hS hM
      refine ⟨?_, hcov'⟩
      have := psum_mono (X * p ^ k) (X * p ^ (k + 1))
        (mul_dvd_mul_left X (pow_dvd_pow p (Nat.le_succ k)))
        (Nat.mul_pos hX0 (pow_pos hpp.pos _))
      linarith
  have hfin := inner e le_rfl
  rw [mul_comm X (p ^ e), hXz] at hfin
  exact hfin


theorem main : H1 → H2 → OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 b q hthree hfive hfive' hb hq hq3 hcop hlt n hn hodd hab hdef h3n hex E P R G hnot hG hE0 hcert
  have hmod : E % 12 = 6 := e_mod12 b q hthree hfive hfive' hb hq hcop hlt hodd h3n
  by_cases hsmall : E < 30
  · exfalso
    apply hnot
    have hb0 : b ≠ 0 := by omega
    have h5q : 5 < q := hlt 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hfive, hb0⟩)
    have h3b : 3 ∣ b := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3n with h | h
      · exact h
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
        omega
    have h15 : 15 ∣ b := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3b hfive
    have hE : E = 6 ∨ E = 18 := by omega
    rcases hE with hE | hE
    · refine ⟨{1, 5}, ?_, ?_⟩
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨one_dvd b, hb0⟩
        · exact Nat.mem_divisors.mpr ⟨hfive, hb0⟩
      · rw [hE]; decide
    · refine ⟨{3, 15}, ?_, ?_⟩
      · intro d hd
        simp only [Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd with rfl | rfl
        · exact Nat.mem_divisors.mpr ⟨h3b, hb0⟩
        · exact Nat.mem_divisors.mpr ⟨h15, hb0⟩
      · rw [hE]; decide
  have h30 : 30 ≤ E := by omega
  by_cases hgood : 1508 ≤ P ∧ ∃ y : ℕ, y ∣ b ∧ 15 ∣ y ∧
      (∀ r ∈ y.primeFactors, ∀ s ∈ (b / y).primeFactors, r < s) ∧
      60 ≤ ∑ d ∈ y.properDivisors, (d : ℤ) ∧
      (∀ t : ℤ, 30 ≤ t → t ≤ (∑ d ∈ y.properDivisors, (d : ℤ)) - 30 →
        ∃ s ⊆ y.properDivisors, (∑ d ∈ s, (d : ℤ)) = t) ∧
      ∀ X p k : ℕ, p.Prime → y ∣ X → X * p ^ (k + 1) ∣ b →
        (∀ r ∈ X.primeFactors, r < p) → (∀ s ∈ (b / X).primeFactors, p ≤ s) →
        6 * (p : ℤ) ^ (k + 1) + 59 ≤ ∑ d ∈ (X * p ^ k).properDivisors, (d : ℤ)
  · exfalso
    obtain ⟨hP, y, hyb, h15y, hypre, hy60, hycov, hstep⟩ := hgood
    have hb0 : 0 < b := by omega
    have hcb := chain b y hb0 h15y hypre hy60 hycov hstep b dvd_rfl hyb (by
      intro r _ s hs
      rw [Nat.div_self hb0] at hs
      simp at hs)
    obtain ⟨hb60, hbcov⟩ := hcb
    have hb0' : b ≠ 0 := by omega
    have h5q : 5 < q := hlt 5 (Nat.mem_primeFactors.mpr ⟨Nat.prime_five, hfive, hb0'⟩)
    have h3b : 3 ∣ b := by
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp h3n with h | h
      · exact h
      · exfalso
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h
        omega
    have h15b : 15 ∣ b := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) h3b hfive
    have hlow := lowend b h15b hb60 hbcov
    have hgap := gap_of_cov b 30 6 (by norm_num) hbcov hlow.1 hlow.2
    have h2b := two_le_gap b q hthree h15b hfive' hb0 hq3 hdef
    have hfin := (hcert 30 6 (by norm_num) (by norm_num) (le_trans (by norm_num) hP) h2b
      hbcov hgap).1
    omega
  · by_cases h711 : 7 ∣ b ∧ 11 ∣ b
    · exact h1 b q hthree hfive hfive' h711.1 h711.2 hb hq hq3 hcop hlt hn hodd hab hdef h3n hex
        hnot hG hE0 h30 hmod hgood hcert
    · exact h2 b q hthree hfive hfive' h711 hb hq hq3 hcop hlt hn hodd hab hdef h3n hex
        hnot hG hE0 h30 hmod hgood hcert

end OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2
