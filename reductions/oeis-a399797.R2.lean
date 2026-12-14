import OMAStatements.S_oeis_a399797
import Mathlib

/-!
# Prime runs in the factor-pair iteration

With multiplier two, the value after r consecutive prime steps from p is
2^r (p + 1) - 1. After at least two such steps from a prime p greater than
three, this value is congruent to minus one modulo 24. Every unit modulo
24 is its own inverse, so every factor-pair sum is divisible by 24.

For four through eight prime steps, none of 2, 3, 5, and 7 divides the
first composite N. Its least prime factor is at least 11. If s is the
minimum factor-pair sum of N, then 11s ≤ N + 121, and the next iterate is
at most 24 + s/24. These bounds give descent after the finite initial
cases. A sufficiently small factor-pair sum still gives descent for chains
of arbitrary length.

For multiplier one, every orbit from an integer at least two reaches 4 or
5. An unbounded orbit of a map on the natural numbers tends to infinity because
a repeated value would bound the entire orbit by a finite initial segment.

The problem was proposed in https://oeis.org/A399797.
Upstream pull requests 115924 and 161165 contain earlier reductions.
-/

open OMA.S_oeis_a399797

namespace OMA.R_oeis_a399797_R2

/-- Descent for long prime runs whose first composite has no factor pair
small enough to certify descent on the next two steps. -/
def H1 : Prop :=
  ∀ p r : ℕ, 840 ≤ p → 9 ≤ r → r < p →
    (∀ j < r, (2 ^ j * (p + 1) - 1).Prime) →
    ¬ (2 ^ r * (p + 1) - 1).Prime →
    (∀ d : ℕ, 0 < d → d ∣ 2 ^ r * (p + 1) - 1 →
      24 * p ≤ 576 + d + (2 ^ r * (p + 1) - 1) / d) →
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p

/-- An orbit starting at a prime for a multiplier at least three reaches arbitrarily
large values. -/
def H2 : Prop :=
  ∃ k p : ℕ, 3 ≤ k ∧ p.Prime ∧ ∀ B : ℕ, ∃ t : ℕ, B < (step k)^[t] p

theorem fold_le_start (n : ℕ) (ds : List ℕ) (s : ℕ) :
    ds.foldl (fun v d => if n % d = 0 then min v (d + n / d) else v) s ≤ s := by
  induction ds generalizing s with
  | nil => exact le_rfl
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact (ih _).trans (by split <;> simp)

theorem fold_le_pair (n a : ℕ) (ha : a ∣ n) (ds : List ℕ) (mem : a ∈ ds) (s : ℕ) :
    ds.foldl (fun v d => if n % d = 0 then min v (d + n / d) else v) s ≤ a + n / a := by
  induction ds generalizing s with
  | nil => simp at mem
  | cons d ds ih =>
    simp only [List.foldl_cons, List.mem_cons] at *
    rcases mem with rfl | h
    · rw [if_pos (Nat.mod_eq_zero_of_dvd ha)]
      exact (fold_le_start _ _ _).trans (min_le_right _ _)
    · exact ih h _

theorem min_sum_le_pair {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (hdn : d ∣ n) :
    minFactorSum n ≤ d + n / d := by
  apply fold_le_pair _ _ hdn
  have hle := Nat.le_of_dvd hn hdn
  exact List.mem_range'.mpr ⟨d - 1, by omega, by omega⟩

theorem fold_preserves (n : ℕ) (P : ℕ → Prop) (ds : List ℕ) (s : ℕ) (hs : P s)
    (hp : ∀ d ∈ ds, n % d = 0 → P (d + n / d)) :
    P (ds.foldl (fun v d => if n % d = 0 then min v (d + n / d) else v) s) := by
  induction ds generalizing s with
  | nil => exact hs
  | cons d ds ih =>
    simp only [List.foldl_cons]
    apply ih
    · split
      next h =>
        rcases le_total s (d + n / d) with hle | hle
        · rwa [min_eq_left hle]
        · rw [min_eq_right hle]
          exact hp d (by simp) h
      next => exact hs
    · intro e he h
      exact hp e (List.mem_cons_of_mem d he) h

theorem min_sum_two_le {n : ℕ} (hn : 0 < n) : 2 ≤ minFactorSum n := by
  apply fold_preserves n (fun v => 2 ≤ v) _ _ (by omega)
  intro d hd h
  obtain ⟨i, hi, eq⟩ := List.mem_range'.mp hd
  have hpos : 0 < d := by omega
  have dle : d ≤ n := by omega
  have : 0 < n / d := Nat.div_pos dle hpos
  omega

theorem factor_sum_mod24 {n : ℕ} (hn : n % 24 = 23) : 24 ∣ minFactorSum n := by
  have units : ∀ a b : Fin 24, (a.val * b.val) % 24 = 23 → (a.val + b.val) % 24 = 0 := by
    decide
  apply fold_preserves n (fun v => 24 ∣ v) _ _ (by omega)
  intro d _ hd
  have hnprod : d * (n / d) = n := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
  have hprod : (d % 24 * ((n / d) % 24)) % 24 = 23 := by
    rw [← Nat.mul_mod, hnprod, hn]
  have hs := units ⟨d % 24, Nat.mod_lt _ (by decide)⟩
    ⟨(n / d) % 24, Nat.mod_lt _ (by decide)⟩ hprod
  change (d % 24 + (n / d) % 24) % 24 = 0 at hs
  exact Nat.dvd_of_mod_eq_zero ((Nat.add_mod _ _ _).trans hs)

theorem scaled_min_sum {n D : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime) (hD : D ≤ n.minFac) :
    D * minFactorSum n ≤ n + D * D := by
  let d := n.minFac
  let e := n / d
  have hd : 0 < d := Nat.minFac_pos _
  have he : d ≤ e := Nat.minFac_le_div (by omega) hc
  have prod : d * e = n := Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have est : minFactorSum n ≤ d + e :=
    min_sum_le_pair (by omega) hd (Nat.minFac_dvd _)
  have hd' : D ≤ d := hD
  have he' : D ≤ e := hd'.trans he
  have aux : 0 ≤ ((d : ℤ) - D) * ((e : ℤ) - D) := mul_nonneg (by omega) (by omega)
  have prodZ : (d : ℤ) * e = n := by exact_mod_cast prod
  have alg : D * (d + e) ≤ n + D * D := by
    zify
    nlinarith
  exact (Nat.mul_le_mul_left D est).trans alg

theorem composite_descent {n : ℕ} (hn : 5 ≤ n) (hc : ¬ n.Prime) : minFactorSum n < n := by
  have m := (Nat.minFac_prime (show n ≠ 1 by omega)).two_le
  have := scaled_min_sum (by omega : 2 ≤ n) hc m
  omega

theorem affine_pos (p j : ℕ) : 0 < 2 ^ j * (p + 1) := by positivity

theorem affine_ge (p j : ℕ) : p ≤ 2 ^ j * (p + 1) - 1 := by
  have h : 1 ≤ (2 : ℕ) ^ j := Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) j)
  have := Nat.mul_le_mul_right (p + 1) h
  omega

theorem affine_add (p j d : ℕ) :
    2 ^ (j + d) * (p + 1) - 1 =
      2 ^ d * (2 ^ j * (p + 1) - 1) + (2 ^ d - 1) := by
  have h := affine_pos p j
  have hd : 0 < (2 : ℕ) ^ d := by positivity
  have e : (2 ^ j * (p + 1) - 1) + 1 = 2 ^ j * (p + 1) := by omega
  rw [pow_add, show 2 ^ j * 2 ^ d * (p + 1) = 2 ^ d * (2 ^ j * (p + 1)) by ring]
  calc
    _ = 2 ^ d * ((2 ^ j * (p+1) - 1) + 1) - 1 := by rw [e]
    _ = _ := by rw [Nat.mul_succ]; omega

theorem follow_primes (p r : ℕ) (hp : ∀ j < r, (2 ^ j * (p + 1) - 1).Prime) :
    (step 2)^[r] p = 2 ^ r * (p + 1) - 1 := by
  induction r with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (fun i hi => hp i (by omega)),
      step, if_pos (hp j (by omega)), affine_add p j 1]
    simp

theorem no_small_divisor {p r : ℕ} (hp : 41 ≤ p) (hr : 4 ≤ r)
    (chain : ∀ j < r, (2 ^ j * (p + 1) - 1).Prime) :
    11 ≤ (2 ^ r * (p + 1) - 1).minFac := by
  let n := 2 ^ r * (p + 1) - 1
  have hn : p ≤ n := affine_ge _ _
  have prev {q j : ℕ} (hq : 2 ≤ q) (hq' : q ≤ 7) (hj : j < r) :
      ¬ q ∣ 2 ^ j * (p + 1) - 1 := by
    intro h
    have hle := affine_ge p j
    rcases (chain j hj).eq_one_or_self_of_dvd q h with h | h <;> omega
  have e1 := affine_add p (r - 1) 1
  have e2 := affine_add p (r - 2) 2
  have e3 := affine_add p (r - 3) 3
  have e4 := affine_add p (r - 4) 4
  rw [show r - 1 + 1 = r by omega] at e1
  rw [show r - 2 + 2 = r by omega] at e2
  rw [show r - 3 + 3 = r by omega] at e3
  rw [show r - 4 + 4 = r by omega] at e4
  norm_num only [Nat.reducePow, Nat.reduceSub] at e1 e2 e3 e4
  have d := Nat.minFac_dvd n
  have prime := Nat.minFac_prime (show n ≠ 1 by omega)
  by_contra! small
  have options : ∀ i : Fin 11, i.val.Prime → i.val = 2 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 7 := by decide
  have cases' : n.minFac = 2 ∨ n.minFac = 3 ∨ n.minFac = 5 ∨ n.minFac = 7 :=
    options ⟨n.minFac, small⟩ prime
  rcases cases' with d2 | d3 | d5 | d7
  · rw [d2] at d
    change 2 ∣ 2 ^ r * (p + 1) - 1 at d
    omega
  · rw [d3] at d
    change 3 ∣ 2 ^ r * (p + 1) - 1 at d
    exact prev (q := 3) (j := r - 2) (by decide) (by decide) (by omega) (by omega)
  · rw [d5] at d
    change 5 ∣ 2 ^ r * (p + 1) - 1 at d
    exact prev (q := 5) (j := r - 4) (by decide) (by decide) (by omega) (by omega)
  · rw [d7] at d
    change 7 ∣ 2 ^ r * (p + 1) - 1 at d
    exact prev (q := 7) (j := r - 3) (by decide) (by decide) (by omega) (by omega)

theorem first_composite_mod24 {p r : ℕ} (hp : 41 ≤ p) (hr : 2 ≤ r)
    (chain : ∀ j < r, (2 ^ j * (p + 1) - 1).Prime) :
    (2 ^ r * (p + 1) - 1) % 24 = 23 := by
  have pp := chain 0 (by omega)
  have pq := chain 1 (by omega)
  simp at pp
  have qeq : 2 ^ 1 * (p + 1) - 1 = 2*p+1 := by omega
  rw [qeq] at pq
  have nd {x d : ℕ} (hx : x.Prime) (hd : 2 ≤ d) (hl : d < x) : ¬d ∣ x := by
    intro h
    rcases hx.eq_one_or_self_of_dvd _ h with h | h <;> omega
  have np2 := nd (d := 2) pp (by decide) (by omega)
  have np3 := nd (d := 3) pp (by decide) (by omega)
  have nq3 := nd (d := 3) pq (by decide) (by omega)
  have modcases : p%6 = 0 ∨ p%6 = 1 ∨ p%6 = 2 ∨ p%6 = 3 ∨ p%6 = 4 ∨ p%6 = 5 := by omega
  obtain ⟨u,hu⟩ : 6 ∣ p+1 := by rcases modcases with h | h | h | h | h | h <;> omega
  obtain ⟨t, rfl⟩ : ∃ t, r = 2 + t := ⟨r-2, by omega⟩
  have mult : 24 ∣ 2 ^ (2 + t) * (p + 1) :=
    ⟨2 ^ t * u, by rw [pow_add,hu]; ring⟩
  have pos := affine_pos p (2+t)
  omega


/-- Small proper divisors rule out seven consecutive prime steps below 840.
Every residue class modulo 30 except 29 has a witness among 2, 3, and 5.
The second table covers the remaining quotients. Each entry is an index
and a proper divisor of the term at that index. -/
theorem seven_small (p : Fin 840) (hp : 41 ≤ p.val) :
    ¬ ∀ j : Fin 7, (2 ^ j.val * (p.val + 1) - 1).Prime := by
  let residues : List (ℕ × ℕ) :=
    [(0, 2), (1, 3), (0, 2), (0, 3), (0, 2), (0, 5), (0, 2), (1, 3), 
      (0, 2), (0, 3), (0, 2), (3, 5), (0, 2), (1, 3), (0, 2), (0, 3), 
      (0, 2), (1, 5), (0, 2), (1, 3), (0, 2), (0, 3), (0, 2), (2, 5), 
      (0, 2), (0, 5), (0, 2), (0, 3), (0, 2), (0, 1)]
  let quotients : List (ℕ × ℕ) :=
    [(2, 7), (1, 7), (6, 13), (0, 7), (1, 13), (5, 13), (0, 11), (2, 7), 
      (1, 7), (0, 13), (0, 7), (4, 13), (1, 19), (2, 23), (1, 29), (1, 7), 
      (4, 41), (0, 7), (1, 17), (1, 11), (0, 17), (2, 7), (0, 13), (3, 13), 
      (0, 7), (0, 19), (2, 41), (1, 23)]
  let cert (a b : ℕ) := if b = 29 then quotients[a]! else residues[b]!
  have check : ∀ a : Fin 28, ∀ b : Fin 30, let x := 30*a.val + b.val
        let w := cert a.val b.val
        41 ≤ x → w.1 < 7 ∧ 1 < w.2 ∧ w.2 < 2^w.1*(x+1)-1 ∧
          (2^w.1*(x+1)-1) % w.2 = 0 := by decide +kernel
  let a : Fin 28 := ⟨p.val/30, by have := p.isLt; omega⟩
  let b : Fin 30 := ⟨p.val%30, Nat.mod_lt _ (by decide)⟩
  have eq : 30*a.val + b.val = p.val := by dsimp [a,b]; omega
  have h := check a b
  dsimp only at h
  rw [eq] at h
  obtain ⟨hj,hd,hlt,hr⟩ := h hp
  intro allPrime
  have pp := allPrime ⟨(cert a.val b.val).1,hj⟩
  change (2^(cert a.val b.val).1*(p.val+1)-1).Prime at pp
  rcases pp.eq_one_or_self_of_dvd _ (Nat.dvd_of_mod_eq_zero hr) with h | h <;> omega


theorem short_descent {p r : ℕ} (hp : 41 ≤ p) (hr1 : 1 ≤ r) (hr8 : r ≤ 8)
    (chain : ∀ j < r, (2 ^ j * (p + 1) - 1).Prime)
    (hc : ¬ (2 ^ r * (p + 1) - 1).Prime) :
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p := by
  let n := 2 ^ r * (p + 1) - 1
  let s := minFactorSum n
  have hn : p ≤ n := affine_ge _ _
  have hcn : ¬ n.Prime := hc
  have hs : 2 ≤ s := min_sum_two_le (by omega)
  have first : (step 2)^[r+1] p = s := by
    rw [Function.iterate_succ_apply', follow_primes _ _ chain, step, if_neg hc]
  by_cases one : r = 1
  · have ne : n = 2*p+1 := by dsimp [n]; rw [one]; omega
    have m := Nat.minFac_prime (show n ≠ 1 by omega)
    have d := Nat.minFac_dvd n
    have h3 : 3 ≤ n.minFac := by
      have := m.two_le
      by_contra! h
      rw [show n.minFac = 2 by omega, ne] at d
      omega
    have ub : 3*s ≤ n+9 := scaled_min_sum (by omega) hcn h3
    exact ⟨r+1, first ▸ hs, first ▸ (by omega : s < p)⟩
  have h24 : 24 ∣ s := factor_sum_mod24 (first_composite_mod24 hp (by omega) chain)
  have snp : ¬ s.Prime := by
    intro sp
    have he : 2 ∣ s := dvd_trans (by decide : 2 ∣ 24) h24
    rcases sp.eq_one_or_self_of_dvd _ he with h | h <;> omega
  have bound := min_sum_le_pair (by omega : 0 < s) (by decide : 0 < 24) h24
  have low : 2 ≤ minFactorSum s := min_sum_two_le (by omega)
  have eq : (step 2)^[r+1+1] p = minFactorSum s := by
    rw [Function.iterate_succ_apply', first, step, if_neg snp]
  refine ⟨r+1+1, eq ▸ low, eq ▸ ?_⟩
  by_cases few : r < 4
  · have sz : s ≤ n+1 := fold_le_start _ _ _
    have pot : (2 : ℕ)^r ≤ 8 := by interval_cases r <;> decide
    have prod := Nat.mul_le_mul_right (p+1) pot
    dsimp [n] at sz
    omega
  · have ub : 11*s ≤ n + 121 := scaled_min_sum (by omega) hcn (no_small_divisor hp (by omega) chain)
    by_cases medium : r ≤ 6
    · have pot : (2 : ℕ)^r ≤ 64 := by interval_cases r <;> decide
      have prod := Nat.mul_le_mul_right (p+1) pot
      dsimp [n] at ub
      omega
    · have big : 840 ≤ p := by
        by_contra! h
        exact seven_small ⟨p,h⟩ hp (fun j => chain j.val (by have := j.isLt; omega))
      have pot : (2 : ℕ)^r ≤ 256 := by interval_cases r <;> decide
      have prod := Nat.mul_le_mul_right (p+1) pot
      dsimp [n] at ub
      omega


/-- Fermat's little theorem gives a composite by index p - 1. -/
theorem fermat_obstruction {p : ℕ} (hp : 41 ≤ p) (pp : p.Prime) :
    ¬ (2 ^ (p-1) * (p+1) - 1).Prime := by
  have nd : ¬ 2 ∣ p := by
    intro h
    rcases pp.eq_one_or_self_of_dvd 2 h with h | h <;> omega
  have cop : (2 : ℕ).Coprime p := Nat.prime_two.coprime_iff_not_dvd.mpr nd
  have fd : p ∣ 2^(p-1) - 1 := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq (Nat.ModEq.pow_card_sub_one_eq_one pp cop))
  have hl : 2 ≤ (2 : ℕ) ^ (p-1) := by
    calc
      2 = (2 : ℕ)^1 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have eq : 2^(p-1)*(p+1)-1 = 2^(p-1)*p + (2^(p-1)-1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have d : p ∣ 2^(p-1)*(p+1)-1 := by
    rw [eq]
    exact dvd_add (dvd_mul_left _ _) fd
  intro h
  have lt : p < 2^(p-1)*(p+1)-1 := by
    have b := Nat.mul_le_mul_right (p+1) hl
    omega
  rcases h.eq_one_or_self_of_dvd p d with h | h <;> omega

/-- One sufficiently balanced factorization of the first composite certifies
descent, without enumerating its other divisors or computing its next iterate. -/
theorem factor_descent {p r d : ℕ} (hp : 41 ≤ p) (hr : 2 ≤ r)
    (chain : ∀ j < r, (2 ^ j * (p+1) - 1).Prime)
    (hc : ¬ (2 ^ r * (p+1) - 1).Prime) (hd : 0 < d)
    (dvd : d ∣ 2 ^ r * (p+1) - 1)
    (saving : 576 + d + (2 ^ r * (p+1) - 1) / d < 24*p) :
    ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p := by
  let n := 2 ^ r * (p+1) - 1
  let s := minFactorSum n
  have hn : p ≤ n := affine_ge _ _
  have hs : 2 ≤ s := min_sum_two_le (by omega)
  have div24 : 24 ∣ s := factor_sum_mod24 (first_composite_mod24 hp hr chain)
  have composite : ¬s.Prime := by
    intro sp
    have even : 2 ∣ s := dvd_trans (by decide : 2 ∣ 24) div24
    rcases sp.eq_one_or_self_of_dvd _ even with h | h <;> omega
  have size : s ≤ d + n/d := min_sum_le_pair (by omega) hd dvd
  have ub := min_sum_le_pair (by omega : 0 < s) (by decide : 0 < 24) div24
  have e : (step 2)^[r+1] p = s := by
    rw [Function.iterate_succ_apply', follow_primes _ _ chain, step, if_neg hc]
  have e' : (step 2)^[r+1+1] p = minFactorSum s := by
    rw [Function.iterate_succ_apply',e,step,if_neg composite]
  change 576+d+n/d < 24*p at saving
  exact ⟨r+1+1, e' ▸ min_sum_two_le (by omega), e' ▸ (by omega : minFactorSum s < p)⟩

theorem reach_after {f : ℕ → ℕ} {t n : ℕ}
    (h : ∃ u : ℕ, f^[u] (f^[t] n) = 4 ∨ f^[u] (f^[t] n) = 5) :
    ∃ u : ℕ, f^[u] n = 4 ∨ f^[u] n = 5 := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u+t, by rwa [Function.iterate_add_apply]⟩


/-- Check each edge of a supplied path once, then recover the actual iterate. -/
theorem path_eval (f : ℕ → ℕ) (x : ℕ) (xs : List ℕ)
    (ok : ((x::xs).zip xs).all (fun a => f a.1 == a.2) = true) :
    f^[xs.length] x = xs.getLastD x := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    change ((f x == y) && (((y::ys).zip ys).all (fun a => f a.1 == a.2))) = true at ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    rw [List.length_cons, Function.iterate_succ_apply, ok.1, ih y ok.2]
    cases ys <;> rfl

theorem cycle_five : (step 2)^[11] 5 = 5 :=
  path_eval (step 2) 5 [11,23,47,95,24,10,7,15,8,6,5] (by decide +kernel)

theorem small_two (n : Fin 41) (hn : 2 ≤ n.val) :
    ∃ t : ℕ, (step 2)^[t] n.val = 4 ∨ (step 2)^[t] n.val = 5 := by
  let paths : List (List ℕ) :=
    [[], [], [5], [7,15,8,6,5], 
      [], [], [5], [15,8,6,5], 
      [6,5], [6,5], [7,15,8,6,5], [23,47,95,24,10,7,15,8,6,5], 
      [7,15,8,6,5], [27,12,7,15,8,6,5], [9,6,5], [8,6,5], 
      [8,6,5], [35,12,7,15,8,6,5], [9,6,5], [39,16,8,6,5], 
      [9,6,5], [10,7,15,8,6,5], [13,27,12,7,15,8,6,5], [47,95,24,10,7,15,8,6,5], 
      [10,7,15,8,6,5], [10,7,15,8,6,5], [15,8,6,5], [12,7,15,8,6,5], 
      [11,23,47,95,24,10,7,15,8,6,5], [59,119,24,10,7,15,8,6,5], [11,23,47,95,24,10,7,15,8,6,5], [63,16,8,6,5], 
      [12,7,15,8,6,5], [14,9,6,5], [19,39,16,8,6,5], [12,7,15,8,6,5], 
      [12,7,15,8,6,5], [75,20,9,6,5], [21,10,7,15,8,6,5], [16,8,6,5], 
      [13,27,12,7,15,8,6,5]]
  have test : ∀ v : Fin 41, 2 ≤ v.val → let xs := paths[v.val]!
      ((v.val::xs).zip xs).all (fun a => step 2 a.1 == a.2) = true ∧
      (xs.getLastD v.val = 4 ∨ xs.getLastD v.val = 5) := by decide +kernel
  obtain ⟨edges,last⟩ := test n hn
  exact ⟨(paths[n.val]!).length, (path_eval _ _ _ edges) ▸ last⟩


theorem all_reach_two (h : H1) (p : ℕ) (hp : 2 ≤ p) :
    ∃ t : ℕ, (step 2)^[t] p = 4 ∨ (step 2)^[t] p = 5 := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases small : p < 41
    · exact small_two ⟨p,small⟩ hp
    by_cases composite : ¬p.Prime
    · apply reach_after (t := 1)
      have eq : (step 2)^[1] p = minFactorSum p := by simp [step, composite]
      rw [eq]
      exact ih _ (composite_descent (by omega) composite) (min_sum_two_le (by omega))
    suffices descent : ∃ t : ℕ, 2 ≤ (step 2)^[t] p ∧ (step 2)^[t] p < p by
      obtain ⟨t,hl,hu⟩ := descent
      exact reach_after (ih _ hu hl)
    have obs := fermat_obstruction (by omega : 41 ≤ p) (not_not.mp composite)
    have found : ∃ r : ℕ, ¬(2 ^ r * (p+1) - 1).Prime := ⟨p-1,obs⟩
    let r := Nat.find found
    have hc : ¬(2 ^ r * (p+1) - 1).Prime := Nat.find_spec found
    have chain : ∀ i < r, (2 ^ i * (p+1) - 1).Prime :=
      fun i hi => not_not.mp (Nat.find_min found hi)
    have rpos : 1 ≤ r := by
      by_contra! hz
      rw [show r=0 by omega] at hc
      simp at hc
      exact composite hc
    by_cases short : r ≤ 8
    · exact short_descent (by omega) rpos short chain hc
    have big : 840 ≤ p := by
      by_contra! hs
      exact seven_small ⟨p,hs⟩ (show 41 ≤ p by omega) (fun j => chain j.val (by have := j.isLt; omega))
    have rle : r ≤ p-1 := Nat.find_min' found obs
    apply Classical.byContradiction
    intro fail
    apply fail
    apply h p r big (by omega) (by omega) chain hc
    intro d hd dvd
    by_contra! saving
    exact fail (factor_descent (by omega) (by omega) chain hc hd dvd saving)

theorem repeat_bounds {f : ℕ → ℕ} {p i j : ℕ} (hlt : i < j) (h : f^[i] p = f^[j] p)
    (t : ℕ) : f^[t] p ≤ (Finset.range j).sup (fun v => f^[v] p) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < j
    · exact Finset.le_sup (f := fun v => f^[v] p) (Finset.mem_range.mpr ht)
    have eq := congrArg (fun u => f^[t-j] u) h
    change f^[t-j] (f^[i] p) = f^[t-j] (f^[j] p) at eq
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      show t-j+j=t by omega] at eq
    rw [← eq]
    exact ih _ (by omega)

theorem unbounded_escapes {f : ℕ → ℕ} {p : ℕ} (u : ∀ B : ℕ, ∃ t : ℕ, B < f^[t] p) :
    ∀ B : ℕ, ∃ T : ℕ, ∀ t : ℕ, T ≤ t → B < f^[t] p := by
  have nr (i j : ℕ) (lt : i < j) : f^[i] p ≠ f^[j] p := by
    intro e
    obtain ⟨t, ht⟩ := u ((Finset.range j).sup (fun v => f^[v] p))
    exact (not_lt_of_ge (repeat_bounds lt e t)) ht
  have inj : Function.Injective (fun t : ℕ => f^[t] p) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (nr _ _ h hij)
    · exact h
    · exact False.elim (nr _ _ h hij.symm)
  intro B
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.mp ((Filter.tendsto_atTop.mp inj.nat_tendsto_atTop) (B+1))
  exact ⟨T, fun t ht => hT t ht⟩


/-- The multiplier-one map always reaches 4 or 5. A prime greater than five
goes first to an even composite and then below its starting value. -/
theorem all_reach_one (n : ℕ) (hn : 2 ≤ n) :
    ∃ t : ℕ, (step 1)^[t] n = 4 ∨ (step 1)^[t] n = 5 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 7
    · have base : ∀ i : Fin 7, 2 ≤ i.val →
          ∃ j : Fin 4, (step 1)^[j.val] i.val = 4 ∨ (step 1)^[j.val] i.val = 5 := by decide
      obtain ⟨t, ht⟩ := base ⟨n,small⟩ hn
      exact ⟨t.val,ht⟩
    by_cases hp : n.Prime
    · have odd := hp.eq_two_or_odd.resolve_left (by omega)
      have dvd : 2 ∣ n+1 := by omega
      have next : ¬(n+1).Prime := by
        intro h
        rcases h.eq_one_or_self_of_dvd 2 dvd with h | h <;> omega
      have eq : (step 1)^[2] n = minFactorSum (n+1) := by
        change step 1 (step 1 n) = _
        have hstep : step 1 n = n+1 := by simp [step,hp]
        rw [hstep, step, if_neg next]
      have ub := min_sum_le_pair (n := n+1) (by omega) (by decide) dvd
      apply reach_after (t := 2)
      rw [eq]
      exact ih _ (by omega) (min_sum_two_le (by omega))
    · apply reach_after (t := 1)
      rw [Function.iterate_one, step, if_neg hp]
      exact ih _ (composite_descent (by omega) hp) (min_sum_two_le (by omega))

theorem reaches_prime_or_four (k n : ℕ) (hn : 2 ≤ n) :
    ∃ t : ℕ, ((step k)^[t] n).Prime ∨ (step k)^[t] n = 4 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hp : n.Prime
    · exact ⟨0,Or.inl hp⟩
    by_cases four : n = 4
    · exact ⟨0,Or.inr four⟩
    have hn5 : 5 ≤ n := by
      by_contra! small
      interval_cases n <;> norm_num at *
    have eq : step k n = minFactorSum n := if_neg hp
    obtain ⟨t, ht⟩ := ih _ (composite_descent hn5 hp) (min_sum_two_le (by omega))
    exact ⟨t+1, by rwa [Function.iterate_succ_apply, eq]⟩

theorem fixed_four (k : ℕ) : step k 4 = 4 := by
  rw [step, if_neg (by decide : ¬Nat.Prime 4)]
  decide

theorem cycle_hits_two (x : ℕ) (hx : x = 4 ∨ x = 5) : (step 2)^[11] x = x := by
  rcases hx with rfl | rfl
  · exact ((show Function.IsFixedPt (step 2) 4 from fixed_four 2).iterate 11).eq
  · exact cycle_five

theorem no_escape_after_loop {f : ℕ → ℕ} {n t d : ℕ} (hd : 0 < d)
    (loop : f^[d] (f^[t] n) = f^[t] n)
    (escape : ∀ B : ℕ, ∃ T : ℕ, ∀ u : ℕ, T ≤ u → B < f^[u] n) : False := by
  have eq : f^[t] n = f^[d+t] n := by rwa [Function.iterate_add_apply, eq_comm]
  let B := (Finset.range (d+t)).sup (fun v => f^[v] n)
  obtain ⟨T,hT⟩ := escape B
  exact (not_lt_of_ge (repeat_bounds (by omega : t < d+t) eq T)) (hT T le_rfl)

set_option maxRecDepth 12000 in
/-- The two reduced conditions are necessary as well as sufficient for the joint
conjecture. Every divergent orbit visits a prime, and the joint conjecture
forces any divergent multiplier to be at least three. -/
theorem necessary (original : type_of% @OMA.S_oeis_a399797.main) : H1 ∧ H2 := by
  obtain ⟨first, k, n, hk, hn, escape⟩ := original
  constructor
  · intro p r hp _ _ _ _ _
    obtain ⟨t, h⟩ := first p (by omega)
    exact ⟨t, by rcases h with h | h <;> rw [h] <;> omega⟩
  · have hk3 : 3 ≤ k := by
      by_contra! small
      rcases (show k=1 ∨ k=2 by omega) with rfl | rfl
      · obtain ⟨t,hit⟩ := all_reach_one n hn
        apply no_escape_after_loop (f := step 1) (n := n) (t := t) (d := 2) (by decide) _ escape
        rcases hit with h | h <;> rw [h] <;> decide
      · obtain ⟨t,hit⟩ := first n hn
        exact no_escape_after_loop (f := step 2) (n := n) (t := t) (d := 11) (by decide)
          (cycle_hits_two _ hit) escape
    obtain ⟨t,prime | four⟩ := reaches_prime_or_four k n hn
    · refine ⟨k,_,hk3,prime,?_⟩
      intro B
      obtain ⟨T,hT⟩ := escape B
      exact ⟨T, by rw [← Function.iterate_add_apply]; exact hT _ (by omega)⟩
    · exfalso
      apply no_escape_after_loop (f := step k) (n := n) (t := t) (d := 1) (by decide) _ escape
      rw [four, Function.iterate_one, fixed_four]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a399797.main := by
  rintro h ⟨k,p,hk,hp,hu⟩
  refine ⟨fun n hn => all_reach_two h n hn, k,p,by omega,hp.two_le,unbounded_escapes hu⟩

end OMA.R_oeis_a399797_R2
