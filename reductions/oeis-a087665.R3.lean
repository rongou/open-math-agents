import OMAStatements.S_oeis_a087665
import Mathlib

/-!
# A087665 via Diophantine approximation at powers of two

Credit: @Ethant35

The two subproblems are real approximation statements. They do not
postulate any recurrence. For fixed x ≥ 64, consider squares with roots
9 or 11 modulo 16, lying between 8 and 34 above 64 times x raised to
successive powers of two. Can the errors visit either extreme infinitely
often? H1 and H2 assert eventual avoidance of the lower and upper edges.

If an orbit with denominator four survives, write v for its numerator
and r for its residue modulo four. Center at a = 2v - r. Now the error
a² - 8a_next is r² + 8r_next, bounded independently of v. A nested
interval argument, in the spirit of the doubly exponential sequences
of Aho and Sloane, realizes a tail of these centers to accuracy 1/16
by a single sequence 8x^(2^k). Thus the square errors lie in the four
short intervals [c,c+1/2] for c = 9,17,25,33. Avoiding both edges forces
eventual alternation. The lifting lemma rules out every eventual period.

Conversely the approximation window alone, with the stated congruences,
recovers a genuine nonterminating orbit. The conjunction of H1 and H2
is therefore equivalent to the original problem.

Along the way we obtain the exact survival law (k+2)/2^(k+1) over
one full residue block, including the half-integer phase. In an arbitrary
interval of length 2 * 4^k there are at most 2^k possible exceptions.
The odd survivors S modulo 4^k give an exact additive tiling by the
sums floor(s/2)+t with s,t in S. In particular the exceptional set has
no nonconstant three-term arithmetic progression.

We prove a finite search principle in slow_representative. With a prescribed
initial odd itinerary, the slowest half-integer tail in a finite box is
picked out by a single congruence. The theorem finite_test proves
that checking these representatives together with the remaining odd
words suffices for a uniform stopping time bound.

On the real side, possible parameters are separated by at least 31/128.
If any x^(2^m) is rational p/q, even the size constraint alone forces
q > x^(2^m). The modular test at the end certifies two 69-step waits
without computing the enormous unreduced numerators.

Reference: A. V. Aho and N. J. A. Sloane, Some doubly exponential
sequences, Fibonacci Quarterly 11 (1973), 429–437.
-/

namespace OMA.R_oeis_a087665_R3

open OMA.S_oeis_a087665 (b)

open Set

/-- Equal current symbols and odd numerators give an exact lifting rule
for the next residue. The cancelled factor is always odd. -/
lemma two_cancel (x y d : ℕ) (ho : x % 2 = 1) (he : x % 4 = y % 4)
    (hm : x * (x / 4) ≡ y * (y / 4) [MOD 2 ^ d]) :
    x ≡ y [MOD 4 * 2 ^ d] := by
  have hc : Nat.Coprime 2 (4 * (x / 4) + y) :=
    Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
  have h4 : Nat.Coprime 4 (4 * (x / 4) + y) := hc.pow_left 2
  have eq : 4 * (x / 4) + y = 4 * (y / 4) + x := by omega
  apply Nat.ModEq.cancel_right_of_coprime (h4.mul_left (hc.pow_left d))
  calc
    x * (4 * (x / 4) + y) = 4 * (x * (x / 4)) + x * y := by ring
    _ ≡ 4 * (y * (y / 4)) + x * y [MOD 4 * 2 ^ d] := (hm.mul_left' 4).add_right _
    _ = y * (4 * (x / 4) + y) := by rw [eq]; ring

lemma four_cancel (x y d : ℕ) (ho : x % 2 = 1) (he : x % 4 = y % 4)
    (hm : x * (x / 4) ≡ y * (y / 4) [MOD 4 ^ d]) :
    x ≡ y [MOD 4 ^ (d + 1)] := by
  rw [pow_succ']
  rw [show 4^d = (2 : ℕ)^(2*d) by rw [pow_mul]; rfl] at hm ⊢
  exact two_cancel _ _ _ ho he hm

/-- In particular, an infinite odd trajectory cannot have an eventually
periodic word of residues. This rules out all periods simultaneously. -/
theorem no_periodic_tail (v : ℕ → ℕ) (hs : ∀ i, v (i+1) = v i * (v i / 4))
    (ho : ∀ i, v i % 2 = 1) (hi : StrictMono v) (l p : ℕ) (hp : 0 < p)
    (he : ∀ j ≥ l, v j % 4 = v (j + p) % 4) : False := by
  have hm : ∀ k j : ℕ, l ≤ j → v j ≡ v (j + p) [MOD 4 ^ k] := by
    intro k
    induction k with
    | zero => intro j _; simp [Nat.ModEq, Nat.mod_one]
    | succ k ih =>
      intro j hj
      apply four_cancel _ _ _ (ho j) (he j hj)
      rw [← hs, ← hs, show j + p + 1 = j + 1 + p by omega]
      exact ih _ (by omega)
  have hlt := hi (show l < l + p by omega)
  have hpow : v (l + p) < 4 ^ v (l + p) := Nat.lt_pow_self (by decide)
  exact hlt.ne ((hm (v (l + p)) l le_rfl).eq_of_lt_of_lt (hlt.trans hpow) hpow)

/-- An odd step staying odd fixes the numerator modulo 8 up to two values. -/
lemma live_mod (x : ℕ) (hx : x % 2 = 1) (hy : (x * (x / 4)) % 2 = 1) :
    x % 8 = 5 ∨ x % 8 = 7 := by
  rw [Nat.mul_mod, hx, one_mul, Nat.mod_mod] at hy
  omega

/-- Centering converts a multiplicative floor error to a bounded
additive error. Its four possible values are 9, 17, 25 and 33. -/
lemma centered (x y : ℕ) (hy : y = x * (x / 4)) :
    (2 * x - x % 4) ^ 2 = 8 * (2 * y - y % 4) + (x % 4) ^ 2 + 8 * (y % 4) := by
  have ha : 2 * x - x % 4 = 8 * (x / 4) + x % 4 := by omega
  have hb : 8 * (2 * y - y % 4) + (x % 4) ^ 2 + 8 * (y % 4) =
      16 * y + (x % 4) ^ 2 := by omega
  rw [ha, hb, hy]
  have hx : x = 4 * (x / 4) + x % 4 := by omega
  calc
    _ = 16 * ((4 * (x / 4) + x % 4) * (x / 4)) + (x % 4) ^ 2 := by ring
    _ = _ := by rw [← hx]

lemma defect_range (m n : ℕ) (hm : m % 2 = 1) (hn : n % 2 = 1) :
    9 ≤ (m % 4) ^ 2 + 8 * (n % 4) ∧ (m % 4) ^ 2 + 8 * (n % 4) ≤ 33 := by
  have h : m % 4 = 1 ∨ m % 4 = 3 := by omega
  rcases h with h | h <;> rw [h] <;> norm_num <;> omega

/-- Forward congruences spend one base-four digit per step. -/
lemma congr_step {x y k : ℕ} (h : x ≡ y [MOD 4 ^ (k+1)]) :
    x * (x / 4) ≡ y * (y / 4) [MOD 4 ^ k] := by
  rw [pow_succ'] at h
  have he : x % 4 = y % 4 := h.of_mul_right _
  apply (h.of_mul_left 4).mul
  apply Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
  apply Nat.ModEq.add_right_cancel' (x % 4)
  rw [Nat.div_add_mod, he, Nat.div_add_mod]
  exact h

lemma prefix_stable {x y k : ℕ} (h : x ≡ y [MOD 4 ^ k]) :
    ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 4 =
      ((fun m : ℕ => m * (m / 4))^[i] y) % 4 := by
  induction k generalizing x y with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    cases i with
    | zero =>
      rw [pow_succ'] at h
      exact h.of_mul_right _
    | succ i => exact ih (congr_step h) i (by omega)

/-- The prefix and an extra d digits of the end state determine k+d
digits of the initial numerator. -/
lemma itinerary_inj (x y k d : ℕ)
    (ho : ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 2 = 1)
    (he : ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 4 =
      ((fun m : ℕ => m * (m / 4))^[i] y) % 4)
    (ht : ((fun m : ℕ => m * (m / 4))^[k] x) ≡
      ((fun m : ℕ => m * (m / 4))^[k] y) [MOD 4 ^ d]) : x ≡ y [MOD 4 ^ (k+d)] := by
  induction k generalizing x y with
  | zero => rw [zero_add]; exact ht
  | succ k ih =>
    rw [Nat.succ_add]
    apply four_cancel x y _ (ho 0 (by omega)) (he 0 (by omega))
    exact ih _ _ (fun i hi => ho (i+1) (by omega)) (fun i hi => he (i+1) (by omega)) ht

lemma spend (k d x y : ℕ) (h : x ≡ y [MOD 4 ^ (k+d)]) :
    ((fun m : ℕ => m * (m / 4))^[k] x) ≡
      ((fun m : ℕ => m * (m / 4))^[k] y) [MOD 4 ^ d] := by
  induction k generalizing x y with
  | zero => rw [zero_add] at h; exact h
  | succ k ih =>
    rw [Nat.succ_add] at h
    exact ih _ _ (congr_step h)

/-- Lift through either inverse branch by permuting the finite residue ring. -/
lemma branch_lift (k r y : ℕ) (hr : r = 1 ∨ r = 3) (hy : y < 4 ^ k) :
    ∃ x < 4 ^ (k+1), x % 4 = r ∧ x * (x / 4) ≡ y [MOD 4 ^ k] := by
  let f : Fin (4 ^ k) → Fin (4 ^ k) :=
    fun i => ⟨((4 * i.val + r) * ((4 * i.val + r) / 4)) % 4 ^ k,
      Nat.mod_lt _ (by positivity)⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hm := four_cancel (4 * i.val + r) (4 * j.val + r) k
      (by omega) (by omega) (congrArg Fin.val hij)
    have hi := i.isLt
    have hj := j.isLt
    rw [pow_succ'] at hm
    have he := hm.eq_of_lt_of_lt (by omega) (by omega)
    exact Fin.ext (by omega)
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hinj ⟨y, hy⟩
  refine ⟨4 * i.val + r, ?_, by omega, ?_⟩
  · rw [pow_succ']
    have := i.isLt
    omega
  · unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt hy]
    exact congrArg Fin.val hi

/-- All binary itineraries occur. One can also prescribe d extra
digits of the numerator at the end of the itinerary. -/
lemma itinerary_exists (k d r : ℕ) (w : ℕ → Bool) :
    ∃ x < 4 ^ (k+d), (∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 4 =
      if w i then 1 else 3) ∧ ((fun m : ℕ => m * (m / 4))^[k] x) ≡ r [MOD 4 ^ d] := by
  induction k generalizing w with
  | zero =>
    rw [zero_add]
    exact ⟨r % 4 ^ d, Nat.mod_lt _ (by positivity), fun i hi => by omega, Nat.mod_mod _ _⟩
  | succ k ih =>
    obtain ⟨y, hy, hw, he⟩ := ih (fun i => w (i+1))
    let a := if w 0 then 1 else 3
    have ha : a = 1 ∨ a = 3 := by dsimp [a]; split <;> simp
    obtain ⟨x, hx, hx0, hxy⟩ := branch_lift _ _ _ ha hy
    rw [Nat.succ_add]
    refine ⟨x, hx, ?_, (spend k d _ _ hxy).trans he⟩
    intro i hi
    cases i with
    | zero => exact hx0
    | succ i => exact (prefix_stable hxy i (by omega)).trans (hw i (by omega))

/-- Exact finite survival law at every depth. This also explains why
a longer fixed table of congruences cannot prove termination. -/
theorem survivor_count (k : ℕ) :
    (Finset.univ.filter (fun x : Fin (4 ^ k) =>
      ∀ i : Fin k, ((fun m : ℕ => m * (m / 4))^[i.val] x.val) % 2 = 1)).card = 2 ^ k := by
  let f (m : ℕ) := m * (m / 4)
  let S := Finset.univ.filter fun x : Fin (4 ^ k) => ∀ i : Fin k, (f^[i.val] x.val) % 2 = 1
  let code : S → (Fin k → Bool) := fun x i => decide ((f^[i.val] x.val.val) % 4 = 1)
  have odd (x : S) (i : Fin k) : (f^[i.val] x.val.val) % 2 = 1 :=
    (Finset.mem_filter.mp x.property).2 i
  have inj : Function.Injective code := by
    intro x y h
    have he (i : Fin k) : (f^[i.val] x.val.val) % 4 = (f^[i.val] y.val.val) % 4 := by
      have heq := congrFun h i
      simp only [code, decide_eq_decide] at heq
      have hx := odd x i
      have hy := odd y i
      omega
    have hm := itinerary_inj x.val.val y.val.val k 0
      (fun i hi => odd x ⟨i, hi⟩) (fun i hi => he ⟨i, hi⟩)
      (by simp [Nat.ModEq, Nat.mod_one])
    exact Subtype.ext (Fin.ext (hm.eq_of_lt_of_lt x.val.isLt y.val.isLt))
  have onto : Function.Surjective code := by
    intro w
    obtain ⟨x, hx, hw, -⟩ := itinerary_exists k 0 0
      (fun i => if h : i < k then w ⟨i, h⟩ else false)
    have hsym (i : Fin k) : (f^[i.val] x) % 4 = if w i then 1 else 3 := by
      simpa only [dif_pos i.isLt] using hw i.val i.isLt
    have hxS : (⟨x, hx⟩ : Fin (4 ^ k)) ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro i
      change (f^[i.val] x) % 2 = 1
      have h := hsym i
      split at h <;> omega
    refine ⟨⟨⟨x, hx⟩, hxS⟩, ?_⟩
    funext i
    change decide ((f^[i.val] x) % 4 = 1) = w i
    rw [hsym]
    cases w i <;> decide
  change S.card = 2 ^ k
  have he := Fintype.card_congr (Equiv.ofBijective code ⟨inj, onto⟩)
  simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using he

/-- Equal prefixes in the initial numerator force one more binary digit
to agree if both orbits stay odd for one more step. -/
lemma extra_bit (k x y : ℕ)
    (hx : ∀ i < k+1, ((fun m : ℕ => m * (m / 4))^[i] x) % 2 = 1)
    (hy : ∀ i < k+1, ((fun m : ℕ => m * (m / 4))^[i] y) % 2 = 1)
    (he : x ≡ y [MOD 4^k]) : x ≡ y [MOD 2 * 4^k] := by
  induction k generalizing x y with
  | zero =>
    rw [pow_zero, mul_one]
    exact (show x % 2 = 1 from hx 0 (by decide)).trans (hy 0 (by decide)).symm
  | succ k ih =>
    have hn := ih _ _ (fun i hi => hx (i+1) (by omega))
      (fun i hi => hy (i+1) (by omega)) (congr_step he)
    rw [pow_succ'] at he ⊢
    have h4 : x % 4 = y % 4 := he.of_mul_right _
    have hodd : x % 2 = 1 := hx 0 (by omega)
    rw [mul_left_comm (2 : ℕ)]
    have hp : (2 : ℕ) * 4^k = 2^(2*k+1) := by rw [pow_succ', pow_mul]; rfl
    rw [hp] at hn ⊢
    exact two_cancel _ _ _ hodd h4 hn

/-- The low digits of the weighted sum of two survivors recover the
first survivor. Alternately recover a digit of the second and the first. -/
lemma recover_left (k x y u v : ℕ)
    (hx : ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 2 = 1)
    (hy : ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] y) % 2 = 1)
    (hu : ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] u) % 2 = 1)
    (hv : ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] v) % 2 = 1)
    (he : x + 2*y ≡ u + 2*v [MOD 4^k]) : x ≡ u [MOD 4^k] := by
  induction k with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have hxk := ih (fun i hi => hx i (by omega)) (fun i hi => hy i (by omega))
      (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))
      (he.of_dvd (pow_dvd_pow 4 (Nat.le_succ k)))
    have hx2 := extra_bit k _ _ hx hu hxk
    rw [pow_succ', show (4 : ℕ) * 4^k = 2 * (2 * 4^k) by ring] at he ⊢
    have hyk := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0)
      (hx2.add_left_cancel (he.of_mul_left 2))
    exact ((extra_bit k _ _ hy hv hyk).mul_left' 2).add_right_cancel he

/-- An additive tiling for every depth. If S is the set of residues
whose first k numerators are odd, then the sums floor(x/2)+y for
x,y in S represent each residue modulo 4^k exactly once. -/
theorem survivor_tiling (k : ℕ) :
    let S := Finset.univ.filter (fun x : Fin (4 ^ k) =>
      ∀ i : Fin k, ((fun m : ℕ => m * (m / 4))^[i.val] x.val) % 2 = 1)
    Function.Bijective (fun p : S × S =>
      (⟨(p.1.val.val / 2 + p.2.val.val) % 4^k, Nat.mod_lt _ (by positivity)⟩ :
        Fin (4^k))) := by
  intro S
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · have ho (x : S) (i : ℕ) (hi : i < k) :
        ((fun m : ℕ => m * (m / 4))^[i] x.val.val) % 2 = 1 :=
      (Finset.mem_filter.mp x.property).2 ⟨i, hi⟩
    rintro ⟨x, y⟩ ⟨u, v⟩ he
    have hh : x.val.val / 2 + y.val.val ≡ u.val.val / 2 + v.val.val [MOD 4^k] :=
      congrArg Fin.val he
    have hp : x.val.val % 2 = u.val.val % 2 := by
      by_cases hk : k = 0
      · have h1 := x.val.isLt
        have h2 := u.val.isLt
        have h0 : (4 : ℕ) ^ k = 1 := by rw [hk, pow_zero]
        omega
      · exact (show x.val.val % 2 = 1 from ho x 0 (by omega)).trans (ho u 0 (by omega)).symm
    have hs : x.val.val + 2*y.val.val ≡ u.val.val + 2*v.val.val [MOD 2 * 4^k] := by
      have h := (hh.mul_left' 2).add_right (x.val.val % 2)
      convert h using 1 <;> omega
    have hw := recover_left k _ _ _ _ (ho x) (ho y) (ho u) (ho v) (hs.of_mul_left _)
    have heq : x = u := Subtype.ext (Fin.ext (hw.eq_of_lt_of_lt x.val.isLt u.val.isLt))
    subst u
    have hh' := Nat.ModEq.add_left_cancel' _ hh
    have heq' : y = v := Subtype.ext (Fin.ext (hh'.eq_of_lt_of_lt y.val.isLt v.val.isLt))
    rw [heq']
  · have hc : S.card = 2 ^ k := survivor_count k
    rw [Fintype.card_prod, Fintype.card_coe, hc, Fintype.card_fin, ← mul_pow]
    rfl

/-- Removing the first letter of a finite word of nonintegral states. -/
lemma avoids_succ (x k : ℕ) :
    (∀ i < k+1, ((fun n : ℕ => n * (n / 4))^[i] x) % 4 ≠ 0) ↔
      x % 4 ≠ 0 ∧
      ∀ i < k, ((fun n : ℕ => n * (n / 4))^[i] (x * (x / 4))) % 4 ≠ 0 := by
  constructor
  · intro h
    exact ⟨h 0 (by omega), fun i hi => h (i+1) (by omega)⟩
  · rintro ⟨hx, ht⟩ (i | i) hi
    · exact hx
    · exact ht i (by omega)

/-- Exact half-integer lifetime. Starting at numerator 4q+2, surviving
through index k is equivalent to the single congruence q = 1 mod 2^k. -/
theorem half_word (k q : ℕ) :
    (∀ i < k+1, ((fun n : ℕ => n * (n / 4))^[i] (4*q+2)) % 4 ≠ 0) ↔
      q ≡ 1 [MOD 2 ^ k] := by
  induction k generalizing q with
  | zero =>
    rw [avoids_succ]
    simp only [pow_zero, Nat.ModEq, Nat.mod_one]
    constructor
    · intro _; trivial
    · intro _; exact ⟨by omega, fun i hi => by omega⟩
  | succ k ih =>
    rw [avoids_succ, and_iff_right (by omega : (4*q+2) % 4 ≠ 0)]
    rw [show (4*q+2)/4 = q by omega]
    by_cases h : q % 2 = 0
    · have he : (4*q+2) * q % 4 = 0 := by
        obtain ⟨a, ha⟩ : ∃ a, q = 2 * a := ⟨q / 2, by omega⟩
        have hh : (4*q+2) * q = 4 * ((2*q+1)*a) := by rw [ha]; ring
        rw [hh, Nat.mul_mod_right]
      constructor
      · intro he'
        exact ((he' 0 (by omega)) he).elim
      · intro hq
        rw [pow_succ'] at hq
        have hn : q % 2 = 1 % 2 := hq.of_mul_right _
        omega
    · let a := q / 2
      have hq : q = 2 * a + 1 := by dsimp [a]; omega
      have he : (4*q+2) * q = 4 * (a * (4*a+5) + 1) + 2 := by rw [hq]; ring
      rw [he, ih, hq, pow_succ']
      have hc : Nat.Coprime 2 (4*a+5) := Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (by omega))
      constructor
      · intro hh
        have hm : a * (4*a+5) ≡ 0 * (4*a+5) [MOD 2 ^ k] := by
          rw [zero_mul]
          exact Nat.ModEq.add_right_cancel' 1 (by simpa only [zero_add] using hh)
        have h0 := Nat.ModEq.cancel_right_of_coprime (hc.pow_left k) hm
        simpa only [mul_zero, zero_add] using (h0.mul_left' 2).add_right 1
      · intro hh
        have hm : 2*a ≡ 2*0 [MOD 2 * 2 ^ k] := by
          exact Nat.ModEq.add_right_cancel' 1 (by simpa only [mul_zero, zero_add] using hh)
        have h0 := Nat.ModEq.mul_left_cancel' (by decide : 2 ≠ 0) hm
        simpa only [zero_mul, zero_add] using (h0.mul_right (4*a+5)).add_right 1

/-- At an even numerator, the exact remaining lifetime is controlled by
the distance to the fixed point 6 in the 2-adic metric. -/
theorem even_lifetime (x t : ℕ) (hx : x % 2 = 0) :
    (∀ i < t, ((fun n : ℕ => n * (n / 4))^[i] x) % 4 ≠ 0) ↔
      x ≡ 6 [MOD 2 ^ (t+1)] := by
  cases t with
  | zero =>
    rw [show 2 ^ (0+1) = 2 by decide]
    exact ⟨fun _ => hx, fun _ i hi => by omega⟩
  | succ k =>
    have he : 2 ^ (k+1+1) = 4 * 2 ^ k := by ring
    rw [he]
    by_cases h0 : x % 4 = 0
    · constructor
      · intro h
        exact (h 0 (by omega) h0).elim
      · intro h
        have h6 : x % 4 = 6 % 4 := h.of_mul_right _
        omega
    · obtain ⟨q, rfl⟩ : ∃ q, x = 4 * q + 2 := ⟨x / 4, by omega⟩
      rw [half_word]
      constructor
      · intro h
        exact (h.mul_left' 4).add_right 2
      · intro h
        apply Nat.ModEq.mul_left_cancel' (by decide : 4 ≠ 0)
        exact Nat.ModEq.add_right_cancel' 2 h

lemma residue_count (m n r : ℕ) (hm : 0 < m) :
    ((Finset.range (m*n)).filter (fun x => x % m = r % m)).card = n := by
  have hr := Nat.mod_lt r hm
  refine Eq.trans ?_ (Finset.card_range n)
  symm
  refine Finset.card_bij (fun i _ => m*i + r%m) ?_ ?_ ?_
  · intro i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (Finset.mem_range.mp hi))
      rw [Nat.mul_succ] at h
      omega
    · rw [Nat.mul_add_mod, Nat.mod_mod]
  · intro i _ j _ h
    exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_right_cancel h)
  · intro x hx
    obtain ⟨hx, hrx⟩ := Finset.mem_filter.mp hx
    refine ⟨x/m, Finset.mem_range.mpr ?_, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul hm, Nat.mul_comm]
      exact Finset.mem_range.mp hx
    · rw [← hrx, Nat.div_add_mod]

/-- The full finite distribution, including the half-integer phase:
the exact fraction avoiding integers for the first k states is
(k+2)/2^(k+1). No assumption about infinite trajectories is used. -/
theorem stopping_distribution (k : ℕ) :
    2 * ((Finset.range (4^k)).filter (fun x =>
      ∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 4 ≠ 0)).card =
      (k+2) * 2^k := by
  let f := fun m : ℕ => m * (m / 4)
  let S (d : ℕ) := (Finset.range (4^d)).filter (fun x => ∀ i < d, (f^[i] x) % 4 ≠ 0)
  have mem (d x : ℕ) : x ∈ S d ↔ x < 4^d ∧ ∀ i < d, (f^[i] x) % 4 ≠ 0 := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
  have odd (d r : ℕ) (hr : r = 1 ∨ r = 3) :
      ((S (d+1)).filter fun x => x%4 = r).card = (S d).card := by
    refine Finset.card_bij (fun x _ => f x % 4^d) ?_ ?_ ?_
    · intro x hx
      obtain ⟨h, -⟩ := Finset.mem_filter.mp hx
      have ht := ((avoids_succ _ _).mp ((mem _ _).mp h).2).2
      refine (mem _ _).mpr ⟨Nat.mod_lt _ (by positivity), fun i hi => ?_⟩
      have hmod : f x % 4^d ≡ f x [MOD 4^d] := Nat.mod_mod _ _
      exact (prefix_stable hmod i hi).trans_ne (ht i hi)
    · intro x hx y hy hxy
      obtain ⟨hx, hrx⟩ := Finset.mem_filter.mp hx
      obtain ⟨hy, hry⟩ := Finset.mem_filter.mp hy
      have he := four_cancel x y d (by omega) (hrx.trans hry.symm) hxy
      exact he.eq_of_lt_of_lt ((mem _ _).mp hx).1 ((mem _ _).mp hy).1
    · intro y hy
      obtain ⟨hlt, hv⟩ := (mem _ _).mp hy
      obtain ⟨x, hx, hxr, hm⟩ := branch_lift _ _ _ hr hlt
      refine ⟨x, Finset.mem_filter.mpr ⟨(mem _ _).mpr ⟨hx, ?_⟩, hxr⟩, ?_⟩
      · exact (avoids_succ _ _).mpr ⟨by omega,
          fun i hi => (prefix_stable hm i hi).trans_ne (hv i hi)⟩
      · exact Nat.mod_eq_of_modEq hm hlt
  have even (d : ℕ) : ((S (d+1)).filter fun x => x%4 = 2).card = 2^d := by
    have hpow : 4^(d+1) = 2^(d+1+1) * 2^d := by
      calc
        4^(d+1) = ((2:ℕ)^2)^(d+1) := rfl
        _ = _ := by rw [← pow_mul, ← pow_add, show 2 * (d+1) = d + 1 + 1 + d by omega]
    have he : (S (d+1)).filter (fun x => x%4 = 2) =
        (Finset.range (2^(d+1+1) * 2^d)).filter (fun x => x % 2^(d+1+1) = 6 % 2^(d+1+1)) := by
      ext x
      simp only [Finset.mem_filter, mem, Finset.mem_range, hpow]
      constructor
      · rintro ⟨⟨hx, hw⟩, h2⟩
        exact ⟨hx, (even_lifetime x (d+1) (by omega)).mp hw⟩
      · rintro ⟨hx, hm⟩
        have hm' : x ≡ 6 [MOD 4 * 2^d] := by
          rw [show 4 * 2^d = 2^(d+1+1) by ring]
          exact hm
        have h2 : x % 4 = 2 := hm'.of_mul_right _
        exact ⟨⟨hx, (even_lifetime x (d+1) (by omega)).mpr hm⟩, h2⟩
    rw [he]
    exact residue_count _ _ _ (by positivity)
  have rec_step (d : ℕ) : (S (d+1)).card = 2 * (S d).card + 2^d := by
    let V := (S (d+1)).filter fun x => ¬ x%4 = 2
    have h1 : V.filter (fun x => x%4 = 1) = (S (d+1)).filter (fun x => x%4 = 1) := by
      ext x
      simp only [V, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by omega⟩, h.2⟩⟩
    have h3 : V.filter (fun x => ¬ x%4 = 1) = (S (d+1)).filter (fun x => x%4 = 3) := by
      ext x
      simp only [V, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hx, h2⟩, h1'⟩
        have h0 : x % 4 ≠ 0 := ((mem _ _).mp hx).2 0 (by omega)
        exact ⟨hx, by omega⟩
      · rintro ⟨hx, h⟩
        exact ⟨⟨hx, by omega⟩, by omega⟩
    have h13 := Finset.card_filter_add_card_filter_not (s := V) (fun x => x%4 = 1)
    rw [h1, h3, odd d 1 (Or.inl rfl), odd d 3 (Or.inr rfl)] at h13
    have h2 := Finset.card_filter_add_card_filter_not (s := S (d+1)) (fun x => x%4 = 2)
    rw [even] at h2
    change 2^d + V.card = _ at h2
    omega
  change 2 * (S k).card = (k+2) * 2^k
  induction k with
  | zero =>
    have hs : S 0 = Finset.range 1 := by
      ext x
      rw [mem, Finset.mem_range, pow_zero]
      exact and_iff_left (fun i hi => by omega)
    rw [hs, Finset.card_range]
    decide
  | succ k ih =>
    rw [rec_step, ih, pow_succ]
    ring

/-- Finite search certificate. For a fixed odd word of length k, among
the starts below 4^(k+d) first even at k, exactly one avoids an integer
for at least 2d-1 more states. Every other start in that class finishes
strictly earlier. This includes the low fixed points in the finite box. -/
theorem slow_representative (k d : ℕ) (hd : 0 < d) (w : ℕ → Bool) :
    ∃! x : ℕ, x < 4^(k+d) ∧
      (∀ i < k, ((fun m : ℕ => m * (m / 4))^[i] x) % 4 =
        if w i then 1 else 3) ∧
      ((fun m : ℕ => m * (m / 4))^[k] x) % 2 = 0 ∧
      ∀ j < 2*d-1, ((fun m : ℕ => m * (m / 4))^[k+j] x) % 4 ≠ 0 := by
  let f (m : ℕ) := m * (m / 4)
  have he (x : ℕ) :
      ((f^[k] x) % 2 = 0 ∧ ∀ j < 2*d-1, (f^[k+j] x) % 4 ≠ 0) ↔
        f^[k] x ≡ 6 [MOD 4^d] := by
    have hp : 4^d = 2^(2*d-1+1) := by
      rw [show 2*d-1+1 = 2*d by omega, pow_mul]
      rfl
    have hst (j : ℕ) : f^[k+j] x = f^[j] (f^[k] x) := by
      rw [Nat.add_comm k j, Function.iterate_add_apply]
    constructor
    · rintro ⟨h0, hl⟩
      rw [hp]
      exact (even_lifetime _ _ h0).mp fun j hj => (hst j) ▸ hl j hj
    · intro hm
      rw [hp, pow_succ'] at hm
      have h0 : (f^[k] x) % 2 = 0 := hm.of_mul_right _
      rw [← pow_succ'] at hm
      refine ⟨h0, fun j hj => ?_⟩
      rw [hst]
      exact (even_lifetime _ _ h0).mpr hm j hj
  obtain ⟨x, hx, hw, hf⟩ := itinerary_exists k d 6 w
  refine ⟨x, ⟨hx, hw, (he x).mpr hf⟩, ?_⟩
  rintro y ⟨hy, hyw, hyf⟩
  have heq (i : ℕ) (hi : i < k) : (f^[i] y) % 4 = (f^[i] x) % 4 :=
    (hyw i hi).trans (hw i hi).symm
  have ho (i : ℕ) (hi : i < k) : (f^[i] y) % 2 = 1 := by
    have hr : (f^[i] y) % 4 = if w i then 1 else 3 := hyw i hi
    split at hr <;> omega
  exact (itinerary_inj _ _ k d ho heq (((he y).mp hyf).trans hf.symm)).eq_of_lt_of_lt hy hx

/-- Backward interval covering for one squaring. -/
lemma pull_one (u v y : ℝ) (hu : 513 ≤ u) (hv : 513 ≤ v)
    (hd : 8 * v + 9 ≤ u ^ 2 ∧ u ^ 2 ≤ 8 * v + 33)
    (hy : y ∈ Icc (v - 1 / 16) v) :
    ∃ z ∈ Icc (u - 1 / 16) u, z ^ 2 = 8 * y := by
  obtain ⟨hl, hr⟩ := hy
  refine ⟨Real.sqrt (8 * y), ⟨?_, ?_⟩, Real.sq_sqrt (by linarith)⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith [hd.2]
  · exact Real.sqrt_le_iff.mpr ⟨by linarith, by linarith [hd.1]⟩

/-- Compactness constructs a single real number following all the centers.
This works for arbitrary real centers with these uniform error bounds. -/
theorem shadow (a : ℕ → ℝ) (ha : ∀ k, 513 ≤ a k)
    (hd : ∀ k, 8 * a (k+1) + 9 ≤ a k ^ 2 ∧ a k ^ 2 ≤ 8 * a (k+1) + 33) :
    ∃ x : ℝ, 64 ≤ x ∧ ∀ k : ℕ, 8 * x ^ (2 ^ k) ∈ Icc (a k - 1 / 16) (a k) := by
  let F (k : ℕ) (x : ℝ) := 8 * x ^ (2 ^ k)
  let I (k : ℕ) := Icc (a k - 1 / 16) (a k)
  let K (n : ℕ) := {x : ℝ | 64 ≤ x ∧ ∀ k ≤ n, F k x ∈ I k}
  have step (k : ℕ) (x : ℝ) : F k x ^ 2 = 8 * F (k+1) x := by
    dsimp [F]
    rw [pow_succ (2 : ℕ) k, pow_mul]
    ring
  have reach (n : ℕ) : ∀ y ∈ I n, ∃ x ∈ K n, F n x = y := by
    induction n with
    | zero =>
      intro y hy
      have he : F 0 (y / 8) = y := by simp [F]; ring
      refine ⟨y / 8, ⟨?_, ?_⟩, he⟩
      · have hl : a 0 - 1 / 16 ≤ y := hy.1
        linarith [ha 0]
      · intro k hk
        have hk' : k = 0 := by omega
        rwa [hk', he]
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, he⟩ := pull_one _ _ _ (ha n) (ha (n+1)) (hd n) hy
      obtain ⟨x, hx, hxz⟩ := ih z hz
      have hxy : F (n+1) x = y := by
        rw [← hxz, step] at he
        linarith
      refine ⟨x, ⟨hx.1, ?_⟩, hxy⟩
      intro k hk
      rcases Nat.eq_or_lt_of_le hk with h | h
      · rwa [h, hxy]
      · exact hx.2 k (by omega)
  have closed (n : ℕ) : IsClosed (K n) := by
    have he : K n = Ici (64 : ℝ) ∩ ⋂ k : ℕ, ⋂ _ : k ≤ n, (F k) ⁻¹' I k := by
      ext x
      simp only [K, mem_ofPred_eq, mem_inter_iff, mem_Ici, mem_iInter, mem_preimage]
    rw [he]
    refine isClosed_Ici.inter (isClosed_iInter fun k => isClosed_iInter fun _ => ?_)
    exact isClosed_Icc.preimage (continuous_const.mul (continuous_id.pow _))
  have compact : IsCompact (K 0) := by
    apply (isCompact_Icc (a := (64 : ℝ)) (b := a 0)).of_isClosed_subset (closed 0)
    intro x hx
    have hu : F 0 x ≤ a 0 := (hx.2 0 le_rfl).2
    simp only [F, pow_zero, pow_one] at hu
    exact ⟨hx.1, by linarith [hx.1]⟩
  have dec (n : ℕ) : K (n+1) ⊆ K n :=
    fun x hx => ⟨hx.1, fun k hk => hx.2 k (by omega)⟩
  have ne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨x, hx, -⟩ := reach n (a n) ⟨by linarith, le_rfl⟩
    exact ⟨x, hx⟩
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K dec ne compact closed
  exact ⟨x, (mem_iInter.mp hx 0).1, fun k => (mem_iInter.mp hx k).2 k le_rfl⟩

/-- Lower edge problem for approximation along powers of two.
Can a sequence of squares in these two residue classes stay in the window
above the real powers and visit its bottom edge infinitely often? -/
def H1 : Prop := ∀ x : ℝ, 64 ≤ x → ∀ a : ℕ → ℕ,
  (∀ k, (a k % 16 = 9 ∨ a k % 16 = 11) ∧
    (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1)) ∈ Icc (8 : ℝ) 34) →
  ∃ l : ℕ, ∀ k ≥ l, 10 ≤ (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1))

/-- Upper edge problem for the same lacunary approximation window. -/
def H2 : Prop := ∀ x : ℝ, 64 ≤ x → ∀ a : ℕ → ℕ,
  (∀ k, (a k % 16 = 9 ∨ a k % 16 = 11) ∧
    (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1)) ∈ Icc (8 : ℝ) 34) →
  ∃ l : ℕ, ∀ k ≥ l, (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1)) ≤ 32

/-- No odd trajectory can give a power approximation confined to the
middle of the window on a tail. -/
theorem impossible_odd (low : H1) (high : H2) (v : ℕ → ℕ)
    (hs : ∀ i, v (i+1) = v i * (v i / 4)) (ho : ∀ i, v i % 2 = 1)
    (hi : StrictMono v) (hl : ∀ i, 512 ≤ v i) : False := by
  let a : ℕ → ℕ := fun k => 2 * v k - v k % 4
  have ha (k : ℕ) : 513 ≤ (a k : ℝ) := by
    have h : 513 ≤ a k := by dsimp [a]; have := hl k; omega
    exact_mod_cast h
  have hc (k : ℕ) : (a k : ℝ) ^ 2 = 8 * (a (k + 1) : ℝ) +
      ((v k % 4 : ℕ) : ℝ) ^ 2 + 8 * ((v (k+1) % 4 : ℕ) : ℝ) := by
    exact_mod_cast centered _ _ (hs k)
  have hd (k : ℕ) : 8 * (a (k+1) : ℝ) + 9 ≤ (a k : ℝ) ^ 2 ∧
      (a k : ℝ) ^ 2 ≤ 8 * (a (k+1) : ℝ) + 33 := by
    have he : a k ^ 2 = 8 * a (k + 1) + (v k % 4) ^ 2 + 8 * (v (k+1) % 4) :=
      centered _ _ (hs k)
    obtain ⟨l, u⟩ := defect_range _ _ (ho k) (ho (k+1))
    have h : 8 * a (k+1) + 9 ≤ a k ^ 2 ∧ a k ^ 2 ≤ 8 * a (k+1) + 33 := by omega
    exact_mod_cast h
  obtain ⟨x, hx, hfit⟩ := shadow (fun k => (a k : ℝ)) ha hd
  have hwindow (k : ℕ) : (a k % 16 = 9 ∨ a k % 16 = 11) ∧
      (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k + 1)) ∈ Icc (8 : ℝ) 34 := by
    constructor
    · have h := ho (k+1)
      rw [hs] at h
      have hr := live_mod _ (ho k) h
      dsimp [a]
      omega
    · obtain ⟨hlow, hupp⟩ := hfit (k+1)
      constructor <;> linarith [hd k]
  obtain ⟨l, hlo⟩ := low x hx a hwindow
  obtain ⟨m, hhi⟩ := high x hx a hwindow
  have flip (k : ℕ) (hk : l + m ≤ k) : v k % 4 ≠ v (k+1) % 4 := by
    intro he
    have h := hc k
    rw [← he] at h
    obtain ⟨h1, h2⟩ := hfit (k+1)
    have hr : v k % 4 = 1 ∨ v k % 4 = 3 := by have := ho k; omega
    rcases hr with hr | hr
    · rw [hr] at h
      norm_num at h
      linarith [hlo k (by omega)]
    · rw [hr] at h
      norm_num at h
      linarith [hhi k (by omega)]
  apply no_periodic_tail v hs ho hi (l + m) 2 (by decide)
  intro k hk
  have h1 := flip k hk
  have h2 := flip (k+1) (by omega)
  change v (k+1) % 4 ≠ v (k+2) % 4 at h2
  have h3 := ho k
  have h4 := ho (k+1)
  have h5 := ho (k+2)
  omega

/-- A center modulo 16 specifies its original numerator. In the indicated
window there is only one possible successor, by parity modulo 32. -/
lemma decode_step (a b : ℕ) (ha : a % 16 = 9 ∨ a % 16 = 11)
    (hb : b % 16 = 9 ∨ b % 16 = 11)
    (hl : 8 * b + 8 ≤ a ^ 2) (hu : a ^ 2 ≤ 8 * b + 34) :
    (b + b % 8) / 2 = (a + a % 8) / 2 * ((a + a % 8) / 2 / 4) := by
  let u := (a + a % 8) / 2
  let v := (b + b % 8) / 2
  let q := a / 8
  have hq : u / 4 = q := by dsimp [u, q]; omega
  have h1 : u % 2 = 1 := by dsimp [u]; omega
  have h2 : q % 2 = 1 := by dsimp [q]; omega
  have h3 : (u * q) % 2 = 1 := by rw [Nat.mul_mod, h1, h2]
  have h4 : v % 2 = 1 := by dsimp [v]; omega
  have hv : 16 * v = 8 * b + 8 * (b % 8) := by dsimp [v]; omega
  have huq : u = 4 * q + a % 8 := by dsimp [u, q]; omega
  have he : a ^ 2 = 16 * (u * q) + (a % 8) ^ 2 := by
    calc
      a ^ 2 = (8 * q + a % 8) ^ 2 := by
        exact congrArg (fun z : ℕ => z ^ 2) (by dsimp [q]; omega)
      _ = _ := by rw [huq]; ring
  have hr : (a % 8) ^ 2 = 1 ∨ (a % 8) ^ 2 = 9 := by
    rcases (show a % 8 = 1 ∨ a % 8 = 3 by omega) with h | h <;> rw [h] <;> decide
  change v = u * (u / 4)
  rw [hq]
  omega

lemma near_power (x : ℝ) (hx : 64 ≤ x) (a k : ℕ)
    (hw : (a : ℝ) ^ 2 - 64 * x ^ (2 ^ (k+1)) ∈ Icc (8 : ℝ) 34) :
    512 ≤ (a : ℝ) ∧ 8 * x ^ (2 ^ k) ∈ Icc ((a : ℝ) - 1 / 16) (a : ℝ) := by
  let z := 8 * x ^ (2 ^ k)
  have hz : 512 ≤ z := by
    have h : x ≤ x ^ (2 ^ k) := le_self_pow₀ (by linarith) (by positivity)
    dsimp [z]
    linarith
  have he : 64 * x ^ (2 ^ (k+1)) = z ^ 2 := by
    dsimp [z]
    rw [pow_succ (2 : ℕ) k, pow_mul]
    ring
  rw [he] at hw
  have hl : z ≤ (a : ℝ) := by
    by_contra! hh
    have hp : 0 < (z - (a : ℝ)) * (z + (a : ℝ)) :=
      mul_pos (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) a])
    nlinarith [hw.1]
  refine ⟨hz.trans hl, ?_, hl⟩
  change (a : ℝ) - 1 / 16 ≤ z
  by_contra! h
  have hp : 0 < ((a : ℝ) - z - 1 / 16) * ((a : ℝ) + z) :=
    mul_pos (by linarith) (by linarith)
  nlinarith [hw.2]

/-- Converse to the shadow construction. No recurrence is postulated
in the two approximation problems. The inequalities force it. -/
theorem decode_window (x : ℝ) (hx : 64 ≤ x) (a : ℕ → ℕ)
    (hw : ∀ k, (a k % 16 = 9 ∨ a k % 16 = 11) ∧
      (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k+1)) ∈ Icc (8 : ℝ) 34) :
    ∃ v : ℕ → ℕ, 8 ≤ v 0 ∧ (∀ i, v i % 2 = 1) ∧
      (∀ i, v (i+1) = v i * (v i / 4)) ∧ (∀ i, v i = (a i + a i % 8) / 2) := by
  refine ⟨fun k => (a k + a k % 8) / 2, ?_, ?_, ?_, fun _ => rfl⟩
  · have h : 512 ≤ a 0 := by exact_mod_cast (near_power x hx _ 0 (hw 0).2).1
    change 8 ≤ (a 0 + a 0 % 8) / 2
    omega
  · intro i
    have h := (hw i).1
    change (a i + a i % 8) / 2 % 2 = 1
    omega
  · intro i
    have h := (hw i).2
    obtain ⟨hl, hu⟩ := (near_power x hx _ (i+1) (hw (i+1)).2).2
    apply decode_step _ _ (hw i).1 (hw (i+1)).1
    · have h' : 8 * (a (i+1) : ℝ) + 7 < (a i : ℝ) ^ 2 := by linarith [h.1]
      have hl' : 8 * a (i+1) + 7 < a i ^ 2 := by exact_mod_cast h'
      omega
    · have h' : (a i : ℝ) ^ 2 ≤ 8 * (a (i+1) : ℝ) + 34 := by linarith [h.2]
      exact_mod_cast h'

/-- Clearing denominators quantitatively in a single approximation. -/
lemma denominator_gap (a p q : ℕ) (y : ℝ) (hy : 64 ≤ y) (hq : 0 < q)
    (hp : (p : ℝ) = y * (q : ℝ))
    (hd : (a : ℝ)^2 - 64 * y^2 ∈ Icc (8 : ℝ) 34) :
    16 * y ≤ 34 * (q : ℝ) := by
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  have hs : 8 * y < (a : ℝ) := by
    by_contra! hh
    nlinarith [hd.1, mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ 8 * y + (a : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) a])]
  have hi : 8 * p < a * q := by
    have he : 8 * (p : ℝ) < (a : ℝ) * q := by
      rw [hp, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hs hqr
    exact_mod_cast he
  have h1 : 8 * (p : ℝ) + 1 ≤ (a : ℝ) * q := by exact_mod_cast hi
  calc
    16 * y ≤ (a : ℝ) + 8 * y := by linarith
    _ ≤ ((a : ℝ) + 8 * y) * ((a : ℝ) * q - 8 * p) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    _ = ((a : ℝ)^2 - 64 * y^2) * q := by rw [hp]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hd.2 hqr.le

/-- For any trapped parameter, every rational dyadic power p/q of x
has q strictly larger than that power. In particular, if any x^(2^m)
is an integer, the size window alone rules out x. -/
theorem denominator_barrier (x : ℝ) (hx : 64 ≤ x) (a : ℕ → ℕ)
    (hw : ∀ k, (a k : ℝ)^2 - 64 * x^(2^(k+1)) ∈ Icc (8 : ℝ) 34)
    (m p q : ℕ) (hq : 0 < q) (hp : (p : ℝ) = x^(2^m) * (q : ℝ)) :
    x^(2^m) < (q : ℝ) := by
  let y := x ^ (2^m)
  have hy : 64 ≤ y := hx.trans (le_self_pow₀ (by linarith) (by positivity))
  have hs (i : ℕ) : 64 ≤ x^(2^i) :=
    hx.trans (le_self_pow₀ (by linarith) (by positivity))
  have hw' (i : ℕ) : (a i : ℝ)^2 - 64 * (x^(2^i))^2 ∈ Icc (8 : ℝ) 34 := by
    rw [← pow_mul, ← pow_succ]
    exact hw i
  have hqr : 0 < (q : ℝ) := by exact_mod_cast hq
  change y < (q : ℝ)
  by_contra! ht
  rcases ht.eq_or_lt with he | hlt
  · have hg := denominator_gap (a m) q 1 y hy (by decide) (by simpa using he) (hw' m)
    norm_num at hg
    linarith
  · have hrat := (one_lt_div hqr).mpr hlt
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (3 : ℝ) hrat
    have hr : 3 < (y / (q : ℝ))^(2^k) :=
      hk.trans ((pow_right_strictMono₀ hrat) Nat.lt_two_pow_self)
    rw [div_pow, lt_div_iff₀ (by positivity)] at hr
    have hpow : x^(2^(m+k)) = y^(2^k) := by dsimp [y]; rw [pow_add, pow_mul]
    have he : ((p^(2^k) : ℕ) : ℝ) = x^(2^(m+k)) * ((q^(2^k) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_pow, hp, mul_pow, hpow]
    have hg := denominator_gap (a (m+k)) _ _ _ (hs (m+k)) (by positivity) he (hw' (m+k))
    rw [hpow, Nat.cast_pow] at hg
    linarith [show 0 < (q : ℝ)^(2^k) by positivity]

/-- The set of possible parameters is uniformly separated. A single
initial center determines the whole itinerary and thus the real number. -/
theorem separated (x y : ℝ) (hx : 64 ≤ x) (hxy : x < y) (a b : ℕ → ℕ)
    (ha : ∀ k, (a k % 16 = 9 ∨ a k % 16 = 11) ∧
      (a k : ℝ)^2 - 64 * x^(2^(k+1)) ∈ Icc (8 : ℝ) 34)
    (hb : ∀ k, (b k % 16 = 9 ∨ b k % 16 = 11) ∧
      (b k : ℝ)^2 - 64 * y^(2^(k+1)) ∈ Icc (8 : ℝ) 34) :
    31 / 128 ≤ y - x := by
  have hy := hx.trans hxy.le
  have hne : a 0 ≠ b 0 := by
    intro he
    obtain ⟨v, -, -, hv, hva⟩ := decode_window x hx a ha
    obtain ⟨w, -, -, hw, hwb⟩ := decode_window y hy b hb
    have hvw (i : ℕ) : v i = w i := by
      induction i with
      | zero => rw [hva, hwb, he]
      | succ i ih => rw [hv, hw, ih]
    have e (i : ℕ) : a i = b i := by
      have hi := hvw i
      rw [hva, hwb] at hi
      have := (ha i).1
      have := (hb i).1
      omega
    have hxp : 0 < x := by linarith
    have hrat := (one_lt_div hxp).mpr hxy
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 : ℝ) hrat
    have hr : 2 < (y / x)^(2^k) := hk.trans ((pow_right_strictMono₀ hrat) Nat.lt_two_pow_self)
    rw [div_pow, lt_div_iff₀ (by positivity)] at hr
    have hu := (near_power x hx _ k (ha k).2).2.1
    have hl := (near_power y hy _ k (hb k).2).2.2
    rw [e] at hu
    have hg : x ≤ x^(2^k) := le_self_pow₀ (by linarith) (by positivity)
    linarith
  have hx0 := (near_power x hx _ 0 (ha 0).2).2
  have hy0 := (near_power y hy _ 0 (hb 0).2).2
  simp only [pow_zero, pow_one] at hx0 hy0
  have hlt : a 0 < b 0 := by
    apply lt_of_le_of_ne _ hne
    by_contra! h
    have hh : (b 0 : ℝ) + 1 ≤ (a 0 : ℝ) := by exact_mod_cast h
    linarith [hx0.1, hy0.2]
  have h1 := (ha 0).1
  have h2 := (hb 0).1
  have hgap : a 0 + 2 ≤ b 0 := by omega
  have hgr : (a 0 : ℝ) + 2 ≤ (b 0 : ℝ) := by exact_mod_cast hgap
  linarith [hx0.2, hy0.1]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a087665.R2.lean#L12-L22 (via LTS Wiki)
private theorem floor_fourth (n : Nat) :
    ⌊((n : ℚ) / 4)⌋ = ((n / 4 : Nat) : Int) := by
  rw [Int.floor_eq_iff]
  have h := Nat.div_add_mod n 4
  have hr : n % 4 < 4 := Nat.mod_lt _ (by decide)
  have hq : (n : ℚ) = 4 * ((n / 4 : Nat) : ℚ) + ((n % 4 : Nat) : ℚ) := by
    exact_mod_cast h.symm
  have hr' : ((n % 4 : Nat) : ℚ) < 4 := by exact_mod_cast hr
  have hr0 : (0 : ℚ) ≤ ((n % 4 : Nat) : ℚ) := by positivity
  rw [Int.cast_natCast]
  constructor <;> rw [hq] <;> linarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/reductions/oeis-a087665.R2.lean#L24-L28 (via LTS Wiki)
theorem b_step (n k m : Nat) (h : b n k = (m : ℚ) / 4) :
    b n (k + 1) = ((m * (m / 4) : Nat) : ℚ) / 4 := by
  rw [b, h, floor_fourth]
  simp only [Int.cast_natCast, Nat.cast_mul]
  ring

/-- Track the numerator without reducing the common denominator. -/
lemma trajectory (v : ℕ → ℕ) (hs : ∀ k, v (k+1) = v k * (v k / 4)) (k : ℕ) :
    b (v 0) k = (v k : ℚ) / 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [hs k]
    exact b_step _ _ _ ih

lemma trajectory_growth (v : ℕ → ℕ) (hs : ∀ i, v (i+1) = v i * (v i / 4))
    (hn : 8 ≤ v 0) : (∀ i, 8+i ≤ v i) ∧ StrictMono v := by
  have grew (x : ℕ) (hx : 8 ≤ x) : x < x * (x / 4) := by
    have h := Nat.mul_le_mul_left x (show 2 ≤ x / 4 by omega)
    omega
  have hv (i : ℕ) : 8 + i ≤ v i := by
    induction i with
    | zero => exact hn
    | succ i ih =>
      have hi := grew (v i) (by omega)
      rw [hs]
      omega
  have hi : StrictMono v := strictMono_nat_of_lt_succ fun i => by
    rw [hs]
    exact grew _ (by have := hv i; omega)
  exact ⟨hv, hi⟩

/-- An exception cannot ever enter the even-numerator phase. -/
lemma exceptional_odd (n : ℕ) (hn : 8 ≤ n) (hnint : ¬ ∃ k : ℕ, (b n k).den = 1) :
    ∀ i : ℕ, ((fun x : ℕ => x * (x / 4))^[i] n) % 2 = 1 := by
  let v : ℕ → ℕ := fun i => (fun x : ℕ => x * (x / 4))^[i] n
  have hs (i : ℕ) : v (i+1) = v i * (v i / 4) := Function.iterate_succ_apply' _ _ _
  have hv := (trajectory_growth v hs hn).1
  have ha (i : ℕ) : v i % 4 ≠ 0 := by
    intro he
    apply hnint
    refine ⟨i, ?_⟩
    have hb : b n i = (v i : ℚ) / 4 := trajectory v hs i
    rw [hb]
    have h := (Rat.den_div_natCast_eq_one_iff (v i) 4 (by decide)).mpr
      (Nat.dvd_of_mod_eq_zero he)
    simpa using h
  have ho (i : ℕ) : v i % 2 = 1 := by
    by_contra hodd
    have he : v i % 2 = 0 := by omega
    have h := (even_lifetime (v i) (v i) he).mp (by
      intro j _
      have eq : (fun x : ℕ => x * (x / 4))^[j] (v i) = v (i+j) := by
        dsimp [v]
        rw [Nat.add_comm i j, Function.iterate_add_apply]
      rw [eq]
      exact ha _)
    have hlt : v i < 2^(v i+1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have hge := hv i
    have heq := h.eq_of_lt_of_lt hlt (by omega)
    omega
  exact ho

/-- Uniform square-root bound, even on translated intervals: any
interval of length 2 * 4^k contains at most 2^k exceptional starts. -/
theorem exception_bound (s : Finset ℕ) (a k : ℕ)
    (hs : ∀ x ∈ s, 8 ≤ x ∧ a ≤ x ∧ x < a + 2 * 4^k ∧ ¬ ∃ i, (b x i).den = 1) :
    s.card ≤ 2^k := by
  rw [← survivor_count k]
  apply Finset.card_le_card_of_injOn
    (fun x => (⟨x % 4^k, Nat.mod_lt _ (by positivity)⟩ : Fin (4^k)))
  · intro x hx
    obtain ⟨h8, -, -, hn⟩ := hs x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro i
    let f := fun m : ℕ => m * (m / 4)
    have hm : x % 4^k ≡ x [MOD 4^k] := Nat.mod_mod _ _
    have hh : f^[i.val] (x % 4^k) % 4 = f^[i.val] x % 4 :=
      prefix_stable hm i.val i.isLt
    have he : f^[i.val] x % 2 = 1 := exceptional_odd x h8 hn i.val
    change f^[i.val] (x % 4^k) % 2 = 1
    omega
  · intro x hx y hy heq
    have hm : x ≡ y [MOD 4^k] := congrArg Fin.val heq
    obtain ⟨h8, hl, hu, hn⟩ := hs x hx
    obtain ⟨h8', hl', hu', hn'⟩ := hs y hy
    have hm' := extra_bit k x y (fun i _ => exceptional_odd _ h8 hn i)
      (fun i _ => exceptional_odd _ h8' hn' i) hm
    exact le_antisymm (hm'.le_of_lt_add (by omega)) (hm'.symm.le_of_lt_add (by omega))

/-- The finite distribution stated directly for the rational recurrence. -/
theorem exact_distribution (k : ℕ) :
    2 * ((Finset.range (4^k)).filter (fun x =>
      ∀ i < k, (b x i).den ≠ 1)).card = (k+2) * 2^k := by
  have he (n i : ℕ) : (b n i).den = 1 ↔
      ((fun m : ℕ => m * (m / 4))^[i] n) % 4 = 0 := by
    let v : ℕ → ℕ := fun j => (fun x : ℕ => x * (x / 4))^[j] n
    have hs (j : ℕ) : v (j+1) = v j * (v j / 4) := Function.iterate_succ_apply' _ _ _
    have hb : b n i = (v i : ℚ) / 4 := trajectory v hs i
    rw [hb]
    simpa only [Nat.cast_ofNat, Nat.dvd_iff_mod_eq_zero] using
      Rat.den_div_natCast_eq_one_iff (v i) 4 (by decide)
  simp only [ne_eq, he]
  exact stopping_distribution k

/-- In particular neither edge estimate is an extra assumption beyond the
original problem: any trapped real number gives an actual counterexample. -/
theorem converse (solve : ∀ n : ℕ, 8 ≤ n → ∃ k : ℕ, (b n k).den = 1) : H1 ∧ H2 := by
  have empty (x : ℝ) (hx : 64 ≤ x) (a : ℕ → ℕ)
      (hw : ∀ k, (a k % 16 = 9 ∨ a k % 16 = 11) ∧
        (a k : ℝ) ^ 2 - 64 * x ^ (2 ^ (k+1)) ∈ Icc (8 : ℝ) 34) : False := by
    obtain ⟨v, hv, ho, hs, -⟩ := decode_window x hx a hw
    obtain ⟨k, hk⟩ := solve (v 0) hv
    rw [trajectory v hs k] at hk
    have h4 : 4 ∣ v k := (Rat.den_div_natCast_eq_one_iff (v k) 4 (by decide)).mp (by
      norm_num
      exact hk)
    have := ho k
    omega
  exact ⟨fun x hx a hw => (empty x hx a hw).elim, fun x hx a hw => (empty x hx a hw).elim⟩

lemma solve_from_edges (low : H1) (high : H2) :
    ∀ n : ℕ, 8 ≤ n → ∃ k : ℕ, (b n k).den = 1 := by
  intro n hn
  let v : ℕ → ℕ := fun i => (fun x : ℕ => x * (x / 4))^[i] n
  have hs (i : ℕ) : v (i+1) = v i * (v i / 4) := Function.iterate_succ_apply' _ _ _
  obtain ⟨hv, hi⟩ := trajectory_growth v hs hn
  by_contra hnint
  have ho : ∀ i, v i % 2 = 1 := exceptional_odd n hn hnint
  apply impossible_odd low high (fun k => v (512 + k))
  · exact fun k => hs (512 + k)
  · exact fun k => ho _
  · exact fun i j hij => hi (Nat.add_lt_add_left hij _)
  · intro i
    exact le_trans (by omega) (hv (512 + i))



/-- Even if exceptions exist, the map (x,y) ↦ x+2y is injective on
the square of the exceptional set. -/
theorem sum_rigidity (x y u v : ℕ)
    (hx : 8 ≤ x ∧ ¬ ∃ k, (b x k).den = 1)
    (hy : 8 ≤ y ∧ ¬ ∃ k, (b y k).den = 1)
    (hu : 8 ≤ u ∧ ¬ ∃ k, (b u k).den = 1)
    (hv : 8 ≤ v ∧ ¬ ∃ k, (b v k).den = 1)
    (he : x + 2*y = u + 2*v) : x = u ∧ y = v := by
  have hm := recover_left (x+u) x y u v
    (fun i _ => exceptional_odd _ hx.1 hx.2 i) (fun i _ => exceptional_odd _ hy.1 hy.2 i)
    (fun i _ => exceptional_odd _ hu.1 hu.2 i) (fun i _ => exceptional_odd _ hv.1 hv.2 i)
    (by rw [he])
  have hb : x+u < 4^(x+u) := Nat.lt_pow_self (by decide)
  have := hm.eq_of_lt_of_lt (by omega) (by omega)
  omega

/-- Every nonconstant three-term arithmetic progression above seven
contains a starting numerator whose trajectory reaches an integer. -/
theorem progression (x d : ℕ) (hx : 8 ≤ x) (hd : 0 < d) :
    (∃ k, (b x k).den = 1) ∨ (∃ k, (b (x+d) k).den = 1) ∨
      (∃ k, (b (x+2*d) k).den = 1) := by
  by_contra h
  rw [not_or, not_or] at h
  have he := sum_rigidity (x+2*d) x x (x+d) ⟨by omega, h.2.2⟩ ⟨hx, h.1⟩
    ⟨hx, h.1⟩ ⟨by omega, h.2.1⟩ (by omega)
  omega

/-- Truncated iteration. Reducing after every multiplication is exact
for d final base-four digits when k+d digits are retained initially. -/
theorem simulate (n k d : ℕ) :
    ((fun x : ℕ => (x * (x/4)) % (4^(k+d)))^[k] n) ≡
    ((fun x : ℕ => x * (x/4))^[k] n) [MOD 4^d] := by
  induction k generalizing d with
  | zero => exact Nat.ModEq.rfl
  | succ k ih =>
    rw [show k.succ + d = k + (d+1) by omega,
      Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine Nat.ModEq.trans ?_ (congr_step (ih (d+1)))
    apply Nat.ModEq.of_dvd (pow_dvd_pow 4 (show d ≤ k + (d+1) by omega))
    exact Nat.mod_mod _ _

lemma test_den (n k : ℕ) :
    (b n k).den = 1 ↔
      ((fun x : ℕ => (x * (x/4)) % (4^(k+1)))^[k] n) % 4 = 0 := by
  let v : ℕ → ℕ := fun i => (fun x : ℕ => x * (x/4))^[i] n
  have hs (i : ℕ) : v (i+1) = v i * (v i / 4) := Function.iterate_succ_apply' _ _ _
  have hb : b n k = (v k : ℚ) / 4 := trajectory v hs k
  have h : ((fun x : ℕ => (x * (x/4)) % (4^(k+1)))^[k] n) % 4 = v k % 4 :=
    simulate n k 1
  rw [hb, h]
  simpa only [Nat.cast_ofNat, Nat.dvd_iff_mod_eq_zero] using
    Rat.den_div_natCast_eq_one_iff (v k) 4 (by decide)

lemma persists (n i j : ℕ) (hij : i ≤ j) (hi : (b n i).den = 1) :
    (b n j).den = 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact hi
  | succ j _ ih =>
    have hz := (Rat.den_eq_one_iff _).mp ih
    rw [b, ← hz, ← Int.cast_mul, Rat.den_intCast]

/-- A sufficient test for a uniform stopping-time bound in a finite
box. Once the candidate bound is at least 2K-2, only the surviving odd
words of length K and the slow representatives of shorter words need
to be checked. The search itself is not assumed to be a proof. -/
theorem finite_test (K T : ℕ) (ht : 2*K ≤ T+2)
    (check : ∀ n : ℕ, 8 ≤ n → n < 4^K →
      ((∀ i < K, ((fun m : ℕ => m * (m / 4))^[i] n) % 2 = 1) ∨
        ∃ j < K, (∀ i < j, ((fun m : ℕ => m * (m / 4))^[i] n) % 2 = 1) ∧
          ((fun m : ℕ => m * (m / 4))^[j] n) ≡ 6 [MOD 4^(K-j)]) →
      (b n T).den = 1) :
    ∀ n : ℕ, 8 ≤ n → n < 4^K → (b n T).den = 1 := by
  intro n hn hb
  let f := fun m : ℕ => m * (m / 4)
  let v := fun i : ℕ => f^[i] n
  by_contra bad
  apply bad
  apply check n hn hb
  by_cases hall : ∀ i < K, v i % 2 = 1
  · exact Or.inl hall
  push Not at hall
  obtain ⟨l, hl, hl'⟩ := hall
  have hex : ∃ j, v j % 2 ≠ 1 := ⟨l, hl'⟩
  let j := Nat.find hex
  have hj : j < K := (Nat.find_min' hex hl').trans_lt hl
  have he : v j % 2 ≠ 1 := Nat.find_spec hex
  refine Or.inr ⟨j, hj, fun i hi => not_not.mp (Nat.find_min hex hi), ?_⟩
  have hp : (4 : ℕ)^(K-j) = 2^(2*(K-j)-1+1) := by
    rw [show 2*(K-j)-1+1 = 2*(K-j) by omega, pow_mul]
    rfl
  rw [hp]
  apply (even_lifetime (v j) _ (by omega)).mp
  intro i hi hint
  have hstep : v (j+i) % 4 = 0 := by
    dsimp only [v]
    rw [Nat.add_comm j i, Function.iterate_add_apply]
    exact hint
  have hv : b n (j+i) = (v (j+i) : ℚ) / 4 :=
    trajectory v (fun _ => Function.iterate_succ_apply' _ _ _) _
  apply bad
  apply persists n (j+i) T (by omega)
  rw [hv]
  simpa using (Rat.den_div_natCast_eq_one_iff (v (j+i)) 4 (by decide)).mpr
    (Nat.dvd_of_mod_eq_zero hstep)

/-- Only the last two modular states are needed to certify a first hit. -/
theorem certify_hit (n i : ℕ)
    (ht : ((fun x : ℕ => (x * (x/4)) % (4^(i+1+1)))^[i+1] n) % 4 = 0)
    (he : ((fun x : ℕ => (x * (x/4)) % (4^(i+1)))^[i] n) % 4 ≠ 0) :
    IsLeast {j : ℕ | (b n j).den = 1} (i+1) := by
  refine ⟨(test_den _ _).mpr ht, ?_⟩
  intro j hj
  by_contra! h
  exact he ((test_den _ _).mp (persists n j i (by omega) hj))

/-- Two distinct 64-bit numerators with first integer at index 69.
These are individual witnesses, with no upper bound assumed. -/
theorem long_wait :
    IsLeast {k : ℕ | (b 1766208354927188911 k).den = 1} 69 ∧
    IsLeast {k : ℕ | (b 11568279565873346861 k).den = 1} 69 :=
  ⟨certify_hit 1766208354927188911 68 (by decide) (by decide),
   certify_hit 11568279565873346861 68 (by decide) (by decide)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087665.main :=
  solve_from_edges

end OMA.R_oeis_a087665_R3
