import OMAReductions.R_oeis_a208246_R1

-- Step oeis-a208246.R1.H1: hypothesis H1 of reduction oeis-a208246.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 8 < n → n ≤ 3000 → ∃ p q : ℕ, (p.Prime ∨ IsPractical p) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = p + q
-- For each n a witness q is given (q - 4, q, q + 4 practical) and p = n - q, prime when possible and otherwise practical.
-- Practicality is certified by the ascending divisor list d1 < d2 < ... with d_{i+1} ≤ 1 + (d1 + ... + di)
-- (adapted from our oeis-a210452.R1.H1 step, submitted, not yet on main); the divisor list is computed from the divisors
-- up to sqrt and checked complete. Primality of p is by trial division. Heavy checks sit in `PLift` defs so they
-- elaborate one at a time (trick from @Genbox's proofs/OeisA111291.colton_conjecture.R1.H1.lean).

namespace OMA.A208246H1

open OMA.S_oeis_a208246

/-- Strictly increasing from `p`, and each entry at most one more than the running sum `acc`. -/
def cmp : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | p, acc, d :: ds => decide (p < d) && decide (d ≤ acc + 1) && cmp d (acc + d) ds

theorem cmp_lt : ∀ (D : List ℕ) (p acc : ℕ), cmp p acc D = true → (∀ x ∈ D, p < x) ∧ D.Nodup
  | [], _, _, _ => by simp
  | d :: ds, p, acc, h => by
    simp only [cmp, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, _⟩, h3⟩ := h
    obtain ⟨ih1, ih2⟩ := cmp_lt ds d (acc + d) h3
    refine ⟨?_, List.nodup_cons.mpr ⟨fun hm => (ih1 d hm).false, ih2⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h1
    · exact lt_trans h1 (ih1 x hx)

theorem cmp_rep : ∀ (D : List ℕ) (p acc : ℕ), cmp p acc D = true →
    ∀ k ≤ acc + D.sum, ∃ S : List ℕ, S.Sublist D ∧ ∃ j ≤ acc, k = j + S.sum
  | [], _, acc, _, k, hk => ⟨[], List.Sublist.slnil, k, by simpa using hk, by simp⟩
  | d :: ds, p, acc, h, k, hk => by
    simp only [cmp, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨_, h2⟩, h3⟩ := h
    obtain ⟨S, hS, j, hj, hk'⟩ := cmp_rep ds d (acc + d) h3 k (by simp [List.sum_cons] at hk; omega)
    by_cases hja : j ≤ acc
    · exact ⟨S, hS.cons d, j, hja, hk'⟩
    · exact ⟨d :: S, hS.cons_cons d, j - d, by omega, by simp [List.sum_cons]; omega⟩

/-- Certificate that `M` is practical: `D` is the ascending divisor list, checked complete given `M < (s+1)²`. -/
def pracC (M s : ℕ) (D : List ℕ) : Bool :=
  decide (0 < M) && decide (M < (s + 1) * (s + 1)) && D.all (fun d => M % d == 0) &&
    (List.range (s + 1)).all (fun x => x == 0 || M % x != 0 || (D.contains x && D.contains (M / x))) && cmp 0 0 D

theorem pracC_sound (M s : ℕ) (D : List ℕ) (h : pracC M s D = true) : IsPractical M := by
  unfold pracC at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hM, hs⟩, hdiv⟩, hcov⟩, hc⟩ := h
  have hnd := (cmp_lt D 0 0 hc).2
  have hdivs : M.divisors = D.toFinset := by
    ext x
    rw [Nat.mem_divisors, List.mem_toFinset]
    constructor
    · rintro ⟨hx, -⟩
      have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hM
      obtain ⟨e, he⟩ := hx
      have he0 : 0 < e := by rcases Nat.eq_zero_or_pos e with h0 | h0 <;> [simp [h0] at he; exact h0] <;> omega
      by_cases hxx : x * x ≤ M
      · have hxs : x < s + 1 := by
          by_contra hc'
          have : (s + 1) * (s + 1) ≤ x * x := Nat.mul_le_mul (by omega) (by omega)
          omega
        rcases hcov x hxs with (h0 | h0) | h0
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd ⟨e, he⟩) h0
        · exact h0.1
      · have hex : e < x := by
          by_contra hc'
          have : x * x ≤ x * e := Nat.mul_le_mul_left x (by omega)
          omega
        have hes : e < s + 1 := by
          by_contra hc'
          have h1 : (s + 1) * (s + 1) ≤ e * e := Nat.mul_le_mul (by omega) (by omega)
          have h2 : e * e ≤ x * e := Nat.mul_le_mul_right e hex.le
          rw [Nat.mul_comm x e] at h2
          rw [Nat.mul_comm x e] at he
          omega
        rcases hcov e hes with (h0 | h0) | h0
        · omega
        · exact absurd (Nat.mod_eq_zero_of_dvd ⟨x, by rw [he, Nat.mul_comm]⟩) h0
        · have : M / e = x := by rw [he, Nat.mul_comm]; exact Nat.mul_div_cancel_left x he0
          rw [← this]; exact h0.2
    · intro hx
      exact ⟨Nat.dvd_of_mod_eq_zero (hdiv x hx), by omega⟩
  refine ⟨hM, fun k hk => ?_⟩
  rw [ArithmeticFunction.sigma_one_apply, hdivs, List.sum_toFinset _ hnd] at hk
  obtain ⟨S, hS, j, hj, hkS⟩ := cmp_rep D 0 0 hc k (by simpa using hk)
  refine ⟨S.toFinset, ?_, ?_⟩
  · intro x hx
    rw [hdivs, List.mem_toFinset]
    exact hS.subset (List.mem_toFinset.mp hx)
  · rw [List.sum_toFinset _ (hS.nodup hnd)]
    simp only [List.map_id']
    omega

/-- The divisors of `M` that are at most `s`, in ascending order. -/
def small (M s : ℕ) : List ℕ := (List.range (s + 1)).filter (fun x => x != 0 && M % x == 0)

/-- The divisors of `M` in ascending order, from the divisors up to `s` and their cofactors. -/
def divL (M s : ℕ) : List ℕ := small M s ++ (((small M s).reverse.filter (fun x => x * x != M)).map (M / ·))

/-- Practicality test for `M` via `pracC` with `s = √M`. -/
def pracB (M : ℕ) : Bool := pracC M M.sqrt (divL M M.sqrt)

theorem pracB_sound (M : ℕ) (h : pracB M = true) : IsPractical M := pracC_sound _ _ _ h

/-- The primes below 56. -/
def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

theorem L_cover : (List.range 56).all (fun m => decide (m < 2) || L.any fun q => m % q == 0) = true := by decide +kernel

theorem L_cover' (m : ℕ) (h2 : 2 ≤ m) (h : m < 56) : ∃ q ∈ L, q ∣ m := by
  have := List.all_eq_true.mp L_cover m (List.mem_range.mpr h)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at this
  rcases this with h' | ⟨q, hq, hm⟩
  · omega
  · exact ⟨q, hq, Nat.dvd_of_mod_eq_zero hm⟩

/-- Trial division by the primes below 56, valid below 3136. -/
def primeB (p : ℕ) : Bool := decide (2 ≤ p) && decide (p < 3136) && L.all fun q => decide (p < q * q) || p % q != 0

theorem primeB_sound (p : ℕ) (h : primeB p = true) : p.Prime := by
  unfold primeB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  obtain ⟨⟨h2, hlt⟩, hm⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨h2, fun m hm2 hms hd => ?_⟩
  have hmm : m * m ≤ p := Nat.le_sqrt.mp hms
  have hm56 : m < 56 := by nlinarith
  obtain ⟨q, hqL, hqm⟩ := L_cover' m hm2 hm56
  have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqm
  rcases hm q hqL with h | h
  · have : q * q ≤ m * m := Nat.mul_le_mul hqle hqle
    omega
  · exact h (Nat.mod_eq_zero_of_dvd (hqm.trans hd))

/-- `q` is a witness for `n`: `n - q` is prime or practical, `q - 4`, `q`, `q + 4` are practical, and `n = (n - q) + q`. -/
def P (n q : ℕ) : Prop :=
  ((n - q).Prime ∨ IsPractical (n - q)) ∧ IsPractical (q - 4) ∧ IsPractical q ∧ IsPractical (q + 4) ∧ n = (n - q) + q

/-- Checkable form of `P n q`. -/
def goodW (n q : ℕ) : Bool :=
  decide (q ≤ n) && (primeB (n - q) || pracB (n - q)) && pracB (q - 4) && pracB q && pracB (q + 4)

theorem goodW_sound (n q : ℕ) (h : goodW n q = true) : P n q := by
  unfold goodW at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h2.imp (primeB_sound _) (pracB_sound _), pracB_sound _ h3, pracB_sound _ h4, pracB_sound _ h5, by omega⟩

/-- Witnesses `qs` for `n, n+1, ...`. -/
def goodL : ℕ → List ℕ → Bool
  | _, [] => true
  | n, q :: qs => goodW n q && goodL (n + 1) qs

theorem goodL_sound : ∀ (qs : List ℕ) (a : ℕ), goodL a qs = true → ∀ n, a ≤ n → n < a + qs.length → ∃ q, P n q
  | [], _, _, n, h1, h2 => by simp at h2; omega
  | q :: qs, a, h, n, h1, h2 => by
    simp only [goodL, Bool.and_eq_true] at h
    by_cases hn : n = a
    · exact ⟨q, hn ▸ goodW_sound a q h.1⟩
    · exact goodL_sound qs (a + 1) h.2 n (by omega) (by simp at h2; omega)

def W0 : List ℕ :=
  [8, 8, 8, 8, 8, 12, 8, 8, 12, 16, 8, 8, 8, 20, 12, 8, 8, 24, 8, 8, 12, 28, 8, 8, 16, 32, 12, 8, 8, 36,
  8, 8, 12, 12, 12, 8, 8, 16, 16, 8, 8, 8, 8, 12, 12, 12, 8, 8, 16, 16, 12, 12, 8, 60, 16, 8, 12, 12, 8, 8,
  8, 16, 12, 8, 12, 8, 8, 12, 16, 12, 8, 8, 8, 16, 12, 12, 12, 84, 8, 8, 16, 12, 8, 8, 20, 16, 12, 8, 8, 8,
  16, 12, 12, 100, 20, 8, 8, 104, 24, 8, 8, 108, 8, 8, 12, 24, 8, 8, 8, 28, 12, 8, 8, 32, 16, 12, 12, 36, 20, 8,
  16, 100, 24, 12, 20, 8, 8, 8, 24, 12, 8, 8, 28, 16, 12, 12, 8, 20, 8, 8, 12, 24, 12, 8, 16, 28, 16, 12, 8, 8,
  8, 16, 12, 12, 12, 8, 8, 16, 16, 8, 12, 8, 8, 12, 16, 12, 8, 8, 20, 16, 12, 12, 8, 20, 16, 8, 12, 24, 8, 8,
  8, 28, 12, 12, 12, 32, 16, 16, 16, 196, 8, 8, 8, 200, 12, 8, 8, 204, 8, 8]

def c0 : PLift (goodL 9 W0 = true) := ⟨by decide +kernel⟩

def W1 : List ℕ :=
  [12, 12, 12, 8, 16, 16, 16, 8, 20, 8, 8, 12, 24, 220, 12, 8, 28, 224, 16, 8, 32, 20, 8, 8, 36, 24, 8, 8, 8, 28,
  12, 12, 8, 8, 16, 16, 12, 12, 8, 8, 8, 16, 12, 12, 12, 20, 16, 16, 16, 256, 8, 8, 20, 260, 12, 8, 8, 32, 16, 8,
  12, 36, 8, 8, 16, 196, 12, 12, 8, 276, 8, 8, 12, 12, 12, 8, 8, 16, 16, 8, 8, 20, 8, 12, 12, 24, 12, 8, 16, 28,
  16, 12, 8, 8, 20, 16, 12, 304, 24, 8, 16, 308, 28, 8, 20, 8, 8, 8, 24, 12, 8, 8, 8, 16, 12, 12, 8, 20, 16, 8,
  12, 24, 20, 8, 16, 28, 24, 12, 20, 8, 8, 16, 24, 12, 12, 8, 8, 16, 16, 8, 12, 8, 20, 12, 16, 12, 8, 8, 8, 16,
  12, 8, 8, 20, 16, 12, 12, 364, 8, 8, 16, 28, 12, 8, 20, 32, 8, 8, 24, 36, 12, 12, 8, 220, 16, 16, 12, 8, 8, 8,
  16, 12, 8, 8, 20, 16, 12, 12, 8, 396, 16, 8, 12, 12, 20, 8, 8, 16, 24, 8]

def c1 : PLift (goodL 209 W1 = true) := ⟨by decide +kernel⟩

def W2 : List ℕ :=
  [8, 20, 28, 12, 12, 24, 32, 8, 8, 28, 36, 12, 12, 8, 196, 8, 16, 12, 8, 8, 8, 16, 12, 12, 12, 20, 16, 16, 16, 24,
  8, 8, 8, 28, 12, 12, 12, 32, 8, 8, 16, 36, 8, 12, 20, 220, 12, 8, 8, 8, 16, 12, 12, 460, 20, 8, 8, 464, 24, 8,
  8, 8, 8, 8, 12, 12, 8, 8, 16, 16, 12, 12, 20, 20, 16, 8, 24, 24, 8, 8, 28, 28, 12, 12, 32, 8, 8, 16, 36, 12,
  8, 20, 100, 500, 12, 8, 84, 20, 8, 8, 60, 24, 8, 8, 104, 28, 12, 12, 8, 8, 16, 8, 12, 12, 20, 12, 16, 16, 24, 8,
  8, 8, 8, 12, 12, 12, 12, 8, 16, 16, 16, 8, 20, 20, 20, 12, 24, 24, 24, 8, 8, 28, 28, 8, 12, 8, 8, 12, 16, 12,
  12, 8, 20, 16, 16, 12, 8, 8, 20, 8, 12, 12, 8, 12, 16, 16, 12, 16, 8, 8, 8, 20, 12, 12, 12, 8, 8, 16, 16, 8,
  12, 20, 20, 12, 16, 24, 8, 8, 20, 28, 12, 12, 8, 8, 16, 16, 12, 12, 8, 8]

def c2 : PLift (goodL 409 W2 = true) := ⟨by decide +kernel⟩

def W3 : List ℕ :=
  [8, 16, 12, 12, 12, 612, 8, 8, 16, 616, 12, 8, 8, 620, 16, 8, 8, 32, 8, 8, 12, 36, 12, 8, 16, 220, 16, 12, 20, 8,
  8, 16, 24, 12, 12, 20, 28, 644, 16, 8, 8, 20, 8, 8, 12, 24, 8, 8, 16, 28, 12, 12, 8, 32, 16, 16, 12, 36, 8, 8,
  8, 100, 12, 12, 12, 8, 16, 16, 16, 12, 20, 8, 8, 16, 24, 12, 8, 20, 28, 8, 12, 24, 8, 8, 16, 28, 12, 12, 20, 8,
  8, 16, 24, 700, 12, 8, 28, 16, 16, 8, 8, 8, 20, 8, 12, 12, 24, 12, 8, 16, 28, 16, 12, 8, 32, 20, 16, 12, 8, 8,
  20, 16, 12, 12, 24, 8, 8, 8, 28, 12, 12, 12, 8, 740, 16, 8, 12, 20, 8, 8, 16, 24, 8, 8, 20, 28, 12, 12, 24, 8,
  8, 16, 28, 12, 12, 8, 8, 16, 16, 8, 8, 20, 20, 12, 12, 24, 24, 8, 8, 28, 28, 12, 8, 32, 32, 16, 12, 36, 36, 8,
  16, 100, 100, 8, 20, 104, 8, 12, 24, 84, 12, 8, 28, 100, 16, 12, 8, 8, 20, 8]

def c3 : PLift (goodL 609 W3 = true) := ⟨by decide +kernel⟩

def W4 : List ℕ :=
  [12, 12, 24, 12, 16, 16, 28, 16, 8, 816, 8, 8, 12, 12, 12, 8, 16, 16, 16, 8, 8, 20, 8, 12, 12, 24, 8, 8, 8, 28,
  12, 8, 12, 32, 16, 12, 16, 36, 8, 8, 20, 100, 12, 12, 24, 104, 16, 16, 28, 60, 20, 20, 8, 196, 24, 24, 8, 864, 8, 8,
  12, 12, 8, 8, 16, 16, 12, 8, 20, 8, 16, 12, 24, 12, 20, 16, 8, 16, 24, 8, 8, 8, 8, 12, 12, 12, 8, 8, 16, 16,
  12, 12, 20, 20, 16, 8, 24, 24, 20, 8, 28, 28, 24, 12, 32, 32, 8, 16, 36, 36, 8, 8, 100, 196, 12, 12, 104, 924, 8, 8,
  100, 12, 12, 8, 104, 16, 16, 8, 8, 8, 20, 12, 12, 12, 24, 8, 8, 16, 28, 12, 8, 20, 32, 16, 12, 24, 8, 20, 16, 28,
  12, 8, 8, 32, 16, 12, 12, 36, 20, 8, 16, 100, 24, 12, 20, 8, 8, 8, 24, 12, 8, 8, 28, 16, 12, 12, 8, 20, 16, 8,
  12, 24, 8, 8, 16, 28, 12, 12, 20, 8, 8, 8, 24, 12, 12, 12, 8, 16, 16, 8]

def c4 : PLift (goodL 809 W4 = true) := ⟨by decide +kernel⟩

def W5 : List ℕ :=
  [12, 20, 20, 12, 16, 24, 24, 8, 8, 28, 28, 12, 8, 8, 32, 16, 12, 12, 8, 8, 8, 16, 12, 8, 12, 8, 16, 12, 16, 1036,
  8, 8, 8, 1040, 12, 8, 12, 20, 8, 8, 16, 24, 12, 8, 20, 28, 16, 12, 8, 8, 8, 16, 12, 12, 12, 8, 16, 16, 16, 12,
  8, 20, 8, 8, 12, 24, 12, 12, 8, 28, 16, 16, 12, 32, 20, 20, 16, 36, 24, 8, 20, 100, 28, 12, 24, 104, 8, 8, 28, 84,
  8, 8, 8, 220, 12, 12, 8, 224, 16, 8, 12, 60, 8, 8, 16, 100, 12, 12, 8, 8, 16, 16, 12, 12, 20, 8, 8, 16, 24, 8,
  12, 8, 8, 12, 16, 12, 12, 8, 8, 16, 16, 12, 12, 8, 20, 16, 16, 1144, 24, 8, 20, 1148, 28, 8, 24, 20, 32, 8, 28, 24,
  8, 8, 8, 28, 12, 12, 12, 32, 16, 8, 16, 36, 8, 12, 20, 256, 12, 16, 24, 8, 8, 20, 28, 12, 12, 8, 32, 16, 16, 12,
  8, 20, 20, 8, 12, 24, 8, 8, 16, 28, 12, 12, 8, 32, 16, 16, 12, 36, 20, 8]

def c5 : PLift (goodL 1009 W5 = true) := ⟨by decide +kernel⟩

def W6 : List ℕ :=
  [8, 100, 24, 8, 12, 104, 28, 12, 16, 84, 32, 16, 8, 100, 36, 8, 8, 8, 104, 12, 12, 12, 8, 8, 16, 16, 12, 12, 8, 8,
  8, 8, 12, 12, 12, 12, 8, 16, 16, 8, 12, 8, 20, 12, 16, 12, 24, 8, 8, 16, 28, 12, 12, 8, 32, 16, 16, 12, 8, 8,
  20, 16, 12, 12, 24, 20, 16, 16, 28, 24, 20, 8, 32, 28, 24, 12, 8, 32, 8, 8, 12, 36, 8, 12, 16, 304, 12, 8, 8, 8,
  8, 12, 12, 12, 12, 8, 8, 16, 16, 8, 8, 8, 8, 12, 12, 12, 8, 16, 16, 1316, 12, 8, 20, 20, 16, 8, 24, 24, 8, 8,
  8, 28, 12, 12, 12, 8, 8, 16, 16, 12, 12, 8, 20, 16, 16, 12, 24, 20, 20, 16, 28, 24, 24, 8, 32, 28, 28, 12, 36, 8,
  32, 8, 60, 12, 36, 12, 256, 16, 60, 8, 8, 20, 200, 12, 12, 1372, 8, 8, 16, 1376, 12, 8, 8, 32, 16, 8, 12, 36, 20, 8,
  8, 100, 24, 12, 12, 8, 28, 16, 16, 12, 32, 8, 20, 16, 36, 12, 24, 1404, 8, 8]

def c6 : PLift (goodL 1209 W6 = true) := ⟨by decide +kernel⟩

def W7 : List ℕ :=
  [28, 24, 12, 8, 32, 28, 16, 8, 8, 8, 20, 12, 12, 12, 24, 8, 16, 16, 28, 12, 20, 20, 8, 16, 24, 24, 8, 8, 8, 28,
  12, 12, 8, 32, 16, 16, 12, 36, 8, 8, 16, 100, 12, 12, 20, 104, 8, 16, 24, 108, 8, 8, 8, 220, 12, 8, 12, 8, 8, 12,
  16, 12, 12, 8, 20, 16, 16, 12, 24, 1476, 8, 8, 28, 1480, 12, 8, 32, 1484, 16, 8, 8, 8, 8, 8, 12, 12, 8, 8, 8, 16,
  12, 12, 8, 1500, 16, 8, 12, 24, 8, 8, 16, 28, 12, 8, 20, 32, 16, 12, 24, 36, 8, 8, 28, 196, 12, 12, 32, 8, 16, 8,
  36, 12, 8, 12, 100, 16, 12, 16, 84, 8, 8, 20, 60, 12, 12, 8, 224, 16, 16, 8, 60, 20, 8, 12, 60, 24, 12, 8, 8, 28,
  16, 12, 8, 8, 20, 16, 12, 12, 8, 8, 16, 16, 12, 12, 20, 8, 8, 8, 24, 12, 8, 12, 28, 16, 12, 16, 32, 20, 8, 20,
  36, 24, 8, 8, 100, 28, 12, 12, 104, 8, 16, 16, 108, 12, 20, 8, 8, 16, 24, 8]

def c7 : PLift (goodL 1409 W7 = true) := ⟨by decide +kernel⟩

def W8 : List ℕ :=
  [8, 20, 28, 12, 12, 24, 8, 16, 8, 28, 12, 20, 8, 32, 16, 24, 12, 36, 8, 8, 8, 100, 12, 8, 12, 104, 8, 12, 16, 84,
  12, 8, 20, 256, 16, 12, 8, 8, 20, 8, 12, 12, 24, 12, 16, 16, 28, 16, 20, 8, 32, 20, 24, 12, 36, 8, 8, 16, 60, 12,
  12, 20, 8, 8, 16, 24, 8, 12, 8, 28, 12, 8, 12, 8, 16, 12, 16, 12, 20, 8, 20, 16, 24, 12, 24, 20, 28, 16, 28, 1696,
  32, 8, 8, 28, 36, 8, 8, 32, 8, 8, 12, 36, 12, 12, 16, 196, 16, 16, 8, 8, 20, 20, 12, 12, 24, 8, 16, 16, 28, 8,
  8, 8, 8, 12, 12, 12, 12, 8, 16, 16, 16, 12, 8, 20, 20, 8, 12, 24, 24, 8, 8, 28, 28, 12, 12, 32, 8, 16, 16, 36,
  12, 20, 8, 196, 16, 24, 12, 1764, 8, 8, 16, 60, 12, 8, 20, 100, 16, 8, 24, 8, 20, 12, 28, 12, 24, 8, 8, 16, 28, 12,
  12, 8, 8, 16, 16, 12, 8, 20, 8, 16, 12, 8, 12, 8, 16, 12, 16, 12, 20, 8]

def c8 : PLift (goodL 1609 W8 = true) := ⟨by decide +kernel⟩

def W9 : List ℕ :=
  [8, 16, 24, 12, 12, 8, 28, 16, 16, 12, 8, 20, 20, 16, 12, 24, 24, 20, 16, 8, 28, 24, 8, 8, 32, 28, 12, 12, 36, 8,
  8, 16, 100, 12, 12, 8, 104, 16, 16, 8, 60, 20, 20, 12, 100, 24, 8, 8, 104, 28, 12, 12, 60, 32, 16, 8, 196, 36, 20, 8,
  8, 100, 24, 12, 12, 104, 8, 16, 16, 84, 8, 8, 8, 100, 12, 12, 8, 104, 8, 8, 12, 60, 12, 12, 16, 100, 16, 8, 8, 8,
  20, 12, 12, 12, 24, 16, 16, 1904, 28, 8, 8, 20, 32, 8, 12, 24, 8, 8, 16, 28, 12, 12, 8, 8, 16, 16, 12, 12, 20, 8,
  16, 16, 24, 12, 20, 20, 28, 16, 24, 24, 8, 8, 8, 28, 12, 8, 12, 32, 16, 12, 16, 36, 20, 8, 20, 304, 24, 12, 8, 8,
  8, 8, 12, 12, 12, 12, 16, 16, 16, 8, 20, 20, 20, 12, 24, 24, 24, 8, 28, 28, 28, 12, 8, 1980, 32, 8, 12, 12, 8, 8,
  16, 16, 12, 8, 20, 20, 8, 12, 24, 24, 12, 16, 8, 28, 16, 20, 8, 8, 8, 8]

def c9 : PLift (goodL 1809 W9 = true) := ⟨by decide +kernel⟩

def W10 : List ℕ :=
  [12, 12, 8, 12, 16, 16, 12, 16, 20, 8, 8, 20, 24, 12, 12, 8, 8, 16, 16, 12, 12, 20, 20, 8, 16, 24, 8, 8, 8, 28,
  12, 12, 12, 32, 16, 16, 16, 36, 8, 8, 20, 100, 12, 12, 24, 8, 16, 8, 28, 12, 20, 8, 8, 16, 24, 12, 12, 8, 28, 16,
  16, 12, 8, 8, 20, 16, 12, 12, 8, 8, 16, 8, 12, 12, 20, 12, 16, 16, 24, 8, 8, 20, 8, 12, 12, 24, 8, 8, 8, 28,
  12, 12, 12, 32, 16, 16, 16, 36, 8, 8, 20, 100, 12, 12, 24, 8, 16, 16, 28, 12, 8, 8, 8, 16, 12, 12, 12, 2124, 16, 8,
  16, 24, 20, 8, 20, 28, 24, 8, 8, 8, 8, 12, 12, 12, 12, 16, 8, 16, 16, 20, 8, 8, 8, 24, 12, 12, 12, 28, 16, 16,
  16, 32, 8, 20, 20, 8, 12, 24, 24, 8, 8, 28, 28, 12, 12, 32, 32, 16, 16, 36, 36, 20, 20, 460, 84, 8, 24, 8, 8, 12,
  28, 12, 12, 8, 32, 16, 16, 12, 36, 8, 20, 16, 60, 12, 24, 8, 256, 16, 28, 8]

def c10 : PLift (goodL 2009 W10 = true) := ⟨by decide +kernel⟩

def W11 : List ℕ :=
  [260, 20, 8, 12, 60, 24, 8, 8, 104, 28, 12, 12, 8, 8, 16, 16, 12, 12, 20, 8, 8, 16, 24, 12, 12, 8, 28, 16, 16, 12,
  32, 8, 20, 16, 36, 12, 8, 20, 8, 8, 12, 24, 8, 8, 16, 28, 12, 12, 20, 8, 8, 16, 24, 12, 12, 8, 28, 16, 16, 12,
  32, 8, 20, 16, 36, 12, 8, 8, 8, 16, 12, 12, 8, 20, 16, 16, 12, 24, 20, 8, 8, 28, 24, 12, 12, 32, 8, 8, 16, 36,
  12, 12, 8, 2300, 16, 8, 8, 200, 20, 8, 12, 60, 24, 8, 16, 100, 28, 12, 8, 8, 8, 16, 12, 12, 12, 20, 16, 16, 16, 8,
  20, 8, 20, 12, 24, 12, 24, 16, 28, 16, 28, 20, 8, 20, 32, 24, 12, 24, 8, 8, 8, 28, 12, 12, 12, 32, 8, 16, 16, 36,
  8, 8, 20, 100, 12, 12, 8, 104, 16, 8, 12, 60, 20, 12, 16, 196, 24, 8, 20, 200, 8, 12, 24, 60, 12, 8, 8, 196, 16, 8,
  8, 200, 8, 12, 12, 84, 12, 16, 8, 220, 16, 8, 8, 8, 20, 12, 12, 12, 8, 8]

def c11 : PLift (goodL 2209 W11 = true) := ⟨by decide +kernel⟩

def W12 : List ℕ :=
  [16, 16, 12, 12, 20, 20, 16, 8, 24, 24, 8, 8, 28, 28, 12, 12, 8, 8, 16, 8, 12, 12, 8, 12, 16, 16, 12, 16, 20, 2436,
  16, 8, 24, 12, 20, 8, 8, 16, 24, 8, 8, 8, 28, 12, 12, 12, 8, 8, 16, 16, 12, 12, 20, 20, 16, 16, 24, 24, 8, 8,
  28, 28, 12, 8, 32, 32, 8, 12, 36, 36, 12, 16, 8, 220, 16, 20, 8, 8, 20, 8, 12, 12, 24, 8, 16, 16, 28, 12, 20, 20,
  32, 16, 24, 24, 36, 8, 28, 28, 60, 8, 32, 32, 8, 12, 36, 36, 12, 8, 100, 100, 16, 12, 84, 104, 20, 16, 84, 84, 24, 8,
  8, 100, 28, 12, 12, 104, 32, 16, 16, 60, 8, 20, 20, 100, 12, 24, 24, 8, 8, 28, 28, 2548, 8, 8, 32, 2552, 12, 8, 8, 2556,
  8, 8, 12, 12, 12, 8, 8, 16, 16, 8, 12, 8, 20, 12, 16, 12, 24, 16, 20, 16, 28, 20, 24, 8, 32, 8, 28, 12, 8, 8,
  32, 16, 12, 12, 36, 20, 16, 16, 204, 24, 8, 8, 8, 28, 12, 12, 12, 32, 16, 8]

def c12 : PLift (goodL 2409 W12 = true) := ⟨by decide +kernel⟩

def W13 : List ℕ :=
  [16, 36, 20, 8, 20, 196, 24, 12, 8, 8, 28, 16, 12, 12, 32, 20, 8, 16, 36, 24, 8, 2628, 100, 8, 12, 24, 84, 8, 16, 28,
  60, 8, 8, 32, 100, 12, 12, 36, 104, 8, 16, 100, 60, 12, 20, 8, 8, 16, 24, 12, 12, 8, 28, 16, 16, 12, 8, 20, 8, 8,
  12, 24, 8, 8, 16, 28, 12, 12, 20, 32, 8, 16, 24, 36, 12, 20, 8, 256, 16, 8, 12, 260, 8, 12, 16, 84, 8, 8, 8, 220,
  12, 12, 8, 224, 16, 16, 12, 60, 8, 8, 16, 100, 12, 8, 20, 8, 8, 12, 24, 12, 8, 16, 8, 16, 12, 20, 12, 20, 8, 8,
  16, 24, 12, 12, 20, 28, 16, 8, 8, 8, 8, 12, 12, 12, 12, 8, 16, 16, 16, 12, 8, 20, 20, 8, 12, 24, 24, 12, 8, 28,
  28, 8, 8, 8, 32, 12, 12, 12, 36, 8, 16, 16, 60, 12, 20, 20, 8, 16, 24, 24, 12, 8, 28, 28, 16, 12, 8, 32, 20, 16,
  12, 36, 24, 8, 16, 220, 28, 12, 8, 8, 8, 16, 12, 12, 12, 20, 8, 16, 16, 8]

def c13 : PLift (goodL 2609 W13 = true) := ⟨by decide +kernel⟩

def W14 : List ℕ :=
  [8, 20, 8, 12, 12, 24, 12, 8, 16, 28, 16, 12, 20, 8, 20, 8, 24, 12, 8, 8, 28, 16, 12, 12, 32, 20, 16, 16, 36, 24,
  20, 8, 8, 28, 24, 12, 8, 8, 28, 8, 12, 12, 8, 8, 16, 16, 12, 12, 20, 8, 8, 16, 24, 12, 12, 8, 8, 16, 16, 8,
  8, 8, 20, 12, 12, 12, 24, 16, 16, 16, 28, 20, 20, 20, 32, 24, 24, 24, 8, 8, 28, 28, 12, 12, 32, 8, 8, 16, 36, 12,
  12, 20, 100, 16, 16, 24, 8, 8, 20, 8, 12, 12, 8, 8, 16, 16, 12, 12, 8, 2916, 16, 8, 12, 24, 20, 8, 8, 28, 24, 8,
  12, 32, 28, 12, 16, 36, 8, 8, 20, 100, 12, 12, 24, 104, 16, 16, 28, 60, 8, 8, 32, 100, 12, 8, 36, 104, 16, 12, 60, 60,
  20, 8, 8, 100, 24, 12, 8, 2964, 28, 8, 12, 84, 8, 8, 16, 220, 12, 8, 8, 8, 8, 12, 12, 12, 12, 8, 16, 16, 16, 12,
  20, 8, 20, 16, 24, 12, 24, 8, 28, 16, 28, 8]

def c14 : PLift (goodL 2809 W14 = true) := ⟨by decide +kernel⟩

theorem allP (n : ℕ) (h1 : 8 < n) (h2 : n ≤ 3000) : ∃ q, P n q := by
  by_cases h0 : n < 209
  · exact goodL_sound W0 9 c0.down n (by omega) (by rw [show W0.length = 200 from rfl]; omega)
  by_cases h1 : n < 409
  · exact goodL_sound W1 209 c1.down n (by omega) (by rw [show W1.length = 200 from rfl]; omega)
  by_cases h2 : n < 609
  · exact goodL_sound W2 409 c2.down n (by omega) (by rw [show W2.length = 200 from rfl]; omega)
  by_cases h3 : n < 809
  · exact goodL_sound W3 609 c3.down n (by omega) (by rw [show W3.length = 200 from rfl]; omega)
  by_cases h4 : n < 1009
  · exact goodL_sound W4 809 c4.down n (by omega) (by rw [show W4.length = 200 from rfl]; omega)
  by_cases h5 : n < 1209
  · exact goodL_sound W5 1009 c5.down n (by omega) (by rw [show W5.length = 200 from rfl]; omega)
  by_cases h6 : n < 1409
  · exact goodL_sound W6 1209 c6.down n (by omega) (by rw [show W6.length = 200 from rfl]; omega)
  by_cases h7 : n < 1609
  · exact goodL_sound W7 1409 c7.down n (by omega) (by rw [show W7.length = 200 from rfl]; omega)
  by_cases h8 : n < 1809
  · exact goodL_sound W8 1609 c8.down n (by omega) (by rw [show W8.length = 200 from rfl]; omega)
  by_cases h9 : n < 2009
  · exact goodL_sound W9 1809 c9.down n (by omega) (by rw [show W9.length = 200 from rfl]; omega)
  by_cases h10 : n < 2209
  · exact goodL_sound W10 2009 c10.down n (by omega) (by rw [show W10.length = 200 from rfl]; omega)
  by_cases h11 : n < 2409
  · exact goodL_sound W11 2209 c11.down n (by omega) (by rw [show W11.length = 200 from rfl]; omega)
  by_cases h12 : n < 2609
  · exact goodL_sound W12 2409 c12.down n (by omega) (by rw [show W12.length = 200 from rfl]; omega)
  by_cases h13 : n < 2809
  · exact goodL_sound W13 2609 c13.down n (by omega) (by rw [show W13.length = 200 from rfl]; omega)
  by_cases h14 : n < 3001
  · exact goodL_sound W14 2809 c14.down n (by omega) (by rw [show W14.length = 192 from rfl]; omega)
  omega

end OMA.A208246H1

theorem OMA.solution : OMA.R_oeis_a208246_R1.H1 := by
  intro n h1 h2
  obtain ⟨q, hq⟩ := OMA.A208246H1.allP n h1 h2
  exact ⟨n - q, q, hq⟩
