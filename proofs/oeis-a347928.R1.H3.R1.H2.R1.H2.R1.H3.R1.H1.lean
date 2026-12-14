import OMAReductions.R_oeis_a347928_R1_H3_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Step H1 of reduction oeis-a347928.R1.H3.R1.H2.R1.H2.R1.H3.R1 (MBimrose version), even index, derived from our verified 2-automaton theorems D and E.
-- Credit: @MK-Henry
-- For q = 3 (H2) the divisibility 3 | 2^K - 1 is first recovered from the content (R1: odd_case / even_case), then the
-- Theorem E certificate (fourth Taylor coefficient is K' times a unit mod 3) applies. For q = 5 (H1) the extra hypothesis
-- on the Catalan number is not needed; 4 | K gives 5 | 2^K - 1 and Theorems D (a_4 for n = 3, a_5 for n = 0, 1 mod 5) apply.
-- The engine (series g_k over Z/q, sections, kernel-checked closure certificates) is included below.

-- Part C1
namespace OMA.ZC

open OMA.S_oeis_a347928

open Polynomial OMA.S_oeis_a347928

lemma P_zero : P 0 = 0 := by rw [P.eq_1]

lemma P_one : P 1 = X := by rw [P.eq_2]

lemma P_rec (n : ℕ) : P (n + 2) =
    (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0)
      + ∑ k ∈ Finset.range (n + 1), P (k + 1) * P (n + 1 - k) := by
  rw [P.eq_3]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => P (k + 1) * P (n + 1 - k)) (n + 1)

/-- The full refinement (one variable `a j` for the symmetry cycles of length `2^j`), normalised
like `N_n`, with `h` playing the role of `1/2`. -/
def V (R : Type) [CommRing R] (h : R) : ℕ → (ℕ → R) → R
  | 0 => fun _ => 0
  | 1 => fun a => a 0
  | (n+2) => fun a =>
      h * ((if Even (n+2) then V R h ((n+2)/2) (fun j => a (j+1)) else 0)
        + ∑ k : Fin (n+1), V R h (k.1+1) a * V R h (n+1-k.1) a)
decreasing_by
  all_goals (try have := k.2)
  all_goals omega

section basics

variable {R : Type} [CommRing R]

lemma V_zero (h : R) (a : ℕ → R) : V R h 0 a = 0 := by rw [V.eq_1]

lemma V_one (h : R) (a : ℕ → R) : V R h 1 a = a 0 := by rw [V.eq_2]

lemma V_rec (h : R) (n : ℕ) (a : ℕ → R) : V R h (n + 2) a =
    h * ((if Even (n + 2) then V R h ((n + 2) / 2) (fun j => a (j + 1)) else 0)
      + ∑ k ∈ Finset.range (n + 1), V R h (k + 1) a * V R h (n + 1 - k) a) := by
  rw [V.eq_3]
  beta_reduce
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun k => V R h (k + 1) a * V R h (n + 1 - k) a) (n + 1)

lemma V_map {S : Type} [CommRing S] (f : R →+* S) (h : R) (n : ℕ) : ∀ a : ℕ → R,
    f (V R h n a) = V S (f h) n (fun j => f (a j)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec, V_rec, map_mul, map_add, map_sum]
      congr 2
      · split_ifs with hev
        · exact ih ((n+2)/2) (by omega) (fun j => a (j + 1))
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]

/-- The diagonal is `P` itself: `P(n)(2t) = 2^(2n-1) V(n)(t, t, ...)`. -/
lemma V_diag (h : R) (h2 : (2 : R) * h = 1) (n : ℕ) : ∀ t : R,
    aeval (2 * t) (P n) = 2 ^ (2 * n - 1) * V R h n (fun _ => t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n, ih with
    | 0, _ => simp [V_zero, P_zero]
    | 1, _ => simp [V_one, P_one]
    | (n+2), ih =>
      rw [P_rec, V_rec, map_add, map_sum]
      have hpow : (2 : R) ^ (2 * (n + 2) - 1) * h = 2 ^ (2 * n + 2) := by
        have : 2 * (n + 2) - 1 = (2 * n + 2) + 1 := by omega
        rw [this, pow_succ, mul_assoc, h2, mul_one]
      rw [← mul_assoc, hpow, mul_add, Finset.mul_sum]
      congr 1
      · split_ifs with hev
        · obtain ⟨r, hr⟩ := hev
          have hhalf : (n + 2) / 2 = r := by omega
          rw [map_mul, map_pow, map_ofNat, hhalf, ih r (by omega)]
          have : 2 * n + 2 = (n + 1) + (2 * r - 1) := by omega
          rw [this, pow_add]
          ring
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]
        have : 2 * n + 2 = (2 * (k + 1) - 1) + (2 * (n + 1 - k) - 1) := by omega
        rw [this, pow_add]
        ring

/-- The symmetry, valid for every `γ`. -/
lemma V_sym (h : R) (n : ℕ) : ∀ (γ : R) (a : ℕ → R),
    V R h n (fun j => γ ^ (2 ^ j) * a j) = γ ^ n * V R h n a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ a
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec, V_rec]
      have hsum : ∀ k ∈ Finset.range (n + 1),
          V R h (k + 1) (fun j => γ ^ (2 ^ j) * a j) * V R h (n + 1 - k) (fun j => γ ^ (2 ^ j) * a j)
            = γ ^ (n + 2) * (V R h (k + 1) a * V R h (n + 1 - k) a) := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
        have : n + 2 = (k + 1) + (n + 1 - k) := by omega
        rw [this, pow_add]
        ring
      rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
      split_ifs with hev
      · obtain ⟨r, hr⟩ := hev
        have hhalf : (n + 2) / 2 = r := by omega
        rw [hhalf]
        have hshift : (fun j => (fun j => γ ^ (2 ^ j) * a j) (j + 1))
            = (fun j => (γ ^ 2) ^ (2 ^ j) * a (j + 1)) := by
          funext j
          simp only
          rw [← pow_mul, pow_succ, mul_comm 2 (2 ^ j)]
        rw [hshift, ih r (by omega) (γ ^ 2) (fun j => a (j + 1))]
        have : γ ^ (n + 2) = (γ ^ 2) ^ r := by rw [← pow_mul]; congr 1; omega
        rw [this]
        ring
      · ring

/-- `V n a` only depends on the levels `j` with `2^j ≤ n`. -/
lemma V_local (h : R) (n : ℕ) : ∀ (a b : ℕ → R), (∀ j, 2 ^ j ≤ n → a j = b j) →
    V R h n a = V R h n b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one, hab 0 (by norm_num)]
    | (n+2), ih =>
      rw [V_rec, V_rec]
      congr 2
      · split_ifs with hev
        · apply ih ((n+2)/2) (by omega)
          intro j hj
          apply hab (j + 1)
          rw [pow_succ]
          omega
        · rfl
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega) a b (fun j hj => hab j (by omega)),
          ih (n+1-k) (by omega) a b (fun j hj => hab j (by omega))]

/-- The base point: all variables `-1`. -/
lemma V_neg_one (h : R) (n : ℕ) :
    V R h n (fun _ => -1) = if n = 1 then -1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have h22 : (0 + 2) / 2 = 1 := rfl
        have hev : Even (0 + 2) := by decide
        rw [if_pos hev, h22, Finset.sum_range_one]
        simp [V_one]
      · have hsum : ∑ k ∈ Finset.range (n+1),
            V R h (k+1) (fun _ => -1) * V R h (n+1-k) (fun _ => -1) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
          by_cases h1 : k + 1 = 1
          · have h2 : ¬ (n + 1 - k = 1) := by omega
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        have h2 : ¬ (n + 2 = 1) := by omega
        rw [hsum, if_neg h2, add_zero]
        by_cases hev : Even (n + 2)
        · obtain ⟨r, hr⟩ := hev
          have h1 : ¬ ((n+2)/2 = 1) := by omega
          rw [if_pos ⟨r, hr⟩]
          have := ih ((n+2)/2) (by omega)
          rw [this, if_neg h1, mul_zero]
        · rw [if_neg hev, mul_zero]

end basics

end OMA.ZC

-- Part DE1
namespace OMA.DE

open PowerSeries

section Sections

variable {R : Type*} [CommRing R]



noncomputable def sectionAt (b : ℕ) (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (2 * n + b) f)

@[simp] lemma coeff_sectionAt (b n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (sectionAt b f) = PowerSeries.coeff (2 * n + b) f :=
  PowerSeries.coeff_mk ..

@[simp] lemma sectionAt_add (b : ℕ) (f g : PowerSeries R) :
    sectionAt b (f + g) = sectionAt b f + sectionAt b g := by
  ext n
  simp

@[simp] lemma sectionAt_zero (b : ℕ) : sectionAt b (0 : PowerSeries R) = 0 := by
  ext n
  simp

lemma sectionAt_C_mul (b : ℕ) (a : R) (f : PowerSeries R) :
    sectionAt b (PowerSeries.C a * f) = PowerSeries.C a * sectionAt b f := by
  ext n
  simp [PowerSeries.coeff_C_mul]

@[simp] lemma sectionAt_expand_zero (f : PowerSeries R) : sectionAt 0 ((PowerSeries.expand 2 two_ne_zero) f) = f := by
  ext n
  simp

@[simp] lemma sectionAt_expand_one (f : PowerSeries R) : sectionAt 1 ((PowerSeries.expand 2 two_ne_zero) f) = 0 := by
  ext n
  rw [coeff_sectionAt, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega), map_zero]

@[simp] lemma sectionAt_X_expand_zero (f : PowerSeries R) :
    sectionAt 0 ((PowerSeries.X : PowerSeries R) * (PowerSeries.expand 2 two_ne_zero) f) = 0 := by
  ext n
  rw [coeff_sectionAt, add_zero, map_zero]
  rcases n with _ | n
  · exact PowerSeries.coeff_zero_X_mul _
  · rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_of_not_dvd _ _ _ (by omega)]

@[simp] lemma sectionAt_X_expand_one (f : PowerSeries R) :
    sectionAt 1 ((PowerSeries.X : PowerSeries R) * (PowerSeries.expand 2 two_ne_zero) f) = f := by
  ext n
  rw [coeff_sectionAt, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand_mul]

lemma expand_sections (f : PowerSeries R) :
    (PowerSeries.expand 2 two_ne_zero) (sectionAt 0 f) + (PowerSeries.X : PowerSeries R) * (PowerSeries.expand 2 two_ne_zero) (sectionAt 1 f) = f := by
  ext n
  rw [map_add]
  by_cases h : 2 ∣ n
  · obtain ⟨q, rfl⟩ := h
    have hz := congrArg (PowerSeries.coeff q) (sectionAt_X_expand_zero (sectionAt 1 f))
    simp only [coeff_sectionAt, Nat.add_zero, map_zero] at hz
    rw [PowerSeries.coeff_expand_mul, hz, add_zero, coeff_sectionAt, add_zero]
  · obtain ⟨q, hq⟩ : ∃ q, n = 2 * q + 1 := ⟨n / 2, by omega⟩
    subst n
    have hz := congrArg (PowerSeries.coeff q) (sectionAt_expand_one (sectionAt 0 f))
    have hs := congrArg (PowerSeries.coeff q) (sectionAt_X_expand_one (sectionAt 1 f))
    simp only [coeff_sectionAt, map_zero] at hz hs
    rw [hz, hs, zero_add]

lemma mul_sections (f g : PowerSeries R) :
    f * g =
      (PowerSeries.expand 2 two_ne_zero) (sectionAt 0 f * sectionAt 0 g + (PowerSeries.X : PowerSeries R) * (sectionAt 1 f * sectionAt 1 g)) +
      (PowerSeries.X : PowerSeries R) * (PowerSeries.expand 2 two_ne_zero) (sectionAt 0 f * sectionAt 1 g + sectionAt 1 f * sectionAt 0 g) := by
  conv_lhs =>
    rw [← expand_sections f, ← expand_sections g]
  simp only [map_add, map_mul, PowerSeries.expand_X]
  ring

lemma sectionAt_mul_zero (f g : PowerSeries R) :
    sectionAt 0 (f * g) =
      sectionAt 0 f * sectionAt 0 g + (PowerSeries.X : PowerSeries R) * (sectionAt 1 f * sectionAt 1 g) := by
  simpa only [sectionAt_add, sectionAt_expand_zero, sectionAt_X_expand_zero, add_zero]
    using congrArg (sectionAt 0) (mul_sections f g)

lemma sectionAt_mul_one (f g : PowerSeries R) :
    sectionAt 1 (f * g) = sectionAt 0 f * sectionAt 1 g + sectionAt 1 f * sectionAt 0 g := by
  simpa only [sectionAt_add, sectionAt_expand_one, sectionAt_X_expand_one, zero_add]
    using congrArg (sectionAt 1) (mul_sections f g)

lemma X_mul_sections (f : PowerSeries R) :
    (PowerSeries.X : PowerSeries R) * f = (PowerSeries.expand 2 two_ne_zero) ((PowerSeries.X : PowerSeries R) * sectionAt 1 f) + (PowerSeries.X : PowerSeries R) * (PowerSeries.expand 2 two_ne_zero) (sectionAt 0 f) := by
  conv_lhs => rw [← expand_sections f]
  rw [map_mul, PowerSeries.expand_X]
  ring

lemma sectionAt_X_mul_zero (f : PowerSeries R) :
    sectionAt 0 ((PowerSeries.X : PowerSeries R) * f) = (PowerSeries.X : PowerSeries R) * sectionAt 1 f := by
  simpa only [sectionAt_add, sectionAt_expand_zero, sectionAt_X_expand_zero, add_zero]
    using congrArg (sectionAt 0) (X_mul_sections f)

lemma sectionAt_X_mul_one (f : PowerSeries R) :
    sectionAt 1 ((PowerSeries.X : PowerSeries R) * f) = sectionAt 0 f := by
  simpa only [sectionAt_add, sectionAt_expand_one, sectionAt_X_expand_one, zero_add]
    using congrArg (sectionAt 1) (X_mul_sections f)

lemma sectionAt_sum {ι : Type*} (b : ℕ) (s : Finset ι) (f : ι → PowerSeries R) :
    sectionAt b (∑ i ∈ s, f i) = ∑ i ∈ s, sectionAt b (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [ha, ih]

lemma sectionAt_X_pow_expand (b e : ℕ) (hb : b < 2) (f : PowerSeries R) :
    sectionAt b ((PowerSeries.X : PowerSeries R)^e * (PowerSeries.expand 2 two_ne_zero) f) = if e % 2 = b then (PowerSeries.X : PowerSeries R)^(e/2) * f else 0 := by
  have he : e = 2*(e/2) + e%2 := by omega
  have hprod : (PowerSeries.X : PowerSeries R)^e * (PowerSeries.expand 2 two_ne_zero) f = (PowerSeries.X : PowerSeries R)^(e%2) * (PowerSeries.expand 2 two_ne_zero) ((PowerSeries.X : PowerSeries R)^(e/2) * f) := by
    simp only [map_mul, map_pow, PowerSeries.expand_X, ← pow_mul]
    rw [← mul_assoc, ← pow_add, show e%2 + 2*(e/2) = e by omega]
  rw [hprod]
  have hm : e % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases b <;> interval_cases h : e%2 <;>
    simp only [pow_zero, pow_one, one_mul, sectionAt_expand_zero, sectionAt_expand_one,
      sectionAt_X_expand_zero, sectionAt_X_expand_one, if_true, if_false, Nat.reduceEqDiff]

lemma coefficient_after_block (n : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n (sectionAt 0 (sectionAt 0 (sectionAt 0 f))) =
      PowerSeries.coeff (8*n) f := by
  simp only [coeff_sectionAt, add_zero]
  rw [show 2*(2*(2*n)) = 8*n by omega]

lemma coefficient_after_blocks (r n e : ℕ) (f : PowerSeries R) :
    PowerSeries.coeff n
        (((fun g => sectionAt 0 (sectionAt 0 (sectionAt 0 g)))^[r])
          (sectionAt 0 (sectionAt 0 (sectionAt e f)))) =
      PowerSeries.coeff (8^(r+1)*n+e) f := by
  induction r generalizing n with
  | zero =>
    simp only [Function.iterate_zero, id_eq, coeff_sectionAt, add_zero, zero_add, pow_one]
    rw [show 2*(2*(2*n))+e = 8*n+e by omega]
  | succ r ih =>
    rw [Function.iterate_succ_apply', coefficient_after_block, ih,
      show 8^(r+1)*(8*n) = 8^(r+1+1)*n by rw [pow_succ (8 : ℕ) (r+1), Nat.mul_assoc]]

end Sections

section Orbit

variable {S : Type*} (step : S → S) (start : S)

/-- A deterministic orbit repeats at every offset once its initial repeated
state has been identified. -/
lemma orbit_repeat (i p : ℕ)
    (h : step^[i + p] start = step^[i] start) (j : ℕ) :
    step^[i + j + p] start = step^[i + j] start := by
  calc
    step^[i+j+p] start = step^[j] (step^[i+p] start) := by
      rw [← Function.iterate_add_apply, show j+(i+p)=i+j+p by omega]
    _ = step^[j] (step^[i] start) := congrArg _ h
    _ = step^[i+j] start := by rw [← Function.iterate_add_apply, Nat.add_comm j i]

lemma orbit_reduce (i p : ℕ) (hp : 0 < p)
    (h : step^[i+p] start = step^[i] start) (j : ℕ) :
    step^[i+j] start = step^[i+j%p] start := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < p
    · rw [Nat.mod_eq_of_lt hj]
    · have hle : p ≤ j := by omega
      calc
        step^[i+j] start = step^[i+(j-p)+p] start := by
          rw [show i+j = i+(j-p)+p by omega]
        _ = step^[i+(j-p)] start := orbit_repeat step start i p h (j-p)
        _ = step^[i+(j-p)%p] start := ih (j-p) (by omega)
        _ = step^[i+j%p] start := by rw [← Nat.mod_eq_sub_mod hle]

/-- A bounded check covers the whole orbit, including its initial segment. -/
lemma orbit_forall (good : S → Prop) (i p : ℕ) (hp : 0 < p)
    (h : step^[i+p] start = step^[i] start)
    (checked : ∀ j < i+p, good (step^[j] start)) (n : ℕ) :
    good (step^[n] start) := by
  by_cases hn : n < i
  · exact checked n (by omega)
  · have hk : n = i+(n-i) := by omega
    rw [hk, orbit_reduce step start i p hp h]
    exact checked _ (by have := Nat.mod_lt (n-i) hp; omega)

end Orbit

end OMA.DE

-- Part DE2
namespace OMA.DE

open PowerSeries

section Engine

variable (q : ℕ)



abbrev PS := PowerSeries (ZMod q)

/-- The inverse of 2 as a natural number (q odd). -/
def hh : ℕ := (q + 1) / 2

/-! ### Polynomial lists (low degree first, coefficients are naturals taken mod q) -/

def padd : List ℕ → List ℕ → List ℕ
  | [], b => b
  | x :: a, [] => x :: a
  | x :: a, y :: b => ((x + y) % q) :: padd a b

def pscale (c : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: a => ((c * x) % q) :: pscale c a

def pmul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | c :: a, b => padd q (pscale q c b) (0 :: pmul a b)

noncomputable def pev : List ℕ → PS q
  | [] => 0
  | c :: a => PowerSeries.C ((c : ℕ) : ZMod q) + PowerSeries.X * pev a

def isZeroP (a : List ℕ) : Bool := a.all (fun x => x % q == 0)

lemma cast_mod (x : ℕ) : (((x % q : ℕ)) : ZMod q) = (x : ZMod q) := ZMod.natCast_mod x q

lemma pev_padd : ∀ a b : List ℕ, pev q (padd q a b) = pev q a + pev q b
  | [], b => by simp [padd, pev]
  | x :: a, [] => by simp [padd, pev]
  | x :: a, y :: b => by
      simp only [padd, pev, pev_padd a b, cast_mod, Nat.cast_add, map_add]
      ring

lemma pev_pscale (c : ℕ) : ∀ a : List ℕ, pev q (pscale q c a) = PowerSeries.C (c : ZMod q) * pev q a
  | [] => by simp [pscale, pev]
  | x :: a => by
      simp only [pscale, pev, pev_pscale c a, cast_mod, Nat.cast_mul, map_mul]
      ring

lemma pev_pmul : ∀ a b : List ℕ, pev q (pmul q a b) = pev q a * pev q b
  | [], b => by simp [pmul, pev]
  | c :: a, b => by
      simp only [pmul, pev_padd, pev_pscale, pev, pev_pmul a b, Nat.cast_zero, map_zero, zero_add]
      ring

lemma pev_isZeroP : ∀ a : List ℕ, isZeroP q a = true → pev q a = 0
  | [], _ => by simp [pev]
  | x :: a, h => by
      simp only [isZeroP, List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
      have h1 : ((x : ℕ) : ZMod q) = 0 := by rw [← cast_mod, h.1]; simp
      have h2 := pev_isZeroP a (by simpa [isZeroP] using h.2)
      simp [pev, h1, h2]

/-! ### Elements: sums of terms `E^m * p((PowerSeries.X : PowerSeries (ZMod q))) * prod U_i` with `E = 1/(1-(PowerSeries.X : PowerSeries (ZMod q))^2)` -/

abbrev Tm := List ℕ × ℕ × List ℕ
abbrev Elt := List Tm

noncomputable def Cs : PS q := PowerSeries.mk (fun _ => (1 : ZMod q))

noncomputable def Es : PS q := (PowerSeries.expand 2 two_ne_zero) (Cs q)

lemma Cs_mul : Cs q * (1 - (PowerSeries.X : PowerSeries (ZMod q))) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one _

lemma Es_mul : Es q * (1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2) = 1 := by
  have h := congrArg (fun f => (PowerSeries.expand 2 two_ne_zero) f) (Cs_mul q)
  simpa [Es, PowerSeries.expand_X] using h

lemma Cs_eq : Cs q = (1 + (PowerSeries.X : PowerSeries (ZMod q))) * Es q := by
  have h1 := Cs_mul q
  have h2 := Es_mul q
  linear_combination ((1 + (PowerSeries.X : PowerSeries (ZMod q))) * Es q) * h1 - Cs q * h2

lemma Es_pow_D (a : ℕ) : Es q ^ a * (1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2) ^ a = 1 := by
  rw [← mul_pow, Es_mul, one_pow]

variable (U : ℕ → PS q)

noncomputable def tev (t : Tm) : PS q := Es q ^ t.2.1 * pev q t.2.2 * (t.1.map U).prod

noncomputable def ev (a : Elt) : PS q := (a.map (tev q U)).sum

lemma ev_nil : ev q U [] = 0 := by simp [ev]
lemma ev_cons (t : Tm) (a : Elt) : ev q U (t :: a) = tev q U t + ev q U a := by simp [ev]
lemma ev_append (a b : Elt) : ev q U (a ++ b) = ev q U a + ev q U b := by simp [ev]

def escale (c : ℕ) (a : Elt) : Elt := a.map (fun t => (t.1, t.2.1, pscale q c t.2.2))

lemma ev_escale (c : ℕ) : ∀ a : Elt, ev q U (escale q c a) = PowerSeries.C (c : ZMod q) * ev q U a
  | [] => by simp [escale, ev]
  | t :: a => by
      have := ev_escale c a
      simp only [escale, List.map_cons] at this ⊢
      rw [ev_cons, ev_cons, this]
      simp only [tev, pev_pscale]
      ring

def emul (a b : Elt) : Elt :=
  a.flatMap (fun s => b.map (fun t => (s.1 ++ t.1, s.2.1 + t.2.1, pmul q s.2.2 t.2.2)))

lemma ev_map_mul (s : Tm) : ∀ b : Elt,
    ev q U (b.map (fun t => (s.1 ++ t.1, s.2.1 + t.2.1, pmul q s.2.2 t.2.2))) = tev q U s * ev q U b
  | [] => by simp [ev]
  | t :: b => by
      have := ev_map_mul s b
      simp only [List.map_cons] at this ⊢
      rw [ev_cons, ev_cons, this]
      simp only [tev, pev_pmul, List.map_append, List.prod_append, pow_add]
      ring

lemma ev_emul : ∀ a b : Elt, ev q U (emul q a b) = ev q U a * ev q U b
  | [], b => by simp [emul, ev]
  | s :: a, b => by
      have := ev_emul a b
      simp only [emul, List.flatMap_cons] at this ⊢
      rw [ev_append, ev_map_mul, this, ev_cons]
      ring

/-! ### Normalisation -/

def D2 : List ℕ := [1, 0, q - 1]

def ppowD : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => pmul q (D2 q) (ppowD k)

lemma pev_D2 (hq : 1 ≤ q) : pev q (D2 q) = 1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2 := by
  have h : (((q - 1 : ℕ)) : ZMod q) = -1 := by
    rw [Nat.cast_sub hq]; simp
  simp [D2, pev, h]
  ring

lemma pev_ppowD (hq : 1 ≤ q) : ∀ k, pev q (ppowD q k) = (1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2) ^ k
  | 0 => by simp [ppowD, pev]
  | k + 1 => by
      simp only [ppowD, pev_pmul, pev_D2 q hq, pev_ppowD hq k, pow_succ]
      ring

def canon (u : List ℕ) : List ℕ := u.insertionSort (· ≤ ·)

lemma prod_canon (u : List ℕ) : ((canon u).map U).prod = (u.map U).prod := by
  have h : (canon u).Perm u := List.perm_insertionSort _ _
  exact (h.map U).prod_eq

def ins : Elt → List ℕ → ℕ → List ℕ → Elt
  | [], u, m, p => [(u, m, p)]
  | (u', m', p') :: r, u, m, p =>
      if u' = u then
        (u, max m m', padd q (pmul q (ppowD q (max m m' - m')) p') (pmul q (ppowD q (max m m' - m)) p)) :: r
      else (u', m', p') :: ins r u m p

lemma ev_ins (hq : 1 ≤ q) : ∀ (a : Elt) (u : List ℕ) (m : ℕ) (p : List ℕ),
    ev q U (ins q a u m p) = ev q U a + tev q U (u, m, p)
  | [], u, m, p => by simp [ins, ev_cons, ev_nil]
  | (u', m', p') :: r, u, m, p => by
      by_cases h : u' = u
      · subst h
        simp only [ins, if_true, ev_cons]
        simp only [tev, pev_padd, pev_pmul, pev_ppowD q hq]
        have e1 : Es q ^ max m m' = Es q ^ m' * Es q ^ (max m m' - m') := by
          rw [← pow_add]; congr 1; omega
        have e2 : Es q ^ max m m' = Es q ^ m * Es q ^ (max m m' - m) := by
          rw [← pow_add]; congr 1; omega
        have d1 := Es_pow_D q (max m m' - m')
        have d2 := Es_pow_D q (max m m' - m)
        linear_combination ((u'.map U).prod * (1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2) ^ (max m m' - m') * pev q p') * e1
          + ((u'.map U).prod * (1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2) ^ (max m m' - m) * pev q p) * e2
          + ((u'.map U).prod * Es q ^ m' * pev q p') * d1
          + ((u'.map U).prod * Es q ^ m * pev q p) * d2
      · simp only [ins, if_neg h, ev_cons]
        rw [ev_ins hq r u m p]
        ring

def divGo : List ℕ → ℕ → ℕ → List ℕ
  | [], _, _ => []
  | x :: r, a, b => ((x + a) % q) :: divGo r b ((x + a) % q)

def divQ (p : List ℕ) : List ℕ := divGo q (p.take (p.length - 2)) 0 0

def divD (p : List ℕ) : Option (List ℕ) :=
  if isZeroP q (padd q (pscale q (q - 1) p) (pmul q (D2 q) (divQ q p))) = true then some (divQ q p) else none

lemma divD_sound (hq : 1 ≤ q) (p qq : List ℕ) (h : divD q p = some qq) :
    pev q p = (1 - (PowerSeries.X : PowerSeries (ZMod q)) ^ 2) * pev q qq := by
  unfold divD at h
  split_ifs at h with hz
  · injection h with h
    subst h
    have := pev_isZeroP q _ hz
    rw [pev_padd, pev_pscale, pev_pmul, pev_D2 q hq] at this
    have hc : (((q - 1 : ℕ)) : ZMod q) = -1 := by rw [Nat.cast_sub hq]; simp
    rw [hc] at this
    simp only [map_neg, map_one] at this
    linear_combination -this

def red : ℕ → List ℕ → ℕ × List ℕ
  | 0, p => (0, p)
  | m + 1, p =>
      match divD q p with
      | some p' => red m p'
      | none => (m + 1, p)

lemma red_sound (hq : 1 ≤ q) : ∀ (m : ℕ) (p : List ℕ),
    Es q ^ (red q m p).1 * pev q (red q m p).2 = Es q ^ m * pev q p
  | 0, p => by simp [red]
  | m + 1, p => by
      unfold red
      cases hd : divD q p with
      | none => simp
      | some p' =>
          simp only
          rw [red_sound hq m p', divD_sound q hq p p' hd, pow_succ]
          have := Es_mul q
          linear_combination (-(Es q ^ m * pev q p')) * this

def normStep (t : Tm) : Option Tm :=
  let r := red q t.2.1 t.2.2
  if isZeroP q r.2 = true then none else some (t.1, r.1, r.2)

lemma ev_filterMap (hq : 1 ≤ q) : ∀ a : Elt,
    ev q U (a.filterMap (normStep q)) = ev q U a
  | [] => by simp [ev]
  | t :: a => by
      have ih := ev_filterMap hq a
      have hr := red_sound q hq t.2.1 t.2.2
      by_cases hz : isZeroP q (red q t.2.1 t.2.2).2 = true
      · have hns : normStep q t = none := by simp [normStep, hz]
        rw [List.filterMap_cons_none hns, ih, ev_cons]
        have h0 := pev_isZeroP q _ hz
        have hr0 : Es q ^ t.2.1 * pev q t.2.2 = 0 := by rw [← hr, h0, mul_zero]
        have : tev q U t = 0 := by simp only [tev]; rw [hr0, zero_mul]
        rw [this, zero_add]
      · have hns : normStep q t = some (t.1, (red q t.2.1 t.2.2).1, (red q t.2.1 t.2.2).2) := by
          simp [normStep, hz]
        rw [List.filterMap_cons_some hns, ev_cons, ev_cons, ih]
        simp only [tev]
        rw [hr]

end Engine

end OMA.DE

-- Part DE3
namespace OMA.DE

open PowerSeries

section Engine2

variable (q : ℕ)



variable (U : ℕ → PS q)

def norm (a : Elt) : Elt :=
  (a.foldl (fun acc t => ins q acc (canon t.1) t.2.1 t.2.2) []).filterMap (normStep q)

lemma ev_foldl (hq : 1 ≤ q) : ∀ (a : Elt) (init : Elt),
    ev q U (a.foldl (fun acc t => ins q acc (canon t.1) t.2.1 t.2.2) init) = ev q U init + ev q U a
  | [], init => by simp [ev_nil]
  | t :: a, init => by
      simp only [List.foldl_cons]
      rw [ev_foldl hq a, ev_ins q U hq, ev_cons]
      simp only [tev, prod_canon]
      ring

lemma ev_norm (hq : 1 ≤ q) (a : Elt) : ev q U (norm q a) = ev q U a := by
  unfold norm
  rw [ev_filterMap q U hq, ev_foldl q U hq, ev_nil, zero_add]

abbrev Pr := Elt × Elt

def IsSec (f : PS q) (p : Pr) : Prop :=
  sectionAt 0 f = ev q U p.1 ∧ sectionAt 1 f = ev q U p.2

def pairadd (A B : Pr) : Pr := (norm q (A.1 ++ B.1), norm q (A.2 ++ B.2))

def wE : Elt := [([], 0, [0, 1])]

lemma ev_wE : ev q U (wE) = (PowerSeries.X : PowerSeries (ZMod q)) := by
  simp [wE, ev, tev, pev]

def pairmul (A B : Pr) : Pr :=
  (norm q (emul q A.1 B.1 ++ emul q wE (emul q A.2 B.2)),
   norm q (emul q A.1 B.2 ++ emul q A.2 B.1))

variable {q U}

lemma IsSec.add (hq : 1 ≤ q) {f g : PS q} {p r : Pr} (hp : IsSec q U f p) (hr : IsSec q U g r) :
    IsSec q U (f + g) (pairadd q p r) := by
  refine ⟨?_, ?_⟩
  · simp only [pairadd, ev_norm q U hq, ev_append, sectionAt_add, hp.1, hr.1]
  · simp only [pairadd, ev_norm q U hq, ev_append, sectionAt_add, hp.2, hr.2]

lemma IsSec.scale (c : ℕ) {f : PS q} {p : Pr} (hp : IsSec q U f p) :
    IsSec q U (PowerSeries.C (c : ZMod q) * f) (escale q c p.1, escale q c p.2) := by
  refine ⟨?_, ?_⟩
  · simp only [ev_escale, sectionAt_C_mul, hp.1]
  · simp only [ev_escale, sectionAt_C_mul, hp.2]

lemma IsSec.mul (hq : 1 ≤ q) {f g : PS q} {p r : Pr} (hp : IsSec q U f p) (hr : IsSec q U g r) :
    IsSec q U (f * g) (pairmul q p r) := by
  refine ⟨?_, ?_⟩
  · simp only [pairmul, ev_norm q U hq, ev_append, ev_emul, ev_wE, sectionAt_mul_zero, hp.1, hp.2, hr.1, hr.2]
  · simp only [pairmul, ev_norm q U hq, ev_append, ev_emul, sectionAt_mul_one, hp.1, hp.2, hr.1, hr.2]

variable (q U)

/-! ### rational atoms -/

def split : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | c :: r => (c :: (split r).2, (split r).1)

lemma pev_split : ∀ p : List ℕ, pev q p = (PowerSeries.expand 2 two_ne_zero) (pev q (split p).1) + (PowerSeries.X : PowerSeries (ZMod q)) * (PowerSeries.expand 2 two_ne_zero) (pev q (split p).2)
  | [] => by simp [split, pev]
  | c :: r => by
      have ih := pev_split r
      simp only [split, pev, map_add, map_mul, PowerSeries.expand_C, PowerSeries.expand_X]
      conv_lhs => rw [ih]
      ring

def ppow1 : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => pmul q [1, 1] (ppow1 k)

lemma pev_ppow1 : ∀ k, pev q (ppow1 q k) = (1 + (PowerSeries.X : PowerSeries (ZMod q))) ^ k
  | 0 => by simp [ppow1, pev]
  | k + 1 => by
      simp only [ppow1, pev_pmul, pev_ppow1 k, pow_succ]
      simp [pev]
      ring

def rpair (p : List ℕ) (m : ℕ) : Pr :=
  ([([], m, pmul q (split p).1 (ppow1 q m))], [([], m, pmul q (split p).2 (ppow1 q m))])

lemma ev_single (t : Tm) : ev q U [t] = tev q U t := by simp [ev]

lemma rpair_sound (p : List ℕ) (m : ℕ) : IsSec q U (Es q ^ m * pev q p) (rpair q p m) := by
  have hf : Es q ^ m * pev q p =
      (PowerSeries.expand 2 two_ne_zero) (Cs q ^ m * pev q (split p).1) + (PowerSeries.X : PowerSeries (ZMod q)) * (PowerSeries.expand 2 two_ne_zero) (Cs q ^ m * pev q (split p).2) := by
    rw [pev_split q p]
    simp only [Es, map_add, map_mul, map_pow]
    ring
  have hC : ∀ x : PS q, Es q ^ m * (x * (1 + (PowerSeries.X : PowerSeries (ZMod q))) ^ m) = Cs q ^ m * x := by
    intro x
    rw [Cs_eq, mul_pow]
    ring
  refine ⟨?_, ?_⟩
  · rw [hf]
    simp only [sectionAt_add, sectionAt_expand_zero, sectionAt_X_expand_zero, add_zero]
    simp only [rpair, ev_single, tev, pev_pmul, pev_ppow1, List.map_nil, List.prod_nil, mul_one]
    rw [hC]
  · rw [hf]
    simp only [sectionAt_add, sectionAt_expand_one, sectionAt_X_expand_one, zero_add]
    simp only [rpair, ev_single, tev, pev_pmul, pev_ppow1, List.map_nil, List.prod_nil, mul_one]
    rw [hC]

/-! ### the section table of the `U_k` -/

noncomputable def hs : PS q := PowerSeries.C ((hh q : ℕ) : ZMod q)

noncomputable def Ps : PS q := (1 - (PowerSeries.X : PowerSeries (ZMod q))) ^ 2 * Es q

noncomputable def fk (k : ℕ) : PS q :=
  if k = 1 then 2 * (PowerSeries.X : PowerSeries (ZMod q)) * Es q
  else Ps q * ∑ i ∈ Finset.range (k - 1), U (i + 1) * U (k - 1 - i)

def sumPairs (L : List Pr) (k : ℕ) : ℕ → Pr
  | 0 => ([], [])
  | n + 1 => pairadd q (sumPairs L k n)
      (pairmul q (L.getD n ([], [])) (L.getD (k - 2 - n) ([], [])))

def newU (L : List Pr) (k : ℕ) : Pr :=
  let Lf : Pr := if k = 1 then rpair q [0, 2 % q] 1
    else pairmul q (rpair q [1, q - 2, 1] 1) (sumPairs q L k (k - 1))
  (norm q ([([k], 0, [hh q])] ++ escale q (hh q) Lf.1), norm q (escale q (hh q) Lf.2))

def secUs : ℕ → List Pr
  | 0 => []
  | k + 1 => secUs k ++ [newU q (secUs k) (k + 1)]

def LSound (L : List Pr) : Prop := ∀ i < L.length, IsSec q U (U (i + 1)) (L.getD i ([], []))

variable {q U}

lemma sumPairs_sound (hq : 1 ≤ q) (L : List Pr) (k : ℕ) (hlen : L.length = k)
    (hL : LSound q U L) : ∀ n ≤ k,
    IsSec q U (∑ i ∈ Finset.range n, U (i + 1) * U (k + 1 - 1 - i)) (sumPairs q L (k + 1) n) := by
  intro n
  induction n with
  | zero => intro _; exact ⟨by simp [sumPairs, ev_nil], by simp [sumPairs, ev_nil]⟩
  | succ n ih =>
      intro hn
      rw [Finset.sum_range_succ]
      have h1 := hL n (by omega)
      have h2 := hL (k + 1 - 2 - n) (by omega)
      have e : k + 1 - 2 - n + 1 = k + 1 - 1 - n := by omega
      rw [e] at h2
      exact IsSec.add hq (ih (by omega)) (IsSec.mul hq h1 h2)

lemma newU_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q) (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k)
    (L : List Pr) (k : ℕ) (hlen : L.length = k) (hL : LSound q U L) :
    IsSec q U (U (k + 1)) (newU q L (k + 1)) := by
  have hLf : IsSec q U (fk q U (k + 1)) (if k + 1 = 1 then rpair q [0, 2 % q] 1
      else pairmul q (rpair q [1, q - 2, 1] 1) (sumPairs q L (k + 1) (k + 1 - 1))) := by
    by_cases h1 : k + 1 = 1
    · rw [if_pos h1]
      have := rpair_sound (q := q) (U := U) [0, 2 % q] 1
      have e : Es q ^ 1 * pev q [0, 2 % q] = fk q U (k + 1) := by
        simp only [fk, if_pos h1, pev, cast_mod, pow_one]
        simp [map_ofNat]
        ring
      rw [← e]; exact this
    · rw [if_neg h1]
      have hP := rpair_sound (q := q) (U := U) [1, q - 2, 1] 1
      have hS := sumPairs_sound hq L k hlen hL k le_rfl
      have e : Es q ^ 1 * pev q [1, q - 2, 1] = Ps q := by
        have hc : (((q - 2 : ℕ)) : ZMod q) = -2 := by
          rw [Nat.cast_sub hq2]; simp
        simp only [Ps, pev, hc, pow_one]
        simp [map_ofNat]
        ring
      rw [e] at hP
      have := IsSec.mul hq hP hS
      simpa only [fk, if_neg h1, Nat.add_sub_cancel] using this
  have hex : IsSec q U (hs q * (PowerSeries.expand 2 two_ne_zero) (U (k + 1))) ([([k + 1], 0, [hh q])], []) := by
    refine ⟨?_, ?_⟩
    · simp only [hs, sectionAt_C_mul, sectionAt_expand_zero, ev_single, tev, pev, List.map_cons,
        List.map_nil, List.prod_cons, List.prod_nil, mul_one, pow_zero, mul_zero, add_zero]
      simp
    · unfold hs
      rw [sectionAt_C_mul, sectionAt_expand_one]
      simp [ev_nil]
  have hsc := IsSec.scale (hh q) hLf
  have htot := IsSec.add hq hex hsc
  have hUe := hU (k + 1) (by omega)
  have e : newU q L (k + 1) = pairadd q ([([k + 1], 0, [hh q])], [])
      (escale q (hh q) (if k + 1 = 1 then rpair q [0, 2 % q] 1
        else pairmul q (rpair q [1, q - 2, 1] 1) (sumPairs q L (k + 1) (k + 1 - 1))).1,
       escale q (hh q) (if k + 1 = 1 then rpair q [0, 2 % q] 1
        else pairmul q (rpair q [1, q - 2, 1] 1) (sumPairs q L (k + 1) (k + 1 - 1))).2) := rfl
  rw [e, hUe]
  exact htot

lemma secUs_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) :
    ∀ k, (secUs q k).length = k ∧ LSound q U (secUs q k)
  | 0 => by simp [secUs, LSound]
  | k + 1 => by
      obtain ⟨hl, hs'⟩ := secUs_sound hq hq2 hU k
      refine ⟨by simp [secUs, hl], ?_⟩
      intro i hi
      simp only [secUs, List.length_append, List.length_singleton, hl] at hi ⊢
      by_cases h : i < k
      · rw [List.getD_append _ _ _ _ (by omega)]
        exact hs' i (by omega)
      · have hik : i = k := by omega
        subst hik
        rw [List.getD_append_right _ _ _ _ (by omega)]
        simp only [hl, Nat.sub_self, List.getD_cons_zero]
        exact newU_sound hq hq2 hU _ _ hl hs'

def Lget (q : ℕ) (L : List Pr) (i : ℕ) : Pr :=
  if i = 0 then ([], [])
  else if i ≤ L.length then L.getD (i - 1) ([], [])
  else (secUs q i).getD (i - 1) ([], [])

lemma Lget_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (L : List Pr) (hL : LSound q U L) (i : ℕ) : IsSec q U (U i) (Lget q L i) := by
  unfold Lget
  by_cases h0 : i = 0
  · subst h0
    simp only [if_true, hU0]
    exact ⟨by simp [ev_nil], by simp [ev_nil]⟩
  · rw [if_neg h0]
    by_cases hi : i ≤ L.length
    · rw [if_pos hi]
      have := hL (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this
    · rw [if_neg hi]
      obtain ⟨hl, hs'⟩ := secUs_sound hq hq2 hU i
      have := hs' (i - 1) (by omega)
      rwa [Nat.sub_add_cancel (by omega)] at this

def secMono (q : ℕ) (L : List Pr) : List ℕ → Pr
  | [] => ([([], 0, [1])], [])
  | i :: r => pairmul q (Lget q L i) (secMono q L r)

lemma sec_one : IsSec q U (1 : PS q) (([([], 0, [1])], []) : Pr) := by
  refine ⟨?_, ?_⟩
  · have := sectionAt_expand_zero (1 : PS q)
    simp only [map_one] at this
    rw [this]
    simp [ev, tev, pev]
  · have := sectionAt_expand_one (1 : PS q)
    simp only [map_one] at this
    rw [this]
    simp [ev]

lemma secMono_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (L : List Pr) (hL : LSound q U L) : ∀ u : List ℕ,
    IsSec q U ((u.map U).prod) (secMono q L u)
  | [] => by
      simp only [List.map_nil, List.prod_nil]
      exact sec_one (q := q) (U := U)
  | i :: r => by
      simp only [List.map_cons, List.prod_cons, secMono]
      exact IsSec.mul hq (Lget_sound hq hq2 hU hU0 L hL i) (secMono_sound hq hq2 hU hU0 L hL r)

def secTerm (q : ℕ) (L : List Pr) (t : Tm) : Pr := pairmul q (rpair q t.2.2 t.2.1) (secMono q L t.1)

def secElt (q : ℕ) (L : List Pr) : Elt → Pr
  | [] => ([], [])
  | t :: r => pairadd q (secTerm q L t) (secElt q L r)

lemma secElt_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (L : List Pr) (hL : LSound q U L) : ∀ a : Elt, IsSec q U (ev q U a) (secElt q L a)
  | [] => ⟨by simp [secElt, ev_nil], by simp [secElt, ev_nil]⟩
  | t :: r => by
      rw [ev_cons]
      have h1 : IsSec q U (tev q U t) (secTerm q L t) :=
        IsSec.mul hq (rpair_sound q U t.2.2 t.2.1) (secMono_sound hq hq2 hU hU0 L hL t.1)
      exact IsSec.add hq h1 (secElt_sound hq hq2 hU hU0 L hL r)

def cst : Elt → ℕ
  | [] => 0
  | (u, _, p) :: r => (if u = [] then p.headD 0 else 0) + cst r

lemma cc_pev : ∀ p : List ℕ, PowerSeries.constantCoeff (pev q p) = ((p.headD 0 : ℕ) : ZMod q)
  | [] => by simp [pev]
  | c :: a => by simp [pev]

lemma cc_Es : PowerSeries.constantCoeff (Es q) = 1 := by
  simp [Es, Cs, PowerSeries.constantCoeff_expand]

lemma cst_sound (hUc : ∀ k, PowerSeries.constantCoeff (U k) = 0) :
    ∀ a : Elt, PowerSeries.constantCoeff (ev q U a) = ((cst a : ℕ) : ZMod q)
  | [] => by simp [ev_nil, cst]
  | (u, m, p) :: r => by
      rw [ev_cons, map_add, cst_sound hUc r]
      simp only [cst, Nat.cast_add]
      congr 1
      simp only [tev, map_mul, map_pow, cc_Es, cc_pev, one_pow, one_mul]
      cases u with
      | nil => simp
      | cons i r' => simp [hUc]

end Engine2

end OMA.DE

-- Part DE4
namespace OMA.DE

open PowerSeries

section Cert

variable (q : ℕ)



variable (U : ℕ → PS q)

abbrev Vec := Elt × List ℕ

def gamB (g : List ℕ) (b : ℕ) : List ℕ := (List.range q).map (fun r => g.getD ((2 * r + b) % q) 0)

def pget (p : Pr) (b : ℕ) : Elt := if b = 0 then p.1 else p.2

def vstep (L : List Pr) (b : ℕ) (v : Vec) : Vec := (pget (secElt q L v.1) b, gamB q v.2 b)

def linV : List ℕ → List Vec → Vec
  | c :: cs, v :: vs => (escale q c v.1 ++ (linV cs vs).1, padd q (pscale q c v.2) (linV cs vs).2)
  | _, _ => ([], [])

def eltEq (a b : Elt) : Bool := norm q (a ++ escale q (q - 1) b) == []

def gEq (g h : List ℕ) : Bool := (List.range q).all (fun i => g.getD i 0 % q == h.getD i 0 % q)

def eqV (a b : Vec) : Bool := eltEq q a.1 b.1 && gEq q a.2 b.2

def cstOK (v : Vec) : Bool := cst v.1 % q == v.2.getD 0 0 % q

def basisOK (L : List Pr) (B : List Vec) (M0 M1 : List (List ℕ)) : Bool :=
  B.all (cstOK q) &&
  (List.range B.length).all (fun j =>
    eqV q (vstep q L 0 (B.getD j ([], []))) (linV q (M0.getD j []) B) &&
    eqV q (vstep q L 1 (B.getD j ([], []))) (linV q (M1.getD j []) B))

noncomputable def GoodAt (v : Vec) (n : ℕ) : Prop :=
  PowerSeries.coeff n (ev q U v.1) = ((v.2.getD (n % q) 0 : ℕ) : ZMod q)

lemma cast_getD_padd : ∀ (a b : List ℕ) (i : ℕ),
    (((padd q a b).getD i 0 : ℕ) : ZMod q) = ((a.getD i 0 : ℕ) : ZMod q) + ((b.getD i 0 : ℕ) : ZMod q)
  | [], b, i => by simp [padd]
  | x :: a, [], i => by simp [padd]
  | x :: a, y :: b, 0 => by simp [padd, cast_mod]
  | x :: a, y :: b, i + 1 => by simpa [padd] using cast_getD_padd a b i

lemma cast_getD_pscale (c : ℕ) : ∀ (a : List ℕ) (i : ℕ),
    (((pscale q c a).getD i 0 : ℕ) : ZMod q) = (c : ZMod q) * ((a.getD i 0 : ℕ) : ZMod q)
  | [], i => by simp [pscale]
  | x :: a, 0 => by simp [pscale, cast_mod]
  | x :: a, i + 1 => by simpa [pscale] using cast_getD_pscale c a i

variable {q U}

lemma linV_good (hq : 1 ≤ q) (n : ℕ) : ∀ (cs : List ℕ) (vs : List Vec),
    (∀ v ∈ vs, GoodAt q U v n) → GoodAt q U (linV q cs vs) n
  | [], vs, _ => by cases vs <;> simp [linV, GoodAt, ev_nil]
  | c :: cs, [], _ => by simp [linV, GoodAt, ev_nil]
  | c :: cs, v :: vs, h => by
      have h1 : GoodAt q U v n := h v (by simp)
      have h2 : GoodAt q U (linV q cs vs) n := linV_good hq n cs vs (fun v' hv' => h v' (by simp [hv']))
      unfold GoodAt at h1 h2 ⊢
      simp only [linV, ev_append, ev_escale, map_add, PowerSeries.coeff_C_mul]
      rw [h1, h2, cast_getD_padd, cast_getD_pscale]

lemma eltEq_sound (hq : 1 ≤ q) (a b : Elt) (h : eltEq q a b = true) : ev q U a = ev q U b := by
  unfold eltEq at h
  have h0 : norm q (a ++ escale q (q - 1) b) = [] := by simpa using h
  have := ev_norm q U hq (a ++ escale q (q - 1) b)
  rw [h0, ev_nil, ev_append, ev_escale] at this
  have hc : (((q - 1 : ℕ)) : ZMod q) = -1 := by rw [Nat.cast_sub hq]; simp
  rw [hc] at this
  simp only [map_neg, map_one] at this
  linear_combination -this

lemma gEq_sound (hq : 1 ≤ q) (g h : List ℕ) (hg : gEq q g h = true) (i : ℕ) :
    ((g.getD (i % q) 0 : ℕ) : ZMod q) = ((h.getD (i % q) 0 : ℕ) : ZMod q) := by
  unfold gEq at hg
  rw [List.all_eq_true] at hg
  have := hg (i % q) (List.mem_range.mpr (Nat.mod_lt _ hq))
  simp only [beq_iff_eq] at this
  rw [← cast_mod q (g.getD (i % q) 0), ← cast_mod q (h.getD (i % q) 0), this]

lemma getD_gamB (hq : 1 ≤ q) (g : List ℕ) (b m : ℕ) :
    (gamB q g b).getD (m % q) 0 = g.getD ((2 * m + b) % q) 0 := by
  unfold gamB
  have hm : m % q < q := Nat.mod_lt _ hq
  have e : (2 * (m % q) + b) % q = (2 * m + b) % q :=
    (((Nat.mod_modEq m q).mul_left 2).add_right b)
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp [e]

lemma pget_sound (hq : 1 ≤ q) (f : PS q) (p : Pr) (h : IsSec q U f p) (b : ℕ) (hb : b < 2) :
    sectionAt b f = ev q U (pget p b) := by
  interval_cases b
  · simp [pget, h.1]
  · simp [pget, h.2]

lemma step_good (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (L : List Pr) (hL : LSound q U L) (B : List Vec) (v : Vec) (row : List ℕ) (b m : ℕ) (hb : b < 2)
    (ih : ∀ v' ∈ B, GoodAt q U v' m)
    (he : eqV q (vstep q L b v) (linV q row B) = true) : GoodAt q U v (2 * m + b) := by
  unfold eqV at he
  rw [Bool.and_eq_true] at he
  obtain ⟨h1, h2⟩ := he
  have hs := pget_sound hq _ _ (secElt_sound hq hq2 hU hU0 L hL v.1) b hb
  have hv := eltEq_sound (U := U) hq _ _ h1
  have hg := gEq_sound hq _ _ h2 m
  have hlin := linV_good hq m row B ih
  unfold GoodAt at hlin ⊢
  rw [← coeff_sectionAt, hs]
  simp only [vstep] at hv hg
  rw [hv, hlin, ← hg, getD_gamB hq]

lemma basis_good (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (hUc : ∀ k, PowerSeries.constantCoeff (U k) = 0)
    (L : List Pr) (hL : LSound q U L) (B : List Vec) (M0 M1 : List (List ℕ))
    (h : basisOK q L B M0 M1 = true) :
    ∀ n, ∀ j < B.length, GoodAt q U (B.getD j ([], [])) n := by
  unfold basisOK at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, hj⟩ := h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro j hjl
    have hmem : B.getD j ([], []) ∈ B := by
      rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem hjl
    by_cases hn : n = 0
    · subst hn
      have hcj : cstOK q (B.getD j ([], [])) = true := by
        rw [List.all_eq_true] at hc
        exact hc _ hmem
      unfold cstOK at hcj
      simp only [beq_iff_eq] at hcj
      unfold GoodAt
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, cst_sound hUc, Nat.zero_mod,
        ← cast_mod q (cst _), hcj, cast_mod q]
    · obtain ⟨m, b, hb, hnm⟩ : ∃ m b, b < 2 ∧ n = 2 * m + b :=
        ⟨n / 2, n % 2, Nat.mod_lt _ (by norm_num), by omega⟩
      have hmn : m < n := by omega
      have ihB : ∀ v' ∈ B, GoodAt q U v' m := by
        intro v' hv'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
        have := ih m hmn i hi
        rwa [List.getD_eq_getElem _ _ hi] at this
      rw [List.all_eq_true] at hj
      have hjj := hj j (List.mem_range.mpr hjl)
      rw [Bool.and_eq_true] at hjj
      subst hnm
      interval_cases b
      · exact step_good hq hq2 hU hU0 L hL B _ _ 0 m (by norm_num) ihB hjj.1
      · exact step_good hq hq2 hU hU0 L hL B _ _ 1 m (by norm_num) ihB hjj.2

lemma vec_good (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (hUc : ∀ k, PowerSeries.constantCoeff (U k) = 0)
    (L : List Pr) (hL : LSound q U L) (B : List Vec) (M0 M1 : List (List ℕ))
    (h : basisOK q L B M0 M1 = true) (v : Vec) (c : List ℕ)
    (he : eqV q v (linV q c B) = true) (n : ℕ) : GoodAt q U v n := by
  unfold eqV at he
  rw [Bool.and_eq_true] at he
  obtain ⟨h1, h2⟩ := he
  have hB : ∀ v' ∈ B, GoodAt q U v' n := by
    intro v' hv'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv'
    have := basis_good hq hq2 hU hU0 hUc L hL B M0 M1 h n i hi
    rwa [List.getD_eq_getElem _ _ hi] at this
  have hlin := linV_good hq n c B hB
  have hv := eltEq_sound (U := U) hq _ _ h1
  have hg := gEq_sound hq _ _ h2 n
  unfold GoodAt at hlin ⊢
  rw [hv, hlin, hg]

end Cert

end OMA.DE

-- Part DE5
namespace OMA.DE

open PowerSeries

section Full

variable (q : ℕ)



variable (U : ℕ → PS q)

def iterE (L : List Pr) : Elt → ℕ → Elt
  | a, 0 => a
  | a, n + 1 => iterE L (secElt q L a).1 n

abbrev Case := List Vec × List (List ℕ) × List (List ℕ) × List ℕ

def startVec (L : List Pr) (s : Elt) (fac eps : ℕ) (Gam : List ℕ) : Vec :=
  (pget (secElt q L s) 1,
   (List.range q).map (fun r => (fac * Gam.getD ((1 + 2 * r + eps) % q) 0) % q))

def caseOK (L : List Pr) (s : Elt) (fac eps : ℕ) (Gam : List ℕ) (c : Case) : Bool :=
  basisOK q L c.1 c.2.1 c.2.2.1 && eqV q (startVec q L s fac eps Gam) (linV q c.2.2.2 c.1)

def F0 (k : ℕ) : Elt := [([k], 0, [1, q - 1])]

def stList (L : List Pr) : Elt → ℕ → ℕ → List Elt
  | _, _, 0 => []
  | t, d, n + 1 => t :: stList L (iterE q L t d) d n

def allCases (L : List Pr) (eps : ℕ) (Gam : List ℕ) : List Case → List Elt → ℕ → Bool
  | [], _, _ => true
  | _ :: _, [], _ => false
  | c :: cs, s :: ss, j => caseOK q L s ((j + 1) % q) eps Gam c && allCases L eps Gam cs ss (j + 1)

def fullAux (d eps : ℕ) (Gam : List ℕ) (cases : List Case) (i : ℕ) (L : List Pr) (sts : List Elt) : Bool :=
  decide (2 ≤ q ∧ eps ≤ 1 ∧ eps < d ∧ 2 ^ d % q = 1 ∧ i < cases.length ∧
      (cases.length - i) % q = 0) &&
  allCases q L eps Gam cases sts 0 &&
  eltEq q (sts.getD cases.length []) (sts.getD i [])

def fullOK (k d eps : ℕ) (Gam : List ℕ) (cases : List Case) (i : ℕ) : Bool :=
  fullAux q d eps Gam cases i (secUs q k)
    (stList q (secUs q k)
      (iterE q (secUs q k) (if eps = 1 then (secElt q (secUs q k) (F0 q k)).2 else F0 q k) (d - eps))
      d (cases.length + 1))

def t0Of (k d eps : ℕ) : Elt :=
  iterE q (secUs q k) (if eps = 1 then (secElt q (secUs q k) (F0 q k)).2 else F0 q k) (d - eps)

def stSt (k d eps j : ℕ) : Elt := iterE q (secUs q k) (t0Of q k d eps) (d * j)

def fullHyp (k d eps : ℕ) (Gam : List ℕ) (cases : List Case) (i : ℕ) (sts : List Elt) : Prop :=
  (2 ≤ q ∧ eps ≤ 1 ∧ eps < d ∧ 2 ^ d % q = 1 ∧ i < cases.length ∧ (cases.length - i) % q = 0) ∧
  eltEq q (sts.getD 0 []) (t0Of q k d eps) = true ∧
  (∀ j < cases.length, eltEq q (iterE q (secUs q k) (sts.getD j []) d) (sts.getD (j + 1) []) = true) ∧
  (∀ j < cases.length, caseOK q (secUs q k) (sts.getD j []) ((j + 1) % q) eps Gam
      (cases.getD j ([], [], [], [])) = true) ∧
  eltEq q (sts.getD cases.length []) (sts.getD i []) = true

variable {q U}

lemma iterE_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (L : List Pr) (hL : LSound q U L) :
    ∀ (n : ℕ) (a : Elt), ev q U (iterE q L a n) = (sectionAt (R := ZMod q) 0)^[n] (ev q U a)
  | 0, a => rfl
  | n + 1, a => by
      simp only [iterE, Function.iterate_succ_apply]
      rw [iterE_sound hq hq2 hU hU0 L hL n, (secElt_sound hq hq2 hU hU0 L hL a).1]

lemma coeff_iter0 (n K : ℕ) (f : PS q) :
    PowerSeries.coeff n ((sectionAt (R := ZMod q) 0)^[K] f) = PowerSeries.coeff (2 ^ K * n) f := by
  induction K generalizing f with
  | zero => simp
  | succ K ih =>
      rw [Function.iterate_succ_apply, ih, coeff_sectionAt]
      congr 1
      ring

lemma coeff_pref (f : PS q) (K x eps : ℕ) (he : eps ≤ 1) (hK : eps ≤ K) :
    PowerSeries.coeff (2 ^ K * (2 * x + 1) + eps) f =
      PowerSeries.coeff x (sectionAt 1 ((sectionAt (R := ZMod q) 0)^[K - eps]
        (if eps = 1 then sectionAt 1 f else f))) := by
  interval_cases eps
  · rw [if_neg (by norm_num : ¬ ((0 : ℕ) = 1))]
    simp only [Nat.sub_zero, add_zero]
    rw [coeff_sectionAt, coeff_iter0]
  · simp only [↓reduceIte]
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    rw [coeff_sectionAt, coeff_iter0, Nat.add_sub_cancel, coeff_sectionAt]
    congr 1
    ring

lemma getD_startVec (hq : 1 ≤ q) (fac eps x : ℕ) (Gam : List ℕ) :
    ((List.range q).map (fun r => (fac * Gam.getD ((1 + 2 * r + eps) % q) 0) % q)).getD (x % q) 0 =
      (fac * Gam.getD ((1 + 2 * (x % q) + eps) % q) 0) % q := by
  have hm : x % q < q := Nat.mod_lt _ hq
  rw [List.getD_eq_getElem _ _ (by simpa using hm)]
  simp

lemma case_val (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (hUc : ∀ k, PowerSeries.constantCoeff (U k) = 0)
    (L : List Pr) (hL : LSound q U L) (s : Elt) (fac eps : ℕ) (Gam : List ℕ) (c : Case)
    (h : caseOK q L s fac eps Gam c = true) (x : ℕ) :
    PowerSeries.coeff x (sectionAt 1 (ev q U s)) =
      (((fac * Gam.getD ((1 + 2 * (x % q) + eps) % q) 0) % q : ℕ) : ZMod q) := by
  unfold caseOK at h
  rw [Bool.and_eq_true] at h
  have hg := vec_good hq hq2 hU hU0 hUc L hL c.1 c.2.1 c.2.2.1 h.1 _ c.2.2.2 h.2 x
  unfold GoodAt at hg
  have hs := pget_sound hq _ _ (secElt_sound hq hq2 hU hU0 L hL s) 1 (by norm_num)
  simp only [startVec] at hg
  rw [← hs, getD_startVec hq] at hg
  exact hg

lemma iterE_add (L : List Pr) : ∀ (m n : ℕ) (a : Elt),
    iterE q L a (m + n) = iterE q L (iterE q L a m) n
  | 0, n, a => by simp [iterE]
  | m + 1, n, a => by
      rw [show m + 1 + n = (m + n) + 1 by omega]
      simp only [iterE]
      exact iterE_add L m n _

lemma stList_getD (L : List Pr) (d : ℕ) : ∀ (n j : ℕ) (t : Elt), j < n →
    (stList q L t d n).getD j [] = iterE q L t (d * j)
  | 0, j, t, h => by omega
  | n + 1, 0, t, _ => by simp [stList, iterE]
  | n + 1, j + 1, t, h => by
      simp only [stList, List.getD_cons_succ]
      rw [stList_getD L d n j _ (by omega), ← iterE_add, Nat.mul_succ, Nat.add_comm]

lemma allCases_sound (L : List Pr) (eps : ℕ) (Gam : List ℕ) : ∀ (cases : List Case) (sts : List Elt)
    (j0 : ℕ), allCases q L eps Gam cases sts j0 = true → ∀ j < cases.length,
    caseOK q L (sts.getD j []) ((j0 + j + 1) % q) eps Gam (cases.getD j ([], [], [], [])) = true
  | [], _, _, _, j, hj => by simp at hj
  | c :: cs, [], j0, h, _, _ => by simp [allCases] at h
  | c :: cs, s :: ss, j0, h, 0, _ => by
      simp only [allCases, Bool.and_eq_true] at h
      simpa using h.1
  | c :: cs, s :: ss, j0, h, j + 1, hj => by
      simp only [allCases, Bool.and_eq_true] at h
      have := allCases_sound L eps Gam cs ss (j0 + 1) h.2 j (by simpa using hj)
      simpa [show j0 + 1 + j + 1 = j0 + (j + 1) + 1 by omega] using this

theorem full_sound (hq : 1 ≤ q) (hq2 : 2 ≤ q)
    (hU : ∀ k, 1 ≤ k → U k = hs q * (PowerSeries.expand 2 two_ne_zero) (U k) + hs q * fk q U k) (hU0 : U 0 = 0)
    (hUc : ∀ k, PowerSeries.constantCoeff (U k) = 0)
    (k d eps : ℕ) (Gam : List ℕ) (cases : List Case) (i : ℕ) (sts : List Elt)
    (h : fullHyp q k d eps Gam cases i sts) :
    ∀ K' x : ℕ, 1 ≤ K' →
      PowerSeries.coeff (2 ^ (d * K') * (2 * x + 1) + eps) ((1 - (PowerSeries.X : PowerSeries (ZMod q))) * U k) =
        (K' : ZMod q) * ((Gam.getD ((2 ^ (d * K') * (2 * x + 1) + eps) % q) 0 : ℕ) : ZMod q) := by
  obtain ⟨⟨hq2', he1, hed, h2d, hi, hmod⟩, hst0, hstep, hcases', hper⟩ := h
  have hL := (secUs_sound hq hq2 hU k).2
  set L := secUs q k with hLdef
  set S0 : PS q := (1 - (PowerSeries.X : PowerSeries (ZMod q))) * U k with hS0
  have hc1 : (((q - 1 : ℕ)) : ZMod q) = -1 := by rw [Nat.cast_sub hq]; simp
  have hF0 : ev q U (F0 q k) = S0 := by
    simp only [F0, ev, tev, pev, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, pow_zero,
      one_mul, List.prod_cons, List.prod_nil, mul_one, add_zero, mul_zero, hc1, hS0]
    simp
    ring
  set S1 : PS q := if eps = 1 then sectionAt 1 S0 else S0 with hS1
  have hs0 : ev q U (if eps = 1 then (secElt q L (F0 q k)).2 else F0 q k) = S1 := by
    by_cases e : eps = 1
    · simp only [if_pos e, hS1]
      rw [← (secElt_sound hq hq2 hU hU0 L hL (F0 q k)).2, hF0]
    · simp only [if_neg e, hS1]
      exact hF0
  set s0 := (if eps = 1 then (secElt q L (F0 q k)).2 else F0 q k) with hs0def
  have hSt0 : ev q U (sts.getD 0 []) = (sectionAt (R := ZMod q) 0)^[d - eps] S1 := by
    rw [eltEq_sound (U := U) hq _ _ hst0]
    show ev q U (iterE q L s0 (d - eps)) = _
    rw [iterE_sound hq hq2 hU hU0 _ hL, hs0]
  have hSt : ∀ j, j ≤ cases.length → ev q U (sts.getD j []) =
      (sectionAt (R := ZMod q) 0)^[d - eps + d * j] S1 := by
    intro j
    induction j with
    | zero => intro _; simpa using hSt0
    | succ j ih =>
        intro hj
        have h1 := eltEq_sound (U := U) hq _ _ (hstep j (by omega))
        rw [← h1, iterE_sound hq hq2 hU hU0 _ hL, ih (by omega),
          ← Function.iterate_add_apply]
        congr 1
        rw [Nat.mul_succ]
        omega
  have hcase : ∀ j < cases.length, ∀ x, PowerSeries.coeff x (sectionAt 1
      ((sectionAt (R := ZMod q) 0)^[d - eps + d * j] S1)) =
      ((((j + 1) % q * Gam.getD ((1 + 2 * (x % q) + eps) % q) 0) % q : ℕ) : ZMod q) := by
    intro j hj x
    have := hcases' j hj
    rw [← hSt j (by omega)]
    exact case_val hq hq2 hU hU0 hUc L hL _ _ eps Gam _ this x
  have hper' := eltEq_sound (U := U) hq _ _ hper
  rw [hSt _ le_rfl, hSt _ (by omega)] at hper'
  -- orbit
  have horbit : ∀ J, ∃ J', J' < cases.length ∧ (J' + 1) % q = (J + 1) % q ∧
      (sectionAt (R := ZMod q) 0)^[d - eps + d * J] S1 =
        (sectionAt (R := ZMod q) 0)^[d - eps + d * J'] S1 := by
    intro J
    by_cases hJ : J < cases.length
    · exact ⟨J, hJ, rfl, rfl⟩
    · obtain ⟨c, hc⟩ := Nat.dvd_of_mod_eq_zero hmod
      set p := cases.length - i with hp
      have hp0 : 0 < p := by omega
      have hrep : ∀ j, (sectionAt (R := ZMod q) 0)^[d - eps + d * j] S1 =
          ((sectionAt (R := ZMod q) 0)^[d])^[j] ((sectionAt (R := ZMod q) 0)^[d - eps] S1) := by
        intro j
        rw [← Function.iterate_mul, ← Function.iterate_add_apply, Nat.add_comm, Nat.mul_comm]
      have hstep : ((sectionAt (R := ZMod q) 0)^[d])^[i + p] ((sectionAt (R := ZMod q) 0)^[d - eps] S1) =
          ((sectionAt (R := ZMod q) 0)^[d])^[i] ((sectionAt (R := ZMod q) 0)^[d - eps] S1) := by
        rw [← hrep, ← hrep]
        have : i + p = cases.length := by omega
        rw [this]
        exact hper'
      have hred := orbit_reduce ((sectionAt (R := ZMod q) 0)^[d])
        ((sectionAt (R := ZMod q) 0)^[d - eps] S1) i p hp0 hstep (J - i)
      refine ⟨i + (J - i) % p, ?_, ?_, ?_⟩
      · have := Nat.mod_lt (J - i) hp0
        omega
      · have h1 := Nat.mod_add_div (J - i) p
        generalize (J - i) / p = t at h1
        have h3 : p * t = q * (c * t) := by rw [hc, mul_assoc]
        rw [h3] at h1
        have h4 : J + 1 = (i + (J - i) % p + 1) + q * (c * t) := by omega
        rw [h4, Nat.add_mul_mod_self_left]
      · rw [hrep, hrep]
        have : i + (J - i) = J := by omega
        rw [this] at hred
        exact hred
  intro K' x hK'
  obtain ⟨J, rfl⟩ : ∃ J, K' = J + 1 := ⟨K' - 1, by omega⟩
  have hdK : d ≤ d * (J + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have hn := coeff_pref S0 (d * (J + 1)) x eps he1 (by omega)
  have e1 : d * (J + 1) - eps = d - eps + d * J := by
    rw [Nat.mul_succ]
    omega
  rw [e1] at hn
  rw [hn]
  obtain ⟨J', hJ', hmodJ, hJeq⟩ := horbit J
  rw [hS1] at hJeq
  simp only [← hS1] at hJeq ⊢
  rw [hJeq, hcase J' hJ' x]
  -- arithmetic
  have hp : 2 ^ (d * (J + 1)) % q = 1 := by
    rw [pow_mul, Nat.pow_mod, h2d, one_pow, Nat.mod_eq_of_lt (by omega)]
  have h1 : 2 ^ (d * (J + 1)) ≡ 1 [MOD q] := by
    unfold Nat.ModEq; rw [hp, Nat.mod_eq_of_lt (by omega)]
  have h2 : 2 ^ (d * (J + 1)) * (2 * x + 1) + eps ≡ 1 * (2 * x + 1) + eps [MOD q] :=
    (h1.mul_right _).add_right _
  have h3 : 1 + 2 * (x % q) + eps ≡ 1 + 2 * x + eps [MOD q] :=
    (((Nat.mod_modEq x q).mul_left 2).add_left 1).add_right eps
  have h4 : (2 ^ (d * (J + 1)) * (2 * x + 1) + eps) % q = (1 + 2 * (x % q) + eps) % q := by
    have e : 1 * (2 * x + 1) + eps = 1 + 2 * x + eps := by ring
    rw [e] at h2
    exact h2.trans h3.symm
  rw [h4, cast_mod, Nat.cast_mul]
  have h5 : (((J' + 1) % q : ℕ) : ZMod q) = ((J + 1 : ℕ) : ZMod q) := by
    rw [hmodJ, cast_mod q]
  rw [h5]

end Full

end OMA.DE

-- Part DE6
namespace OMA.DE

open PowerSeries OMA.S_oeis_a347928 OMA.ZC

section Link

variable (q : ℕ)



/-- the polynomial `V` in the lambda variable at `t = -1 + lambda`, i.e. `N_n(-1 + lambda)` -/
noncomputable def aV (n : ℕ) : Polynomial (ZMod q) :=
  V (Polynomial (ZMod q)) (Polynomial.C ((hh q : ℕ) : ZMod q)) n (fun _ => Polynomial.X - 1)

noncomputable def Gs (j : ℕ) : PS q := PowerSeries.mk (fun n => (aV q n).coeff j)

variable {q}

lemma two_hh (hodd : q % 2 = 1) : (2 : ZMod q) * ((hh q : ℕ) : ZMod q) = 1 := by
  have h : 2 * hh q = q + 1 := by unfold hh; omega
  have : ((2 * hh q : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by rw [h]
  simpa using this

lemma aV_zero : aV q 0 = 0 := by simp [aV, V_zero]

lemma aV_one : aV q 1 = Polynomial.X - 1 := by simp [aV, V_one]

lemma aV_rec (n : ℕ) : aV q (n + 2) = Polynomial.C ((hh q : ℕ) : ZMod q) *
    ((if Even (n + 2) then aV q ((n + 2) / 2) else 0) +
      ∑ k ∈ Finset.range (n + 1), aV q (k + 1) * aV q (n + 1 - k)) := by
  unfold aV
  rw [V_rec]

lemma conv_range {R : Type*} [AddCommMonoid R] (F : ℕ → ℕ → R) (n : ℕ)
    (h0 : ∀ b, F 0 b = 0) (h1 : ∀ a, F a 0 = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 2), F p.1 p.2 = ∑ k ∈ Finset.range (n + 1), F (k + 1) (n + 1 - k) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [h0, h1, add_zero, Nat.sub_self]
  apply Finset.sum_congr rfl
  intro k hk
  have := Finset.mem_range.mp hk
  congr 1
  omega

lemma aV_eq (n : ℕ) : aV q n = (if n = 1 then Polynomial.X - 1 else 0) +
    Polynomial.C ((hh q : ℕ) : ZMod q) *
      ((if Even n then aV q (n / 2) else 0) +
        ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aV q p.1 * aV q p.2) := by
  rcases n with _ | _ | n
  · simp [aV_zero]
  · rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [Finset.sum_range_succ, aV_zero, aV_one]
  · rw [aV_rec]
    have := conv_range (fun a b => aV q a * aV q b) n (by simp [aV_zero]) (by simp [aV_zero])
    rw [this]
    have e : n + 1 + 1 = n + 2 := rfl
    simp only [e]
    simp

lemma aV_coeff0 (n : ℕ) : (aV q n).coeff 0 = if n = 1 then -1 else 0 := by
  have h := V_map (Polynomial.evalRingHom (0 : ZMod q)) (Polynomial.C ((hh q : ℕ) : ZMod q)) n
    (fun _ => (Polynomial.X - 1 : Polynomial (ZMod q)))
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_one, zero_sub] at h
  rw [V_neg_one] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact h

lemma Gs_zero : Gs q 0 = -PowerSeries.X := by
  ext n
  simp only [Gs, PowerSeries.coeff_mk, aV_coeff0, map_neg, PowerSeries.coeff_X]
  split_ifs <;> simp

lemma coeff_sumprod (j n : ℕ) :
    PowerSeries.coeff n (∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, Gs q p.1 * Gs q p.2) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aV q p.1 * aV q p.2).coeff j := by
  simp only [map_sum, PowerSeries.coeff_mul, Gs, PowerSeries.coeff_mk, Polynomial.finset_sum_coeff,
    Polynomial.coeff_mul]
  rw [Finset.sum_comm]

noncomputable def hs' : PS q := PowerSeries.C ((hh q : ℕ) : ZMod q)

lemma Gs_eq (j : ℕ) : Gs q j = PowerSeries.C ((Polynomial.X - 1 : Polynomial (ZMod q)).coeff j) * (PowerSeries.X : PowerSeries (ZMod q)) +
    hs q * (PowerSeries.expand 2 two_ne_zero) (Gs q j) + hs q * ∑ p ∈ Finset.HasAntidiagonal.antidiagonal j, Gs q p.1 * Gs q p.2 := by
  ext n
  have hj : (aV q n).coeff j = (if n = 1 then (Polynomial.X - 1 : Polynomial (ZMod q)).coeff j else 0) +
      ((hh q : ℕ) : ZMod q) * ((if Even n then (aV q (n / 2)).coeff j else 0) +
        (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, aV q p.1 * aV q p.2).coeff j) := by
    conv_lhs => rw [aV_eq n]
    by_cases h1 : n = 1 <;> by_cases h2 : Even n <;>
      simp [h1, h2, Polynomial.coeff_add, Polynomial.coeff_C_mul]
  have hc := coeff_sumprod (q := q) j n
  simp only [Gs, PowerSeries.coeff_mk, map_add, hs, PowerSeries.coeff_C_mul, PowerSeries.coeff_expand,
    PowerSeries.coeff_X] at hc ⊢
  rw [hj, hc]
  by_cases h1 : n = 1 <;> by_cases h2 : 2 ∣ n <;>
    simp [h1, h2, even_iff_two_dvd, Gs, mul_add]
  all_goals done

lemma hs2 (hodd : q % 2 = 1) : hs q * 2 = 1 := by
  have h := two_hh (q := q) hodd
  have h2 : (2 : PS q) = PowerSeries.C (2 : ZMod q) := (map_ofNat PowerSeries.C 2).symm
  rw [h2, hs, ← map_mul, mul_comm, h, map_one]

lemma Gs_succ (hodd : q % 2 = 1) (k : ℕ) : (1 + (PowerSeries.X : PowerSeries (ZMod q))) * Gs q (k + 1) =
    (if k = 0 then (PowerSeries.X : PowerSeries (ZMod q)) else 0) + hs q * (PowerSeries.expand 2 two_ne_zero) (Gs q (k + 1)) +
      hs q * ∑ i ∈ Finset.range k, Gs q (i + 1) * Gs q (k - i) := by
  have e := Gs_eq (q := q) (k + 1)
  have hsum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (k + 1), Gs q p.1 * Gs q p.2 =
      -(2 : PS q) * (PowerSeries.X : PowerSeries (ZMod q)) * Gs q (k + 1) + ∑ i ∈ Finset.range k, Gs q (i + 1) * Gs q (k - i) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Gs_zero, Nat.sub_zero, Nat.sub_self]
    have : ∑ x ∈ Finset.range k, Gs q (x + 1) * Gs q (k + 1 - (x + 1)) =
        ∑ i ∈ Finset.range k, Gs q (i + 1) * Gs q (k - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Nat.add_sub_add_right]
    rw [this]
    ring
  rw [hsum] at e
  have hc : ((Polynomial.X - 1 : Polynomial (ZMod q)).coeff (k + 1)) = if k = 0 then 1 else 0 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_one]
    rcases k with _ | k <;> simp
  rw [hc] at e
  have h2 := hs2 hodd
  by_cases hk : k = 0
  · simp only [hk, if_true, map_one, one_mul] at e ⊢
    linear_combination e + (-((PowerSeries.X : PowerSeries (ZMod q)) * Gs q (0 + 1))) * h2
  · simp only [hk, if_false, map_zero, zero_mul] at e ⊢
    linear_combination e + (-((PowerSeries.X : PowerSeries (ZMod q)) * Gs q (k + 1))) * h2

noncomputable def Uq (q : ℕ) : ℕ → PS q := fun k => if k = 0 then 0 else Cs q * Gs q k

lemma Gs_eq_U (k : ℕ) (hk : 1 ≤ k) : Gs q k = (1 - (PowerSeries.X : PowerSeries (ZMod q))) * Uq q k := by
  simp only [Uq, if_neg (by omega : k ≠ 0)]
  have := Cs_mul q
  linear_combination (-(Gs q k)) * this

lemma hU_Uq (hodd : q % 2 = 1) : ∀ k, 1 ≤ k →
    Uq q k = hs q * (PowerSeries.expand 2 two_ne_zero) (Uq q k) + hs q * fk q (Uq q) k := by
  intro k hk
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e := Gs_succ hodd k
  rw [Gs_eq_U (k + 1) (by omega)] at e
  have hS : ∑ i ∈ Finset.range k, Gs q (i + 1) * Gs q (k - i) =
      (1 - (PowerSeries.X : PowerSeries (ZMod q))) ^ 2 * ∑ i ∈ Finset.range k, Uq q (i + 1) * Uq q (k - i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have := Finset.mem_range.mp hi
    rw [Gs_eq_U (i + 1) (by omega), Gs_eq_U (k - i) (by omega)]
    ring
  rw [hS] at e
  simp only [map_mul, map_sub, map_one, PowerSeries.expand_X] at e
  have D := Es_mul q
  have h2 := hs2 hodd
  unfold fk
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true] at e ⊢
    simp at e
    linear_combination Es q * e + (-(Uq q 1 - hs q * (PowerSeries.expand 2 two_ne_zero) (Uq q 1))) * D + (-((PowerSeries.X : PowerSeries (ZMod q)) * Es q)) * h2
  · have hk1 : ¬ (k + 1 = 1) := by omega
    simp only [if_neg hk0, if_neg hk1, Ps] at e ⊢
    simp only [Nat.add_sub_cancel]
    linear_combination Es q * e + (-(Uq q (k + 1) - hs q * (PowerSeries.expand 2 two_ne_zero) (Uq q (k + 1)))) * D

lemma Uq_zero : Uq q 0 = 0 := by simp [Uq]

lemma Uq_cc (k : ℕ) : PowerSeries.constantCoeff (Uq q k) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp [Uq]
  · simp only [Uq, if_neg hk, map_mul]
    have : PowerSeries.constantCoeff (Gs q k) = 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [Gs, aV_zero]
    rw [this, mul_zero]

lemma coeff_Gs (k n : ℕ) : PowerSeries.coeff n (Gs q k) = (aV q n).coeff k := by
  simp [Gs]

lemma one_sub_Uq (k : ℕ) (hk : 1 ≤ k) : (1 - (PowerSeries.X : PowerSeries (ZMod q))) * Uq q k = Gs q k := (Gs_eq_U k hk).symm

/-! ### content divisibility forces `aV` to vanish -/

lemma aV_eq_zero (hodd : q % 2 = 1) (n : ℕ) (hd : (q : ℤ) ∣ (P n).content) : aV q n = 0 := by
  have h2 : (2 : Polynomial (ZMod q)) * Polynomial.C ((hh q : ℕ) : ZMod q) = 1 := by
    have h := two_hh (q := q) hodd
    have : (2 : Polynomial (ZMod q)) = Polynomial.C (2 : ZMod q) := (map_ofNat Polynomial.C 2).symm
    rw [this, ← map_mul, h, map_one]
  have hdiag := V_diag (R := Polynomial (ZMod q)) (Polynomial.C ((hh q : ℕ) : ZMod q)) h2 n
    (Polynomial.X - 1)
  have hz : Polynomial.aeval (2 * (Polynomial.X - 1 : Polynomial (ZMod q))) (P n) = 0 := by
    rw [Polynomial.aeval_eq_sum_range]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨c, hc⟩ := hd.trans (Polynomial.content_dvd_coeff i)
    rw [hc, zsmul_eq_mul]
    have : (((q : ℤ) * c : ℤ) : Polynomial (ZMod q)) = 0 := by
      rw [Int.cast_mul, Int.cast_natCast]
      have : ((q : ℕ) : Polynomial (ZMod q)) = 0 := CharP.cast_eq_zero (Polynomial (ZMod q)) q
      rw [this, zero_mul]
    rw [this, zero_mul]
  have h0 : (2 : Polynomial (ZMod q)) ^ (2 * n - 1) * aV q n = 0 := hdiag.symm.trans hz
  have hone : (Polynomial.C ((hh q : ℕ) : ZMod q)) ^ (2 * n - 1) * 2 ^ (2 * n - 1) = 1 := by
    rw [← mul_pow, mul_comm, h2, one_pow]
  calc aV q n = (Polynomial.C ((hh q : ℕ) : ZMod q)) ^ (2 * n - 1) * 2 ^ (2 * n - 1) * aV q n := by
        rw [hone, one_mul]
    _ = 0 := by rw [mul_assoc, h0, mul_zero]

end Link

end OMA.DE

-- Part DE7
namespace OMA.DE

open PowerSeries OMA.S_oeis_a347928 OMA.ZC

section Final

lemma pv_decomp (m : ℕ) (hm : 1 ≤ m) : ∃ x, m = 2 ^ padicValNat 2 m * (2 * x + 1) := by
  obtain ⟨k, r, hr, hmr⟩ := Nat.exists_eq_two_pow_mul_odd (n := m) (by omega)
  obtain ⟨x, hx⟩ := hr
  have hr0 : r ≠ 0 := by omega
  have hv : padicValNat 2 m = k := by
    rw [hmr, padicValNat.mul (by positivity) hr0, padicValNat.prime_pow,
      padicValNat.eq_zero_of_not_dvd (by omega)]
    simp
  exact ⟨x, by rw [hv, hmr, hx]⟩

lemma bridge (q : ℕ) (hodd : q % 2 = 1) (hq2 : 2 ≤ q) (k d eps : ℕ) (Gam : List ℕ) (cases : List Case)
    (i : ℕ) (sts : List Elt) (h : fullHyp q k d eps Gam cases i sts) (hk : 1 ≤ k) (m K' : ℕ) (hm : 1 ≤ m)
    (hK : padicValNat 2 m + 1 = d * K') (hK1 : 1 ≤ K')
    (hc : (q : ℤ) ∣ (P (2 * m + eps)).content) :
    (K' : ZMod q) * ((Gam.getD ((2 * m + eps) % q) 0 : ℕ) : ZMod q) = 0 := by
  obtain ⟨x, hx⟩ := pv_decomp m hm
  have hn : 2 * m + eps = 2 ^ (d * K') * (2 * x + 1) + eps := by
    rw [← hK, pow_succ]
    congr 1
    calc 2 * m = 2 * (2 ^ padicValNat 2 m * (2 * x + 1)) := by rw [← hx]
      _ = _ := by ring
  have hfs := full_sound (U := Uq q) (by omega) hq2 (hU_Uq hodd) Uq_zero Uq_cc k d eps Gam cases i sts h
    K' x hK1
  rw [← hn, one_sub_Uq k hk, coeff_Gs, aV_eq_zero hodd _ hc] at hfs
  simpa using hfs.symm

lemma pow2_mod3 (K : ℕ) : 2 ^ K % 3 = 2 ^ (K % 2) % 3 := by
  conv_lhs => rw [← Nat.div_add_mod K 2, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma pow2_mod5 (K : ℕ) : 2 ^ K % 5 = 2 ^ (K % 4) % 5 := by
  conv_lhs => rw [← Nat.div_add_mod K 4, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod]
  norm_num

lemma even_of_dvd3 (K : ℕ) (h : 3 ∣ 2 ^ K - 1) : K % 2 = 0 := by
  have h1 := Nat.one_le_two_pow (n := K)
  have h2 := pow2_mod3 K
  have h3 : K % 2 < 2 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : K % 2 <;> omega

lemma four_of_dvd5 (K : ℕ) (h : 5 ∣ 2 ^ K - 1) : K % 4 = 0 := by
  have h1 := Nat.one_le_two_pow (n := K)
  have h2 := pow2_mod5 K
  have h3 : K % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hr : K % 4 <;> omega

lemma cast_ne_zero_of_not_dvd (q : ℕ) [Fact q.Prime] (a : ℕ) (h : ¬ q ∣ a) : (a : ZMod q) ≠ 0 := by
  rwa [Ne, ZMod.natCast_eq_zero_iff]

/-- The common shape of the final steps for `q = 3` (`k = 4`, `d = 6`). -/
theorem finalE (eps : ℕ) (Gam : List ℕ) (cases : List Case) (i : ℕ)
    (sts : List Elt) (h : fullHyp 3 4 6 eps Gam cases i sts) (hG : Gam.getD 2 0 % 3 ≠ 0) (m : ℕ) (hm : 1 ≤ m)
    (hdiv : 3 ∣ 2 ^ (padicValNat 2 m + 1) - 1) (h3 : 3 ∣ padicValNat 2 m + 1)
    (h18 : ¬ 18 ∣ padicValNat 2 m + 1) (hn : (2 * m + eps) % 3 = 2) :
    ¬ (3 : ℤ) ∣ (P (2 * m + eps)).content := by
  intro hc
  have h2 := even_of_dvd3 _ hdiv
  obtain ⟨K', hK'⟩ : ∃ K', padicValNat 2 m + 1 = 6 * K' := ⟨(padicValNat 2 m + 1) / 6, by omega⟩
  have hK1 : 1 ≤ K' := by omega
  have hb := bridge 3 (by norm_num) (by norm_num) 4 6 eps Gam cases i sts h (by norm_num) m K' hm hK' hK1 hc
  haveI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  rw [hn] at hb
  have h1 : (K' : ZMod 3) ≠ 0 := cast_ne_zero_of_not_dvd 3 K' (by omega)
  have h2' : ((Gam.getD 2 0 : ℕ) : ZMod 3) ≠ 0 := cast_ne_zero_of_not_dvd 3 _ (by omega)
  exact mul_ne_zero h1 h2' hb

/-- Theorem D, part `n = 3` (mod 5): `k = 4`, `d = 4`. -/
theorem finalD4 (eps : ℕ) (Gam4 : List ℕ) (cases4 : List Case) (i4 : ℕ)
    (sts4 : List Elt) (h4 : fullHyp 5 4 4 eps Gam4 cases4 i4 sts4) (hG4 : Gam4.getD 3 0 % 5 ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hdiv : 5 ∣ 2 ^ (padicValNat 2 m + 1) - 1)
    (hnd : ¬ 5 ∣ padicValNat 2 m + 1) (hn : (2 * m + eps) % 5 = 3) :
    ¬ (5 : ℤ) ∣ (P (2 * m + eps)).content := by
  intro hc
  have h2 := four_of_dvd5 _ hdiv
  obtain ⟨K', hK'⟩ : ∃ K', padicValNat 2 m + 1 = 4 * K' := ⟨(padicValNat 2 m + 1) / 4, by omega⟩
  have hK1 : 1 ≤ K' := by omega
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 : (K' : ZMod 5) ≠ 0 := cast_ne_zero_of_not_dvd 5 K' (by omega)
  have hb := bridge 5 (by norm_num) (by norm_num) 4 4 eps Gam4 cases4 i4 sts4 h4 (by norm_num) m K' hm
    hK' hK1 hc
  rw [hn] at hb
  exact mul_ne_zero h1 (cast_ne_zero_of_not_dvd 5 _ (by omega)) hb

/-- Theorem D, part `n = 0, 1` (mod 5): `k = 5`, `d = 4`. -/
theorem finalD5 (eps : ℕ) (Gam5 : List ℕ) (cases5 : List Case) (i5 : ℕ)
    (sts5 : List Elt) (h5 : fullHyp 5 5 4 eps Gam5 cases5 i5 sts5)
    (hG50 : Gam5.getD 0 0 % 5 ≠ 0) (hG51 : Gam5.getD 1 0 % 5 ≠ 0)
    (m : ℕ) (hm : 1 ≤ m) (hdiv : 5 ∣ 2 ^ (padicValNat 2 m + 1) - 1)
    (hnd : ¬ 5 ∣ padicValNat 2 m + 1) (hn : (2 * m + eps) % 5 = 0 ∨ (2 * m + eps) % 5 = 1) :
    ¬ (5 : ℤ) ∣ (P (2 * m + eps)).content := by
  intro hc
  have h2 := four_of_dvd5 _ hdiv
  obtain ⟨K', hK'⟩ : ∃ K', padicValNat 2 m + 1 = 4 * K' := ⟨(padicValNat 2 m + 1) / 4, by omega⟩
  have hK1 : 1 ≤ K' := by omega
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h1 : (K' : ZMod 5) ≠ 0 := cast_ne_zero_of_not_dvd 5 K' (by omega)
  have hb := bridge 5 (by norm_num) (by norm_num) 5 4 eps Gam5 cases5 i5 sts5 h5 (by norm_num) m K' hm
    hK' hK1 hc
  rcases hn with hr | hr
  · rw [hr] at hb
    exact mul_ne_zero h1 (cast_ne_zero_of_not_dvd 5 _ (by omega)) hb
  · rw [hr] at hb
    exact mul_ne_zero h1 (cast_ne_zero_of_not_dvd 5 _ (by omega)) hb

end Final

end OMA.DE

namespace OMA.DE

def dataD4 : List Case := [([([([],5,[0,3,0,0,0,0,3])],[0,3,0,0,0]),([([],5,[0,0,0,3,0,0,0,0,3])],[0,0,0,3,0]),([([],5,[3,0,0,0,0,3])],[3,0,0,0,0]),([([],5,[0,0,0,0,3,0,0,0,0,3])],[0,0,0,0,3]),([([],5,[0,0,3,0,0,0,0,3])],[0,0,3,0,0])],[[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1],[1,0,0,0,0]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[0,0,0,1,0],[0,1,0,0,0]],[1,0,0,0,0]),
  ([([([],5,[0,1,0,0,0,0,1])],[0,1,0,0,0]),([([],5,[0,0,0,1,0,0,0,0,1])],[0,0,0,1,0]),([([],5,[1,0,0,0,0,1])],[1,0,0,0,0]),([([],5,[0,0,0,0,1,0,0,0,0,1])],[0,0,0,0,1]),([([],5,[0,0,1,0,0,0,0,1])],[0,0,1,0,0])],[[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1],[1,0,0,0,0]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[0,0,0,1,0],[0,1,0,0,0]],[1,0,0,0,0]),
  ([([([],5,[0,4,0,0,0,0,4])],[0,4,0,0,0]),([([],5,[0,0,0,4,0,0,0,0,4])],[0,0,0,4,0]),([([],5,[4,0,0,0,0,4])],[4,0,0,0,0]),([([],5,[0,0,0,0,4,0,0,0,0,4])],[0,0,0,0,4]),([([],5,[0,0,4,0,0,0,0,4])],[0,0,4,0,0])],[[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1],[1,0,0,0,0]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[0,0,0,1,0],[0,1,0,0,0]],[1,0,0,0,0]),
  ([([([],5,[0,2,0,0,0,0,2])],[0,2,0,0,0]),([([],5,[0,0,0,2,0,0,0,0,2])],[0,0,0,2,0]),([([],5,[2,0,0,0,0,2])],[2,0,0,0,0]),([([],5,[0,0,0,0,2,0,0,0,0,2])],[0,0,0,0,2]),([([],5,[0,0,2,0,0,0,0,2])],[0,0,2,0,0])],[[0,1,0,0,0],[0,0,0,1,0],[0,0,1,0,0],[0,0,0,0,1],[1,0,0,0,0]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[0,0,0,1,0],[0,1,0,0,0]],[1,0,0,0,0]),
  ([],[],[],[])]

def stsD4 : List Elt := [[([],5,[0,0,0,3,0,0,0,0,3]),([1,1],3,[0,0,1,3,3,1]),([1,1,1],2,[0,4,2,2,4]),([1,1,1,1],1,[0,1,1]),([1,1,2],2,[0,3,4,4,3]),([1,2],3,[0,3,1,3,3,1,3]),([1,3],1,[0,2,2]),([2],4,[0,0,3,0,0,0,0,3]),([2,2],1,[0,1,1]),([3],2,[0,4,2,2,4]),([4],0,[1])],
  [([],5,[0,0,0,1,0,0,0,0,1]),([1,1],3,[0,0,1,3,3,1]),([1,1,1],2,[0,4,2,2,4]),([1,1,1,1],1,[0,1,1]),([1,1,2],2,[0,3,4,4,3]),([1,2],3,[0,3,1,3,3,1,3]),([1,3],1,[0,2,2]),([2],4,[0,0,3,0,0,0,0,3]),([2,2],1,[0,1,1]),([3],2,[0,4,2,2,4]),([4],0,[1])],
  [([],5,[0,0,0,4,0,0,0,0,4]),([1,1],3,[0,0,1,3,3,1]),([1,1,1],2,[0,4,2,2,4]),([1,1,1,1],1,[0,1,1]),([1,1,2],2,[0,3,4,4,3]),([1,2],3,[0,3,1,3,3,1,3]),([1,3],1,[0,2,2]),([2],4,[0,0,3,0,0,0,0,3]),([2,2],1,[0,1,1]),([3],2,[0,4,2,2,4]),([4],0,[1])],
  [([],5,[0,0,0,2,0,0,0,0,2]),([1,1],3,[0,0,1,3,3,1]),([1,1,1],2,[0,4,2,2,4]),([1,1,1,1],1,[0,1,1]),([1,1,2],2,[0,3,4,4,3]),([1,2],3,[0,3,1,3,3,1,3]),([1,3],1,[0,2,2]),([2],4,[0,0,3,0,0,0,0,3]),([2,2],1,[0,1,1]),([3],2,[0,4,2,2,4]),([4],0,[1])],
  [([1,1],3,[0,0,1,3,3,1]),([1,1,1],2,[0,4,2,2,4]),([1,1,1,1],1,[0,1,1]),([1,1,2],2,[0,3,4,4,3]),([1,2],3,[0,3,1,3,3,1,3]),([1,3],1,[0,2,2]),([2],4,[0,0,3,0,0,0,0,3]),([2,2],1,[0,1,1]),([3],2,[0,4,2,2,4]),([4],0,[1])],
  [([],5,[0,0,0,3,0,0,0,0,3]),([1,1],3,[0,0,1,3,3,1]),([1,1,1],2,[0,4,2,2,4]),([1,1,1,1],1,[0,1,1]),([1,1,2],2,[0,3,4,4,3]),([1,2],3,[0,3,1,3,3,1,3]),([1,3],1,[0,2,2]),([2],4,[0,0,3,0,0,0,0,3]),([2,2],1,[0,1,1]),([3],2,[0,4,2,2,4]),([4],0,[1])]]

theorem chkD4_t0 : eltEq 5 (stsD4.getD 0 []) (t0Of 5 4 4 0) = true := by decide +kernel

theorem chkD4_s0 : eltEq 5 (iterE 5 (secUs 5 4) (stsD4.getD 0 []) 4) (stsD4.getD (0 + 1) []) = true := by decide +kernel

theorem chkD4_c0 : caseOK 5 (secUs 5 4) (stsD4.getD 0 []) ((0 + 1) % 5) 0 [0, 0, 0, 3, 0] (dataD4.getD 0 ([], [], [], [])) = true := by decide +kernel

theorem chkD4_s1 : eltEq 5 (iterE 5 (secUs 5 4) (stsD4.getD 1 []) 4) (stsD4.getD (1 + 1) []) = true := by decide +kernel

theorem chkD4_c1 : caseOK 5 (secUs 5 4) (stsD4.getD 1 []) ((1 + 1) % 5) 0 [0, 0, 0, 3, 0] (dataD4.getD 1 ([], [], [], [])) = true := by decide +kernel

theorem chkD4_s2 : eltEq 5 (iterE 5 (secUs 5 4) (stsD4.getD 2 []) 4) (stsD4.getD (2 + 1) []) = true := by decide +kernel

theorem chkD4_c2 : caseOK 5 (secUs 5 4) (stsD4.getD 2 []) ((2 + 1) % 5) 0 [0, 0, 0, 3, 0] (dataD4.getD 2 ([], [], [], [])) = true := by decide +kernel

theorem chkD4_s3 : eltEq 5 (iterE 5 (secUs 5 4) (stsD4.getD 3 []) 4) (stsD4.getD (3 + 1) []) = true := by decide +kernel

theorem chkD4_c3 : caseOK 5 (secUs 5 4) (stsD4.getD 3 []) ((3 + 1) % 5) 0 [0, 0, 0, 3, 0] (dataD4.getD 3 ([], [], [], [])) = true := by decide +kernel

theorem chkD4_s4 : eltEq 5 (iterE 5 (secUs 5 4) (stsD4.getD 4 []) 4) (stsD4.getD (4 + 1) []) = true := by decide +kernel

theorem chkD4_c4 : caseOK 5 (secUs 5 4) (stsD4.getD 4 []) ((4 + 1) % 5) 0 [0, 0, 0, 3, 0] (dataD4.getD 4 ([], [], [], [])) = true := by decide +kernel

theorem chkD4_p : eltEq 5 (stsD4.getD 5 []) (stsD4.getD 0 []) = true := by decide +kernel

theorem chkD4 : fullHyp 5 4 4 0 [0, 0, 0, 3, 0] dataD4 0 stsD4 := by
  have hl : dataD4.length = 5 := by decide
  refine ⟨by decide, chkD4_t0, fun j hj => ?_, fun j hj => ?_, chkD4_p⟩
  · rw [hl] at hj
    interval_cases j
    · exact chkD4_s0
    · exact chkD4_s1
    · exact chkD4_s2
    · exact chkD4_s3
    · exact chkD4_s4
  · rw [hl] at hj
    interval_cases j
    · exact chkD4_c0
    · exact chkD4_c1
    · exact chkD4_c2
    · exact chkD4_c3
    · exact chkD4_c4
def dataD5 : List Case := [([([([],5,[2,2,2,0,0,2,2,2])],[2,2,2,0,0]),([([],5,[2,2,0,2,0,2,2,0,2])],[2,2,0,2,0]),([([],5,[2,0,2,2,0,2,0,2,2])],[2,0,2,2,0]),([([],5,[2,0,0,2,2,2,0,0,2,2])],[2,0,0,2,2]),([([],5,[0,2,2,2,0,0,2,2,2])],[0,2,2,2,0])],[[0,1,0,0,0],[0,0,0,1,0],[1,0,4,1,0],[1,4,0,1,0],[0,0,4,1,1]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[1,4,4,1,1],[0,1,0,0,0]],[1,0,0,0,0]),
  ([([([],5,[4,4,4,0,0,4,4,4])],[4,4,4,0,0]),([([],5,[4,4,0,4,0,4,4,0,4])],[4,4,0,4,0]),([([],5,[4,0,4,4,0,4,0,4,4])],[4,0,4,4,0]),([([],5,[4,0,0,4,4,4,0,0,4,4])],[4,0,0,4,4]),([([],5,[0,4,4,4,0,0,4,4,4])],[0,4,4,4,0])],[[0,1,0,0,0],[0,0,0,1,0],[1,0,4,1,0],[1,4,0,1,0],[0,0,4,1,1]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[1,4,4,1,1],[0,1,0,0,0]],[1,0,0,0,0]),
  ([([([],5,[1,1,1,0,0,1,1,1])],[1,1,1,0,0]),([([],5,[1,1,0,1,0,1,1,0,1])],[1,1,0,1,0]),([([],5,[1,0,1,1,0,1,0,1,1])],[1,0,1,1,0]),([([],5,[1,0,0,1,1,1,0,0,1,1])],[1,0,0,1,1]),([([],5,[0,1,1,1,0,0,1,1,1])],[0,1,1,1,0])],[[0,1,0,0,0],[0,0,0,1,0],[1,0,4,1,0],[1,4,0,1,0],[0,0,4,1,1]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[1,4,4,1,1],[0,1,0,0,0]],[1,0,0,0,0]),
  ([([([],5,[3,3,3,0,0,3,3,3])],[3,3,3,0,0]),([([],5,[3,3,0,3,0,3,3,0,3])],[3,3,0,3,0]),([([],5,[3,0,3,3,0,3,0,3,3])],[3,0,3,3,0]),([([],5,[3,0,0,3,3,3,0,0,3,3])],[3,0,0,3,3]),([([],5,[0,3,3,3,0,0,3,3,3])],[0,3,3,3,0])],[[0,1,0,0,0],[0,0,0,1,0],[1,0,4,1,0],[1,4,0,1,0],[0,0,4,1,1]],[[0,0,1,0,0],[1,0,0,0,0],[0,0,0,0,1],[1,4,4,1,1],[0,1,0,0,0]],[1,0,0,0,0]),
  ([],[],[],[])]

def stsD5 : List Elt := [[([],9,[0,2,0,4,0,0,1,0,3,0,0,1,0,4,0,0,2]),([1,1,1,1],1,[0,4,4]),([1,1,1,1,1],4,[2,1,2,1,2,0,3,0,3]),([1,1,1,2],1,[0,4,4]),([1,1,2],2,[0,2,1,1,2]),([1,1,3],2,[0,3,4,4,3]),([1,2],3,[0,0,2,1,1,2]),([1,2,2],2,[0,3,4,4,3]),([1,3],3,[0,3,1,3,3,1,3]),([1,4],1,[0,2,2]),([2,2],3,[0,4,3,4,4,3,4]),([2,3],1,[0,2,2]),([3],4,[0,0,3,0,0,0,0,3]),([4],2,[0,4,2,2,4]),([5],0,[1])],
  [([],9,[0,4,0,3,0,4,3,4,2,4,4,3,4,4,4,0,4]),([1,1,1,1],1,[0,4,4]),([1,1,1,1,1],4,[4,1,4,1,4]),([1,1,1,2],1,[0,4,4]),([1,1,2],2,[0,2,1,1,2]),([1,1,3],2,[0,3,4,4,3]),([1,2],3,[0,0,2,1,1,2]),([1,2,2],2,[0,3,4,4,3]),([1,3],3,[0,3,1,3,3,1,3]),([1,4],1,[0,2,2]),([2,2],3,[0,4,3,4,4,3,4]),([2,3],1,[0,2,2]),([3],4,[0,0,3,0,0,0,0,3]),([4],2,[0,4,2,2,4]),([5],0,[1])],
  [([],9,[0,1,0,2,0,3,0,3,1,3,3,0,3,4,3,0,1]),([1,1,1,1],1,[0,4,4]),([1,1,1,1,1],4,[1,1,1,1,1,0,2,0,2]),([1,1,1,2],1,[0,4,4]),([1,1,2],2,[0,2,1,1,2]),([1,1,3],2,[0,3,4,4,3]),([1,2],3,[0,0,2,1,1,2]),([1,2,2],2,[0,3,4,4,3]),([1,3],3,[0,3,1,3,3,1,3]),([1,4],1,[0,2,2]),([2,2],3,[0,4,3,4,4,3,4]),([2,3],1,[0,2,2]),([3],4,[0,0,3,0,0,0,0,3]),([4],2,[0,4,2,2,4]),([5],0,[1])],
  [([],9,[0,3,0,1,0,2,2,2,0,2,2,2,2,4,2,0,3]),([1,1,1,1],1,[0,4,4]),([1,1,1,1,1],4,[3,1,3,1,3,0,4,0,4]),([1,1,1,2],1,[0,4,4]),([1,1,2],2,[0,2,1,1,2]),([1,1,3],2,[0,3,4,4,3]),([1,2],3,[0,0,2,1,1,2]),([1,2,2],2,[0,3,4,4,3]),([1,3],3,[0,3,1,3,3,1,3]),([1,4],1,[0,2,2]),([2,2],3,[0,4,3,4,4,3,4]),([2,3],1,[0,2,2]),([3],4,[0,0,3,0,0,0,0,3]),([4],2,[0,4,2,2,4]),([5],0,[1])],
  [([],9,[0,0,0,0,0,1,4,1,4,1,1,4,1,4,1]),([1,1,1,1],1,[0,4,4]),([1,1,1,1,1],4,[0,1,0,1,0,0,1,0,1]),([1,1,1,2],1,[0,4,4]),([1,1,2],2,[0,2,1,1,2]),([1,1,3],2,[0,3,4,4,3]),([1,2],3,[0,0,2,1,1,2]),([1,2,2],2,[0,3,4,4,3]),([1,3],3,[0,3,1,3,3,1,3]),([1,4],1,[0,2,2]),([2,2],3,[0,4,3,4,4,3,4]),([2,3],1,[0,2,2]),([3],4,[0,0,3,0,0,0,0,3]),([4],2,[0,4,2,2,4]),([5],0,[1])],
  [([],9,[0,2,0,4,0,0,1,0,3,0,0,1,0,4,0,0,2]),([1,1,1,1],1,[0,4,4]),([1,1,1,1,1],4,[2,1,2,1,2,0,3,0,3]),([1,1,1,2],1,[0,4,4]),([1,1,2],2,[0,2,1,1,2]),([1,1,3],2,[0,3,4,4,3]),([1,2],3,[0,0,2,1,1,2]),([1,2,2],2,[0,3,4,4,3]),([1,3],3,[0,3,1,3,3,1,3]),([1,4],1,[0,2,2]),([2,2],3,[0,4,3,4,4,3,4]),([2,3],1,[0,2,2]),([3],4,[0,0,3,0,0,0,0,3]),([4],2,[0,4,2,2,4]),([5],0,[1])]]

theorem chkD5_t0 : eltEq 5 (stsD5.getD 0 []) (t0Of 5 5 4 0) = true := by decide +kernel

theorem chkD5_s0 : eltEq 5 (iterE 5 (secUs 5 5) (stsD5.getD 0 []) 4) (stsD5.getD (0 + 1) []) = true := by decide +kernel

theorem chkD5_c0 : caseOK 5 (secUs 5 5) (stsD5.getD 0 []) ((0 + 1) % 5) 0 [2, 2, 0, 2, 0] (dataD5.getD 0 ([], [], [], [])) = true := by decide +kernel

theorem chkD5_s1 : eltEq 5 (iterE 5 (secUs 5 5) (stsD5.getD 1 []) 4) (stsD5.getD (1 + 1) []) = true := by decide +kernel

theorem chkD5_c1 : caseOK 5 (secUs 5 5) (stsD5.getD 1 []) ((1 + 1) % 5) 0 [2, 2, 0, 2, 0] (dataD5.getD 1 ([], [], [], [])) = true := by decide +kernel

theorem chkD5_s2 : eltEq 5 (iterE 5 (secUs 5 5) (stsD5.getD 2 []) 4) (stsD5.getD (2 + 1) []) = true := by decide +kernel

theorem chkD5_c2 : caseOK 5 (secUs 5 5) (stsD5.getD 2 []) ((2 + 1) % 5) 0 [2, 2, 0, 2, 0] (dataD5.getD 2 ([], [], [], [])) = true := by decide +kernel

theorem chkD5_s3 : eltEq 5 (iterE 5 (secUs 5 5) (stsD5.getD 3 []) 4) (stsD5.getD (3 + 1) []) = true := by decide +kernel

theorem chkD5_c3 : caseOK 5 (secUs 5 5) (stsD5.getD 3 []) ((3 + 1) % 5) 0 [2, 2, 0, 2, 0] (dataD5.getD 3 ([], [], [], [])) = true := by decide +kernel

theorem chkD5_s4 : eltEq 5 (iterE 5 (secUs 5 5) (stsD5.getD 4 []) 4) (stsD5.getD (4 + 1) []) = true := by decide +kernel

theorem chkD5_c4 : caseOK 5 (secUs 5 5) (stsD5.getD 4 []) ((4 + 1) % 5) 0 [2, 2, 0, 2, 0] (dataD5.getD 4 ([], [], [], [])) = true := by decide +kernel

theorem chkD5_p : eltEq 5 (stsD5.getD 5 []) (stsD5.getD 0 []) = true := by decide +kernel

theorem chkD5 : fullHyp 5 5 4 0 [2, 2, 0, 2, 0] dataD5 0 stsD5 := by
  have hl : dataD5.length = 5 := by decide
  refine ⟨by decide, chkD5_t0, fun j hj => ?_, fun j hj => ?_, chkD5_p⟩
  · rw [hl] at hj
    interval_cases j
    · exact chkD5_s0
    · exact chkD5_s1
    · exact chkD5_s2
    · exact chkD5_s3
    · exact chkD5_s4
  · rw [hl] at hj
    interval_cases j
    · exact chkD5_c0
    · exact chkD5_c1
    · exact chkD5_c2
    · exact chkD5_c3
    · exact chkD5_c4

lemma dvd5_of_four (K : ℕ) (h : K % 4 = 0) : 5 ∣ 2 ^ K - 1 := by
  have h1 := Nat.one_le_two_pow (n := K)
  have h2 := pow2_mod5 K
  rw [h] at h2
  norm_num at h2
  omega

end OMA.DE

theorem OMA.solution : OMA.R_oeis_a347928_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro m hm h4 h5 hn2 hn4 _ hc
  have hdiv : 5 ∣ 2 ^ (padicValNat 2 m + 1) - 1 := OMA.DE.dvd5_of_four _ (by omega)
  by_cases h3 : (2 * m) % 5 = 3
  · exact OMA.DE.finalD4 0 [0, 0, 0, 3, 0] OMA.DE.dataD4 0 OMA.DE.stsD4 OMA.DE.chkD4 (by decide) m hm hdiv h5 h3 hc
  · exact OMA.DE.finalD5 0 [2, 2, 0, 2, 0] OMA.DE.dataD5 0 OMA.DE.stsD5 OMA.DE.chkD5 (by decide) (by decide) m hm hdiv h5
      (by (try simp only [Nat.add_zero]); omega) hc
